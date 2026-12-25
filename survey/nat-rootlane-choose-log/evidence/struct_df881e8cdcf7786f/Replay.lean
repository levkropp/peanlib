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
= 24 2
imp 25 9
all 26
imp 27 9
s 5
+ 29 3
v n3
* 23 31
s 32
= 30 33
imp 34 9
all 35
imp 36 9
v n4
* 3 33
+ 39 5
= 38 40
imp 41 9
all 42
imp 43 9
imp 44 9
imp 37 45
imp 46 9
v n8
* 5 48
s 49
+ 50 3
s 23
* 52 31
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 38 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 47 67
imp 28 68
all 69
all 70
s 31
+ 72 3
s 2
* 74 5
s 75
= 73 76
imp 77 9
all 78
imp 79 9
* 3 76
+ 81 31
= 13 82
imp 83 9
all 84
imp 85 9
imp 86 9
imp 80 87
imp 88 9
imp 89 9
imp 71 90
imp 91 9
imp 92 9
imp 22 93
imp 94 9
imp 95 9
all 96
imp 97 9
imp 98 9
all 99
imp 100 9
= 73 5
imp 102 9
all 103
imp 104 9
imp 101 105
all 106
s 38
+ 108 3
= 109 31
imp 110 9
all 111
imp 112 9
= 5 0
imp 113 114
+ 31 3
= 116 38
imp 117 9
all 118
imp 119 9
v n6
+ 121 31
v n7
= 122 123
v n12
= 24 125
imp 126 9
all 127
imp 128 9
* 23 5
s 130
+ 131 3
= 132 54
imp 133 9
all 134
imp 135 9
+ 59 130
= 38 137
imp 138 9
all 139
imp 140 9
imp 141 9
imp 136 142
imp 143 9
imp 47 144
imp 129 145
all 146
all 147
v n5
s 149
+ 150 3
v n10
s 152
* 153 5
s 154
= 151 155
imp 156 9
all 157
imp 158 9
* 3 155
+ 160 149
= 13 161
imp 162 9
all 163
imp 164 9
imp 165 9
imp 159 166
imp 167 9
imp 168 9
imp 148 169
imp 170 9
imp 171 9
imp 22 172
imp 173 9
imp 174 9
all 175
imp 176 9
imp 177 9
all 178
imp 179 9
v n11
= 24 181
imp 182 9
all 183
imp 184 9
imp 185 145
all 186
all 187
v n9
s 189
* 190 5
s 191
= 109 192
imp 193 9
all 194
imp 195 9
* 3 192
+ 197 38
= 13 198
imp 199 9
all 200
imp 201 9
imp 202 9
imp 196 203
imp 204 9
imp 205 9
imp 188 206
imp 207 9
imp 208 9
imp 22 209
imp 210 9
imp 211 9
all 212
imp 213 9
imp 214 9
all 215
imp 216 9
= 24 48
imp 218 9
all 219
imp 220 9
imp 221 145
all 222
all 223
s 121
* 225 5
s 226
= 73 227
imp 228 9
all 229
imp 230 9
* 3 227
+ 232 31
= 13 233
imp 234 9
all 235
imp 236 9
imp 237 9
imp 231 238
imp 239 9
imp 240 9
imp 224 241
imp 242 9
imp 243 9
imp 22 244
imp 245 9
imp 246 9
all 247
imp 248 9
imp 249 9
all 250
imp 251 9
* 5 3
* 253 149
= 254 13
imp 255 9
imp 252 256
imp 257 9
imp 258 9
imp 217 259
imp 260 9
imp 261 9
imp 180 262
imp 263 9
imp 264 9
imp 124 265
imp 266 9
imp 267 9
all 268
imp 269 9
imp 270 9
all 271
imp 272 9
imp 273 9
all 274
imp 275 9
imp 276 9
all 277
imp 278 9
imp 120 279
imp 280 9
imp 115 281
imp 282 9
= 4 149
imp 284 9
all 285
imp 286 9
= 253 121
imp 288 9
all 289
imp 290 9
= 3 1
imp 292 9
= 3 149
imp 293 294
imp 291 295
all 296
imp 297 9
imp 287 298
imp 299 9
+ 121 3
= 301 1
imp 302 9
all 303
imp 304 9
imp 305 114
= 13 0
imp 307 114
= 24 123
imp 309 9
all 310
imp 311 9
* 5 181
s 313
+ 314 3
= 315 54
imp 316 9
all 317
imp 318 9
+ 59 313
= 38 320
imp 321 9
all 322
imp 323 9
imp 324 9
imp 319 325
imp 326 9
imp 47 327
imp 312 328
all 329
all 330
* 150 5
s 332
= 73 333
imp 334 9
all 335
imp 336 9
* 3 333
+ 338 31
= 13 339
imp 340 9
all 341
imp 342 9
imp 343 9
imp 337 344
imp 345 9
imp 346 9
imp 331 347
imp 348 9
imp 349 9
imp 22 350
imp 351 9
imp 352 9
all 353
imp 354 9
imp 355 9
all 356
imp 357 9
* 3 5
= 359 31
imp 360 9
imp 358 361
imp 362 9
imp 363 9
all 364
imp 365 9
= 4 121
imp 367 9
all 368
imp 369 9
imp 307 9
* 121 3
= 372 5
imp 373 9
all 374
imp 375 9
imp 376 9
imp 371 377
imp 370 378
imp 379 9
imp 366 380
imp 381 9
imp 382 9
imp 308 383
imp 384 9
imp 385 9
imp 306 386
imp 387 9
imp 388 9
all 389
imp 390 9
imp 300 391
imp 300 9
= 3 0
imp 393 394
imp 395 9
imp 392 396
imp 397 9
+ 5 3
= 399 1
imp 400 9
all 401
imp 402 9
imp 398 403
imp 283 404
all 405
all 406
imp 107 407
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
* 51 5
s 248
= 247 249
imp 250 89
all 251
imp 252 89
* 1 249
+ 254 51
= 17 255
imp 256 89
all 257
imp 258 89
imp 259 89
imp 253 260
imp 261 89
= 184 0
imp 263 89
all 264
imp 265 89
* 183 127
s 267
= 7 268
imp 269 89
all 270
imp 271 89
* 1 268
+ 273 5
= 142 274
imp 275 89
all 276
imp 277 89
imp 278 89
imp 272 279
imp 280 89
v n5
* 5 282
s 283
+ 284 1
s 183
* 286 127
s 287
= 285 288
imp 289 89
all 290
imp 291 89
* 1 288
+ 293 283
= 142 294
imp 295 89
all 296
imp 297 89
imp 298 89
imp 292 299
imp 300 89
imp 281 301
imp 266 302
all 303
all 304
imp 262 89
imp 305 306
imp 307 89
imp 308 89
imp 262 309
imp 310 89
imp 311 89
all 312
imp 313 89
imp 314 89
all 315
imp 316 89
all 317
+ 51 1
= 319 6
imp 320 89
all 321
imp 322 89
all 323
= 319 17
imp 325 89
all 326
imp 327 89
= 319 5
imp 329 89
all 330
imp 331 89
= 319 69
imp 333 89
all 334
imp 335 89
imp 332 336
imp 328 337
all 338
all 339
* 127 1
= 341 17
imp 342 89
all 343
imp 344 89
= 341 69
imp 346 89
all 347
imp 348 89
imp 345 349
all 350
all 351
all 352
imp 188 123
all 354
all 355
= 25 69
imp 357 89
all 358
imp 359 89
imp 332 360
all 361
all 362
= 8 127
imp 364 89
all 365
imp 366 89
= 59 17
imp 368 89
all 369
imp 370 89
imp 367 371
imp 332 372
all 373
imp 136 89
imp 374 375
imp 376 89
imp 377 89
imp 332 378
imp 379 89
imp 380 89
all 381
imp 382 89
all 383
all 384
s 127
= 7 386
imp 387 89
all 388
imp 389 89
* 386 1
+ 391 5
= 392 17
imp 393 89
all 394
imp 395 89
imp 396 89
imp 390 397
imp 398 89
imp 399 89
all 400
imp 401 89
all 402
all 403
* 268 1
+ 405 5
= 406 142
imp 407 89
all 408
imp 409 89
imp 410 89
imp 272 411
imp 412 89
imp 413 281
all 414
all 415
all 416
all 417
imp 281 89
all 419
imp 420 89
all 421
all 422
all 423
imp 332 212
all 425
* 5 5
* 5 427
s 428
= 58 429
imp 430 89
all 431
imp 432 89
imp 332 433
all 434
* 127 17
* 436 59
* 163 70
= 437 438
all 439
all 440
all 441
all 442
= 319 142
imp 444 89
all 445
imp 446 89
= 8 142
imp 448 89
all 449
imp 450 89
= 59 282
imp 452 89
all 453
imp 454 89
imp 451 455
imp 332 456
all 457
= 25 127
imp 459 89
all 460
imp 461 89
= 7 17
imp 463 89
all 464
imp 465 89
* 183 282
s 467
* 468 5
* 386 282
s 470
* 471 1
s 472
= 469 473
imp 474 89
all 475
imp 476 89
imp 477 89
all 478
imp 479 89
imp 466 480
imp 462 481
imp 458 482
imp 447 483
all 484
all 485
all 486
all 487
s 70
* 5 489
+ 490 1
* 17 491
s 492
s 69
* 494 489
= 493 495
all 496
all 497
all 498
= 59 127
imp 500 89
all 501
imp 502 89
imp 219 503
imp 332 504
all 505
= 7 127
imp 507 89
all 508
imp 509 89
* 6 142
s 511
* 512 1
* 386 142
s 514
* 515 17
s 516
= 513 517
imp 518 89
all 519
imp 520 89
imp 510 521
all 522
imp 523 89
all 524
imp 525 89
imp 506 526
imp 328 527
all 528
all 529
s 391
+ 436 5
* 531 532
+ 17 533
* 1 532
+ 535 17
* 536 386
+ 537 5
= 534 538
all 539
all 540
all 541
all 542
= 184 515
imp 544 89
all 545
imp 546 89
* 1 515
+ 548 17
= 282 549
imp 550 89
all 551
imp 552 89
imp 553 89
imp 547 554
imp 555 89
* 515 1
= 557 5
imp 558 89
all 559
imp 560 89
+ 282 5
= 562 549
imp 563 89
all 564
imp 565 89
imp 566 89
imp 547 567
imp 568 89
imp 561 569
imp 556 570
all 571
all 572
all 573
all 574
all 575
= 319 127
imp 577 89
all 578
imp 579 89
= 59 142
imp 581 89
all 582
imp 583 89
imp 367 584
imp 332 585
all 586
= 5 549
imp 588 89
all 589
imp 590 89
imp 591 89
imp 547 592
imp 593 89
= 184 282
imp 595 89
all 596
imp 597 89
v n6
* 183 599
s 600
= 7 601
imp 602 89
all 603
imp 604 89
v n7
* 1 601
+ 607 5
= 606 608
imp 609 89
all 610
imp 611 89
imp 612 89
imp 605 613
imp 614 89
= 127 608
imp 616 89
all 617
imp 618 89
imp 619 89
imp 605 620
imp 621 89
imp 615 622
imp 598 623
all 624
all 625
imp 626 89
imp 594 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 367 632
imp 587 633
imp 580 634
all 635
all 636
all 637
all 638
imp 281 451
all 640
all 641
all 642
all 643
imp 215 466
all 645
all 646
s 142
+ 648 1
s 282
= 649 650
imp 651 89
all 652
imp 653 89
* 648 5
+ 655 127
= 656 282
* 648 1
+ 658 17
= 659 282
imp 660 219
imp 657 661
imp 654 662
all 663
all 664
all 665
all 666
all 667
all 668
= 184 386
imp 670 89
all 671
imp 672 89
+ 391 17
= 674 142
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
= 392 142
imp 682 89
all 683
imp 684 89
imp 685 89
imp 390 686
imp 687 89
imp 688 119
imp 681 689
all 690
all 691
all 692
all 693
imp 281 413
all 695
all 696
all 697
all 698
= 7 515
imp 700 89
all 701
imp 702 89
+ 548 5
= 282 704
imp 705 89
all 706
imp 707 89
imp 708 89
imp 703 709
imp 710 89
imp 711 119
imp 556 712
all 713
all 714
all 715
all 716
all 717
= 143 5
imp 719 89
all 720
imp 721 89
* 183 142
s 723
= 7 724
imp 725 89
all 726
imp 727 89
* 1 724
+ 729 5
= 127 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 728 735
imp 736 89
imp 615 737
imp 598 738
all 739
all 740
imp 741 89
all 742
imp 743 89
imp 722 744
imp 374 745
imp 332 746
all 747
all 748
all 749
all 750
+ 386 1
s 655
= 752 753
imp 754 89
all 755
imp 756 89
* 1 753
+ 758 127
= 17 759
imp 760 89
all 761
imp 762 89
imp 763 89
imp 757 764
imp 765 89
= 184 599
imp 767 89
all 768
imp 769 89
* 183 606
s 771
= 7 772
imp 773 89
all 774
imp 775 89
v n8
* 1 772
+ 778 5
= 777 779
imp 780 89
all 781
imp 782 89
imp 783 89
imp 776 784
imp 785 89
imp 786 281
imp 770 787
all 788
all 789
imp 790 89
imp 766 791
imp 792 89
imp 793 89
all 794
imp 795 89
imp 796 89
all 797
imp 798 89
all 799
all 800
all 801
all 802
* 183 777
s 804
= 7 805
imp 806 89
all 807
imp 808 89
v n9
* 1 805
+ 811 5
= 810 812
imp 813 89
all 814
imp 815 89
imp 816 89
imp 809 817
imp 818 89
imp 819 615
imp 598 820
all 821
all 822
= 184 127
imp 824 89
all 825
imp 826 89
= 282 730
imp 828 89
all 829
imp 830 89
imp 831 89
imp 728 832
imp 833 89
imp 834 615
imp 827 835
imp 823 836
all 837
all 838
all 839
all 840
all 841
all 842
all 843
* 5 606
s 845
+ 846 1
= 847 288
imp 848 89
all 849
imp 850 89
+ 293 845
= 142 852
imp 853 89
all 854
imp 855 89
imp 856 89
imp 851 857
imp 858 89
imp 281 859
imp 770 860
all 861
all 862
imp 766 89
imp 863 864
imp 865 89
imp 866 89
imp 262 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 872 89
all 873
imp 874 89
s 599
= 184 876
imp 877 89
all 878
imp 879 89
imp 880 860
all 881
all 882
* 127 282
s 884
+ 885 1
s 648
* 887 5
s 888
= 886 889
imp 890 89
all 891
imp 892 89
* 1 889
+ 894 884
= 17 895
imp 896 89
all 897
imp 898 89
imp 899 89
imp 893 900
imp 901 89
imp 902 89
imp 883 903
imp 904 89
imp 905 89
imp 262 906
imp 907 89
imp 908 89
all 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 875 914
all 915
all 916
all 917
imp 875 89
all 919
imp 920 89
all 921
all 922
= 25 51
imp 924 89
all 925
imp 926 89
= 0 0
imp 927 928
imp 206 928
= 247 17
imp 931 89
all 932
imp 933 89
imp 266 860
all 935
all 936
= 752 249
imp 938 89
all 939
imp 940 89
+ 254 127
= 17 942
imp 943 89
all 944
imp 945 89
imp 946 89
imp 941 947
imp 948 89
imp 949 89
imp 937 950
imp 951 89
imp 952 89
imp 262 953
imp 954 89
imp 955 89
all 956
imp 957 89
imp 958 89
all 959
imp 960 89
* 5 127
= 184 962
imp 963 89
all 964
imp 965 89
imp 966 89
imp 219 967
imp 968 89
imp 969 89
imp 961 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 332 975
imp 934 976
imp 977 89
imp 930 978
imp 979 89
imp 980 89
imp 929 981
imp 982 89
imp 466 983
all 984
all 985
= 247 127
imp 987 89
all 988
imp 989 89
= 128 51
imp 991 89
all 992
imp 993 89
imp 994 206
= 5 0
imp 996 206
* 5 777
s 998
+ 999 1
= 1000 288
imp 1001 89
all 1002
imp 1003 89
+ 293 998
= 142 1005
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
imp 1004 1010
imp 1011 89
imp 281 1012
imp 770 1013
all 1014
all 1015
imp 1016 864
imp 1017 89
imp 1018 89
imp 262 1019
imp 1020 89
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
* 5 142
= 752 1028
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
imp 367 1033
imp 1034 89
imp 1035 89
imp 1027 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
imp 328 1041
imp 990 1042
imp 1043 89
imp 997 1044
imp 1045 89
imp 1046 89
imp 995 1047
imp 1048 89
imp 1049 1041
imp 328 1050
imp 990 1051
all 1052
all 1053
all 1054
imp 201 89
imp 1056 219
all 1057
all 1058
= 247 142
imp 1060 89
all 1061
imp 1062 89
= 143 51
imp 1064 89
all 1065
imp 1066 89
imp 1067 996
= 17 0
imp 1069 996
= 184 606
imp 1071 89
all 1072
imp 1073 89
* 5 810
s 1075
+ 1076 1
= 1077 288
imp 1078 89
all 1079
imp 1080 89
+ 293 1075
= 142 1082
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
imp 1081 1087
imp 1088 89
imp 281 1089
imp 1074 1090
all 1091
all 1092
* 650 5
s 1094
= 752 1095
imp 1096 89
all 1097
imp 1098 89
* 1 1095
+ 1100 127
= 17 1101
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
imp 1099 1106
imp 1107 89
imp 1108 89
imp 1093 1109
imp 1110 89
imp 1111 89
imp 262 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
= 649 283
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
imp 451 1125
imp 1126 89
imp 1127 89
imp 1120 1128
imp 1129 89
imp 1130 89
all 1131
imp 1132 89
imp 580 1133
imp 1063 1134
imp 1135 89
imp 1070 1136
imp 1137 89
imp 1138 89
imp 1068 1139
imp 1140 89
imp 1032 1141
imp 367 1142
imp 1027 1143
imp 580 1144
imp 1063 1145
all 1146
all 1147
all 1148
all 1149
* 5 599
s 1151
+ 1152 1
= 1153 288
imp 1154 89
all 1155
imp 1156 89
+ 293 1151
= 142 1158
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
imp 1157 1163
imp 1164 89
imp 281 1165
imp 266 1166
all 1167
all 1168
imp 1169 950
imp 1170 89
imp 1171 89
imp 262 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
imp 1177 89
all 1178
imp 1179 89
= 1 51
imp 1180 1181
all 1182
all 1183
= 752 889
imp 1185 89
all 1186
imp 1187 89
+ 894 127
= 17 1189
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
imp 1188 1194
imp 1195 89
imp 1196 89
imp 883 1197
imp 1198 89
imp 1199 89
imp 262 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1074 1013
all 1209
all 1210
imp 1211 1109
imp 1212 89
imp 1213 89
imp 262 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
all 1220
imp 1221 89
* 1 127
= 5 1223
imp 1224 89
imp 1222 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
imp 1208 1230
all 1231
all 1232
all 1233
imp 875 332
all 1235
all 1236
imp 332 1237
all 1238
= 649 127
imp 1240 89
all 1241
imp 1242 89
s 161
+ 1244 1
= 1245 163
imp 1246 89
all 1247
imp 1248 89
imp 123 1249
imp 328 1250
imp 1243 1251
all 1252
all 1253
all 1254
all 1255
imp 994 996
imp 206 996
= 184 1028
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
imp 219 1263
imp 1264 89
imp 1265 89
imp 1222 1266
imp 1267 89
imp 1268 89
all 1269
imp 1270 89
imp 332 1271
imp 990 1272
imp 1273 89
imp 1258 1274
imp 1275 89
imp 1276 89
imp 1257 1277
imp 1278 89
imp 875 1279
imp 990 1280
all 1281
all 1282
all 1283
= 247 5
imp 1285 89
all 1286
imp 1287 89
= 6 0
imp 1289 206
= 319 183
imp 1291 89
all 1292
imp 1293 89
= 8 386
imp 1295 89
all 1296
imp 1297 89
s 386
+ 1299 1
= 1300 1028
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
imp 1298 1305
imp 1306 89
imp 1307 89
imp 1027 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
imp 1294 1313
imp 990 1314
imp 1315 89
imp 1290 1316
imp 1317 89
imp 1318 89
imp 995 1319
imp 1320 89
imp 1321 89
all 1322
imp 1323 89
all 1324
imp 1288 1325
all 1326
= 8 51
imp 1328 89
all 1329
imp 1330 89
imp 1331 928
imp 928 928
= 319 0
imp 1334 89
all 1335
imp 1336 89
imp 231 89
all 1338
imp 1339 89
* 5 17
= 319 1341
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
imp 1340 1346
imp 1347 89
imp 1348 89
imp 1180 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
imp 1337 1354
imp 1288 1355
imp 1356 89
imp 1333 1357
imp 1358 89
imp 1359 89
imp 1332 1360
imp 1361 89
all 1362
imp 927 983
all 1364
all 1365
imp 1049 89
all 1367
imp 1368 89
all 1369
all 1370
imp 1181 89
= 1 5
imp 1372 1373
imp 371 1374
all 1375
imp 1376 89
imp 1288 1377
imp 1378 89
imp 1379 89
= 1 17
imp 1372 1381
imp 503 1382
all 1383
imp 1384 89
imp 934 1385
imp 1386 89
= 127 0
imp 1388 996
= 64 142
imp 1390 89
imp 1222 1391
imp 1392 89
imp 1393 89
all 1394
imp 1395 89
imp 1388 89
= 341 5
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
imp 1397 1402
imp 990 1403
imp 1404 89
imp 1396 1405
imp 1406 89
imp 1407 89
imp 1389 1408
imp 1409 89
imp 1410 89
imp 1257 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
imp 1387 1416
imp 1387 89
imp 1418 206
imp 1419 89
imp 1417 1420
imp 1421 89
imp 1422 206
all 1423
imp 1380 1424
all 1425
all 1426
imp 928 996
= 64 0
imp 1429 89
imp 1222 1430
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
imp 928 89
imp 1436 1402
imp 990 1437
imp 1438 89
imp 1435 1439
imp 1440 89
imp 1441 89
imp 1428 1442
imp 1443 89
imp 1444 89
imp 1257 1445
imp 1446 89
imp 1447 996
all 1448
all 1449
all 1450
imp 1447 89
all 1452
imp 1453 89
imp 1454 206
all 1455
all 1456
imp 1387 1454
imp 1458 1420
imp 1459 89
imp 1460 206
all 1461
all 1462
= 752 17
imp 1464 89
all 1465
imp 1466 89
imp 1467 206
+ 282 127
= 1469 599
v n11
= 184 1471
imp 1472 89
all 1473
imp 1474 89
* 183 5
s 1476
+ 1477 1
= 1478 288
imp 1479 89
all 1480
imp 1481 89
+ 293 1476
= 142 1483
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
imp 1482 1488
imp 1489 89
imp 281 1490
imp 1475 1491
all 1492
all 1493
+ 650 1
s 810
* 1496 5
s 1497
= 1495 1498
imp 1499 89
all 1500
imp 1501 89
* 1 1498
+ 1503 282
= 17 1504
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
imp 1502 1509
imp 1510 89
imp 1511 89
imp 1494 1512
imp 1513 89
imp 1514 89
imp 262 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
v n10
= 184 1524
imp 1525 89
all 1526
imp 1527 89
imp 1528 1491
all 1529
all 1530
s 777
* 1532 5
s 1533
= 649 1534
imp 1535 89
all 1536
imp 1537 89
* 1 1534
+ 1539 142
= 17 1540
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
imp 1538 1545
imp 1546 89
imp 1547 89
imp 1531 1548
imp 1549 89
imp 1550 89
imp 262 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
= 184 777
imp 1560 89
all 1561
imp 1562 89
imp 1563 1491
all 1564
all 1565
* 876 5
s 1567
= 752 1568
imp 1569 89
all 1570
imp 1571 89
* 1 1568
+ 1573 127
= 17 1574
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
imp 1572 1579
imp 1580 89
imp 1581 89
imp 1566 1582
imp 1583 89
imp 1584 89
imp 262 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
* 59 142
= 1594 17
imp 1595 89
imp 1593 1596
imp 1597 89
imp 1598 89
imp 1559 1599
imp 1600 89
imp 1601 89
imp 1523 1602
imp 1603 89
imp 1604 89
imp 1470 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 462 1619
imp 1620 89
imp 1468 1621
imp 1622 89
imp 1623 206
imp 1467 1624
all 1625
all 1626
all 1627
all 1624
imp 201 1629
all 1630
all 1631
imp 266 1491
all 1633
all 1634
imp 1635 306
imp 1636 89
imp 1637 89
imp 262 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
imp 770 1491
all 1647
all 1648
imp 1649 864
imp 1650 89
imp 1651 89
imp 262 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 880 1491
all 1661
all 1662
* 648 127
s 1664
+ 1665 1
= 1666 889
imp 1667 89
all 1668
imp 1669 89
+ 894 1664
= 17 1671
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
imp 1670 1676
imp 1677 89
imp 1678 89
imp 1663 1679
imp 1680 89
imp 1681 89
imp 262 1682
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
imp 1660 1690
all 1691
all 1692
imp 1660 89
all 1694
imp 1695 89
all 1696
= 64 127
imp 1698 89
imp 1120 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
imp 1069 89
* 142 1
= 1706 5
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
imp 1705 1711
imp 1063 1712
imp 1713 89
imp 1704 1714
imp 1715 89
imp 1716 89
imp 1070 1717
imp 1718 89
imp 1719 89
imp 1068 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
all 1728
all 1729
imp 1422 89
all 1731
imp 1732 89
all 1733
all 1734
= 70 5
imp 1736 89
all 1737
imp 1738 89
imp 1739 1401
imp 345 1740
all 1741
all 1742
all 1743
= 649 1095
imp 1745 89
all 1746
imp 1747 89
+ 1100 142
= 17 1749
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
imp 1748 1754
imp 1755 89
imp 1756 89
imp 1211 1757
imp 1758 89
imp 1759 89
imp 262 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1222 119
imp 1768 1769
all 1770
all 1771
all 1772
all 1773
imp 770 1090
all 1775
all 1776
imp 1777 864
imp 1778 89
imp 1779 89
imp 262 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
+ 777 599
= 184 1789
imp 1790 89
all 1791
imp 1792 89
imp 1793 1090
all 1794
all 1795
* 282 127
s 1797
+ 1798 1
+ 599 142
s 1800
* 1801 5
s 1802
= 1799 1803
imp 1804 89
all 1805
imp 1806 89
* 1 1803
+ 1808 1797
= 17 1809
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
imp 1807 1814
imp 1815 89
imp 1816 89
imp 1796 1817
imp 1818 89
imp 1819 89
imp 262 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
imp 1788 1828
all 1829
all 1830
imp 875 1831
all 1832
all 1833
all 1834
imp 1563 1090
all 1836
all 1837
= 649 1568
imp 1839 89
all 1840
imp 1841 89
+ 1573 142
= 17 1843
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
imp 1842 1848
imp 1849 89
imp 1850 89
imp 1838 1851
imp 1852 89
imp 1853 89
imp 262 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1120 1739
imp 1862 1863
imp 147 1864
all 1865
all 1866
all 1867
all 1868
all 1869
* 436 1
= 1871 163
imp 1872 89
all 1873
imp 1874 89
imp 1875 1739
imp 1705 1876
all 1877
all 1878
all 1879
= 247 282
imp 1881 89
all 1882
imp 1883 89
* 5 1524
s 1885
+ 1886 1
= 1887 288
imp 1888 89
all 1889
imp 1890 89
+ 293 1885
= 142 1892
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
imp 1891 1897
imp 1898 89
imp 281 1899
imp 1074 1900
all 1901
all 1902
imp 1903 1109
imp 1904 89
imp 1905 89
imp 262 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
imp 1914 1698
all 1915
* 282 1
= 1917 5
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
= 184 810
imp 1923 89
all 1924
imp 1925 89
imp 1926 1900
all 1927
all 1928
s 606
* 1930 5
s 1931
= 752 1932
imp 1933 89
all 1934
imp 1935 89
* 1 1932
+ 1937 127
= 17 1938
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
imp 1936 1943
imp 1944 89
imp 1945 89
imp 1929 1946
imp 1947 89
imp 1948 89
imp 262 1949
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1957 584
all 1958
= 143 17
imp 1960 89
all 1961
imp 1962 89
imp 1959 1963
imp 1963 1959
imp 1965 89
imp 1964 1966
imp 1967 89
imp 1922 1968
imp 1916 1969
imp 1705 1970
imp 1884 1971
all 1972
all 1973
all 1974
all 1975
all 1976
+ 282 1
= 1978 51
imp 1979 89
all 1980
imp 1981 89
imp 1982 1069
imp 1388 1069
imp 1563 1900
all 1985
all 1986
imp 1987 1582
imp 1988 89
imp 1989 89
imp 262 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
* 1 17
= 1999 142
imp 2000 89
imp 1998 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
= 1917 17
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
imp 1397 2011
imp 1884 2012
imp 2013 89
imp 2006 2014
imp 2015 89
imp 2016 89
imp 1984 2017
imp 2018 89
imp 2019 89
imp 1983 2020
imp 2021 89
imp 1120 1698
imp 2022 2023
all 2024
all 2025
all 2026
all 2027
all 2028
all 2023
imp 1722 2030
all 2031
all 2032
all 2033
all 2034
imp 1722 1713
all 2036
all 2037
all 2038
all 2039
imp 1120 584
all 2041
imp 1722 2042
all 2043
all 2044
all 2045
all 2046
imp 1722 1068
all 2048
all 2049
all 2050
all 2051
+ 599 1
= 2053 51
imp 2054 89
all 2055
imp 2056 89
imp 2057 1388
= 142 0
imp 2059 1388
* 5 1471
s 2061
+ 2062 1
= 2063 288
imp 2064 89
all 2065
imp 2066 89
+ 293 2061
= 142 2068
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
imp 2067 2073
imp 2074 89
imp 281 2075
imp 1926 2076
all 2077
all 2078
imp 2079 1946
imp 2080 89
imp 2081 89
imp 262 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
= 1223 282
imp 2091 89
imp 2090 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
= 247 599
imp 2098 89
all 2099
imp 2100 89
imp 2059 89
* 599 1
= 2103 127
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
imp 2102 2108
imp 2101 2109
imp 2110 89
imp 2097 2111
imp 2112 89
imp 2113 89
imp 2060 2114
imp 2115 89
imp 2116 89
imp 2058 2117
imp 2118 89
imp 2057 996
imp 2059 996
imp 1074 2076
all 2122
all 2123
imp 2124 1109
imp 2125 89
imp 2126 89
imp 262 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
= 64 282
imp 2136 89
imp 2135 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
= 2103 5
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
imp 2102 2147
imp 2101 2148
imp 2149 89
imp 2142 2150
imp 2151 89
imp 2152 89
imp 2121 2153
imp 2154 89
imp 2155 89
imp 2120 2156
imp 2157 89
= 127 5
imp 2158 2159
imp 2119 2160
all 2161
all 2162
all 2163
all 2164
all 2165
all 2166
imp 2158 89
all 2168
imp 2169 89
imp 2170 1381
all 2171
imp 1722 2172
all 2173
all 2174
all 2175
all 2176
imp 1340 206
all 2178
imp 371 371
imp 102 2180
all 2181
imp 2182 89
imp 92 2183
imp 2184 89
imp 2185 89
imp 102 2186
imp 2187 89
all 2188
+ 69 1
= 2190 127
imp 2191 89
imp 510 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 332 2200
all 2201
all 2202
= 1 127
imp 1069 2204
+ 341 5
= 2206 142
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
imp 510 2211
imp 2212 89
imp 580 2213
imp 2214 89
imp 2205 2215
imp 2216 89
imp 2194 2217
all 2218
all 2219
all 2220
all 2221
imp 996 1381
+ 70 5
= 2224 127
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
imp 466 2229
imp 2230 89
imp 328 2231
imp 2232 89
imp 2223 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
all 2238
all 2239
imp 503 371
imp 584 2241
all 2242
imp 2243 89
imp 371 2244
imp 2245 89
imp 2246 89
imp 503 2247
imp 2248 89
imp 584 371
imp 503 2250
all 2251
imp 2252 89
imp 503 2253
imp 2254 89
imp 2255 89
imp 371 2256
imp 2257 89
imp 2249 2258
all 2259
all 2260
all 2261
= 341 18
imp 2263 89
all 2264
imp 2265 89
imp 2266 1401
imp 345 2267
all 2268
all 2269
all 2270
imp 2266 345
imp 1401 2272
all 2273
all 2274
all 2275
+ 17 163
+ 0 341
= 2277 2278
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2285 1739
all 2286
all 2287
* 282 5
+ 142 2289
+ 127 1917
= 2290 2291
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
+ 127 2289
+ 17 1917
= 2299 2300
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
= 2290 2300
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 2307 2314
imp 2298 2315
all 2316
all 2317
all 2318
all 2319
* 142 5
+ 127 2321
+ 17 1706
= 2322 2323
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
+ 17 2321
+ 127 1706
= 2331 2332
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
all 2337
imp 2338 89
imp 2330 2339
all 2340
all 2341
all 2342
= 1706 127
imp 2344 89
all 2345
imp 2346 89
imp 2330 2307
imp 2347 2348
all 2349
all 2350
all 2351
all 2352
imp 1739 2285
all 2354
all 2355
imp 455 371
imp 584 2357
all 2358
imp 2359 89
imp 584 2360
imp 2361 89
imp 2362 89
imp 503 2363
imp 2364 89
imp 503 2357
all 2366
imp 2367 89
imp 584 2368
imp 2369 89
imp 2370 89
imp 371 2371
imp 2372 89
imp 2365 2373
imp 2298 2374
all 2375
all 2376
all 2377
all 2378
= 7 142
imp 2380 89
all 2381
imp 2382 89
+ 436 1
= 2384 142
imp 2385 89
imp 2383 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 580 2391
imp 2392 89
imp 1070 2393
imp 2394 89
imp 2194 2395
all 2396
all 2397
all 2398
all 2399
imp 328 2197
imp 2401 89
imp 997 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
all 2407
all 2408
= 752 282
imp 2410 89
all 2411
imp 2412 89
* 142 127
+ 2414 17
= 2415 282
imp 2416 89
imp 2413 2417
imp 2418 89
= 7 282
imp 2420 89
all 2421
imp 2422 89
+ 2321 1
= 2424 282
imp 2425 89
imp 2423 2426
imp 2427 89
= 17 1
imp 2429 89
imp 2159 2430
imp 2431 89
imp 2428 2432
imp 2419 2433
all 2434
all 2435
all 2436
all 2437
all 2438
all 2439
imp 2217 2194
imp 2395 2441
imp 580 2442
all 2443
all 2444
all 2445
all 2446
imp 2217 2191
imp 2395 2448
all 2449
all 2450
all 2451
all 2452
+ 142 341
= 2277 2454
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 2235 2461
all 2462
all 2463
all 2464
= 5 17
imp 1388 2466
= 184 142
imp 2468 89
all 2469
imp 2470 89
+ 1706 17
= 2472 127
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
imp 2471 2477
imp 2478 89
imp 447 2479
imp 2480 89
imp 2467 2481
imp 2482 89
imp 455 2250
all 2484
imp 2485 89
imp 503 2486
imp 2487 89
imp 2488 89
imp 584 2489
imp 2490 89
imp 2373 2491
imp 2483 2492
all 2493
all 2494
all 2495
all 2496
imp 2249 89
all 2498
imp 2499 89
imp 462 2500
all 2501
all 2502
all 2503
all 2500
all 2505
imp 1739 1875
all 2507
all 2508
all 2509
= 341 282
imp 2511 89
all 2512
imp 2513 89
= 341 142
imp 2515 89
all 2516
imp 2517 89
= 59 599
imp 2519 89
all 2520
imp 2521 89
imp 455 584
imp 2522 2523
all 2524
imp 2525 89
imp 2518 2526
imp 2527 89
imp 2528 89
imp 2514 2529
imp 2530 89
* 17 282
= 59 2532
imp 2533 89
all 2534
imp 2535 89
* 17 142
= 59 2537
imp 2538 89
all 2539
imp 2540 89
* 17 127
= 59 2542
imp 2543 89
all 2544
imp 2545 89
imp 2541 2546
imp 2536 2547
imp 2531 2548
all 2549
all 2550
all 2551
all 2552
all 2553
imp 119 1739
all 2555
all 2556
imp 371 1181
imp 503 2558
all 2559
= 55 17
imp 2561 89
all 2562
imp 2563 89
= 59 51
imp 2565 89
all 2566
imp 2567 89
imp 371 2568
imp 503 2569
all 2570
imp 2571 89
imp 97 2572
imp 2573 89
imp 2574 89
imp 2564 2575
imp 2576 89
imp 2560 2577
all 2578
all 2579
imp 503 1181
imp 371 2581
all 2582
= 59 436
imp 2584 89
all 2585
imp 2586 89
imp 2587 503
imp 503 2587
imp 2589 89
imp 2588 2590
imp 2591 89
imp 2583 2592
all 2593
all 2594
all 2595
imp 584 1181
imp 371 2597
all 2598
imp 2587 371
imp 371 2587
imp 2601 89
imp 2600 2602
imp 2603 89
imp 2599 2604
all 2605
all 2606
all 2607
imp 1372 2204
imp 584 2609
all 2610
imp 2611 89
imp 990 2612
imp 2613 89
imp 345 89
imp 349 89
imp 1402 2616
imp 2615 2617
imp 2614 2618
all 2619
all 2620
all 2621
= 247 606
imp 2623 89
all 2624
imp 2625 89
= 59 777
imp 2627 89
all 2628
imp 2629 89
= 1 606
imp 1372 2631
imp 2630 2632
all 2633
imp 2634 89
imp 2626 2635
imp 2636 89
= 282 0
imp 2638 89
+ 606 1
= 2640 51
imp 2641 89
all 2642
imp 2643 89
imp 2644 1388
imp 2638 1388
v n12
* 5 2647
s 2648
+ 2649 1
= 2650 288
imp 2651 89
all 2652
imp 2653 89
+ 293 2648
= 142 2655
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
imp 2654 2660
imp 2661 89
imp 281 2662
imp 1926 2663
all 2664
all 2665
imp 2666 1946
imp 2667 89
imp 2668 89
imp 262 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
= 1999 599
imp 2678 89
imp 2677 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
* 606 1
= 2685 17
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
imp 2639 2690
imp 2626 2691
imp 2692 89
imp 2684 2693
imp 2694 89
imp 2695 89
imp 2646 2696
imp 2697 89
imp 2698 89
imp 2645 2699
imp 2700 89
imp 2644 1069
imp 2059 1069
imp 1563 2663
all 2704
all 2705
imp 2706 1582
imp 2707 89
imp 2708 89
imp 262 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 2137
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
= 2685 5
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
imp 2102 2727
imp 2626 2728
imp 2729 89
imp 2722 2730
imp 2731 89
imp 2732 89
imp 2703 2733
imp 2734 89
imp 2735 89
imp 2702 2736
imp 2737 89
+ 127 17
= 2739 0
imp 2644 2740
* 282 142
= 2742 0
imp 2743 2740
+ 810 777
= 184 2745
imp 2746 89
all 2747
imp 2748 89
imp 2749 2663
all 2750
all 2751
+ 606 599
s 2753
* 2754 5
s 2755
= 752 2756
imp 2757 89
all 2758
imp 2759 89
* 1 2756
+ 2761 127
= 17 2762
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
imp 2760 2767
imp 2768 89
imp 2769 89
imp 2752 2770
imp 2771 89
imp 2772 89
imp 262 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
* 1 69
* 599 282
= 2782 2783
imp 2784 89
imp 2781 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2743 89
= 2685 69
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
imp 2791 2796
imp 2626 2797
imp 2798 89
imp 2790 2799
imp 2800 89
imp 2801 89
imp 2744 2802
imp 2803 89
imp 2804 89
imp 2741 2805
imp 2806 89
imp 2738 2807
imp 2701 2808
imp 2102 2809
imp 2639 2810
imp 2637 2811
all 2812
all 2813
all 2814
all 2815
all 2816
all 2817
all 2818
imp 996 89
imp 2743 1388
= 64 2783
imp 2822 89
imp 2677 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2791 2727
imp 2626 2829
imp 2830 89
imp 2828 2831
imp 2832 89
imp 2833 89
imp 2821 2834
imp 2835 89
imp 2836 89
imp 2645 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2638 1069
= 64 599
imp 2844 89
imp 2717 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2639 2727
imp 2626 2851
imp 2852 89
imp 2850 2853
imp 2854 89
imp 2855 89
imp 2843 2856
imp 2857 89
imp 2858 89
imp 2702 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
imp 2644 996
imp 1074 2663
all 2866
all 2867
imp 2868 1109
imp 2869 89
imp 2870 89
imp 262 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 2137
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2884 2730
imp 2885 89
imp 2886 89
imp 2121 2887
imp 2888 89
imp 2889 89
imp 2865 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
= 17 8
imp 2895 2896
imp 2864 2897
imp 2842 2898
all 2899
all 2900
all 2901
imp 207 2902
imp 2820 2903
imp 2614 2904
all 2905
all 2906
all 2907
= 59 606
imp 2909 89
all 2910
imp 2911 89
= 1 599
imp 1372 2913
imp 2912 2914
all 2915
imp 2916 89
imp 2101 2917
imp 2918 89
imp 2919 2842
imp 2919 89
imp 2921 1069
imp 2922 89
imp 2920 2923
imp 2924 89
imp 2919 2864
imp 2921 996
imp 2927 89
imp 2926 2928
imp 2929 89
imp 2919 2895
imp 2921 206
imp 2932 89
imp 2931 2933
imp 2934 89
imp 2935 2896
imp 2930 2936
imp 2925 2937
all 2938
all 2939
all 2940
imp 207 2941
imp 2820 2942
all 2943
all 2944
all 2945
imp 1635 950
imp 2947 89
imp 2948 89
imp 262 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 2957 1181
all 2958
imp 1663 1197
imp 2960 89
imp 2961 89
imp 262 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 1074 1491
all 2971
all 2972
imp 2973 1109
imp 2974 89
imp 2975 89
imp 262 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
* 183 1
= 5 2985
imp 2986 89
imp 2984 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 2970 2992
all 2993
all 2994
imp 1660 332
all 2996
all 2997
imp 2973 1757
imp 2999 89
imp 3000 89
imp 262 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 2984 119
imp 3009 3010
all 3011
all 3012
all 3013
+ 1930 1
= 3015 599
imp 3016 89
all 3017
imp 3018 89
imp 3019 2059
= 2053 606
imp 3021 89
all 3022
imp 3023 89
+ 810 127
= 3025 1524
v n15
= 184 3027
imp 3028 89
all 3029
imp 3030 89
imp 3031 1491
all 3032
all 3033
v n13
s 3035
* 3036 5
s 3037
= 1495 3038
imp 3039 89
all 3040
imp 3041 89
* 1 3038
+ 3043 282
= 17 3044
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
imp 3042 3049
imp 3050 89
imp 3051 89
imp 3034 3052
imp 3053 89
imp 3054 89
imp 262 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
v n14
= 184 3064
imp 3065 89
all 3066
imp 3067 89
imp 3068 1491
all 3069
all 3070
s 2647
* 3072 5
s 3073
= 649 3074
imp 3075 89
all 3076
imp 3077 89
* 1 3074
+ 3079 142
= 17 3080
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
imp 3078 3085
imp 3086 89
imp 3087 89
imp 3071 3088
imp 3089 89
imp 3090 89
imp 262 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
* 59 777
= 3100 17
imp 3101 89
imp 1593 3102
imp 3103 89
imp 3104 89
imp 3099 3105
imp 3106 89
imp 3107 89
imp 3063 3108
imp 3109 89
imp 3110 89
imp 3026 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
imp 3024 3125
imp 3126 89
imp 3020 3127
imp 3128 89
imp 1593 1595
imp 1559 3130
imp 1523 3131
imp 1470 3132
imp 3129 3133
all 3134
all 3135
all 3136
all 3137
all 3138
all 3139
all 3140
imp 1623 332
imp 462 3142
all 3143
all 3144
all 3145
+ 599 282
s 3147
+ 3148 1
= 3149 282
imp 3150 89
all 3151
imp 3152 89
imp 3153 1388
= 1978 3147
imp 3155 89
all 3156
imp 3157 89
+ 777 127
= 3159 2745
+ 3064 3035
= 184 3161
imp 3162 89
all 3163
imp 3164 89
imp 3165 1491
all 3166
all 3167
+ 2647 1471
s 3169
* 3170 5
s 3171
= 1495 3172
imp 3173 89
all 3174
imp 3175 89
* 1 3172
+ 3177 282
= 17 3178
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
imp 3176 3183
imp 3184 89
imp 3185 89
imp 3168 3186
imp 3187 89
imp 3188 89
imp 262 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
= 184 3035
imp 3198 89
all 3199
imp 3200 89
imp 3201 1491
all 3202
all 3203
s 1471
* 3205 5
s 3206
= 649 3207
imp 3208 89
all 3209
imp 3210 89
* 1 3207
+ 3212 142
= 17 3213
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
imp 3211 3218
imp 3219 89
imp 3220 89
imp 3204 3221
imp 3222 89
imp 3223 89
imp 262 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
* 59 606
= 3233 17
imp 3234 89
imp 1593 3235
imp 3236 89
imp 3237 89
imp 3232 3238
imp 3239 89
imp 3240 89
imp 3197 3241
imp 3242 89
imp 3243 89
imp 3160 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3158 3258
imp 3259 89
imp 3154 3260
imp 3261 89
= 1495 1534
imp 3263 89
all 3264
imp 3265 89
+ 1539 282
= 17 3267
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
imp 3266 3272
imp 3273 89
imp 3274 89
imp 1531 3275
imp 3276 89
imp 3277 89
imp 262 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
imp 1926 1491
all 3287
all 3288
= 649 1932
imp 3290 89
all 3291
imp 3292 89
+ 1937 142
= 17 3294
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
imp 3293 3299
imp 3300 89
imp 3301 89
imp 3289 3302
imp 3303 89
imp 3304 89
imp 262 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
+ 1524 810
= 184 3314
imp 3315 89
all 3316
imp 3317 89
imp 3318 1491
all 3319
all 3320
+ 777 606
s 3322
* 3323 5
s 3324
= 752 3325
imp 3326 89
all 3327
imp 3328 89
* 1 3325
+ 3330 127
= 17 3331
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
imp 3329 3336
imp 3337 89
imp 3338 89
imp 3321 3339
imp 3340 89
imp 3341 89
imp 262 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
* 436 5
= 3351 1
imp 3350 3352
imp 3313 3353
imp 3286 3354
imp 3262 3355
all 3356
all 3357
all 3358
all 3359
all 3360
all 3361
imp 1067 1069
imp 996 1069
imp 1838 1582
imp 3365 89
imp 3366 89
imp 262 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
= 64 17
imp 3376 89
imp 3375 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 2820 1711
imp 1063 3383
imp 3384 89
imp 3382 3385
imp 3386 89
imp 3387 89
imp 3364 3388
imp 3389 89
imp 3390 89
imp 3363 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 2614 3396
imp 2614 89
imp 3398 996
imp 3399 89
imp 3397 3400
imp 3401 89
imp 3402 89
imp 1593 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
all 3411
all 3412
imp 1998 1391
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 1397 1922
imp 1884 3419
imp 3420 89
imp 3418 3421
imp 3422 89
imp 3423 89
imp 1984 3424
imp 3425 89
imp 3426 89
imp 1983 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 1982 996
imp 1914 1391
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 3421
imp 3439 89
imp 3440 89
imp 1389 3441
imp 3442 89
imp 3443 89
imp 3433 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 3449 119
imp 3432 3450
all 3451
all 3452
all 3453
all 3454
imp 3375 2137
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
imp 2102 1711
imp 1063 3461
imp 3462 89
imp 3460 3463
imp 3464 89
imp 3465 89
imp 2703 3466
imp 3467 89
imp 3468 89
imp 3363 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 2614 3474
imp 3475 3400
imp 3476 89
imp 1120 2137
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
imp 3482 3463
imp 3483 89
imp 3484 89
imp 2121 3485
imp 3486 89
imp 3487 89
imp 1068 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 2614 3493
imp 3398 206
imp 3495 89
imp 3494 3496
imp 3497 89
imp 3498 119
imp 3477 3499
all 3500
all 3501
all 3502
all 3503
imp 3289 1946
imp 3505 89
imp 3506 89
imp 262 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
= 1 142
imp 1372 3516
imp 455 3517
all 3518
imp 3519 89
imp 1063 3520
imp 3521 89
imp 1982 1388
imp 996 1388
imp 1957 3377
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 2820 1922
imp 1884 3530
imp 3531 89
imp 3529 3532
imp 3533 89
imp 3534 89
imp 3524 3535
imp 3536 89
imp 3537 89
imp 3523 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3522 3543
imp 3522 89
imp 3545 1069
imp 3546 89
imp 3544 3547
imp 3548 89
imp 3549 89
imp 3515 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 1998 3377
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 3560 3532
imp 3561 89
imp 3562 89
imp 3364 3563
imp 3564 89
imp 3565 89
imp 1983 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 3522 3571
imp 3545 996
imp 3573 89
imp 3572 3574
imp 3575 89
imp 3576 89
imp 3515 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3582 119
imp 3555 3583
all 3584
all 3585
all 3586
all 3587
= 752 1534
imp 3589 89
all 3590
imp 3591 89
+ 1539 127
= 17 3593
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
imp 3592 3598
imp 3599 89
imp 3600 89
imp 1531 3601
imp 3602 89
imp 3603 89
imp 262 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
= 1 282
imp 1372 3613
imp 2522 3614
all 3615
imp 3616 89
imp 1884 3617
imp 3618 89
imp 2057 2059
imp 996 2059
imp 1528 2076
all 3622
all 3623
imp 3624 3601
imp 3625 89
imp 3626 89
imp 262 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 3635 3377
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 2820 2147
imp 2101 3641
imp 3642 89
imp 3640 3643
imp 3644 89
imp 3645 89
imp 3621 3646
imp 3647 89
imp 3648 89
imp 3620 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3619 3654
imp 3619 89
imp 3656 1388
imp 3657 89
imp 3655 3658
imp 3659 89
imp 3660 89
imp 3612 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
s 1524
= 184 3667
imp 3668 89
all 3669
imp 3670 89
imp 3671 1491
all 3672
all 3673
s 1532
* 3675 5
s 3676
= 752 3677
imp 3678 89
all 3679
imp 3680 89
* 1 3677
+ 3682 127
= 17 3683
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
imp 3681 3688
imp 3689 89
imp 3690 89
imp 3674 3691
imp 3692 89
imp 3693 89
imp 262 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 2090 3377
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3707 3643
imp 3708 89
imp 3709 89
imp 3524 3710
imp 3711 89
imp 3712 89
imp 2058 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
imp 3619 3718
imp 3656 1069
imp 3720 89
imp 3719 3721
imp 3722 89
imp 3723 89
imp 3702 3724
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
= 650 0
imp 3730 996
= 64 876
imp 3732 89
imp 1914 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3730 89
imp 3739 1922
imp 1884 3740
imp 3741 89
imp 3738 3742
imp 3743 89
imp 3744 89
imp 3731 3745
imp 3746 89
imp 3747 89
imp 3433 3748
imp 3749 89
imp 3750 89
all 3751
imp 3752 89
imp 3522 3753
imp 3545 206
imp 3755 89
imp 3754 3756
imp 3757 89
= 5 25
imp 3758 3759
imp 3729 3760
imp 3666 3761
all 3762
all 3763
all 3764
all 3765
all 3766
imp 1739 89
imp 1725 206
all 3769
imp 3768 3770
all 3771
all 3772
imp 371 89
imp 3774 1424
all 3775
all 3776
imp 207 123
imp 1739 3778
all 3779
all 3780
= 2415 0
imp 3782 996
+ 2742 127
= 64 3784
imp 3785 89
imp 1914 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3782 89
imp 3792 1922
imp 1884 3793
imp 3794 89
imp 3791 3795
imp 3796 89
imp 3797 89
imp 3783 3798
imp 3799 89
imp 3800 89
imp 3433 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 3522 3806
imp 3807 3756
imp 3808 89
imp 3809 206
all 3810
imp 510 3811
imp 332 3812
all 3813
all 3814
all 3815
* 1524 810
+ 3817 777
= 184 3818
imp 3819 89
all 3820
imp 3821 89
imp 3822 1491
all 3823
all 3824
* 777 606
+ 3826 599
s 3827
* 3828 5
s 3829
= 752 3830
imp 3831 89
all 3832
imp 3833 89
* 1 3830
+ 3835 127
= 17 3836
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
imp 3834 3841
imp 3842 89
imp 3843 89
imp 3825 3844
imp 3845 89
imp 3846 89
imp 262 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 2677 3377
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 2820 2727
imp 2626 3861
imp 3862 89
imp 3860 3863
imp 3864 89
imp 3865 89
imp 3524 3866
imp 3867 89
imp 3868 89
imp 2645 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 2919 3874
imp 3875 2923
imp 3876 89
imp 3877 89
imp 3855 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
= 184 3817
imp 3884 89
all 3885
imp 3886 89
imp 3887 1491
all 3888
all 3889
s 3826
* 3891 5
s 3892
= 752 3893
imp 3894 89
all 3895
imp 3896 89
* 1 3893
+ 3898 127
= 17 3899
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
imp 3897 3904
imp 3905 89
imp 3906 89
imp 3890 3907
imp 3908 89
imp 3909 89
imp 262 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 2717 3377
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 3923 3863
imp 3924 89
imp 3925 89
imp 3364 3926
imp 3927 89
imp 3928 89
imp 2702 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 2919 3934
imp 3935 2928
imp 3936 89
imp 3937 89
imp 3918 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 3943 119
imp 3883 3944
all 3945
all 3946
imp 510 3947
all 3948
all 3949
all 3950
imp 770 1900
all 3952
all 3953
imp 3954 864
imp 3955 89
imp 3956 89
imp 262 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
= 150 0
imp 2057 3966
* 1 142
= 3968 0
imp 3969 3966
+ 810 606
= 184 3971
imp 3972 89
all 3973
imp 3974 89
imp 3975 2076
all 3976
all 3977
+ 606 282
s 3979
* 3980 5
s 3981
= 752 3982
imp 3983 89
all 3984
imp 3985 89
* 1 3982
+ 3987 127
= 17 3988
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
imp 3986 3993
imp 3994 89
imp 3995 89
imp 3978 3996
imp 3997 89
imp 3998 89
imp 262 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
= 1223 283
imp 4008 89
imp 4007 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 3969 89
imp 4015 2108
imp 2101 4016
imp 4017 89
imp 4014 4018
imp 4019 89
imp 4020 89
imp 3970 4021
imp 4022 89
imp 4023 89
imp 3967 4024
imp 4025 89
imp 3965 4026
imp 2119 4027
imp 2102 4028
imp 2101 4029
all 4030
all 4031
all 4032
all 4033
all 4034
all 4035
= 1495 1568
imp 4037 89
all 4038
imp 4039 89
+ 1573 282
= 17 4041
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
imp 4040 4046
imp 4047 89
imp 4048 89
imp 1987 4049
imp 4050 89
imp 4051 89
imp 262 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
= 884 0
imp 4061 1069
* 142 599
= 64 4063
imp 4064 89
imp 2717 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 4061 89
imp 4071 2727
imp 2626 4072
imp 4073 89
imp 4070 4074
imp 4075 89
imp 4076 89
imp 4062 4077
imp 4078 89
imp 4079 89
imp 2702 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 2638 996
imp 2879 2845
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
imp 4091 2853
imp 4092 89
imp 4093 89
imp 4086 4094
imp 4095 89
imp 4096 89
imp 2865 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
+ 1 127
= 5 4103
imp 4102 4104
imp 4085 4105
imp 4060 4106
all 4107
all 4108
all 4109
imp 2820 4110
imp 990 4111
all 4112
all 4113
all 4114
= 184 51
imp 4116 89
all 4117
imp 4118 89
imp 4119 302
all 4120
all 4121
* 246 5
s 4123
= 752 4124
imp 4125 89
all 4126
imp 4127 89
* 1 4124
+ 4129 127
= 17 4130
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
imp 4128 4135
imp 4136 89
imp 4137 89
imp 4122 4138
imp 4139 89
imp 4140 89
imp 262 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
all 4149
= 2414 0
imp 4151 1069
= 64 2742
imp 4153 89
imp 1998 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4151 89
imp 4160 1922
imp 1884 4161
imp 4162 89
imp 4159 4163
imp 4164 89
imp 4165 89
imp 4152 4166
imp 4167 89
imp 4168 89
imp 1983 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
+ 1 51
= 5 4175
imp 3449 4176
imp 4174 4177
all 4178
all 4179
imp 207 4180
imp 934 4181
all 4182
all 4183
* 1524 1496
= 184 4185
imp 4186 89
all 4187
imp 4188 89
imp 4189 1491
all 4190
all 4191
* 777 1930
s 4193
* 4194 5
s 4195
= 752 4196
imp 4197 89
all 4198
imp 4199 89
* 1 4196
+ 4201 127
= 17 4202
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
imp 4200 4207
imp 4208 89
imp 4209 89
imp 4192 4210
imp 4211 89
imp 4212 89
imp 262 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 2644 2059
imp 1528 2663
all 4223
all 4224
imp 4225 3601
imp 4226 89
imp 4227 89
imp 262 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4236 3377
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 4241 3863
imp 4242 89
imp 4243 89
imp 3621 4244
imp 4245 89
imp 4246 89
imp 4222 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 2919 4252
imp 2921 1388
imp 4254 89
imp 4253 4255
imp 4256 89
imp 4257 89
imp 4221 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 3918 3878
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
= 648 0
imp 4269 996
= 64 650
imp 4271 89
imp 2135 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4269 89
imp 4278 2147
imp 2101 4279
imp 4280 89
imp 4277 4281
imp 4282 89
imp 4283 89
imp 4270 4284
imp 4285 89
imp 4286 89
imp 2120 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 3619 4292
imp 3656 206
imp 4294 89
imp 4293 4295
imp 4296 89
+ 8 51
= 17 4298
imp 4297 4299
imp 4268 4300
imp 4263 4301
all 4302
all 4303
all 4304
imp 1387 4305
all 4306
all 4307
* 810 777
= 184 4309
imp 4310 89
all 4311
imp 4312 89
imp 4313 1491
all 4314
all 4315
* 606 599
s 4317
* 4318 5
s 4319
= 752 4320
imp 4321 89
all 4322
imp 4323 89
* 1 4320
+ 4325 127
= 17 4326
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
imp 4324 4331
imp 4332 89
imp 4333 89
imp 4316 4334
imp 4335 89
imp 4336 89
imp 262 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
imp 4345 3724
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 2057 1069
imp 1563 2076
all 4352
all 4353
imp 4354 1582
imp 4355 89
imp 4356 89
imp 262 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 4365 3377
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 4370 3643
imp 4371 89
imp 4372 89
imp 3364 4373
imp 4374 89
imp 4375 89
imp 4351 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
imp 3619 4381
imp 3656 996
imp 4383 89
imp 4382 4384
imp 4385 89
imp 4386 89
imp 1593 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
= 5 42
imp 4392 4393
imp 4350 4394
all 4395
all 4396
all 4397
imp 1379 4398
all 4399
imp 1069 206
+ 163 1
= 4402 17
imp 4403 89
imp 2383 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 580 4409
imp 4410 89
imp 4401 4411
imp 4412 89
imp 3515 3878
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 1593 3938
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 4423 4393
imp 4418 4424
all 4425
all 4426
imp 4413 4427
imp 2614 4428
all 4429
all 4430
all 4431
all 2192
imp 4433 89
imp 2404 4434
all 4435
all 4436
all 4437
s 148
+ 4439 1
= 4440 150
imp 4441 89
all 4442
imp 4443 89
imp 123 4444
imp 1243 4445
all 4446
all 4447
all 4448
all 4449
* 17 6
= 752 4451
imp 4452 89
all 4453
imp 4454 89
imp 2404 4455
imp 328 4456
all 4457
all 4458
all 4459
= 4402 142
imp 4461 89
all 4462
imp 4463 89
imp 219 4464
imp 4464 219
imp 4466 89
imp 4465 4467
imp 4468 89
imp 2395 4469
imp 580 4470
all 4471
all 4472
all 4473
all 4474
= 319 606
imp 4476 89
all 4477
imp 4478 89
+ 282 142
s 4480
= 2053 4481
imp 4482 89
all 4483
imp 4484 89
= 599 0
imp 4486 1069
= 7 777
imp 4488 89
all 4489
imp 4490 89
* 606 127
+ 4492 1
= 4493 282
imp 4494 89
imp 4491 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4479 4500
imp 4501 89
imp 4487 4502
imp 4503 89
imp 4486 996
* 606 17
+ 4506 1
= 4507 142
imp 4508 89
imp 4491 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4479 4514
imp 4515 89
imp 4505 4516
imp 4517 89
imp 4486 206
* 606 5
+ 4520 1
= 4521 599
imp 4522 89
imp 4491 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 4479 4528
imp 4529 89
imp 4519 4530
imp 4531 89
s 2739
= 8 4533
imp 4534 89
all 4535
imp 4536 89
imp 4532 4537
imp 4518 4538
imp 4504 4539
imp 4485 4540
imp 4479 4541
all 4542
all 4543
all 4544
all 4545
all 4546
all 4547
all 4548
imp 462 216
imp 132 206
imp 4551 89
imp 4550 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
all 4557
all 4558
= 319 282
imp 4560 89
all 4561
imp 4562 89
imp 1120 123
imp 1862 4564
imp 147 4565
imp 4563 4566
all 4567
all 4568
all 4569
all 4570
all 4571
= 8 282
imp 4573 89
all 4574
imp 4575 89
= 1495 1151
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
imp 4576 4581
imp 4582 89
imp 4583 89
imp 1998 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 447 4589
imp 1884 4590
imp 4591 89
imp 1984 4592
imp 4593 89
imp 4594 89
imp 1983 4595
imp 4596 89
= 649 5
imp 4598 89
all 4599
imp 4600 89
imp 1788 4601
imp 1467 4602
imp 4597 4603
imp 447 4604
imp 1884 4605
all 4606
all 4607
all 4608
all 4609
all 4610
imp 1049 332
imp 132 4612
imp 990 4613
all 4614
all 4615
all 4616
= 128 142
imp 4618 89
all 4619
imp 4620 89
= 18 127
imp 4621 4622
imp 147 996
imp 4624 89
imp 4623 4625
imp 4626 89
= 174 142
imp 4628 89
all 4629
imp 4630 89
imp 4631 219
imp 4627 4632
all 4633
all 4634
all 4635
all 4636
imp 451 462
imp 1788 4638
imp 4597 4639
imp 1884 4640
all 4641
all 4642
all 4643
all 4644
all 4645
imp 1788 451
imp 462 4647
imp 4597 4648
imp 447 4649
imp 1884 4650
all 4651
all 4652
all 4653
all 4654
all 4655
imp 1049 206
imp 994 4657
all 4658
all 4659
all 4660
all 4650
all 4662
all 4663
all 4664
all 4665
imp 927 206
imp 928 206
= 319 962
imp 4669 89
all 4670
imp 4671 89
imp 4672 89
imp 1340 4673
imp 4674 89
imp 4675 89
imp 875 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 1337 4681
imp 934 4682
imp 4683 89
imp 4668 4684
imp 4685 89
imp 4686 89
imp 4667 4687
imp 4688 89
imp 4689 206
all 4690
all 4691
imp 2383 4462
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 580 4697
imp 4698 89
imp 4401 4699
imp 4700 89
imp 4701 119
imp 2395 4702
all 4703
all 4704
all 4705
all 4706
= 2190 0
imp 4708 89
imp 510 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 328 4714
imp 4715 89
imp 997 4716
imp 4717 89
imp 4718 206
all 4719
all 4720
= 3015 1534
imp 4722 89
all 4723
imp 4724 89
+ 1539 606
= 17 4726
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
imp 4725 4731
imp 4732 89
imp 4733 89
imp 4225 4734
imp 4735 89
imp 4736 89
imp 262 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
= 7 599
imp 4746 89
all 4747
imp 4748 89
+ 2742 1
= 4750 606
imp 4751 89
imp 4749 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 4563 4757
imp 4758 89
imp 2060 4759
imp 4760 89
+ 777 1
= 4762 51
imp 4763 89
all 4764
imp 4765 89
imp 4766 1069
= 247 777
imp 4768 89
all 4769
imp 4770 89
* 5 3035
s 4772
+ 4773 1
= 4774 288
imp 4775 89
all 4776
imp 4777 89
+ 293 4772
= 142 4779
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
imp 4778 4784
imp 4785 89
imp 281 4786
imp 1563 4787
all 4788
all 4789
imp 4790 1582
imp 4791 89
imp 4792 89
imp 262 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
= 1495 1075
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
imp 4576 4806
imp 4807 89
imp 4808 89
imp 4801 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 447 4814
imp 4771 4815
imp 4816 89
imp 1984 4817
imp 4818 89
imp 4819 89
imp 4767 4820
imp 4821 89
imp 4766 996
imp 1074 4787
all 4824
all 4825
imp 4826 1109
imp 4827 89
imp 4828 89
imp 262 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
= 8 777
imp 4838 89
all 4839
imp 4840 89
+ 1532 1
= 4842 1075
imp 4843 89
all 4844
imp 4845 89
imp 4846 89
imp 4841 4847
imp 4848 89
imp 4849 89
imp 4837 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4479 4855
imp 4771 4856
imp 4857 89
imp 4505 4858
imp 4859 89
imp 4860 89
imp 4823 4861
imp 4862 89
= 2053 17
imp 4864 89
all 4865
imp 4866 89
= 1978 5
imp 4867 4868
= 25 599
imp 4870 89
all 4871
imp 4872 89
imp 4873 206
imp 4874 89
imp 4869 4875
imp 4876 89
imp 4877 2429
imp 4863 4878
imp 4822 4879
imp 4761 4880
imp 4745 4881
all 4882
all 4883
all 4884
all 4885
all 4886
all 4887
all 4888
all 4889
= 319 599
imp 4891 89
all 4892
imp 4893 89
= 7 606
imp 4895 89
all 4896
imp 4897 89
* 599 142
+ 4899 1
= 4900 282
imp 4901 89
imp 4898 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
imp 4894 4907
imp 4908 89
imp 2646 4909
imp 4910 89
= 1495 845
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
imp 4576 4916
imp 4917 89
imp 4918 89
imp 4365 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 447 4924
imp 2101 4925
imp 4926 89
imp 1984 4927
imp 4928 89
imp 4929 89
imp 4351 4930
imp 4931 89
= 8 599
imp 4933 89
all 4934
imp 4935 89
+ 876 1
= 4937 845
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
imp 4936 4942
imp 4943 89
imp 4944 89
imp 2135 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4563 4950
imp 2101 4951
imp 4952 89
imp 2121 4953
imp 4954 89
imp 4955 89
imp 2120 4956
imp 4957 89
imp 328 329
imp 4667 89
imp 4959 4960
imp 4961 89
imp 4962 2429
imp 4958 4963
imp 4932 4964
imp 4911 4965
all 4966
all 4967
all 4968
all 4969
all 4970
all 4971
= 1978 142
imp 4973 89
all 4974
imp 4975 89
+ 1797 1
= 4977 142
imp 4978 89
imp 4749 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
imp 4563 4984
imp 4985 89
imp 2703 4986
imp 4987 89
imp 1914 4584
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 447 4993
imp 1884 4994
imp 4995 89
imp 1389 4996
imp 4997 89
imp 4998 89
imp 3433 4999
imp 5000 89
imp 1982 206
= 649 1151
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
imp 451 5007
imp 5008 89
imp 5009 89
imp 3965 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 580 5015
imp 1884 5016
imp 5017 89
imp 4401 5018
imp 5019 89
imp 5020 89
imp 5002 5021
imp 5022 89
imp 5023 4176
imp 5001 5024
imp 4988 5025
imp 4976 5026
imp 1884 5027
all 5028
all 5029
all 5030
all 5031
all 5032
= 48 5
imp 5034 89
all 5035
imp 5036 89
imp 5037 206
all 5038
imp 371 119
imp 1739 5040
all 5041
all 5042
imp 2568 1181
all 5044
imp 927 3770
all 5046
all 5047
= 51 0
imp 5049 996
= 64 51
imp 5051 89
imp 1222 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
imp 5049 89
imp 5058 1402
imp 990 5059
imp 5060 89
imp 5057 5061
imp 5062 89
imp 5063 89
imp 5050 5064
imp 5065 89
imp 5066 89
imp 1257 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 206
all 5073
all 5074
imp 1387 5072
imp 5076 1420
imp 5077 89
imp 5078 206
all 5079
all 5080
imp 2957 3403
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5086 206
all 5087
all 5088
= 2640 3148
imp 5090 89
all 5091
imp 5092 89
= 184 2647
imp 5094 89
all 5095
imp 5096 89
imp 5097 1491
all 5098
all 5099
* 3667 5
s 5101
= 752 5102
imp 5103 89
all 5104
imp 5105 89
* 1 5102
+ 5107 127
= 17 5108
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
imp 5106 5113
imp 5114 89
imp 5115 89
imp 5100 5116
imp 5117 89
imp 5118 89
imp 262 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
= 247 810
imp 5128 89
all 5129
imp 5130 89
= 59 1524
imp 5132 89
all 5133
imp 5134 89
= 1 810
imp 1372 5136
imp 5135 5137
all 5138
imp 5139 89
imp 5131 5140
imp 5141 89
+ 1524 1
= 5143 51
imp 5144 89
all 5145
imp 5146 89
imp 5147 2638
imp 996 2638
* 5 3027
s 5150
+ 5151 1
= 5152 288
imp 5153 89
all 5154
imp 5155 89
+ 293 5150
= 142 5157
imp 5158 89
all 5159
imp 5160 89
imp 5161 89
imp 5156 5162
imp 5163 89
imp 281 5164
imp 1475 5165
all 5166
all 5167
= 752 1498
imp 5169 89
all 5170
imp 5171 89
+ 1503 127
= 17 5173
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
imp 5172 5178
imp 5179 89
imp 5180 89
imp 5168 5181
imp 5182 89
imp 5183 89
imp 262 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 5192 3377
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
= 247 1524
imp 5198 89
all 5199
imp 5200 89
* 1524 1
= 5202 5
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
imp 2820 5207
imp 5201 5208
imp 5209 89
imp 5197 5210
imp 5211 89
imp 5212 89
imp 5149 5213
imp 5214 89
imp 5215 89
imp 5148 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
imp 5142 5221
imp 5142 89
imp 5223 2059
imp 5224 89
imp 5222 5225
imp 5226 89
imp 5227 89
imp 5127 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 1494 5181
imp 5234 89
imp 5235 89
imp 262 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
all 5242
imp 5243 89
imp 5147 2059
imp 1528 5165
all 5246
all 5247
imp 5248 3601
imp 5249 89
imp 5250 89
imp 262 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
all 5257
imp 5258 89
imp 5259 3377
imp 5260 89
imp 5261 89
all 5262
imp 5263 89
imp 5264 5210
imp 5265 89
imp 5266 89
imp 3621 5267
imp 5268 89
imp 5269 89
imp 5245 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
imp 5142 5275
imp 5223 1388
imp 5277 89
imp 5276 5278
imp 5279 89
imp 5280 89
imp 5244 5281
imp 5282 89
imp 5283 89
all 5284
imp 5285 89
imp 5147 1388
imp 1926 5165
all 5288
all 5289
imp 5290 1946
imp 5291 89
imp 5292 89
imp 262 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 5301 3377
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 5306 5210
imp 5307 89
imp 5308 89
imp 3524 5309
imp 5310 89
imp 5311 89
imp 5287 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5142 5317
imp 5223 1069
imp 5319 89
imp 5318 5320
imp 5321 89
imp 5322 89
imp 3612 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 4766 206
imp 770 4787
all 5330
all 5331
imp 5332 864
imp 5333 89
imp 5334 89
imp 262 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 5343 4850
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 4479 5348
imp 4771 5349
imp 5350 89
imp 4519 5351
imp 5352 89
imp 5353 89
imp 5329 5354
imp 5355 89
+ 2739 5
= 143 5357
imp 5358 89
all 5359
imp 5360 89
imp 5356 5361
imp 5328 5362
imp 5286 5363
imp 5233 5364
imp 5093 5365
all 5366
all 5367
all 5368
all 5369
all 5370
all 5371
all 5372
imp 1379 5373
all 5374
= 1495 142
imp 5376 89
all 5377
imp 5378 89
imp 5379 1069
= 143 282
imp 5381 89
all 5382
imp 5383 89
+ 606 127
= 5385 777
= 1495 3207
imp 5387 89
all 5388
imp 5389 89
+ 3212 282
= 17 5391
imp 5392 89
all 5393
imp 5394 89
imp 5395 89
imp 5390 5396
imp 5397 89
imp 5398 89
imp 3204 5399
imp 5400 89
imp 5401 89
imp 262 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
= 649 5102
imp 5411 89
all 5412
imp 5413 89
+ 5107 142
= 17 5415
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
imp 5414 5420
imp 5421 89
imp 5422 89
imp 5100 5423
imp 5424 89
imp 5425 89
imp 262 5426
imp 5427 89
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
* 59 599
= 5435 17
imp 5436 89
imp 1593 5437
imp 5438 89
imp 5439 89
imp 5434 5440
imp 5441 89
imp 5442 89
imp 5410 5443
imp 5444 89
imp 5445 89
imp 5386 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 5384 5460
imp 5461 89
imp 5380 5462
imp 5463 89
imp 2717 1391
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
imp 1397 2727
imp 2626 5470
imp 5471 89
imp 5469 5472
imp 5473 89
imp 5474 89
imp 1984 5475
imp 5476 89
imp 5477 89
imp 2702 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
imp 2919 5483
imp 5484 2928
imp 5485 89
imp 2057 206
imp 2059 206
imp 770 2076
all 5489
all 5490
imp 5491 864
imp 5492 89
imp 5493 89
imp 262 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
imp 5502 4945
imp 5503 89
imp 5504 89
all 5505
imp 5506 89
imp 4563 5507
imp 2101 5508
imp 5509 89
imp 5488 5510
imp 5511 89
imp 5512 89
imp 5487 5513
imp 5514 89
imp 5515 123
imp 5486 5516
imp 5464 5517
all 5518
all 5519
all 5520
all 5521
all 5522
all 5523
imp 4601 1467
imp 1788 5525
imp 4597 5526
imp 447 5527
all 5528
all 5529
all 5530
all 5531
all 5532
= 184 246
imp 5534 89
all 5535
imp 5536 89
imp 5537 1013
all 5538
all 5539
s 246
* 5541 5
s 5542
= 752 5543
imp 5544 89
all 5545
imp 5546 89
* 1 5543
+ 5548 127
= 17 5549
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
imp 5547 5554
imp 5555 89
imp 5556 89
imp 5540 5557
imp 5558 89
imp 5559 89
imp 262 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
= 752 5
imp 5569 89
all 5570
imp 5571 89
imp 5379 996
* 59 282
= 5574 17
imp 5575 89
imp 1593 5576
imp 5577 89
imp 5578 89
imp 5434 5579
imp 5580 89
imp 5581 89
imp 5410 5582
imp 5583 89
imp 5584 89
imp 5386 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 5384 5599
imp 5600 89
imp 5573 5601
imp 5602 89
imp 2879 1699
imp 5604 89
imp 5605 89
all 5606
imp 5607 89
imp 1705 2727
imp 2626 5609
imp 5610 89
imp 5608 5611
imp 5612 89
imp 5613 89
imp 1070 5614
imp 5615 89
imp 5616 89
imp 2865 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 2919 5622
imp 5623 2933
imp 5624 89
imp 5625 1331
imp 5603 5626
all 5627
all 5628
imp 5572 5629
imp 5568 5630
all 5631
all 5632
all 5633
all 5634
imp 5537 1900
all 5636
all 5637
imp 5638 5557
imp 5639 89
imp 5640 89
imp 262 5641
imp 5642 89
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
all 5650
imp 5502 89
all 5652
imp 5653 89
hyp
spec 922 142 5655
spec 5654 246 5656
= 4937 282
imp 5658 89
all 5659
imp 5660 89
imp 5661 1388
= 1978 599
imp 5663 89
all 5664
imp 5665 89
= 3159 810
= 1495 3074
imp 5668 89
all 5669
imp 5670 89
+ 3079 282
= 17 5672
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
imp 5671 5677
imp 5678 89
imp 5679 89
imp 3071 5680
imp 5681 89
imp 5682 89
imp 262 5683
imp 5684 89
imp 5685 89
all 5686
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
imp 5691 3241
imp 5692 89
imp 5693 89
imp 5667 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 5666 5708
imp 5709 89
imp 5662 5710
imp 5711 89
imp 4837 2137
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
* 777 1
= 5718 5
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
imp 2102 5723
imp 4771 5724
imp 5725 89
imp 5717 5726
imp 5727 89
imp 5728 89
imp 2121 5729
imp 5730 89
imp 5731 89
imp 4823 5732
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
imp 2637 5737
imp 2637 89
imp 5739 206
imp 5740 89
imp 5738 5741
imp 5742 89
imp 5743 1331
imp 5712 5744
imp 3019 996
imp 3099 5579
imp 5747 89
imp 5748 89
imp 3063 5749
imp 5750 89
imp 5751 89
imp 3026 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 3024 5766
imp 5767 89
imp 5746 5768
imp 5769 89
= 59 810
imp 5771 89
all 5772
imp 5773 89
= 1 777
imp 1372 5775
imp 5774 5776
all 5777
imp 5778 89
imp 4771 5779
imp 5780 89
+ 810 1
= 5782 51
imp 5783 89
all 5784
imp 5785 89
imp 5786 996
* 5 3064
s 5788
+ 5789 1
= 5790 288
imp 5791 89
all 5792
imp 5793 89
+ 293 5788
= 142 5795
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
imp 5794 5800
imp 5801 89
imp 281 5802
imp 1074 5803
all 5804
all 5805
imp 5806 1109
imp 5807 89
imp 5808 89
imp 262 5809
imp 5810 89
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
imp 5817 1699
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
* 810 1
= 5823 5
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
imp 1705 5828
imp 5131 5829
imp 5830 89
imp 5822 5831
imp 5832 89
imp 5833 89
imp 1070 5834
imp 5835 89
imp 5836 89
imp 5787 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
imp 5781 5842
imp 5781 89
imp 5844 206
imp 5845 89
imp 5843 5846
imp 5847 89
imp 5848 1331
imp 5770 5849
all 5850
= 1495 5
imp 5852 89
all 5853
imp 5854 89
imp 5537 2076
all 5856
all 5857
imp 5858 5557
imp 5859 89
imp 5860 89
imp 262 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
all 5867
imp 5868 89
= 4937 5
imp 5870 89
all 5871
imp 5872 89
= 4842 606
imp 5874 89
all 5875
imp 5876 89
imp 5877 996
= 2640 777
imp 5879 89
all 5880
imp 5881 89
+ 1524 127
= 5883 1471
v n16
= 184 5885
imp 5886 89
all 5887
imp 5888 89
imp 5889 1491
all 5890
all 5891
s 3064
* 5893 5
s 5894
= 1495 5895
imp 5896 89
all 5897
imp 5898 89
* 1 5895
+ 5900 282
= 17 5901
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
imp 5899 5906
imp 5907 89
imp 5908 89
imp 5892 5909
imp 5910 89
imp 5911 89
imp 262 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
= 649 3038
imp 5921 89
all 5922
imp 5923 89
+ 3043 142
= 17 5925
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
imp 5924 5930
imp 5931 89
imp 5932 89
imp 3034 5933
imp 5934 89
imp 5935 89
imp 262 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5944 5579
imp 5945 89
imp 5946 89
imp 5920 5947
imp 5948 89
imp 5949 89
imp 5884 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
imp 5882 5964
imp 5965 89
imp 5878 5966
imp 5967 89
imp 5147 996
imp 1074 5165
all 5970
all 5971
imp 5972 1109
imp 5973 89
imp 5974 89
imp 262 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
imp 5983 1699
imp 5984 89
imp 5985 89
all 5986
imp 5987 89
imp 1705 5207
imp 5201 5989
imp 5990 89
imp 5988 5991
imp 5992 89
imp 5993 89
imp 1070 5994
imp 5995 89
imp 5996 89
imp 5969 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 5142 6002
imp 5223 206
imp 6004 89
imp 6003 6005
imp 6006 89
imp 6007 1331
imp 5968 6008
all 6009
all 6010
imp 5873 6011
imp 5869 6012
imp 5537 2663
all 6014
all 6015
imp 6016 5557
imp 6017 89
imp 6018 89
imp 262 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
= 3015 5
imp 6028 89
all 6029
imp 6030 89
+ 1496 1
= 6032 142
imp 6033 89
all 6034
imp 6035 89
imp 6036 996
= 143 810
imp 6038 89
all 6039
imp 6040 89
= 5385 2647
v n17
= 184 6043
imp 6044 89
all 6045
imp 6046 89
imp 6047 1491
all 6048
all 6049
s 3027
* 6051 5
s 6052
= 1495 6053
imp 6054 89
all 6055
imp 6056 89
* 1 6053
+ 6058 282
= 17 6059
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
imp 6057 6064
imp 6065 89
imp 6066 89
imp 6050 6067
imp 6068 89
imp 6069 89
imp 262 6070
imp 6071 89
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
all 6076
imp 6077 89
imp 6078 5582
imp 6079 89
imp 6080 89
imp 6042 6081
imp 6082 89
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
imp 6041 6095
imp 6096 89
imp 6037 6097
imp 6098 89
= 59 1471
imp 6100 89
all 6101
imp 6102 89
= 1 1524
imp 1372 6104
imp 6103 6105
all 6106
imp 6107 89
imp 5201 6108
imp 6109 89
+ 1471 1
= 6111 51
imp 6112 89
all 6113
imp 6114 89
imp 6115 996
* 5 5885
s 6117
+ 6118 1
= 6119 288
imp 6120 89
all 6121
imp 6122 89
+ 293 6117
= 142 6124
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
imp 6123 6129
imp 6130 89
imp 281 6131
imp 1074 6132
all 6133
all 6134
imp 6135 1109
imp 6136 89
imp 6137 89
imp 262 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 6146 1699
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
= 247 1471
imp 6152 89
all 6153
imp 6154 89
* 1471 1
= 6156 5
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
imp 1705 6161
imp 6155 6162
imp 6163 89
imp 6151 6164
imp 6165 89
imp 6166 89
imp 1070 6167
imp 6168 89
imp 6169 89
imp 6116 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
imp 6110 6175
imp 6110 89
imp 6177 206
imp 6178 89
imp 6176 6179
imp 6180 89
imp 6181 1331
imp 6099 6182
all 6183
all 6184
imp 6031 6185
imp 6027 6186
all 6187
imp 5537 4787
all 6189
all 6190
imp 6191 5557
imp 6192 89
imp 6193 89
imp 262 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
= 59 2647
imp 6203 89
all 6204
imp 6205 89
= 1 1471
imp 1372 6207
imp 6206 6208
all 6209
imp 6210 89
imp 6155 6211
imp 6212 89
+ 2647 1
= 6214 51
imp 6215 89
all 6216
imp 6217 89
imp 6218 996
* 5 6043
s 6220
+ 6221 1
= 6222 288
imp 6223 89
all 6224
imp 6225 89
+ 293 6220
= 142 6227
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
imp 6226 6232
imp 6233 89
imp 281 6234
imp 1074 6235
all 6236
all 6237
imp 6238 1109
imp 6239 89
imp 6240 89
imp 262 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
imp 6249 1699
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
= 247 2647
imp 6255 89
all 6256
imp 6257 89
* 2647 1
= 6259 5
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
imp 1705 6264
imp 6258 6265
imp 6266 89
imp 6254 6267
imp 6268 89
imp 6269 89
imp 1070 6270
imp 6271 89
imp 6272 89
imp 6219 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
imp 6213 6278
imp 6213 89
imp 6280 206
imp 6281 89
imp 6279 6282
imp 6283 89
imp 6284 1331
imp 5603 6285
all 6286
all 6287
imp 5572 6288
imp 6202 6289
all 6290
all 6291
spec 5634 282 5655
spec 6292 142 6293
spec 6188 127 6294
spec 6013 1 6295
mp 5649 6296 5655
imp 5869 5873
spec 6298 1 5655
mp 5649 6299 5655
mp 5855 6297 6300
spec 5851 17 6301
spec 5745 5 6302
mp 5464 6303 5655
mp 5486 6304 5655
mp 927 5655 6305
intro 6306
gen 6307
mp 5651 5657 6308
intro 6309
dne 6310
intro 6311
intro 6312
gen 6313
gen 6314
intro 6315
gen 6316
gen 6317
gen 6318
intro 6319
imp 2644 206
imp 2638 206
imp 770 2663
all 6323
all 6324
imp 6325 864
imp 6326 89
imp 6327 89
imp 262 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
all 6334
imp 6335 89
= 8 606
imp 6337 89
all 6338
imp 6339 89
= 3015 998
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
imp 6340 6345
imp 6346 89
imp 6347 89
imp 6336 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 4894 6353
imp 2626 6354
imp 6355 89
imp 6322 6356
imp 6357 89
imp 6358 89
imp 6321 6359
imp 6360 89
imp 6361 89
all 6362
= 752 1075
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
imp 367 6368
imp 6369 89
imp 6370 89
imp 5343 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
imp 328 6376
imp 4771 6377
imp 6378 89
imp 997 6379
imp 6380 89
imp 6381 89
imp 5329 6382
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
spec 1370 282 5655
spec 6387 142 6388
imp 123 722
imp 1963 6390
all 6391
spec 140 5 5655
spec 6392 1 6393
spec 138 51 6394
imp 4801 1391
imp 6396 89
imp 6397 89
all 6398
imp 6399 89
imp 1397 5723
imp 4771 6401
imp 6402 89
imp 6400 6403
imp 6404 89
imp 6405 89
imp 1984 6406
imp 6407 89
imp 6408 89
imp 4767 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
imp 2637 6414
imp 5739 996
imp 6416 89
imp 6415 6417
imp 6418 89
imp 5661 1069
imp 3232 5440
imp 6421 89
imp 6422 89
imp 5691 6423
imp 6424 89
imp 6425 89
imp 5667 6426
imp 6427 89
imp 6428 89
all 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
all 6438
imp 6439 89
imp 5666 6440
imp 6441 89
imp 6420 6442
imp 6443 89
imp 3019 1388
imp 3099 3238
imp 6446 89
imp 6447 89
imp 3063 6448
imp 6449 89
imp 6450 89
imp 3026 6451
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
imp 3024 6465
imp 6466 89
imp 6445 6467
imp 6468 89
imp 5786 1388
imp 1926 5803
all 6471
all 6472
imp 6473 1946
imp 6474 89
imp 6475 89
imp 262 6476
imp 6477 89
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
all 6482
imp 6483 89
imp 6484 2137
imp 6485 89
imp 6486 89
all 6487
imp 6488 89
imp 2102 5828
imp 5131 6490
imp 6491 89
imp 6489 6492
imp 6493 89
imp 6494 89
imp 2060 6495
imp 6496 89
imp 6497 89
imp 6470 6498
imp 6499 89
imp 6500 89
all 6501
imp 6502 89
imp 5781 6503
imp 5844 1069
imp 6505 89
imp 6504 6506
imp 6507 89
imp 5356 136
imp 6508 6509
imp 6469 6510
imp 5877 2059
imp 5944 3105
imp 6513 89
imp 6514 89
imp 5920 6515
imp 6516 89
imp 6517 89
imp 5884 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
all 6524
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
imp 5882 6532
imp 6533 89
imp 6512 6534
imp 6535 89
imp 5147 1069
imp 1563 5165
all 6538
all 6539
imp 6540 1582
imp 6541 89
imp 6542 89
imp 262 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
imp 6551 2845
imp 6552 89
imp 6553 89
all 6554
imp 6555 89
imp 2639 5207
imp 5201 6557
imp 6558 89
imp 6556 6559
imp 6560 89
imp 6561 89
imp 2843 6562
imp 6563 89
imp 6564 89
imp 6537 6565
imp 6566 89
imp 6567 89
all 6568
imp 6569 89
imp 5142 6570
imp 5223 996
imp 6572 89
imp 6571 6573
imp 6574 89
imp 5786 206
= 606 0
imp 6577 206
= 319 777
imp 6579 89
all 6580
imp 6581 89
imp 770 5803
all 6583
all 6584
imp 6585 864
imp 6586 89
imp 6587 89
imp 262 6588
imp 6589 89
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
= 8 810
imp 6597 89
all 6598
imp 6599 89
= 6032 1885
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
imp 6600 6605
imp 6606 89
imp 6607 89
imp 6596 6608
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
imp 6582 6613
imp 5131 6614
imp 6615 89
imp 6578 6616
imp 6617 89
imp 6618 89
imp 6576 6619
imp 6620 89
imp 6621 123
imp 6575 6622
imp 6536 6623
all 6624
= 6032 777
imp 6626 89
all 6627
imp 6628 89
imp 6629 1069
= 4762 810
imp 6631 89
all 6632
imp 6633 89
+ 1471 127
= 6635 2647
= 649 5895
imp 6637 89
all 6638
imp 6639 89
+ 5900 142
= 17 6641
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
imp 6640 6646
imp 6647 89
imp 6648 89
imp 5892 6649
imp 6650 89
imp 6651 89
imp 262 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
imp 6660 5440
imp 6661 89
imp 6662 89
imp 6078 6663
imp 6664 89
imp 6665 89
imp 6636 6666
imp 6667 89
imp 6668 89
all 6669
imp 6670 89
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
imp 6634 6680
imp 6681 89
imp 6630 6682
imp 6683 89
imp 6115 1069
imp 1563 6132
all 6686
all 6687
imp 6688 1582
imp 6689 89
imp 6690 89
imp 262 6691
imp 6692 89
imp 6693 89
all 6694
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
imp 6699 1391
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 1397 6161
imp 6155 6705
imp 6706 89
imp 6704 6707
imp 6708 89
imp 6709 89
imp 1984 6710
imp 6711 89
imp 6712 89
imp 6685 6713
imp 6714 89
imp 6715 89
all 6716
imp 6717 89
imp 6110 6718
imp 6177 996
imp 6720 89
imp 6719 6721
imp 6722 89
imp 5147 206
= 777 0
imp 6725 206
= 319 810
imp 6727 89
all 6728
imp 6729 89
imp 770 5165
all 6731
all 6732
imp 6733 864
imp 6734 89
imp 6735 89
imp 262 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
= 8 1524
imp 6745 89
all 6746
imp 6747 89
+ 3667 1
= 6749 2061
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
imp 6748 6754
imp 6755 89
imp 6756 89
imp 6744 6757
imp 6758 89
imp 6759 89
all 6760
imp 6761 89
imp 6730 6762
imp 5201 6763
imp 6764 89
imp 6726 6765
imp 6766 89
imp 6767 89
imp 6724 6768
imp 6769 89
imp 6770 123
imp 6723 6771
imp 6684 6772
all 6773
all 6774
= 6749 142
imp 6776 89
all 6777
imp 6778 89
imp 6779 1069
= 143 1524
imp 6781 89
all 6782
imp 6783 89
= 5385 3035
v n18
= 184 6786
imp 6787 89
all 6788
imp 6789 89
imp 6790 1491
all 6791
all 6792
s 5885
* 6794 5
s 6795
= 1495 6796
imp 6797 89
all 6798
imp 6799 89
* 1 6796
+ 6801 282
= 17 6802
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
imp 6800 6807
imp 6808 89
imp 6809 89
imp 6793 6810
imp 6811 89
imp 6812 89
imp 262 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
imp 6818 89
all 6819
imp 6820 89
imp 6821 5443
imp 6822 89
imp 6823 89
imp 6785 6824
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
all 6836
imp 6837 89
imp 6784 6838
imp 6839 89
imp 6780 6840
imp 6841 89
imp 6218 1069
imp 1563 6235
all 6844
all 6845
imp 6846 1582
imp 6847 89
imp 6848 89
imp 262 6849
imp 6850 89
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
all 6855
imp 6856 89
imp 6857 1391
imp 6858 89
imp 6859 89
all 6860
imp 6861 89
imp 1397 6264
imp 6258 6863
imp 6864 89
imp 6862 6865
imp 6866 89
imp 6867 89
imp 1984 6868
imp 6869 89
imp 6870 89
imp 6843 6871
imp 6872 89
imp 6873 89
all 6874
imp 6875 89
imp 6213 6876
imp 6280 996
imp 6878 89
imp 6877 6879
imp 6880 89
imp 6115 206
= 810 0
imp 6883 206
= 319 1524
imp 6885 89
all 6886
imp 6887 89
imp 770 6132
all 6889
all 6890
imp 6891 864
imp 6892 89
imp 6893 89
imp 262 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
all 6900
imp 6901 89
= 8 1471
imp 6903 89
all 6904
imp 6905 89
+ 3205 1
= 6907 2648
imp 6908 89
all 6909
imp 6910 89
imp 6911 89
imp 6906 6912
imp 6913 89
imp 6914 89
imp 6902 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
imp 6888 6920
imp 6155 6921
imp 6922 89
imp 6884 6923
imp 6924 89
imp 6925 89
imp 6882 6926
imp 6927 89
imp 6928 123
imp 6881 6929
imp 6842 6930
all 6931
all 6932
all 6933
= 59 3035
imp 6935 89
all 6936
imp 6937 89
= 1 2647
imp 1372 6939
imp 6938 6940
all 6941
imp 6942 89
imp 6258 6943
imp 6944 89
+ 3035 1
= 6946 51
imp 6947 89
all 6948
imp 6949 89
imp 6950 1069
* 5 6786
s 6952
+ 6953 1
= 6954 288
imp 6955 89
all 6956
imp 6957 89
+ 293 6952
= 142 6959
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
imp 6958 6964
imp 6965 89
imp 281 6966
imp 1563 6967
all 6968
all 6969
imp 6970 1582
imp 6971 89
imp 6972 89
imp 262 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
all 6979
imp 6980 89
imp 6981 1391
imp 6982 89
imp 6983 89
all 6984
imp 6985 89
= 247 3035
imp 6987 89
all 6988
imp 6989 89
* 3035 1
= 6991 5
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
imp 1397 6996
imp 6990 6997
imp 6998 89
imp 6986 6999
imp 7000 89
imp 7001 89
imp 1984 7002
imp 7003 89
imp 7004 89
imp 6951 7005
imp 7006 89
imp 7007 89
all 7008
imp 7009 89
imp 6945 7010
imp 6945 89
imp 7012 996
imp 7013 89
imp 7011 7014
imp 7015 89
imp 6218 206
imp 770 6235
all 7018
all 7019
imp 7020 864
imp 7021 89
imp 7022 89
imp 262 7023
imp 7024 89
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
all 7029
imp 7030 89
= 4937 4772
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
imp 4936 7036
imp 7037 89
imp 7038 89
imp 7031 7039
imp 7040 89
imp 7041 89
all 7042
imp 7043 89
imp 4563 7044
imp 6258 7045
imp 7046 89
imp 5488 7047
imp 7048 89
imp 7049 89
imp 7017 7050
imp 7051 89
imp 7052 123
imp 7016 7053
imp 5464 7054
all 7055
all 7056
all 7057
all 7058
spec 5523 599 5655
spec 7059 282 7060
spec 6934 142 7061
spec 6775 17 7062
spec 6625 5 7063
spec 6511 1 7064
mp 6444 7065 5655
mp 6419 7066 5655
mp 6361 7067 5655
mp 123 6395 7068
= 7 246
imp 7070 89
all 7071
imp 7072 89
spec 355 1 5655
spec 354 51 7074
= 4937 142
imp 7076 89
all 7077
imp 7078 89
= 4937 5543
imp 7080 89
all 7081
imp 7082 89
+ 5548 599
= 17 7084
imp 7085 89
all 7086
imp 7087 89
imp 7088 89
imp 7083 7089
imp 7090 89
imp 7091 89
imp 5858 7092
imp 7093 89
imp 7094 89
imp 262 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
imp 6031 5537
imp 6027 7104
imp 4863 7105
imp 4479 7106
imp 5786 1069
imp 6577 1069
imp 1563 5803
all 7110
all 7111
imp 7112 1582
imp 7113 89
imp 7114 89
imp 262 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
all 7121
imp 7122 89
imp 7123 6608
imp 7124 89
imp 7125 89
all 7126
imp 7127 89
imp 6582 7128
imp 5131 7129
imp 7130 89
imp 7109 7131
imp 7132 89
imp 7133 89
imp 7108 7134
imp 7135 89
= 4842 5
imp 7137 89
all 7138
imp 7139 89
imp 7140 1467
imp 5343 7141
imp 7136 7142
imp 6582 7143
all 7144
imp 6725 1069
imp 6551 6757
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
imp 6730 7151
imp 5201 7152
imp 7153 89
imp 7146 7154
imp 7155 89
imp 7156 89
imp 6537 7157
imp 7158 89
= 6032 5
imp 7160 89
all 7161
imp 7162 89
imp 7163 1467
imp 6596 7164
imp 7159 7165
imp 6730 7166
all 7167
all 7168
= 1495 2648
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
imp 4576 7174
imp 7175 89
imp 7176 89
imp 6699 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
imp 447 7182
imp 6155 7183
imp 7184 89
imp 1984 7185
imp 7186 89
imp 7187 89
imp 6685 7188
imp 7189 89
imp 6744 5525
imp 7190 7191
imp 447 7192
all 7193
all 7194
all 7195
spec 5532 599 5655
spec 7196 282 7197
spec 7169 1 7198
spec 7145 246 7199
spec 7107 127 7200
= 0 282
imp 7202 89
= 2 599
imp 7204 89
all 7205
imp 7206 89
= 0 1
imp 7208 89
imp 7209 332
imp 112 7210
spec 225 0 5655
spec 7211 282 7212
spec 112 282 5655
mp 7207 7213 7214
refl 0
law 7216
subst 206 0 282 5655 7217
mp 2638 5655 7218
intro 7219
mp 7203 7215 7220
mp 4894 7201 7221
mp 6361 7222 5655
mp 7103 7223 5655
mp 7079 7224 5655
mp 7073 7075 7225
mp 1331 7069 7226
mp 927 5655 7227
intro 7228
= 319 998
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
imp 1340 7234
imp 7235 89
imp 7236 89
imp 6336 7237
imp 7238 89
imp 7239 89
all 7240
imp 7241 89
imp 1337 7242
imp 2626 7243
imp 7244 89
imp 4668 7245
imp 7246 89
imp 7247 89
imp 6321 7248
imp 7249 89
= 319 1075
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
imp 1340 7255
imp 7256 89
imp 7257 89
imp 5343 7258
imp 7259 89
imp 7260 89
all 7261
imp 7262 89
imp 1337 7263
imp 4771 7264
imp 7265 89
imp 4668 7266
imp 7267 89
imp 7268 89
imp 5329 7269
imp 7270 89
imp 7271 206
spec 4691 599 5655
spec 7272 1 7273
= 184 1075
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
imp 219 7279
imp 7280 89
imp 7281 89
imp 4837 7282
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
imp 332 7287
imp 4771 7288
imp 7289 89
imp 1258 7290
imp 7291 89
imp 7292 89
imp 4823 7293
imp 7294 89
subst 7295 282 0 5655 5655
mp 7250 7274 7296
refl 1
law 7298
subst 1373 1 0 7297 7299
spec 112 51 5655
subst 1331 0 1 7300 7301
mp 1331 7069 7302
mp 927 5655 7303
intro 7304
mp 2639 7229 7305
intro 7306
dne 7307
mp 927 5655 7308
intro 7309
gen 7310
mp 6363 6389 7311
intro 7312
dne 7313
intro 7314
intro 7315
gen 7316
gen 7317
intro 7318
intro 7319
gen 7320
gen 7321
gen 7322
gen 7323
mp 5635 6320 7324
intro 7325
imp 462 89
imp 375 510
spec 646 5 5655
spec 7328 17 7329
= 649 142
imp 7331 89
all 7332
imp 7333 89
spec 196 127 5655
= 1495 17
imp 7336 89
all 7337
imp 7338 89
imp 123 5855
imp 7339 7340
= 4937 17
imp 7342 89
all 7343
imp 7344 89
imp 123 5873
imp 7345 7346
all 7347
spec 140 386 5655
spec 7348 1 7349
spec 7341 127 7350
mp 4601 7351 5655
imp 2090 4945
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
imp 4563 7357
imp 2101 7358
imp 7359 89
imp 2060 7360
imp 7361 89
imp 7362 89
imp 2058 7363
imp 7364 89
imp 1914 4576
imp 4621 7366
imp 7365 7367
imp 4563 7368
imp 2638 2059
imp 4236 6348
imp 7371 89
imp 7372 89
all 7373
imp 7374 89
imp 4894 7375
imp 2626 7376
imp 7377 89
imp 7370 7378
imp 7379 89
imp 7380 89
imp 4222 7381
imp 7382 89
= 25 282
imp 7384 89
all 7385
imp 7386 89
imp 5502 4936
imp 7387 7388
imp 7383 7389
imp 4894 7390
all 7391
imp 4801 4850
imp 7393 89
imp 7394 89
all 7395
imp 7396 89
imp 4479 7397
imp 4771 7398
imp 7399 89
imp 4487 7400
imp 7401 89
imp 7402 89
imp 4767 7403
imp 7404 89
imp 6336 6340
imp 462 7406
imp 7405 7407
imp 4479 7408
all 7409
all 7410
= 1495 1885
imp 7412 89
all 7413
imp 7414 89
imp 7415 89
imp 4576 7416
imp 7417 89
imp 7418 89
imp 7123 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
imp 447 7424
imp 5131 7425
imp 7426 89
imp 1984 7427
imp 7428 89
imp 7429 89
imp 7108 7430
imp 7431 89
imp 5343 451
imp 462 7433
imp 7432 7434
imp 447 7435
all 7436
all 7437
all 7438
spec 4665 142 5655
spec 7439 127 7440
spec 7411 17 7441
spec 7392 5 7442
spec 7369 1 7443
mp 447 7444 5655
mp 4597 7445 5655
mp 462 7446 5655
mp 1788 7447 5655
mp 451 7352 7448
mp 7334 7335 7449
intro 7450
mp 7327 7330 7451
intro 7452
intro 7453
intro 7454
intro 7455
gen 7456
gen 7457
gen 7458
gen 7459
gen 7460
mp 5533 7326 7461
intro 7462
imp 5743 206
imp 1222 2845
imp 7465 89
imp 7466 89
all 7467
imp 7468 89
imp 2639 1402
imp 990 7470
imp 7471 89
imp 7469 7472
imp 7473 89
imp 7474 89
imp 4086 7475
imp 7476 89
imp 7477 89
imp 1257 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
imp 1387 7483
imp 7484 1420
imp 7485 89
imp 7486 206
all 7487
imp 1380 7488
spec 1426 17 5655
spec 7489 282 7490
mp 2921 7491 5655
spec 7464 5 7492
mp 5486 7493 5655
refl 5
law 7495
subst 1381 5 0 7494 7496
spec 112 1 5655
subst 219 0 5 7497 7498
mp 123 5655 7499
intro 7500
imp 5384 89
imp 928 1069
imp 2717 1430
imp 7504 89
imp 7505 89
all 7506
imp 7507 89
imp 1436 2727
imp 2626 7509
imp 7510 89
imp 7508 7511
imp 7512 89
imp 7513 89
imp 7503 7514
imp 7515 89
imp 7516 89
imp 2702 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
imp 2919 7522
imp 7523 2928
imp 7524 89
imp 4837 1430
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
imp 1436 5723
imp 4771 7531
imp 7532 89
imp 7530 7533
imp 7534 89
imp 7535 89
imp 1428 7536
imp 7537 89
imp 7538 89
imp 4823 7539
imp 7540 89
imp 7541 89
all 7542
imp 7543 89
imp 2637 7544
imp 7545 5741
imp 7546 89
imp 7547 206
spec 1462 282 5655
spec 7548 5 7549
imp 4766 1388
imp 1926 4787
all 7552
all 7553
imp 7554 1946
imp 7555 89
imp 7556 89
imp 262 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
all 7563
imp 7564 89
imp 7565 3377
imp 7566 89
imp 7567 89
all 7568
imp 7569 89
imp 2820 5723
imp 4771 7571
imp 7572 89
imp 7570 7573
imp 7574 89
imp 7575 89
imp 3524 7576
imp 7577 89
imp 7578 89
imp 7551 7579
imp 7580 89
imp 7581 89
all 7582
imp 7583 89
imp 2637 7584
imp 5739 1069
imp 7586 89
imp 7585 7587
imp 7588 89
imp 5661 206
imp 3232 1599
imp 7591 89
imp 7592 89
imp 5691 7593
imp 7594 89
imp 7595 89
imp 5667 7596
imp 7597 89
imp 7598 89
all 7599
imp 7600 89
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
all 7605
imp 7606 89
imp 7607 89
all 7608
imp 7609 89
imp 5666 7610
imp 7611 89
imp 7590 7612
imp 7613 89
imp 7614 206
= 3015 17
imp 7616 89
all 7617
imp 7618 89
imp 7619 206
= 25 606
imp 7621 89
all 7622
imp 7623 89
= 1469 1524
imp 3063 1602
imp 7626 89
imp 7627 89
imp 7625 7628
imp 7629 89
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
all 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
imp 7624 7642
imp 7643 89
imp 7620 7644
imp 7645 89
imp 7646 206
all 7647
imp 5873 7648
spec 1631 142 5655
spec 7649 127 7650
mp 5379 7651 5655
spec 7615 17 7652
mp 5464 7653 5655
subst 7589 17 0 7654 5655
mp 7525 7550 7655
subst 1381 5 0 7656 7496
subst 219 0 5 7657 7498
intro 7658
imp 4868 89
all 7660
imp 7661 89
imp 7662 89
imp 7663 2423
spec 646 127 5655
spec 7664 142 7665
mp 7502 7666 5655
mp 5379 7659 7667
mp 123 5655 7668
intro 7669
imp 5244 89
all 7671
spec 1696 282 5655
imp 1593 89
all 7674
spec 1696 17 5655
= 2053 282
imp 7677 89
all 7678
imp 7679 89
imp 6249 2137
imp 7681 89
imp 7682 89
all 7683
imp 7684 89
imp 2102 6264
imp 6258 7686
imp 7687 89
imp 7685 7688
imp 7689 89
imp 7690 89
imp 2121 7691
imp 7692 89
imp 7693 89
imp 6219 7694
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
imp 6213 7699
imp 7700 6282
imp 7701 89
imp 7702 89
all 7703
imp 7486 89
all 7705
imp 7706 89
spec 1734 17 5655
spec 7707 810 7708
= 2640 599
imp 7710 89
all 7711
imp 7712 89
imp 6950 996
imp 1074 6967
all 7715
all 7716
imp 7717 1109
imp 7718 89
imp 7719 89
imp 262 7720
imp 7721 89
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 7728 2137
imp 7729 89
imp 7730 89
all 7731
imp 7732 89
imp 2102 6996
imp 6990 7734
imp 7735 89
imp 7733 7736
imp 7737 89
imp 7738 89
imp 2121 7739
imp 7740 89
imp 7741 89
imp 7714 7742
imp 7743 89
imp 7744 89
all 7745
imp 7746 89
imp 6945 7747
imp 7012 206
imp 7749 89
imp 7748 7750
imp 7751 89
imp 7752 89
all 7753
spec 7707 1524 7708
= 4762 606
imp 7756 89
all 7757
imp 7758 89
= 59 3064
imp 7760 89
all 7761
imp 7762 89
= 1 3035
imp 1372 7764
imp 7763 7765
all 7766
imp 7767 89
imp 6990 7768
imp 7769 89
+ 3064 1
= 7771 51
imp 7772 89
all 7773
imp 7774 89
imp 7775 996
v n19
* 5 7777
s 7778
+ 7779 1
= 7780 288
imp 7781 89
all 7782
imp 7783 89
+ 293 7778
= 142 7785
imp 7786 89
all 7787
imp 7788 89
imp 7789 89
imp 7784 7790
imp 7791 89
imp 281 7792
imp 1074 7793
all 7794
all 7795
imp 7796 1109
imp 7797 89
imp 7798 89
imp 262 7799
imp 7800 89
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
all 7805
imp 7806 89
imp 7807 2137
imp 7808 89
imp 7809 89
all 7810
imp 7811 89
= 247 3064
imp 7813 89
all 7814
imp 7815 89
* 3064 1
= 7817 5
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
imp 2102 7822
imp 7816 7823
imp 7824 89
imp 7812 7825
imp 7826 89
imp 7827 89
imp 2121 7828
imp 7829 89
imp 7830 89
imp 7776 7831
imp 7832 89
imp 7833 89
all 7834
imp 7835 89
imp 7770 7836
imp 7770 89
imp 7838 206
imp 7839 89
imp 7837 7840
imp 7841 89
imp 7842 89
all 7843
spec 7707 1471 7708
= 5782 777
imp 7846 89
all 7847
imp 7848 89
= 59 3027
imp 7850 89
all 7851
imp 7852 89
= 1 3064
imp 1372 7854
imp 7853 7855
all 7856
imp 7857 89
imp 7816 7858
imp 7859 89
+ 3027 1
= 7861 51
imp 7862 89
all 7863
imp 7864 89
imp 7865 996
* 1471 282
= 7867 0
imp 7868 996
v n20
* 5 7870
s 7871
+ 7872 1
= 7873 288
imp 7874 89
all 7875
imp 7876 89
+ 293 7871
= 142 7878
imp 7879 89
all 7880
imp 7881 89
imp 7882 89
imp 7877 7883
imp 7884 89
imp 281 7885
imp 1074 7886
all 7887
all 7888
imp 7889 1109
imp 7890 89
imp 7891 89
imp 262 7892
imp 7893 89
imp 7894 89
all 7895
imp 7896 89
imp 7897 89
all 7898
imp 7899 89
* 2647 599
= 64 7901
imp 7902 89
imp 7900 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
= 247 3027
imp 7909 89
all 7910
imp 7911 89
imp 7868 89
* 3027 1
= 7914 5
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
imp 7913 7919
imp 7912 7920
imp 7921 89
imp 7908 7922
imp 7923 89
imp 7924 89
imp 7869 7925
imp 7926 89
imp 7927 89
imp 7866 7928
imp 7929 89
imp 7930 89
all 7931
imp 7932 89
imp 7860 7933
imp 7860 89
imp 7935 206
imp 7936 89
imp 7934 7937
imp 7938 89
imp 7939 89
all 7940
= 7901 0
imp 7942 996
* 3035 606
= 64 7944
imp 7945 89
imp 1222 7946
imp 7947 89
imp 7948 89
all 7949
imp 7950 89
imp 7942 89
imp 7952 1402
imp 990 7953
imp 7954 89
imp 7951 7955
imp 7956 89
imp 7957 89
imp 7943 7958
imp 7959 89
imp 7960 89
imp 1257 7961
imp 7962 89
imp 7963 89
all 7964
imp 7965 89
imp 1387 7966
imp 7967 1420
imp 7968 89
imp 7969 89
all 7970
imp 7971 89
* 810 127
spec 1734 7973 5655
spec 7972 2647 7974
= 5143 810
imp 7976 89
all 7977
imp 7978 89
+ 1524 2739
+ 7980 1
+ 810 2739
= 7981 7982
imp 7983 89
all 7984
imp 7985 89
+ 1471 5
+ 7987 1
+ 1524 5
= 7988 7989
imp 7990 89
all 7991
imp 7992 89
= 6111 1524
imp 7994 89
all 7995
imp 7996 89
imp 7993 7997
+ 2647 5
+ 7999 1
= 8000 18
imp 8001 89
all 8002
imp 8003 89
= 6214 17
imp 8005 89
all 8006
imp 8007 89
imp 8004 8008
all 8009
spec 181 810 5655
spec 8010 777 8011
spec 7998 18 8012
= 143 7982
imp 8014 89
all 8015
imp 8016 89
= 7981 142
imp 8018 89
all 8019
imp 8020 89
+ 142 127
+ 1471 8022
+ 8023 1
= 8024 282
imp 8025 89
all 8026
imp 8027 89
= 8024 5
imp 8029 89
all 8030
imp 8031 89
imp 7662 8032
imp 8028 8033
+ 777 18
+ 2647 4480
+ 8036 1
= 8037 17
imp 8038 89
all 8039
imp 8040 89
= 8037 5
imp 8042 89
all 8043
imp 8044 89
imp 123 8045
imp 8041 8046
all 8047
+ 810 18
spec 140 8049 5655
spec 8048 127 8050
spec 8034 8035 8051
= 8049 127
= 7980 1
imp 8054 8032
spec 125 8049 5655
spec 8055 127 8056
= 142 1
+ 5 127
= 8059 1
+ 810 5
+ 8061 17
+ 1524 17
+ 8063 127
= 8064 1
+ 17 810
+ 5 8066
= 1 7980
+ 5 17
+ 810 8069
+ 17 127
+ 1524 8071
= 8072 1
+ 810 17
+ 5 8074
+ 17 5883
= 8076 25
+ 1 1524
= 5143 8078
spec 15 810 5655
spec 8079 17 8080
refl 8075
law 8082
subst 8077 8074 8066 8081 8083
+ 1524 25
+ 17 5143
= 8085 8086
+ 1471 8
+ 5 6111
= 8088 8089
all 8090
spec 34 810 5655
spec 8091 5 8092
spec 8087 17 8093
subst 8073 8075 8067 8084 8094
= 7980 5143
= 128 4103
spec 15 17 5655
spec 8097 5 8098
refl 8049
law 8100
subst 8096 18 8069 8099 8101
subst 8054 8070 8067 8095 8102
subst 8068 8049 8067 8103 8101
+ 5 810
+ 8105 17
+ 17 1524
+ 8107 127
= 8108 1
+ 8107 1
= 8110 8086
+ 127 8
= 174 8112
all 8113
spec 23 5 5655
spec 8114 810 8115
spec 8111 17 8116
subst 8109 8075 8067 8084 8117
= 8064 4103
spec 8079 5 8080
refl 8062
law 8121
subst 8119 8061 8105 8120 8122
subst 8065 8106 8067 8118 8123
subst 8065 8067 8049 8104 8124
= 8059 4103
imp 7865 1069
imp 1563 7886
all 8128
all 8129
imp 8130 1582
imp 8131 89
imp 8132 89
imp 262 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
imp 8141 2845
imp 8142 89
imp 8143 89
all 8144
imp 8145 89
imp 2639 7919
imp 7912 8147
imp 8148 89
imp 8146 8149
imp 8150 89
imp 8151 89
imp 2843 8152
imp 8153 89
imp 8154 89
imp 8127 8155
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
imp 7860 8160
imp 7935 996
imp 8162 89
imp 8161 8163
imp 8164 89
= 1524 0
imp 7865 8166
= 1471 0
imp 8168 8166
imp 5889 7886
all 8170
all 8171
= 752 5895
imp 8173 89
all 8174
imp 8175 89
+ 5900 127
= 17 8177
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
imp 8176 8182
imp 8183 89
imp 8184 89
imp 8172 8185
imp 8186 89
imp 8187 89
imp 262 8188
imp 8189 89
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
all 8194
imp 8195 89
= 64 2647
imp 8197 89
imp 8196 8198
imp 8199 89
imp 8200 89
all 8201
imp 8202 89
imp 8168 89
imp 8204 7919
imp 7912 8205
imp 8206 89
imp 8203 8207
imp 8208 89
imp 8209 89
imp 8169 8210
imp 8211 89
imp 8212 89
imp 8167 8213
imp 8214 89
imp 8215 89
all 8216
imp 8217 89
imp 7860 8218
imp 7935 6883
imp 8220 89
imp 8219 8221
imp 8222 89
= 59 5885
imp 8224 89
all 8225
imp 8226 89
= 1 3027
imp 1372 8228
imp 8227 8229
all 8230
imp 8231 89
imp 7912 8232
imp 8233 89
+ 5885 1
= 8235 51
imp 8236 89
all 8237
imp 8238 89
imp 8239 1069
imp 7942 1069
v n21
* 5 8242
s 8243
+ 8244 1
= 8245 288
imp 8246 89
all 8247
imp 8248 89
+ 293 8243
= 142 8250
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
imp 8249 8255
imp 8256 89
imp 281 8257
imp 1563 8258
all 8259
all 8260
imp 8261 1582
imp 8262 89
imp 8263 89
imp 262 8264
imp 8265 89
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
all 8270
imp 8271 89
imp 8272 7946
imp 8273 89
imp 8274 89
all 8275
imp 8276 89
= 247 5885
imp 8278 89
all 8279
imp 8280 89
* 5885 1
= 8282 5
imp 8283 89
all 8284
imp 8285 89
imp 8286 89
imp 7952 8287
imp 8281 8288
imp 8289 89
imp 8277 8290
imp 8291 89
imp 8292 89
imp 8241 8293
imp 8294 89
imp 8295 89
imp 8240 8296
imp 8297 89
imp 8298 89
all 8299
imp 8300 89
imp 8234 8301
imp 8234 89
imp 8303 996
imp 8304 89
imp 8302 8305
imp 8306 89
imp 8239 8168
= 2647 0
imp 8309 8168
imp 6047 8258
all 8311
all 8312
= 752 6053
imp 8314 89
all 8315
imp 8316 89
+ 6058 127
= 17 8318
imp 8319 89
all 8320
imp 8321 89
imp 8322 89
imp 8317 8323
imp 8324 89
imp 8325 89
imp 8313 8326
imp 8327 89
imp 8328 89
imp 262 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
imp 8334 89
all 8335
imp 8336 89
= 64 3035
imp 8338 89
imp 8337 8339
imp 8340 89
imp 8341 89
all 8342
imp 8343 89
imp 8309 89
imp 8345 8287
imp 8281 8346
imp 8347 89
imp 8344 8348
imp 8349 89
imp 8350 89
imp 8310 8351
imp 8352 89
imp 8353 89
imp 8308 8354
imp 8355 89
imp 8356 89
all 8357
imp 8358 89
imp 8234 8359
imp 8303 8166
imp 8361 89
imp 8360 8362
imp 8363 89
imp 8239 996
imp 1074 8258
all 8366
all 8367
imp 8368 1109
imp 8369 89
imp 8370 89
imp 262 8371
imp 8372 89
imp 8373 89
all 8374
imp 8375 89
imp 8376 89
all 8377
imp 8378 89
= 64 606
imp 8380 89
imp 8379 8381
imp 8382 89
imp 8383 89
all 8384
imp 8385 89
imp 4486 89
imp 8387 8287
imp 8281 8388
imp 8389 89
imp 8386 8390
imp 8391 89
imp 8392 89
imp 4505 8393
imp 8394 89
imp 8395 89
imp 8365 8396
imp 8397 89
imp 8398 89
all 8399
imp 8400 89
imp 8234 8401
imp 8303 206
imp 8403 89
imp 8402 8404
imp 8405 89
= 5 5143
imp 8406 8407
imp 8364 8408
imp 8307 8409
= 59 6043
imp 8411 89
all 8412
imp 8413 89
= 1 5885
imp 1372 8415
imp 8414 8416
all 8417
imp 8418 89
imp 8281 8419
imp 8420 89
+ 6043 1
= 8422 51
imp 8423 89
all 8424
imp 8425 89
imp 8426 1388
= 7944 0
imp 8428 1388
v n22
* 5 8430
s 8431
+ 8432 1
= 8433 288
imp 8434 89
all 8435
imp 8436 89
+ 293 8431
= 142 8438
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
imp 8437 8443
imp 8444 89
imp 281 8445
imp 1926 8446
all 8447
all 8448
imp 8449 1946
imp 8450 89
imp 8451 89
imp 262 8452
imp 8453 89
imp 8454 89
all 8455
imp 8456 89
imp 8457 89
all 8458
imp 8459 89
* 3064 777
= 64 8461
imp 8462 89
imp 8460 8463
imp 8464 89
imp 8465 89
all 8466
imp 8467 89
= 247 6043
imp 8469 89
all 8470
imp 8471 89
imp 8428 89
* 6043 1
= 8474 5
imp 8475 89
all 8476
imp 8477 89
imp 8478 89
imp 8473 8479
imp 8472 8480
imp 8481 89
imp 8468 8482
imp 8483 89
imp 8484 89
imp 8429 8485
imp 8486 89
imp 8487 89
imp 8427 8488
imp 8489 89
imp 8490 89
all 8491
imp 8492 89
imp 8421 8493
imp 8421 89
imp 8495 1069
imp 8496 89
imp 8494 8497
imp 8498 89
imp 8426 1069
= 3035 0
imp 8501 1069
imp 1563 8446
all 8503
all 8504
imp 8505 1582
imp 8506 89
imp 8507 89
imp 262 8508
imp 8509 89
imp 8510 89
all 8511
imp 8512 89
imp 8513 89
all 8514
imp 8515 89
= 64 3064
imp 8517 89
imp 8516 8518
imp 8519 89
imp 8520 89
all 8521
imp 8522 89
imp 8501 89
imp 8524 8479
imp 8472 8525
imp 8526 89
imp 8523 8527
imp 8528 89
imp 8529 89
imp 8502 8530
imp 8531 89
imp 8532 89
imp 8500 8533
imp 8534 89
imp 8535 89
all 8536
imp 8537 89
imp 8421 8538
imp 8495 996
imp 8540 89
imp 8539 8541
imp 8542 89
imp 8426 996
imp 6577 996
imp 1074 8446
all 8546
all 8547
imp 8548 1109
imp 8549 89
imp 8550 89
imp 262 8551
imp 8552 89
imp 8553 89
all 8554
imp 8555 89
imp 8556 89
all 8557
imp 8558 89
= 64 777
imp 8560 89
imp 8559 8561
imp 8562 89
imp 8563 89
all 8564
imp 8565 89
imp 6577 89
imp 8567 8479
imp 8472 8568
imp 8569 89
imp 8566 8570
imp 8571 89
imp 8572 89
imp 8545 8573
imp 8574 89
imp 8575 89
imp 8544 8576
imp 8577 89
imp 8578 89
all 8579
imp 8580 89
imp 8421 8581
imp 8495 206
imp 8583 89
imp 8582 8584
imp 8585 89
imp 8586 2896
imp 8543 8587
imp 8499 8588
all 8589
= 59 6786
imp 8591 89
all 8592
imp 8593 89
= 1 6043
imp 1372 8595
imp 8594 8596
all 8597
imp 8598 89
imp 8472 8599
imp 8600 89
+ 6786 1
= 8602 51
imp 8603 89
all 8604
imp 8605 89
imp 8606 1388
= 8461 0
imp 8608 1388
v n23
* 5 8610
s 8611
+ 8612 1
= 8613 288
imp 8614 89
all 8615
imp 8616 89
+ 293 8611
= 142 8618
imp 8619 89
all 8620
imp 8621 89
imp 8622 89
imp 8617 8623
imp 8624 89
imp 281 8625
imp 1926 8626
all 8627
all 8628
imp 8629 1946
imp 8630 89
imp 8631 89
imp 262 8632
imp 8633 89
imp 8634 89
all 8635
imp 8636 89
imp 8637 89
all 8638
imp 8639 89
* 3027 810
= 64 8641
imp 8642 89
imp 8640 8643
imp 8644 89
imp 8645 89
all 8646
imp 8647 89
= 247 6786
imp 8649 89
all 8650
imp 8651 89
imp 8608 89
* 6786 1
= 8654 5
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
imp 8653 8659
imp 8652 8660
imp 8661 89
imp 8648 8662
imp 8663 89
imp 8664 89
imp 8609 8665
imp 8666 89
imp 8667 89
imp 8607 8668
imp 8669 89
imp 8670 89
all 8671
imp 8672 89
imp 8601 8673
imp 8601 89
imp 8675 1069
imp 8676 89
imp 8674 8677
imp 8678 89
imp 8606 1069
= 3064 0
imp 8681 1069
imp 1563 8626
all 8683
all 8684
imp 8685 1582
imp 8686 89
imp 8687 89
imp 262 8688
imp 8689 89
imp 8690 89
all 8691
imp 8692 89
imp 8693 89
all 8694
imp 8695 89
= 64 3027
imp 8697 89
imp 8696 8698
imp 8699 89
imp 8700 89
all 8701
imp 8702 89
imp 8681 89
imp 8704 8659
imp 8652 8705
imp 8706 89
imp 8703 8707
imp 8708 89
imp 8709 89
imp 8682 8710
imp 8711 89
imp 8712 89
imp 8680 8713
imp 8714 89
imp 8715 89
all 8716
imp 8717 89
imp 8601 8718
imp 8675 996
imp 8720 89
imp 8719 8721
imp 8722 89
imp 8606 996
imp 6725 996
imp 1074 8626
all 8726
all 8727
imp 8728 1109
imp 8729 89
imp 8730 89
imp 262 8731
imp 8732 89
imp 8733 89
all 8734
imp 8735 89
imp 8736 89
all 8737
imp 8738 89
= 64 810
imp 8740 89
imp 8739 8741
imp 8742 89
imp 8743 89
all 8744
imp 8745 89
imp 6725 89
imp 8747 8659
imp 8652 8748
imp 8749 89
imp 8746 8750
imp 8751 89
imp 8752 89
imp 8725 8753
imp 8754 89
imp 8755 89
imp 8724 8756
imp 8757 89
imp 8758 89
all 8759
imp 8760 89
imp 8601 8761
imp 8675 206
imp 8763 89
imp 8762 8764
imp 8765 89
imp 8766 2896
imp 8723 8767
imp 8679 8768
all 8769
all 8770
imp 8166 89
= 59 7777
imp 8773 89
all 8774
imp 8775 89
= 1 6786
imp 1372 8777
imp 8776 8778
all 8779
imp 8780 89
imp 8652 8781
imp 8782 89
+ 7777 1
= 8784 51
imp 8785 89
all 8786
imp 8787 89
imp 8788 1388
* 3027 142
= 8790 0
imp 8791 1388
v n24
* 5 8793
s 8794
+ 8795 1
= 8796 288
imp 8797 89
all 8798
imp 8799 89
+ 293 8794
= 142 8801
imp 8802 89
all 8803
imp 8804 89
imp 8805 89
imp 8800 8806
imp 8807 89
imp 281 8808
imp 1926 8809
all 8810
all 8811
imp 8812 1946
imp 8813 89
imp 8814 89
imp 262 8815
imp 8816 89
imp 8817 89
all 8818
imp 8819 89
imp 8820 89
all 8821
imp 8822 89
* 5885 282
= 64 8824
imp 8825 89
imp 8823 8826
imp 8827 89
imp 8828 89
all 8829
imp 8830 89
= 247 7777
imp 8832 89
all 8833
imp 8834 89
imp 8791 89
* 7777 1
= 8837 5
imp 8838 89
all 8839
imp 8840 89
imp 8841 89
imp 8836 8842
imp 8835 8843
imp 8844 89
imp 8831 8845
imp 8846 89
imp 8847 89
imp 8792 8848
imp 8849 89
imp 8850 89
imp 8789 8851
imp 8852 89
imp 8853 89
all 8854
imp 8855 89
imp 8783 8856
imp 8783 89
imp 8858 1069
imp 8859 89
imp 8857 8860
imp 8861 89
imp 8788 1069
= 3027 0
imp 8864 1069
imp 1563 8809
all 8866
all 8867
imp 8868 1582
imp 8869 89
imp 8870 89
imp 262 8871
imp 8872 89
imp 8873 89
all 8874
imp 8875 89
imp 8876 89
all 8877
imp 8878 89
= 64 5885
imp 8880 89
imp 8879 8881
imp 8882 89
imp 8883 89
all 8884
imp 8885 89
imp 8864 89
imp 8887 8842
imp 8835 8888
imp 8889 89
imp 8886 8890
imp 8891 89
imp 8892 89
imp 8865 8893
imp 8894 89
imp 8895 89
imp 8863 8896
imp 8897 89
imp 8898 89
all 8899
imp 8900 89
imp 8783 8901
imp 8858 996
imp 8903 89
imp 8902 8904
imp 8905 89
imp 8788 996
imp 1074 8809
all 8908
all 8909
imp 8910 1109
imp 8911 89
imp 8912 89
imp 262 8913
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
all 8919
imp 8920 89
imp 8921 2137
imp 8922 89
imp 8923 89
all 8924
imp 8925 89
imp 2102 8842
imp 8835 8927
imp 8928 89
imp 8926 8929
imp 8930 89
imp 8931 89
imp 2121 8932
imp 8933 89
imp 8934 89
imp 8907 8935
imp 8936 89
imp 8937 89
all 8938
imp 8939 89
imp 8783 8940
imp 8858 206
imp 8942 89
imp 8941 8943
imp 8944 89
imp 8945 2896
imp 8906 8946
imp 8862 8947
all 8948
all 8949
all 8950
imp 207 8951
imp 8204 8952
= 59 7870
imp 8954 89
all 8955
imp 8956 89
= 1 7777
imp 1372 8958
imp 8957 8959
all 8960
imp 8961 89
imp 8835 8962
imp 8963 89
+ 7870 1
= 8965 51
imp 8966 89
all 8967
imp 8968 89
imp 8969 1388
v n25
* 5 8971
s 8972
+ 8973 1
= 8974 288
imp 8975 89
all 8976
imp 8977 89
+ 293 8972
= 142 8979
imp 8980 89
all 8981
imp 8982 89
imp 8983 89
imp 8978 8984
imp 8985 89
imp 281 8986
imp 1926 8987
all 8988
all 8989
imp 8990 1946
imp 8991 89
imp 8992 89
imp 262 8993
imp 8994 89
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
all 8999
imp 9000 89
imp 9001 2823
imp 9002 89
imp 9003 89
all 9004
imp 9005 89
= 247 7870
imp 9007 89
all 9008
imp 9009 89
* 7870 1
= 9011 5
imp 9012 89
all 9013
imp 9014 89
imp 9015 89
imp 2791 9016
imp 9010 9017
imp 9018 89
imp 9006 9019
imp 9020 89
imp 9021 89
imp 2821 9022
imp 9023 89
imp 9024 89
imp 8970 9025
imp 9026 89
imp 9027 89
all 9028
imp 9029 89
imp 8964 9030
imp 8964 89
imp 9032 1069
imp 9033 89
imp 9031 9034
imp 9035 89
imp 8969 1069
imp 1563 8987
all 9038
all 9039
imp 9040 1582
imp 9041 89
imp 9042 89
imp 262 9043
imp 9044 89
imp 9045 89
all 9046
imp 9047 89
imp 9048 89
all 9049
imp 9050 89
imp 9051 2845
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
imp 2639 9016
imp 9010 9057
imp 9058 89
imp 9056 9059
imp 9060 89
imp 9061 89
imp 2843 9062
imp 9063 89
imp 9064 89
imp 9037 9065
imp 9066 89
imp 9067 89
all 9068
imp 9069 89
imp 8964 9070
imp 9032 996
imp 9072 89
imp 9071 9073
imp 9074 89
imp 8969 996
imp 1074 8987
all 9077
all 9078
imp 9079 1109
imp 9080 89
imp 9081 89
imp 262 9082
imp 9083 89
imp 9084 89
all 9085
imp 9086 89
imp 9087 89
all 9088
imp 9089 89
imp 9090 2137
imp 9091 89
imp 9092 89
all 9093
imp 9094 89
imp 2102 9016
imp 9010 9096
imp 9097 89
imp 9095 9098
imp 9099 89
imp 9100 89
imp 2121 9101
imp 9102 89
imp 9103 89
imp 9076 9104
imp 9105 89
imp 9106 89
all 9107
imp 9108 89
imp 8964 9109
imp 9032 206
imp 9111 89
imp 9110 9112
imp 9113 89
imp 9114 2896
imp 9075 9115
imp 9036 9116
all 9117
all 9118
all 9119
imp 207 9120
imp 2820 9121
all 9122
spec 2945 3035 5655
spec 9123 1524 9124
spec 8953 142 9125
= 0 1524
= 319 1471
imp 9128 89
all 9129
imp 9130 89
imp 332 7209
spec 204 0 5655
spec 9132 1524 9133
+ 3036 1
= 9135 2647
imp 9136 89
all 9137
imp 9138 89
imp 9139 8166
= 6214 3035
imp 9141 89
all 9142
imp 9143 89
+ 3027 127
= 9145 5885
= 184 8242
imp 9147 89
all 9148
imp 9149 89
imp 9150 1491
all 9151
all 9152
s 7777
* 9154 5
s 9155
= 1495 9156
imp 9157 89
all 9158
imp 9159 89
* 1 9156
+ 9161 282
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
imp 262 9173
imp 9174 89
imp 9175 89
all 9176
imp 9177 89
imp 9178 89
all 9179
imp 9180 89
= 184 7870
imp 9182 89
all 9183
imp 9184 89
imp 9185 1491
all 9186
all 9187
s 6786
* 9189 5
s 9190
= 649 9191
imp 9192 89
all 9193
imp 9194 89
* 1 9191
+ 9196 142
= 17 9197
imp 9198 89
all 9199
imp 9200 89
imp 9201 89
imp 9195 9202
imp 9203 89
imp 9204 89
imp 9188 9205
imp 9206 89
imp 9207 89
imp 262 9208
imp 9209 89
imp 9210 89
all 9211
imp 9212 89
imp 9213 89
all 9214
imp 9215 89
* 59 3064
= 9217 17
imp 9218 89
imp 1593 9219
imp 9220 89
imp 9221 89
imp 9216 9222
imp 9223 89
imp 9224 89
imp 9181 9225
imp 9226 89
imp 9227 89
imp 9146 9228
imp 9229 89
imp 9230 89
all 9231
imp 9232 89
imp 9233 89
all 9234
imp 9235 89
imp 9236 89
all 9237
imp 9238 89
imp 9239 89
all 9240
imp 9241 89
imp 9144 9242
imp 9243 89
imp 9140 9244
imp 9245 89
= 6946 3064
imp 9247 89
all 9248
imp 9249 89
+ 5893 1
= 9251 3035
imp 9252 89
all 9253
imp 9254 89
imp 9255 206
+ 5885 127
= 9257 6043
= 184 8430
imp 9259 89
all 9260
imp 9261 89
imp 9262 1491
all 9263
all 9264
s 7870
* 9266 5
s 9267
= 1495 9268
imp 9269 89
all 9270
imp 9271 89
* 1 9268
+ 9273 282
= 17 9274
imp 9275 89
all 9276
imp 9277 89
imp 9278 89
imp 9272 9279
imp 9280 89
imp 9281 89
imp 9265 9282
imp 9283 89
imp 9284 89
imp 262 9285
imp 9286 89
imp 9287 89
all 9288
imp 9289 89
imp 9290 89
all 9291
imp 9292 89
= 649 9156
imp 9294 89
all 9295
imp 9296 89
+ 9161 142
= 17 9298
imp 9299 89
all 9300
imp 9301 89
imp 9302 89
imp 9297 9303
imp 9304 89
imp 9305 89
imp 9153 9306
imp 9307 89
imp 9308 89
imp 262 9309
imp 9310 89
imp 9311 89
all 9312
imp 9313 89
imp 9314 89
all 9315
imp 9316 89
imp 9317 1599
imp 9318 89
imp 9319 89
imp 9293 9320
imp 9321 89
imp 9322 89
imp 9258 9323
imp 9324 89
imp 9325 89
all 9326
imp 9327 89
imp 9328 89
all 9329
imp 9330 89
imp 9331 89
all 9332
imp 9333 89
imp 9334 89
all 9335
imp 9336 89
imp 9250 9337
imp 9338 89
imp 9256 9339
imp 9340 89
imp 9341 332
imp 9250 9342
= 25 3027
imp 9344 89
all 9345
imp 9346 89
+ 6051 1
= 9348 17
imp 9349 89
all 9350
imp 9351 89
imp 9352 206
= 1469 6786
= 184 8610
imp 9355 89
all 9356
imp 9357 89
imp 9358 1491
all 9359
all 9360
s 8242
* 9362 5
s 9363
= 1495 9364
imp 9365 89
all 9366
imp 9367 89
* 1 9364
+ 9369 282
= 17 9370
imp 9371 89
all 9372
imp 9373 89
imp 9374 89
imp 9368 9375
imp 9376 89
imp 9377 89
imp 9361 9378
imp 9379 89
imp 9380 89
imp 262 9381
imp 9382 89
imp 9383 89
all 9384
imp 9385 89
imp 9386 89
all 9387
imp 9388 89
imp 9389 1602
imp 9390 89
imp 9391 89
imp 9354 9392
imp 9393 89
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
all 9398
imp 9399 89
imp 9400 89
all 9401
imp 9402 89
imp 9403 89
all 9404
imp 9405 89
imp 9347 9406
imp 9407 89
imp 9353 9408
imp 9409 89
imp 9410 332
imp 9347 9411
all 9412
spec 3145 2647 5655
spec 9413 1471 9414
spec 9343 1524 9415
mp 9144 9416 5655
mp 9246 9417 5655
mp 9131 9134 9418
refl 1524
law 9420
subst 6207 1524 0 5655 9421
mp 9127 9419 9422
intro 9423
mp 8772 9126 9424
= 0 142
spec 9132 142 9133
= 3015 5102
imp 9428 89
all 9429
imp 9430 89
+ 5107 606
= 17 9432
imp 9433 89
all 9434
imp 9435 89
imp 9436 89
imp 9431 9437
imp 9438 89
imp 9439 89
imp 5100 9440
imp 9441 89
imp 9442 89
imp 262 9443
imp 9444 89
imp 9445 89
all 9446
imp 9447 89
imp 9448 89
all 9449
imp 9450 89
= 752 3207
imp 9452 89
all 9453
imp 9454 89
+ 3212 127
= 17 9456
imp 9457 89
all 9458
imp 9459 89
imp 9460 89
imp 9455 9461
imp 9462 89
imp 9463 89
imp 3204 9464
imp 9465 89
imp 9466 89
imp 262 9467
imp 9468 89
imp 9469 89
all 9470
imp 9471 89
imp 9472 89
all 9473
imp 9474 89
imp 9475 332
spec 2997 606 5655
spec 9476 142 9477
mp 9451 9478 5655
mp 4563 9427 9479
refl 142
law 9481
subst 3613 142 0 5655 9482
mp 9426 9480 9483
intro 9484
mp 2102 9425 9485
spec 8771 1 9486
spec 8590 810 9487
spec 8410 5 9488
mp 7939 9489 5655
mp 8223 9490 5655
mp 8165 9491 5655
refl 42
law 9493
subst 8126 1 8061 9492 9494
subst 8060 8062 8049 8125 9495
imp 7865 1388
imp 4486 1388
imp 1926 7886
all 9499
all 9500
imp 9501 1946
imp 9502 89
imp 9503 89
imp 262 9504
imp 9505 89
imp 9506 89
all 9507
imp 9508 89
imp 9509 89
all 9510
imp 9511 89
imp 9512 8381
imp 9513 89
imp 9514 89
all 9515
imp 9516 89
imp 8387 7919
imp 7912 9518
imp 9519 89
imp 9517 9520
imp 9521 89
imp 9522 89
imp 9498 9523
imp 9524 89
imp 9525 89
imp 9497 9526
imp 9527 89
imp 9528 89
all 9529
imp 9530 89
imp 7860 9531
imp 7935 1069
imp 9533 89
imp 9532 9534
imp 9535 89
imp 7865 2059
* 7867 599
= 9538 0
imp 9539 2059
imp 1528 7886
all 9541
all 9542
imp 9543 3601
imp 9544 89
imp 9545 89
imp 262 9546
imp 9547 89
imp 9548 89
all 9549
imp 9550 89
imp 9551 89
all 9552
imp 9553 89
* 7901 606
= 64 9555
imp 9556 89
imp 9554 9557
imp 9558 89
imp 9559 89
all 9560
imp 9561 89
imp 9539 89
imp 9563 7919
imp 7912 9564
imp 9565 89
imp 9562 9566
imp 9567 89
imp 9568 89
imp 9540 9569
imp 9570 89
imp 9571 89
imp 9537 9572
imp 9573 89
imp 9574 89
all 9575
imp 9576 89
imp 7860 9577
imp 7935 1388
imp 9579 89
imp 9578 9580
imp 9581 89
imp 8239 2638
= 9555 0
imp 9584 2638
imp 1475 8258
all 9586
all 9587
imp 9588 5181
imp 9589 89
imp 9590 89
imp 262 9591
imp 9592 89
imp 9593 89
all 9594
imp 9595 89
imp 9596 89
all 9597
imp 9598 89
* 7944 777
= 64 9600
imp 9601 89
imp 9599 9602
imp 9603 89
imp 9604 89
all 9605
imp 9606 89
imp 9584 89
imp 9608 8287
imp 8281 9609
imp 9610 89
imp 9607 9611
imp 9612 89
imp 9613 89
imp 9585 9614
imp 9615 89
imp 9616 89
imp 9583 9617
imp 9618 89
imp 9619 89
all 9620
imp 9621 89
imp 8234 9622
imp 8303 2059
imp 9624 89
imp 9623 9625
imp 9626 89
imp 8379 8561
imp 9628 89
imp 9629 89
all 9630
imp 9631 89
imp 8567 8287
imp 8281 9633
imp 9634 89
imp 9632 9635
imp 9636 89
imp 9637 89
imp 8545 9638
imp 9639 89
imp 9640 89
imp 8365 9641
imp 9642 89
imp 9643 89
all 9644
imp 9645 89
imp 8234 9646
imp 9647 8404
imp 9648 89
= 142 8
imp 9649 9650
imp 8307 9651
imp 9627 9652
imp 8426 4486
= 9600 0
imp 9655 4486
imp 5097 8446
all 9657
all 9658
imp 9659 5116
imp 9660 89
imp 9661 89
imp 262 9662
imp 9663 89
imp 9664 89
all 9665
imp 9666 89
imp 9667 89
all 9668
imp 9669 89
* 8461 810
= 64 9671
imp 9672 89
imp 9670 9673
imp 9674 89
imp 9675 89
all 9676
imp 9677 89
imp 9655 89
imp 9679 8479
imp 8472 9680
imp 9681 89
imp 9678 9682
imp 9683 89
imp 9684 89
imp 9656 9685
imp 9686 89
imp 9687 89
imp 9654 9688
imp 9689 89
imp 9690 89
all 9691
imp 9692 89
imp 8421 9693
imp 8495 2638
imp 9695 89
imp 9694 9696
imp 9697 89
imp 8428 1069
imp 8516 8463
imp 9700 89
imp 9701 89
all 9702
imp 9703 89
imp 9704 8482
imp 9705 89
imp 9706 89
imp 9699 9707
imp 9708 89
imp 9709 89
imp 8500 9710
imp 9711 89
imp 9712 89
all 9713
imp 9714 89
imp 8421 9715
imp 9716 8541
imp 9717 89
imp 8559 8741
imp 9719 89
imp 9720 89
all 9721
imp 9722 89
imp 8747 8479
imp 8472 9724
imp 9725 89
imp 9723 9726
imp 9727 89
imp 9728 89
imp 8725 9729
imp 9730 89
imp 9731 89
imp 8544 9732
imp 9733 89
imp 9734 89
all 9735
imp 9736 89
imp 8421 9737
imp 9738 8584
imp 9739 89
= 282 8
imp 9740 9741
imp 9718 9742
imp 9698 9743
all 9744
= 9671 0
imp 9746 1388
* 8641 1524
= 64 9748
imp 9749 89
imp 8640 9750
imp 9751 89
imp 9752 89
all 9753
imp 9754 89
imp 9746 89
imp 9756 8659
imp 8652 9757
imp 9758 89
imp 9755 9759
imp 9760 89
imp 9761 89
imp 9747 9762
imp 9763 89
imp 9764 89
imp 8607 9765
imp 9766 89
imp 9767 89
all 9768
imp 9769 89
imp 8601 9770
imp 9771 8677
imp 9772 89
imp 8608 1069
imp 8696 8643
imp 9775 89
imp 9776 89
all 9777
imp 9778 89
imp 9779 8662
imp 9780 89
imp 9781 89
imp 9774 9782
imp 9783 89
imp 9784 89
imp 8680 9785
imp 9786 89
imp 9787 89
all 9788
imp 9789 89
imp 8601 9790
imp 9791 8721
imp 9792 89
imp 6883 996
= 64 1524
imp 9795 89
imp 8739 9796
imp 9797 89
imp 9798 89
all 9799
imp 9800 89
imp 6883 89
imp 9802 8659
imp 8652 9803
imp 9804 89
imp 9801 9805
imp 9806 89
imp 9807 89
imp 9794 9808
imp 9809 89
imp 9810 89
imp 8724 9811
imp 9812 89
imp 9813 89
all 9814
imp 9815 89
imp 8601 9816
imp 9817 8764
imp 9818 89
imp 9819 2896
imp 9793 9820
imp 9773 9821
all 9822
all 9823
* 1524 142
= 9825 0
imp 9826 89
* 8641 142
= 9828 0
imp 9829 1388
* 5885 1524
* 9831 282
= 64 9832
imp 9833 89
imp 8823 9834
imp 9835 89
imp 9836 89
all 9837
imp 9838 89
imp 9829 89
imp 9840 8842
imp 8835 9841
imp 9842 89
imp 9839 9843
imp 9844 89
imp 9845 89
imp 9830 9846
imp 9847 89
imp 9848 89
imp 8789 9849
imp 9850 89
imp 9851 89
all 9852
imp 9853 89
imp 8783 9854
imp 9855 8860
imp 9856 89
= 8641 0
imp 9858 1069
= 64 9831
imp 9860 89
imp 8879 9861
imp 9862 89
imp 9863 89
all 9864
imp 9865 89
imp 9858 89
imp 9867 8842
imp 8835 9868
imp 9869 89
imp 9866 9870
imp 9871 89
imp 9872 89
imp 9859 9873
imp 9874 89
imp 9875 89
imp 8863 9876
imp 9877 89
imp 9878 89
all 9879
imp 9880 89
imp 8783 9881
imp 9882 8904
imp 9883 89
imp 9884 8946
imp 9857 9885
all 9886
all 9887
all 9888
imp 207 9889
imp 7913 9890
spec 9123 9825 9124
spec 9891 282 9892
= 0 9825
= 319 7867
imp 9895 89
all 9896
imp 9897 89
spec 9132 9825 9133
= 319 2647
imp 9900 89
all 9901
imp 9902 89
* 2647 5
= 319 9904
imp 9905 89
all 9906
imp 9907 89
imp 332 9908
imp 9903 9909
spec 339 1524 5655
spec 9910 142 9911
mp 9131 9912 9418
mp 4563 9913 9479
mp 9898 9899 9914
= 1 7867
refl 9825
law 9917
subst 9916 9825 0 5655 9918
mp 9894 9915 9919
intro 9920
mp 9827 9893 9921
spec 9132 282 9133
= 4842 5895
imp 9924 89
all 9925
imp 9926 89
+ 5900 777
= 17 9928
imp 9929 89
all 9930
imp 9931 89
imp 9932 89
imp 9927 9933
imp 9934 89
imp 9935 89
imp 5892 9936
imp 9937 89
imp 9938 89
imp 262 9939
imp 9940 89
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
all 9945
imp 9946 89
imp 6050 8326
imp 9948 89
imp 9949 89
imp 262 9950
imp 9951 89
imp 9952 89
all 9953
imp 9954 89
imp 9955 89
all 9956
imp 9957 89
imp 9958 332
spec 2997 1471 5655
spec 9959 282 9960
mp 9947 9961 5655
mp 4894 9923 9962
refl 282
law 9964
subst 2913 282 0 5655 9965
mp 7202 9963 9966
intro 9967
mp 2639 9922 9968
spec 9824 127 9969
spec 9745 1 9970
spec 9653 17 9971
imp 9599 3377
imp 9973 89
imp 9974 89
all 9975
imp 9976 89
imp 2820 8287
imp 8281 9978
imp 9979 89
imp 9977 9980
imp 9981 89
imp 9982 89
imp 5149 9983
imp 9984 89
imp 9985 89
imp 9583 9986
imp 9987 89
imp 9988 89
all 9989
imp 9990 89
imp 8234 9991
imp 9992 9625
imp 9993 89
* 9825 282
= 1 9538
+ 2647 5885
= 184 9997
imp 9998 89
all 9999
imp 10000 89
imp 10001 1491
all 10002
all 10003
+ 1524 3064
s 10005
* 10006 5
s 10007
= 6032 10008
imp 10009 89
all 10010
imp 10011 89
* 1 10008
+ 10013 810
= 17 10014
imp 10015 89
all 10016
imp 10017 89
imp 10018 89
imp 10012 10019
imp 10020 89
imp 10021 89
imp 10004 10022
imp 10023 89
imp 10024 89
imp 262 10025
imp 10026 89
imp 10027 89
all 10028
imp 10029 89
imp 10030 89
all 10031
imp 10032 89
+ 777 2647
s 10034
+ 10035 1
= 10036 2647
imp 10037 89
all 10038
imp 10039 89
imp 10040 8166
= 6214 10034
imp 10042 89
all 10043
imp 10044 89
+ 1471 3027
= 9145 10046
+ 5885 7870
= 184 10048
imp 10049 89
all 10050
imp 10051 89
imp 10052 1491
all 10053
all 10054
+ 3064 6786
s 10056
* 10057 5
s 10058
= 1495 10059
imp 10060 89
all 10061
imp 10062 89
* 1 10059
+ 10064 282
= 17 10065
imp 10066 89
all 10067
imp 10068 89
imp 10069 89
imp 10063 10070
imp 10071 89
imp 10072 89
imp 10055 10073
imp 10074 89
imp 10075 89
imp 262 10076
imp 10077 89
imp 10078 89
all 10079
imp 10080 89
imp 10081 89
all 10082
imp 10083 89
imp 10084 9225
imp 10085 89
imp 10086 89
imp 10047 10087
imp 10088 89
imp 10089 89
all 10090
imp 10091 89
imp 10092 89
all 10093
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
imp 10098 89
all 10099
imp 10100 89
imp 10045 10101
imp 10102 89
imp 10041 10103
imp 10104 89
+ 810 3035
s 10106
+ 10107 1
= 10108 3035
imp 10109 89
all 10110
imp 10111 89
imp 10112 8168
= 6946 10106
imp 10114 89
all 10115
imp 10116 89
= 9257 9997
+ 6043 8242
= 184 10119
imp 10120 89
all 10121
imp 10122 89
imp 10123 1491
all 10124
all 10125
+ 3027 7777
s 10127
* 10128 5
s 10129
= 1495 10130
imp 10131 89
all 10132
imp 10133 89
* 1 10130
+ 10135 282
= 17 10136
imp 10137 89
all 10138
imp 10139 89
imp 10140 89
imp 10134 10141
imp 10142 89
imp 10143 89
imp 10126 10144
imp 10145 89
imp 10146 89
imp 262 10147
imp 10148 89
imp 10149 89
all 10150
imp 10151 89
imp 10152 89
all 10153
imp 10154 89
* 59 3027
= 10156 17
imp 10157 89
imp 1593 10158
imp 10159 89
imp 10160 89
imp 9317 10161
imp 10162 89
imp 10163 89
imp 10155 10164
imp 10165 89
imp 10166 89
imp 10118 10167
imp 10168 89
imp 10169 89
all 10170
imp 10171 89
imp 10172 89
all 10173
imp 10174 89
imp 10175 89
all 10176
imp 10177 89
imp 10178 89
all 10179
imp 10180 89
imp 10117 10181
imp 10182 89
imp 10113 10183
imp 10184 89
= 4842 3207
imp 10186 89
all 10187
imp 10188 89
+ 3212 777
= 17 10190
imp 10191 89
all 10192
imp 10193 89
imp 10194 89
imp 10189 10195
imp 10196 89
imp 10197 89
imp 3204 10198
imp 10199 89
imp 10200 89
imp 262 10201
imp 10202 89
imp 10203 89
all 10204
imp 10205 89
imp 10206 89
all 10207
imp 10208 89
= 6032 6053
imp 10210 89
all 10211
imp 10212 89
+ 6058 810
= 17 10214
imp 10215 89
all 10216
imp 10217 89
imp 10218 89
imp 10213 10219
imp 10220 89
imp 10221 89
imp 6050 10222
imp 10223 89
imp 10224 89
imp 262 10225
imp 10226 89
imp 10227 89
all 10228
imp 10229 89
imp 10230 89
all 10231
imp 10232 89
+ 3035 6043
= 184 10234
imp 10235 89
all 10236
imp 10237 89
imp 10238 1491
all 10239
all 10240
s 10046
* 10242 5
s 10243
= 752 10244
imp 10245 89
all 10246
imp 10247 89
* 1 10244
+ 10249 127
= 17 10250
imp 10251 89
all 10252
imp 10253 89
imp 10254 89
imp 10248 10255
imp 10256 89
imp 10257 89
imp 10241 10258
imp 10259 89
imp 10260 89
imp 262 10261
imp 10262 89
imp 10263 89
all 10264
imp 10265 89
imp 10266 89
all 10267
imp 10268 89
= 9538 1
imp 10269 10270
imp 10233 10271
imp 10209 10272
imp 10185 10273
+ 10006 1
= 10275 3064
imp 10276 89
all 10277
imp 10278 89
imp 10279 8309
= 7771 10005
imp 10281 89
all 10282
imp 10283 89
+ 6043 127
= 10285 10234
+ 6786 8430
= 184 10287
imp 10288 89
all 10289
imp 10290 89
imp 10291 1491
all 10292
all 10293
s 10048
* 10295 5
s 10296
= 1495 10297
imp 10298 89
all 10299
imp 10300 89
* 1 10297
+ 10302 282
= 17 10303
imp 10304 89
all 10305
imp 10306 89
imp 10307 89
imp 10301 10308
imp 10309 89
imp 10310 89
imp 10294 10311
imp 10312 89
imp 10313 89
imp 262 10314
imp 10315 89
imp 10316 89
all 10317
imp 10318 89
imp 10319 89
all 10320
imp 10321 89
= 649 9268
imp 10323 89
all 10324
imp 10325 89
+ 9273 142
= 17 10327
imp 10328 89
all 10329
imp 10330 89
imp 10331 89
imp 10326 10332
imp 10333 89
imp 10334 89
imp 9265 10335
imp 10336 89
imp 10337 89
imp 262 10338
imp 10339 89
imp 10340 89
all 10341
imp 10342 89
imp 10343 89
all 10344
imp 10345 89
* 59 5885
= 10347 17
imp 10348 89
imp 1593 10349
imp 10350 89
imp 10351 89
imp 10346 10352
imp 10353 89
imp 10354 89
imp 10322 10355
imp 10356 89
imp 10357 89
imp 10286 10358
imp 10359 89
imp 10360 89
all 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
imp 10366 89
all 10367
imp 10368 89
imp 10369 89
all 10370
imp 10371 89
imp 10284 10372
imp 10373 89
imp 10280 10374
imp 10375 89
= 6032 3074
imp 10377 89
all 10378
imp 10379 89
+ 3079 810
= 17 10381
imp 10382 89
all 10383
imp 10384 89
imp 10385 89
imp 10380 10386
imp 10387 89
imp 10388 89
imp 3071 10389
imp 10390 89
imp 10391 89
imp 262 10392
imp 10393 89
imp 10394 89
all 10395
imp 10396 89
imp 10397 89
all 10398
imp 10399 89
= 649 6796
imp 10401 89
all 10402
imp 10403 89
+ 6801 142
= 17 10405
imp 10406 89
all 10407
imp 10408 89
imp 10409 89
imp 10404 10410
imp 10411 89
imp 10412 89
imp 6793 10413
imp 10414 89
imp 10415 89
imp 262 10416
imp 10417 89
imp 10418 89
all 10419
imp 10420 89
imp 10421 89
all 10422
imp 10423 89
= 184 10056
imp 10425 89
all 10426
imp 10427 89
imp 10428 1491
all 10429
all 10430
s 9997
* 10432 5
s 10433
= 752 10434
imp 10435 89
all 10436
imp 10437 89
* 1 10434
+ 10439 127
= 17 10440
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
imp 10438 10445
imp 10446 89
imp 10447 89
imp 10431 10448
imp 10449 89
imp 10450 89
imp 262 10451
imp 10452 89
imp 10453 89
all 10454
imp 10455 89
imp 10456 89
all 10457
imp 10458 89
* 7901 5
= 10460 1
imp 10459 10461
imp 10424 10462
imp 10400 10463
imp 10376 10464
all 10465
+ 10242 1
= 10467 3027
imp 10468 89
all 10469
imp 10470 89
imp 10471 8501
= 7861 10046
imp 10473 89
all 10474
imp 10475 89
+ 6786 127
= 10477 10056
+ 7777 8610
= 184 10479
imp 10480 89
all 10481
imp 10482 89
imp 10483 1491
all 10484
all 10485
s 10119
* 10487 5
s 10488
= 1495 10489
imp 10490 89
all 10491
imp 10492 89
* 1 10489
+ 10494 282
= 17 10495
imp 10496 89
all 10497
imp 10498 89
imp 10499 89
imp 10493 10500
imp 10501 89
imp 10502 89
imp 10486 10503
imp 10504 89
imp 10505 89
imp 262 10506
imp 10507 89
imp 10508 89
all 10509
imp 10510 89
imp 10511 89
all 10512
imp 10513 89
= 649 9364
imp 10515 89
all 10516
imp 10517 89
+ 9369 142
= 17 10519
imp 10520 89
all 10521
imp 10522 89
imp 10523 89
imp 10518 10524
imp 10525 89
imp 10526 89
imp 9361 10527
imp 10528 89
imp 10529 89
imp 262 10530
imp 10531 89
imp 10532 89
all 10533
imp 10534 89
imp 10535 89
all 10536
imp 10537 89
* 59 6043
= 10539 17
imp 10540 89
imp 1593 10541
imp 10542 89
imp 10543 89
imp 10538 10544
imp 10545 89
imp 10546 89
imp 10514 10547
imp 10548 89
imp 10549 89
imp 10478 10550
imp 10551 89
imp 10552 89
all 10553
imp 10554 89
imp 10555 89
all 10556
imp 10557 89
imp 10558 89
all 10559
imp 10560 89
imp 10561 89
all 10562
imp 10563 89
imp 10476 10564
imp 10565 89
imp 10472 10566
imp 10567 89
= 184 7777
imp 10569 89
all 10570
imp 10571 89
imp 10572 1491
all 10573
all 10574
s 6043
* 10576 5
s 10577
= 649 10578
imp 10579 89
all 10580
imp 10581 89
* 1 10578
+ 10583 142
= 17 10584
imp 10585 89
all 10586
imp 10587 89
imp 10588 89
imp 10582 10589
imp 10590 89
imp 10591 89
imp 10575 10592
imp 10593 89
imp 10594 89
imp 262 10595
imp 10596 89
imp 10597 89
all 10598
imp 10599 89
imp 10600 89
all 10601
imp 10602 89
= 184 10127
imp 10604 89
all 10605
imp 10606 89
imp 10607 1491
all 10608
all 10609
s 10234
* 10611 5
s 10612
= 752 10613
imp 10614 89
all 10615
imp 10616 89
* 1 10613
+ 10618 127
= 17 10619
imp 10620 89
all 10621
imp 10622 89
imp 10623 89
imp 10617 10624
imp 10625 89
imp 10626 89
imp 10610 10627
imp 10628 89
imp 10629 89
imp 262 10630
imp 10631 89
imp 10632 89
all 10633
imp 10634 89
imp 10635 89
all 10636
imp 10637 89
* 3035 17
* 10639 5
= 10640 1
imp 10638 10641
imp 10603 10642
imp 3063 10643
imp 10568 10644
all 10645
all 10646
+ 10432 1
= 10648 5885
imp 10649 89
all 10650
imp 10651 89
imp 10652 1388
= 8235 9997
imp 10654 89
all 10655
imp 10656 89
+ 7777 127
= 10658 10127
+ 7870 8793
= 184 10660
imp 10661 89
all 10662
imp 10663 89
imp 10664 1491
all 10665
all 10666
s 10287
* 10668 5
s 10669
= 1495 10670
imp 10671 89
all 10672
imp 10673 89
* 1 10670
+ 10675 282
= 17 10676
imp 10677 89
all 10678
imp 10679 89
imp 10680 89
imp 10674 10681
imp 10682 89
imp 10683 89
imp 10667 10684
imp 10685 89
imp 10686 89
imp 262 10687
imp 10688 89
imp 10689 89
all 10690
imp 10691 89
imp 10692 89
all 10693
imp 10694 89
= 184 8793
imp 10696 89
all 10697
imp 10698 89
imp 10699 1491
all 10700
all 10701
s 8430
* 10703 5
s 10704
= 649 10705
imp 10706 89
all 10707
imp 10708 89
* 1 10705
+ 10710 142
= 17 10711
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
imp 10709 10716
imp 10717 89
imp 10718 89
imp 10702 10719
imp 10720 89
imp 10721 89
imp 262 10722
imp 10723 89
imp 10724 89
all 10725
imp 10726 89
imp 10727 89
all 10728
imp 10729 89
imp 10730 3238
imp 10731 89
imp 10732 89
imp 10695 10733
imp 10734 89
imp 10735 89
imp 10659 10736
imp 10737 89
imp 10738 89
all 10739
imp 10740 89
imp 10741 89
all 10742
imp 10743 89
imp 10744 89
all 10745
imp 10746 89
imp 10747 89
all 10748
imp 10749 89
imp 10657 10750
imp 10751 89
imp 10653 10752
imp 10753 89
= 752 10059
imp 10755 89
all 10756
imp 10757 89
+ 10064 127
= 17 10759
imp 10760 89
all 10761
imp 10762 89
imp 10763 89
imp 10758 10764
imp 10765 89
imp 10766 89
imp 10055 10767
imp 10768 89
imp 10769 89
imp 262 10770
imp 10771 89
imp 10772 89
all 10773
imp 10774 89
imp 10775 89
all 10776
imp 10777 89
imp 10778 3352
imp 9216 10779
imp 5920 10780
imp 10754 10781
all 10782
all 10783
all 10784
+ 3035 282
s 10786
+ 10787 1
= 10788 282
imp 10789 89
all 10790
imp 10791 89
imp 10792 1388
= 1978 10786
imp 10794 89
all 10795
imp 10796 89
+ 5885 777
= 3159 10798
+ 8242 3035
= 184 10800
imp 10801 89
all 10802
imp 10803 89
imp 10804 1491
all 10805
all 10806
+ 7777 1471
s 10808
* 10809 5
s 10810
= 1495 10811
imp 10812 89
all 10813
imp 10814 89
* 1 10811
+ 10816 282
= 17 10817
imp 10818 89
all 10819
imp 10820 89
imp 10821 89
imp 10815 10822
imp 10823 89
imp 10824 89
imp 10807 10825
imp 10826 89
imp 10827 89
imp 262 10828
imp 10829 89
imp 10830 89
all 10831
imp 10832 89
imp 10833 89
all 10834
imp 10835 89
imp 10836 3241
imp 10837 89
imp 10838 89
imp 10799 10839
imp 10840 89
imp 10841 89
all 10842
imp 10843 89
imp 10844 89
all 10845
imp 10846 89
imp 10847 89
all 10848
imp 10849 89
imp 10850 89
all 10851
imp 10852 89
imp 10797 10853
imp 10854 89
imp 10793 10855
imp 10856 89
+ 6043 810
= 184 10858
imp 10859 89
all 10860
imp 10861 89
imp 10862 1491
all 10863
all 10864
+ 3027 606
s 10866
* 10867 5
s 10868
= 752 10869
imp 10870 89
all 10871
imp 10872 89
* 1 10869
+ 10874 127
= 17 10875
imp 10876 89
all 10877
imp 10878 89
imp 10879 89
imp 10873 10880
imp 10881 89
imp 10882 89
imp 10865 10883
imp 10884 89
imp 10885 89
imp 262 10886
imp 10887 89
imp 10888 89
all 10889
imp 10890 89
imp 10891 89
all 10892
imp 10893 89
imp 10894 3352
imp 3313 10895
imp 6078 10896
imp 10857 10897
all 10898
all 10899
all 10900
all 10901
spec 3361 606 5655
spec 10902 1471 10903
spec 10785 1524 10904
spec 10647 142 10905
spec 10466 282 10906
spec 10274 599 10907
= 7 3035
imp 10909 89
all 10910
imp 10911 89
imp 10912 8168
= 6946 5
imp 10914 89
all 10915
imp 10916 89
= 9257 142
= 1495 1932
imp 10919 89
all 10920
imp 10921 89
+ 1937 282
= 17 10923
imp 10924 89
all 10925
imp 10926 89
imp 10927 89
imp 10922 10928
imp 10929 89
imp 10930 89
imp 3289 10931
imp 10932 89
imp 10933 89
imp 262 10934
imp 10935 89
imp 10936 89
all 10937
imp 10938 89
imp 10939 89
all 10940
imp 10941 89
imp 10942 10164
imp 10943 89
imp 10944 89
imp 10918 10945
imp 10946 89
imp 10947 89
all 10948
imp 10949 89
imp 10950 89
all 10951
imp 10952 89
imp 10953 89
all 10954
imp 10955 89
imp 10956 89
all 10957
imp 10958 89
imp 10917 10959
imp 10960 89
imp 10913 10961
imp 10962 89
+ 606 1471
= 3035 1
+ 1471 606
+ 1 2647
= 6214 10967
spec 15 1471 5655
spec 10968 606 10969
+ 2647 777
= 1 10971
refl 10966
law 10973
subst 10972 10966 2647 5655 10974
subst 10965 10966 10964 10970 10975
subst 10963 2647 10964 10976 5655
mp 10105 10908 10977
mp 9451 10978 5655
mp 9947 10979 5655
imp 598 1491
all 10981
all 10982
* 386 5
s 10984
= 6749 10985
imp 10986 89
all 10987
imp 10988 89
* 1 10985
+ 10990 1524
= 17 10991
imp 10992 89
all 10993
imp 10994 89
imp 10995 89
imp 10989 10996
imp 10997 89
imp 10998 89
imp 10983 10999
imp 11000 89
imp 11001 89
imp 262 11002
imp 11003 89
imp 11004 89
all 11005
imp 11006 89
imp 11007 89
all 11008
imp 11009 89
subst 11010 2647 10964 10976 5655
mp 10033 10980 11011
refl 9995
law 11013
subst 9996 9995 599 11012 11014
subst 9994 599 9995 11015 5655
mp 9582 9972 11016
mp 7939 11017 5655
mp 9536 11018 5655
subst 8058 42 8049 9496 11019
refl 127
law 11021
subst 3516 127 8049 11020 11022
mp 8053 8057 11023
mp 8021 8052 11024
+ 2739 810
+ 11026 1
= 11027 7982
imp 11028 89
all 11029
imp 11030 89
= 143 11026
imp 11032 89
all 11033
imp 11034 89
+ 8022 1524
= 1978 11036
imp 11037 89
all 11038
imp 11039 89
+ 11036 1
= 11041 5
imp 11042 89
all 11043
imp 11044 89
imp 11045 7662
imp 11040 11046
= 2053 5
imp 11048 89
all 11049
imp 11050 89
imp 123 11051
imp 4867 11052
all 11053
+ 18 777
spec 140 127 5655
spec 11054 11055 11056
spec 11047 8035 11057
imp 7775 6725
imp 8309 6725
= 319 3035
imp 11061 89
all 11062
imp 11063 89
imp 3068 7793
all 11065
all 11066
= 752 3074
imp 11068 89
all 11069
imp 11070 89
+ 3079 127
= 17 11072
imp 11073 89
all 11074
imp 11075 89
imp 11076 89
imp 11071 11077
imp 11078 89
imp 11079 89
imp 11067 11080
imp 11081 89
imp 11082 89
imp 262 11083
imp 11084 89
imp 11085 89
all 11086
imp 11087 89
imp 11088 89
all 11089
imp 11090 89
= 8 3064
imp 11092 89
all 11093
imp 11094 89
= 9251 5150
imp 11096 89
all 11097
imp 11098 89
imp 11099 89
imp 11095 11100
imp 11101 89
imp 11102 89
imp 11091 11103
imp 11104 89
imp 11105 89
all 11106
imp 11107 89
imp 11064 11108
imp 7816 11109
imp 11110 89
imp 11060 11111
imp 11112 89
imp 11113 89
imp 11059 11114
imp 11115 89
imp 8239 1388
imp 1926 8258
all 11118
all 11119
imp 11120 1946
imp 11121 89
imp 11122 89
imp 262 11123
imp 11124 89
imp 11125 89
all 11126
imp 11127 89
imp 11128 89
all 11129
imp 11130 89
imp 11131 3377
imp 11132 89
imp 11133 89
all 11134
imp 11135 89
imp 11136 9980
imp 11137 89
imp 11138 89
imp 3524 11139
imp 11140 89
imp 11141 89
imp 11117 11142
imp 11143 89
imp 11144 89
all 11145
imp 11146 89
imp 8234 11147
imp 8303 1069
imp 11149 89
imp 11148 11150
imp 11151 89
imp 11152 89
imp 9475 11153
imp 11154 89
imp 11155 89
all 11156
imp 11157 89
imp 8239 2059
imp 1528 8258
all 11160
all 11161
imp 11162 3601
imp 11163 89
imp 11164 89
imp 262 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
imp 11173 3377
imp 11174 89
imp 11175 89
all 11176
imp 11177 89
imp 11178 9980
imp 11179 89
imp 11180 89
imp 3621 11181
imp 11182 89
imp 11183 89
imp 11159 11184
imp 11185 89
imp 11186 89
all 11187
imp 11188 89
imp 8234 11189
imp 8303 1388
imp 11191 89
imp 11190 11192
imp 11193 89
imp 11194 89
imp 9958 11195
imp 11196 89
imp 11197 89
all 11198
imp 11199 89
= 752 6796
imp 11201 89
all 11202
imp 11203 89
+ 6801 127
= 17 11205
imp 11206 89
all 11207
imp 11208 89
imp 11209 89
imp 11204 11210
imp 11211 89
imp 11212 89
imp 6793 11213
imp 11214 89
imp 11215 89
imp 262 11216
imp 11217 89
imp 11218 89
all 11219
imp 11220 89
imp 11221 89
all 11222
imp 11223 89
imp 9994 89
imp 11224 11225
imp 11226 89
imp 11227 89
all 11228
imp 11229 89
s 10971
= 6946 11231
imp 11232 89
all 11233
imp 11234 89
+ 3035 810
s 11236
= 7771 11237
imp 11238 89
all 11239
imp 11240 89
= 752 10578
imp 11242 89
all 11243
imp 11244 89
+ 10583 127
= 17 11246
imp 11247 89
all 11248
imp 11249 89
imp 11250 89
imp 11245 11251
imp 11252 89
imp 11253 89
imp 10575 11254
imp 11255 89
imp 11256 89
imp 262 11257
imp 11258 89
imp 11259 89
all 11260
imp 11261 89
imp 11262 89
all 11263
imp 11264 89
imp 996 4486
imp 9670 3377
imp 11267 89
imp 11268 89
all 11269
imp 11270 89
imp 2820 8479
imp 8472 11272
imp 11273 89
imp 11271 11274
imp 11275 89
imp 11276 89
imp 11266 11277
imp 11278 89
imp 11279 89
imp 9654 11280
imp 11281 89
imp 11282 89
all 11283
imp 11284 89
imp 8421 11285
imp 11286 9696
imp 11287 89
imp 11288 89
imp 11265 11289
imp 11290 89
imp 11291 89
all 11292
imp 11293 89
imp 8426 2638
imp 1475 8446
all 11296
all 11297
imp 11298 5181
imp 11299 89
imp 11300 89
imp 262 11301
imp 11302 89
imp 11303 89
all 11304
imp 11305 89
imp 11306 89
all 11307
imp 11308 89
imp 11309 3377
imp 11310 89
imp 11311 89
all 11312
imp 11313 89
imp 11314 11274
imp 11315 89
imp 11316 89
imp 5149 11317
imp 11318 89
imp 11319 89
imp 11295 11320
imp 11321 89
imp 11322 89
all 11323
imp 11324 89
imp 8421 11325
imp 8495 2059
imp 11327 89
imp 11326 11328
imp 11329 89
imp 11330 89
imp 11224 11331
imp 11332 89
imp 11333 89
all 11334
imp 11335 89
imp 3071 11080
imp 11337 89
imp 11338 89
imp 262 11339
imp 11340 89
imp 11341 89
all 11342
imp 11343 89
imp 11344 89
all 11345
imp 11346 89
imp 8426 2059
imp 1528 8446
all 11349
all 11350
imp 11351 3601
imp 11352 89
imp 11353 89
imp 262 11354
imp 11355 89
imp 11356 89
all 11357
imp 11358 89
imp 11359 89
all 11360
imp 11361 89
imp 11362 3377
imp 11363 89
imp 11364 89
all 11365
imp 11366 89
imp 11367 11274
imp 11368 89
imp 11369 89
imp 3621 11370
imp 11371 89
imp 11372 89
imp 11348 11373
imp 11374 89
imp 11375 89
all 11376
imp 11377 89
imp 8421 11378
imp 8495 1388
imp 11380 89
imp 11379 11381
imp 11382 89
imp 11383 89
imp 11347 11384
imp 11385 89
imp 11386 89
all 11387
imp 11388 89
imp 7865 206
imp 8501 206
= 319 3064
imp 11392 89
all 11393
imp 11394 89
imp 770 7886
all 11396
all 11397
imp 11398 864
imp 11399 89
imp 11400 89
imp 262 11401
imp 11402 89
imp 11403 89
all 11404
imp 11405 89
imp 11406 89
all 11407
imp 11408 89
= 8 3027
imp 11410 89
all 11411
imp 11412 89
= 9348 6117
imp 11414 89
all 11415
imp 11416 89
imp 11417 89
imp 11413 11418
imp 11419 89
imp 11420 89
imp 11409 11421
imp 11422 89
imp 11423 89
all 11424
imp 11425 89
imp 11395 11426
imp 7912 11427
imp 11428 89
imp 11391 11429
imp 11430 89
imp 11431 89
imp 11390 11432
imp 11433 89
+ 8022 5
= 1978 11435
imp 11436 89
all 11437
imp 11438 89
imp 11434 11439
imp 11389 11440
imp 11336 11441
imp 11294 11442
imp 11241 11443
+ 3064 1524
s 11445
= 7861 11446
imp 11447 89
all 11448
imp 11449 89
= 752 9191
imp 11451 89
all 11452
imp 11453 89
+ 9196 127
= 17 11455
imp 11456 89
all 11457
imp 11458 89
imp 11459 89
imp 11454 11460
imp 11461 89
imp 11462 89
imp 9188 11463
imp 11464 89
imp 11465 89
imp 262 11466
imp 11467 89
imp 11468 89
all 11469
imp 11470 89
imp 11471 89
all 11472
imp 11473 89
imp 8606 6577
imp 996 6577
imp 3201 8626
all 11477
all 11478
imp 11479 9464
imp 11480 89
imp 11481 89
imp 262 11482
imp 11483 89
imp 11484 89
all 11485
imp 11486 89
imp 11487 89
all 11488
imp 11489 89
imp 11490 3377
imp 11491 89
imp 11492 89
all 11493
imp 11494 89
imp 2820 8659
imp 8652 11496
imp 11497 89
imp 11495 11498
imp 11499 89
imp 11500 89
imp 11476 11501
imp 11502 89
imp 11503 89
imp 11475 11504
imp 11505 89
imp 11506 89
all 11507
imp 11508 89
imp 8601 11509
imp 8675 4486
imp 11511 89
imp 11510 11512
imp 11513 89
imp 11514 89
imp 11474 11515
imp 11516 89
imp 11517 89
all 11518
imp 11519 89
imp 8606 4486
imp 5097 8626
all 11522
all 11523
imp 11524 5116
imp 11525 89
imp 11526 89
imp 262 11527
imp 11528 89
imp 11529 89
all 11530
imp 11531 89
imp 11532 89
all 11533
imp 11534 89
imp 11535 3377
imp 11536 89
imp 11537 89
all 11538
imp 11539 89
imp 11540 11498
imp 11541 89
imp 11542 89
imp 11266 11543
imp 11544 89
imp 11545 89
imp 11521 11546
imp 11547 89
imp 11548 89
all 11549
imp 11550 89
imp 8601 11551
imp 8675 2638
imp 11553 89
imp 11552 11554
imp 11555 89
imp 11556 89
imp 11265 11557
imp 11558 89
imp 11559 89
all 11560
imp 11561 89
= 752 3038
imp 11563 89
all 11564
imp 11565 89
+ 3043 127
= 17 11567
imp 11568 89
all 11569
imp 11570 89
imp 11571 89
imp 11566 11572
imp 11573 89
imp 11574 89
imp 3034 11575
imp 11576 89
imp 11577 89
imp 262 11578
imp 11579 89
imp 11580 89
all 11581
imp 11582 89
imp 11583 89
all 11584
imp 11585 89
imp 8640 3377
imp 11587 89
imp 11588 89
all 11589
imp 11590 89
imp 11591 11498
imp 11592 89
imp 11593 89
imp 3524 11594
imp 11595 89
imp 11596 89
imp 8607 11597
imp 11598 89
imp 11599 89
all 11600
imp 11601 89
imp 8601 11602
imp 11603 8677
imp 11604 89
imp 11605 89
imp 11586 11606
imp 11607 89
imp 11608 89
all 11609
imp 11610 89
imp 8239 206
imp 8681 206
= 319 3027
imp 11614 89
all 11615
imp 11616 89
imp 770 8258
all 11618
all 11619
imp 11620 864
imp 11621 89
imp 11622 89
imp 262 11623
imp 11624 89
imp 11625 89
all 11626
imp 11627 89
imp 11628 89
all 11629
imp 11630 89
= 8 5885
imp 11632 89
all 11633
imp 11634 89
+ 6794 1
= 11636 6220
imp 11637 89
all 11638
imp 11639 89
imp 11640 89
imp 11635 11641
imp 11642 89
imp 11643 89
imp 11631 11644
imp 11645 89
imp 11646 89
all 11647
imp 11648 89
imp 11617 11649
imp 8281 11650
imp 11651 89
imp 11613 11652
imp 11653 89
imp 11654 89
imp 11612 11655
imp 11656 89
+ 282 17
+ 11658 5
= 2053 11659
imp 11660 89
all 11661
imp 11662 89
imp 11657 11663
imp 11611 11664
imp 11562 11665
imp 11520 11666
imp 11450 11667
all 11668
+ 3027 1471
s 11670
= 8235 11671
imp 11672 89
all 11673
imp 11674 89
= 752 9156
imp 11676 89
all 11677
imp 11678 89
+ 9161 127
= 17 11680
imp 11681 89
all 11682
imp 11683 89
imp 11684 89
imp 11679 11685
imp 11686 89
imp 11687 89
imp 9153 11688
imp 11689 89
imp 11690 89
imp 262 11691
imp 11692 89
imp 11693 89
all 11694
imp 11695 89
imp 11696 89
all 11697
imp 11698 89
imp 8788 6725
imp 996 6725
imp 3068 8809
all 11702
all 11703
imp 11704 11080
imp 11705 89
imp 11706 89
imp 262 11707
imp 11708 89
imp 11709 89
all 11710
imp 11711 89
imp 11712 89
all 11713
imp 11714 89
imp 11715 3377
imp 11716 89
imp 11717 89
all 11718
imp 11719 89
imp 2820 8842
imp 8835 11721
imp 11722 89
imp 11720 11723
imp 11724 89
imp 11725 89
imp 11701 11726
imp 11727 89
imp 11728 89
imp 11700 11729
imp 11730 89
imp 11731 89
all 11732
imp 11733 89
imp 8783 11734
imp 8858 6577
imp 11736 89
imp 11735 11737
imp 11738 89
imp 11739 89
imp 11699 11740
imp 11741 89
imp 11742 89
all 11743
imp 11744 89
imp 8788 2059
imp 1528 8809
all 11747
all 11748
imp 11749 3601
imp 11750 89
imp 11751 89
imp 262 11752
imp 11753 89
imp 11754 89
all 11755
imp 11756 89
imp 11757 89
all 11758
imp 11759 89
imp 11760 3377
imp 11761 89
imp 11762 89
all 11763
imp 11764 89
imp 11765 11723
imp 11766 89
imp 11767 89
imp 3621 11768
imp 11769 89
imp 11770 89
imp 11746 11771
imp 11772 89
imp 11773 89
all 11774
imp 11775 89
imp 8783 11776
imp 8858 1388
imp 11778 89
imp 11777 11779
imp 11780 89
imp 11781 89
imp 11474 11782
imp 11783 89
imp 11784 89
all 11785
imp 11786 89
imp 5892 8185
imp 11788 89
imp 11789 89
imp 262 11790
imp 11791 89
imp 11792 89
all 11793
imp 11794 89
imp 11795 89
all 11796
imp 11797 89
imp 8823 3377
imp 11799 89
imp 11800 89
all 11801
imp 11802 89
imp 11803 11723
imp 11804 89
imp 11805 89
imp 3524 11806
imp 11807 89
imp 11808 89
imp 8789 11809
imp 11810 89
imp 11811 89
all 11812
imp 11813 89
imp 8783 11814
imp 11815 8860
imp 11816 89
imp 11817 89
imp 11798 11818
imp 11819 89
imp 11820 89
all 11821
imp 11822 89
imp 8426 206
imp 8864 206
= 319 5885
imp 11826 89
all 11827
imp 11828 89
imp 770 8446
all 11830
all 11831
imp 11832 864
imp 11833 89
imp 11834 89
imp 262 11835
imp 11836 89
imp 11837 89
all 11838
imp 11839 89
imp 11840 89
all 11841
imp 11842 89
= 8 6043
imp 11844 89
all 11845
imp 11846 89
+ 10576 1
= 11848 6952
imp 11849 89
all 11850
imp 11851 89
imp 11852 89
imp 11847 11853
imp 11854 89
imp 11855 89
imp 11843 11856
imp 11857 89
imp 11858 89
all 11859
imp 11860 89
imp 11829 11861
imp 8472 11862
imp 11863 89
imp 11825 11864
imp 11865 89
imp 11866 89
imp 11824 11867
imp 11868 89
= 2640 5357
imp 11870 89
all 11871
imp 11872 89
imp 11869 11873
imp 11823 11874
imp 11787 11875
imp 11745 11876
imp 11675 11877
all 11878
all 11879
+ 5885 2647
s 11881
= 8422 11882
imp 11883 89
all 11884
imp 11885 89
= 752 9268
imp 11887 89
all 11888
imp 11889 89
+ 9273 127
= 17 11891
imp 11892 89
all 11893
imp 11894 89
imp 11895 89
imp 11890 11896
imp 11897 89
imp 11898 89
imp 9265 11899
imp 11900 89
imp 11901 89
imp 262 11902
imp 11903 89
imp 11904 89
all 11905
imp 11906 89
imp 11907 89
all 11908
imp 11909 89
imp 8969 2638
imp 1475 8987
all 11912
all 11913
imp 11914 5181
imp 11915 89
imp 11916 89
imp 262 11917
imp 11918 89
imp 11919 89
all 11920
imp 11921 89
imp 11922 89
all 11923
imp 11924 89
imp 11925 3377
imp 11926 89
imp 11927 89
all 11928
imp 11929 89
imp 2820 9016
imp 9010 11931
imp 11932 89
imp 11930 11933
imp 11934 89
imp 11935 89
imp 5149 11936
imp 11937 89
imp 11938 89
imp 11911 11939
imp 11940 89
imp 11941 89
all 11942
imp 11943 89
imp 8964 11944
imp 9032 2059
imp 11946 89
imp 11945 11947
imp 11948 89
imp 11949 89
imp 11910 11950
imp 11951 89
imp 11952 89
all 11953
imp 11954 89
imp 8969 2059
imp 1528 8987
all 11957
all 11958
imp 11959 3601
imp 11960 89
imp 11961 89
imp 262 11962
imp 11963 89
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
all 11968
imp 11969 89
imp 11970 3377
imp 11971 89
imp 11972 89
all 11973
imp 11974 89
imp 11975 11933
imp 11976 89
imp 11977 89
imp 3621 11978
imp 11979 89
imp 11980 89
imp 11956 11981
imp 11982 89
imp 11983 89
all 11984
imp 11985 89
imp 8964 11986
imp 9032 1388
imp 11988 89
imp 11987 11989
imp 11990 89
imp 11991 89
imp 11699 11992
imp 11993 89
imp 11994 89
all 11995
imp 11996 89
imp 9001 3377
imp 11998 89
imp 11999 89
all 12000
imp 12001 89
imp 12002 11933
imp 12003 89
imp 12004 89
imp 3524 12005
imp 12006 89
imp 12007 89
imp 8970 12008
imp 12009 89
imp 12010 89
all 12011
imp 12012 89
imp 8964 12013
imp 12014 9034
imp 12015 89
imp 12016 89
imp 9958 12017
imp 12018 89
imp 12019 89
all 12020
imp 12021 89
imp 8606 206
= 5885 0
imp 12024 206
= 319 6043
imp 12026 89
all 12027
imp 12028 89
imp 770 8626
all 12030
all 12031
imp 12032 864
imp 12033 89
imp 12034 89
imp 262 12035
imp 12036 89
imp 12037 89
all 12038
imp 12039 89
imp 12040 89
all 12041
imp 12042 89
= 8 6786
imp 12044 89
all 12045
imp 12046 89
+ 9189 1
= 12048 7778
imp 12049 89
all 12050
imp 12051 89
imp 12052 89
imp 12047 12053
imp 12054 89
imp 12055 89
imp 12043 12056
imp 12057 89
imp 12058 89
all 12059
imp 12060 89
imp 12029 12061
imp 8652 12062
imp 12063 89
imp 12025 12064
imp 12065 89
imp 12066 89
imp 12023 12067
imp 12068 89
imp 12069 5361
imp 12022 12070
imp 11997 12071
imp 11955 12072
imp 11886 12073
all 12074
all 12075
all 12076
+ 6043 282
s 12078
= 8602 12079
imp 12080 89
all 12081
imp 12082 89
= 752 9364
imp 12084 89
all 12085
imp 12086 89
+ 9369 127
= 17 12088
imp 12089 89
all 12090
imp 12091 89
imp 12092 89
imp 12087 12093
imp 12094 89
imp 12095 89
imp 9361 12096
imp 12097 89
imp 12098 89
imp 262 12099
imp 12100 89
imp 12101 89
all 12102
imp 12103 89
imp 12104 89
all 12105
imp 12106 89
= 59 8242
imp 12108 89
all 12109
imp 12110 89
= 1 7870
imp 1372 12112
imp 12111 12113
all 12114
imp 12115 89
imp 9010 12116
imp 12117 89
+ 8242 1
= 12119 51
imp 12120 89
all 12121
imp 12122 89
imp 12123 2638
v n26
* 5 12125
s 12126
+ 12127 1
= 12128 288
imp 12129 89
all 12130
imp 12131 89
+ 293 12126
= 142 12133
imp 12134 89
all 12135
imp 12136 89
imp 12137 89
imp 12132 12138
imp 12139 89
imp 281 12140
imp 1475 12141
all 12142
all 12143
imp 12144 5181
imp 12145 89
imp 12146 89
imp 262 12147
imp 12148 89
imp 12149 89
all 12150
imp 12151 89
imp 12152 89
all 12153
imp 12154 89
imp 12155 3377
imp 12156 89
imp 12157 89
all 12158
imp 12159 89
= 247 8242
imp 12161 89
all 12162
imp 12163 89
* 8242 1
= 12165 5
imp 12166 89
all 12167
imp 12168 89
imp 12169 89
imp 2820 12170
imp 12164 12171
imp 12172 89
imp 12160 12173
imp 12174 89
imp 12175 89
imp 5149 12176
imp 12177 89
imp 12178 89
imp 12124 12179
imp 12180 89
imp 12181 89
all 12182
imp 12183 89
imp 12118 12184
imp 12118 89
imp 12186 2059
imp 12187 89
imp 12185 12188
imp 12189 89
imp 12190 89
imp 12107 12191
imp 12192 89
imp 12193 89
all 12194
imp 12195 89
imp 12123 2059
imp 1528 12141
all 12198
all 12199
imp 12200 3601
imp 12201 89
imp 12202 89
imp 262 12203
imp 12204 89
imp 12205 89
all 12206
imp 12207 89
imp 12208 89
all 12209
imp 12210 89
imp 12211 3377
imp 12212 89
imp 12213 89
all 12214
imp 12215 89
imp 12216 12173
imp 12217 89
imp 12218 89
imp 3621 12219
imp 12220 89
imp 12221 89
imp 12197 12222
imp 12223 89
imp 12224 89
all 12225
imp 12226 89
imp 12118 12227
imp 12186 1388
imp 12229 89
imp 12228 12230
imp 12231 89
imp 12232 89
imp 11910 12233
imp 12234 89
imp 12235 89
all 12236
imp 12237 89
imp 12123 1388
imp 1926 12141
all 12240
all 12241
imp 12242 1946
imp 12243 89
imp 12244 89
imp 262 12245
imp 12246 89
imp 12247 89
all 12248
imp 12249 89
imp 12250 89
all 12251
imp 12252 89
imp 12253 3377
imp 12254 89
imp 12255 89
all 12256
imp 12257 89
imp 12258 12173
imp 12259 89
imp 12260 89
imp 3524 12261
imp 12262 89
imp 12263 89
imp 12239 12264
imp 12265 89
imp 12266 89
all 12267
imp 12268 89
imp 12118 12269
imp 12186 1069
imp 12271 89
imp 12270 12272
imp 12273 89
imp 12274 89
imp 3612 12275
imp 12276 89
imp 12277 89
all 12278
imp 12279 89
imp 8788 206
= 6043 0
imp 12282 206
= 319 6786
imp 12284 89
all 12285
imp 12286 89
imp 770 8809
all 12288
all 12289
imp 12290 864
imp 12291 89
imp 12292 89
imp 262 12293
imp 12294 89
imp 12295 89
all 12296
imp 12297 89
imp 12298 89
all 12299
imp 12300 89
= 8 7777
imp 12302 89
all 12303
imp 12304 89
+ 9154 1
= 12306 7871
imp 12307 89
all 12308
imp 12309 89
imp 12310 89
imp 12305 12311
imp 12312 89
imp 12313 89
imp 12301 12314
imp 12315 89
imp 12316 89
all 12317
imp 12318 89
imp 12287 12319
imp 8835 12320
imp 12321 89
imp 12283 12322
imp 12323 89
imp 12324 89
imp 12281 12325
imp 12326 89
imp 12327 5361
imp 12280 12328
imp 12238 12329
imp 12196 12330
imp 12083 12331
all 12332
all 12333
all 12334
all 12335
= 8784 3148
imp 12337 89
all 12338
imp 12339 89
= 752 10705
imp 12341 89
all 12342
imp 12343 89
+ 10710 127
= 17 12345
imp 12346 89
all 12347
imp 12348 89
imp 12349 89
imp 12344 12350
imp 12351 89
imp 12352 89
imp 10702 12353
imp 12354 89
imp 12355 89
imp 262 12356
imp 12357 89
imp 12358 89
all 12359
imp 12360 89
imp 12361 89
all 12362
imp 12363 89
= 59 8430
imp 12365 89
all 12366
imp 12367 89
= 1 8242
imp 1372 12369
imp 12368 12370
all 12371
imp 12372 89
imp 12164 12373
imp 12374 89
+ 8430 1
= 12376 51
imp 12377 89
all 12378
imp 12379 89
imp 12380 2638
v n27
* 5 12382
s 12383
+ 12384 1
= 12385 288
imp 12386 89
all 12387
imp 12388 89
+ 293 12383
= 142 12390
imp 12391 89
all 12392
imp 12393 89
imp 12394 89
imp 12389 12395
imp 12396 89
imp 281 12397
imp 1475 12398
all 12399
all 12400
imp 12401 5181
imp 12402 89
imp 12403 89
imp 262 12404
imp 12405 89
imp 12406 89
all 12407
imp 12408 89
imp 12409 89
all 12410
imp 12411 89
imp 12412 3377
imp 12413 89
imp 12414 89
all 12415
imp 12416 89
= 247 8430
imp 12418 89
all 12419
imp 12420 89
* 8430 1
= 12422 5
imp 12423 89
all 12424
imp 12425 89
imp 12426 89
imp 2820 12427
imp 12421 12428
imp 12429 89
imp 12417 12430
imp 12431 89
imp 12432 89
imp 5149 12433
imp 12434 89
imp 12435 89
imp 12381 12436
imp 12437 89
imp 12438 89
all 12439
imp 12440 89
imp 12375 12441
imp 12375 89
imp 12443 2059
imp 12444 89
imp 12442 12445
imp 12446 89
imp 12447 89
imp 12364 12448
imp 12449 89
imp 12450 89
all 12451
imp 12452 89
imp 12380 2059
imp 1528 12398
all 12455
all 12456
imp 12457 3601
imp 12458 89
imp 12459 89
imp 262 12460
imp 12461 89
imp 12462 89
all 12463
imp 12464 89
imp 12465 89
all 12466
imp 12467 89
imp 12468 3377
imp 12469 89
imp 12470 89
all 12471
imp 12472 89
imp 12473 12430
imp 12474 89
imp 12475 89
imp 3621 12476
imp 12477 89
imp 12478 89
imp 12454 12479
imp 12480 89
imp 12481 89
all 12482
imp 12483 89
imp 12375 12484
imp 12443 1388
imp 12486 89
imp 12485 12487
imp 12488 89
imp 12489 89
imp 5244 12490
imp 12491 89
imp 12492 89
all 12493
imp 12494 89
imp 12380 1388
imp 1926 12398
all 12497
all 12498
imp 12499 1946
imp 12500 89
imp 12501 89
imp 262 12502
imp 12503 89
imp 12504 89
all 12505
imp 12506 89
imp 12507 89
all 12508
imp 12509 89
imp 12510 3377
imp 12511 89
imp 12512 89
all 12513
imp 12514 89
imp 12515 12430
imp 12516 89
imp 12517 89
imp 3524 12518
imp 12519 89
imp 12520 89
imp 12496 12521
imp 12522 89
imp 12523 89
all 12524
imp 12525 89
imp 12375 12526
imp 12443 1069
imp 12528 89
imp 12527 12529
imp 12530 89
imp 12531 89
imp 3612 12532
imp 12533 89
imp 12534 89
all 12535
imp 12536 89
imp 8969 206
= 6786 0
imp 12539 206
= 319 7777
imp 12541 89
all 12542
imp 12543 89
imp 770 8987
all 12545
all 12546
imp 12547 864
imp 12548 89
imp 12549 89
imp 262 12550
imp 12551 89
imp 12552 89
all 12553
imp 12554 89
imp 12555 89
all 12556
imp 12557 89
= 8 7870
imp 12559 89
all 12560
imp 12561 89
+ 9266 1
= 12563 8243
imp 12564 89
all 12565
imp 12566 89
imp 12567 89
imp 12562 12568
imp 12569 89
imp 12570 89
imp 12558 12571
imp 12572 89
imp 12573 89
all 12574
imp 12575 89
imp 12544 12576
imp 9010 12577
imp 12578 89
imp 12540 12579
imp 12580 89
imp 12581 89
imp 12538 12582
imp 12583 89
imp 12584 5361
imp 12537 12585
imp 12495 12586
imp 12453 12587
imp 12340 12588
all 12589
all 12590
all 12591
all 12592
all 12593
= 59 8610
imp 12595 89
all 12596
imp 12597 89
= 1 8430
imp 1372 12599
imp 12598 12600
all 12601
imp 12602 89
imp 12421 12603
imp 12604 89
+ 8610 1
= 12606 51
imp 12607 89
all 12608
imp 12609 89
imp 12610 2638
v n28
* 5 12612
s 12613
+ 12614 1
= 12615 288
imp 12616 89
all 12617
imp 12618 89
+ 293 12613
= 142 12620
imp 12621 89
all 12622
imp 12623 89
imp 12624 89
imp 12619 12625
imp 12626 89
imp 281 12627
imp 1475 12628
all 12629
all 12630
imp 12631 5181
imp 12632 89
imp 12633 89
imp 262 12634
imp 12635 89
imp 12636 89
all 12637
imp 12638 89
imp 12639 89
all 12640
imp 12641 89
imp 12642 3377
imp 12643 89
imp 12644 89
all 12645
imp 12646 89
= 247 8610
imp 12648 89
all 12649
imp 12650 89
* 8610 1
= 12652 5
imp 12653 89
all 12654
imp 12655 89
imp 12656 89
imp 2820 12657
imp 12651 12658
imp 12659 89
imp 12647 12660
imp 12661 89
imp 12662 89
imp 5149 12663
imp 12664 89
imp 12665 89
imp 12611 12666
imp 12667 89
imp 12668 89
all 12669
imp 12670 89
imp 12605 12671
imp 12605 89
imp 12673 2059
imp 12674 89
imp 12672 12675
imp 12676 89
imp 12677 89
imp 5127 12678
imp 12679 89
imp 12680 89
all 12681
imp 12682 89
imp 12610 2059
imp 1528 12628
all 12685
all 12686
imp 12687 3601
imp 12688 89
imp 12689 89
imp 262 12690
imp 12691 89
imp 12692 89
all 12693
imp 12694 89
imp 12695 89
all 12696
imp 12697 89
imp 12698 3377
imp 12699 89
imp 12700 89
all 12701
imp 12702 89
imp 12703 12660
imp 12704 89
imp 12705 89
imp 3621 12706
imp 12707 89
imp 12708 89
imp 12684 12709
imp 12710 89
imp 12711 89
all 12712
imp 12713 89
imp 12605 12714
imp 12673 1388
imp 12716 89
imp 12715 12717
imp 12718 89
imp 12719 89
imp 5244 12720
imp 12721 89
imp 12722 89
all 12723
imp 12724 89
imp 12610 1388
imp 1926 12628
all 12727
all 12728
imp 12729 1946
imp 12730 89
imp 12731 89
imp 262 12732
imp 12733 89
imp 12734 89
all 12735
imp 12736 89
imp 12737 89
all 12738
imp 12739 89
imp 12740 3377
imp 12741 89
imp 12742 89
all 12743
imp 12744 89
imp 12745 12660
imp 12746 89
imp 12747 89
imp 3524 12748
imp 12749 89
imp 12750 89
imp 12726 12751
imp 12752 89
imp 12753 89
all 12754
imp 12755 89
imp 12605 12756
imp 12673 1069
imp 12758 89
imp 12757 12759
imp 12760 89
imp 12761 89
imp 3612 12762
imp 12763 89
imp 12764 89
all 12765
imp 12766 89
imp 12123 206
imp 770 12141
all 12769
all 12770
imp 12771 864
imp 12772 89
imp 12773 89
imp 262 12774
imp 12775 89
imp 12776 89
all 12777
imp 12778 89
imp 12779 89
all 12780
imp 12781 89
= 4842 8431
imp 12783 89
all 12784
imp 12785 89
imp 12786 89
imp 4841 12787
imp 12788 89
imp 12789 89
imp 12782 12790
imp 12791 89
imp 12792 89
all 12793
imp 12794 89
imp 4479 12795
imp 12164 12796
imp 12797 89
imp 4519 12798
imp 12799 89
imp 12800 89
imp 12768 12801
imp 12802 89
imp 12803 5361
imp 12767 12804
imp 12725 12805
imp 12683 12806
imp 5093 12807
all 12808
all 12809
all 12810
all 12811
all 12812
all 12813
spec 5374 3035 5655
mp 7860 12815 5655
spec 12814 2647 12816
spec 12594 1471 12817
spec 12336 606 12818
spec 12077 127 12819
spec 11880 17 12820
spec 11669 5 12821
spec 11444 777 12822
= 8 11237
imp 12824 89
all 12825
imp 12826 89
spec 117 10966 5655
subst 12827 10966 2647 5655 12828
mp 11235 12823 12829
imp 6577 2059
imp 9554 8561
imp 12832 89
imp 12833 89
all 12834
imp 12835 89
imp 8567 7919
imp 7912 12837
imp 12838 89
imp 12836 12839
imp 12840 89
imp 12841 89
imp 12831 12842
imp 12843 89
imp 12844 89
imp 9537 12845
imp 12846 89
imp 12847 89
all 12848
imp 12849 89
imp 7860 12850
imp 12851 9580
imp 12852 89
imp 12853 89
imp 10233 12854
imp 12855 89
spec 11228 599 5655
mp 10233 5655 5655
mp 12853 12858 5655
intro 12859
mp 12856 12857 12860
intro 12861
mp 11230 12830 12862
imp 9536 89
imp 9947 12864
imp 12865 89
spec 11198 282 5655
mp 9947 5655 5655
mp 9536 12868 5655
intro 12869
mp 12866 12867 12870
intro 12871
mp 11200 12863 12872
imp 8165 89
imp 9451 12874
imp 12875 89
spec 11156 142 5655
mp 9451 5655 5655
mp 8165 12878 5655
intro 12879
mp 12876 12877 12880
intro 12881
mp 11158 12873 12882
mp 11116 12883 5655
mp 11035 11058 12884
= 11055 8035
= 11026 1
imp 12887 11045
spec 125 11055 5655
spec 12888 8035 12889
+ 17 777
+ 5 12891
= 1 7982
= 7982 1
+ 777 8069
+ 810 8071
= 12896 1
+ 777 17
+ 5 12898
+ 17 3025
= 12900 25
+ 1 810
= 5782 12902
spec 15 777 5655
spec 12903 17 12904
refl 12899
law 12906
subst 12901 12898 12891 12905 12907
+ 810 25
+ 17 5782
= 12909 12910
+ 1524 8
+ 5 5143
= 12912 12913
all 12914
spec 34 777 5655
spec 12915 5 12916
spec 12911 17 12917
subst 12897 12899 12892 12908 12918
= 7982 5782
refl 8035
law 12921
subst 12920 18 8069 8099 12922
subst 12894 12895 12892 12919 12923
subst 12893 8035 12892 12924 12922
+ 8069 777
+ 8071 1
+ 17 128
= 12927 12928
spec 8114 17 8115
spec 12929 777 12930
= 11026 12902
refl 11055
law 12933
subst 12932 18 8069 8099 12934
subst 12887 12926 12892 12931 12935
subst 12887 12892 8035 12925 12936
mp 12886 12890 12937
mp 11031 12885 12938
mp 8017 11025 12939
mp 7986 8013 12940
mp 7979 5655 12941
intro 12942
gen 12943
mp 7941 7975 12944
intro 12945
dne 12946
mp 7849 5655 12947
intro 12948
gen 12949
mp 7844 7845 12950
intro 12951
dne 12952
mp 7759 5655 12953
intro 12954
gen 12955
mp 7754 7755 12956
intro 12957
dne 12958
mp 7713 5655 12959
intro 12960
gen 12961
mp 7704 7709 12962
intro 12963
dne 12964
mp 7680 5655 12965
intro 12966
gen 12967
mp 7675 7676 12968
intro 12969
dne 12970
mp 4976 5655 12971
intro 12972
gen 12973
mp 7672 7673 12974
intro 12975
dne 12976
mp 147 5655 12977
intro 12978
gen 12979
mp 7672 7673 12980
intro 12981
dne 12982
mp 132 5655 12983
intro 12984
gen 12985
mp 5383 5655 12986
intro 12987
dne 12988
mp 123 5655 12989
intro 12990
mp 7502 7670 12991
intro 12992
dne 12993
mp 123 5655 12994
intro 12995
mp 2921 7501 12996
intro 12997
dne 12998
intro 12999
intro 13000
intro 13001
gen 13002
gen 13003
gen 13004
gen 13005
gen 13006
gen 13007
mp 5524 7463 13008
intro 13009
imp 6115 2638
imp 1475 6132
all 13012
all 13013
imp 13014 5181
imp 13015 89
imp 13016 89
imp 262 13017
imp 13018 89
imp 13019 89
all 13020
imp 13021 89
imp 13022 89
all 13023
imp 13024 89
imp 13025 3377
imp 13026 89
imp 13027 89
all 13028
imp 13029 89
imp 2820 6161
imp 6155 13031
imp 13032 89
imp 13030 13033
imp 13034 89
imp 13035 89
imp 5149 13036
imp 13037 89
imp 13038 89
imp 13011 13039
imp 13040 89
imp 13041 89
all 13042
imp 13043 89
imp 6110 13044
imp 6177 2059
imp 13046 89
imp 13045 13047
imp 13048 89
imp 13049 89
imp 5127 13050
imp 13051 89
imp 13052 89
all 13053
imp 13054 89
imp 6115 2059
imp 1528 6132
all 13057
all 13058
imp 13059 3601
imp 13060 89
imp 13061 89
imp 262 13062
imp 13063 89
imp 13064 89
all 13065
imp 13066 89
imp 13067 89
all 13068
imp 13069 89
imp 13070 3377
imp 13071 89
imp 13072 89
all 13073
imp 13074 89
imp 13075 13033
imp 13076 89
imp 13077 89
imp 3621 13078
imp 13079 89
imp 13080 89
imp 13056 13081
imp 13082 89
imp 13083 89
all 13084
imp 13085 89
imp 6110 13086
imp 6177 1388
imp 13088 89
imp 13087 13089
imp 13090 89
imp 13091 89
imp 5244 13092
imp 13093 89
imp 13094 89
all 13095
imp 13096 89
imp 6115 1388
imp 1926 6132
all 13099
all 13100
imp 13101 1946
imp 13102 89
imp 13103 89
imp 262 13104
imp 13105 89
imp 13106 89
all 13107
imp 13108 89
imp 13109 89
all 13110
imp 13111 89
imp 13112 3377
imp 13113 89
imp 13114 89
all 13115
imp 13116 89
imp 13117 13033
imp 13118 89
imp 13119 89
imp 3524 13120
imp 13121 89
imp 13122 89
imp 13098 13123
imp 13124 89
imp 13125 89
all 13126
imp 13127 89
imp 6110 13128
imp 6177 1069
imp 13130 89
imp 13129 13131
imp 13132 89
imp 13133 89
imp 3612 13134
imp 13135 89
imp 13136 89
all 13137
imp 13138 89
= 4842 1885
imp 13140 89
all 13141
imp 13142 89
imp 13143 89
imp 4841 13144
imp 13145 89
imp 13146 89
imp 6596 13147
imp 13148 89
imp 13149 89
all 13150
imp 13151 89
imp 4479 13152
imp 5131 13153
imp 13154 89
imp 4519 13155
imp 13156 89
imp 13157 89
imp 6576 13158
imp 13159 89
imp 13160 5361
imp 13139 13161
imp 13097 13162
imp 13055 13163
imp 5093 13164
all 13165
all 13166
all 13167
all 13168
all 13169
all 13170
imp 466 13171
all 13172
all 13173
= 7 6
imp 13175 89
all 13176
imp 13177 89
= 7 183
imp 13179 89
all 13180
imp 13181 89
imp 13182 13171
imp 6218 2638
imp 1475 6235
all 13185
all 13186
imp 13187 5181
imp 13188 89
imp 13189 89
imp 262 13190
imp 13191 89
imp 13192 89
all 13193
imp 13194 89
imp 13195 89
all 13196
imp 13197 89
imp 13198 3377
imp 13199 89
imp 13200 89
all 13201
imp 13202 89
imp 2820 6264
imp 6258 13204
imp 13205 89
imp 13203 13206
imp 13207 89
imp 13208 89
imp 5149 13209
imp 13210 89
imp 13211 89
imp 13184 13212
imp 13213 89
imp 13214 89
all 13215
imp 13216 89
imp 6213 13217
imp 6280 2059
imp 13219 89
imp 13218 13220
imp 13221 89
imp 13222 89
imp 5127 13223
imp 13224 89
imp 13225 89
all 13226
imp 13227 89
imp 6218 2059
imp 1528 6235
all 13230
all 13231
imp 13232 3601
imp 13233 89
imp 13234 89
imp 262 13235
imp 13236 89
imp 13237 89
all 13238
imp 13239 89
imp 13240 89
all 13241
imp 13242 89
imp 13243 3377
imp 13244 89
imp 13245 89
all 13246
imp 13247 89
imp 13248 13206
imp 13249 89
imp 13250 89
imp 3621 13251
imp 13252 89
imp 13253 89
imp 13229 13254
imp 13255 89
imp 13256 89
all 13257
imp 13258 89
imp 6213 13259
imp 6280 1388
imp 13261 89
imp 13260 13262
imp 13263 89
imp 13264 89
imp 5244 13265
imp 13266 89
imp 13267 89
all 13268
imp 13269 89
imp 6218 1388
imp 1926 6235
all 13272
all 13273
imp 13274 1946
imp 13275 89
imp 13276 89
imp 262 13277
imp 13278 89
imp 13279 89
all 13280
imp 13281 89
imp 13282 89
all 13283
imp 13284 89
imp 13285 3377
imp 13286 89
imp 13287 89
all 13288
imp 13289 89
imp 13290 13206
imp 13291 89
imp 13292 89
imp 3524 13293
imp 13294 89
imp 13295 89
imp 13271 13296
imp 13297 89
imp 13298 89
all 13299
imp 13300 89
imp 6213 13301
imp 6280 1069
imp 13303 89
imp 13302 13304
imp 13305 89
imp 13306 89
imp 3612 13307
imp 13308 89
imp 13309 89
all 13310
imp 13311 89
= 4842 2061
imp 13313 89
all 13314
imp 13315 89
imp 13316 89
imp 4841 13317
imp 13318 89
imp 13319 89
imp 6744 13320
imp 13321 89
imp 13322 89
all 13323
imp 13324 89
imp 4479 13325
imp 5201 13326
imp 13327 89
imp 4519 13328
imp 13329 89
imp 13330 89
imp 6724 13331
imp 13332 89
imp 13333 5361
imp 13312 13334
imp 13270 13335
imp 13228 13336
imp 5093 13337
all 13338
all 13339
all 13340
all 13341
all 13342
all 13343
imp 466 13344
all 13345
spec 13346 208 5655
spec 13183 1 13347
spec 107 208 5655
mp 13178 13348 13349
gen 13350
intro 13351
all 13183
imp 13173 13353
all 13354
= 7 0
imp 13356 89
all 13357
imp 13358 89
imp 13359 5372
all 13360
ind 13173
spec 196 1 5655
imp 112 201
imp 266 13364
imp 123 5572
imp 1467 13366
all 13367
spec 140 208 5655
spec 13368 0 13369
spec 13365 1 13370
mp 13359 13371 5655
mp 112 13372 7498
mp 195 13363 13373
intro 13374
dne 13375
intro 13376
gen 13377
mp 13361 13362 13378
= 7 1471
imp 13380 89
all 13381
imp 13382 89
* 1524 5
+ 13384 1
= 13385 777
imp 13386 89
imp 13383 13387
imp 13388 89
imp 13389 89
all 13390
imp 13391 89
imp 6888 13392
imp 13393 89
imp 6884 13394
imp 13395 89
imp 13396 89
all 13397
= 2190 810
imp 13399 89
imp 510 13400
imp 13401 89
imp 13402 89
all 13403
imp 13404 89
imp 328 13405
imp 13406 89
imp 997 13407
imp 13408 89
imp 13409 89
all 13410
imp 13411 89
spec 2408 599 5655
spec 13412 777 13413
+ 8022 17
= 1978 13415
imp 13416 89
all 13417
imp 13418 89
imp 6981 3377
imp 13420 89
imp 13421 89
all 13422
imp 13423 89
imp 2820 6996
imp 6990 13425
imp 13426 89
imp 13424 13427
imp 13428 89
imp 13429 89
imp 3364 13430
imp 13431 89
imp 13432 89
imp 6951 13433
imp 13434 89
imp 13435 89
all 13436
imp 13437 89
imp 6945 13438
imp 13439 7014
imp 13440 89
imp 13441 89
imp 2984 13442
imp 13443 89
imp 13444 89
all 13445
imp 13446 89
imp 13447 89
all 13448
spec 3412 1 5655
spec 3411 810 13450
+ 4480 127
= 2053 13452
imp 13453 89
all 13454
imp 13455 89
= 6032 1471
imp 13457 89
all 13458
imp 13459 89
imp 13460 89
= 6111 810
imp 13462 89
all 13463
imp 13464 89
imp 8168 206
+ 9904 1
= 13467 810
imp 13468 89
imp 10912 13469
imp 13470 89
imp 13471 89
all 13472
imp 13473 89
imp 9903 13474
imp 13475 89
imp 13466 13476
imp 13477 89
imp 13478 89
all 13479
= 2190 1524
imp 13481 89
imp 510 13482
imp 13483 89
imp 13484 89
all 13485
imp 13486 89
imp 328 13487
imp 13488 89
imp 997 13489
imp 13490 89
imp 13491 89
all 13492
imp 13493 89
spec 2408 606 5655
spec 13494 1524 13495
+ 3147 142
= 2640 13497
imp 13498 89
all 13499
imp 13500 89
imp 8309 206
= 7 3064
imp 13503 89
all 13504
imp 13505 89
* 3035 5
+ 13507 1
= 13508 810
imp 13509 89
imp 13506 13510
imp 13511 89
imp 13512 89
all 13513
imp 13514 89
imp 11064 13515
imp 13516 89
imp 13502 13517
imp 13518 89
imp 13519 89
all 13520
spec 13494 1471 13495
+ 2753 282
= 4762 13523
imp 13524 89
all 13525
imp 13526 89
imp 8272 3377
imp 13528 89
imp 13529 89
all 13530
imp 13531 89
imp 13532 9980
imp 13533 89
imp 13534 89
imp 3364 13535
imp 13536 89
imp 13537 89
imp 8240 13538
imp 13539 89
imp 13540 89
all 13541
imp 13542 89
imp 8234 13543
imp 13544 8305
imp 13545 89
imp 13546 89
imp 1593 13547
imp 13548 89
imp 13549 89
all 13550
imp 13551 89
imp 13552 89
all 13553
imp 3515 3403
imp 13555 89
imp 13556 89
all 13557
imp 13558 89
imp 13559 89
all 13560
imp 13561 89
spec 3412 5 5655
spec 13562 2647 13563
+ 3322 599
= 5782 13565
imp 13566 89
all 13567
imp 13568 89
imp 8516 3377
imp 13570 89
imp 13571 89
all 13572
imp 13573 89
imp 13574 11274
imp 13575 89
imp 13576 89
imp 3364 13577
imp 13578 89
imp 13579 89
imp 8500 13580
imp 13581 89
imp 13582 89
all 13583
imp 13584 89
imp 8421 13585
imp 13586 8541
imp 13587 89
imp 13588 89
imp 1593 13589
imp 13590 89
imp 13591 89
all 13592
imp 13593 89
imp 13594 89
all 13595
spec 13562 3035 13563
+ 2745 606
= 5143 13598
imp 13599 89
all 13600
imp 13601 89
= 4842 6220
imp 13603 89
all 13604
imp 13605 89
imp 13606 89
imp 4841 13607
imp 13608 89
imp 13609 89
imp 11631 13610
imp 13611 89
imp 13612 89
all 13613
imp 13614 89
imp 4479 13615
imp 8281 13616
imp 13617 89
imp 4519 13618
imp 13619 89
imp 13620 89
imp 11612 13621
imp 13622 89
imp 13623 89
all 13624
= 752 6952
imp 13626 89
all 13627
imp 13628 89
imp 13629 89
imp 367 13630
imp 13631 89
imp 13632 89
imp 11843 13633
imp 13634 89
imp 13635 89
all 13636
imp 13637 89
imp 328 13638
imp 8472 13639
imp 13640 89
imp 997 13641
imp 13642 89
imp 13643 89
imp 11824 13644
imp 13645 89
imp 13646 89
all 13647
imp 13648 89
spec 1370 3064 5655
spec 13649 282 13650
+ 3314 777
= 6111 13652
imp 13653 89
all 13654
imp 13655 89
+ 599 606
+ 13657 1
= 13658 13652
imp 13659 89
all 13660
imp 13661 89
= 6111 13657
imp 13663 89
all 13664
imp 13665 89
+ 606 777
= 6214 13667
imp 13668 89
all 13669
imp 13670 89
+ 13667 1
= 13672 5
imp 13673 89
all 13674
imp 13675 89
= 6214 5
imp 13677 89
all 13678
imp 13679 89
imp 13676 13680
imp 13671 13681
= 6946 17
imp 13683 89
all 13684
imp 13685 89
imp 123 10917
imp 13686 13687
all 13688
+ 282 599
spec 140 1524 5655
spec 13689 13690 13691
spec 13682 13598 13692
= 1524 13690
= 1471 1
imp 13695 13680
spec 125 1524 5655
spec 13696 13690 13697
imp 5127 11515
imp 13699 89
imp 13700 89
all 13701
imp 13702 89
imp 8606 8309
imp 996 8309
imp 6790 8626
all 13706
all 13707
imp 13708 11213
imp 13709 89
imp 13710 89
imp 262 13711
imp 13712 89
imp 13713 89
all 13714
imp 13715 89
imp 13716 89
all 13717
imp 13718 89
imp 13719 3377
imp 13720 89
imp 13721 89
all 13722
imp 13723 89
imp 13724 11498
imp 13725 89
imp 13726 89
imp 13705 13727
imp 13728 89
imp 13729 89
imp 13704 13730
imp 13731 89
imp 13732 89
all 13733
imp 13734 89
imp 8601 13735
imp 8675 8168
imp 13737 89
imp 13736 13738
imp 13739 89
imp 13740 89
imp 11265 13741
imp 13742 89
imp 13743 89
all 13744
imp 13745 89
imp 8788 8501
imp 996 8501
imp 10572 8809
all 13749
all 13750
imp 13751 11254
imp 13752 89
imp 13753 89
imp 262 13754
imp 13755 89
imp 13756 89
all 13757
imp 13758 89
imp 13759 89
all 13760
imp 13761 89
imp 13762 3377
imp 13763 89
imp 13764 89
all 13765
imp 13766 89
imp 13767 11723
imp 13768 89
imp 13769 89
imp 13748 13770
imp 13771 89
imp 13772 89
imp 13747 13773
imp 13774 89
imp 13775 89
all 13776
imp 13777 89
imp 8783 13778
imp 8858 8309
imp 13780 89
imp 13779 13781
imp 13782 89
imp 13783 89
imp 11474 13784
imp 13785 89
imp 13786 89
all 13787
imp 13788 89
imp 8879 3377
imp 13790 89
imp 13791 89
all 13792
imp 13793 89
imp 13794 11723
imp 13795 89
imp 13796 89
imp 3364 13797
imp 13798 89
imp 13799 89
imp 8863 13800
imp 13801 89
imp 13802 89
all 13803
imp 13804 89
imp 8783 13805
imp 13806 8904
imp 13807 89
imp 13808 89
imp 9475 13809
imp 13810 89
imp 13811 89
all 13812
imp 13813 89
+ 1 606
= 1471 13815
imp 13814 13816
imp 13789 13817
imp 11699 12017
imp 13819 89
imp 13820 89
all 13821
imp 13822 89
imp 9051 3377
imp 13824 89
imp 13825 89
all 13826
imp 13827 89
imp 13828 11933
imp 13829 89
imp 13830 89
imp 3364 13831
imp 13832 89
imp 13833 89
imp 9037 13834
imp 13835 89
imp 13836 89
all 13837
imp 13838 89
imp 8964 13839
imp 13840 9073
imp 13841 89
imp 13842 89
imp 11347 13843
imp 13844 89
imp 13845 89
all 13846
imp 13847 89
+ 1 777
= 5 13849
imp 13848 13850
imp 13823 13851
all 13852
imp 8864 4486
= 7 6043
imp 13855 89
all 13856
imp 13857 89
* 5885 606
+ 13859 1
= 13860 3064
imp 13861 89
imp 13858 13862
imp 13863 89
imp 13864 89
all 13865
imp 13866 89
imp 11829 13867
imp 13868 89
imp 13854 13869
imp 13870 89
= 7 6786
imp 13872 89
all 13873
imp 13874 89
* 6043 5
+ 13876 1
= 13877 3027
imp 13878 89
imp 13875 13879
imp 13880 89
imp 13881 89
all 13882
imp 13883 89
imp 12029 13884
imp 13885 89
imp 12025 13886
imp 13887 89
imp 11910 12275
imp 13889 89
imp 13890 89
all 13891
imp 13892 89
imp 12123 1069
imp 1563 12141
all 13895
all 13896
imp 13897 1582
imp 13898 89
imp 13899 89
imp 262 13900
imp 13901 89
imp 13902 89
all 13903
imp 13904 89
imp 13905 89
all 13906
imp 13907 89
imp 13908 3377
imp 13909 89
imp 13910 89
all 13911
imp 13912 89
imp 13913 12173
imp 13914 89
imp 13915 89
imp 3364 13916
imp 13917 89
imp 13918 89
imp 13894 13919
imp 13920 89
imp 13921 89
all 13922
imp 13923 89
imp 12118 13924
imp 12186 996
imp 13926 89
imp 13925 13927
imp 13928 89
imp 13929 89
imp 1593 13930
imp 13931 89
imp 13932 89
all 13933
imp 13934 89
imp 13935 4393
imp 13893 13936
all 13937
all 13938
imp 13888 13939
imp 8601 13940
= 7 7777
imp 13942 89
all 13943
imp 13944 89
* 6786 5
+ 13946 1
= 13947 17
imp 13948 89
imp 13945 13949
imp 13950 89
imp 13951 89
all 13952
imp 13953 89
imp 12287 13954
imp 13955 89
imp 12283 13956
imp 13957 89
imp 3515 12532
imp 13959 89
imp 13960 89
all 13961
imp 13962 89
imp 12380 1069
imp 1563 12398
all 13965
all 13966
imp 13967 1582
imp 13968 89
imp 13969 89
imp 262 13970
imp 13971 89
imp 13972 89
all 13973
imp 13974 89
imp 13975 89
all 13976
imp 13977 89
imp 13978 3377
imp 13979 89
imp 13980 89
all 13981
imp 13982 89
imp 13983 12430
imp 13984 89
imp 13985 89
imp 3364 13986
imp 13987 89
imp 13988 89
imp 13964 13989
imp 13990 89
imp 13991 89
all 13992
imp 13993 89
imp 12375 13994
imp 12443 996
imp 13996 89
imp 13995 13997
imp 13998 89
imp 13999 89
imp 1593 14000
imp 14001 89
imp 14002 89
all 14003
imp 14004 89
imp 14005 4393
imp 13963 14006
all 14007
all 14008
imp 13958 14009
imp 8783 14010
all 14011
spec 4431 3027 5655
spec 14012 3035 14013
spec 13941 599 14014
mp 8421 14015 5655
mp 13871 14016 5655
spec 13853 1524 14017
spec 13818 282 14018
mp 13746 14019 5655
mp 13703 14020 5655
mp 13694 13698 14021
mp 13666 13693 14022
+ 5357 4481
+ 14024 1
= 14025 13652
imp 14026 89
all 14027
imp 14028 89
= 13658 14024
imp 14030 89
all 14031
imp 14032 89
+ 13415 3148
= 13672 14034
imp 14035 89
all 14036
imp 14037 89
+ 14034 1
= 14039 5
imp 14040 89
all 14041
imp 14042 89
imp 14043 13676
imp 14038 14044
+ 777 810
+ 14046 1
= 14047 17
imp 14048 89
all 14049
imp 14050 89
= 14047 5
imp 14052 89
all 14053
imp 14054 89
imp 123 14055
imp 14051 14056
all 14057
s 8022
+ 19 14059
spec 140 13690 5655
spec 14058 14060 14061
spec 14045 13598 14062
= 2640 4481
imp 14064 89
all 14065
imp 14066 89
= 2053 5357
imp 14068 89
all 14069
imp 14070 89
= 2640 13415
imp 14072 89
all 14073
imp 14074 89
= 4762 5
imp 14076 89
all 14077
imp 14078 89
+ 13415 5
= 13672 14080
imp 14081 89
all 14082
imp 14083 89
imp 14079 14084
imp 14075 14085
= 4762 13452
imp 14087 89
all 14088
imp 14089 89
+ 12898 1
+ 13452 5
= 14091 14092
imp 14093 89
all 14094
imp 14095 89
imp 123 14096
imp 14090 14097
all 14098
= 5782 127
imp 14100 89
all 14101
imp 14102 89
+ 8074 1
= 14104 150
imp 14105 89
all 14106
imp 14107 89
imp 123 14108
imp 14103 14109
all 14110
all 14111
spec 159 282 5655
spec 14112 19 14113
spec 14099 599 14114
spec 14086 14059 14115
imp 3515 11606
imp 14117 89
imp 14118 89
all 14119
imp 14120 89
imp 8606 2059
imp 1528 8626
all 14123
all 14124
imp 14125 3601
imp 14126 89
imp 14127 89
imp 262 14128
imp 14129 89
imp 14130 89
all 14131
imp 14132 89
imp 14133 89
all 14134
imp 14135 89
imp 14136 3377
imp 14137 89
imp 14138 89
all 14139
imp 14140 89
imp 14141 11498
imp 14142 89
imp 14143 89
imp 3621 14144
imp 14145 89
imp 14146 89
imp 14122 14147
imp 14148 89
imp 14149 89
all 14150
imp 14151 89
imp 8601 14152
imp 8675 1388
imp 14154 89
imp 14153 14155
imp 14156 89
imp 14157 89
imp 3612 14158
imp 14159 89
imp 14160 89
all 14161
imp 14162 89
= 4762 3148
imp 14164 89
all 14165
imp 14166 89
imp 9475 11740
imp 14168 89
imp 14169 89
all 14170
imp 14171 89
imp 8788 2638
imp 1475 8809
all 14174
all 14175
imp 14176 5181
imp 14177 89
imp 14178 89
imp 262 14179
imp 14180 89
imp 14181 89
all 14182
imp 14183 89
imp 14184 89
all 14185
imp 14186 89
imp 14187 3377
imp 14188 89
imp 14189 89
all 14190
imp 14191 89
imp 14192 11723
imp 14193 89
imp 14194 89
imp 5149 14195
imp 14196 89
imp 14197 89
imp 14173 14198
imp 14199 89
imp 14200 89
all 14201
imp 14202 89
imp 8783 14203
imp 8858 2059
imp 14205 89
imp 14204 14206
imp 14207 89
imp 14208 89
imp 5244 14209
imp 14210 89
imp 14211 89
all 14212
imp 14213 89
imp 3612 11782
imp 14215 89
imp 14216 89
all 14217
imp 14218 89
= 6032 6952
imp 14220 89
all 14221
imp 14222 89
imp 14223 89
imp 6600 14224
imp 14225 89
imp 14226 89
imp 11843 14227
imp 14228 89
imp 14229 89
all 14230
imp 14231 89
imp 6582 14232
imp 8472 14233
imp 14234 89
imp 6578 14235
imp 14236 89
imp 14237 89
imp 11824 14238
imp 14239 89
= 2640 11435
imp 14241 89
all 14242
imp 14243 89
imp 14240 14244
imp 14219 14245
imp 14214 14246
imp 14172 14247
imp 14167 14248
= 5782 2754
imp 14250 89
all 14251
imp 14252 89
imp 8969 6883
imp 996 6883
imp 3031 8987
all 14256
all 14257
imp 14258 11575
imp 14259 89
imp 14260 89
imp 262 14261
imp 14262 89
imp 14263 89
all 14264
imp 14265 89
imp 14266 89
all 14267
imp 14268 89
imp 14269 3377
imp 14270 89
imp 14271 89
all 14272
imp 14273 89
imp 14274 11933
imp 14275 89
imp 14276 89
imp 14255 14277
imp 14278 89
imp 14279 89
imp 14254 14280
imp 14281 89
imp 14282 89
all 14283
imp 14284 89
imp 8964 14285
imp 9032 6725
imp 14287 89
imp 14286 14288
imp 14289 89
imp 14290 89
imp 11347 14291
imp 14292 89
imp 14293 89
all 14294
imp 14295 89
imp 8969 4486
imp 5097 8987
all 14298
all 14299
imp 14300 5116
imp 14301 89
imp 14302 89
imp 262 14303
imp 14304 89
imp 14305 89
all 14306
imp 14307 89
imp 14308 89
all 14309
imp 14310 89
imp 14311 3377
imp 14312 89
imp 14313 89
all 14314
imp 14315 89
imp 14316 11933
imp 14317 89
imp 14318 89
imp 11266 14319
imp 14320 89
imp 14321 89
imp 14297 14322
imp 14323 89
imp 14324 89
all 14325
imp 14326 89
imp 8964 14327
imp 9032 2638
imp 14329 89
imp 14328 14330
imp 14331 89
imp 14332 89
imp 5127 14333
imp 14334 89
imp 14335 89
all 14336
imp 14337 89
imp 5244 12017
imp 14339 89
imp 14340 89
all 14341
imp 14342 89
= 6749 7778
imp 14344 89
all 14345
imp 14346 89
imp 14347 89
imp 6748 14348
imp 14349 89
imp 14350 89
imp 12043 14351
imp 14352 89
imp 14353 89
all 14354
imp 14355 89
imp 6730 14356
imp 8652 14357
imp 14358 89
imp 6726 14359
imp 14360 89
imp 14361 89
imp 12023 14362
imp 14363 89
= 4762 11659
imp 14365 89
all 14366
imp 14367 89
imp 14364 14368
imp 14343 14369
imp 14338 14370
imp 14296 14371
imp 14253 14372
all 14373
= 5143 3323
imp 14375 89
all 14376
imp 14377 89
imp 12123 8166
imp 996 8166
imp 5889 12141
all 14381
all 14382
imp 14383 8185
imp 14384 89
imp 14385 89
imp 262 14386
imp 14387 89
imp 14388 89
all 14389
imp 14390 89
imp 14391 89
all 14392
imp 14393 89
imp 14394 3377
imp 14395 89
imp 14396 89
all 14397
imp 14398 89
imp 14399 12173
imp 14400 89
imp 14401 89
imp 14380 14402
imp 14403 89
imp 14404 89
imp 14379 14405
imp 14406 89
imp 14407 89
all 14408
imp 14409 89
imp 12118 14410
imp 12186 6883
imp 14412 89
imp 14411 14413
imp 14414 89
imp 14415 89
imp 11586 14416
imp 14417 89
imp 14418 89
all 14419
imp 14420 89
imp 9475 12233
imp 14422 89
imp 14423 89
all 14424
imp 14425 89
imp 5127 12275
imp 14427 89
imp 14428 89
all 14429
imp 14430 89
= 6907 7871
imp 14432 89
all 14433
imp 14434 89
imp 14435 89
imp 6906 14436
imp 14437 89
imp 14438 89
imp 12301 14439
imp 14440 89
imp 14441 89
all 14442
imp 14443 89
imp 6888 14444
imp 8835 14445
imp 14446 89
imp 6884 14447
imp 14448 89
imp 14449 89
imp 12281 14450
imp 14451 89
= 5782 5357
imp 14453 89
all 14454
imp 14455 89
imp 14452 14456
imp 14431 14457
imp 14426 14458
imp 14421 14459
imp 14378 14460
all 14461
all 14462
s 2745
= 6111 14464
imp 14465 89
all 14466
imp 14467 89
imp 11798 12448
imp 14469 89
imp 14470 89
all 14471
imp 14472 89
imp 11347 12490
imp 14474 89
imp 14475 89
all 14476
imp 14477 89
imp 9475 12532
imp 14479 89
imp 14480 89
all 14481
imp 14482 89
imp 8166 206
= 8 2647
imp 14485 89
all 14486
imp 14487 89
+ 3072 1
= 14489 8243
imp 14490 89
all 14491
imp 14492 89
imp 14493 89
imp 14488 14494
imp 14495 89
imp 14496 89
imp 12558 14497
imp 14498 89
imp 14499 89
all 14500
imp 14501 89
imp 9131 14502
imp 9010 14503
imp 14504 89
imp 14484 14505
imp 14506 89
imp 14507 89
imp 12538 14508
imp 14509 89
imp 14510 5361
imp 14483 14511
imp 14478 14512
imp 14473 14513
imp 14468 14514
all 14515
all 14516
all 14517
+ 1524 282
s 14519
= 6214 14520
imp 14521 89
all 14522
imp 14523 89
imp 9958 12678
imp 14525 89
imp 14526 89
all 14527
imp 14528 89
imp 11586 12720
imp 14530 89
imp 14531 89
all 14532
imp 14533 89
= 8 3035
imp 14535 89
all 14536
imp 14537 89
= 9135 8431
imp 14539 89
all 14540
imp 14541 89
imp 14542 89
imp 14538 14543
imp 14544 89
imp 14545 89
imp 12782 14546
imp 14547 89
imp 14548 89
all 14549
imp 14550 89
imp 9903 14551
imp 12164 14552
imp 14553 89
imp 13466 14554
imp 14555 89
imp 14556 89
imp 12768 14557
imp 14558 89
imp 14559 5361
imp 12767 14560
imp 14534 14561
imp 14529 14562
imp 14524 14563
all 14564
all 14565
all 14566
all 14567
= 6946 3148
imp 14569 89
all 14570
imp 14571 89
= 59 8793
imp 14573 89
all 14574
imp 14575 89
= 1 8610
imp 1372 14577
imp 14576 14578
all 14579
imp 14580 89
imp 12651 14581
imp 14582 89
+ 8793 1
= 14584 51
imp 14585 89
all 14586
imp 14587 89
imp 14588 2638
v n29
* 5 14590
s 14591
+ 14592 1
= 14593 288
imp 14594 89
all 14595
imp 14596 89
+ 293 14591
= 142 14598
imp 14599 89
all 14600
imp 14601 89
imp 14602 89
imp 14597 14603
imp 14604 89
imp 281 14605
imp 1475 14606
all 14607
all 14608
imp 14609 5181
imp 14610 89
imp 14611 89
imp 262 14612
imp 14613 89
imp 14614 89
all 14615
imp 14616 89
imp 14617 89
all 14618
imp 14619 89
imp 14620 3377
imp 14621 89
imp 14622 89
all 14623
imp 14624 89
= 247 8793
imp 14626 89
all 14627
imp 14628 89
* 8793 1
= 14630 5
imp 14631 89
all 14632
imp 14633 89
imp 14634 89
imp 2820 14635
imp 14629 14636
imp 14637 89
imp 14625 14638
imp 14639 89
imp 14640 89
imp 5149 14641
imp 14642 89
imp 14643 89
imp 14589 14644
imp 14645 89
imp 14646 89
all 14647
imp 14648 89
imp 14583 14649
imp 14583 89
imp 14651 2059
imp 14652 89
imp 14650 14653
imp 14654 89
imp 14655 89
imp 11224 14656
imp 14657 89
imp 14658 89
all 14659
imp 14660 89
imp 14588 2059
imp 1528 14606
all 14663
all 14664
imp 14665 3601
imp 14666 89
imp 14667 89
imp 262 14668
imp 14669 89
imp 14670 89
all 14671
imp 14672 89
imp 14673 89
all 14674
imp 14675 89
imp 14676 3377
imp 14677 89
imp 14678 89
all 14679
imp 14680 89
imp 14681 14638
imp 14682 89
imp 14683 89
imp 3621 14684
imp 14685 89
imp 14686 89
imp 14662 14687
imp 14688 89
imp 14689 89
all 14690
imp 14691 89
imp 14583 14692
imp 14651 1388
imp 14694 89
imp 14693 14695
imp 14696 89
imp 14697 89
imp 5244 14698
imp 14699 89
imp 14700 89
all 14701
imp 14702 89
imp 14588 1388
imp 1926 14606
all 14705
all 14706
imp 14707 1946
imp 14708 89
imp 14709 89
imp 262 14710
imp 14711 89
imp 14712 89
all 14713
imp 14714 89
imp 14715 89
all 14716
imp 14717 89
imp 14718 3377
imp 14719 89
imp 14720 89
all 14721
imp 14722 89
imp 14723 14638
imp 14724 89
imp 14725 89
imp 3524 14726
imp 14727 89
imp 14728 89
imp 14704 14729
imp 14730 89
imp 14731 89
all 14732
imp 14733 89
imp 14583 14734
imp 14651 1069
imp 14736 89
imp 14735 14737
imp 14738 89
imp 14739 89
imp 3612 14740
imp 14741 89
imp 14742 89
all 14743
imp 14744 89
imp 12380 206
imp 770 12398
all 14747
all 14748
imp 14749 864
imp 14750 89
imp 14751 89
imp 262 14752
imp 14753 89
imp 14754 89
all 14755
imp 14756 89
imp 14757 89
all 14758
imp 14759 89
= 9251 8611
imp 14761 89
all 14762
imp 14763 89
imp 14764 89
imp 11095 14765
imp 14766 89
imp 14767 89
imp 14760 14768
imp 14769 89
imp 14770 89
all 14771
imp 14772 89
imp 11064 14773
imp 12421 14774
imp 14775 89
imp 13502 14776
imp 14777 89
imp 14778 89
imp 14746 14779
imp 14780 89
imp 14781 5361
imp 14745 14782
imp 14703 14783
imp 14661 14784
imp 14572 14785
all 14786
all 14787
all 14788
all 14789
all 14790
= 3015 3064
imp 14792 89
all 14793
imp 14794 89
= 7 3027
imp 14796 89
all 14797
imp 14798 89
= 59 8971
imp 14800 89
all 14801
imp 14802 89
= 1 8793
imp 1372 14804
imp 14803 14805
all 14806
imp 14807 89
imp 14629 14808
imp 14809 89
+ 8971 1
= 14811 51
imp 14812 89
all 14813
imp 14814 89
imp 14815 2638
v n30
* 5 14817
s 14818
+ 14819 1
= 14820 288
imp 14821 89
all 14822
imp 14823 89
+ 293 14818
= 142 14825
imp 14826 89
all 14827
imp 14828 89
imp 14829 89
imp 14824 14830
imp 14831 89
imp 281 14832
imp 1475 14833
all 14834
all 14835
imp 14836 5181
imp 14837 89
imp 14838 89
imp 262 14839
imp 14840 89
imp 14841 89
all 14842
imp 14843 89
imp 14844 89
all 14845
imp 14846 89
imp 14847 3377
imp 14848 89
imp 14849 89
all 14850
imp 14851 89
= 247 8971
imp 14853 89
all 14854
imp 14855 89
* 8971 1
= 14857 5
imp 14858 89
all 14859
imp 14860 89
imp 14861 89
imp 2820 14862
imp 14856 14863
imp 14864 89
imp 14852 14865
imp 14866 89
imp 14867 89
imp 5149 14868
imp 14869 89
imp 14870 89
imp 14816 14871
imp 14872 89
imp 14873 89
all 14874
imp 14875 89
imp 14810 14876
imp 14810 89
imp 14878 2059
imp 14879 89
imp 14877 14880
imp 14881 89
imp 14882 89
imp 5127 14883
imp 14884 89
imp 14885 89
all 14886
imp 14887 89
imp 14815 2059
imp 1528 14833
all 14890
all 14891
imp 14892 3601
imp 14893 89
imp 14894 89
imp 262 14895
imp 14896 89
imp 14897 89
all 14898
imp 14899 89
imp 14900 89
all 14901
imp 14902 89
imp 14903 3377
imp 14904 89
imp 14905 89
all 14906
imp 14907 89
imp 14908 14865
imp 14909 89
imp 14910 89
imp 3621 14911
imp 14912 89
imp 14913 89
imp 14889 14914
imp 14915 89
imp 14916 89
all 14917
imp 14918 89
imp 14810 14919
imp 14878 1388
imp 14921 89
imp 14920 14922
imp 14923 89
imp 14924 89
imp 5244 14925
imp 14926 89
imp 14927 89
all 14928
imp 14929 89
imp 14815 1388
imp 1926 14833
all 14932
all 14933
imp 14934 1946
imp 14935 89
imp 14936 89
imp 262 14937
imp 14938 89
imp 14939 89
all 14940
imp 14941 89
imp 14942 89
all 14943
imp 14944 89
imp 14945 3377
imp 14946 89
imp 14947 89
all 14948
imp 14949 89
imp 14950 14865
imp 14951 89
imp 14952 89
imp 3524 14953
imp 14954 89
imp 14955 89
imp 14931 14956
imp 14957 89
imp 14958 89
all 14959
imp 14960 89
imp 14810 14961
imp 14878 1069
imp 14963 89
imp 14962 14964
imp 14965 89
imp 14966 89
imp 3612 14967
imp 14968 89
imp 14969 89
all 14970
imp 14971 89
imp 12610 206
imp 770 12628
all 14974
all 14975
imp 14976 864
imp 14977 89
imp 14978 89
imp 262 14979
imp 14980 89
imp 14981 89
all 14982
imp 14983 89
imp 14984 89
all 14985
imp 14986 89
= 4842 8794
imp 14988 89
all 14989
imp 14990 89
imp 14991 89
imp 4841 14992
imp 14993 89
imp 14994 89
imp 14987 14995
imp 14996 89
imp 14997 89
all 14998
imp 14999 89
imp 4479 15000
imp 12651 15001
imp 15002 89
imp 4519 15003
imp 15004 89
imp 15005 89
imp 14973 15006
imp 15007 89
imp 15008 5361
imp 14972 15009
imp 14930 15010
imp 14888 15011
imp 5093 15012
all 15013
all 15014
all 15015
all 15016
all 15017
all 15018
imp 14799 15019
spec 15020 599 5655
all 13862
imp 15022 89
= 3015 13859
imp 15024 89
all 15025
imp 15026 89
* 6043 777
= 4842 15028
imp 15029 89
all 15030
imp 15031 89
+ 15028 1
= 15033 5
imp 15034 89
all 15035
imp 15036 89
imp 15037 7140
imp 15032 15038
= 6032 17
imp 15040 89
all 15041
imp 15042 89
imp 123 7163
imp 15043 15044
all 15045
* 3027 599
spec 140 876 5655
spec 15046 15047 15048
spec 15039 3035 15049
* 51 606
s 15051
+ 15052 1
= 15053 13859
imp 15054 89
all 15055
imp 15056 89
= 3015 15052
imp 15058 89
all 15059
imp 15060 89
* 51 777
s 15062
= 4842 15063
imp 15064 89
all 15065
imp 15066 89
+ 15063 1
= 15068 5
imp 15069 89
all 15070
imp 15071 89
imp 15072 7140
imp 15067 15073
* 51 599
s 15075
spec 15046 15076 15048
spec 15074 15047 15077
= 876 15076
= 1930 1
imp 15080 7140
spec 125 876 5655
spec 15081 15076 15082
+ 51 599
= 1 15052
= 15052 1
+ 599 51
= 2640 13815
spec 15 599 5655
spec 15088 51 15089
+ 606 51
= 1 15091
= 15091 1
+ 599 0
s 15094
+ 606 0
s 15096
= 15097 208
add0 599
law 15099
refl 15095
law 15101
subst 15098 15094 599 15100 15102
addS 599 0
law 15104
subst 15093 15095 876 15103 15105
refl 15087
law 15107
subst 15092 15087 876 15106 15108
= 15052 208
spec 56 599 5655
refl 15076
law 15112
subst 15110 15075 599 15111 15113
subst 15086 876 15087 15109 15114
subst 15086 15087 15084 15090 15115
subst 15085 15076 15084 15116 15113
subst 15080 15087 15084 15090 15109
subst 15080 15084 15076 15117 15118
mp 15079 15083 15119
mp 15061 15078 15120
= 13860 13859
imp 15122 89
all 15123
imp 15124 89
= 15068 15028
imp 15126 89
all 15127
imp 15128 89
imp 15037 15072
imp 15129 15130
* 51 810
s 15132
+ 15133 1
= 15134 17
imp 15135 89
all 15136
imp 15137 89
= 15134 5
imp 15139 89
all 15140
imp 15141 89
imp 123 15142
imp 15138 15143
all 15144
spec 140 15076 5655
spec 15145 15047 15146
spec 15131 15047 15147
= 2640 606
imp 15149 89
all 15150
imp 15151 89
= 15068 13876
imp 15153 89
all 15154
imp 15155 89
imp 14079 15156
imp 6582 15157
imp 8472 15158
* 51 17
s 15160
+ 15161 1
= 15162 13946
imp 15163 89
all 15164
imp 15165 89
imp 123 15166
imp 328 15167
imp 8652 15168
all 15169
= 15162 163
imp 15171 89
all 15172
imp 15173 89
imp 123 15174
imp 328 15175
imp 990 15176
all 15177
all 15178
spec 1255 51 5655
spec 15179 3027 15180
spec 15170 599 15181
spec 15159 599 15182
mp 8281 5655 5655
intro 15184
intro 15185
mp 8420 5655 15186
intro 15187
dne 15188
mp 8281 15183 15189
= 0 599
imp 15191 89
= 2 606
imp 15193 89
all 15194
imp 15195 89
spec 7211 599 7212
spec 112 599 5655
mp 15196 15197 15198
subst 206 0 599 5655 7217
mp 4486 5655 15200
intro 15201
mp 15192 15199 15202
mp 4479 15190 15203
spec 107 599 5655
mp 15152 15204 15205
mp 15057 15148 15206
= 15047 15047
= 13859 1
imp 15209 15037
spec 125 15047 5655
spec 15210 15047 15211
refl 15047
law 15213
mp 15208 15212 15214
mp 15125 15207 15215
mp 15057 15121 15216
mp 15027 15050 15217
all 13879
imp 15219 89
imp 13888 15220
= 2190 5885
imp 15222 89
imp 510 15223
imp 15224 89
imp 15225 89
all 15226
imp 15227 89
imp 328 15228
imp 15229 89
imp 997 15230
imp 15231 89
all 15223
imp 15233 89
imp 15232 15234
all 15235
spec 4437 3035 5655
spec 15236 3027 15237
spec 15221 599 15238
mp 13871 15239 5655
mp 15023 15218 15240
mp 14795 5655 15241
intro 15242
refl 599
law 15244
subst 2631 599 0 5655 15245
= 8235 3064
imp 15247 89
all 15248
imp 15249 89
= 8422 5
imp 15251 89
all 15252
imp 15253 89
imp 15254 332
imp 12029 15255
imp 123 332
imp 328 15257
all 15258
spec 140 51 5655
spec 15259 3027 15260
spec 15256 3035 15261
= 319 246
imp 15263 89
all 15264
imp 15265 89
imp 1288 332
imp 15266 15267
spec 15259 246 15260
spec 15268 3027 15269
= 2 51
imp 15271 89
all 15272
imp 15273 89
imp 112 323
spec 190 0 5655
spec 15275 51 15276
mp 15274 15277 7301
mp 15266 15270 15278
mp 8281 15279 15189
mp 11829 15262 15280
mp 15250 15281 5655
subst 14799 0 599 15246 15282
mp 14795 5655 15283
intro 15284
mp 8387 15243 15285
intro 15286
dne 15287
mp 14795 15021 15288
spec 14791 142 15289
spec 14568 127 15290
spec 14518 282 15291
spec 14463 17 15292
spec 14374 5 15293
spec 14249 1 15294
imp 8864 1388
* 5885 142
+ 15297 1
= 15298 2647
imp 15299 89
imp 13858 15300
imp 15301 89
imp 15302 89
all 15303
imp 15304 89
imp 11829 15305
imp 15306 89
imp 15296 15307
imp 15308 89
imp 8864 2059
+ 8824 1
= 15311 3035
imp 15312 89
imp 13858 15313
imp 15314 89
imp 15315 89
all 15316
imp 15317 89
imp 11829 15318
imp 15319 89
imp 15310 15320
imp 15321 89
+ 3035 2647
s 15323
= 7771 15324
imp 15325 89
all 15326
imp 15327 89
s 3161
= 7861 15329
imp 15330 89
all 15331
imp 15332 89
imp 12024 2638
* 6043 599
+ 15335 1
= 15336 3064
imp 15337 89
imp 13875 15338
imp 15339 89
imp 15340 89
all 15341
imp 15342 89
imp 12029 15343
imp 15344 89
imp 15334 15345
imp 15346 89
imp 12024 2059
* 6043 282
+ 15349 1
= 15350 3035
imp 15351 89
imp 13875 15352
imp 15353 89
imp 15354 89
all 15355
imp 15356 89
imp 12029 15357
imp 15358 89
imp 15348 15359
imp 15360 89
= 8 3148
imp 15362 89
all 15363
imp 15364 89
imp 13888 15365
imp 15361 15366
imp 15347 15367
imp 15333 15368
imp 12029 15369
+ 3027 3064
s 15371
= 8235 15372
imp 15373 89
all 15374
imp 15375 89
imp 12282 4486
* 6786 606
+ 15378 1
= 15379 3027
imp 15380 89
imp 13945 15381
imp 15382 89
imp 15383 89
all 15384
imp 15385 89
imp 12287 15386
imp 15387 89
imp 15377 15388
imp 15389 89
imp 12282 996
* 6786 17
+ 15392 1
= 15393 3064
imp 15394 89
imp 13945 15395
imp 15396 89
imp 15397 89
all 15398
imp 15399 89
imp 12287 15400
imp 15401 89
imp 15391 15402
imp 15403 89
= 13947 5885
imp 15405 89
imp 13945 15406
imp 15407 89
imp 15408 89
all 15409
imp 15410 89
imp 12287 15411
imp 15412 89
imp 12283 15413
imp 15414 89
+ 606 17
s 15416
= 8 15417
imp 15418 89
all 15419
imp 15420 89
imp 15415 15421
imp 15404 15422
imp 15390 15423
imp 15376 15424
imp 12287 15425
all 15426
+ 5885 3027
s 15428
= 8422 15429
imp 15430 89
all 15431
imp 15432 89
imp 12539 1069
= 7 7870
imp 15435 89
all 15436
imp 15437 89
* 7777 127
+ 15439 1
= 15440 5885
imp 15441 89
imp 15438 15442
imp 15443 89
imp 15444 89
all 15445
imp 15446 89
imp 12544 15447
imp 15448 89
imp 15434 15449
imp 15450 89
imp 12539 996
* 7777 17
+ 15453 1
= 15454 3027
imp 15455 89
imp 15438 15456
imp 15457 89
imp 15458 89
all 15459
imp 15460 89
imp 12544 15461
imp 15462 89
imp 15452 15463
imp 15464 89
* 7777 5
+ 15466 1
= 15467 6043
imp 15468 89
imp 15438 15469
imp 15470 89
imp 15471 89
all 15472
imp 15473 89
imp 12544 15474
imp 15475 89
imp 12540 15476
imp 15477 89
imp 15478 4537
imp 15465 15479
imp 15451 15480
imp 15433 15481
imp 12544 15482
all 15483
all 15484
= 319 7870
imp 15486 89
all 15487
imp 15488 89
+ 6043 142
s 15490
= 8602 15491
imp 15492 89
all 15493
imp 15494 89
= 7777 0
imp 15496 1069
= 7 8242
imp 15498 89
all 15499
imp 15500 89
* 7870 127
+ 15502 1
= 15503 6043
imp 15504 89
imp 15501 15505
imp 15506 89
imp 15507 89
all 15508
imp 15509 89
imp 15489 15510
imp 15511 89
imp 15497 15512
imp 15513 89
imp 15496 996
* 7870 17
+ 15516 1
= 15517 142
imp 15518 89
imp 15501 15519
imp 15520 89
imp 15521 89
all 15522
imp 15523 89
imp 15489 15524
imp 15525 89
imp 15515 15526
imp 15527 89
imp 15496 206
* 7870 5
+ 15530 1
= 15531 6786
imp 15532 89
imp 15501 15533
imp 15534 89
imp 15535 89
all 15536
imp 15537 89
imp 15489 15538
imp 15539 89
imp 15529 15540
imp 15541 89
imp 15542 4537
imp 15528 15543
imp 15514 15544
imp 15495 15545
imp 15489 15546
all 15547
all 15548
all 15549
= 319 8242
imp 15551 89
all 15552
imp 15553 89
= 8784 4481
imp 15555 89
all 15556
imp 15557 89
= 7870 0
imp 15559 1069
= 7 8430
imp 15561 89
all 15562
imp 15563 89
* 8242 127
+ 15565 1
= 15566 282
imp 15567 89
imp 15564 15568
imp 15569 89
imp 15570 89
all 15571
imp 15572 89
imp 15554 15573
imp 15574 89
imp 15560 15575
imp 15576 89
imp 15559 996
* 8242 17
+ 15579 1
= 15580 142
imp 15581 89
imp 15564 15582
imp 15583 89
imp 15584 89
all 15585
imp 15586 89
imp 15554 15587
imp 15588 89
imp 15578 15589
imp 15590 89
imp 15559 206
* 8242 5
+ 15593 1
= 15594 7777
imp 15595 89
imp 15564 15596
imp 15597 89
imp 15598 89
all 15599
imp 15600 89
imp 15554 15601
imp 15602 89
imp 15592 15603
imp 15604 89
imp 15605 4537
imp 15591 15606
imp 15577 15607
imp 15558 15608
imp 15554 15609
all 15610
all 15611
all 15612
all 15613
= 319 8430
imp 15615 89
all 15616
imp 15617 89
= 8242 0
imp 15619 1069
= 7 8610
imp 15621 89
all 15622
imp 15623 89
* 8430 127
+ 15625 1
= 15626 282
imp 15627 89
imp 15624 15628
imp 15629 89
imp 15630 89
all 15631
imp 15632 89
imp 15618 15633
imp 15634 89
imp 15620 15635
imp 15636 89
imp 15619 996
* 8430 17
+ 15639 1
= 15640 142
imp 15641 89
imp 15624 15642
imp 15643 89
imp 15644 89
all 15645
imp 15646 89
imp 15618 15647
imp 15648 89
imp 15638 15649
imp 15650 89
imp 15619 206
* 8430 5
+ 15653 1
= 15654 599
imp 15655 89
imp 15624 15656
imp 15657 89
imp 15658 89
all 15659
imp 15660 89
imp 15618 15661
imp 15662 89
imp 15652 15663
imp 15664 89
imp 15665 4537
imp 15651 15666
imp 15637 15667
imp 4485 15668
imp 15618 15669
all 15670
all 15671
all 15672
all 15673
all 15674
spec 4548 3027 5655
spec 15675 3035 15676
spec 15614 2647 15677
spec 15550 1471 15678
spec 15485 142 15679
spec 15427 127 15680
spec 15370 599 15681
mp 11829 15682 15280
mp 15328 15683 5655
mp 15322 15684 5655
mp 15309 15685 5655
mp 13871 15686 5655
mp 14067 15295 15687
mp 13703 15688 5655
mp 14163 15689 5655
mp 14121 15690 5655
mp 13623 15691 5655
mp 14071 14116 15692
mp 14067 15693 15687
mp 14033 14063 15694
= 14060 13598
= 14024 1
imp 15697 14043
spec 125 14060 5655
spec 15698 13598 15699
+ 12902 777
= 14024 15701
+ 17 142
imp 8606 8168
imp 996 8168
imp 6047 8626
all 15706
all 15707
imp 15708 8326
imp 15709 89
imp 15710 89
imp 262 15711
imp 15712 89
imp 15713 89
all 15714
imp 15715 89
imp 15716 89
all 15717
imp 15718 89
imp 15719 3377
imp 15720 89
imp 15721 89
all 15722
imp 15723 89
imp 15724 11498
imp 15725 89
imp 15726 89
imp 15705 15727
imp 15728 89
imp 15729 89
imp 15704 15730
imp 15731 89
imp 15732 89
all 15733
imp 15734 89
imp 8601 15735
imp 8675 8166
imp 15737 89
imp 15736 15738
imp 15739 89
imp 15740 89
imp 11224 15741
imp 15742 89
imp 15743 89
all 15744
imp 15745 89
imp 8788 8309
imp 6790 8809
all 15748
all 15749
imp 15750 11213
imp 15751 89
imp 15752 89
imp 262 15753
imp 15754 89
imp 15755 89
all 15756
imp 15757 89
imp 15758 89
all 15759
imp 15760 89
imp 15761 3377
imp 15762 89
imp 15763 89
all 15764
imp 15765 89
imp 15766 11723
imp 15767 89
imp 15768 89
imp 13705 15769
imp 15770 89
imp 15771 89
imp 15747 15772
imp 15773 89
imp 15774 89
all 15775
imp 15776 89
imp 8783 15777
imp 8858 8168
imp 15779 89
imp 15778 15780
imp 15781 89
imp 15782 89
imp 11265 15783
imp 15784 89
imp 15785 89
all 15786
imp 15787 89
imp 5244 13809
imp 15789 89
imp 15790 89
all 15791
imp 15792 89
+ 1 282
= 1524 15794
imp 15793 15795
imp 15788 15796
imp 11474 12017
imp 15798 89
imp 15799 89
all 15800
imp 15801 89
imp 5127 13843
imp 15803 89
imp 15804 89
all 15805
imp 15806 89
+ 1 599
= 5 15808
imp 15807 15809
imp 15802 15810
all 15811
= 13877 3064
imp 15813 89
imp 13875 15814
imp 15815 89
imp 15816 89
all 15817
imp 15818 89
imp 12029 15819
imp 15820 89
imp 12025 15821
imp 15822 89
imp 11699 12275
imp 15824 89
imp 15825 89
all 15826
imp 15827 89
imp 15828 13936
all 15829
all 15830
imp 15823 15831
imp 8601 15832
spec 14012 2647 14013
spec 15833 142 15834
mp 8421 15835 5655
mp 15322 15836 5655
spec 15812 810 15837
spec 15797 17 15838
mp 15746 15839 5655
mp 14163 15840 5655
refl 810
law 15842
subst 6104 810 15703 15841 15843
+ 127 282
+ 15845 1
+ 15846 777
= 14024 15847
imp 8606 8166
imp 5889 8626
all 15850
all 15851
imp 15852 8185
imp 15853 89
imp 15854 89
imp 262 15855
imp 15856 89
imp 15857 89
all 15858
imp 15859 89
imp 15860 89
all 15861
imp 15862 89
imp 15863 3377
imp 15864 89
imp 15865 89
all 15866
imp 15867 89
imp 15868 11498
imp 15869 89
imp 15870 89
imp 14380 15871
imp 15872 89
imp 15873 89
imp 15849 15874
imp 15875 89
imp 15876 89
all 15877
imp 15878 89
imp 8601 15879
imp 8675 6883
imp 15881 89
imp 15880 15882
imp 15883 89
imp 15884 89
imp 9958 15885
imp 15886 89
imp 15887 89
all 15888
imp 15889 89
imp 8788 8168
imp 6047 8809
all 15892
all 15893
imp 15894 8326
imp 15895 89
imp 15896 89
imp 262 15897
imp 15898 89
imp 15899 89
all 15900
imp 15901 89
imp 15902 89
all 15903
imp 15904 89
imp 15905 3377
imp 15906 89
imp 15907 89
all 15908
imp 15909 89
imp 15910 11723
imp 15911 89
imp 15912 89
imp 15705 15913
imp 15914 89
imp 15915 89
imp 15891 15916
imp 15917 89
imp 15918 89
all 15919
imp 15920 89
imp 8783 15921
imp 8858 8166
imp 15923 89
imp 15922 15924
imp 15925 89
imp 15926 89
imp 11224 15927
imp 15928 89
imp 15929 89
all 15930
imp 15931 89
imp 3612 13809
imp 15933 89
imp 15934 89
all 15935
imp 15936 89
+ 1 142
= 810 15938
imp 15937 15939
imp 15932 15940
imp 11265 12017
imp 15942 89
imp 15943 89
all 15944
imp 15945 89
imp 5244 13843
imp 15947 89
imp 15948 89
all 15949
imp 15950 89
= 5 15794
imp 15951 15952
imp 15946 15953
all 15954
= 13877 3035
imp 15956 89
imp 13875 15957
imp 15958 89
imp 15959 89
all 15960
imp 15961 89
imp 12029 15962
imp 15963 89
imp 12025 15964
imp 15965 89
imp 11474 12275
imp 15967 89
imp 15968 89
all 15969
imp 15970 89
imp 15971 13936
all 15972
all 15973
imp 15966 15974
imp 8601 15975
spec 14012 1471 14013
spec 15976 127 15977
mp 8421 15978 5655
mp 15309 15979 5655
spec 15955 777 15980
spec 15941 5 15981
mp 15890 15982 5655
mp 14121 15983 5655
refl 777
law 15985
subst 5136 777 8059 15984 15986
+ 15845 15703
+ 15988 1
= 14024 15989
imp 8239 6577
imp 8501 6577
imp 3201 8258
all 15993
all 15994
imp 15995 9464
imp 15996 89
imp 15997 89
imp 262 15998
imp 15999 89
imp 16000 89
all 16001
imp 16002 89
imp 16003 89
all 16004
imp 16005 89
= 9348 6220
imp 16007 89
all 16008
imp 16009 89
imp 16010 89
imp 11413 16011
imp 16012 89
imp 16013 89
imp 16006 16014
imp 16015 89
imp 16016 89
all 16017
imp 16018 89
imp 11395 16019
imp 8281 16020
imp 16021 89
imp 15992 16022
imp 16023 89
imp 16024 89
imp 15991 16025
imp 16026 89
= 8422 3027
imp 16028 89
all 16029
imp 16030 89
imp 12024 6577
= 15033 3027
imp 16033 89
imp 13875 16034
imp 16035 89
imp 16036 89
all 16037
imp 16038 89
imp 12029 16039
imp 16040 89
imp 16032 16041
imp 16042 89
imp 8426 6725
imp 8681 6725
imp 3068 8446
all 16046
all 16047
imp 16048 11080
imp 16049 89
imp 16050 89
imp 262 16051
imp 16052 89
imp 16053 89
all 16054
imp 16055 89
imp 16056 89
all 16057
imp 16058 89
= 11636 6952
imp 16060 89
all 16061
imp 16062 89
imp 16063 89
imp 11635 16064
imp 16065 89
imp 16066 89
imp 16059 16067
imp 16068 89
imp 16069 89
all 16070
imp 16071 89
imp 11617 16072
imp 8472 16073
imp 16074 89
imp 16045 16075
imp 16076 89
imp 16077 89
imp 16044 16078
imp 16079 89
= 777 4175
imp 14240 16081
imp 16080 16082
imp 16043 16083
imp 16031 16084
imp 8472 16085
= 8602 5885
imp 16087 89
all 16088
imp 16089 89
imp 12282 6725
* 6786 810
+ 16092 1
= 16093 5885
imp 16094 89
imp 13945 16095
imp 16096 89
imp 16097 89
all 16098
imp 16099 89
imp 12287 16100
imp 16101 89
imp 16091 16102
imp 16103 89
imp 8864 996
= 11848 7778
imp 16106 89
all 16107
imp 16108 89
imp 16109 89
imp 11847 16110
imp 16111 89
imp 16112 89
imp 8739 16113
imp 16114 89
imp 16115 89
all 16116
imp 16117 89
imp 11829 16118
imp 8652 16119
imp 16120 89
imp 16105 16121
imp 16122 89
imp 16123 89
imp 8724 16124
imp 16125 89
imp 14364 4176
imp 16126 16127
imp 16104 16128
imp 16090 16129
imp 8652 16130
all 16131
= 8784 6043
imp 16133 89
all 16134
imp 16135 89
= 15440 6043
imp 16137 89
imp 15438 16138
imp 16139 89
imp 16140 89
all 16141
imp 16142 89
imp 12544 16143
imp 16144 89
imp 15434 16145
imp 16146 89
imp 12024 996
= 12048 7871
imp 16149 89
all 16150
imp 16151 89
imp 16152 89
imp 12047 16153
imp 16154 89
imp 16155 89
imp 8921 16156
imp 16157 89
imp 16158 89
all 16159
imp 16160 89
imp 12029 16161
imp 8835 16162
imp 16163 89
imp 16148 16164
imp 16165 89
imp 16166 89
imp 8907 16167
imp 16168 89
= 649 7871
imp 16170 89
all 16171
imp 16172 89
imp 16173 89
imp 451 16174
imp 16175 89
imp 16176 89
imp 12301 16177
imp 16178 89
imp 16179 89
all 16180
imp 16181 89
imp 580 16182
imp 8835 16183
imp 16184 89
imp 4401 16185
imp 16186 89
imp 16187 89
imp 12281 16188
imp 16189 89
imp 16190 4176
imp 16169 16191
imp 16147 16192
imp 16136 16193
imp 8835 16194
all 16195
all 16196
= 8965 142
imp 16198 89
all 16199
imp 16200 89
= 15503 142
imp 16202 89
imp 15501 16203
imp 16204 89
imp 16205 89
all 16206
imp 16207 89
imp 15489 16208
imp 16209 89
imp 15497 16210
imp 16211 89
= 1495 8243
imp 16213 89
all 16214
imp 16215 89
imp 16216 89
imp 4576 16217
imp 16218 89
imp 16219 89
imp 9090 16220
imp 16221 89
imp 16222 89
all 16223
imp 16224 89
imp 447 16225
imp 9010 16226
imp 16227 89
imp 1389 16228
imp 16229 89
imp 16230 89
imp 9076 16231
imp 16232 89
= 649 8243
imp 16234 89
all 16235
imp 16236 89
imp 16237 89
imp 451 16238
imp 16239 89
imp 16240 89
imp 12558 16241
imp 16242 89
imp 16243 89
all 16244
imp 16245 89
imp 580 16246
imp 9010 16247
imp 16248 89
imp 4401 16249
imp 16250 89
imp 16251 89
imp 12538 16252
imp 16253 89
imp 16254 4176
imp 16233 16255
imp 16212 16256
imp 16201 16257
imp 9010 16258
all 16259
all 16260
all 16261
spec 5032 3027 5655
spec 16262 3035 16263
spec 16197 599 16264
spec 16132 606 16265
spec 16086 1 16266
mp 8281 16267 15189
mp 15250 16268 5655
mp 13871 16269 5655
mp 16027 16270 5655
mp 13623 16271 5655
refl 606
law 16273
subst 5775 606 4175 16272 16274
+ 127 142
+ 17 16276
+ 5 16277
+ 1 16278
+ 51 16279
+ 15703 8059
+ 16281 4175
+ 5 51
+ 15988 16283
= 1 16284
= 16284 1
+ 16278 319
+ 142 282
+ 127 16288
+ 17 16289
+ 51 5
+ 16290 16291
= 16292 1
+ 1 16277
+ 51 16294
+ 5 16295
+ 5 16289
+ 51 16297
+ 17 16298
= 16299 1
+ 5 16294
+ 51 16301
+ 17 16297
+ 51 16303
= 16304 319
+ 5 128
= 8112 16306
all 16307
spec 34 5 5655
spec 16308 1 16309
spec 32 16277 16310
refl 16302
law 16312
subst 16305 16301 16279 16311 16313
+ 17 319
+ 51 25
= 16315 16316
spec 16308 51 16309
spec 16317 16294 16318
subst 16300 16302 16280 16314 16319
+ 16277 319
+ 5 16321
+ 16289 16291
+ 17 16323
= 16324 25
= 16323 1
+ 1 16276
+ 51 16327
+ 17 16328
+ 5 16288
+ 51 16330
+ 127 16331
= 16332 1
+ 17 16327
+ 51 16334
+ 127 16330
+ 51 16336
= 16337 319
+ 142 8
+ 5 143
= 16339 16340
all 16341
spec 34 17 5655
spec 16342 1 16343
spec 16307 16276 16344
refl 16335
law 16346
subst 16338 16334 16294 16345 16347
+ 127 319
+ 51 128
= 16349 16350
spec 16342 51 16343
spec 16351 16327 16352
subst 16333 16335 16295 16348 16353
+ 16276 319
+ 17 16355
+ 16288 16291
+ 127 16357
= 16358 128
= 16357 1
+ 51 15938
+ 127 16361
+ 5 282
+ 51 16363
+ 142 16364
= 16365 1
+ 127 15938
+ 51 16367
+ 142 16363
+ 51 16369
= 16370 319
+ 282 8
+ 5 1978
= 16372 16373
all 16374
spec 34 127 5655
spec 16375 1 16376
spec 16341 142 16377
refl 16368
law 16379
subst 16371 16367 16327 16378 16380
+ 142 319
+ 51 143
= 16382 16383
spec 16375 51 16376
spec 16384 15938 16385
subst 16366 16368 16328 16381 16386
+ 127 16382
+ 282 16291
+ 142 16389
= 16390 143
= 16389 1
+ 51 562
= 16393 319
= 1978 15794
spec 15 142 5655
spec 16395 1 16396
refl 16383
law 16398
subst 16394 143 15938 16397 16399
+ 282 319
+ 51 1978
= 16401 16402
+ 599 8
+ 5 2053
= 16404 16405
all 16406
spec 34 142 5655
spec 16407 51 16408
spec 16403 1 16409
subst 16392 16383 16361 16400 16410
refl 16388
law 16412
subst 16391 16382 16361 16411 16413
+ 16288 1
+ 142 1978
= 16415 16416
+ 562 1
= 16418 16372
all 16419
spec 23 127 5655
spec 16420 142 16421
spec 16417 319 16422
subst 16360 16388 16362 16414 16423
subst 16360 16362 16328 16387 16424
refl 16356
law 16426
subst 16359 16355 16328 16425 16427
+ 16289 1
+ 127 16415
= 16429 16430
+ 142 5
+ 16432 1
= 16433 16339
all 16434
spec 23 17 5655
spec 16435 16276 16436
spec 16431 319 16437
subst 16326 16356 16329 16428 16438
subst 16326 16329 16295 16354 16439
refl 16322
law 16441
subst 16325 16321 16295 16440 16442
+ 16290 1
+ 17 16429
= 16444 16445
spec 8114 16277 8115
spec 16446 319 16447
subst 16293 16322 16296 16443 16448
subst 16293 16296 16280 16320 16449
+ 16278 4175
+ 16290 16283
= 16452 16444
spec 15 1 5655
spec 14 51 16454
refl 16451
law 16456
subst 16453 4175 319 16455 16457
+ 1 16283
= 16284 16459
= 15988 1
+ 5 16276
+ 17 16462
+ 127 25
= 16464 12928
spec 16342 5 16343
spec 16465 16276 16466
+ 142 8059
+ 17 16468
+ 282 15703
+ 127 16470
= 16471 128
= 16470 1
+ 5 8022
+ 17 4480
= 16475 25
spec 16395 127 16396
refl 16474
law 16478
subst 16476 8022 16276 16477 16479
+ 282 25
+ 17 1978
= 16481 16482
spec 16407 5 16408
spec 16483 127 16484
subst 16473 16474 16462 16480 16485
refl 16469
law 16487
subst 16472 16468 16462 16486 16488
+ 127 1978
= 15846 16490
spec 16435 142 16436
spec 16491 8059 16492
subst 16461 16469 16463 16489 16493
subst 16461 16463 16278 16467 16494
refl 16282
law 16496
subst 16460 16281 16278 16495 16497
subst 16286 16451 16287 16458 16498
subst 16286 16287 16280 16450 16499
subst 16285 16282 16280 16500 16497
+ 1 8069
+ 51 16276
+ 16502 16503
+ 5 8071
+ 51 16288
+ 16505 16506
= 16507 1
+ 51 16278
+ 1 16509
+ 5 319
+ 51 8
= 16511 16512
spec 34 1 5655
spec 33 51 16514
spec 16513 16278 16515
+ 8069 16503
+ 1 16517
+ 8071 16506
+ 5 16519
= 16520 8
= 16519 1
+ 51 16277
+ 5 16523
spec 16317 16277 16318
+ 17 16503
+ 5 16526
+ 127 16506
+ 17 16528
= 16529 25
spec 16351 16276 16352
refl 16527
law 16532
subst 16530 16526 16523 16531 16533
spec 12929 16503 12930
subst 16522 16527 16524 16534 16535
subst 16522 16524 16509 16525 16536
refl 16518
law 16538
subst 16521 16517 16509 16537 16539
+ 16505 1
+ 5 12927
= 16541 16542
spec 23 1 5655
spec 22 8069 16544
spec 16543 16503 16545
subst 16508 16518 16510 16540 16546
subst 16508 16510 16280 16516 16547
+ 16502 14059
+ 16505 4481
= 16550 16541
= 4481 1
+ 16276 51
+ 16288 51
= 16554 1
+ 51 142
+ 127 16556
spec 16384 142 16385
+ 142 51
+ 127 16559
+ 282 51
+ 142 16561
= 16562 143
spec 16395 51 16396
refl 16560
law 16565
subst 16563 16559 16556 16564 16566
spec 16417 51 16422
subst 16555 16560 16557 16567 16568
subst 16555 16557 16503 16558 16569
s 16276
= 1 16554
+ 16276 0
s 16573
+ 16288 0
s 16575
= 16576 208
add0 16276
law 16578
refl 16574
law 16580
subst 16577 16573 16276 16579 16581
addS 16276 0
law 16583
subst 16555 16574 16571 16582 16584
refl 16553
law 16586
subst 16572 16553 16571 16585 16587
= 4481 208
refl 14059
law 16590
subst 16589 8022 16276 16477 16591
subst 16552 16571 16553 16588 16592
subst 16552 16553 16503 16570 16593
refl 16549
law 16595
subst 16551 14059 16503 16594 16596
+ 1 4481
= 14024 16598
= 5357 1
+ 8069 1
+ 8071 5
= 16602 1
+ 5 42
spec 32 17 16310
+ 17 150
= 16606 25
spec 8097 1 8098
refl 31
law 16609
subst 16607 25 42 16608 16610
spec 12929 1 12930
subst 16603 31 16604 16611 16612
subst 16603 16604 16502 16605 16613
= 5357 13
refl 19
law 16616
subst 16615 18 8069 8099 16617
subst 16600 16601 16502 16614 16618
refl 14060
law 16620
subst 16599 19 16502 16619 16621
subst 15697 16549 16504 16597 16622
subst 15697 16504 16280 16548 16623
subst 15697 16280 16282 16501 16624
subst 15990 4175 606 16275 16625
subst 15848 8059 777 15987 16626
subst 15702 15703 810 15844 16627
mp 15696 15700 16628
mp 14029 15695 16629
mp 13662 14023 16630
mp 13656 5655 16631
intro 16632
gen 16633
mp 13625 13651 16634
intro 16635
dne 16636
mp 13602 5655 16637
intro 16638
gen 16639
mp 13596 13597 16640
intro 16641
dne 16642
mp 13569 5655 16643
intro 16644
gen 16645
mp 13554 13564 16646
intro 16647
dne 16648
mp 13527 5655 16649
intro 16650
gen 16651
mp 13521 13522 16652
intro 16653
dne 16654
mp 13501 5655 16655
intro 16656
gen 16657
mp 13480 13496 16658
intro 16659
dne 16660
intro 16661
= 6749 5
imp 16663 89
all 16664
imp 16665 89
imp 16666 89
imp 16667 6748
spec 1058 777 5655
spec 16668 1524 16669
mp 13461 16670 5655
mp 13465 16662 16671
mp 13456 5655 16672
intro 16673
= 8 13497
imp 16675 89
all 16676
imp 16677 89
= 599 1
= 42 0
imp 2957 13442
imp 16681 89
imp 16682 89
all 16683
imp 16684 89
imp 7775 1069
imp 1563 7793
all 16687
all 16688
imp 16689 1582
imp 16690 89
imp 16691 89
imp 262 16692
imp 16693 89
imp 16694 89
all 16695
imp 16696 89
imp 16697 89
all 16698
imp 16699 89
imp 16700 3377
imp 16701 89
imp 16702 89
all 16703
imp 16704 89
imp 2820 7822
imp 7816 16706
imp 16707 89
imp 16705 16708
imp 16709 89
imp 16710 89
imp 3364 16711
imp 16712 89
imp 16713 89
imp 16686 16714
imp 16715 89
imp 16716 89
all 16717
imp 16718 89
imp 7770 16719
imp 7838 996
imp 16721 89
imp 16720 16722
imp 16723 89
imp 16724 89
imp 2957 16725
imp 16726 89
imp 16727 89
all 16728
imp 16729 89
imp 16730 206
spec 5088 1524 5655
spec 16731 1 16732
imp 7775 1388
imp 1926 7793
all 16735
all 16736
imp 16737 1946
imp 16738 89
imp 16739 89
imp 262 16740
imp 16741 89
imp 16742 89
all 16743
imp 16744 89
imp 16745 89
all 16746
imp 16747 89
imp 16748 3377
imp 16749 89
imp 16750 89
all 16751
imp 16752 89
imp 16753 16708
imp 16754 89
imp 16755 89
imp 3524 16756
imp 16757 89
imp 16758 89
imp 16734 16759
imp 16760 89
imp 16761 89
all 16762
imp 16763 89
imp 7770 16764
imp 7838 1069
imp 16766 89
imp 16765 16767
imp 16768 89
imp 16769 89
imp 1660 16770
imp 16771 89
imp 16772 89
all 16773
imp 16774 89
imp 8166 928
= 7 2647
imp 16777 89
all 16778
imp 16779 89
* 1471 0
+ 16781 1
= 16782 810
imp 16783 89
imp 16780 16784
imp 16785 89
imp 16786 89
all 16787
imp 16788 89
imp 9131 16789
imp 16790 89
imp 16776 16791
imp 16792 89
imp 8166 996
* 1471 17
+ 16795 1
= 16796 810
imp 16797 89
imp 16780 16798
imp 16799 89
imp 16800 89
all 16801
imp 16802 89
imp 9131 16803
imp 16804 89
imp 16794 16805
imp 16806 89
imp 8168 1069
* 2647 127
+ 16809 1
= 16810 1524
imp 16811 89
imp 10912 16812
imp 16813 89
imp 16814 89
all 16815
imp 16816 89
imp 9903 16817
imp 16818 89
imp 16808 16819
imp 16820 89
= 13467 1524
imp 16822 89
imp 10912 16823
imp 16824 89
imp 16825 89
all 16826
imp 16827 89
imp 9903 16828
imp 16829 89
imp 13466 16830
imp 16831 89
imp 16832 2429
imp 16821 16833
imp 8309 996
+ 10639 1
= 16836 1471
imp 16837 89
imp 13506 16838
imp 16839 89
imp 16840 89
all 16841
imp 16842 89
imp 11064 16843
imp 16844 89
imp 16835 16845
imp 16846 89
= 13508 1471
imp 16848 89
imp 13506 16849
imp 16850 89
imp 16851 89
all 16852
imp 16853 89
imp 11064 16854
imp 16855 89
imp 13502 16856
imp 16857 89
imp 16858 119
imp 16847 16859
all 16860
= 2384 2647
imp 16862 89
imp 2383 16863
imp 16864 89
imp 16865 89
all 16866
imp 16867 89
imp 580 16868
imp 16869 89
imp 1070 16870
imp 16871 89
= 4402 2647
imp 16873 89
imp 2383 16874
imp 16875 89
imp 16876 89
all 16877
imp 16878 89
imp 580 16879
imp 16880 89
imp 4401 16881
imp 16882 89
imp 16883 119
imp 16872 16884
all 16885
all 16886
spec 4706 777 5655
spec 16887 1524 16888
spec 16861 5 16889
spec 16834 0 16890
mp 16807 16891 5655
* 1524 0
+ 16893 777
= 16894 777
imp 16895 89
imp 13460 16896
imp 16897 89
imp 8168 928
* 2647 0
+ 16900 1
= 16901 1524
imp 16902 89
imp 10912 16903
imp 16904 89
imp 16905 89
all 16906
imp 16907 89
imp 9903 16908
imp 16909 89
imp 16899 16910
imp 16911 89
imp 16786 16912
imp 16825 16847
all 16914
= 2190 1471
imp 16916 89
imp 510 16917
imp 16918 89
imp 16919 16872
all 16920
all 16921
spec 2399 777 5655
spec 16922 1524 16923
spec 16915 0 16924
spec 16913 777 16925
mp 13460 5655 5655
+ 16781 810
= 16928 1
+ 0 777
spec 3 777 5655
= 16928 12902
mul0 1524
law 16933
refl 16894
law 16935
subst 16932 16893 0 16934 16936
subst 16929 16930 777 16931 16937
mp 16895 16927 16938
intro 16939
mp 16898 16926 16940
mp 16793 16892 16941
subst 16775 5 0 16942 5655
mp 16685 16733 16943
subst 1373 1 0 16944 7299
= 2 0
subst 1381 5 0 16942 7496
add0 0
law 16948
subst 16946 0 5 16947 16949
subst 16680 0 1 16945 16950
imp 6950 6577
imp 3201 6967
all 16953
all 16954
imp 16955 9464
imp 16956 89
imp 16957 89
imp 262 16958
imp 16959 89
imp 16960 89
all 16961
imp 16962 89
imp 16963 89
all 16964
imp 16965 89
imp 16966 3377
imp 16967 89
imp 16968 89
all 16969
imp 16970 89
imp 16971 13427
imp 16972 89
imp 16973 89
imp 11476 16974
imp 16975 89
imp 16976 89
imp 16952 16977
imp 16978 89
imp 16979 89
all 16980
imp 16981 89
imp 6945 16982
imp 7012 4486
imp 16984 89
imp 16983 16985
imp 16986 89
imp 16987 89
imp 11347 16988
imp 16989 89
imp 16990 89
all 16991
imp 16992 89
imp 11091 3377
imp 16994 89
imp 16995 89
all 16996
imp 16997 89
imp 16998 16708
imp 16999 89
imp 17000 89
imp 11701 17001
imp 17002 89
imp 17003 89
imp 11059 17004
imp 17005 89
imp 17006 89
all 17007
imp 17008 89
imp 7770 17009
imp 7838 6577
imp 17011 89
imp 17010 17012
imp 17013 89
imp 17014 89
imp 11586 17015
imp 17016 89
imp 17017 89
all 17018
imp 17019 89
imp 1593 16725
imp 17021 89
imp 17022 89
all 17023
imp 17024 89
= 599 42
imp 17025 17026
imp 17020 17027
imp 9512 3377
imp 17029 89
imp 17030 89
all 17031
imp 17032 89
imp 2820 7919
imp 7912 17034
imp 17035 89
imp 17033 17036
imp 17037 89
imp 17038 89
imp 3524 17039
imp 17040 89
imp 17041 89
imp 9497 17042
imp 17043 89
imp 17044 89
all 17045
imp 17046 89
imp 7860 17047
imp 17048 9534
imp 17049 89
imp 17050 89
imp 11798 17051
imp 17052 89
imp 17053 89
all 17054
imp 17055 89
imp 8141 3377
imp 17057 89
imp 17058 89
all 17059
imp 17060 89
imp 17061 17036
imp 17062 89
imp 17063 89
imp 3364 17064
imp 17065 89
imp 17066 89
imp 8127 17067
imp 17068 89
imp 17069 89
all 17070
imp 17071 89
imp 7860 17072
imp 17073 8163
imp 17074 89
imp 17075 89
imp 3515 17076
imp 17077 89
imp 17078 89
all 17079
imp 17080 89
imp 17081 4104
imp 17056 17082
all 17083
imp 9958 11153
imp 17085 89
imp 17086 89
all 17087
imp 17088 89
imp 13552 4393
imp 17089 17090
all 17091
all 17092
imp 16832 17093
imp 6945 17094
= 13508 17
imp 17096 89
imp 13506 17097
imp 17098 89
imp 17099 89
all 17100
imp 17101 89
imp 11064 17102
imp 17103 89
imp 13502 17104
imp 17105 89
imp 8460 3377
imp 17107 89
imp 17108 89
all 17109
imp 17110 89
imp 17111 11274
imp 17112 89
imp 17113 89
imp 3524 17114
imp 17115 89
imp 17116 89
imp 8427 17117
imp 17118 89
imp 17119 89
all 17120
imp 17121 89
imp 8421 17122
imp 17123 8497
imp 17124 89
imp 17125 89
imp 3515 17126
imp 17127 89
imp 17128 89
all 17129
imp 17130 89
imp 13594 4393
imp 17131 17132
all 17133
all 17134
imp 17106 17135
imp 7770 17136
all 17137
spec 4431 1524 5655
spec 17138 777 17139
spec 17095 5 17140
mp 6213 17141 5655
mp 16807 17142 5655
spec 17084 282 17143
spec 17028 1 17144
mp 16993 17145 5655
mp 13447 17146 5655
subst 16679 13 0 16951 17147
subst 2913 282 0 17148 9965
spec 112 13415 5655
subst 16678 0 282 17149 17150
mp 13456 5655 17151
intro 17152
mp 13461 16674 17153
intro 17154
dne 17155
mp 13456 5655 17156
intro 17157
gen 17158
mp 13449 13451 17159
intro 17160
dne 17161
mp 13419 5655 17162
intro 17163
gen 17164
mp 13398 13414 17165
intro 17166
dne 17167
intro 17168
intro 17169
intro 17170
intro 17171
intro 17172
gen 17173
gen 17174
gen 17175
gen 17176
gen 17177
gen 17178
intro 17179
imp 6950 2638
imp 1475 6967
all 17182
all 17183
imp 17184 5181
imp 17185 89
imp 17186 89
imp 262 17187
imp 17188 89
imp 17189 89
all 17190
imp 17191 89
imp 17192 89
all 17193
imp 17194 89
imp 17195 3377
imp 17196 89
imp 17197 89
all 17198
imp 17199 89
imp 17200 13427
imp 17201 89
imp 17202 89
imp 5149 17203
imp 17204 89
imp 17205 89
imp 17181 17206
imp 17207 89
imp 17208 89
all 17209
imp 17210 89
imp 6945 17211
imp 7012 2059
imp 17213 89
imp 17212 17214
imp 17215 89
imp 17216 89
imp 5127 17217
imp 17218 89
imp 17219 89
all 17220
imp 17221 89
imp 6950 2059
imp 1528 6967
all 17224
all 17225
imp 17226 3601
imp 17227 89
imp 17228 89
imp 262 17229
imp 17230 89
imp 17231 89
all 17232
imp 17233 89
imp 17234 89
all 17235
imp 17236 89
imp 17237 3377
imp 17238 89
imp 17239 89
all 17240
imp 17241 89
imp 17242 13427
imp 17243 89
imp 17244 89
imp 3621 17245
imp 17246 89
imp 17247 89
imp 17223 17248
imp 17249 89
imp 17250 89
all 17251
imp 17252 89
imp 6945 17253
imp 7012 1388
imp 17255 89
imp 17254 17256
imp 17257 89
imp 17258 89
imp 5244 17259
imp 17260 89
imp 17261 89
all 17262
imp 17263 89
imp 6950 1388
imp 1926 6967
all 17266
all 17267
imp 17268 1946
imp 17269 89
imp 17270 89
imp 262 17271
imp 17272 89
imp 17273 89
all 17274
imp 17275 89
imp 17276 89
all 17277
imp 17278 89
imp 17279 3377
imp 17280 89
imp 17281 89
all 17282
imp 17283 89
imp 17284 13427
imp 17285 89
imp 17286 89
imp 3524 17287
imp 17288 89
imp 17289 89
imp 17265 17290
imp 17291 89
imp 17292 89
all 17293
imp 17294 89
imp 6945 17295
imp 7012 1069
imp 17297 89
imp 17296 17298
imp 17299 89
imp 17300 89
imp 3612 17301
imp 17302 89
imp 17303 89
all 17304
imp 17305 89
= 4842 2648
imp 17307 89
all 17308
imp 17309 89
imp 17310 89
imp 4841 17311
imp 17312 89
imp 17313 89
imp 6902 17314
imp 17315 89
imp 17316 89
all 17317
imp 17318 89
imp 4479 17319
imp 6155 17320
imp 17321 89
imp 4519 17322
imp 17323 89
imp 17324 89
imp 6882 17325
imp 17326 89
imp 17327 5361
imp 17306 17328
imp 17264 17329
imp 17222 17330
imp 5093 17331
all 17332
all 17333
all 17334
all 17335
all 17336
all 17337
imp 2383 17338
spec 17339 1 5655
imp 136 201
imp 827 17341
spec 13368 5 13369
spec 17342 17 17343
mp 466 17344 5655
= 752 6
imp 17346 89
all 17347
imp 17348 89
imp 17349 136
spec 355 5 5655
spec 17350 17 17351
mp 673 17352 5655
mp 462 17345 17353
mp 510 17340 17354
intro 17355
gen 17356
mp 13346 17180 17357
intro 17358
gen 17359
intro 17360
gen 17361
mp 13355 13379 17362
mp 13174 13352 17363
intro 17364
gen 17365
mp 5375 13010 17366
intro 17367
imp 5049 1069
imp 3375 5052
imp 17370 89
imp 17371 89
all 17372
imp 17373 89
imp 5058 1711
imp 1063 17375
imp 17376 89
imp 17374 17377
imp 17378 89
imp 17379 89
imp 17369 17380
imp 17381 89
imp 17382 89
imp 3363 17383
imp 17384 89
imp 17385 89
all 17386
imp 17387 89
imp 2614 17388
imp 17389 3400
imp 17390 89
imp 1914 5052
imp 17392 89
imp 17393 89
all 17394
imp 17395 89
imp 5058 1922
imp 1884 17397
imp 17398 89
imp 17396 17399
imp 17400 89
imp 17401 89
imp 5050 17402
imp 17403 89
imp 17404 89
imp 3433 17405
imp 17406 89
imp 17407 89
all 17408
imp 17409 89
imp 3522 17410
imp 17411 3756
imp 17412 89
imp 17413 206
spec 5080 17 5655
spec 17414 5 17415
= 649 249
imp 17417 89
all 17418
imp 17419 89
+ 254 142
= 17 17421
imp 17422 89
all 17423
imp 17424 89
imp 17425 89
imp 17420 17426
imp 17427 89
imp 17428 89
imp 1635 17429
imp 17430 89
imp 17431 89
imp 262 17432
imp 17433 89
imp 17434 89
all 17435
imp 17436 89
imp 17437 89
all 17438
imp 17439 89
imp 2957 119
imp 17440 17441
all 17442
spec 3013 0 5655
spec 17443 1 17444
spec 17442 51 17445
mp 2957 17446 5655
mp 1646 17447 5655
subst 3549 1 51 17448 5655
mp 17391 17416 17449
intro 17450
mp 3402 5655 5655
intro 17452
intro 17453
mp 5082 5655 17454
intro 17455
dne 17456
mp 3402 17451 17457
intro 17458
mp 2957 5655 5655
intro 17460
intro 17461
mp 5082 5655 17462
intro 17463
dne 17464
mp 2957 17459 17465
intro 17466
mp 5083 17467 5655
mp 996 5655 17468
intro 17469
gen 17470
mp 5085 5655 17471
intro 17472
dne 17473
intro 17474
gen 17475
gen 17476
mp 5089 17368 17477
intro 17478
mp 1419 5655 5655
intro 17480
intro 17481
mp 5077 5655 17482
intro 17483
dne 17484
mp 1418 17485 5655
mp 206 5655 17486
intro 17487
imp 1120 5052
imp 17489 89
imp 17490 89
all 17491
imp 17492 89
imp 17493 17377
imp 17494 89
imp 17495 89
imp 5050 17496
imp 17497 89
imp 17498 89
imp 1068 17499
imp 17500 89
imp 17501 89
all 17502
imp 17503 89
imp 17504 206
spec 5074 5 5655
spec 17505 1 17506
mp 5076 5655 5655
intro 17508
intro 17509
mp 5077 5655 17510
intro 17511
dne 17512
mp 1387 17513 5655
mp 5072 17507 17514
mp 206 5655 17515
intro 17516
mp 1418 17488 17517
intro 17518
dne 17519
intro 17520
gen 17521
gen 17522
mp 5081 17479 17523
intro 17524
imp 1331 89
imp 2568 89
spec 3772 1 5655
spec 3771 51 17528
spec 125 1 5655
spec 124 51 17530
spec 5044 1 5655
mp 2568 17532 5655
mp 1181 17531 17533
mp 1331 5655 17534
intro 17535
mp 17527 17529 17536
mp 5074 5655 17537
intro 17538
spec 5047 1 5655
spec 5046 51 17540
mp 1331 17541 5655
mp 5074 5655 17542
intro 17543
mp 17526 17539 17544
intro 17545
dne 17546
gen 17547
mp 5075 17525 17548
intro 17549
imp 3429 1983
imp 2158 2120
all 17552
imp 5619 2865
all 17554
all 17555
spec 2051 127 5655
spec 17556 17 17557
spec 17553 5 17558
spec 17551 1 17559
mp 1722 17560 5655
mp 1067 17561 5655
mp 996 5655 17562
intro 17563
gen 17564
mp 1724 5655 17565
intro 17566
dne 17567
intro 17568
gen 17569
intro 17570
gen 17571
gen 17572
mp 5048 17550 17573
intro 17574
spec 5042 1 5655
spec 5041 51 17576
mp 2568 17577 5655
spec 97 1 5655
mp 97 17578 17579
intro 17580
gen 17581
mp 5045 17575 17582
intro 17583
imp 367 2429
imp 136 17585
spec 229 5 5655
spec 17586 1 17587
imp 207 136
imp 1401 17589
spec 3780 5 5655
spec 17590 1 17591
mp 1739 17592 5655
mp 207 17593 5655
mp 123 17588 17594
spec 3780 1 5655
spec 3779 5 17596
mp 371 17597 5655
mp 2820 17598 5655
mp 219 17595 17599
mp 119 5655 17600
intro 17601
subst 1381 5 0 5655 7496
subst 119 0 5 17603 5655
intro 17604
= 48 17
imp 17606 89
all 17607
imp 17608 89
spec 5038 5 5655
subst 503 1 0 5655 5655
mp 17609 17610 17611
mp 996 17605 17612
subst 1373 1 5 17613 7299
mp 119 5655 17614
intro 17615
mp 207 17602 17616
intro 17617
dne 17618
mp 119 5655 17619
intro 17620
subst 1373 1 0 5655 7299
subst 2429 0 1 17622 5655
intro 17623
spec 5038 1 5655
subst 371 5 0 5655 5655
mp 5037 17625 17626
mp 206 17624 17627
mp 119 5655 17628
intro 17629
mp 2820 17621 17630
intro 17631
dne 17632
intro 17633
intro 17634
gen 17635
gen 17636
mp 5043 17584 17637
intro 17638
spec 49 1 5655
* 0 5
= 1 17641
refl 48
law 17643
subst 17642 48 5 5655 17644
subst 2429 48 0 17640 17645
mp 996 5655 17646
intro 17647
gen 17648
mp 5036 5655 17649
intro 17650
dne 17651
intro 17652
gen 17653
mp 5039 17639 17654
intro 17655
imp 580 325
imp 995 89
imp 17657 17658
imp 17659 89
imp 17660 89
all 17661
= 25 142
imp 17663 89
all 17664
imp 17665 89
imp 17666 364
imp 1963 206
imp 17668 89
imp 17667 17669
imp 17670 89
imp 17671 89
all 17672
imp 17673 89
spec 4558 5 5655
spec 17674 51 17675
= 17 16283
= 127 1
= 16291 1
+ 17 51
= 1 17680
= 25 42
spec 15 5 5655
spec 17682 51 17683
refl 16283
law 17685
subst 17681 16283 16291 17684 17686
= 16291 319
imp 4365 4945
imp 17689 89
imp 17690 89
all 17691
imp 17692 89
imp 4563 17693
imp 2101 17694
imp 17695 89
imp 2703 17696
imp 17697 89
imp 17698 89
imp 4351 17699
imp 17700 89
imp 2135 4919
imp 17702 89
imp 17703 89
all 17704
imp 17705 89
imp 447 17706
imp 2101 17707
imp 17708 89
imp 1389 17709
imp 17710 89
imp 17711 89
imp 2120 17712
imp 17713 89
imp 4486 2059
* 606 282
+ 17716 1
= 17717 599
imp 17718 89
imp 4491 17719
imp 17720 89
imp 17721 89
all 17722
imp 17723 89
imp 4479 17724
imp 17725 89
imp 17715 17726
imp 17727 89
= 4937 998
imp 17729 89
all 17730
imp 17731 89
imp 17732 89
imp 4936 17733
imp 17734 89
imp 17735 89
imp 2717 17736
imp 17737 89
imp 17738 89
all 17739
imp 17740 89
imp 4563 17741
imp 2626 17742
imp 17743 89
imp 2703 17744
imp 17745 89
imp 17746 89
imp 2702 17747
imp 17748 89
imp 2677 6348
imp 17750 89
imp 17751 89
all 17752
imp 17753 89
imp 4894 17754
imp 2626 17755
imp 17756 89
imp 2646 17757
imp 17758 89
imp 17759 89
imp 2645 17760
imp 17761 89
imp 447 577
imp 1067 206
imp 17764 89
imp 17763 17765
imp 17766 89
imp 17767 2429
imp 17762 17768
imp 17749 17769
imp 17728 17770
imp 6577 2638
= 7 810
imp 17773 89
all 17774
imp 17775 89
* 777 599
+ 17777 1
= 17778 606
imp 17779 89
imp 17776 17780
imp 17781 89
imp 17782 89
all 17783
imp 17784 89
imp 6582 17785
imp 17786 89
imp 17772 17787
imp 17788 89
= 3015 1075
imp 17790 89
all 17791
imp 17792 89
imp 17793 89
imp 6340 17794
imp 17795 89
imp 17796 89
imp 7565 17797
imp 17798 89
imp 17799 89
all 17800
imp 17801 89
imp 4894 17802
imp 4771 17803
imp 17804 89
imp 2646 17805
imp 17806 89
imp 17807 89
imp 7551 17808
imp 17809 89
imp 4962 17678
imp 4863 17811
imp 17810 17812
imp 17789 17813
all 17814
imp 6725 4486
= 7 1524
imp 17817 89
all 17818
imp 17819 89
* 810 606
+ 17821 1
= 17822 777
imp 17823 89
imp 17820 17824
imp 17825 89
imp 17826 89
all 17827
imp 17828 89
imp 6730 17829
imp 17830 89
imp 17816 17831
imp 17832 89
imp 7123 13147
imp 17834 89
imp 17835 89
all 17836
imp 17837 89
imp 4479 17838
imp 5131 17839
imp 17840 89
imp 4487 17841
imp 17842 89
imp 17843 89
imp 7108 17844
imp 17845 89
imp 5817 6608
imp 17847 89
imp 17848 89
all 17849
imp 17850 89
imp 6582 17851
imp 5131 17852
imp 17853 89
imp 8545 17854
imp 17855 89
imp 17856 89
imp 5787 17857
imp 17858 89
imp 17859 4963
imp 17846 17860
imp 17833 17861
all 17862
all 17863
imp 6883 1388
+ 9825 1
= 17866 810
imp 17867 89
imp 13383 17868
imp 17869 89
imp 17870 89
all 17871
imp 17872 89
imp 6888 17873
imp 17874 89
imp 17865 17875
imp 17876 89
= 1495 2061
imp 17878 89
all 17879
imp 17880 89
imp 17881 89
imp 4576 17882
imp 17883 89
imp 17884 89
imp 6551 17885
imp 17886 89
imp 17887 89
all 17888
imp 17889 89
imp 447 17890
imp 5201 17891
imp 17892 89
imp 1984 17893
imp 17894 89
imp 17895 89
imp 6537 17896
imp 17897 89
imp 5983 6757
imp 17899 89
imp 17900 89
all 17901
imp 17902 89
imp 6730 17903
imp 5201 17904
imp 17905 89
imp 8725 17906
imp 17907 89
imp 17908 89
imp 5969 17909
imp 17910 89
imp 17911 4963
imp 17898 17912
imp 17877 17913
all 17914
all 17915
all 17916
imp 8166 1388
* 1471 142
+ 17919 1
= 17920 282
imp 17921 89
imp 16780 17922
imp 17923 89
imp 17924 89
all 17925
imp 17926 89
imp 9131 17927
imp 17928 89
imp 17918 17929
imp 17930 89
= 4937 2648
imp 17932 89
all 17933
imp 17934 89
imp 17935 89
imp 4936 17936
imp 17937 89
imp 17938 89
imp 6146 17939
imp 17940 89
imp 17941 89
all 17942
imp 17943 89
imp 4563 17944
imp 6155 17945
imp 17946 89
imp 2121 17947
imp 17948 89
imp 17949 89
imp 6116 17950
imp 17951 89
imp 17952 4963
imp 7190 17953
imp 17931 17954
all 17955
all 17956
all 17957
all 17958
spec 4971 282 5655
spec 17959 142 17960
spec 17917 127 17961
spec 17864 5 17962
spec 17815 17 17963
spec 17771 1 17964
mp 4911 17965 5655
mp 17714 17966 5655
mp 17701 17967 5655
mp 17660 17968 5655
subst 1381 5 1 17969 7496
refl 319
law 17971
subst 17688 1 5 17970 17972
subst 17679 16291 16283 17687 17973
= 1 16291
mp 17657 5655 5655
intro 17976
intro 17977
mp 17659 5655 17978
intro 17979
dne 17980
imp 6361 332
imp 7713 17982
imp 2626 17983
= 4762 17
imp 17985 89
all 17986
imp 17987 89
imp 6384 332
imp 17988 17989
imp 4771 17990
all 17991
spec 4616 282 5655
spec 17992 142 17993
spec 17984 17 17994
mp 2101 17995 5655
mp 7680 17996 5655
mp 17701 17997 5655
mp 580 17981 17998
subst 17975 319 17 17999 17972
subst 17678 319 16283 17974 18000
mp 17677 5655 18001
intro 18002
gen 18003
mp 17662 17676 18004
intro 18005
dne 18006
intro 18007
intro 18008
intro 18009
intro 18010
intro 18011
gen 18012
gen 18013
gen 18014
gen 18015
gen 18016
mp 5033 17656 18017
intro 18018
imp 4119 1900
all 18020
all 18021
= 4842 4124
imp 18023 89
all 18024
imp 18025 89
+ 4129 777
= 17 18027
imp 18028 89
all 18029
imp 18030 89
imp 18031 89
imp 18026 18032
imp 18033 89
imp 18034 89
imp 18022 18035
imp 18036 89
imp 18037 89
imp 262 18038
imp 18039 89
imp 18040 89
all 18041
imp 18042 89
imp 18043 89
all 18044
imp 18045 89
imp 4119 2076
all 18047
all 18048
= 6032 4124
imp 18050 89
all 18051
imp 18052 89
+ 4129 810
= 17 18054
imp 18055 89
all 18056
imp 18057 89
imp 18058 89
imp 18053 18059
imp 18060 89
imp 18061 89
imp 18049 18062
imp 18063 89
imp 18064 89
imp 262 18065
imp 18066 89
imp 18067 89
all 18068
imp 18069 89
imp 18070 89
all 18071
imp 18072 89
imp 2677 17736
imp 18074 89
imp 18075 89
all 18076
imp 18077 89
imp 4563 18078
imp 2626 18079
imp 18080 89
imp 2060 18081
imp 18082 89
imp 18083 89
imp 2645 18084
imp 18085 89
imp 2717 6348
imp 18087 89
imp 18088 89
all 18089
imp 18090 89
imp 4894 18091
imp 2626 18092
imp 18093 89
imp 2843 18094
imp 18095 89
imp 18096 89
imp 2702 18097
imp 18098 89
imp 17660 17678
imp 18099 18100
imp 18086 18101
imp 17728 18102
imp 18073 18103
imp 4119 2663
all 18105
all 18106
= 6749 4124
imp 18108 89
all 18109
imp 18110 89
+ 4129 1524
= 17 18112
imp 18113 89
all 18114
imp 18115 89
imp 18116 89
imp 18111 18117
imp 18118 89
imp 18119 89
imp 18107 18120
imp 18121 89
imp 18122 89
imp 262 18123
imp 18124 89
imp 18125 89
all 18126
imp 18127 89
imp 18128 89
all 18129
imp 18130 89
imp 4766 2059
imp 1528 4787
all 18133
all 18134
imp 18135 3601
imp 18136 89
imp 18137 89
imp 262 18138
imp 18139 89
imp 18140 89
all 18141
imp 18142 89
imp 18143 89
all 18144
imp 18145 89
imp 18146 17797
imp 18147 89
imp 18148 89
all 18149
imp 18150 89
imp 4894 18151
imp 4771 18152
imp 18153 89
imp 7370 18154
imp 18155 89
imp 18156 89
imp 18132 18157
imp 18158 89
imp 4962 8058
imp 4863 18160
imp 18159 18161
imp 17789 18162
imp 18131 18163
all 18164
imp 4119 4787
all 18166
all 18167
= 6907 4124
imp 18169 89
all 18170
imp 18171 89
+ 4129 1471
= 17 18173
imp 18174 89
all 18175
imp 18176 89
imp 18177 89
imp 18172 18178
imp 18179 89
imp 18180 89
imp 18168 18181
imp 18182 89
imp 18183 89
imp 262 18184
imp 18185 89
imp 18186 89
all 18187
imp 18188 89
imp 18189 89
all 18190
imp 18191 89
imp 18192 17862
all 18193
all 18194
imp 4119 5803
all 18196
all 18197
= 14489 4124
imp 18199 89
all 18200
imp 18201 89
+ 4129 2647
= 17 18203
imp 18204 89
all 18205
imp 18206 89
imp 18207 89
imp 18202 18208
imp 18209 89
imp 18210 89
imp 18198 18211
imp 18212 89
imp 18213 89
imp 262 18214
imp 18215 89
imp 18216 89
all 18217
imp 18218 89
imp 18219 89
all 18220
imp 18221 89
imp 18222 17914
all 18223
all 18224
all 18225
imp 4119 5165
all 18227
all 18228
= 3015 4124
imp 18230 89
all 18231
imp 18232 89
+ 4129 606
= 17 18234
imp 18235 89
all 18236
imp 18237 89
imp 18238 89
imp 18233 18239
imp 18240 89
imp 18241 89
imp 18229 18242
imp 18243 89
imp 18244 89
imp 262 18245
imp 18246 89
imp 18247 89
all 18248
imp 18249 89
imp 18250 89
all 18251
imp 18252 89
= 4750 1524
imp 18254 89
imp 4749 18255
imp 18256 89
imp 18257 89
all 18258
imp 18259 89
imp 4563 18260
imp 18261 89
imp 2060 18262
imp 18263 89
imp 6146 6915
imp 18265 89
imp 18266 89
all 18267
imp 18268 89
imp 6888 18269
imp 6155 18270
imp 18271 89
imp 9794 18272
imp 18273 89
imp 18274 89
imp 6116 18275
imp 18276 89
imp 18277 4963
imp 7190 18278
imp 18264 18279
imp 18253 18280
all 18281
all 18282
all 18283
all 18284
imp 13059 4734
imp 18286 89
imp 18287 89
imp 262 18288
imp 18289 89
imp 18290 89
all 18291
imp 18292 89
imp 18293 89
all 18294
imp 18295 89
= 4750 1471
imp 18297 89
imp 4749 18298
imp 18299 89
imp 18300 89
all 18301
imp 18302 89
imp 4563 18303
imp 18304 89
imp 2060 18305
imp 18306 89
= 1495 4772
imp 18308 89
all 18309
imp 18310 89
imp 18311 89
imp 4576 18312
imp 18313 89
imp 18314 89
imp 6857 18315
imp 18316 89
imp 18317 89
all 18318
imp 18319 89
imp 447 18320
imp 6258 18321
imp 18322 89
imp 1984 18323
imp 18324 89
imp 18325 89
imp 6843 18326
imp 18327 89
= 14489 4772
imp 18329 89
all 18330
imp 18331 89
imp 18332 89
imp 14488 18333
imp 18334 89
imp 18335 89
imp 6249 18336
imp 18337 89
imp 18338 89
all 18339
imp 18340 89
imp 9131 18341
imp 6258 18342
imp 18343 89
imp 16794 18344
imp 18345 89
imp 18346 89
imp 6219 18347
imp 18348 89
imp 18349 4878
imp 18328 18350
imp 18307 18351
imp 18296 18352
all 18353
all 18354
all 18355
all 18356
all 18357
imp 13232 4734
imp 18359 89
imp 18360 89
imp 262 18361
imp 18362 89
imp 18363 89
all 18364
imp 18365 89
imp 18366 89
all 18367
imp 18368 89
= 1495 5788
imp 18370 89
all 18371
imp 18372 89
imp 18373 89
imp 4576 18374
imp 18375 89
imp 18376 89
imp 6981 18377
imp 18378 89
imp 18379 89
all 18380
imp 18381 89
imp 447 18382
imp 6990 18383
imp 18384 89
imp 1984 18385
imp 18386 89
imp 18387 89
imp 6951 18388
imp 18389 89
= 4842 5788
imp 18391 89
all 18392
imp 18393 89
imp 18394 89
imp 4841 18395
imp 18396 89
imp 18397 89
imp 7728 18398
imp 18399 89
imp 18400 89
all 18401
imp 18402 89
imp 4479 18403
imp 6990 18404
imp 18405 89
imp 4505 18406
imp 18407 89
imp 18408 89
imp 7714 18409
imp 18410 89
imp 18411 4878
imp 18390 18412
imp 4761 18413
imp 18369 18414
all 18415
all 18416
all 18417
all 18418
all 18419
all 18420
spec 4889 282 5655
spec 18421 142 18422
spec 18358 51 18423
spec 18285 282 18424
spec 18226 127 18425
spec 18195 17 18426
spec 18165 5 18427
spec 18104 1 18428
spec 4149 282 5655
mp 18046 18429 18430
mp 4911 18431 5655
mp 4932 18432 5655
mp 4958 18433 5655
mp 4962 18434 5655
intro 18435
intro 18436
intro 18437
intro 18438
gen 18439
gen 18440
gen 18441
gen 18442
gen 18443
gen 18444
mp 4972 18019 18445
intro 18446
imp 4766 89
imp 451 17678
imp 722 18449
spec 229 17 5655
spec 18450 1 18451
imp 4801 89
all 18453
imp 6596 89
all 18455
imp 18456 89
spec 922 606 5655
spec 18457 17 18458
+ 606 142
+ 18460 1
= 18461 127
imp 18462 89
all 18463
imp 18464 89
= 2640 127
imp 18466 89
all 18467
imp 18468 89
+ 599 5
= 18470 17
imp 18469 18471
= 128 606
imp 18473 89
all 18474
imp 18475 89
imp 18476 996
imp 18477 89
imp 18472 18478
imp 18479 89
= 4762 142
imp 18481 89
all 18482
imp 18483 89
= 15416 127
imp 18484 18485
= 143 777
imp 18487 89
all 18488
imp 18489 89
imp 18490 1069
imp 18491 89
imp 18486 18492
imp 18493 89
+ 777 5
+ 18495 1
= 18496 142
imp 18497 89
all 18498
imp 18499 89
imp 18500 367
imp 18494 18501
= 5782 282
imp 18503 89
all 18504
imp 18505 89
= 18495 142
imp 18506 18507
= 1978 810
imp 18509 89
all 18510
imp 18511 89
imp 18512 996
imp 18513 89
imp 18508 18514
imp 18515 89
+ 8061 1
= 18517 282
imp 18518 89
all 18519
imp 18520 89
imp 18521 219
imp 18516 18522
all 18523
= 128 599
imp 18525 89
all 18526
imp 18527 89
= 18 282
imp 18528 18529
= 2053 127
imp 18531 89
all 18532
imp 18533 89
imp 18534 996
imp 18535 89
imp 18530 18536
imp 18537 89
= 174 599
imp 18539 89
all 18540
imp 18541 89
imp 18542 219
imp 18538 18543
all 18544
all 18545
spec 4636 17 5655
spec 18546 599 18547
spec 18524 5 18548
spec 18502 127 18549
mp 18480 18550 5655
* 599 5
+ 18552 1
= 18553 777
imp 18554 89
all 18555
imp 18556 89
+ 1471 777
= 184 18558
imp 18559 89
all 18560
imp 18561 89
imp 18562 4787
all 18563
all 18564
* 777 127
s 18566
+ 18567 1
+ 810 599
s 18569
* 18570 5
s 18571
= 18568 18572
imp 18573 89
all 18574
imp 18575 89
* 1 18572
+ 18577 18566
= 17 18578
imp 18579 89
all 18580
imp 18581 89
imp 18582 89
imp 18576 18583
imp 18584 89
imp 18585 89
imp 18565 18586
imp 18587 89
imp 18588 89
imp 262 18589
imp 18590 89
imp 18591 89
all 18592
imp 18593 89
imp 18594 89
all 18595
imp 18596 89
imp 6725 1388
imp 5301 6757
imp 18599 89
imp 18600 89
all 18601
imp 18602 89
imp 6730 18603
imp 5201 18604
imp 18605 89
imp 18598 18606
imp 18607 89
imp 18608 89
imp 5287 18609
imp 18610 89
+ 2647 810
= 184 18612
imp 18613 89
all 18614
imp 18615 89
imp 18616 5803
all 18617
all 18618
+ 1524 606
s 18620
* 18621 5
s 18622
= 752 18623
imp 18624 89
all 18625
imp 18626 89
* 1 18623
+ 18628 127
= 17 18629
imp 18630 89
all 18631
imp 18632 89
imp 18633 89
imp 18627 18634
imp 18635 89
imp 18636 89
imp 18619 18637
imp 18638 89
imp 18639 89
imp 262 18640
imp 18641 89
imp 18642 89
all 18643
imp 18644 89
imp 18645 89
all 18646
imp 18647 89
+ 777 282
+ 18649 1
= 18650 142
imp 18651 89
all 18652
imp 18653 89
imp 6600 18654
imp 18648 18655
imp 18611 18656
imp 5201 18657
imp 6883 2059
imp 13070 6915
imp 18660 89
imp 18661 89
all 18662
imp 18663 89
imp 6888 18664
imp 6155 18665
imp 18666 89
imp 18659 18667
imp 18668 89
imp 18669 89
imp 13056 18670
imp 18671 89
imp 6748 7387
imp 6744 18673
imp 18672 18674
imp 6155 18675
all 18676
+ 599 127
imp 8166 1069
imp 6857 18336
imp 18680 89
imp 18681 89
all 18682
imp 18683 89
imp 9131 18684
imp 6258 18685
imp 18686 89
imp 18679 18687
imp 18688 89
imp 18689 89
imp 6843 18690
imp 18691 89
imp 6906 462
imp 6902 18693
imp 18692 18694
imp 6258 18695
all 18696
all 18697
imp 7031 4638
imp 18390 18699
imp 6990 18700
all 18701
all 18702
all 18703
spec 4645 777 5655
spec 18704 606 18705
spec 18698 17 18706
spec 18677 18678 18707
spec 18658 1917 18708
mp 5131 18709 5655
mp 7136 18710 5655
s 7973
+ 18712 1
= 18713 18623
imp 18714 89
all 18715
imp 18716 89
+ 18628 7973
= 17 18718
imp 18719 89
all 18720
imp 18721 89
imp 18722 89
imp 18717 18723
imp 18724 89
imp 18725 89
imp 18619 18726
imp 18727 89
imp 18728 89
imp 262 18729
imp 18730 89
imp 18731 89
all 18732
imp 18733 89
imp 18734 89
all 18735
imp 18736 89
imp 6484 18737
+ 3035 599
= 184 18739
imp 18740 89
all 18741
imp 18742 89
imp 18743 5165
all 18744
all 18745
* 1524 127
s 18747
+ 18748 1
+ 1471 142
s 18750
* 18751 5
s 18752
= 18749 18753
imp 18754 89
all 18755
imp 18756 89
* 1 18753
+ 18758 18747
= 17 18759
imp 18760 89
all 18761
imp 18762 89
imp 18763 89
imp 18757 18764
imp 18765 89
imp 18766 89
imp 18746 18767
imp 18768 89
imp 18769 89
imp 262 18770
imp 18771 89
imp 18772 89
all 18773
imp 18774 89
imp 18775 89
all 18776
imp 18777 89
imp 6744 18778
all 18779
imp 1475 4787
all 18781
all 18782
= 4842 1498
imp 18784 89
all 18785
imp 18786 89
+ 1503 777
= 17 18788
imp 18789 89
all 18790
imp 18791 89
imp 18792 89
imp 18787 18793
imp 18794 89
imp 18795 89
imp 18783 18796
imp 18797 89
imp 18798 89
imp 262 18799
imp 18800 89
imp 18801 89
all 18802
imp 18803 89
imp 18804 89
all 18805
imp 18806 89
imp 5097 5803
all 18808
all 18809
imp 18810 5116
imp 18811 89
imp 18812 89
imp 262 18813
imp 18814 89
imp 18815 89
all 18816
imp 18817 89
imp 18818 89
all 18819
imp 18820 89
+ 3064 599
= 184 18822
imp 18823 89
all 18824
imp 18825 89
imp 18826 6132
all 18827
all 18828
+ 2647 142
s 18830
* 18831 5
s 18832
= 1799 18833
imp 18834 89
all 18835
imp 18836 89
* 1 18833
+ 18838 1797
= 17 18839
imp 18840 89
all 18841
imp 18842 89
imp 18843 89
imp 18837 18844
imp 18845 89
imp 18846 89
imp 18829 18847
imp 18848 89
imp 18849 89
imp 262 18850
imp 18851 89
imp 18852 89
all 18853
imp 18854 89
imp 18855 89
all 18856
imp 18857 89
imp 6902 18858
all 18859
all 18860
imp 18821 18861
imp 1793 6235
all 18863
all 18864
imp 18865 1817
imp 18866 89
imp 18867 89
imp 262 18868
imp 18869 89
imp 18870 89
all 18871
imp 18872 89
imp 18873 89
all 18874
imp 18875 89
imp 7031 18876
all 18877
all 18878
imp 6744 18879
all 18880
spec 1834 777 5655
spec 18881 599 18882
spec 18862 282 18883
mp 18807 18884 5655
spec 18780 127 18885
spec 18738 1 18886
mp 4801 18887 5655
mp 18597 18711 18888
imp 4576 18557
imp 18557 4576
imp 18891 89
imp 18890 18892
+ 2783 1
= 18894 777
imp 18895 89
imp 4898 18896
imp 18897 89
imp 18898 89
all 18899
imp 18900 89
imp 4894 18901
imp 18902 89
imp 7370 18903
imp 18904 89
imp 4486 2638
+ 4317 1
= 18907 810
imp 18908 89
imp 4491 18909
imp 18910 89
imp 18911 89
all 18912
imp 18913 89
imp 4479 18914
imp 18915 89
imp 18906 18916
imp 18917 89
= 4521 810
imp 18919 89
all 18920
imp 18921 89
imp 4936 18922
imp 18922 4936
imp 18924 89
imp 18923 18925
imp 18926 89
imp 18918 18927
imp 4479 18928
* 777 17
+ 18930 1
= 18931 1524
imp 18932 89
imp 17776 18933
imp 18934 89
imp 18935 89
all 18936
imp 18937 89
imp 6582 18938
imp 18939 89
imp 8545 18940
imp 18941 89
* 777 5
+ 18943 1
= 18944 1524
imp 18945 89
all 18946
imp 18947 89
imp 219 18948
imp 18948 219
imp 18950 89
imp 18949 18951
imp 18952 89
imp 18942 18953
imp 6582 18954
all 18955
= 2384 1471
imp 18957 89
imp 2383 18958
imp 18959 89
imp 18960 89
all 18961
imp 18962 89
imp 580 18963
imp 18964 89
imp 1070 18965
imp 18966 89
= 4402 1471
imp 18968 89
all 18969
imp 18970 89
imp 219 18971
imp 18971 219
imp 18973 89
imp 18972 18974
imp 18975 89
imp 18967 18976
imp 580 18977
all 18978
all 18979
spec 4474 606 5655
spec 18980 282 18981
spec 18956 142 18982
spec 18929 1 18983
imp 18821 332
imp 6744 332
all 18986
spec 1238 777 5655
spec 15268 777 15269
spec 117 51 5655
mp 15266 18989 18990
mp 5131 18991 5655
mp 6730 18988 18992
spec 18987 599 18993
spec 18985 282 18994
mp 18807 18995 5655
mp 4894 18984 18996
mp 18905 18997 5655
mp 18890 5655 5655
intro 18999
intro 19000
mp 18893 18998 19001
intro 19002
dne 19003
= 143 142
imp 19005 89
all 19006
imp 19007 89
= 4937 1885
imp 19009 89
all 19010
imp 19011 89
imp 19012 89
imp 4936 19013
imp 19014 89
imp 19015 89
imp 6484 19016
imp 19017 89
imp 19018 89
all 19019
imp 19020 89
imp 4563 19021
imp 5131 19022
imp 19023 89
imp 2060 19024
imp 19025 89
imp 19026 89
imp 6470 19027
imp 19028 89
= 3015 2061
imp 19030 89
all 19031
imp 19032 89
imp 19033 89
imp 6340 19034
imp 19035 89
imp 19036 89
imp 5259 19037
imp 19038 89
imp 19039 89
all 19040
imp 19041 89
imp 4894 19042
imp 5201 19043
imp 19044 89
imp 7370 19045
imp 19046 89
imp 19047 89
imp 5245 19048
imp 19049 89
= 1978 282
imp 19051 89
all 19052
imp 19053 89
imp 6484 4936
imp 19054 19055
imp 19050 19056
imp 4894 19057
imp 13025 17314
imp 19059 89
imp 19060 89
all 19061
imp 19062 89
imp 4479 19063
imp 6155 19064
imp 19065 89
imp 18906 19066
imp 19067 89
imp 19068 89
imp 13011 19069
imp 19070 89
imp 6744 6340
imp 4873 19072
imp 19071 19073
imp 4479 19074
all 19075
= 6032 4772
imp 19077 89
all 19078
imp 19079 89
imp 19080 89
imp 6600 19081
imp 19082 89
imp 19083 89
imp 6857 19084
imp 19085 89
imp 19086 89
all 19087
imp 19088 89
imp 6582 19089
imp 6258 19090
imp 19091 89
imp 7109 19092
imp 19093 89
imp 19094 89
imp 6843 19095
imp 19096 89
imp 6902 4841
imp 462 19098
imp 19097 19099
imp 6582 19100
all 19101
all 19102
imp 7031 451
imp 462 19104
imp 18390 19105
imp 447 19106
all 19107
all 19108
all 19109
spec 4665 777 5655
spec 19110 142 19111
spec 19103 127 19112
spec 19076 127 19113
spec 19058 1 19114
imp 9426 89
= 2 282
imp 19117 89
all 19118
imp 19119 89
spec 7211 142 7212
spec 112 142 5655
mp 19120 19121 19122
imp 928 1388
= 319 1885
imp 19125 89
all 19126
imp 19127 89
imp 19128 89
imp 1340 19129
imp 19130 89
imp 19131 89
imp 6484 19132
imp 19133 89
imp 19134 89
all 19135
imp 19136 89
imp 1337 19137
imp 5131 19138
imp 19139 89
imp 19124 19140
imp 19141 89
imp 19142 89
imp 6470 19143
imp 19144 89
= 319 2061
imp 19146 89
all 19147
imp 19148 89
imp 19149 89
imp 1340 19150
imp 19151 89
imp 19152 89
imp 6744 19153
imp 19154 89
imp 19155 89
all 19156
imp 19157 89
imp 1337 19158
imp 5201 19159
imp 19160 89
imp 4668 19161
imp 19162 89
imp 19163 89
imp 6724 19164
imp 19165 89
imp 19166 206
spec 4691 777 5655
spec 19167 127 19168
imp 206 2059
= 184 2061
imp 19171 89
all 19172
imp 19173 89
imp 19174 89
imp 219 19175
imp 19176 89
imp 19177 89
imp 5259 19178
imp 19179 89
imp 19180 89
all 19181
imp 19182 89
imp 332 19183
imp 5201 19184
imp 19185 89
imp 19170 19186
imp 19187 89
imp 19188 89
imp 5245 19189
imp 19190 89
subst 19191 142 0 5655 5655
mp 19145 19169 19192
mp 1388 5655 19193
intro 19194
subst 206 0 142 5655 7217
mp 2059 19195 19196
intro 19197
mp 19116 19123 19198
mp 4563 19115 19199
mp 19029 19200 5655
spec 107 127 5655
mp 19008 19201 19202
mp 4801 19203 5655
mp 4576 19004 19204
mp 18557 18889 19205
mp 18465 18551 19206
mp 1963 5655 19207
intro 19208
gen 19209
mp 18454 18459 19210
intro 19211
dne 19212
mp 136 5655 19213
intro 19214
refl 17
law 19216
subst 2204 17 0 5655 19217
subst 219 0 17 19218 7498
mp 136 5655 19219
intro 19220
mp 1705 19215 19221
intro 19222
dne 19223
mp 136 18452 19224
imp 5343 89
all 19226
spec 18457 1 18458
= 128 282
imp 19229 89
all 19230
imp 19231 89
imp 4936 19232
imp 5817 19233
imp 19050 19234
imp 5201 19235
imp 6340 4873
imp 6744 19237
imp 19071 19238
imp 6155 19239
all 19240
imp 4841 462
imp 6902 19242
imp 19097 19243
imp 6258 19244
all 19245
all 19246
spec 18704 142 18705
spec 19247 127 19248
spec 19241 5 19249
spec 19236 1 19250
mp 5131 19251 5655
mp 19029 19252 5655
mp 5343 19253 5655
mp 18891 5655 5655
intro 19255
intro 19256
mp 18893 18998 19257
intro 19258
dne 19259
= 18568 1095
imp 19261 89
all 19262
imp 19263 89
+ 1100 18566
= 17 19265
imp 19266 89
all 19267
imp 19268 89
imp 19269 89
imp 19264 19270
imp 19271 89
imp 19272 89
imp 4826 19273
imp 19274 89
imp 19275 89
imp 262 19276
imp 19277 89
imp 19278 89
all 19279
imp 19280 89
imp 19281 89
all 19282
imp 19283 89
= 128 127
imp 19285 89
all 19286
imp 19287 89
imp 7123 6600
imp 19008 19289
imp 18611 19290
imp 6730 19291
imp 6744 6748
imp 7387 19293
imp 18672 19294
imp 6888 19295
all 19296
imp 6902 6906
imp 462 19298
imp 18692 19299
imp 9131 19300
all 19301
all 19302
spec 19110 606 19111
spec 19303 17 19304
spec 19297 17 19305
spec 19292 1917 19306
= 0 606
imp 19308 89
= 2 777
imp 19310 89
all 19311
imp 19312 89
spec 7211 606 7212
spec 112 606 5655
mp 19313 19314 19315
subst 206 0 606 5655 7217
mp 6577 5655 19317
intro 19318
mp 19309 19316 19319
mp 6582 19307 19320
mp 7136 19321 5655
spec 107 17 5655
mp 19288 19322 19323
imp 598 5803
all 19325
all 19326
* 810 142
s 19328
+ 19329 1
= 19330 10985
imp 19331 89
all 19332
imp 19333 89
+ 10990 19328
= 17 19335
imp 19336 89
all 19337
imp 19338 89
imp 19339 89
imp 19334 19340
imp 19341 89
imp 19342 89
imp 19327 19343
imp 19344 89
imp 19345 89
imp 262 19346
imp 19347 89
imp 19348 89
all 19349
imp 19350 89
imp 19351 89
all 19352
imp 19353 89
mp 18472 5655 5655
intro 19355
intro 19356
mp 18479 5655 19357
intro 19358
dne 19359
imp 18476 89
imp 722 89
imp 19362 451
spec 221 17 5655
spec 19363 599 19364
mp 18477 5655 5655
intro 19366
intro 19367
mp 18479 5655 19368
intro 19369
dne 19370
mp 18476 19371 5655
mp 996 5655 19372
intro 19373
mp 19361 19365 19374
mp 18469 19360 19375
+ 2647 606
= 184 19377
imp 19378 89
all 19379
imp 19380 89
imp 19381 5803
all 19382
all 19383
* 14520 5
s 19385
= 18713 19386
imp 19387 89
all 19388
imp 19389 89
* 1 19386
+ 19391 7973
= 17 19392
imp 19393 89
all 19394
imp 19395 89
imp 19396 89
imp 19390 19397
imp 19398 89
imp 19399 89
imp 19384 19400
imp 19401 89
imp 19402 89
imp 262 19403
imp 19404 89
imp 19405 89
all 19406
imp 19407 89
imp 19408 89
all 19409
imp 19410 89
imp 5817 19411
spec 18780 5 18885
spec 19412 1 19413
mp 5343 19414 5655
subst 19354 18470 17 19376 19415
mp 19284 19324 19416
mp 18557 19260 19417
mp 4576 19254 19418
mp 17666 5655 19419
intro 19420
gen 19421
mp 19227 19228 19422
intro 19423
dne 19424
mp 367 5655 19425
intro 19426
spec 112 17 5655
subst 451 0 1 17622 19428
mp 367 5655 19429
intro 19430
mp 207 19427 19431
intro 19432
dne 19433
mp 367 19225 19434
intro 19435
= 5782 5
imp 19437 89
all 19438
imp 19439 89
imp 19440 89
imp 19441 17776
spec 646 606 5655
spec 19442 51 19443
mp 18448 19444 5655
mp 4771 19436 19445
mp 2429 5655 19446
intro 19447
mp 4874 5655 5655
intro 19449
intro 19450
mp 4876 5655 19451
intro 19452
dne 19453
imp 4837 7258
imp 19455 89
imp 19456 89
all 19457
imp 19458 89
imp 1337 19459
imp 4771 19460
imp 19461 89
imp 1428 19462
imp 19463 89
imp 19464 89
imp 4823 19465
imp 19466 89
imp 6596 19132
imp 19468 89
imp 19469 89
all 19470
imp 19471 89
imp 1337 19472
imp 5131 19473
imp 19474 89
imp 4668 19475
imp 19476 89
imp 19477 89
imp 6576 19478
imp 19479 89
imp 19480 206
spec 4691 606 5655
spec 19481 5 19482
imp 206 1069
= 184 1885
imp 19485 89
all 19486
imp 19487 89
imp 19488 89
imp 219 19489
imp 19490 89
imp 19491 89
imp 7123 19492
imp 19493 89
imp 19494 89
all 19495
imp 19496 89
imp 332 19497
imp 5131 19498
imp 19499 89
imp 19484 19500
imp 19501 89
imp 19502 89
imp 7108 19503
imp 19504 89
subst 19505 599 0 5655 5655
mp 19467 19483 19506
subst 1381 5 0 19507 7496
subst 6340 0 5 19508 7214
mp 4873 19454 19509
subst 1373 1 0 19510 7299
imp 4801 7258
imp 19512 89
imp 19513 89
all 19514
imp 19515 89
imp 1337 19516
imp 4771 19517
imp 19518 89
imp 7503 19519
imp 19520 89
imp 19521 89
imp 4767 19522
imp 19523 89
spec 19481 17 19482
imp 206 1388
imp 6484 19492
imp 19527 89
imp 19528 89
all 19529
imp 19530 89
imp 332 19531
imp 5131 19532
imp 19533 89
imp 19526 19534
imp 19535 89
imp 19536 89
imp 6470 19537
imp 19538 89
= 4750 0
imp 19540 89
imp 4749 19541
imp 19542 89
imp 19543 89
all 19544
imp 19545 89
imp 4563 19546
imp 19547 89
imp 2060 19548
imp 19549 89
= 18553 0
imp 19551 89
imp 4898 19552
imp 19553 89
imp 19554 89
all 19555
imp 19556 89
imp 4894 19557
imp 19558 89
imp 6322 19559
imp 19560 89
imp 19561 206
spec 4720 142 5655
spec 19562 127 19563
= 18894 5
imp 19565 89
imp 4898 19566
imp 19567 89
imp 19568 89
all 19569
imp 19570 89
imp 4894 19571
imp 19572 89
imp 7370 19573
imp 19574 89
subst 19575 599 0 5655 5655
mp 19550 19564 19576
subst 19539 127 0 19577 5655
mp 19524 19525 19578
subst 17678 0 1 19511 19579
mp 2429 5655 19580
intro 19581
mp 8387 19448 19582
intro 19583
dne 19584
mp 2429 5655 19585
intro 19586
imp 6621 206
imp 5786 19588
= 752 2061
imp 19590 89
all 19591
imp 19592 89
imp 19593 89
imp 367 19594
imp 19595 89
imp 19596 89
imp 6744 19597
imp 19598 89
imp 19599 89
all 19600
imp 19601 89
imp 328 19602
imp 5201 19603
imp 19604 89
imp 997 19605
imp 19606 89
imp 19607 89
imp 6724 19608
imp 19609 89
imp 19610 206
imp 5147 19611
all 19612
spec 4660 606 5655
spec 19613 599 19614
spec 19589 5 19615
mp 4766 19616 5655
mp 4863 19617 5655
subst 1381 5 0 19618 7496
subst 6340 0 5 19619 7214
mp 4873 19454 19620
subst 1373 1 0 19621 7299
imp 6596 19016
imp 19623 89
imp 19624 89
all 19625
imp 19626 89
imp 4563 19627
imp 5131 19628
imp 19629 89
imp 5488 19630
imp 19631 89
imp 19632 89
imp 6576 19633
imp 19634 89
imp 19635 206
imp 5786 19636
spec 19613 127 19614
spec 19637 17 19638
mp 4766 19639 5655
mp 4822 19640 5655
subst 17678 0 1 19622 19641
mp 2429 5655 19642
intro 19643
mp 18448 19587 19644
intro 19645
dne 19646
intro 19647
intro 19648
intro 19649
intro 19650
intro 19651
gen 19652
gen 19653
gen 19654
gen 19655
gen 19656
gen 19657
gen 19658
gen 19659
mp 4890 18447 19660
intro 19661
imp 996 928
* 17 0
+ 19664 1
= 19665 0
imp 19666 89
imp 510 19667
imp 19668 89
imp 19669 89
all 19670
imp 19671 89
imp 328 19672
imp 19673 89
imp 19663 19674
imp 19675 89
= 2384 0
imp 19677 89
imp 2383 19678
imp 19679 89
imp 19680 89
all 19681
imp 19682 89
imp 580 19683
imp 19684 89
imp 1070 19685
imp 19686 89
= 4402 0
imp 19688 89
imp 2383 19689
imp 19690 89
imp 19691 89
all 19692
imp 19693 89
imp 580 19694
imp 19695 89
imp 4401 19696
imp 19697 89
imp 19698 119
imp 19687 19699
= 162 0
imp 19701 89
imp 2423 19702
imp 19703 89
imp 19704 89
all 19705
imp 19706 89
imp 447 19707
imp 19708 89
imp 1389 19709
imp 19710 89
imp 1388 206
= 2424 0
imp 19713 89
imp 2423 19714
imp 19715 89
imp 19716 89
all 19717
imp 19718 89
imp 447 19719
imp 19720 89
imp 19712 19721
imp 19722 89
imp 19723 119
imp 19711 19724
all 19725
all 19700
all 19727
spec 4706 0 5655
spec 19728 5 19729
spec 19726 1 19730
spec 19700 0 19731
mp 4718 19732 5655
intro 7217
mp 19663 5655 19734
* 5 0
+ 19736 0
= 19737 0
imp 19738 89
imp 328 19739
imp 19740 89
spec 19670 0 5655
mp 328 5655 5655
+ 19664 0
= 19744 1
+ 0 0
+ 1 0
= 19744 19747
mul0 5
law 19749
refl 19737
law 19751
subst 19748 19736 0 19750 19752
subst 19745 19746 0 16949 19753
mp 19738 19743 19754
intro 19755
mp 19741 19742 19756
intro 19757
intro 19758
mp 19673 19735 19759
intro 19760
mp 19676 19733 19761
intro 19762
gen 19763
gen 19764
mp 4721 19662 19765
intro 19766
mp 2392 5655 5655
intro 19768
intro 19769
mp 2394 5655 19770
intro 19771
dne 19772
= 0 17
imp 19774 89
= 2 127
imp 19776 89
all 19777
imp 19778 89
spec 7211 17 7212
mp 19779 19780 19428
subst 206 0 17 5655 7217
mp 1069 5655 19782
intro 19783
mp 19775 19781 19784
mp 580 19773 19785
= 162 282
imp 19787 89
imp 2423 19788
imp 19789 89
imp 19790 89
all 19791
imp 19792 89
imp 447 19793
imp 19794 89
imp 1389 19795
mp 19794 5655 5655
intro 19797
intro 19798
mp 19796 5655 19799
intro 19800
dne 19801
= 0 127
imp 19803 89
= 2 142
imp 19805 89
all 19806
imp 19807 89
spec 7211 127 7212
spec 112 127 5655
mp 19808 19809 19810
subst 206 0 127 5655 7217
mp 1388 5655 19812
intro 19813
mp 19804 19811 19814
mp 447 19802 19815
= 127 17
imp 19817 202
+ 2414 5
= 19819 282
imp 19820 89
imp 598 19821
imp 19822 89
= 752 599
imp 19824 89
all 19825
imp 19826 89
+ 2742 17
= 19828 599
imp 19829 89
imp 19827 19830
imp 19831 89
= 4977 599
imp 19833 89
imp 4749 19834
imp 19835 89
= 142 127
imp 19837 2430
imp 19838 89
imp 19836 19839
imp 19832 19840
= 649 606
imp 19842 89
all 19843
imp 19844 89
+ 2783 127
= 19846 606
imp 19847 89
imp 19845 19848
imp 19849 89
= 18553 606
imp 19851 89
imp 4898 19852
imp 19853 89
= 282 5
imp 17678 89
imp 19855 19856
imp 19857 89
imp 19854 19858
imp 19850 19859
all 19860
= 752 777
imp 19862 89
all 19863
imp 19864 89
+ 4317 17
= 19866 777
imp 19867 89
imp 19865 19868
imp 19869 89
= 4521 777
imp 19871 89
imp 4491 19872
imp 19873 89
= 599 5
imp 19875 2430
imp 19876 89
imp 19874 19877
imp 19870 19878
all 19879
all 19880
= 752 810
imp 19882 89
all 19883
imp 19884 89
+ 18566 17
= 19886 810
imp 19887 89
imp 19885 19888
imp 19889 89
= 18944 810
imp 19891 89
imp 17776 19892
imp 19893 89
imp 19894 2432
imp 19890 19895
all 19896
all 19897
all 19898
= 2415 1524
imp 19900 89
imp 2413 19901
imp 19902 89
= 2424 1524
imp 19904 89
imp 2423 19905
imp 19906 89
imp 19907 2432
imp 19903 19908
all 19909
all 19910
all 19911
all 19912
spec 2439 282 5655
spec 19913 142 19914
spec 19899 127 19915
spec 19881 5 19916
spec 19861 17 19917
spec 19841 1 19918
mp 19823 19919 5655
mp 19790 19920 5655
mp 19817 5655 5655
intro 19922
intro 19923
mp 19818 19921 19924
intro 19925
dne 19926
intro 19927
mp 19787 5655 5655
intro 19929
intro 19930
mp 19789 5655 19931
intro 19932
dne 19933
mp 19787 19928 19934
intro 19935
mp 2423 5655 5655
intro 19937
intro 19938
mp 19789 5655 19939
intro 19940
dne 19941
mp 2423 19936 19942
intro 19943
mp 19790 19944 5655
mp 19817 5655 19945
intro 19946
gen 19947
mp 19792 19816 19948
intro 19949
dne 19950
intro 19951
mp 2385 5655 5655
intro 19953
intro 19954
mp 2387 5655 19955
intro 19956
dne 19957
mp 2385 19952 19958
intro 19959
mp 2383 5655 5655
intro 19961
intro 19962
mp 2387 5655 19963
intro 19964
dne 19965
mp 2383 19960 19966
intro 19967
mp 2388 19968 5655
mp 37 5655 19969
intro 19970
gen 19971
mp 2390 19786 19972
intro 19973
dne 19974
mp 119 5655 19975
intro 19976
mp 4401 5655 5655
intro 19978
intro 19979
mp 4700 5655 19980
intro 19981
dne 19982
mp 1069 19983 5655
subst 1373 1 0 19984 7299
mp 1070 5655 5655
intro 19986
intro 19987
mp 2394 5655 19988
intro 19989
dne 19990
mp 1069 19991 5655
subst 2429 0 1 19985 19992
mp 119 5655 19993
intro 19994
mp 1705 19977 19995
intro 19996
dne 19997
intro 19998
intro 19999
gen 20000
gen 20001
gen 20002
gen 20003
mp 4707 19767 20004
intro 20005
mp 4686 5655 5655
intro 20007
intro 20008
mp 4688 5655 20009
intro 20010
dne 20011
mp 4668 5655 5655
intro 20013
intro 20014
mp 4685 20012 20015
intro 20016
dne 20017
mp 928 20018 7217
intro 20019
gen 20020
gen 20021
mp 4692 20006 20022
intro 20023
imp 1982 89
imp 2101 7369
imp 2626 7391
all 20027
imp 4771 7409
all 20029
all 20030
imp 5131 7436
all 20032
all 20033
all 20034
spec 4655 142 5655
spec 20035 127 20036
spec 20031 17 20037
spec 20028 5 20038
spec 20026 1 20039
imp 11051 89
imp 20041 4749
spec 646 142 5655
spec 20042 51 20043
mp 20025 20044 5655
mp 1884 20040 20045
mp 447 20046 5655
mp 4597 20047 5655
mp 462 20048 5655
mp 1788 20049 5655
mp 451 5655 20050
intro 20051
imp 266 1090
all 20053
all 20054
imp 20055 950
imp 20056 89
imp 20057 89
imp 262 20058
imp 20059 89
imp 20060 89
all 20061
imp 20062 89
imp 20063 89
all 20064
imp 20065 89
imp 266 1900
all 20067
all 20068
imp 20069 950
imp 20070 89
imp 20071 89
imp 262 20072
imp 20073 89
imp 20074 89
all 20075
imp 20076 89
imp 20077 89
all 20078
imp 20079 89
imp 20080 1181
spec 1183 142 5655
spec 20081 1 20082
imp 598 1900
all 20084
all 20085
= 649 10985
imp 20087 89
all 20088
imp 20089 89
+ 10990 142
= 17 20091
imp 20092 89
all 20093
imp 20094 89
imp 20095 89
imp 20090 20096
imp 20097 89
imp 20098 89
imp 20086 20099
imp 20100 89
imp 20101 89
imp 262 20102
imp 20103 89
imp 20104 89
all 20105
imp 20106 89
imp 20107 89
all 20108
imp 20109 89
= 25 0
imp 20111 89
all 20112
imp 20113 89
spec 2178 5 5655
imp 5515 206
imp 2057 20116
= 752 998
imp 20118 89
all 20119
imp 20120 89
imp 20121 89
imp 367 20122
imp 20123 89
imp 20124 89
imp 6336 20125
imp 20126 89
imp 20127 89
all 20128
imp 20129 89
imp 328 20130
imp 2626 20131
imp 20132 89
imp 997 20133
imp 20134 89
imp 20135 89
imp 6321 20136
imp 20137 89
imp 20138 206
imp 2644 20139
all 20140
spec 4660 142 5655
spec 20141 127 20142
spec 20117 17 20143
mp 1982 20144 5655
mp 4597 20145 5655
subst 136 17 0 20146 5655
mp 20114 20115 20147
subst 20110 5 0 20148 5655
mp 20066 20083 20149
subst 1373 1 51 20150 7299
subst 4576 51 1 20151 5655
mp 451 5655 20152
intro 20153
mp 20025 20052 20154
intro 20155
dne 20156
intro 20157
intro 20158
intro 20159
intro 20160
gen 20161
gen 20162
gen 20163
gen 20164
gen 20165
mp 4666 20024 20166
intro 20167
mp 995 5655 5655
intro 20169
intro 20170
mp 1048 5655 20171
intro 20172
dne 20173
mp 994 20174 5655
intro 20175
intro 20176
gen 20177
gen 20178
gen 20179
mp 4661 20168 20180
intro 20181
imp 5515 5507
imp 4563 20183
imp 2101 20184
imp 20138 20130
imp 328 20186
imp 2626 20187
all 20188
spec 1054 142 5655
spec 20189 127 20190
spec 20185 17 20191
mp 1884 20192 5655
mp 447 20193 5655
mp 4597 20194 5655
spec 138 142 6394
imp 1903 1757
imp 20197 89
imp 20198 89
imp 262 20199
imp 20200 89
imp 20201 89
all 20202
imp 20203 89
imp 20204 89
all 20205
imp 20206 89
imp 4354 4049
imp 20208 89
imp 20209 89
imp 262 20210
imp 20211 89
imp 20212 89
all 20213
imp 20214 89
imp 20215 89
all 20216
imp 20217 89
imp 2090 136
imp 20218 20219
imp 5384 20220
imp 4479 20221
imp 2666 3302
imp 20223 89
imp 20224 89
imp 262 20225
imp 20226 89
imp 20227 89
all 20228
imp 20229 89
imp 20230 89
all 20231
imp 20232 89
imp 4236 123
imp 20233 20234
imp 5666 20235
imp 6582 20236
all 20237
imp 18135 1548
imp 20239 89
imp 20240 89
imp 262 20241
imp 20242 89
imp 20243 89
all 20244
imp 20245 89
imp 20246 89
all 20247
imp 20248 89
imp 4837 123
imp 20249 20250
imp 18534 20251
imp 6730 20252
all 20253
all 20254
imp 7112 1851
imp 20256 89
imp 20257 89
imp 262 20258
imp 20259 89
imp 20260 89
all 20261
imp 20262 89
imp 20263 89
all 20264
imp 20265 89
imp 5817 123
imp 20266 20267
imp 147 20268
imp 6888 20269
all 20270
all 20271
all 20272
spec 4571 282 5655
spec 20273 17 20274
spec 20255 127 20275
spec 20238 5 20276
spec 20222 1 20277
spec 15268 282 15269
mp 15266 20279 18990
mp 2101 20280 5655
mp 4894 20278 20281
mp 4621 20282 5655
mp 20207 20283 5655
mp 1998 20284 5655
mp 123 20196 20285
mp 4576 20286 5655
intro 20287
mp 4580 5655 5655
intro 20289
intro 20290
mp 4582 5655 20291
intro 20292
dne 20293
mp 4580 20288 20294
intro 20295
mp 4576 5655 5655
intro 20297
intro 20298
mp 4582 5655 20299
intro 20300
dne 20301
mp 4576 20296 20302
intro 20303
mp 4583 5655 5655
intro 20305
intro 20306
mp 4585 5655 20307
intro 20308
dne 20309
mp 4583 20304 20310
intro 20311
mp 1998 5655 5655
intro 20313
intro 20314
mp 4585 5655 20315
intro 20316
dne 20317
mp 1998 20312 20318
intro 20319
mp 4586 20320 5655
mp 7387 5655 20321
intro 20322
gen 20323
mp 4588 20195 20324
intro 20325
dne 20326
intro 20327
intro 20328
intro 20329
intro 20330
intro 20331
gen 20332
gen 20333
gen 20334
gen 20335
gen 20336
mp 4656 20182 20337
intro 20338
imp 1467 89
imp 4601 89
imp 20341 451
spec 1058 17 5655
spec 20342 5 20343
imp 1914 5855
imp 1243 20345
imp 7365 20346
imp 4563 20347
imp 2101 20348
imp 5502 5873
imp 7339 20350
imp 7383 20351
imp 4894 20352
imp 2626 20353
all 20354
imp 6336 6031
imp 1467 20356
imp 7405 20357
imp 4479 20358
imp 4771 20359
all 20360
all 20361
imp 5343 4601
imp 1467 20363
imp 7432 20364
imp 447 20365
imp 5131 20366
all 20367
all 20368
all 20369
spec 4610 142 5655
spec 20370 127 20371
spec 20362 17 20372
spec 20355 5 20373
spec 20349 1 20374
mp 1884 20375 5655
spec 15259 1 15260
spec 15258 127 20377
imp 1914 332
imp 5502 332
all 20380
spec 1238 142 5655
spec 15268 142 15269
mp 15266 20383 18990
mp 1884 20384 5655
mp 4563 20382 20385
spec 20381 5 20386
spec 20379 1 20387
mp 1788 20388 5655
mp 332 20378 20389
mp 451 20390 5655
mp 447 20376 20391
mp 4597 20392 5655
mp 1467 20393 5655
mp 1788 20394 5655
mp 4601 7351 20395
mp 451 20396 5655
mp 7334 7335 20397
intro 20398
mp 20340 20344 20399
intro 20400
intro 20401
intro 20402
intro 20403
gen 20404
gen 20405
gen 20406
gen 20407
gen 20408
mp 4646 20339 20409
intro 20410
+ 8059 1
= 20412 8071
imp 20413 89
all 20414
imp 20415 89
= 19 150
imp 20417 89
all 20418
imp 20419 89
imp 20420 462
spec 181 1 5655
spec 180 5 20422
spec 20421 17 20423
= 174 8071
imp 20425 89
all 20426
imp 20427 89
= 20412 150
imp 20429 89
all 20430
imp 20431 89
+ 15703 1
= 20433 148
imp 20434 89
all 20435
imp 20436 89
= 149 5
imp 20438 89
all 20439
imp 20440 89
= 20433 5
imp 20442 89
all 20443
imp 20444 89
imp 20441 20445
imp 20437 20446
= 15846 17
imp 20448 89
all 20449
imp 20450 89
= 15846 5
imp 20452 89
all 20453
imp 20454 89
imp 123 20455
imp 20451 20456
all 20457
spec 140 42 5655
spec 20458 25 20459
spec 20447 8069 20460
= 42 25
imp 8060 20445
spec 125 42 5655
spec 20463 25 20464
= 1 150
refl 25
law 20467
subst 20466 25 42 16608 20468
mp 20462 20465 20469
mp 20432 20461 20470
= 143 8071
imp 20472 89
all 20473
imp 20474 89
= 149 282
imp 20476 89
all 20477
imp 20478 89
imp 7662 20441
imp 20479 20480
+ 1469 1
= 20482 17
imp 20483 89
all 20484
imp 20485 89
= 20482 5
imp 20487 89
all 20488
imp 20489 89
imp 123 20490
imp 20486 20491
all 20492
spec 140 25 5655
spec 20493 127 20494
spec 20481 8069 20495
mp 4631 20496 5655
= 127 8069
imp 8058 7662
spec 125 127 5655
spec 20499 8069 20500
= 1 2739
mp 4623 5655 5655
intro 20503
intro 20504
mp 4626 5655 20505
intro 20506
dne 20507
= 128 150
imp 20509 89
all 20510
imp 20511 89
= 143 148
imp 20513 89
all 20514
imp 20515 89
imp 20441 722
imp 20516 20517
= 1978 17
imp 20519 89
all 20520
imp 20521 89
imp 123 7662
imp 20522 20523
all 20524
spec 140 17 5655
spec 20525 25 20526
spec 20518 127 20527
= 25 25
spec 20510 1 5655
mp 20529 20530 20468
intro 20531
mp 20512 20528 20532
mp 4631 20533 5655
mp 4621 20508 20534
refl 18
law 20536
subst 20502 18 127 20535 20537
subst 8058 18 8069 8099 20538
mp 20498 20501 20539
mp 20475 20497 20540
mp 20428 20471 20541
mp 20416 20424 20542
intro 20543
intro 20544
gen 20545
gen 20546
gen 20547
gen 20548
mp 4637 20411 20549
intro 20550
imp 1340 89
spec 646 1 5655
spec 645 0 20553
= 184 17
imp 20555 89
all 20556
imp 20557 89
spec 196 5 5655
= 752 142
imp 20560 89
all 20561
imp 20562 89
imp 722 5572
imp 20563 20564
= 649 17
imp 20566 89
all 20567
imp 20568 89
imp 123 4601
imp 20569 20570
all 20571
spec 140 6 5655
spec 20572 17 20573
spec 20565 5 20574
imp 4119 860
all 20576
all 20577
= 1495 4124
imp 20579 89
all 20580
imp 20581 89
+ 4129 282
= 17 20583
imp 20584 89
all 20585
imp 20586 89
imp 20587 89
imp 20582 20588
imp 20589 89
imp 20590 89
imp 20578 20591
imp 20592 89
imp 20593 89
imp 262 20594
imp 20595 89
imp 20596 89
all 20597
imp 20598 89
imp 20599 89
all 20600
imp 20601 89
= 7 51
imp 20603 89
all 20604
imp 20605 89
imp 4119 1013
all 20607
all 20608
imp 20609 4138
imp 20610 89
imp 20611 89
imp 262 20612
imp 20613 89
imp 20614 89
all 20615
imp 20616 89
imp 20617 89
all 20618
imp 20619 89
imp 20620 5572
imp 4119 20621
imp 1141 20622
imp 580 20623
imp 1063 20624
imp 3965 5855
imp 1467 20626
imp 17701 20627
imp 4563 20628
imp 2101 20629
all 20630
all 20631
= 1495 998
imp 20633 89
all 20634
imp 20635 89
imp 20636 89
imp 4576 20637
imp 20638 89
imp 20639 89
imp 2717 20640
imp 20641 89
imp 20642 89
all 20643
imp 20644 89
imp 447 20645
imp 2626 20646
imp 20647 89
imp 1984 20648
imp 20649 89
imp 20650 89
imp 2702 20651
imp 20652 89
imp 5502 4601
imp 1467 20654
imp 20653 20655
imp 447 20656
imp 2626 20657
all 20658
all 20659
all 20660
spec 4610 17 5655
spec 20661 5 20662
spec 20632 1 20663
spec 4607 51 20664
spec 20625 17 20665
mp 990 20666 5655
imp 722 332
imp 447 20668
spec 15259 17 15260
spec 20669 5 20670
spec 15268 17 15269
mp 15266 20672 18990
mp 990 20673 5655
mp 580 20671 20674
mp 132 20675 5655
mp 328 20667 20676
mp 1049 20677 5655
spec 190 1 5655
spec 189 0 20679
mp 1340 20680 5655
mp 20606 20678 20681
spec 4149 17 5655
mp 20602 20682 20683
mp 827 20575 20684
mp 132 20685 5655
mp 20558 20559 20686
intro 20687
mp 20552 20554 20688
intro 20689
intro 20690
intro 20691
gen 20692
gen 20693
gen 20694
mp 4617 20551 20695
intro 20696
+ 1151 1
= 20698 17
imp 20699 89
all 20700
imp 20701 89
* 17 606
= 4937 20703
imp 20704 89
all 20705
imp 20706 89
+ 20703 1
= 20708 5
imp 20709 89
all 20710
imp 20711 89
imp 20712 5873
imp 20707 20713
imp 123 6031
imp 7619 20715
all 20716
* 1 282
spec 140 648 5655
spec 20717 20718 20719
spec 20714 5 20720
mp 4580 20721 5655
= 184 1532
imp 20723 89
all 20724
imp 20725 89
imp 20726 1900
all 20727
all 20728
* 127 777
s 20730
+ 20731 1
s 876
* 20733 5
s 20734
= 20732 20735
imp 20736 89
all 20737
imp 20738 89
* 1 20735
+ 20740 20730
= 17 20741
imp 20742 89
all 20743
imp 20744 89
imp 20745 89
imp 20739 20746
imp 20747 89
imp 20748 89
imp 20729 20749
imp 20750 89
imp 20751 89
imp 262 20752
imp 20753 89
imp 20754 89
all 20755
imp 20756 89
imp 20757 89
all 20758
imp 20759 89
= 184 1496
imp 20761 89
all 20762
imp 20763 89
imp 20764 2076
all 20765
all 20766
* 142 810
s 20768
+ 20769 1
s 1930
* 20771 5
s 20772
= 20770 20773
imp 20774 89
all 20775
imp 20776 89
* 1 20773
+ 20778 20768
= 17 20779
imp 20780 89
all 20781
imp 20782 89
imp 20783 89
imp 20777 20784
imp 20785 89
imp 20786 89
imp 20767 20787
imp 20788 89
imp 20789 89
imp 262 20790
imp 20791 89
imp 20792 89
all 20793
imp 20794 89
imp 20795 89
all 20796
imp 20797 89
imp 4365 20712
imp 20798 20799
imp 5379 20800
imp 4479 20801
imp 3671 2663
all 20803
all 20804
= 649 3677
imp 20806 89
all 20807
imp 20808 89
+ 3682 142
= 17 20810
imp 20811 89
all 20812
imp 20813 89
imp 20814 89
imp 20809 20815
imp 20816 89
imp 20817 89
imp 20805 20818
imp 20819 89
imp 20820 89
imp 262 20821
imp 20822 89
imp 20823 89
all 20824
imp 20825 89
imp 20826 89
all 20827
imp 20828 89
imp 2677 123
imp 20829 20830
imp 5661 20831
imp 6582 20832
all 20833
= 3015 127
imp 20835 89
all 20836
imp 20837 89
= 184 3205
imp 20839 89
all 20840
imp 20841 89
imp 20842 4787
all 20843
all 20844
s 1496
* 20846 5
s 20847
= 649 20848
imp 20849 89
all 20850
imp 20851 89
* 1 20848
+ 20853 142
= 17 20854
imp 20855 89
all 20856
imp 20857 89
imp 20858 89
imp 20852 20859
imp 20860 89
imp 20861 89
imp 20845 20862
imp 20863 89
imp 20864 89
imp 262 20865
imp 20866 89
imp 20867 89
all 20868
imp 20869 89
imp 20870 89
all 20871
imp 20872 89
imp 20873 20250
imp 20838 20874
imp 6730 20875
all 20876
all 20877
spec 20273 386 20274
spec 20878 17 20879
spec 20834 20718 20880
spec 20802 5 20881
mp 4894 20882 20281
mp 1243 20883 5655
* 127 810
s 20885
+ 20886 1
= 20887 20773
imp 20888 89
all 20889
imp 20890 89
+ 20778 20885
= 17 20892
imp 20893 89
all 20894
imp 20895 89
imp 20896 89
imp 20891 20897
imp 20898 89
imp 20899 89
imp 20767 20900
imp 20901 89
imp 20902 89
imp 262 20903
imp 20904 89
imp 20905 89
all 20906
imp 20907 89
imp 20908 89
all 20909
imp 20910 89
imp 2090 20911
imp 880 2663
all 20913
all 20914
* 127 1524
s 20916
+ 20917 1
= 20918 889
imp 20919 89
all 20920
imp 20921 89
+ 894 20916
= 17 20923
imp 20924 89
all 20925
imp 20926 89
imp 20927 89
imp 20922 20928
imp 20929 89
imp 20930 89
imp 20915 20931
imp 20932 89
imp 20933 89
imp 262 20934
imp 20935 89
imp 20936 89
all 20937
imp 20938 89
imp 20939 89
all 20940
imp 20941 89
imp 6336 20942
all 20943
spec 917 282 5655
spec 20944 127 20945
spec 20912 1 20946
mp 1998 20947 5655
mp 20760 20884 20948
mp 20207 20949 5655
mp 20702 20722 20950
intro 20951
mp 4580 20952 20294
intro 20953
mp 4576 20954 20302
intro 20955
mp 4583 20956 20310
intro 20957
mp 1998 20958 20318
intro 20959
mp 4586 20960 5655
mp 7339 5655 20961
intro 20962
gen 20963
mp 4588 20195 20964
intro 20965
dne 20966
intro 20967
intro 20968
intro 20969
intro 20970
intro 20971
gen 20972
gen 20973
gen 20974
gen 20975
gen 20976
mp 4611 20697 20977
intro 20978
imp 1929 10931
imp 20980 89
imp 20981 89
imp 262 20982
imp 20983 89
imp 20984 89
all 20985
imp 20986 89
imp 20987 89
all 20988
imp 20989 89
imp 1998 1401
imp 20990 20991
imp 4976 20992
imp 3624 1548
imp 20994 89
imp 20995 89
imp 262 20996
imp 20997 89
imp 20998 89
all 20999
imp 21000 89
imp 21001 89
all 21002
imp 21003 89
imp 2090 1739
imp 21004 21005
imp 7680 21006
all 21007
imp 1475 2663
all 21009
all 21010
= 649 1498
imp 21012 89
all 21013
imp 21014 89
+ 1503 142
= 17 21016
imp 21017 89
all 21018
imp 21019 89
imp 21020 89
imp 21015 21021
imp 21022 89
imp 21023 89
imp 21011 21024
imp 21025 89
imp 21026 89
imp 262 21027
imp 21028 89
imp 21029 89
all 21030
imp 21031 89
imp 21032 89
all 21033
imp 21034 89
imp 2879 1739
imp 21035 21036
imp 18469 21037
all 21038
all 21039
imp 4790 1851
imp 21041 89
imp 21042 89
imp 262 21043
imp 21044 89
imp 21045 89
all 21046
imp 21047 89
imp 21048 89
all 21049
imp 21050 89
imp 4837 1739
imp 21051 21052
imp 147 21053
all 21054
all 21055
all 21056
spec 1869 142 5655
spec 21057 127 21058
spec 21040 17 21059
spec 21008 5 21060
spec 20993 1 21061
mp 147 21062 5655
mp 1862 21063 5655
mp 1120 21064 5655
mp 1739 17592 21065
spec 9132 1 9133
imp 1998 332
mp 4563 20382 5655
spec 20381 17 21069
spec 21068 1 21070
mp 1120 21071 5655
mp 332 21067 21072
mp 7208 21073 17622
intro 21074
mp 207 21066 21075
intro 21076
intro 21077
intro 21078
intro 21079
gen 21080
gen 21081
gen 21082
gen 21083
gen 21084
mp 4572 20979 21085
intro 21086
imp 375 367
spec 221 5 5655
spec 21088 1 21089
mp 215 21090 5655
imp 4621 459
imp 147 206
imp 21093 89
imp 21092 21094
imp 21095 89
imp 21096 89
all 21097
imp 21098 89
spec 21097 1 5655
intro 5655
mp 4550 5655 21101
mp 132 5655 5655
intro 21103
dne 21104
intro 21105
mp 4551 21102 21106
intro 21107
mp 4554 21100 21108
intro 21109
mp 21099 5655 21110
intro 21111
gen 21112
mp 218 21091 21113
intro 21114
dne 21115
mp 4557 5655 21116
intro 21117
= 19747 5
imp 219 21119
imp 123 928
imp 21121 89
imp 21120 21122
imp 21123 89
spec 4555 0 5655
+ 5 0
= 21126 1
spec 229 1 5655
spec 228 5 21128
mp 219 21129 5655
mp 123 21130 5655
add0 1
law 21132
subst 21127 1 5 21131 21133
intro 21134
mp 21120 5655 21135
mp 21121 21136 19734
intro 21137
mp 21124 21125 21138
intro 21139
mp 4557 5655 21140
intro 21141
mp 215 21118 21142
intro 21143
dne 21144
gen 21145
gen 21146
mp 4559 21087 21147
intro 21148
s 4533
+ 21150 1
= 21151 5
imp 21152 89
all 21153
imp 21154 89
imp 21155 89
s 14059
+ 21157 1
= 21158 5
imp 21159 89
all 21160
imp 21161 89
imp 21162 89
= 8 14059
imp 21164 89
all 21165
imp 21166 89
imp 21163 21167
s 18
spec 1058 21169 5655
spec 21168 1 21170
= 4937 599
imp 21172 89
all 21173
imp 21174 89
spec 196 282 5655
* 606 21150
+ 21177 1
= 21178 599
imp 21179 89
all 21180
imp 21181 89
= 4937 21177
imp 21183 89
all 21184
imp 21185 89
* 777 21157
= 3015 21187
imp 21188 89
all 21189
imp 21190 89
+ 21187 1
= 21192 5
imp 21193 89
all 21194
imp 21195 89
imp 21196 6031
imp 21191 21197
= 4842 17
imp 21199 89
all 21200
imp 21201 89
imp 123 7140
imp 21202 21203
all 21204
s 21169
* 599 21206
spec 140 650 5655
spec 21205 21207 21208
spec 21198 282 21209
s 4481
+ 21211 1
= 21212 21177
imp 21213 89
all 21214
imp 21215 89
= 4937 21211
imp 21217 89
all 21218
imp 21219 89
s 3148
= 3015 21221
imp 21222 89
all 21223
imp 21224 89
+ 21221 1
= 21226 5
imp 21227 89
all 21228
imp 21229 89
imp 21230 6031
imp 21225 21231
spec 21205 21157 21208
spec 21232 21207 21233
= 2640 5
imp 21235 89
all 21236
imp 21237 89
= 3015 6
imp 21239 89
all 21240
imp 21241 89
imp 21238 21242
spec 190 282 5655
spec 21243 14059 21244
mp 4485 21245 5655
mp 21220 21234 21246
+ 650 648
+ 21248 1
= 21249 21177
imp 21250 89
all 21251
imp 21252 89
= 21212 21248
imp 21254 89
all 21255
imp 21256 89
+ 876 650
= 21226 21258
imp 21259 89
all 21260
imp 21261 89
+ 21258 1
= 21263 5
imp 21264 89
all 21265
imp 21266 89
imp 21267 21230
imp 21262 21268
s 2754
+ 21270 1
= 21271 17
imp 21272 89
all 21273
imp 21274 89
= 21271 5
imp 21276 89
all 21277
imp 21278 89
imp 123 21279
imp 21275 21280
all 21281
+ 648 386
spec 140 21157 5655
spec 21282 21283 21284
spec 21269 21207 21285
= 21157 21283
= 21211 1
imp 21288 21230
spec 125 21157 5655
spec 21289 21283 21290
+ 51 16503
= 1 21248
= 21248 1
+ 51 127
+ 16556 21295
+ 51 282
+ 21297 16556
= 21298 1
+ 142 21295
+ 51 21300
+ 282 16556
+ 51 21302
= 21303 319
= 21302 1
+ 51 8022
+ 51 4480
= 21307 319
refl 21306
law 21309
subst 21308 8022 16276 16477 21310
spec 16403 127 16409
subst 21305 21306 16503 21311 21312
refl 21301
law 21314
subst 21304 21300 16503 21313 21315
+ 21297 1
= 21317 16402
+ 16291 1
= 21319 16512
all 21320
spec 23 51 5655
spec 21321 142 21322
spec 21318 21295 21323
subst 21299 21301 21292 21316 21324
+ 16556 386
+ 21297 648
= 21327 21317
= 648 1
+ 127 51
= 143 15938
spec 15 127 5655
spec 21331 51 21332
= 1 16559
= 16559 1
+ 127 0
s 21336
+ 142 0
s 21338
= 21339 208
add0 127
law 21341
refl 21337
law 21343
subst 21340 21336 127 21342 21344
addS 127 0
law 21346
subst 21335 21337 386 21345 21347
refl 21330
law 21349
subst 21334 21330 386 21348 21350
subst 21329 21330 21295 21333 21351
refl 21326
law 21353
subst 21328 386 21295 21352 21354
+ 1 648
= 21248 21356
= 650 1
= 1 16561
= 16561 1
+ 282 0
s 21361
= 21362 208
add0 142
law 21364
refl 21339
law 21366
subst 21363 21338 142 21365 21367
addS 142 0
law 21369
subst 21360 21339 648 21368 21370
refl 16559
law 21372
subst 21359 16559 648 21371 21373
subst 21358 16559 16556 16564 21374
refl 21283
law 21376
subst 21357 648 16556 21375 21377
subst 21294 21326 21296 21355 21378
subst 21294 21296 21292 21325 21379
subst 21293 21283 21292 21380 21377
+ 16503 51
+ 16506 51
= 21383 1
+ 51 16553
+ 51 16554
= 21386 319
refl 21385
law 21388
subst 21387 16553 16503 16570 21389
+ 16506 1
+ 51 16415
= 21391 21392
spec 21321 16276 21322
spec 21393 51 21394
subst 21384 21385 21292 21390 21395
s 16503
= 1 21383
+ 16503 0
s 21399
+ 16506 0
s 21401
= 21402 208
add0 16503
law 21404
refl 21400
law 21406
subst 21403 21399 16503 21405 21407
addS 16503 0
law 21409
subst 21384 21400 21397 21408 21410
refl 21382
law 21412
subst 21398 21382 21397 21411 21413
= 21211 208
refl 21157
law 21416
subst 21415 14059 16503 16594 21417
subst 21288 21397 21382 21414 21418
subst 21288 21382 21292 21396 21419
subst 21288 21292 21283 21381 21420
mp 21287 21291 21421
mp 21257 21286 21422
* 606 386
* 606 183
+ 21424 21425
+ 21426 1
= 21427 21177
imp 21428 89
all 21429
imp 21430 89
= 21249 21426
imp 21432 89
all 21433
imp 21434 89
* 777 648
* 777 386
+ 21436 21437
= 21263 21438
imp 21439 89
all 21440
imp 21441 89
+ 21438 1
= 21443 5
imp 21444 89
all 21445
imp 21446 89
imp 21447 21267
imp 21442 21448
+ 1930 876
+ 21450 1
= 21451 17
imp 21452 89
all 21453
imp 21454 89
= 21451 5
imp 21456 89
all 21457
imp 21458 89
imp 123 21459
imp 21455 21460
all 21461
* 599 183
* 599 6
+ 21463 21464
spec 140 21283 5655
spec 21462 21465 21466
spec 21449 21207 21467
= 649 21425
imp 21469 89
all 21470
imp 21471 89
= 1495 21424
imp 21473 89
all 21474
imp 21475 89
= 4937 21436
imp 21477 89
all 21478
imp 21479 89
+ 21436 5
= 21263 21481
imp 21482 89
all 21483
imp 21484 89
imp 5855 21485
imp 21480 21486
* 810 650
= 3015 21488
imp 21489 89
all 21490
imp 21491 89
+ 1930 17
+ 21493 1
+ 21488 5
= 21494 21495
imp 21496 89
all 21497
imp 21498 89
imp 123 21499
imp 21492 21500
all 21501
= 4842 127
imp 21503 89
all 21504
imp 21505 89
+ 1532 17
+ 21507 1
= 21508 150
imp 21509 89
all 21510
imp 21511 89
imp 123 21512
imp 21506 21513
all 21514
all 21515
spec 159 648 5655
spec 21516 21463 21517
spec 21502 386 21518
spec 21487 21464 21519
= 18944 599
imp 21521 89
imp 17776 21522
imp 21523 89
imp 21524 89
all 21525
imp 21526 89
imp 6582 21527
imp 21528 89
imp 6578 21529
imp 21530 89
* 777 6
= 4937 21532
imp 21533 89
all 21534
imp 21535 89
imp 21531 21536
imp 6582 21537
= 2190 606
imp 21539 89
imp 510 21540
imp 21541 89
imp 21542 89
all 21543
imp 21544 89
imp 328 21545
imp 21546 89
imp 997 21547
imp 21548 89
= 3015 4451
imp 21550 89
all 21551
imp 21552 89
imp 21549 21553
imp 328 21554
all 21555
spec 4459 142 5655
spec 21556 599 21557
spec 21538 17 21558
mp 4479 21559 5655
mp 4504 21560 5655
mp 21476 21520 21561
= 18944 282
imp 21563 89
imp 17776 21564
imp 21565 89
imp 21566 89
all 21567
imp 21568 89
imp 6582 21569
imp 21570 89
imp 6578 21571
imp 21572 89
= 1495 21532
imp 21574 89
all 21575
imp 21576 89
imp 21573 21577
imp 6582 21578
= 2190 599
imp 21580 89
imp 510 21581
imp 21582 89
imp 21583 89
all 21584
imp 21585 89
imp 328 21586
imp 21587 89
imp 997 21588
imp 21589 89
= 4937 4451
imp 21591 89
all 21592
imp 21593 89
imp 21590 21594
imp 328 21595
all 21596
spec 4459 127 5655
spec 21597 599 21598
spec 21579 5 21599
mp 4479 21600 5655
mp 4518 21601 5655
mp 21472 21562 21602
mp 21435 21468 21603
= 21465 21207
= 21426 1
imp 21606 21447
spec 125 21465 5655
spec 21607 21207 21608
* 17 599
+ 599 599
+ 21610 21611
+ 1151 21612
= 1 21177
= 21177 1
+ 51 8069
+ 51 21616
* 599 21617
+ 51 8071
+ 51 21619
* 606 21620
= 21621 1
+ 21610 599
+ 1151 21623
+ 599 21624
* 127 606
+ 21626 606
+ 20703 21627
+ 606 21628
= 21629 1
+ 599 21623
+ 1151 21631
+ 606 21627
+ 20703 21633
= 21634 20708
+ 21626 1
+ 606 21636
+ 21626 2640
= 21637 21638
+ 777 8
+ 5 4762
= 21640 21641
all 21642
spec 34 599 5655
spec 21643 21610 21644
spec 21639 599 21645
refl 21632
law 21647
subst 21635 21631 21612 21646 21648
+ 606 20708
+ 20703 2640
= 21650 21651
spec 21643 1151 21644
spec 21652 21623 21653
subst 21630 21632 21613 21649 21654
* 599 51
* 599 21616
+ 21656 21657
* 606 51
* 606 21619
+ 21659 21660
= 21661 1
+ 599 21657
+ 606 21660
= 21664 2640
= 21660 1
+ 1151 21610
+ 599 21667
+ 20703 21626
+ 606 21669
= 21670 1
+ 599 21610
+ 1151 21672
+ 606 21626
+ 20703 21674
= 21675 20708
spec 15088 21610 15089
refl 21673
law 21678
subst 21676 21672 21623 21677 21679
spec 21652 21610 21653
subst 21671 21673 21624 21680 21681
* 599 8069
+ 21656 21683
* 606 8071
+ 21659 21685
= 21686 1
+ 599 21683
+ 606 21685
= 21689 2640
= 21685 1
* 599 17
+ 18552 21692
+ 4506 4492
= 21694 1
+ 1151 21692
+ 20703 4492
= 21697 20708
* 1 606
= 2685 21699
spec 66 599 5655
spec 21700 17 21701
refl 21696
law 21703
subst 21698 21692 21610 21702 21704
+ 1 4492
= 21694 21706
spec 21700 5 21701
refl 21693
law 21709
subst 21707 18552 1151 21708 21710
subst 21695 21696 21667 21705 21711
* 606 25
+ 4506 2685
= 21713 21714
* 777 8
+ 18943 5718
= 21716 21717
all 21718
spec 74 599 5655
spec 21719 5 21720
spec 21715 17 21721
subst 21691 21693 21667 21712 21722
refl 21688
law 21724
subst 21690 21683 21667 21723 21725
+ 1 21685
= 21686 21727
spec 53 599 5655
refl 21684
law 21730
subst 21728 21656 599 21729 21731
subst 21687 21688 21668 21726 21732
* 606 319
+ 21659 2685
= 21734 21735
spec 21719 51 21720
spec 21736 8069 21737
subst 21666 21684 21668 21733 21738
subst 21666 21668 21624 21682 21739
refl 21663
law 21741
subst 21665 21657 21624 21740 21742
+ 1 21660
= 21661 21744
refl 21658
law 21746
subst 21745 21656 599 21729 21747
subst 21662 21663 21625 21743 21748
spec 21736 21616 21737
subst 21622 21658 21625 21749 21750
subst 21622 21625 21613 21655 21751
= 21177 2685
= 21150 1
+ 21616 51
+ 21619 51
= 21756 1
+ 8069 51
+ 51 21758
+ 8071 51
+ 51 21760
= 21761 319
= 21760 1
+ 51 17
+ 5 21764
spec 16317 17 16318
+ 5 17680
+ 17 21330
= 21768 25
spec 8097 51 8098
refl 21767
law 21771
subst 21769 17680 21764 21770 21772
spec 12929 51 12930
subst 21763 21767 21765 21773 21774
subst 21763 21765 21616 21766 21775
refl 21759
law 21777
subst 21762 21758 21616 21776 21778
+ 21619 1
+ 51 12927
= 21780 21781
spec 21321 8069 21322
spec 21782 51 21783
subst 21757 21759 21617 21779 21784
s 21616
= 1 21756
+ 21616 0
s 21788
+ 21619 0
s 21790
= 21791 208
add0 21616
law 21793
refl 21789
law 21795
subst 21792 21788 21616 21794 21796
addS 21616 0
law 21798
subst 21757 21789 21786 21797 21799
refl 21755
law 21801
subst 21787 21755 21786 21800 21802
= 21150 208
= 4533 1
s 8069
= 1 21760
+ 8069 0
s 21808
+ 8071 0
s 21810
= 21811 208
add0 8069
law 21813
refl 21809
law 21815
subst 21812 21808 8069 21814 21816
addS 8069 0
law 21818
subst 21763 21809 21806 21817 21819
refl 21758
law 21821
subst 21807 21758 21806 21820 21822
= 4533 208
refl 21169
law 21825
subst 21824 18 8069 8099 21826
subst 21805 21806 21758 21823 21827
subst 21805 21758 21616 21776 21828
refl 21206
law 21830
subst 21804 21169 21616 21829 21831
subst 21754 21786 21755 21803 21832
subst 21754 21755 21617 21785 21833
refl 21207
law 21835
subst 21753 21206 21617 21834 21836
subst 21615 21618 21613 21752 21837
subst 21614 21207 21613 21838 21836
+ 1151 599
+ 21623 21840
+ 20703 606
+ 21627 21842
= 21843 1
+ 1151 21611
+ 21610 21845
+ 21626 20708
+ 20703 21636
= 21847 21848
* 142 777
+ 21850 8
+ 21850 1
+ 5 21852
= 21851 21853
all 21854
spec 34 21610 5655
spec 21855 1151 21856
spec 21849 21611 21857
+ 599 21840
+ 21610 21859
+ 606 21842
+ 21626 21861
= 21862 21636
spec 21652 599 21653
refl 21860
law 21865
subst 21863 21859 21845 21864 21866
+ 21627 1
= 21868 21638
+ 21850 5
+ 21870 1
= 21871 21851
all 21872
spec 23 21610 5655
spec 21873 599 21874
spec 21869 21840 21875
subst 21844 21860 21846 21867 21876
subst 21844 21846 21613 21858 21877
+ 21623 21464
+ 21627 21425
= 21880 21868
= 21425 1
* 599 16291
* 606 21764
= 21884 1
+ 599 1151
spec 15088 1151 15089
+ 21656 18552
+ 21659 4506
= 21889 1
+ 599 18552
+ 606 4506
= 21892 2640
refl 21891
law 21894
subst 21893 18552 1151 21708 21895
+ 1 4506
= 21889 21897
refl 21888
law 21899
subst 21898 21656 599 21729 21900
subst 21890 21891 21886 21896 21901
spec 21736 5 21737
subst 21885 21888 21886 21902 21903
subst 21885 21886 21840 21887 21904
= 21425 2685
= 183 1
= 17680 1
s 21126
+ 17 0
s 21910
= 21911 208
add0 5
law 21913
refl 21909
law 21915
subst 21912 21126 5 21914 21916
addS 5 0
law 21918
subst 21908 21909 6 21917 21919
subst 17681 16283 6 21920 17686
subst 21907 16283 16291 17684 21921
refl 21464
law 21923
subst 21906 6 16291 21922 21924
subst 21882 21883 21840 21905 21925
refl 21879
law 21927
subst 21881 21464 21840 21926 21928
+ 1 21425
= 21426 21930
= 21424 1
* 599 21764
* 606 21295
= 21934 1
+ 21656 21692
+ 21659 4492
= 21937 1
+ 599 21692
+ 606 4492
= 21940 2640
refl 21939
law 21942
subst 21941 21692 21610 21702 21943
= 21937 21706
refl 21936
law 21946
subst 21945 21656 599 21729 21947
subst 21938 21939 21672 21944 21948
spec 21736 17 21737
subst 21935 21936 21672 21949 21950
subst 21935 21672 21623 21677 21951
= 21424 2685
= 386 1
= 1 21330
= 21330 1
= 21337 208
add0 17
law 21958
refl 21911
law 21960
subst 21957 21910 17 21959 21961
addS 17 0
law 21963
subst 21956 21911 183 21962 21964
refl 17680
law 21966
subst 21955 17680 183 21965 21967
subst 21954 17680 21764 21770 21968
refl 21463
law 21970
subst 21953 183 21764 21969 21971
subst 21932 21933 21623 21952 21972
refl 21465
law 21974
subst 21931 21463 21623 21973 21975
subst 21606 21879 21841 21929 21976
subst 21606 21841 21613 21878 21977
subst 21606 21613 21207 21839 21978
mp 21605 21609 21979
mp 21431 21604 21980
mp 21253 21423 21981
mp 21216 21247 21982
mp 21186 21210 21983
imp 21155 21182
imp 21182 21155
imp 21986 89
imp 21985 21987
= 18931 606
imp 21989 89
imp 17776 21990
imp 21991 89
imp 21992 89
all 21993
imp 21994 89
imp 6582 21995
imp 21996 89
imp 8545 21997
imp 21998 89
= 18944 606
imp 22000 89
all 22001
imp 22002 89
imp 219 22003
imp 22003 219
imp 22005 89
imp 22004 22006
imp 22007 89
imp 21999 22008
imp 6582 22009
* 810 17
+ 22011 1
= 22012 777
imp 22013 89
imp 17820 22014
imp 22015 89
imp 22016 89
all 22017
imp 22018 89
imp 6730 22019
imp 22020 89
imp 8725 22021
imp 22022 89
* 810 5
+ 22024 1
= 22025 777
imp 22026 89
all 22027
imp 22028 89
imp 219 22029
imp 22029 219
imp 22031 89
imp 22030 22032
imp 22033 89
imp 22023 22034
imp 6730 22035
all 22036
= 2384 810
imp 22038 89
imp 2383 22039
imp 22040 89
imp 22041 89
all 22042
imp 22043 89
imp 580 22044
imp 22045 89
imp 1070 22046
imp 22047 89
= 4402 810
imp 22049 89
all 22050
imp 22051 89
imp 219 22052
imp 22052 219
imp 22054 89
imp 22053 22055
imp 22056 89
imp 22048 22057
imp 580 22058
all 22059
all 22060
spec 4474 282 5655
spec 22061 599 22062
spec 22037 1 22063
spec 22010 21206 22064
mp 4479 22065 5655
mp 4532 22066 5655
mp 21985 5655 5655
intro 22068
intro 22069
mp 21988 22067 22070
intro 22071
dne 22072
mp 21155 22073 5655
mp 21182 21984 22074
mp 21175 21176 22075
intro 22076
mp 21156 21171 22077
intro 22078
intro 22079
intro 22080
intro 22081
intro 22082
gen 22083
gen 22084
gen 22085
gen 22086
gen 22087
gen 22088
gen 22089
mp 4549 21149 22090
intro 22091
all 2386
imp 22093 89
= 4402 436
imp 22095 89
all 22096
imp 22097 89
= 162 2414
imp 22099 89
all 22100
imp 22101 89
+ 2414 1
= 22103 5
imp 22104 89
all 22105
imp 22106 89
= 162 5
imp 22108 89
all 22109
imp 22110 89
imp 22107 22111
imp 22102 22112
= 4977 17
imp 22114 89
all 22115
imp 22116 89
= 4977 5
imp 22118 89
all 22119
imp 22120 89
imp 123 22121
imp 22117 22122
all 22123
spec 140 70 5655
spec 22124 69 22125
spec 22113 127 22126
= 162 2321
imp 22128 89
all 22129
imp 22130 89
imp 123 22131
imp 19008 22132
* 282 17
+ 22134 1
= 22135 2289
imp 22136 89
all 22137
imp 22138 89
imp 123 22139
imp 19054 22140
all 22141
+ 21692 1
= 22143 163
imp 22144 89
all 22145
imp 22146 89
imp 123 22147
imp 18534 22148
all 22149
all 22150
spec 172 17 5655
spec 22151 17 22152
spec 22142 1 22153
spec 22133 5 22154
mp 19288 22155 19323
mp 219 22156 5655
mp 22098 22127 22157
imp 2428 89
all 22159
imp 22160 89
imp 447 22161
imp 22162 89
imp 19712 22163
imp 22164 89
all 2426
imp 22166 89
imp 22165 22167
all 21581
imp 22169 89
imp 21590 22170
all 22171
spec 4437 127 5655
spec 22172 17 22173
spec 22168 5 22174
mp 2395 22175 5655
mp 22094 22158 22176
intro 22177
mp 4465 5655 22178
= 649 163
imp 22180 89
all 22181
imp 22182 89
= 1495 161
imp 22184 89
all 22185
imp 22186 89
imp 22111 5855
imp 22187 22188
spec 7348 70 7349
spec 22189 127 22190
* 127 183
+ 22192 1
= 22193 163
imp 22194 89
all 22195
imp 22196 89
= 649 22192
imp 22198 89
all 22199
imp 22200 89
* 142 386
= 1495 22202
imp 22203 89
all 22204
imp 22205 89
+ 22202 1
= 22207 5
imp 22208 89
all 22209
imp 22210 89
imp 22211 5855
imp 22206 22212
spec 7348 4451 7349
spec 22213 70 22214
* 142 6
= 1495 22216
imp 22217 89
all 22218
imp 22219 89
imp 22165 22220
imp 447 22221
spec 21597 17 21598
spec 22222 5 22223
mp 580 22224 5655
mp 2395 22225 5655
mp 22201 22215 22226
= 22207 2321
imp 22228 89
all 22229
imp 22230 89
imp 5572 22231
imp 19008 22232
spec 22142 6 22153
spec 22233 1 22234
mp 19288 22235 19323
imp 219 89
spec 645 5 20553
mp 22237 22238 5655
mp 201 22236 22239
mp 22197 22227 22240
mp 22183 22191 22241
mp 4464 22242 5655
mp 7334 7335 22243
intro 22244
dne 22245
intro 22246
mp 4466 22179 22247
intro 22248
intro 22249
intro 22250
gen 22251
gen 22252
gen 22253
gen 22254
mp 4475 22092 22255
intro 22256
mp 2401 5655 5655
intro 22258
intro 22259
mp 2403 5655 22260
intro 22261
dne 22262
mp 328 22263 5655
+ 5 436
s 22265
+ 22266 1
= 22267 22192
imp 22268 89
all 22269
imp 22270 89
= 649 22266
imp 22272 89
all 22273
imp 22274 89
+ 17 2414
s 22276
= 1495 22277
imp 22278 89
all 22279
imp 22280 89
+ 22277 1
= 22282 5
imp 22283 89
all 22284
imp 22285 89
imp 22286 5855
imp 22281 22287
+ 1 69
s 22289
spec 7348 22290 7349
spec 22288 4451 22291
= 386 22290
imp 21329 5855
spec 125 386 5655
spec 22294 22290 22295
= 648 208
= 532 1
+ 1 1341
= 1 22265
= 22265 8
= 341 1223
spec 66 17 5655
spec 22302 5 22303
refl 22289
law 22305
subst 22301 69 1341 22304 22306
subst 22300 22289 22299 22307 22306
+ 1341 1
+ 2542 1
+ 1 2542
= 22310 22311
spec 15 1341 5655
spec 22312 1 22313
= 532 13
refl 2190
law 22316
subst 22315 69 1341 22304 22317
subst 22298 22309 22299 22314 22318
subst 22298 22299 22289 22308 22319
= 1 532
subst 22321 2190 127 5655 22317
subst 8058 2190 22289 22320 22322
refl 386
law 22324
subst 22297 127 22289 22323 22325
mp 22293 22296 22326
mp 22275 22292 22327
+ 127 436
+ 22329 1
= 22330 22192
imp 22331 89
all 22332
imp 22333 89
= 22267 22329
imp 22335 89
all 22336
imp 22337 89
+ 142 2414
= 22282 22339
imp 22340 89
all 22341
imp 22342 89
+ 22339 1
= 22344 5
imp 22345 89
all 22346
imp 22347 89
imp 22348 22286
imp 22343 22349
+ 127 2742
s 22351
+ 22352 1
= 22353 17
imp 22354 89
all 22355
imp 22356 89
= 22353 5
imp 22358 89
all 22359
imp 22360 89
imp 123 22361
imp 22357 22362
all 22363
+ 17 69
spec 140 22290 5655
spec 22364 22365 22366
spec 22350 4451 22367
= 2384 436
imp 22369 89
all 22370
imp 22371 89
= 22282 16432
imp 22373 89
all 22374
imp 22375 89
imp 22107 22376
imp 2471 22377
+ 4533 1
= 22379 562
imp 22380 89
all 22381
imp 22382 89
imp 123 22383
imp 2413 22384
all 22385
spec 4449 1 5655
spec 4448 17 22387
spec 22386 69 22388
spec 22378 69 22389
mp 510 22390 5655
spec 107 69 5655
mp 22372 22391 22392
mp 22338 22368 22393
= 22365 4451
= 22329 1
imp 22396 22348
spec 125 22365 5655
spec 22397 4451 22398
+ 1341 17
= 1 22192
= 22192 1
* 17 16291
* 127 21764
= 22404 1
+ 17 1341
spec 8097 1341 8098
* 17 51
+ 22408 69
* 127 51
+ 22410 436
= 22411 1
= 22329 128
refl 22365
law 22414
subst 22413 69 1341 22304 22415
+ 1 436
= 22411 22417
spec 53 17 5655
refl 22409
law 22420
subst 22418 22408 17 22419 22421
subst 22412 22365 22406 22416 22422
* 127 319
+ 22410 341
= 22424 22425
* 142 8
+ 2321 1706
= 22427 22428
all 22429
spec 74 17 5655
spec 22430 51 22431
spec 22426 5 22432
subst 22405 22409 22406 22423 22433
subst 22405 22406 22400 22407 22434
= 22192 341
refl 4451
law 22437
subst 22436 6 16291 21922 22438
subst 22402 22403 22400 22435 22439
subst 22401 4451 22400 22440 22438
subst 22396 22406 22400 22407 22416
subst 22396 22400 4451 22441 22442
mp 22395 22399 22443
mp 22334 22394 22444
mp 22271 22328 22445
intro 22446
mp 2191 5655 5655
intro 22448
intro 22449
mp 2193 5655 22450
intro 22451
dne 22452
mp 2191 22447 22453
intro 22454
mp 510 5655 5655
intro 22456
intro 22457
mp 2193 5655 22458
intro 22459
dne 22460
mp 510 22455 22461
intro 22462
mp 2194 22463 5655
mp 22201 5655 22464
intro 22465
gen 22466
mp 2196 22264 22467
intro 22468
dne 22469
intro 22470
intro 22471
gen 22472
gen 22473
gen 22474
mp 4460 22257 22475
intro 22476
+ 648 17
+ 22478 1
= 22479 150
imp 22480 89
all 22481
imp 22482 89
= 4440 22478
imp 22484 89
all 22485
imp 22486 89
s 1469
+ 22488 1
+ 650 127
= 22489 22490
imp 22491 89
all 22492
imp 22493 89
+ 22490 1
= 22495 5
imp 22496 89
all 22497
imp 22498 89
= 22489 5
imp 22500 89
all 22501
imp 22502 89
imp 22499 22503
imp 22494 22504
+ 1801 1
= 22506 17
imp 22507 89
all 22508
imp 22509 89
= 22506 5
imp 22511 89
all 22512
imp 22513 89
imp 123 22514
imp 22510 22515
all 22516
+ 386 5
s 150
spec 140 22519 5655
spec 22517 22518 22520
spec 22505 25 22521
= 22519 22518
= 4439 1
imp 22524 22503
spec 125 22519 5655
spec 22525 22518 22526
= 1 22478
s 143
= 649 22529
spec 11 127 5655
spec 22530 5 22531
refl 22518
law 22533
subst 22528 22518 22519 22532 22534
mp 22523 22527 22535
mp 22487 22522 22536
= 22495 16432
imp 22538 89
all 22539
imp 22540 89
imp 136 22541
imp 5379 22542
+ 876 17
+ 22544 1
= 22545 562
imp 22546 89
all 22547
imp 22548 89
imp 123 22549
imp 5661 22550
all 22551
= 21494 150
imp 22553 89
all 22554
imp 22555 89
imp 123 22556
imp 20838 22557
all 22558
all 22559
spec 159 386 5655
spec 22560 17 22561
spec 22552 5 22562
spec 22543 1 22563
mp 1243 22564 5655
mp 123 22565 5655
mp 22483 22537 22566
intro 22567
intro 22568
gen 22569
gen 22570
gen 22571
gen 22572
mp 4450 22477 22573
intro 22574
imp 2217 89
all 22576
imp 996 3516
= 2224 282
imp 22579 89
all 22580
imp 22581 89
imp 22582 89
imp 466 22583
imp 22584 89
imp 328 22585
imp 22586 89
imp 22578 22587
imp 22588 89
imp 22589 89
all 22590
imp 22591 89
spec 2239 17 5655
spec 22592 5 22593
spec 2386 1 5655
= 22103 282
imp 22596 89
imp 2423 22597
imp 22598 89
imp 22599 89
all 22600
imp 22601 89
imp 447 22602
imp 22603 89
imp 1984 22604
imp 22605 89
imp 1388 3516
+ 1706 5
= 22608 282
imp 22609 89
all 22610
imp 22611 89
imp 22612 89
imp 2383 22613
imp 22614 89
imp 447 22615
imp 22616 89
imp 22607 22617
imp 22618 89
imp 22619 2385
imp 22606 22620
= 22135 599
imp 22622 89
imp 4749 22623
imp 22624 89
imp 22625 89
all 22626
imp 22627 89
imp 4563 22628
imp 22629 89
imp 2121 22630
imp 22631 89
imp 2059 3613
+ 1917 5
= 22634 599
imp 22635 89
all 22636
imp 22637 89
imp 22638 89
imp 2423 22639
imp 22640 89
imp 4563 22641
imp 22642 89
imp 22633 22643
imp 22644 89
imp 22645 2425
imp 22632 22646
all 22647
= 2384 606
imp 22649 89
imp 2383 22650
imp 22651 89
imp 22652 89
all 22653
imp 22654 89
imp 580 22655
imp 22656 89
imp 1070 22657
imp 22658 89
imp 1069 2913
= 2206 606
imp 22661 89
all 22662
imp 22663 89
imp 22664 89
imp 510 22665
imp 22666 89
imp 580 22667
imp 22668 89
imp 22660 22669
imp 22670 89
imp 22671 21580
imp 22659 22672
all 22673
all 22674
spec 2452 127 5655
spec 22675 17 22676
spec 22648 5 22677
spec 22621 1 22678
mp 2395 22679 5655
mp 2217 22680 5655
mp 2191 22595 22681
intro 22682
mp 22094 5655 22683
intro 22684
gen 22685
mp 22577 22594 22686
intro 22687
dne 22688
intro 22689
gen 22690
gen 22691
gen 22692
mp 4438 22575 22693
intro 22694
imp 2638 3516
+ 2103 5
= 22697 282
imp 22698 89
all 22699
imp 22700 89
imp 22701 89
imp 4749 22702
imp 22703 89
imp 4894 22704
imp 22705 89
imp 22696 22706
imp 22707 89
imp 22708 89
all 22709
imp 996 3613
= 2224 599
imp 22712 89
all 22713
imp 22714 89
imp 22715 89
imp 466 22716
imp 22717 89
imp 328 22718
imp 22719 89
imp 22711 22720
imp 22721 89
imp 22722 89
all 22723
imp 22724 89
spec 2239 127 5655
spec 22725 142 22726
= 17 8059
* 2647 1524
= 184 22729
imp 22730 89
all 22731
imp 22732 89
imp 22733 1491
all 22734
all 22735
* 1524 777
s 22737
* 22738 5
s 22739
= 752 22740
imp 22741 89
all 22742
imp 22743 89
* 1 22740
+ 22745 127
= 17 22746
imp 22747 89
all 22748
imp 22749 89
imp 22750 89
imp 22744 22751
imp 22752 89
imp 22753 89
imp 22736 22754
imp 22755 89
imp 22756 89
imp 262 22757
imp 22758 89
imp 22759 89
all 22760
imp 22761 89
imp 22762 89
all 22763
imp 22764 89
imp 7123 3377
imp 22766 89
imp 22767 89
all 22768
imp 22769 89
imp 2820 5828
imp 5131 22771
imp 22772 89
imp 22770 22773
imp 22774 89
imp 22775 89
imp 3364 22776
imp 22777 89
imp 22778 89
imp 7108 22779
imp 22780 89
imp 22781 89
all 22782
imp 22783 89
imp 5781 22784
imp 5844 996
imp 22786 89
imp 22785 22787
imp 22788 89
imp 22789 89
imp 22765 22790
imp 22791 89
imp 22792 89
all 22793
imp 22794 89
imp 22795 89
all 22796
* 3035 1471
= 184 22798
imp 22799 89
all 22800
imp 22801 89
imp 22802 1491
all 22803
all 22804
* 1471 810
s 22806
* 22807 5
s 22808
= 752 22809
imp 22810 89
all 22811
imp 22812 89
* 1 22809
+ 22814 127
= 17 22815
imp 22816 89
all 22817
imp 22818 89
imp 22819 89
imp 22813 22820
imp 22821 89
imp 22822 89
imp 22805 22823
imp 22824 89
imp 22825 89
imp 262 22826
imp 22827 89
imp 22828 89
all 22829
imp 22830 89
imp 22831 89
all 22832
imp 22833 89
imp 22834 3403
imp 22835 89
imp 22836 89
all 22837
imp 22838 89
imp 22839 89
all 22840
imp 22841 89
spec 3412 1797 5655
spec 22842 282 22843
= 127 15703
imp 5786 2059
imp 1528 5803
all 22847
all 22848
imp 22849 3601
imp 22850 89
imp 22851 89
imp 262 22852
imp 22853 89
imp 22854 89
all 22855
imp 22856 89
imp 22857 89
all 22858
imp 22859 89
imp 22860 3377
imp 22861 89
imp 22862 89
all 22863
imp 22864 89
imp 22865 22773
imp 22866 89
imp 22867 89
imp 3621 22868
imp 22869 89
imp 22870 89
imp 22846 22871
imp 22872 89
imp 22873 89
all 22874
imp 22875 89
imp 5781 22876
imp 5844 1388
imp 22878 89
imp 22877 22879
imp 22880 89
imp 22881 89
imp 3612 22882
imp 22883 89
imp 22884 89
all 22885
imp 22886 89
imp 22834 5323
imp 22888 89
imp 22889 89
all 22890
imp 22891 89
imp 6551 3377
imp 22893 89
imp 22894 89
all 22895
imp 22896 89
imp 22897 5210
imp 22898 89
imp 22899 89
imp 3364 22900
imp 22901 89
imp 22902 89
imp 6537 22903
imp 22904 89
imp 22905 89
all 22906
imp 22907 89
imp 5142 22908
imp 22909 6573
imp 22910 89
imp 22911 89
imp 5244 22912
imp 22913 89
imp 22914 89
all 22915
imp 22916 89
imp 22917 15952
imp 22892 22918
* 3064 2647
= 184 22920
imp 22921 89
all 22922
imp 22923 89
imp 22924 1491
all 22925
all 22926
s 22729
* 22928 5
s 22929
= 752 22930
imp 22931 89
all 22932
imp 22933 89
* 1 22930
+ 22935 127
= 17 22936
imp 22937 89
all 22938
imp 22939 89
imp 22940 89
imp 22934 22941
imp 22942 89
imp 22943 89
imp 22927 22944
imp 22945 89
imp 22946 89
imp 262 22947
imp 22948 89
imp 22949 89
all 22950
imp 22951 89
imp 22952 89
all 22953
imp 22954 89
imp 22955 13134
imp 22956 89
imp 22957 89
all 22958
imp 22959 89
imp 6699 3377
imp 22961 89
imp 22962 89
all 22963
imp 22964 89
imp 22965 13033
imp 22966 89
imp 22967 89
imp 3364 22968
imp 22969 89
imp 22970 89
imp 6685 22971
imp 22972 89
imp 22973 89
all 22974
imp 22975 89
imp 6110 22976
imp 22977 6721
imp 22978 89
imp 22979 89
imp 5127 22980
imp 22981 89
imp 22982 89
all 22983
imp 22984 89
imp 22985 15809
imp 22960 22986
all 22987
* 3027 777
= 184 22989
imp 22990 89
all 22991
imp 22992 89
imp 22993 1491
all 22994
all 22995
* 3035 599
s 22997
* 22998 5
s 22999
= 752 23000
imp 23001 89
all 23002
imp 23003 89
* 1 23000
+ 23005 127
= 17 23006
imp 23007 89
all 23008
imp 23009 89
imp 23010 89
imp 23004 23011
imp 23012 89
imp 23013 89
imp 22996 23014
imp 23015 89
imp 23016 89
imp 262 23017
imp 23018 89
imp 23019 89
all 23020
imp 23021 89
imp 23022 89
all 23023
imp 23024 89
imp 23025 13307
imp 23026 89
imp 23027 89
all 23028
imp 23029 89
imp 6857 3377
imp 23031 89
imp 23032 89
all 23033
imp 23034 89
imp 23035 13206
imp 23036 89
imp 23037 89
imp 3364 23038
imp 23039 89
imp 23040 89
imp 6843 23041
imp 23042 89
imp 23043 89
all 23044
imp 23045 89
imp 6213 23046
imp 23047 6879
imp 23048 89
imp 23049 89
imp 1593 23050
imp 23051 89
imp 23052 89
all 23053
imp 23054 89
imp 23055 4393
imp 23030 23056
all 23057
all 23058
spec 4399 599 5655
mp 2637 23060 5655
spec 23059 142 23061
spec 22988 1 23062
spec 22919 17 23063
mp 22795 23064 5655
mp 22887 23065 5655
+ 22729 606
= 184 23067
imp 23068 89
all 23069
imp 23070 89
imp 23071 1491
all 23072
all 23073
+ 22737 282
s 23075
* 23076 5
s 23077
= 752 23078
imp 23079 89
all 23080
imp 23081 89
* 1 23078
+ 23083 127
= 17 23084
imp 23085 89
all 23086
imp 23087 89
imp 23088 89
imp 23082 23089
imp 23090 89
imp 23091 89
imp 23074 23092
imp 23093 89
imp 23094 89
imp 262 23095
imp 23096 89
imp 23097 89
all 23098
imp 23099 89
imp 23100 89
all 23101
imp 23102 89
imp 5786 2638
imp 1475 5803
all 23105
all 23106
imp 23107 5181
imp 23108 89
imp 23109 89
imp 262 23110
imp 23111 89
imp 23112 89
all 23113
imp 23114 89
imp 23115 89
all 23116
imp 23117 89
imp 23118 3377
imp 23119 89
imp 23120 89
all 23121
imp 23122 89
imp 23123 22773
imp 23124 89
imp 23125 89
imp 5149 23126
imp 23127 89
imp 23128 89
imp 23104 23129
imp 23130 89
imp 23131 89
all 23132
imp 23133 89
imp 5781 23134
imp 5844 2059
imp 23136 89
imp 23135 23137
imp 23138 89
imp 23139 89
imp 23103 23140
imp 23141 89
imp 23142 89
all 23143
imp 23144 89
+ 22798 777
= 184 23146
imp 23147 89
all 23148
imp 23149 89
imp 23150 1491
all 23151
all 23152
+ 22806 599
s 23154
* 23155 5
s 23156
= 752 23157
imp 23158 89
all 23159
imp 23160 89
* 1 23157
+ 23162 127
= 17 23163
imp 23164 89
all 23165
imp 23166 89
imp 23167 89
imp 23161 23168
imp 23169 89
imp 23170 89
imp 23153 23171
imp 23172 89
imp 23173 89
imp 262 23174
imp 23175 89
imp 23176 89
all 23177
imp 23178 89
imp 23179 89
all 23180
imp 23181 89
imp 5147 4486
imp 5097 5165
all 23184
all 23185
imp 23186 5116
imp 23187 89
imp 23188 89
imp 262 23189
imp 23190 89
imp 23191 89
all 23192
imp 23193 89
imp 23194 89
all 23195
imp 23196 89
imp 23197 3377
imp 23198 89
imp 23199 89
all 23200
imp 23201 89
imp 23202 5210
imp 23203 89
imp 23204 89
imp 11266 23205
imp 23206 89
imp 23207 89
imp 23183 23208
imp 23209 89
imp 23210 89
all 23211
imp 23212 89
imp 5142 23213
imp 5223 2638
imp 23215 89
imp 23214 23216
imp 23217 89
imp 23218 89
imp 23182 23219
imp 23220 89
imp 23221 89
all 23222
imp 23223 89
imp 22834 22912
imp 23225 89
imp 23226 89
all 23227
imp 23228 89
imp 23229 8058
imp 23224 23230
+ 22920 810
= 184 23232
imp 23233 89
all 23234
imp 23235 89
imp 23236 1491
all 23237
all 23238
s 23067
* 23240 5
s 23241
= 752 23242
imp 23243 89
all 23244
imp 23245 89
* 1 23242
+ 23247 127
= 17 23248
imp 23249 89
all 23250
imp 23251 89
imp 23252 89
imp 23246 23253
imp 23254 89
imp 23255 89
imp 23239 23256
imp 23257 89
imp 23258 89
imp 262 23259
imp 23260 89
imp 23261 89
all 23262
imp 23263 89
imp 23264 89
all 23265
imp 23266 89
imp 23267 13134
imp 23268 89
imp 23269 89
all 23270
imp 23271 89
imp 22955 22980
imp 23273 89
imp 23274 89
all 23275
imp 23276 89
imp 23277 119
imp 23272 23278
all 23279
* 3027 3035
+ 23281 777
= 184 23282
imp 23283 89
all 23284
imp 23285 89
imp 23286 1491
all 23287
all 23288
+ 22798 599
s 23290
* 23291 5
s 23292
= 752 23293
imp 23294 89
all 23295
imp 23296 89
* 1 23293
+ 23298 127
= 17 23299
imp 23300 89
all 23301
imp 23302 89
imp 23303 89
imp 23297 23304
imp 23305 89
imp 23306 89
imp 23289 23307
imp 23308 89
imp 23309 89
imp 262 23310
imp 23311 89
imp 23312 89
all 23313
imp 23314 89
imp 23315 89
all 23316
imp 23317 89
imp 23318 13307
imp 23319 89
imp 23320 89
all 23321
imp 23322 89
= 184 23281
imp 23324 89
all 23325
imp 23326 89
imp 23327 1491
all 23328
all 23329
s 22798
* 23331 5
s 23332
= 752 23333
imp 23334 89
all 23335
imp 23336 89
* 1 23333
+ 23338 127
= 17 23339
imp 23340 89
all 23341
imp 23342 89
imp 23343 89
imp 23337 23344
imp 23345 89
imp 23346 89
imp 23330 23347
imp 23348 89
imp 23349 89
imp 262 23350
imp 23351 89
imp 23352 89
all 23353
imp 23354 89
imp 23355 89
all 23356
imp 23357 89
imp 23358 23050
imp 23359 89
imp 23360 89
all 23361
imp 23362 89
imp 23363 119
imp 23323 23364
all 23365
all 23366
imp 4491 23367
* 5885 810
+ 23369 777
= 184 23370
imp 23371 89
all 23372
imp 23373 89
imp 23374 1491
all 23375
all 23376
* 3064 606
+ 23378 599
s 23379
* 23380 5
s 23381
= 752 23382
imp 23383 89
all 23384
imp 23385 89
* 1 23382
+ 23387 127
= 17 23388
imp 23389 89
all 23390
imp 23391 89
imp 23392 89
imp 23386 23393
imp 23394 89
imp 23395 89
imp 23377 23396
imp 23397 89
imp 23398 89
imp 262 23399
imp 23400 89
imp 23401 89
all 23402
imp 23403 89
imp 23404 89
all 23405
imp 23406 89
imp 23407 17301
imp 23408 89
imp 23409 89
all 23410
imp 23411 89
= 184 23369
imp 23413 89
all 23414
imp 23415 89
imp 23416 1491
all 23417
all 23418
s 23378
* 23420 5
s 23421
= 752 23422
imp 23423 89
all 23424
imp 23425 89
* 1 23422
+ 23427 127
= 17 23428
imp 23429 89
all 23430
imp 23431 89
imp 23432 89
imp 23426 23433
imp 23434 89
imp 23435 89
imp 23419 23436
imp 23437 89
imp 23438 89
imp 262 23439
imp 23440 89
imp 23441 89
all 23442
imp 23443 89
imp 23444 89
all 23445
imp 23446 89
imp 23447 13442
imp 23448 89
imp 23449 89
all 23450
imp 23451 89
imp 23452 119
imp 23412 23453
all 23454
all 23455
imp 17776 23456
all 23457
spec 3950 599 5655
spec 23458 142 23459
spec 23368 5 23460
+ 2685 17
= 23462 599
imp 23463 89
all 23464
imp 23465 89
imp 23466 89
imp 1074 23467
= 5 282
imp 4486 23469
imp 23468 89
imp 4479 23471
imp 23472 89
imp 23470 23473
mp 23472 5655 5655
intro 23475
intro 23476
mp 23474 5655 23477
intro 23478
dne 23479
spec 15268 599 15269
mp 15266 23481 18990
mp 2626 5655 5655
intro 23483
intro 23484
mp 2636 5655 23485
intro 23486
dne 23487
mp 2626 23482 23488
mp 4479 23480 23489
mp 1074 5655 5655
intro 23491
intro 23492
mp 23468 23490 23493
intro 23494
dne 23495
mp 1074 23461 23496
spec 23280 127 23497
spec 23231 1 23498
imp 1660 23219
imp 23500 89
imp 23501 89
all 23502
imp 23503 89
+ 4899 5
+ 17716 17
= 1 23506
imp 23474 89
imp 6577 2913
+ 5718 5
= 23510 606
imp 23511 89
all 23512
imp 23513 89
imp 23514 89
imp 4491 23515
imp 23516 89
imp 6582 23517
imp 23518 89
imp 23509 23519
imp 23520 89
imp 23521 17718
imp 17789 23522
imp 6725 2631
+ 5823 5
= 23525 777
imp 23526 89
all 23527
imp 23528 89
imp 23529 89
imp 17776 23530
imp 23531 89
imp 6730 23532
imp 23533 89
imp 23524 23534
imp 23535 89
imp 23536 22000
imp 22023 23537
all 23538
imp 1069 5775
= 2206 810
imp 23541 89
all 23542
imp 23543 89
imp 23544 89
imp 510 23545
imp 23546 89
imp 580 23547
imp 23548 89
imp 23540 23549
imp 23550 89
= 2190 777
imp 23551 23552
imp 22048 23553
all 23554
all 23555
spec 2452 282 5655
spec 23556 599 23557
spec 23539 142 23558
spec 23523 5 23559
mp 17728 23560 5655
mp 23508 23561 5655
refl 23505
law 23563
subst 23507 23505 282 23562 23564
subst 23504 282 23505 23565 5655
mp 23145 23499 23566
mp 22795 23567 5655
subst 8058 1 15703 23066 23568
mp 22845 5655 23569
intro 23570
gen 23571
mp 22797 22844 23572
intro 23573
dne 23574
mp 22728 5655 23575
intro 23576
gen 23577
mp 22710 22727 23578
intro 23579
dne 23580
intro 23581
intro 23582
gen 23583
gen 23584
intro 23585
intro 23586
gen 23587
gen 23588
gen 23589
mp 4432 22695 23590
intro 23591
* 810 1532
= 184 23593
imp 23594 89
all 23595
imp 23596 89
imp 23597 1491
all 23598
all 23599
* 606 876
s 23601
* 23602 5
s 23603
= 752 23604
imp 23605 89
all 23606
imp 23607 89
* 1 23604
+ 23609 127
= 17 23610
imp 23611 89
all 23612
imp 23613 89
imp 23614 89
imp 23608 23615
imp 23616 89
imp 23617 89
imp 23600 23618
imp 23619 89
imp 23620 89
imp 262 23621
imp 23622 89
imp 23623 89
all 23624
imp 23625 89
imp 23626 89
all 23627
imp 23628 89
imp 23629 3724
imp 23630 89
imp 23631 89
all 23632
imp 23633 89
imp 20726 1491
all 23635
all 23636
= 752 20735
imp 23638 89
all 23639
imp 23640 89
+ 20740 127
= 17 23642
imp 23643 89
all 23644
imp 23645 89
imp 23646 89
imp 23641 23647
imp 23648 89
imp 23649 89
imp 23637 23650
imp 23651 89
imp 23652 89
imp 262 23653
imp 23654 89
imp 23655 89
all 23656
imp 23657 89
imp 23658 89
all 23659
imp 23660 89
imp 23661 4387
imp 23662 89
imp 23663 89
all 23664
imp 23665 89
+ 1 183
= 5 23667
imp 23666 23668
imp 23634 23669
all 23670
all 23671
imp 4397 23672
all 23673
* 777 0
= 184 23675
imp 23676 89
all 23677
imp 23678 89
imp 23679 1491
all 23680
all 23681
* 599 0
s 23683
* 23684 5
s 23685
= 752 23686
imp 23687 89
all 23688
imp 23689 89
* 1 23686
+ 23691 127
= 17 23692
imp 23693 89
all 23694
imp 23695 89
imp 23696 89
imp 23690 23697
imp 23698 89
imp 23699 89
imp 23682 23700
imp 23701 89
imp 23702 89
imp 262 23703
imp 23704 89
imp 23705 89
all 23706
imp 23707 89
imp 23708 89
all 23709
imp 23710 89
imp 23711 3550
imp 23712 89
imp 23713 89
all 23714
imp 23715 89
imp 2957 3577
imp 23717 89
imp 23718 89
all 23719
imp 23720 89
= 5 19747
imp 23721 23722
imp 23716 23723
all 23724
all 23725
ind 4397
= 1 21126
refl 19747
law 23729
subst 23728 19747 1 21133 23730
imp 2957 3550
imp 23732 89
imp 23733 89
all 23734
imp 23735 89
imp 2957 3661
imp 23737 89
imp 23738 89
all 23739
imp 23740 89
imp 2957 4387
imp 23742 89
imp 23743 89
all 23744
imp 23745 89
imp 23746 2429
imp 23741 23747
imp 2957 3878
imp 23749 89
imp 23750 89
all 23751
imp 23752 89
imp 2957 3938
imp 23754 89
imp 23755 89
all 23756
imp 23757 89
imp 23758 119
imp 23753 23759
all 23760
imp 23721 119
imp 23736 23762
all 23763
all 23764
spec 3587 0 5655
spec 23765 17 23766
spec 23761 5 23767
spec 23748 1 23768
imp 1660 3661
imp 23770 89
imp 23771 89
all 23772
imp 23773 89
mul0 17
law 23775
subst 23774 19664 0 23776 5655
mp 23736 23769 23777
mp 23721 23778 5655
subst 2429 1 19747 23731 23779
intro 23780
intro 23781
gen 23782
gen 23783
mp 23726 23727 23784
imp 3943 89
all 23786
* 1471 1524
= 184 23788
imp 23789 89
all 23790
imp 23791 89
imp 23792 1491
all 23793
all 23794
s 4309
* 23796 5
s 23797
= 752 23798
imp 23799 89
all 23800
imp 23801 89
* 1 23798
+ 23803 127
= 17 23804
imp 23805 89
all 23806
imp 23807 89
imp 23808 89
imp 23802 23809
imp 23810 89
imp 23811 89
imp 23795 23812
imp 23813 89
imp 23814 89
imp 262 23815
imp 23816 89
imp 23817 89
all 23818
imp 23819 89
imp 23820 89
all 23821
imp 23822 89
imp 23823 3403
imp 23824 89
imp 23825 89
all 23826
imp 23827 89
imp 23828 89
all 23829
imp 23830 89
spec 3412 436 5655
spec 23831 127 23832
+ 5 386
= 17 23834
imp 4801 3377
imp 23836 89
imp 23837 89
all 23838
imp 23839 89
imp 23840 7573
imp 23841 89
imp 23842 89
imp 3364 23843
imp 23844 89
imp 23845 89
imp 4767 23846
imp 23847 89
imp 23848 89
all 23849
imp 23850 89
imp 2637 23851
imp 23852 6417
imp 23853 89
imp 23854 89
imp 3612 23855
imp 23856 89
imp 23857 89
all 23858
imp 23859 89
imp 23860 89
all 23861
imp 5244 3403
imp 23863 89
imp 23864 89
all 23865
imp 23866 89
imp 23867 89
all 23868
imp 23869 89
spec 3412 127 5655
spec 23870 142 23871
+ 17 648
= 127 23873
= 876 0
imp 23875 996
= 64 1930
imp 23877 89
imp 4837 23878
imp 23879 89
imp 23880 89
all 23881
imp 23882 89
imp 23875 89
imp 23884 5723
imp 4771 23885
imp 23886 89
imp 23883 23887
imp 23888 89
imp 23889 89
imp 23876 23890
imp 23891 89
imp 23892 89
imp 4823 23893
imp 23894 89
imp 23895 89
all 23896
imp 23897 89
imp 2637 23898
imp 23899 5741
imp 23900 89
imp 23901 89
all 23902
= 1930 0
imp 23904 996
= 64 1532
imp 23906 89
imp 1222 23907
imp 23908 89
imp 23909 89
all 23910
imp 23911 89
imp 23904 89
imp 23913 1402
imp 990 23914
imp 23915 89
imp 23912 23916
imp 23917 89
imp 23918 89
imp 23905 23919
imp 23920 89
imp 23921 89
imp 1257 23922
imp 23923 89
imp 23924 89
all 23925
imp 23926 89
imp 1387 23927
imp 23928 1420
imp 23929 89
imp 23930 89
all 23931
imp 23932 89
spec 1734 648 5655
spec 23933 282 23934
+ 127 650
= 142 23936
= 282 1
+ 25 51
+ 13 51
+ 142 876
= 23940 23941
imp 6484 3377
imp 23943 89
imp 23944 89
all 23945
imp 23946 89
imp 23947 22773
imp 23948 89
imp 23949 89
imp 3524 23950
imp 23951 89
imp 23952 89
imp 6470 23953
imp 23954 89
imp 23955 89
all 23956
imp 23957 89
imp 5781 23958
imp 23959 6506
imp 23960 89
imp 23961 89
imp 5244 23962
imp 23963 89
imp 23964 89
all 23965
imp 23966 89
* 2647 1471
= 184 23968
imp 23969 89
all 23970
imp 23971 89
imp 23972 1491
all 23973
all 23974
s 3817
* 23976 5
s 23977
= 752 23978
imp 23979 89
all 23980
imp 23981 89
* 1 23978
+ 23983 127
= 17 23984
imp 23985 89
all 23986
imp 23987 89
imp 23988 89
imp 23982 23989
imp 23990 89
imp 23991 89
imp 23975 23992
imp 23993 89
imp 23994 89
imp 262 23995
imp 23996 89
imp 23997 89
all 23998
imp 23999 89
imp 24000 89
all 24001
imp 24002 89
imp 24003 22882
imp 24004 89
imp 24005 89
all 24006
imp 24007 89
* 3035 2647
= 184 24009
imp 24010 89
all 24011
imp 24012 89
imp 24013 1491
all 24014
all 24015
s 23788
* 24017 5
s 24018
= 752 24019
imp 24020 89
all 24021
imp 24022 89
* 1 24019
+ 24024 127
= 17 24025
imp 24026 89
all 24027
imp 24028 89
imp 24029 89
imp 24023 24030
imp 24031 89
imp 24032 89
imp 24016 24033
imp 24034 89
imp 24035 89
imp 262 24036
imp 24037 89
imp 24038 89
all 24039
imp 24040 89
imp 24041 89
all 24042
imp 24043 89
imp 24044 5228
imp 24045 89
imp 24046 89
all 24047
imp 24048 89
imp 5127 22912
imp 24050 89
imp 24051 89
all 24052
imp 24053 89
= 127 15808
imp 24054 24055
imp 24049 24056
* 3064 3035
= 184 24058
imp 24059 89
all 24060
imp 24061 89
imp 24062 1491
all 24063
all 24064
s 23968
* 24066 5
s 24067
= 752 24068
imp 24069 89
all 24070
imp 24071 89
* 1 24068
+ 24073 127
= 17 24074
imp 24075 89
all 24076
imp 24077 89
imp 24078 89
imp 24072 24079
imp 24080 89
imp 24081 89
imp 24065 24082
imp 24083 89
imp 24084 89
imp 262 24085
imp 24086 89
imp 24087 89
all 24088
imp 24089 89
imp 24090 89
all 24091
imp 24092 89
imp 24093 13134
imp 24094 89
imp 24095 89
all 24096
imp 24097 89
imp 9475 22980
imp 24099 89
imp 24100 89
all 24101
imp 24102 89
= 5 13815
imp 24103 24104
imp 24098 24105
all 24106
spec 24107 17 5655
spec 24057 5 24108
mp 24008 24109 5655
mp 23967 24110 5655
subst 2204 17 16363 24111 19217
+ 17 599
+ 24113 5
+ 24114 51
+ 1 876
= 24115 24116
imp 20842 1491
all 24118
all 24119
= 752 20848
imp 24121 89
all 24122
imp 24123 89
+ 20853 127
= 17 24125
imp 24126 89
all 24127
imp 24128 89
imp 24129 89
imp 24124 24130
imp 24131 89
imp 24132 89
imp 24120 24133
imp 24134 89
imp 24135 89
imp 262 24136
imp 24137 89
imp 24138 89
all 24139
imp 24140 89
imp 24141 89
all 24142
imp 24143 89
imp 24144 23140
imp 24145 89
imp 24146 89
all 24147
imp 24148 89
imp 5127 5281
imp 24150 89
imp 24151 89
all 24152
imp 24153 89
= 184 3072
imp 24155 89
all 24156
imp 24157 89
imp 24158 1491
all 24159
all 24160
s 3667
* 24162 5
s 24163
= 752 24164
imp 24165 89
all 24166
imp 24167 89
* 1 24164
+ 24169 127
= 17 24170
imp 24171 89
all 24172
imp 24173 89
imp 24174 89
imp 24168 24175
imp 24176 89
imp 24177 89
imp 24161 24178
imp 24179 89
imp 24180 89
imp 262 24181
imp 24182 89
imp 24183 89
all 24184
imp 24185 89
imp 24186 89
all 24187
imp 24188 89
imp 24189 23219
imp 24190 89
imp 24191 89
all 24192
imp 24193 89
imp 5817 23907
imp 24195 89
imp 24196 89
all 24197
imp 24198 89
imp 23913 5828
imp 5131 24200
imp 24201 89
imp 24199 24202
imp 24203 89
imp 24204 89
imp 23905 24205
imp 24206 89
imp 24207 89
imp 5787 24208
imp 24209 89
imp 24210 89
all 24211
imp 24212 89
imp 5781 24213
imp 24214 5846
imp 24215 89
= 142 25
imp 24216 24217
imp 24194 24218
imp 24154 24219
imp 9475 13050
imp 24221 89
imp 24222 89
all 24223
imp 24224 89
= 184 3036
imp 24226 89
all 24227
imp 24228 89
imp 24229 1491
all 24230
all 24231
s 3205
* 24233 5
s 24234
= 752 24235
imp 24236 89
all 24237
imp 24238 89
* 1 24235
+ 24240 127
= 17 24241
imp 24242 89
all 24243
imp 24244 89
imp 24245 89
imp 24239 24246
imp 24247 89
imp 24248 89
imp 24232 24249
imp 24250 89
imp 24251 89
imp 262 24252
imp 24253 89
imp 24254 89
all 24255
imp 24256 89
imp 24257 89
all 24258
imp 24259 89
imp 24260 13134
imp 24261 89
imp 24262 89
all 24263
imp 24264 89
= 1532 0
imp 24266 996
= 64 1496
imp 24268 89
imp 5983 24269
imp 24270 89
imp 24271 89
all 24272
imp 24273 89
imp 24266 89
imp 24275 5207
imp 5201 24276
imp 24277 89
imp 24274 24278
imp 24279 89
imp 24280 89
imp 24267 24281
imp 24282 89
imp 24283 89
imp 5969 24284
imp 24285 89
imp 24286 89
all 24287
imp 24288 89
imp 5142 24289
imp 24290 6005
imp 24291 89
= 5 128
imp 24292 24293
imp 24265 24294
imp 24225 24295
all 24296
imp 11347 13265
imp 24298 89
imp 24299 89
all 24300
imp 24301 89
= 184 5893
imp 24303 89
all 24304
imp 24305 89
imp 24306 1491
all 24307
all 24308
s 3072
* 24310 5
s 24311
= 752 24312
imp 24313 89
all 24314
imp 24315 89
* 1 24312
+ 24317 127
= 17 24318
imp 24319 89
all 24320
imp 24321 89
imp 24322 89
imp 24316 24323
imp 24324 89
imp 24325 89
imp 24309 24326
imp 24327 89
imp 24328 89
imp 262 24329
imp 24330 89
imp 24331 89
all 24332
imp 24333 89
imp 24334 89
all 24335
imp 24336 89
imp 24337 13307
imp 24338 89
imp 24339 89
all 24340
imp 24341 89
= 1496 0
imp 24343 996
= 64 3667
imp 24345 89
imp 6146 24346
imp 24347 89
imp 24348 89
all 24349
imp 24350 89
imp 24343 89
imp 24352 6161
imp 6155 24353
imp 24354 89
imp 24351 24355
imp 24356 89
imp 24357 89
imp 24344 24358
imp 24359 89
imp 24360 89
imp 6116 24361
imp 24362 89
imp 24363 89
all 24364
imp 24365 89
imp 6110 24366
imp 24367 6179
imp 24368 89
imp 24369 3759
imp 24342 24370
imp 24302 24371
all 24372
all 24373
imp 11586 3661
imp 24375 89
imp 24376 89
all 24377
imp 24378 89
= 184 6051
imp 24380 89
all 24381
imp 24382 89
imp 24383 1491
all 24384
all 24385
s 3036
* 24387 5
s 24388
= 752 24389
imp 24390 89
all 24391
imp 24392 89
* 1 24389
+ 24394 127
= 17 24395
imp 24396 89
all 24397
imp 24398 89
imp 24399 89
imp 24393 24400
imp 24401 89
imp 24402 89
imp 24386 24403
imp 24404 89
imp 24405 89
imp 262 24406
imp 24407 89
imp 24408 89
all 24409
imp 24410 89
imp 24411 89
all 24412
imp 24413 89
imp 24414 3724
imp 24415 89
imp 24416 89
all 24417
imp 24418 89
= 3667 0
imp 24420 996
= 64 3205
imp 24422 89
imp 1914 24423
imp 24424 89
imp 24425 89
all 24426
imp 24427 89
imp 24420 89
imp 24429 1922
imp 1884 24430
imp 24431 89
imp 24428 24432
imp 24433 89
imp 24434 89
imp 24421 24435
imp 24436 89
imp 24437 89
imp 3433 24438
imp 24439 89
imp 24440 89
all 24441
imp 24442 89
imp 3522 24443
imp 24444 3756
imp 24445 89
imp 24446 3759
imp 24419 24447
imp 24379 24448
all 24449
all 24450
all 24451
spec 3766 282 5655
spec 24452 599 24453
spec 24374 5 24454
spec 24297 127 24455
spec 24220 1 24456
mp 23967 24457 5655
mp 24149 24458 5655
mp 23901 24459 5655
subst 3516 127 8 24460 11022
= 24115 1
+ 1 16363
+ 51 24463
+ 8 650
+ 18 876
= 1 24466
= 24466 1
+ 13 21297
+ 8069 15084
= 24470 1
+ 1 16364
spec 16513 16363 16515
+ 5 21297
+ 1 24474
+ 17 15084
+ 5 24476
= 24477 8
spec 16317 282 16318
refl 24475
law 24480
subst 24478 24474 16364 24479 24481
= 16601 31
spec 22 5 16544
spec 24483 21297 24484
subst 24471 24475 24472 24482 24485
subst 24471 24472 24464 24473 24486
+ 13 650
+ 8069 876
= 24489 16601
= 876 1
= 2053 15808
spec 15 282 5655
spec 24492 51 24493
= 1 15087
= 15087 1
= 15095 208
add0 282
law 24498
refl 21362
law 24500
subst 24497 21361 282 24499 24501
addS 282 0
law 24503
subst 24496 21362 650 24502 24504
refl 16561
law 24506
subst 24495 16561 650 24505 24507
subst 24491 16561 21297 24494 24508
refl 24488
law 24510
subst 24490 650 21297 24509 24511
= 24466 24116
spec 17682 1 17683
refl 24465
law 24515
subst 24513 8 13 24514 24516
subst 24468 24488 24469 24512 24517
subst 24468 24469 24464 24487 24518
subst 24467 24465 24464 24519 24516
+ 24463 51
+ 5 24113
+ 24522 51
= 24523 1
+ 16363 51
+ 1 24525
+ 24113 51
+ 5 24527
= 24528 8
= 24527 1
+ 5 16561
+ 17 15087
= 24532 25
refl 24531
law 24534
subst 24533 16561 21297 24494 24535
+ 24113 1
+ 17 2053
= 24537 24538
spec 8114 282 8115
spec 24539 51 24540
subst 24530 24531 24474 24536 24541
subst 24530 24474 16364 24479 24542
refl 24526
law 24544
subst 24529 24525 16364 24543 24545
+ 24522 1
+ 5 24537
= 24547 24548
spec 22 16363 16544
spec 24549 51 24550
subst 24524 24526 24472 24546 24551
subst 24524 24472 24464 24473 24552
= 24115 4175
+ 16363 1
= 24114 1
+ 5 15794
spec 32 282 16310
+ 17 18470
= 24559 25
spec 24492 1 24493
refl 16373
law 24562
subst 24560 1978 15794 24561 24563
spec 24539 1 24540
subst 24556 16373 24557 24564 24565
subst 24556 24557 24463 24558 24566
+ 24555 51
refl 24568
law 24569
subst 24554 24555 24463 24567 24570
subst 24462 24521 24464 24553 24571
subst 24462 24464 24465 24520 24572
subst 24117 8 127 24461 24573
subst 23942 16363 17 24112 24574
* 2647 3205
= 184 24576
imp 24577 89
all 24578
imp 24579 89
imp 24580 1491
all 24581
all 24582
s 4185
* 24584 5
s 24585
= 752 24586
imp 24587 89
all 24588
imp 24589 89
* 1 24586
+ 24591 127
= 17 24592
imp 24593 89
all 24594
imp 24595 89
imp 24596 89
imp 24590 24597
imp 24598 89
imp 24599 89
imp 24583 24600
imp 24601 89
imp 24602 89
imp 262 24603
imp 24604 89
imp 24605 89
all 24606
imp 24607 89
imp 24608 89
all 24609
imp 24610 89
imp 5786 4486
imp 18821 3377
imp 24613 89
imp 24614 89
all 24615
imp 24616 89
imp 24617 22773
imp 24618 89
imp 24619 89
imp 11266 24620
imp 24621 89
imp 24622 89
imp 24612 24623
imp 24624 89
imp 24625 89
all 24626
imp 24627 89
imp 5781 24628
imp 5844 2638
imp 24630 89
imp 24629 24631
imp 24632 89
imp 24633 89
imp 24611 24634
imp 24635 89
imp 24636 89
all 24637
imp 24638 89
* 3035 3072
= 184 24640
imp 24641 89
all 24642
imp 24643 89
imp 24644 1491
all 24645
all 24646
* 1471 3667
s 24648
* 24649 5
s 24650
= 752 24651
imp 24652 89
all 24653
imp 24654 89
* 1 24651
+ 24656 127
= 17 24657
imp 24658 89
all 24659
imp 24660 89
imp 24661 89
imp 24655 24662
imp 24663 89
imp 24664 89
imp 24647 24665
imp 24666 89
imp 24667 89
imp 262 24668
imp 24669 89
imp 24670 89
all 24671
imp 24672 89
imp 24673 89
all 24674
imp 24675 89
imp 5147 6577
imp 3201 5165
all 24678
all 24679
imp 24680 9464
imp 24681 89
imp 24682 89
imp 262 24683
imp 24684 89
imp 24685 89
all 24686
imp 24687 89
imp 24688 89
all 24689
imp 24690 89
imp 24691 3377
imp 24692 89
imp 24693 89
all 24694
imp 24695 89
imp 24696 5210
imp 24697 89
imp 24698 89
imp 11476 24699
imp 24700 89
imp 24701 89
imp 24677 24702
imp 24703 89
imp 24704 89
all 24705
imp 24706 89
imp 5142 24707
imp 5223 4486
imp 24709 89
imp 24708 24710
imp 24711 89
imp 24712 89
imp 24676 24713
imp 24714 89
imp 24715 89
all 24716
imp 24717 89
+ 128 51
= 282 24719
imp 24216 24720
imp 24049 24721
imp 24718 24722
* 3064 3036
= 184 24724
imp 24725 89
all 24726
imp 24727 89
imp 24728 1491
all 24729
all 24730
s 24576
* 24732 5
s 24733
= 752 24734
imp 24735 89
all 24736
imp 24737 89
* 1 24734
+ 24739 127
= 17 24740
imp 24741 89
all 24742
imp 24743 89
imp 24744 89
imp 24738 24745
imp 24746 89
imp 24747 89
imp 24731 24748
imp 24749 89
imp 24750 89
imp 262 24751
imp 24752 89
imp 24753 89
all 24754
imp 24755 89
imp 24756 89
all 24757
imp 24758 89
imp 6115 6725
imp 3068 6132
all 24761
all 24762
imp 24763 11080
imp 24764 89
imp 24765 89
imp 262 24766
imp 24767 89
imp 24768 89
all 24769
imp 24770 89
imp 24771 89
all 24772
imp 24773 89
imp 24774 3377
imp 24775 89
imp 24776 89
all 24777
imp 24778 89
imp 24779 13033
imp 24780 89
imp 24781 89
imp 11701 24782
imp 24783 89
imp 24784 89
imp 24760 24785
imp 24786 89
imp 24787 89
all 24788
imp 24789 89
imp 6110 24790
imp 6177 6577
imp 24792 89
imp 24791 24793
imp 24794 89
imp 24795 89
imp 24759 24796
imp 24797 89
imp 24798 89
all 24799
imp 24800 89
= 599 4298
imp 24292 24802
imp 24098 24803
imp 24801 24804
all 24805
* 3027 5893
= 184 24807
imp 24808 89
all 24809
imp 24810 89
imp 24811 1491
all 24812
all 24813
s 24640
* 24815 5
s 24816
= 752 24817
imp 24818 89
all 24819
imp 24820 89
* 1 24817
+ 24822 127
= 17 24823
imp 24824 89
all 24825
imp 24826 89
imp 24827 89
imp 24821 24828
imp 24829 89
imp 24830 89
imp 24814 24831
imp 24832 89
imp 24833 89
imp 262 24834
imp 24835 89
imp 24836 89
all 24837
imp 24838 89
imp 24839 89
all 24840
imp 24841 89
imp 24842 13265
imp 24843 89
imp 24844 89
all 24845
imp 24846 89
* 3027 3064
= 184 24848
imp 24849 89
all 24850
imp 24851 89
imp 24852 1491
all 24853
all 24854
s 24009
* 24856 5
s 24857
= 752 24858
imp 24859 89
all 24860
imp 24861 89
* 1 24858
+ 24863 127
= 17 24864
imp 24865 89
all 24866
imp 24867 89
imp 24868 89
imp 24862 24869
imp 24870 89
imp 24871 89
imp 24855 24872
imp 24873 89
imp 24874 89
imp 262 24875
imp 24876 89
imp 24877 89
all 24878
imp 24879 89
imp 24880 89
all 24881
imp 24882 89
imp 24883 13307
imp 24884 89
imp 24885 89
all 24886
imp 24887 89
imp 24369 4299
imp 24888 24889
imp 24847 24890
all 24891
all 24892
* 5885 1496
= 184 24894
imp 24895 89
all 24896
imp 24897 89
imp 24898 1491
all 24899
all 24900
* 3064 1930
s 24902
* 24903 5
s 24904
= 752 24905
imp 24906 89
all 24907
imp 24908 89
* 1 24905
+ 24910 127
= 17 24911
imp 24912 89
all 24913
imp 24914 89
imp 24915 89
imp 24909 24916
imp 24917 89
imp 24918 89
imp 24901 24919
imp 24920 89
imp 24921 89
imp 262 24922
imp 24923 89
imp 24924 89
all 24925
imp 24926 89
imp 24927 89
all 24928
imp 24929 89
imp 24930 17259
imp 24931 89
imp 24932 89
all 24933
imp 24934 89
imp 23447 17301
imp 24936 89
imp 24937 89
all 24938
imp 24939 89
imp 6249 4272
imp 24941 89
imp 24942 89
all 24943
imp 24944 89
imp 4278 6264
imp 6258 24946
imp 24947 89
imp 24945 24948
imp 24949 89
imp 24950 89
imp 4270 24951
imp 24952 89
imp 24953 89
imp 6219 24954
imp 24955 89
imp 24956 89
all 24957
imp 24958 89
imp 6213 24959
imp 24960 6282
imp 24961 89
imp 24962 4299
imp 24940 24963
imp 24935 24964
all 24965
all 24966
all 24967
imp 5781 24968
spec 4307 599 5655
spec 24969 282 24970
mp 2637 24971 5655
spec 24893 142 24972
spec 24806 17 24973
spec 24723 1 24974
mp 24639 24975 5655
mp 24008 24976 5655
mp 23901 24977 5655
subst 23938 23939 23936 24575 24978
mp 23937 5655 24979
intro 24980
gen 24981
mp 23903 23935 24982
intro 24983
dne 24984
mp 23874 5655 24985
intro 24986
gen 24987
mp 23862 23872 24988
intro 24989
dne 24990
mp 23835 5655 24991
intro 24992
gen 24993
mp 23787 23833 24994
intro 24995
dne 24996
intro 24997
intro 24998
gen 24999
gen 25000
intro 25001
gen 25002
mp 23674 23785 25003
intro 25004
gen 25005
mp 4400 23592 25006
intro 25007
= 282 208
imp 25009 89
all 25010
spec 425 142 5655
mp 1884 5655 5655
intro 25013
intro 25014
mp 3618 5655 25015
intro 25016
dne 25017
mp 1884 20384 25018
mp 4563 25012 25019
+ 18 51
= 127 25021
+ 23968 606
= 184 25023
imp 25024 89
all 25025
imp 25026 89
imp 25027 1491
all 25028
all 25029
+ 3817 282
s 25031
* 25032 5
s 25033
= 752 25034
imp 25035 89
all 25036
imp 25037 89
* 1 25034
+ 25039 127
= 17 25040
imp 25041 89
all 25042
imp 25043 89
imp 25044 89
imp 25038 25045
imp 25046 89
imp 25047 89
imp 25030 25048
imp 25049 89
imp 25050 89
imp 262 25051
imp 25052 89
imp 25053 89
all 25054
imp 25055 89
imp 25056 89
all 25057
imp 25058 89
imp 25059 22790
imp 25060 89
imp 25061 89
all 25062
imp 25063 89
imp 25064 89
all 25065
+ 24009 777
= 184 25067
imp 25068 89
all 25069
imp 25070 89
imp 25071 1491
all 25072
all 25073
+ 23788 599
s 25075
* 25076 5
s 25077
= 752 25078
imp 25079 89
all 25080
imp 25081 89
* 1 25078
+ 25083 127
= 17 25084
imp 25085 89
all 25086
imp 25087 89
imp 25088 89
imp 25082 25089
imp 25090 89
imp 25091 89
imp 25074 25092
imp 25093 89
imp 25094 89
imp 262 25095
imp 25096 89
imp 25097 89
all 25098
imp 25099 89
imp 25100 89
all 25101
imp 25102 89
imp 25103 3403
imp 25104 89
imp 25105 89
all 25106
imp 25107 89
imp 25108 89
all 25109
imp 25110 89
spec 3412 4750 5655
spec 25111 282 25112
+ 2739 51
= 142 25114
= 4193 0
imp 25116 996
= 64 23593
imp 25118 89
imp 5817 25119
imp 25120 89
imp 25121 89
all 25122
imp 25123 89
imp 25116 89
imp 25125 5828
imp 5131 25126
imp 25127 89
imp 25124 25128
imp 25129 89
imp 25130 89
imp 25117 25131
imp 25132 89
imp 25133 89
imp 5787 25134
imp 25135 89
imp 25136 89
all 25137
imp 25138 89
imp 5781 25139
imp 25140 5846
imp 25141 89
imp 25142 89
all 25143
= 23593 0
imp 25145 996
= 64 4185
imp 25147 89
imp 1222 25148
imp 25149 89
imp 25150 89
all 25151
imp 25152 89
imp 25145 89
imp 25154 1402
imp 990 25155
imp 25156 89
imp 25153 25157
imp 25158 89
imp 25159 89
imp 25146 25160
imp 25161 89
imp 25162 89
imp 1257 25163
imp 25164 89
imp 25165 89
all 25166
imp 25167 89
imp 1387 25168
imp 25169 1420
imp 25170 89
imp 25171 89
all 25172
imp 25173 89
* 599 650
spec 1734 25175 5655
spec 25174 599 25176
+ 8022 51
= 282 25178
+ 4480 51
= 13 25180
imp 24044 23219
imp 25182 89
imp 25183 89
all 25184
imp 25185 89
imp 25103 5323
imp 25187 89
imp 25188 89
all 25189
imp 25190 89
+ 24058 810
= 184 25192
imp 25193 89
all 25194
imp 25195 89
imp 25196 1491
all 25197
all 25198
s 25023
* 25200 5
s 25201
= 752 25202
imp 25203 89
all 25204
imp 25205 89
* 1 25202
+ 25207 127
= 17 25208
imp 25209 89
all 25210
imp 25211 89
imp 25212 89
imp 25206 25213
imp 25214 89
imp 25215 89
imp 25199 25216
imp 25217 89
imp 25218 89
imp 262 25219
imp 25220 89
imp 25221 89
all 25222
imp 25223 89
imp 25224 89
all 25225
imp 25226 89
imp 25227 13092
imp 25228 89
imp 25229 89
all 25230
imp 25231 89
imp 24093 22980
imp 25233 89
imp 25234 89
all 25235
imp 25236 89
imp 25237 2429
imp 25232 25238
+ 24848 1524
= 184 25240
imp 25241 89
all 25242
imp 25243 89
imp 25244 1491
all 25245
all 25246
s 25067
* 25248 5
s 25249
= 752 25250
imp 25251 89
all 25252
imp 25253 89
* 1 25250
+ 25255 127
= 17 25256
imp 25257 89
all 25258
imp 25259 89
imp 25260 89
imp 25254 25261
imp 25262 89
imp 25263 89
imp 25247 25264
imp 25265 89
imp 25266 89
imp 262 25267
imp 25268 89
imp 25269 89
all 25270
imp 25271 89
imp 25272 89
all 25273
imp 25274 89
imp 25275 13307
imp 25276 89
imp 25277 89
all 25278
imp 25279 89
imp 24883 23050
imp 25281 89
imp 25282 89
all 25283
imp 25284 89
imp 25285 119
imp 25280 25286
all 25287
* 5885 3027
+ 25289 777
= 184 25290
imp 25291 89
all 25292
imp 25293 89
imp 25294 1491
all 25295
all 25296
+ 24058 599
s 25298
* 25299 5
s 25300
= 752 25301
imp 25302 89
all 25303
imp 25304 89
* 1 25301
+ 25306 127
= 17 25307
imp 25308 89
all 25309
imp 25310 89
imp 25311 89
imp 25305 25312
imp 25313 89
imp 25314 89
imp 25297 25315
imp 25316 89
imp 25317 89
imp 262 25318
imp 25319 89
imp 25320 89
all 25321
imp 25322 89
imp 25323 89
all 25324
imp 25325 89
imp 25326 17301
imp 25327 89
imp 25328 89
all 25329
imp 25330 89
= 184 25289
imp 25332 89
all 25333
imp 25334 89
imp 25335 1491
all 25336
all 25337
s 24058
* 25339 5
s 25340
= 752 25341
imp 25342 89
all 25343
imp 25344 89
* 1 25341
+ 25346 127
= 17 25347
imp 25348 89
all 25349
imp 25350 89
imp 25351 89
imp 25345 25352
imp 25353 89
imp 25354 89
imp 25338 25355
imp 25356 89
imp 25357 89
imp 262 25358
imp 25359 89
imp 25360 89
all 25361
imp 25362 89
imp 25363 89
all 25364
imp 25365 89
imp 25366 13442
imp 25367 89
imp 25368 89
all 25369
imp 25370 89
imp 25371 119
imp 25331 25372
all 25373
all 25374
imp 17776 25375
* 6043 810
+ 25377 777
= 184 25378
imp 25379 89
all 25380
imp 25381 89
imp 25382 1491
all 25383
all 25384
* 3027 606
+ 25386 599
s 25387
* 25388 5
s 25389
= 752 25390
imp 25391 89
all 25392
imp 25393 89
* 1 25390
+ 25395 127
= 17 25396
imp 25397 89
all 25398
imp 25399 89
imp 25400 89
imp 25394 25401
imp 25402 89
imp 25403 89
imp 25385 25404
imp 25405 89
imp 25406 89
imp 262 25407
imp 25408 89
imp 25409 89
all 25410
imp 25411 89
imp 25412 89
all 25413
imp 25414 89
imp 25415 16770
imp 25416 89
imp 25417 89
all 25418
imp 25419 89
= 184 25377
imp 25421 89
all 25422
imp 25423 89
imp 25424 1491
all 25425
all 25426
s 25386
* 25428 5
s 25429
= 752 25430
imp 25431 89
all 25432
imp 25433 89
* 1 25430
+ 25435 127
= 17 25436
imp 25437 89
all 25438
imp 25439 89
imp 25440 89
imp 25434 25441
imp 25442 89
imp 25443 89
imp 25427 25444
imp 25445 89
imp 25446 89
imp 262 25447
imp 25448 89
imp 25449 89
all 25450
imp 25451 89
imp 25452 89
all 25453
imp 25454 89
imp 25455 16725
imp 25456 89
imp 25457 89
all 25458
imp 25459 89
imp 25460 119
imp 25420 25461
all 25462
all 25463
imp 17820 25464
all 25465
spec 3950 606 5655
spec 25466 599 25467
spec 25376 17 25468
subst 5775 606 183 5655 16274
spec 107 183 5655
subst 4601 183 606 25470 25471
mp 19865 25469 25472
spec 25288 5 25473
spec 25239 142 25474
mp 25191 25475 5655
mp 25186 25476 5655
subst 1381 5 142 25477 7496
= 1978 25180
imp 23904 2059
imp 22860 23907
imp 25481 89
imp 25482 89
all 25483
imp 25484 89
imp 25485 24202
imp 25486 89
imp 25487 89
imp 25480 25488
imp 25489 89
imp 25490 89
imp 22846 25491
imp 25492 89
imp 25493 89
all 25494
imp 25495 89
imp 25145 1069
imp 6551 25148
imp 25498 89
imp 25499 89
all 25500
imp 25501 89
imp 25154 5207
imp 5201 25503
imp 25504 89
imp 25502 25505
imp 25506 89
imp 25507 89
imp 25497 25508
imp 25509 89
imp 25510 89
imp 6537 25511
imp 25512 89
imp 25513 89
all 25514
imp 25515 89
imp 24289 4176
imp 25516 25517
= 4185 0
imp 25519 1069
= 64 24648
imp 25521 89
imp 6699 25522
imp 25523 89
imp 25524 89
all 25525
imp 25526 89
imp 25519 89
imp 25528 6161
imp 6155 25529
imp 25530 89
imp 25527 25531
imp 25532 89
imp 25533 89
imp 25520 25534
imp 25535 89
imp 25536 89
imp 6685 25537
imp 25538 89
imp 25539 89
all 25540
imp 25541 89
imp 24366 4176
imp 25542 25543
all 25544
* 1471 127
= 25546 0
imp 25547 1069
* 2647 142
= 64 25549
imp 25550 89
imp 6857 25551
imp 25552 89
imp 25553 89
all 25554
imp 25555 89
imp 25547 89
imp 25557 6264
imp 6258 25558
imp 25559 89
imp 25556 25560
imp 25561 89
imp 25562 89
imp 25548 25563
imp 25564 89
imp 25565 89
imp 6843 25566
imp 25567 89
imp 25568 89
all 25569
imp 25570 89
imp 6249 1391
imp 25572 89
imp 25573 89
all 25574
imp 25575 89
imp 25576 6865
imp 25577 89
imp 25578 89
imp 1389 25579
imp 25580 89
imp 25581 89
imp 6219 25582
imp 25583 89
imp 25584 89
all 25585
imp 25586 89
imp 25587 4176
imp 25571 25588
all 25589
all 25590
imp 207 25591
imp 5131 25592
spec 4183 606 5655
spec 25593 876 25594
mp 4771 5655 5655
intro 25596
intro 25597
mp 5780 5655 25598
intro 25599
dne 25600
mp 4771 25595 25601
= 0 876
= 319 1930
imp 25604 89
all 25605
imp 25606 89
spec 9132 876 9133
spec 323 599 5655
mp 25607 25608 25609
= 1 1930
refl 876
law 25612
subst 25611 876 0 5655 25613
mp 25603 25610 25614
intro 25615
mp 23884 25602 25616
spec 25545 1 25617
spec 25518 127 25618
mp 25140 5655 5655
intro 25620
intro 25621
mp 25141 5655 25622
intro 25623
dne 25624
mp 5781 25625 5655
mp 25139 25619 25626
imp 5781 25496
imp 25628 22879
mp 25628 5655 5655
intro 25630
intro 25631
mp 25629 5655 25632
intro 25633
dne 25634
mp 5781 25635 5655
mp 25496 25627 25636
subst 1373 1 21330 25637 7299
+ 282 16559
= 25639 1
= 1 25180
= 25180 1
= 25180 4175
refl 25178
law 25644
subst 25643 8022 16276 16477 25645
subst 25642 16553 16503 16570 25646
subst 25641 25178 16503 25647 25645
= 25639 1978
+ 142 21330
refl 25650
law 25651
subst 25649 21330 21295 21333 25652
subst 25640 21300 16503 21313 25653
subst 25640 16503 25178 25648 25654
subst 25479 21330 1 25638 25655
subst 25181 142 5 25478 25656
+ 3826 127
s 25658
= 25659 0
imp 25660 996
+ 4309 142
s 25662
= 64 25663
imp 25664 89
imp 5817 25665
imp 25666 89
imp 25667 89
all 25668
imp 25669 89
imp 25660 89
imp 25671 5828
imp 5131 25672
imp 25673 89
imp 25670 25674
imp 25675 89
imp 25676 89
imp 25661 25677
imp 25678 89
imp 25679 89
imp 5787 25680
imp 25681 89
imp 25682 89
all 25683
imp 25684 89
imp 5781 25685
imp 25686 5846
imp 25687 89
= 184 25248
imp 25689 89
all 25690
imp 25691 89
imp 25692 1491
all 25693
all 25694
s 25076
* 25696 5
s 25697
= 752 25698
imp 25699 89
all 25700
imp 25701 89
* 1 25698
+ 25703 127
= 17 25704
imp 25705 89
all 25706
imp 25707 89
imp 25708 89
imp 25702 25709
imp 25710 89
imp 25711 89
imp 25695 25712
imp 25713 89
imp 25714 89
imp 262 25715
imp 25716 89
imp 25717 89
all 25718
imp 25719 89
imp 25720 89
all 25721
imp 25722 89
imp 25723 24713
imp 25724 89
imp 25725 89
all 25726
imp 25727 89
s 25192
= 184 25729
imp 25730 89
all 25731
imp 25732 89
imp 25733 1491
all 25734
all 25735
s 25200
* 25737 5
s 25738
= 752 25739
imp 25740 89
all 25741
imp 25742 89
* 1 25739
+ 25744 127
= 17 25745
imp 25746 89
all 25747
imp 25748 89
imp 25749 89
imp 25743 25750
imp 25751 89
imp 25752 89
imp 25736 25753
imp 25754 89
imp 25755 89
imp 262 25756
imp 25757 89
imp 25758 89
all 25759
imp 25760 89
imp 25761 89
all 25762
imp 25763 89
imp 25764 24796
imp 25765 89
imp 25766 89
all 25767
imp 25768 89
= 25663 0
imp 25770 996
= 64 25032
imp 25772 89
imp 5983 25773
imp 25774 89
imp 25775 89
all 25776
imp 25777 89
imp 25770 89
imp 25779 5207
imp 5201 25780
imp 25781 89
imp 25778 25782
imp 25783 89
imp 25784 89
imp 25771 25785
imp 25786 89
imp 25787 89
imp 5969 25788
imp 25789 89
imp 25790 89
all 25791
imp 25792 89
imp 5142 25793
imp 25794 6005
imp 25795 89
= 599 25
imp 25796 25797
imp 25769 25798
imp 25232 25799
imp 25275 13223
imp 25801 89
imp 25802 89
all 25803
imp 25804 89
s 25240
= 184 25806
imp 25807 89
all 25808
imp 25809 89
imp 25810 1491
all 25811
all 25812
s 25248
* 25814 5
s 25815
= 752 25816
imp 25817 89
all 25818
imp 25819 89
* 1 25816
+ 25821 127
= 17 25822
imp 25823 89
all 25824
imp 25825 89
imp 25826 89
imp 25820 25827
imp 25828 89
imp 25829 89
imp 25813 25830
imp 25831 89
imp 25832 89
imp 262 25833
imp 25834 89
imp 25835 89
all 25836
imp 25837 89
imp 25838 89
all 25839
imp 25840 89
imp 25841 13307
imp 25842 89
imp 25843 89
all 25844
imp 25845 89
= 25032 0
imp 25847 996
= 64 25076
imp 25849 89
imp 6146 25850
imp 25851 89
imp 25852 89
all 25853
imp 25854 89
imp 25847 89
imp 25856 6161
imp 6155 25857
imp 25858 89
imp 25855 25859
imp 25860 89
imp 25861 89
imp 25848 25862
imp 25863 89
imp 25864 89
imp 6116 25865
imp 25866 89
imp 25867 89
all 25868
imp 25869 89
imp 6110 25870
imp 25871 6179
imp 25872 89
imp 25873 24293
imp 25846 25874
imp 25805 25875
all 25876
+ 25289 1471
= 184 25878
imp 25879 89
all 25880
imp 25881 89
imp 25882 1491
all 25883
all 25884
* 25729 5
s 25886
= 752 25887
imp 25888 89
all 25889
imp 25890 89
* 1 25887
+ 25892 127
= 17 25893
imp 25894 89
all 25895
imp 25896 89
imp 25897 89
imp 25891 25898
imp 25899 89
imp 25900 89
imp 25885 25901
imp 25902 89
imp 25903 89
imp 262 25904
imp 25905 89
imp 25906 89
all 25907
imp 25908 89
imp 25909 89
all 25910
imp 25911 89
imp 25912 17259
imp 25913 89
imp 25914 89
all 25915
imp 25916 89
s 25878
= 184 25918
imp 25919 89
all 25920
imp 25921 89
imp 25922 1491
all 25923
all 25924
s 25729
* 25926 5
s 25927
= 752 25928
imp 25929 89
all 25930
imp 25931 89
* 1 25928
+ 25933 127
= 17 25934
imp 25935 89
all 25936
imp 25937 89
imp 25938 89
imp 25932 25939
imp 25940 89
imp 25941 89
imp 25925 25942
imp 25943 89
imp 25944 89
imp 262 25945
imp 25946 89
imp 25947 89
all 25948
imp 25949 89
imp 25950 89
all 25951
imp 25952 89
imp 25953 17301
imp 25954 89
imp 25955 89
all 25956
imp 25957 89
= 25076 0
imp 25959 996
= 64 25200
imp 25961 89
imp 6249 25962
imp 25963 89
imp 25964 89
all 25965
imp 25966 89
imp 25959 89
imp 25968 6264
imp 6258 25969
imp 25970 89
imp 25967 25971
imp 25972 89
imp 25973 89
imp 25960 25974
imp 25975 89
imp 25976 89
imp 6219 25977
imp 25978 89
imp 25979 89
all 25980
imp 25981 89
imp 6213 25982
imp 25983 6282
imp 25984 89
imp 25985 3759
imp 25958 25986
imp 25917 25987
all 25988
all 25989
* 6043 5885
+ 25991 2647
= 184 25992
imp 25993 89
all 25994
imp 25995 89
imp 25996 1491
all 25997
all 25998
* 25806 5
s 26000
= 752 26001
imp 26002 89
all 26003
imp 26004 89
* 1 26001
+ 26006 127
= 17 26007
imp 26008 89
all 26009
imp 26010 89
imp 26011 89
imp 26005 26012
imp 26013 89
imp 26014 89
imp 25999 26015
imp 26016 89
imp 26017 89
imp 262 26018
imp 26019 89
imp 26020 89
all 26021
imp 26022 89
imp 26023 89
all 26024
imp 26025 89
imp 26026 3661
imp 26027 89
imp 26028 89
all 26029
imp 26030 89
s 25992
= 184 26032
imp 26033 89
all 26034
imp 26035 89
imp 26036 1491
all 26037
all 26038
s 25806
* 26040 5
s 26041
= 752 26042
imp 26043 89
all 26044
imp 26045 89
* 1 26042
+ 26047 127
= 17 26048
imp 26049 89
all 26050
imp 26051 89
imp 26052 89
imp 26046 26053
imp 26054 89
imp 26055 89
imp 26039 26056
imp 26057 89
imp 26058 89
imp 262 26059
imp 26060 89
imp 26061 89
all 26062
imp 26063 89
imp 26064 89
all 26065
imp 26066 89
imp 26067 3724
imp 26068 89
imp 26069 89
all 26070
imp 26071 89
= 25200 0
imp 26073 996
= 64 25248
imp 26075 89
imp 1914 26076
imp 26077 89
imp 26078 89
all 26079
imp 26080 89
imp 26073 89
imp 26082 1922
imp 1884 26083
imp 26084 89
imp 26081 26085
imp 26086 89
imp 26087 89
imp 26074 26088
imp 26089 89
imp 26090 89
imp 3433 26091
imp 26092 89
imp 26093 89
all 26094
imp 26095 89
imp 3522 26096
imp 26097 3756
imp 26098 89
imp 26099 3759
imp 26072 26100
imp 26031 26101
all 26102
all 26103
all 26104
spec 3766 19866 5655
spec 26105 606 26106
spec 25990 5 26107
spec 25877 282 26108
spec 25800 1 26109
mp 25191 26110 5655
imp 1660 24796
imp 26112 89
imp 26113 89
all 26114
imp 26115 89
s 19866
= 1 25659
+ 21699 127
s 26119
* 1 1930
= 26120 26121
* 386 606
+ 26123 127
s 26124
= 26125 1
+ 17 21623
+ 51 26127
* 183 876
* 386 1930
= 1 26130
= 26130 1
* 21764 15084
+ 51 606
* 21295 26134
= 26135 1
+ 17 21610
+ 15084 26137
+ 127 21626
+ 26134 26139
= 26140 1
+ 599 26137
+ 51 26142
+ 606 26139
+ 51 26144
= 26145 319
= 26144 1
+ 17 21672
+ 127 21674
= 26149 128
refl 26148
law 26151
subst 26150 21672 21623 21677 26152
+ 606 128
+ 127 2640
= 26154 26155
spec 21643 17 21644
spec 26156 21610 26157
subst 26147 26148 26127 26153 26158
refl 26143
law 26160
subst 26146 26142 26127 26159 26161
+ 26134 1
+ 51 2640
= 26163 26164
spec 21321 599 21322
spec 26165 26137 26166
subst 26141 26143 26128 26162 26167
* 51 15084
* 17 15084
+ 26169 26170
* 51 26134
* 127 26134
+ 26172 26173
= 26174 1
+ 15084 26170
+ 26134 26173
= 26177 26163
= 26173 1
+ 22408 21610
+ 22410 21626
+ 1 21626
= 26181 26182
refl 26180
law 26184
subst 26183 22408 17 22419 26185
spec 22426 599 22432
subst 26179 26180 26137 26186 26187
refl 26176
law 26189
subst 26178 26170 26137 26188 26190
+ 1 26173
= 26174 26192
= 26172 1
* 51 51
+ 26195 15075
+ 26195 15051
= 26197 1
+ 51 15075
+ 51 15051
= 26200 319
refl 26199
law 26202
subst 26201 15075 599 15111 26203
+ 1 15051
= 26197 26205
spec 56 51 5655
refl 26196
law 26208
subst 26206 26195 51 26207 26209
subst 26198 26199 15084 26204 26210
* 51 319
+ 26195 55
= 26212 26213
* 51 8
+ 248 55
= 26215 26216
all 26217
spec 74 51 5655
spec 26218 51 26219
spec 26214 599 26220
subst 26194 26196 15084 26211 26221
refl 26171
law 26223
subst 26193 26169 15084 26222 26224
subst 26175 26176 26138 26191 26225
* 21295 1
+ 55 341
= 26227 26228
* 16291 1
+ 55 59
= 26230 26231
all 26232
spec 80 51 5655
spec 26233 17 26234
spec 26229 15084 26235
subst 26136 26171 26138 26226 26236
subst 26136 26138 26128 26168 26237
* 21764 876
* 21295 1930
= 26240 26227
refl 26239
law 26242
subst 26241 876 15084 15118 26243
= 26130 26121
refl 26129
law 26246
subst 26245 183 21764 21969 26247
subst 26132 26239 26133 26244 26248
subst 26132 26133 26128 26238 26249
subst 26131 26129 26128 26250 26247
+ 26127 51
+ 127 21627
+ 26253 51
= 26254 1
+ 51 21623
+ 17 26256
spec 16351 21623 16352
+ 21623 51
+ 17 26259
+ 21627 51
+ 127 26261
= 26262 128
= 26261 1
+ 21610 15084
+ 21626 319
+ 51 21636
= 26266 26267
spec 21855 51 21856
spec 26268 599 26269
+ 21610 15087
+ 21626 15091
= 26272 21636
refl 26271
law 26274
subst 26273 15087 15084 15090 26275
spec 21869 51 21875
subst 26264 26271 26265 26276 26277
subst 26264 26265 26256 26270 26278
refl 26260
law 26280
subst 26263 26259 26256 26279 26281
+ 26253 1
+ 127 21868
= 26283 26284
spec 16435 21623 16436
spec 26285 51 26286
subst 26255 26260 26257 26282 26287
subst 26255 26257 26128 26258 26288
s 26127
= 1 26254
+ 26127 0
s 26292
+ 26253 0
s 26294
= 26295 208
add0 26127
law 26297
refl 26293
law 26299
subst 26296 26292 26127 26298 26300
addS 26127 0
law 26302
subst 26255 26293 26290 26301 26303
refl 26252
law 26305
subst 26291 26252 26290 26304 26306
= 26125 208
+ 600 17
= 26124 1
+ 21623 17
+ 21627 127
= 26312 1
+ 21610 24113
+ 21626 128
+ 127 21636
= 26315 26316
spec 21855 17 21856
spec 26317 599 26318
+ 599 17
+ 21610 26320
+ 21626 5385
= 26322 21636
spec 15088 17 15089
refl 26321
law 26325
subst 26323 26320 24113 26324 26326
spec 21869 17 21875
subst 26313 26321 26314 26327 26328
subst 26313 26314 26127 26319 26329
= 26124 4103
= 26123 1
* 21764 599
* 21295 606
= 26334 1
+ 15075 21610
+ 15051 21626
= 26337 26182
refl 26336
law 26339
subst 26338 15075 599 15111 26340
spec 26229 599 26235
subst 26335 26336 21672 26341 26342
subst 26335 21672 21623 21677 26343
= 26123 21699
refl 600
law 26346
subst 26345 183 21764 21969 26347
subst 26332 26333 21623 26344 26348
refl 26309
law 26350
subst 26331 600 21623 26349 26351
subst 26310 26311 26127 26330 26352
s 26309
refl 26354
law 26355
subst 26308 26309 26127 26353 26356
subst 26126 26290 26252 26307 26357
subst 26126 26252 26128 26289 26358
subst 26126 26128 26129 26251 26359
subst 26122 183 606 25470 26360
refl 26117
law 26362
subst 26118 26117 23601 26361 26363
subst 26116 23601 26117 26364 5655
mp 25728 26111 26365
subst 22911 23601 26117 26364 5655
mp 25688 26366 26367
subst 16679 8 25178 25657 26368
mp 25179 5655 26369
intro 26370
gen 26371
mp 25144 25177 26372
intro 26373
dne 26374
mp 25115 5655 26375
intro 26376
gen 26377
mp 25066 25113 26378
intro 26379
dne 26380
mp 25022 5655 26381
intro 26382
gen 26383
mp 25011 25020 26384
intro 26385
dne 26386
intro 26387
intro 26388
intro 26389
gen 26390
gen 26391
gen 26392
intro 26393
gen 26394
gen 26395
mp 4308 25008 26396
intro 26397
= 4937 4124
imp 26399 89
all 26400
imp 26401 89
+ 4129 599
= 17 26403
imp 26404 89
all 26405
imp 26406 89
imp 26407 89
imp 26402 26408
imp 26409 89
imp 26410 89
imp 20609 26411
imp 26412 89
imp 26413 89
imp 262 26414
imp 26415 89
imp 26416 89
all 26417
imp 26418 89
imp 26419 89
all 26420
imp 26421 89
imp 4119 1090
all 26423
all 26424
imp 26425 18242
imp 26426 89
imp 26427 89
imp 262 26428
imp 26429 89
imp 26430 89
all 26431
imp 26432 89
imp 26433 89
all 26434
imp 26435 89
imp 2090 2823
imp 26437 89
imp 26438 89
all 26439
imp 26440 89
imp 2791 2147
imp 2101 26442
imp 26443 89
imp 26441 26444
imp 26445 89
imp 26446 89
imp 2821 26447
imp 26448 89
imp 26449 89
imp 2058 26450
imp 26451 89
imp 26452 89
all 26453
imp 26454 89
= 17 4175
imp 2170 26456
imp 26455 26457
imp 26436 26458
= 2783 0
imp 26460 1069
= 64 4317
imp 26462 89
imp 2717 26463
imp 26464 89
imp 26465 89
all 26466
imp 26467 89
imp 26460 89
imp 26469 2727
imp 2626 26470
imp 26471 89
imp 26468 26472
imp 26473 89
imp 26474 89
imp 26461 26475
imp 26476 89
imp 26477 89
imp 2702 26478
imp 26479 89
imp 26480 89
all 26481
imp 26482 89
imp 4102 4176
imp 26483 26484
imp 18046 26485
all 26486
imp 18049 20591
imp 26488 89
imp 26489 89
imp 262 26490
imp 26491 89
imp 26492 89
all 26493
imp 26494 89
imp 26495 89
all 26496
imp 26497 89
* 127 599
= 26499 0
imp 26500 1069
* 142 606
= 64 26502
imp 26503 89
imp 4801 26504
imp 26505 89
imp 26506 89
all 26507
imp 26508 89
imp 26500 89
imp 26510 5723
imp 4771 26511
imp 26512 89
imp 26509 26513
imp 26514 89
imp 26515 89
imp 26501 26516
imp 26517 89
imp 26518 89
imp 4767 26519
imp 26520 89
imp 26521 89
all 26522
imp 26523 89
imp 4837 8381
imp 26525 89
imp 26526 89
all 26527
imp 26528 89
imp 8387 5723
imp 4771 26530
imp 26531 89
imp 26529 26532
imp 26533 89
imp 26534 89
imp 4505 26535
imp 26536 89
imp 26537 89
imp 4823 26538
imp 26539 89
imp 26540 89
all 26541
imp 26542 89
imp 26543 4176
imp 26524 26544
imp 26498 26545
all 26546
all 26547
imp 2706 4049
imp 26549 89
imp 26550 89
imp 262 26551
imp 26552 89
imp 26553 89
all 26554
imp 26555 89
imp 26556 89
all 26557
imp 26558 89
= 21626 0
imp 26560 1069
= 64 21850
imp 26562 89
imp 7123 26563
imp 26564 89
imp 26565 89
all 26566
imp 26567 89
imp 26560 89
imp 26569 5828
imp 5131 26570
imp 26571 89
imp 26568 26572
imp 26573 89
imp 26574 89
imp 26561 26575
imp 26576 89
imp 26577 89
imp 7108 26578
imp 26579 89
imp 26580 89
all 26581
imp 26582 89
imp 5817 8561
imp 26584 89
imp 26585 89
all 26586
imp 26587 89
imp 8567 5828
imp 5131 26589
imp 26590 89
imp 26588 26591
imp 26592 89
imp 26593 89
imp 8545 26594
imp 26595 89
imp 26596 89
imp 5787 26597
imp 26598 89
imp 26599 89
all 26600
imp 26601 89
imp 26602 4104
imp 26583 26603
imp 26559 26604
all 26605
all 26606
all 26607
imp 1397 26608
imp 1884 26609
imp 4790 4049
imp 26611 89
imp 26612 89
imp 262 26613
imp 26614 89
imp 26615 89
all 26616
imp 26617 89
imp 26618 89
all 26619
imp 26620 89
imp 6551 4065
imp 26622 89
imp 26623 89
all 26624
imp 26625 89
imp 4071 5207
imp 5201 26627
imp 26628 89
imp 26626 26629
imp 26630 89
imp 26631 89
imp 4062 26632
imp 26633 89
imp 26634 89
imp 6537 26635
imp 26636 89
imp 26637 89
all 26638
imp 26639 89
imp 5983 2845
imp 26641 89
imp 26642 89
all 26643
imp 26644 89
imp 26645 6559
imp 26646 89
imp 26647 89
imp 4086 26648
imp 26649 89
imp 26650 89
imp 5969 26651
imp 26652 89
imp 26653 89
all 26654
imp 26655 89
imp 26656 4104
imp 26640 26657
imp 26621 26658
all 26659
all 26660
all 26661
imp 2820 26662
imp 2101 26663
all 26664
spec 4114 127 5655
spec 26665 17 26666
spec 26610 51 26667
mp 1063 26668 5655
mp 1705 26669 5655
spec 26548 127 26670
spec 26487 5 26671
spec 26459 1 26672
spec 4149 127 5655
mp 26422 26673 26674
mp 4174 26675 5655
mp 3449 26676 5655
intro 26677
intro 26678
gen 26679
gen 26680
intro 26681
intro 26682
gen 26683
gen 26684
mp 4184 26398 26685
intro 26686
imp 4119 1166
all 26688
all 26689
imp 26690 4138
imp 26691 89
imp 26692 89
imp 262 26693
imp 26694 89
imp 26695 89
all 26696
imp 26697 89
imp 26698 89
all 26699
imp 26700 89
spec 56 1 5655
* 127 142
s 26703
+ 26704 1
= 26705 4124
imp 26706 89
all 26707
imp 26708 89
+ 4129 26703
= 17 26710
imp 26711 89
all 26712
imp 26713 89
imp 26714 89
imp 26709 26715
imp 26716 89
imp 26717 89
imp 26690 26718
imp 26719 89
imp 26720 89
imp 262 26721
imp 26722 89
imp 26723 89
all 26724
imp 26725 89
imp 26726 89
all 26727
imp 26728 89
imp 1180 26729
spec 917 1 5655
spec 916 0 26731
spec 26730 51 26732
spec 317 1 5655
mp 317 26733 26734
subst 26701 55 1 26702 26735
gen 26736
mp 4150 26687 26737
intro 26738
+ 5 142
= 17 26740
= 4063 0
imp 26742 1388
* 282 606
= 64 26744
imp 26745 89
imp 7565 26746
imp 26747 89
imp 26748 89
all 26749
imp 26750 89
imp 26742 89
imp 26752 5723
imp 4771 26753
imp 26754 89
imp 26751 26755
imp 26756 89
imp 26757 89
imp 26743 26758
imp 26759 89
imp 26760 89
imp 7551 26761
imp 26762 89
imp 26763 89
all 26764
imp 26765 89
= 26744 0
imp 26767 996
* 599 777
= 64 26769
imp 26770 89
imp 5817 26771
imp 26772 89
imp 26773 89
all 26774
imp 26775 89
imp 26767 89
imp 26777 5828
imp 5131 26778
imp 26779 89
imp 26776 26780
imp 26781 89
imp 26782 89
imp 26768 26783
imp 26784 89
imp 26785 89
imp 5787 26786
imp 26787 89
imp 26788 89
all 26789
imp 26790 89
+ 17 282
= 1 26792
imp 26791 26793
= 26740 0
imp 2644 26795
imp 4061 26795
+ 606 1524
= 184 26798
imp 26799 89
all 26800
imp 26801 89
imp 26802 2663
all 26803
all 26804
+ 282 777
s 26806
* 26807 5
s 26808
= 752 26809
imp 26810 89
all 26811
imp 26812 89
* 1 26809
+ 26814 127
= 17 26815
imp 26816 89
all 26817
imp 26818 89
imp 26819 89
imp 26813 26820
imp 26821 89
imp 26822 89
imp 26805 26823
imp 26824 89
imp 26825 89
imp 262 26826
imp 26827 89
imp 26828 89
all 26829
imp 26830 89
imp 26831 89
all 26832
imp 26833 89
imp 26834 4065
imp 26835 89
imp 26836 89
all 26837
imp 26838 89
imp 26839 4074
imp 26840 89
imp 26841 89
imp 26797 26842
imp 26843 89
imp 26844 89
imp 26796 26845
imp 26846 89
= 26792 0
imp 4766 26848
imp 26742 26848
+ 777 1471
= 184 26851
imp 26852 89
all 26853
imp 26854 89
imp 26855 4787
all 26856
all 26857
+ 599 810
s 26859
* 26860 5
s 26861
= 752 26862
imp 26863 89
all 26864
imp 26865 89
* 1 26862
+ 26867 127
= 17 26868
imp 26869 89
all 26870
imp 26871 89
imp 26872 89
imp 26866 26873
imp 26874 89
imp 26875 89
imp 26858 26876
imp 26877 89
imp 26878 89
imp 262 26879
imp 26880 89
imp 26881 89
all 26882
imp 26883 89
imp 26884 89
all 26885
imp 26886 89
imp 26887 26746
imp 26888 89
imp 26889 89
all 26890
imp 26891 89
imp 26892 26755
imp 26893 89
imp 26894 89
imp 26850 26895
imp 26896 89
imp 26897 89
imp 26849 26898
imp 26899 89
= 26769 0
imp 26901 996
* 606 810
= 64 26903
imp 26904 89
imp 5983 26905
imp 26906 89
imp 26907 89
all 26908
imp 26909 89
imp 26901 89
imp 26911 5207
imp 5201 26912
imp 26913 89
imp 26910 26914
imp 26915 89
imp 26916 89
imp 26902 26917
imp 26918 89
imp 26919 89
imp 5969 26920
imp 26921 89
imp 26922 89
all 26923
imp 26924 89
+ 127 599
= 1 26926
imp 26925 26927
all 26928
imp 26900 26929
= 26903 0
imp 26931 996
* 777 1524
= 64 26933
imp 26934 89
imp 6146 26935
imp 26936 89
imp 26937 89
all 26938
imp 26939 89
imp 26931 89
imp 26941 6161
imp 6155 26942
imp 26943 89
imp 26940 26944
imp 26945 89
imp 26946 89
imp 26932 26947
imp 26948 89
imp 26949 89
imp 6116 26950
imp 26951 89
imp 26952 89
all 26953
imp 26954 89
imp 26955 1381
all 26956
imp 26788 26957
all 26958
imp 7699 1381
all 26960
imp 5999 26961
all 26962
all 26963
spec 2176 599 5655
spec 26964 884 26965
spec 26959 26740 26966
spec 26930 1 26967
= 4937 1932
imp 26969 89
all 26970
imp 26971 89
+ 1937 599
= 17 26973
imp 26974 89
all 26975
imp 26976 89
imp 26977 89
imp 26972 26978
imp 26979 89
imp 26980 89
imp 2079 26981
imp 26982 89
imp 26983 89
imp 262 26984
imp 26985 89
imp 26986 89
all 26987
imp 26988 89
imp 26989 89
all 26990
imp 26991 89
= 1999 606
imp 26993 89
imp 4801 26994
imp 26995 89
imp 26996 89
all 26997
imp 26998 89
= 5718 17
imp 27000 89
all 27001
imp 27002 89
imp 27003 89
imp 8387 27004
imp 4771 27005
imp 27006 89
imp 26999 27007
imp 27008 89
imp 27009 89
imp 4487 27010
imp 27011 89
imp 27012 89
imp 4767 27013
imp 27014 89
* 1 599
= 27016 0
imp 27017 26848
= 1999 845
imp 27019 89
imp 26887 27020
imp 27021 89
imp 27022 89
all 27023
imp 27024 89
imp 27017 89
imp 27026 27004
imp 4771 27027
imp 27028 89
imp 27025 27029
imp 27030 89
imp 27031 89
imp 27018 27032
imp 27033 89
imp 27034 89
imp 26849 27035
imp 27036 89
imp 4236 27037
imp 27015 27038
imp 8387 27039
imp 4771 27040
imp 6577 1388
= 1223 777
imp 27043 89
imp 6484 27044
imp 27045 89
imp 27046 89
all 27047
imp 27048 89
= 5823 127
imp 27050 89
all 27051
imp 27052 89
imp 27053 89
imp 8567 27054
imp 5131 27055
imp 27056 89
imp 27049 27057
imp 27058 89
imp 27059 89
imp 27042 27060
imp 27061 89
imp 27062 89
imp 6470 27063
imp 27064 89
imp 5786 3966
= 21699 0
imp 27067 3966
imp 3975 5803
all 27069
all 27070
imp 27071 3996
imp 27072 89
imp 27073 89
imp 262 27074
imp 27075 89
imp 27076 89
all 27077
imp 27078 89
imp 27079 89
all 27080
imp 27081 89
= 1223 998
imp 27083 89
imp 27082 27084
imp 27085 89
imp 27086 89
all 27087
imp 27088 89
imp 27067 89
imp 27090 27054
imp 5131 27091
imp 27092 89
imp 27089 27093
imp 27094 89
imp 27095 89
imp 27068 27096
imp 27097 89
imp 27098 89
imp 27066 27099
imp 27100 89
imp 5343 27101
imp 27065 27102
imp 8567 27103
imp 5131 27104
all 27105
imp 6725 2059
= 1223 810
imp 27108 89
imp 5259 27109
imp 27110 89
imp 27111 89
all 27112
imp 27113 89
= 5202 127
imp 27115 89
all 27116
imp 27117 89
imp 27118 89
imp 8747 27119
imp 5201 27120
imp 27121 89
imp 27114 27122
imp 27123 89
imp 27124 89
imp 27107 27125
imp 27126 89
imp 27127 89
imp 5245 27128
imp 27129 89
= 16432 0
imp 5147 27131
* 1 777
= 27133 0
imp 27134 27131
= 184 18620
imp 27136 89
all 27137
imp 27138 89
imp 27139 5165
all 27140
all 27141
s 18649
* 27143 5
s 27144
= 752 27145
imp 27146 89
all 27147
imp 27148 89
* 1 27145
+ 27150 127
= 17 27151
imp 27152 89
all 27153
imp 27154 89
imp 27155 89
imp 27149 27156
imp 27157 89
imp 27158 89
imp 27142 27159
imp 27160 89
imp 27161 89
imp 262 27162
imp 27163 89
imp 27164 89
all 27165
imp 27166 89
imp 27167 89
all 27168
imp 27169 89
= 1223 1075
imp 27171 89
imp 27170 27172
imp 27173 89
imp 27174 89
all 27175
imp 27176 89
imp 27134 89
imp 27178 27119
imp 5201 27179
imp 27180 89
imp 27177 27181
imp 27182 89
imp 27183 89
imp 27135 27184
imp 27185 89
imp 27186 89
imp 27132 27187
imp 27188 89
imp 6596 27189
imp 27130 27190
imp 8747 27191
imp 5201 27192
all 27193
all 27194
= 1223 1524
imp 27196 89
imp 13112 27197
imp 27198 89
imp 27199 89
all 27200
imp 27201 89
= 6156 127
imp 27203 89
all 27204
imp 27205 89
imp 27206 89
imp 9802 27207
imp 6155 27208
imp 27209 89
imp 27202 27210
imp 27211 89
imp 27212 89
imp 17865 27213
imp 27214 89
imp 27215 89
imp 13098 27216
imp 27217 89
imp 6115 3966
* 1 810
= 27220 0
imp 27221 3966
imp 3975 6132
all 27223
all 27224
imp 27225 3996
imp 27226 89
imp 27227 89
imp 262 27228
imp 27229 89
imp 27230 89
all 27231
imp 27232 89
imp 27233 89
all 27234
imp 27235 89
= 1223 1885
imp 27237 89
imp 27236 27238
imp 27239 89
imp 27240 89
all 27241
imp 27242 89
imp 27221 89
imp 27244 27207
imp 6155 27245
imp 27246 89
imp 27243 27247
imp 27248 89
imp 27249 89
imp 27222 27250
imp 27251 89
imp 27252 89
imp 27219 27253
imp 27254 89
imp 6744 27255
imp 27218 27256
imp 9802 27257
imp 6155 27258
all 27259
all 27260
all 27261
imp 13285 2092
imp 27263 89
imp 27264 89
all 27265
imp 27266 89
= 6259 127
imp 27268 89
all 27269
imp 27270 89
imp 27271 89
imp 2102 27272
imp 6258 27273
imp 27274 89
imp 27267 27275
imp 27276 89
imp 27277 89
imp 2060 27278
imp 27279 89
imp 27280 89
imp 13271 27281
imp 27282 89
imp 6218 3966
imp 3975 6235
all 27285
all 27286
imp 27287 3996
imp 27288 89
imp 27289 89
imp 262 27290
imp 27291 89
imp 27292 89
all 27293
imp 27294 89
imp 27295 89
all 27296
imp 27297 89
imp 27298 4009
imp 27299 89
imp 27300 89
all 27301
imp 27302 89
imp 4015 27272
imp 6258 27304
imp 27305 89
imp 27303 27306
imp 27307 89
imp 27308 89
imp 3970 27309
imp 27310 89
imp 27311 89
imp 27284 27312
imp 27313 89
imp 6902 27314
imp 27283 27315
imp 2102 27316
imp 6258 27317
all 27318
all 27319
all 27320
all 27321
spec 4035 599 5655
spec 27322 282 27323
spec 27262 5 27324
spec 27195 1 27325
spec 27106 142 27326
spec 27041 127 27327
mp 2626 27328 5655
mp 2639 27329 5655
mp 4099 27330 5655
mp 26992 27331 5655
mp 26847 26968 27332
spec 26794 17 27333
mp 26766 27334 5655
mp 26741 5655 27335
intro 27336
gen 27337
mp 4101 5655 27338
intro 27339
dne 27340
intro 27341
intro 27342
intro 27343
gen 27344
gen 27345
gen 27346
intro 27347
intro 27348
gen 27349
gen 27350
gen 27351
mp 4115 26739 27352
intro 27353
= 148 0
imp 2644 27355
= 283 0
imp 27357 27355
+ 1524 777
= 184 27359
imp 27360 89
all 27361
imp 27362 89
imp 27363 2663
all 27364
all 27365
s 1789
* 27367 5
s 27368
= 752 27369
imp 27370 89
all 27371
imp 27372 89
* 1 27369
+ 27374 127
= 17 27375
imp 27376 89
all 27377
imp 27378 89
imp 27379 89
imp 27373 27380
imp 27381 89
imp 27382 89
imp 27366 27383
imp 27384 89
imp 27385 89
imp 262 27386
imp 27387 89
imp 27388 89
all 27389
imp 27390 89
imp 27391 89
all 27392
imp 27393 89
= 3968 21610
imp 27395 89
imp 27394 27396
imp 27397 89
imp 27398 89
all 27399
imp 27400 89
imp 27357 89
= 2685 142
imp 27403 89
all 27404
imp 27405 89
imp 27406 89
imp 27402 27407
imp 2626 27408
imp 27409 89
imp 27401 27410
imp 27411 89
imp 27412 89
imp 27358 27413
imp 27414 89
imp 27415 89
imp 27356 27416
imp 27417 89
= 247 51
imp 27419 89
all 27420
imp 27421 89
spec 196 51 5655
imp 14079 1288
imp 4771 27424
imp 123 1288
imp 934 27426
all 27427
spec 140 246 5655
spec 27428 599 27429
spec 27425 51 27430
mp 2626 27431 5655
mp 2644 27432 5655
mp 27422 27423 27433
intro 27434
dne 27435
intro 27436
mp 27356 5655 27437
= 0 283
= 319 21610
imp 27440 89
all 27441
imp 27442 89
spec 9132 283 9133
= 319 163
imp 27445 89
all 27446
imp 27447 89
imp 332 27448
imp 580 27449
spec 339 5 5655
spec 27450 282 27451
imp 2124 1757
imp 27453 89
imp 27454 89
imp 262 27455
imp 27456 89
imp 27457 89
all 27458
imp 27459 89
imp 27460 89
all 27461
imp 27462 89
imp 2717 332
imp 5343 332
all 27465
spec 1238 599 5655
mp 2626 23482 5655
mp 4479 27467 27468
spec 27466 17 27469
spec 27464 5 27470
mp 27463 27471 5655
mp 328 27452 27472
mp 4894 27473 7221
mp 27443 27444 27474
= 1 21610
refl 283
law 27477
subst 27476 283 0 5655 27478
mp 27439 27475 27479
intro 27480
mp 27357 27481 5655
intro 27482
dne 27483
intro 27484
mp 27358 5655 27485
= 26705 3982
imp 27487 89
all 27488
imp 27489 89
+ 3987 26703
= 17 27491
imp 27492 89
all 27493
imp 27494 89
imp 27495 89
imp 27490 27496
imp 27497 89
imp 27498 89
imp 3978 27499
imp 27500 89
imp 27501 89
imp 262 27502
imp 27503 89
imp 27504 89
all 27505
imp 27506 89
imp 27507 89
all 27508
imp 27509 89
* 64 127
= 27511 283
imp 27512 89
imp 27510 27513
imp 27514 89
spec 27399 64 5655
s 2414
+ 27517 1
= 27518 27369
imp 27519 89
all 27520
imp 27521 89
+ 27374 2414
= 17 27523
imp 27524 89
all 27525
imp 27526 89
imp 27527 89
imp 27522 27528
imp 27529 89
imp 27530 89
imp 27366 27531
imp 27532 89
imp 27533 89
imp 262 27534
imp 27535 89
imp 27536 89
all 27537
imp 27538 89
imp 27539 89
all 27540
imp 27541 89
imp 2717 27542
+ 1471 599
= 184 27544
imp 27545 89
all 27546
imp 27547 89
imp 27548 4787
all 27549
all 27550
+ 810 142
s 27552
* 27553 5
s 27554
= 1799 27555
imp 27556 89
all 27557
imp 27558 89
* 1 27555
+ 27560 1797
= 17 27561
imp 27562 89
all 27563
imp 27564 89
imp 27565 89
imp 27559 27566
imp 27567 89
imp 27568 89
imp 27551 27569
imp 27570 89
imp 27571 89
imp 262 27572
imp 27573 89
imp 27574 89
all 27575
imp 27576 89
imp 27577 89
all 27578
imp 27579 89
imp 5343 27580
all 27581
+ 2647 599
= 184 27583
imp 27584 89
all 27585
imp 27586 89
imp 27587 5803
all 27588
all 27589
+ 1524 142
s 27591
* 27592 5
s 27593
= 1799 27594
imp 27595 89
all 27596
imp 27597 89
* 1 27594
+ 27599 1797
= 17 27600
imp 27601 89
all 27602
imp 27603 89
imp 27604 89
imp 27598 27605
imp 27606 89
imp 27607 89
imp 27590 27608
imp 27609 89
imp 27610 89
imp 262 27611
imp 27612 89
imp 27613 89
all 27614
imp 27615 89
imp 27616 89
all 27617
imp 27618 89
imp 6596 27619
all 27620
all 27621
imp 4236 27622
imp 1793 5165
all 27624
all 27625
imp 27626 1817
imp 27627 89
imp 27628 89
imp 262 27629
imp 27630 89
imp 27631 89
all 27632
imp 27633 89
imp 27634 89
all 27635
imp 27636 89
imp 6744 27637
all 27638
all 27639
imp 5343 27640
all 27641
spec 1834 599 5655
spec 27642 142 27643
spec 27623 1 27644
mp 2090 27645 5655
spec 27582 17 27646
spec 27543 5 27647
mp 27463 27648 5655
mp 27510 5655 27649
* 1341 142
= 27651 1
* 5 1223
* 17 1028
= 27654 70
refl 27653
law 27656
subst 27655 1223 282 5655 27657
* 1 962
= 1 27654
= 27654 1
* 1341 1
* 5 70
= 27662 27663
spec 86 1 5655
spec 85 5 27665
spec 27664 127 27666
* 59 127
* 69 142
= 27669 3968
= 70 1999
spec 66 5 5655
spec 27671 1 27672
refl 27668
law 27674
subst 27670 59 64 27673 27675
= 1 27669
* 163 1
* 127 59
= 27678 27679
all 27680
spec 86 5 5655
spec 27681 1 27682
spec 84 127 27683
subst 27677 27668 27653 27684 27675
subst 27661 27668 27511 27676 27685
subst 27661 27511 27659 27667 27686
subst 27660 27653 27659 27687 27657
subst 27652 27659 27653 27688 27667
subst 27652 27653 283 27658 27689
mp 27512 27650 27690
intro 27691
mp 27515 27516 27692
intro 27693
mp 27401 5655 27694
= 3968 599
imp 27696 89
imp 4236 27697
imp 27698 89
imp 27699 89
all 27700
imp 27701 89
imp 2639 27407
imp 2626 27703
imp 27704 89
imp 27702 27705
imp 27706 89
imp 27707 89
imp 7370 27708
imp 27709 89
imp 27710 89
imp 4222 27711
imp 27712 89
imp 4766 2638
imp 18783 5181
imp 27715 89
imp 27716 89
imp 262 27717
imp 27718 89
imp 27719 89
all 27720
imp 27721 89
imp 27722 89
all 27723
imp 27724 89
imp 27725 8381
imp 27726 89
imp 27727 89
all 27728
imp 27729 89
imp 27730 26532
imp 27731 89
imp 27732 89
imp 18906 27733
imp 27734 89
imp 27735 89
imp 27714 27736
imp 27737 89
imp 27738 26531
imp 26599 26590
all 27740
imp 5999 5990
all 27742
all 27743
spec 2039 599 5655
spec 27744 282 27745
spec 27741 142 27746
spec 27739 127 27747
mp 27713 27748 5655
mp 2626 27749 5655
mp 2639 27750 5655
intro 27751
intro 27752
mp 27409 27695 27753
intro 27754
mp 27412 27486 27755
intro 27756
mp 27415 27438 27757
intro 27758
intro 27759
mp 2091 5655 5655
intro 27761
intro 27762
mp 2093 5655 27763
intro 27764
dne 27765
mp 2091 27760 27766
intro 27767
mp 2090 5655 5655
intro 27769
intro 27770
mp 2093 5655 27771
intro 27772
dne 27773
mp 2090 27768 27774
intro 27775
mp 2094 27776 5655
mp 27418 5655 27777
intro 27778
gen 27779
mp 2096 5655 27780
intro 27781
dne 27782
intro 27783
mp 2110 5655 5655
intro 27785
intro 27786
mp 2112 5655 27787
intro 27788
dne 27789
mp 2110 27784 27790
intro 27791
mp 2097 5655 5655
intro 27793
intro 27794
mp 2112 5655 27795
intro 27796
dne 27797
mp 2097 27792 27798
intro 27799
mp 2113 5655 5655
intro 27801
intro 27802
mp 2115 5655 27803
intro 27804
dne 27805
mp 2113 27800 27806
intro 27807
mp 2060 5655 5655
intro 27809
intro 27810
mp 2115 5655 27811
intro 27812
dne 27813
mp 2060 27808 27814
intro 27815
mp 2116 5655 5655
intro 27817
intro 27818
mp 2118 5655 27819
intro 27820
dne 27821
mp 2116 27816 27822
intro 27823
mp 2058 5655 5655
intro 27825
intro 27826
mp 2118 5655 27827
intro 27828
dne 27829
mp 2058 27824 27830
intro 27831
mp 2119 27832 5655
intro 27833
intro 27834
intro 27835
intro 27836
gen 27837
gen 27838
gen 27839
gen 27840
gen 27841
gen 27842
mp 4036 27354 27843
intro 27844
s 6
+ 27846 1
= 27847 127
imp 27848 89
all 27849
imp 27850 89
+ 3817 1532
= 184 27852
imp 27853 89
all 27854
imp 27855 89
imp 27856 1491
all 27857
all 27858
+ 3826 876
s 27860
* 27861 5
s 27862
= 752 27863
imp 27864 89
all 27865
imp 27866 89
* 1 27863
+ 27868 127
= 17 27869
imp 27870 89
all 27871
imp 27872 89
imp 27873 89
imp 27867 27874
imp 27875 89
imp 27876 89
imp 27859 27877
imp 27878 89
imp 27879 89
imp 262 27880
imp 27881 89
imp 27882 89
all 27883
imp 27884 89
imp 27885 89
all 27886
imp 27887 89
imp 27888 3878
imp 27889 89
imp 27890 89
all 27891
imp 27892 89
imp 27893 3944
all 27894
all 27895
imp 27851 27896
imp 3948 27897
all 27898
+ 4309 0
= 184 27900
imp 27901 89
all 27902
imp 27903 89
imp 27904 1491
all 27905
all 27906
+ 4317 0
s 27908
* 27909 5
s 27910
= 752 27911
imp 27912 89
all 27913
imp 27914 89
* 1 27911
+ 27916 127
= 17 27917
imp 27918 89
all 27919
imp 27920 89
imp 27921 89
imp 27915 27922
imp 27923 89
imp 27924 89
imp 27907 27925
imp 27926 89
imp 27927 89
imp 262 27928
imp 27929 89
imp 27930 89
all 27931
imp 27932 89
imp 27933 89
all 27934
imp 27935 89
imp 27936 3724
imp 27937 89
imp 27938 89
all 27939
imp 27940 89
imp 4345 4387
imp 27942 89
imp 27943 89
all 27944
imp 27945 89
imp 27946 119
imp 27941 27947
all 27948
all 27949
imp 328 27950
ind 3948
imp 3918 4258
imp 27953 89
imp 27954 89
all 27955
imp 27956 89
imp 3943 2429
imp 27957 27958
imp 7589 89
imp 23823 27960
imp 27961 89
imp 27962 89
all 27963
imp 27964 89
imp 23823 23855
imp 27966 89
imp 27967 89
all 27968
imp 27969 89
imp 27970 119
imp 27965 27971
all 27972
imp 24003 3550
imp 27974 89
imp 27975 89
all 27976
imp 27977 89
imp 24003 3577
imp 27979 89
imp 27980 89
all 27981
imp 27982 89
imp 27983 119
imp 27978 27984
all 27985
all 27986
spec 3587 436 5655
spec 27987 127 27988
spec 27973 5 27989
spec 27959 1 27990
imp 1660 4258
imp 27992 89
imp 27993 89
all 27994
imp 27995 89
+ 436 0
+ 2414 0
= 27998 1
= 1 2414
= 1706 3968
spec 66 127 5655
spec 28001 17 28002
refl 436
law 28004
subst 28000 436 2542 28003 28005
+ 2542 0
add0 2542
law 28008
= 27998 19747
refl 27997
law 28011
subst 28010 436 2542 28003 28012
subst 27999 28007 2542 28009 28013
subst 27999 2542 436 28006 28014
subst 27996 27997 436 28015 5655
mp 4350 27991 28016
mp 27946 28017 5655
intro 28018
intro 28019
gen 28020
gen 28021
intro 28022
mp 27951 27952 28023
+ 23788 810
= 184 28025
imp 28026 89
all 28027
imp 28028 89
imp 28029 1491
all 28030
all 28031
+ 4309 606
s 28033
* 28034 5
s 28035
= 752 28036
imp 28037 89
all 28038
imp 28039 89
* 1 28036
+ 28041 127
= 17 28042
imp 28043 89
all 28044
imp 28045 89
imp 28046 89
imp 28040 28047
imp 28048 89
imp 28049 89
imp 28032 28050
imp 28051 89
imp 28052 89
imp 262 28053
imp 28054 89
imp 28055 89
all 28056
imp 28057 89
imp 28058 89
all 28059
imp 28060 89
imp 28061 23855
imp 28062 89
imp 28063 89
all 28064
imp 28065 89
imp 28066 89
all 28067
+ 23968 1524
= 184 28069
imp 28070 89
all 28071
imp 28072 89
imp 28073 1491
all 28074
all 28075
s 3818
* 28077 5
s 28078
= 752 28079
imp 28080 89
all 28081
imp 28082 89
* 1 28079
+ 28084 127
= 17 28085
imp 28086 89
all 28087
imp 28088 89
imp 28089 89
imp 28083 28090
imp 28091 89
imp 28092 89
imp 28076 28093
imp 28094 89
imp 28095 89
imp 262 28096
imp 28097 89
imp 28098 89
all 28099
imp 28100 89
imp 28101 89
all 28102
imp 28103 89
imp 28104 3403
imp 28105 89
imp 28106 89
all 28107
imp 28108 89
imp 28109 89
all 28110
imp 28111 89
spec 3412 2415 5655
spec 28112 142 28113
+ 4317 650
= 28115 0
imp 28116 996
= 64 27860
imp 28118 89
imp 4837 28119
imp 28120 89
imp 28121 89
all 28122
imp 28123 89
imp 28116 89
imp 28125 5723
imp 4771 28126
imp 28127 89
imp 28124 28128
imp 28129 89
imp 28130 89
imp 28117 28131
imp 28132 89
imp 28133 89
imp 4823 28134
imp 28135 89
imp 28136 89
all 28137
imp 28138 89
imp 2637 28139
imp 28140 5741
imp 28141 89
imp 28142 89
all 28143
= 27860 0
imp 28145 996
+ 4309 1930
= 64 28147
imp 28148 89
imp 1222 28149
imp 28150 89
imp 28151 89
all 28152
imp 28153 89
imp 28145 89
imp 28155 1402
imp 990 28156
imp 28157 89
imp 28154 28158
imp 28159 89
imp 28160 89
imp 28146 28161
imp 28162 89
imp 28163 89
imp 1257 28164
imp 28165 89
imp 28166 89
all 28167
imp 28168 89
imp 1387 28169
imp 28170 1420
imp 28171 89
imp 28172 89
all 28173
imp 28174 89
+ 2742 386
spec 1734 28176 5655
spec 28175 282 28177
= 13 127
imp 28104 23962
imp 28180 89
imp 28181 89
all 28182
imp 28183 89
+ 24009 1471
= 184 28185
imp 28186 89
all 28187
imp 28188 89
imp 28189 1491
all 28190
all 28191
s 28025
* 28193 5
s 28194
= 752 28195
imp 28196 89
all 28197
imp 28198 89
* 1 28195
+ 28200 127
= 17 28201
imp 28202 89
all 28203
imp 28204 89
imp 28205 89
imp 28199 28206
imp 28207 89
imp 28208 89
imp 28192 28209
imp 28210 89
imp 28211 89
imp 262 28212
imp 28213 89
imp 28214 89
all 28215
imp 28216 89
imp 28217 89
all 28218
imp 28219 89
imp 28220 5281
imp 28221 89
imp 28222 89
all 28223
imp 28224 89
imp 24044 22912
imp 28226 89
imp 28227 89
all 28228
imp 28229 89
imp 28230 2429
imp 28225 28231
+ 24058 2647
= 184 28233
imp 28234 89
all 28235
imp 28236 89
imp 28237 1491
all 28238
all 28239
s 28069
* 28241 5
s 28242
= 752 28243
imp 28244 89
all 28245
imp 28246 89
* 1 28243
+ 28248 127
= 17 28249
imp 28250 89
all 28251
imp 28252 89
imp 28253 89
imp 28247 28254
imp 28255 89
imp 28256 89
imp 28240 28257
imp 28258 89
imp 28259 89
imp 262 28260
imp 28261 89
imp 28262 89
all 28263
imp 28264 89
imp 28265 89
all 28266
imp 28267 89
imp 28268 13134
imp 28269 89
imp 28270 89
all 28271
imp 28272 89
imp 25237 119
imp 28273 28274
all 28275
= 1495 606
imp 28277 89
all 28278
imp 28279 89
= 1495 650
imp 28281 89
all 28282
imp 28283 89
= 4937 876
imp 28285 89
all 28286
imp 28287 89
imp 5873 5873
imp 28288 28289
spec 20717 648 20719
spec 28290 599 28291
spec 107 648 5655
mp 28284 28292 28293
s 650
+ 28295 1
= 28296 606
imp 28297 89
all 28298
imp 28299 89
= 1495 28295
imp 28301 89
all 28302
imp 28303 89
= 4937 20733
imp 28305 89
all 28306
imp 28307 89
+ 20733 1
= 28309 5
imp 28310 89
all 28311
imp 28312 89
imp 28313 5873
imp 28308 28314
spec 20717 887 20719
spec 28315 599 28316
spec 117 648 5655
mp 28304 28317 28318
mp 28300 28319 5655
mp 28280 28294 28320
mp 28280 5655 28321
spec 28276 5 28322
spec 28232 17 28323
mp 28184 28324 5655
mp 24008 28325 5655
subst 1381 5 17 28326 7496
imp 5817 28149
imp 28328 89
imp 28329 89
all 28330
imp 28331 89
imp 28155 5828
imp 5131 28333
imp 28334 89
imp 28332 28335
imp 28336 89
imp 28337 89
imp 28146 28338
imp 28339 89
imp 28340 89
imp 5787 28341
imp 28342 89
imp 28343 89
all 28344
imp 28345 89
imp 5781 28346
imp 28347 5846
imp 28348 89
imp 28349 206
= 319 650
imp 28351 89
all 28352
imp 28353 89
+ 4309 17
= 28355 0
imp 28356 996
+ 3817 127
= 64 28358
imp 28359 89
imp 5983 28360
imp 28361 89
imp 28362 89
all 28363
imp 28364 89
imp 28356 89
imp 28366 5207
imp 5201 28367
imp 28368 89
imp 28365 28369
imp 28370 89
imp 28371 89
imp 28357 28372
imp 28373 89
imp 28374 89
imp 5969 28375
imp 28376 89
imp 28377 89
all 28378
imp 28379 89
imp 5142 28380
imp 28381 6005
imp 28382 89
imp 28383 206
all 28384
imp 4491 28385
imp 332 28386
+ 18747 17
= 28388 0
imp 28389 996
+ 17919 127
= 64 28391
imp 28392 89
imp 6146 28393
imp 28394 89
imp 28395 89
all 28396
imp 28397 89
imp 28389 89
imp 28399 6161
imp 6155 28400
imp 28401 89
imp 28398 28402
imp 28403 89
imp 28404 89
imp 28390 28405
imp 28406 89
imp 28407 89
imp 6116 28408
imp 28409 89
imp 28410 89
all 28411
imp 28412 89
imp 6110 28413
imp 28414 6179
imp 28415 89
imp 28416 206
all 28417
imp 17776 28418
imp 332 28419
all 28420
spec 3815 599 5655
spec 28421 282 28422
spec 28387 648 28423
spec 323 142 5655
mp 28354 28424 28425
mp 28300 28426 5655
spec 28350 1 28427
mp 28142 28428 5655
subst 1373 1 0 28429 7299
subst 19285 0 1 28430 21959
subst 28179 17 5 28327 28431
+ 4317 282
s 28433
= 28434 0
imp 28435 996
= 64 3828
imp 28437 89
imp 4837 28438
imp 28439 89
imp 28440 89
all 28441
imp 28442 89
imp 28435 89
imp 28444 5723
imp 4771 28445
imp 28446 89
imp 28443 28447
imp 28448 89
imp 28449 89
imp 28436 28450
imp 28451 89
imp 28452 89
imp 4823 28453
imp 28454 89
imp 28455 89
all 28456
imp 28457 89
imp 2637 28458
imp 28459 5741
imp 28460 89
= 184 28241
imp 28462 89
all 28463
imp 28464 89
imp 28465 1491
all 28466
all 28467
s 28077
* 28469 5
s 28470
= 752 28471
imp 28472 89
all 28473
imp 28474 89
* 1 28471
+ 28476 127
= 17 28477
imp 28478 89
all 28479
imp 28480 89
imp 28481 89
imp 28475 28482
imp 28483 89
imp 28484 89
imp 28468 28485
imp 28486 89
imp 28487 89
imp 262 28488
imp 28489 89
imp 28490 89
all 28491
imp 28492 89
imp 28493 89
all 28494
imp 28495 89
imp 28496 23140
imp 28497 89
imp 28498 89
all 28499
imp 28500 89
s 28185
= 184 28502
imp 28503 89
all 28504
imp 28505 89
imp 28506 1491
all 28507
all 28508
s 28193
* 28510 5
s 28511
= 752 28512
imp 28513 89
all 28514
imp 28515 89
* 1 28512
+ 28517 127
= 17 28518
imp 28519 89
all 28520
imp 28521 89
imp 28522 89
imp 28516 28523
imp 28524 89
imp 28525 89
imp 28509 28526
imp 28527 89
imp 28528 89
imp 262 28529
imp 28530 89
imp 28531 89
all 28532
imp 28533 89
imp 28534 89
all 28535
imp 28536 89
imp 28537 23219
imp 28538 89
imp 28539 89
all 28540
imp 28541 89
= 3828 0
imp 28543 996
= 64 28034
imp 28545 89
imp 5817 28546
imp 28547 89
imp 28548 89
all 28549
imp 28550 89
imp 28543 89
imp 28552 5828
imp 5131 28553
imp 28554 89
imp 28551 28555
imp 28556 89
imp 28557 89
imp 28544 28558
imp 28559 89
imp 28560 89
imp 5787 28561
imp 28562 89
imp 28563 89
all 28564
imp 28565 89
imp 5781 28566
imp 28567 5846
imp 28568 89
imp 28569 24217
imp 28542 28570
imp 28225 28571
imp 28268 13050
imp 28573 89
imp 28574 89
all 28575
imp 28576 89
s 28233
= 184 28578
imp 28579 89
all 28580
imp 28581 89
imp 28582 1491
all 28583
all 28584
s 28241
* 28586 5
s 28587
= 752 28588
imp 28589 89
all 28590
imp 28591 89
* 1 28588
+ 28593 127
= 17 28594
imp 28595 89
all 28596
imp 28597 89
imp 28598 89
imp 28592 28599
imp 28600 89
imp 28601 89
imp 28585 28602
imp 28603 89
imp 28604 89
imp 262 28605
imp 28606 89
imp 28607 89
all 28608
imp 28609 89
imp 28610 89
all 28611
imp 28612 89
imp 28613 13134
imp 28614 89
imp 28615 89
all 28616
imp 28617 89
= 28034 0
imp 28619 996
= 64 28077
imp 28621 89
imp 5983 28622
imp 28623 89
imp 28624 89
all 28625
imp 28626 89
imp 28619 89
imp 28628 5207
imp 5201 28629
imp 28630 89
imp 28627 28631
imp 28632 89
imp 28633 89
imp 28620 28634
imp 28635 89
imp 28636 89
imp 5969 28637
imp 28638 89
imp 28639 89
all 28640
imp 28641 89
imp 5142 28642
imp 28643 6005
imp 28644 89
imp 28645 24293
imp 28618 28646
imp 28577 28647
all 28648
+ 24848 3035
= 184 28650
imp 28651 89
all 28652
imp 28653 89
imp 28654 1491
all 28655
all 28656
* 28502 5
s 28658
= 752 28659
imp 28660 89
all 28661
imp 28662 89
* 1 28659
+ 28664 127
= 17 28665
imp 28666 89
all 28667
imp 28668 89
imp 28669 89
imp 28663 28670
imp 28671 89
imp 28672 89
imp 28657 28673
imp 28674 89
imp 28675 89
imp 262 28676
imp 28677 89
imp 28678 89
all 28679
imp 28680 89
imp 28681 89
all 28682
imp 28683 89
imp 28684 13265
imp 28685 89
imp 28686 89
all 28687
imp 28688 89
s 28650
= 184 28690
imp 28691 89
all 28692
imp 28693 89
imp 28694 1491
all 28695
all 28696
s 28502
* 28698 5
s 28699
= 752 28700
imp 28701 89
all 28702
imp 28703 89
* 1 28700
+ 28705 127
= 17 28706
imp 28707 89
all 28708
imp 28709 89
imp 28710 89
imp 28704 28711
imp 28712 89
imp 28713 89
imp 28697 28714
imp 28715 89
imp 28716 89
imp 262 28717
imp 28718 89
imp 28719 89
all 28720
imp 28721 89
imp 28722 89
all 28723
imp 28724 89
imp 28725 13307
imp 28726 89
imp 28727 89
all 28728
imp 28729 89
= 28077 0
imp 28731 996
= 64 28193
imp 28733 89
imp 6146 28734
imp 28735 89
imp 28736 89
all 28737
imp 28738 89
imp 28731 89
imp 28740 6161
imp 6155 28741
imp 28742 89
imp 28739 28743
imp 28744 89
imp 28745 89
imp 28732 28746
imp 28747 89
imp 28748 89
imp 6116 28749
imp 28750 89
imp 28751 89
all 28752
imp 28753 89
imp 6110 28754
imp 28755 6179
imp 28756 89
imp 28757 3759
imp 28730 28758
imp 28689 28759
all 28760
all 28761
+ 25289 3064
= 184 28763
imp 28764 89
all 28765
imp 28766 89
imp 28767 1491
all 28768
all 28769
* 28578 5
s 28771
= 752 28772
imp 28773 89
all 28774
imp 28775 89
* 1 28772
+ 28777 127
= 17 28778
imp 28779 89
all 28780
imp 28781 89
imp 28782 89
imp 28776 28783
imp 28784 89
imp 28785 89
imp 28770 28786
imp 28787 89
imp 28788 89
imp 262 28789
imp 28790 89
imp 28791 89
all 28792
imp 28793 89
imp 28794 89
all 28795
imp 28796 89
imp 28797 3661
imp 28798 89
imp 28799 89
all 28800
imp 28801 89
s 28763
= 184 28803
imp 28804 89
all 28805
imp 28806 89
imp 28807 1491
all 28808
all 28809
s 28578
* 28811 5
s 28812
= 752 28813
imp 28814 89
all 28815
imp 28816 89
* 1 28813
+ 28818 127
= 17 28819
imp 28820 89
all 28821
imp 28822 89
imp 28823 89
imp 28817 28824
imp 28825 89
imp 28826 89
imp 28810 28827
imp 28828 89
imp 28829 89
imp 262 28830
imp 28831 89
imp 28832 89
all 28833
imp 28834 89
imp 28835 89
all 28836
imp 28837 89
imp 28838 3724
imp 28839 89
imp 28840 89
all 28841
imp 28842 89
= 28193 0
imp 28844 996
= 64 28241
imp 28846 89
imp 1914 28847
imp 28848 89
imp 28849 89
all 28850
imp 28851 89
imp 28844 89
imp 28853 1922
imp 1884 28854
imp 28855 89
imp 28852 28856
imp 28857 89
imp 28858 89
imp 28845 28859
imp 28860 89
imp 28861 89
imp 3433 28862
imp 28863 89
imp 28864 89
all 28865
imp 28866 89
imp 3522 28867
imp 28868 3756
imp 28869 89
imp 28870 3759
imp 28843 28871
imp 28802 28872
all 28873
all 28874
all 28875
+ 2783 142
spec 3766 28877 5655
spec 28876 599 28878
spec 28762 5 28879
spec 28649 127 28880
spec 28572 1 28881
mp 28184 28882 5655
+ 2783 648
s 28877
= 28115 1
* 282 599
+ 142 28887
+ 51 28888
= 1 28434
= 28434 1
+ 28888 51
* 599 606
+ 282 28893
+ 28894 51
= 28895 1
+ 51 28887
+ 142 28897
spec 16403 28887 16409
+ 28887 51
+ 142 28900
+ 28893 51
+ 282 28902
= 28903 1978
+ 28893 1
+ 1 28893
= 28905 28906
spec 15 28887 5655
spec 28907 51 28908
refl 28901
law 28910
subst 28904 28900 28897 28909 28911
+ 28894 1
+ 282 28905
= 28913 28914
+ 18470 1
= 28916 16404
all 28917
spec 23 142 5655
spec 28918 28887 28919
spec 28915 51 28920
subst 28896 28901 28898 28912 28921
subst 28896 28898 28889 28899 28922
s 28888
= 1 28895
+ 28888 0
s 28926
+ 28894 0
s 28928
= 28929 208
add0 28888
law 28931
refl 28927
law 28933
subst 28930 28926 28888 28932 28934
addS 28888 0
law 28936
subst 28896 28927 28924 28935 28937
refl 28892
law 28939
subst 28925 28892 28924 28938 28940
= 28434 208
= 28433 1
+ 28887 142
spec 28907 142 28908
= 28433 15794
spec 21700 282 21701
refl 28877
law 28948
subst 28946 2783 28887 28947 28949
subst 28943 28944 28888 28945 28950
refl 28885
law 28952
subst 28942 28877 28888 28951 28953
subst 28891 28924 28892 28941 28954
subst 28891 28892 28889 28923 28955
subst 28890 28885 28889 28956 28953
+ 28887 16556
+ 28893 21297
= 28959 1
+ 51 28944
+ 28893 282
+ 51 28962
= 28963 319
refl 28961
law 28965
subst 28964 28944 28888 28945 28966
+ 28893 319
+ 51 28905
= 28968 28969
* 606 777
+ 28971 8
+ 28971 1
+ 5 28973
= 28972 28974
all 28975
spec 34 28887 5655
spec 28976 51 28977
spec 28970 142 28978
subst 28960 28961 28889 28967 28979
+ 28887 648
+ 28893 650
= 28982 28905
refl 28981
law 28984
subst 28983 648 16556 21375 28985
+ 1 650
= 28115 28987
refl 28884
law 28989
subst 28988 2783 28887 28947 28990
subst 28886 28981 28958 28986 28991
subst 28886 28958 28889 28980 28992
subst 28886 28889 28885 28957 28993
subst 23504 28884 28885 28994 5655
mp 28501 28883 28995
subst 22789 28884 28885 28994 5655
mp 28461 28996 28997
subst 8058 8 17 28432 28998
mp 19817 5655 28999
intro 29000
gen 29001
mp 28144 28178 29002
intro 29003
dne 29004
mp 37 5655 29005
intro 29006
gen 29007
mp 28068 28114 29008
intro 29009
dne 29010
intro 29011
intro 29012
gen 29013
gen 29014
intro 29015
intro 29016
gen 29017
mp 27899 28024 29018
gen 29019
gen 29020
mp 3951 27845 29021
intro 29022
= 341 532
imp 29024 89
all 29025
imp 29026 89
imp 29027 89
= 59 2415
imp 29029 89
all 29030
imp 29031 89
imp 29032 89
= 3784 0
imp 29034 996
= 64 28877
imp 29036 89
imp 1222 29037
imp 29038 89
imp 29039 89
all 29040
imp 29041 89
imp 29034 89
imp 29043 1402
imp 990 29044
imp 29045 89
imp 29042 29046
imp 29047 89
imp 29048 89
imp 29035 29049
imp 29050 89
imp 29051 89
imp 1257 29052
imp 29053 89
imp 29054 89
all 29055
imp 29056 89
imp 1387 29057
imp 29058 1420
imp 29059 89
imp 29060 206
all 29061
imp 29033 29062
spec 3776 2190 5655
spec 29063 17 29064
imp 722 201
imp 2471 29066
spec 13368 17 13369
spec 29067 1 29068
mp 510 29069 5655
imp 207 722
imp 1710 29071
spec 3780 17 5655
spec 29072 1 29073
= 341 436
imp 29075 89
all 29076
imp 29077 89
= 1706 2414
imp 29079 89
all 29080
imp 29081 89
= 1706 19819
imp 29083 89
all 29084
imp 29085 89
imp 29086 1710
imp 29082 29087
= 1917 18
imp 29089 89
all 29090
imp 29091 89
imp 29092 1921
imp 2010 29093
all 29094
spec 2270 17 5655
spec 29095 69 29096
spec 29088 1 29097
= 69 69
spec 29076 5 5655
refl 69
law 29101
mp 29099 29100 29102
intro 29103
mp 29078 29098 29104
mp 29027 29105 5655
mp 1401 29074 29106
mp 332 21067 5655
mp 7208 29108 17622
intro 29109
mp 207 29107 29110
mp 136 29070 29111
mp 195 13363 29112
intro 29113
mp 29028 29065 29114
intro 29115
intro 29116
gen 29117
gen 29118
gen 29119
mp 3816 29023 29120
intro 29121
all 4404
imp 29123 89
= 128 163
imp 29125 89
all 29126
imp 29127 89
= 143 161
imp 29129 89
all 29130
imp 29131 89
imp 22111 722
imp 29132 29133
spec 20525 70 20526
spec 29134 5 29135
= 143 2321
imp 29137 89
all 29138
imp 29139 89
imp 332 29140
spec 362 17 5655
spec 29141 1 29142
spec 7211 1 7212
mp 112 29144 7498
subst 206 0 1 5655 7217
mp 206 5655 29146
intro 29147
mp 7209 29145 29148
mp 332 29143 29149
mp 29128 29136 29150
= 163 1
imp 29152 22111
spec 125 70 5655
spec 29153 5 29154
mp 1736 29155 5655
mp 29124 29151 29156
intro 29157
= 163 341
refl 70
law 29160
subst 29159 1 0 5655 29161
subst 29152 19664 0 23776 29162
= 1 163
subst 29164 70 5 5655 29161
subst 2429 70 0 29163 29165
mp 996 5655 29166
intro 29167
mp 207 29158 29168
mp 132 5655 29169
intro 29170
gen 29171
mp 1738 5655 29172
intro 29173
dne 29174
intro 29175
intro 29176
gen 29177
gen 29178
mp 3781 29122 29179
intro 29180
mp 1421 5655 17482
intro 29182
dne 29183
mp 1418 29184 5655
mp 206 5655 29185
intro 29186
imp 3493 206
= 70 127
imp 29189 89
all 29190
imp 29191 89
imp 29192 89
imp 1914 1699
imp 29194 89
imp 29195 89
all 29196
imp 29197 89
imp 1705 1922
imp 1884 29199
imp 29200 89
imp 29198 29201
imp 29202 89
imp 29203 89
imp 1070 29204
imp 29205 89
imp 29206 89
imp 3433 29207
imp 29208 89
imp 29209 89
all 29210
imp 29211 89
imp 29212 206
all 29213
imp 1402 29214
spec 3772 5 5655
spec 29215 17 29216
mp 29193 29217 5655
spec 29188 1 29218
mp 1417 5655 5655
intro 29220
intro 29221
mp 1421 5655 29222
intro 29223
dne 29224
mp 1387 29225 5655
mp 1416 29219 29226
mp 206 5655 29227
intro 29228
mp 1418 29187 29229
intro 29230
dne 29231
intro 29232
gen 29233
intro 29234
gen 29235
gen 29236
mp 3777 29181 29237
intro 29238
imp 1067 928
imp 1069 928
= 1223 127
imp 29242 89
imp 20066 29243
imp 29244 89
imp 29245 89
all 29246
imp 29247 89
imp 2347 89
imp 1705 29249
imp 1063 29250
imp 29251 89
imp 29248 29252
imp 29253 89
imp 29254 89
imp 29241 29255
imp 29256 89
imp 29257 89
imp 29240 29258
imp 29259 89
imp 1982 928
imp 1388 928
imp 20080 1391
imp 29263 89
imp 29264 89
all 29265
imp 29266 89
imp 29267 3421
imp 29268 89
imp 29269 89
imp 29262 29270
imp 29271 89
imp 29272 89
imp 29261 29273
imp 29274 89
imp 29275 1069
imp 2022 29276
= 1223 599
imp 29278 89
imp 4236 29279
imp 29280 89
imp 29281 89
all 29282
imp 29283 89
= 2685 127
imp 29285 89
all 29286
imp 29287 89
imp 29288 89
imp 2639 29289
imp 2626 29290
imp 29291 89
imp 29284 29292
imp 29293 89
imp 29294 89
imp 7370 29295
imp 29296 89
imp 29297 89
imp 4222 29298
imp 29299 89
= 142 5
imp 4099 29301
imp 29300 29302
all 29303
all 29304
= 1223 606
imp 29306 89
imp 7565 29307
imp 29308 89
imp 29309 89
all 29310
imp 29311 89
= 5718 127
imp 29313 89
all 29314
imp 29315 89
imp 29316 89
imp 8387 29317
imp 4771 29318
imp 29319 89
imp 29312 29320
imp 29321 89
imp 29322 89
imp 9498 29323
imp 29324 89
imp 29325 89
imp 7551 29326
imp 29327 89
imp 26540 2159
imp 29328 29329
all 29330
all 29331
all 29332
imp 6484 2092
imp 29334 89
imp 29335 89
all 29336
imp 29337 89
imp 2102 27054
imp 5131 29339
imp 29340 89
imp 29338 29341
imp 29342 89
imp 29343 89
imp 2060 29344
imp 29345 89
imp 29346 89
imp 6470 29347
imp 29348 89
imp 5817 2137
imp 29350 89
imp 29351 89
all 29352
imp 29353 89
imp 29354 6492
imp 29355 89
imp 29356 89
imp 2121 29357
imp 29358 89
imp 29359 89
imp 5787 29360
imp 29361 89
imp 29362 2159
imp 29349 29363
all 29364
all 29365
all 29366
all 29367
spec 2166 127 5655
spec 29368 17 29369
spec 29333 5 29370
spec 29305 1 29371
spec 2162 0 29372
spec 29277 17 29373
mp 1722 29374 5655
mp 29240 5655 19734
mp 29241 5655 19734
imp 266 1013
all 29378
all 29379
imp 29380 306
imp 29381 89
imp 29382 89
imp 262 29383
imp 29384 89
imp 29385 89
all 29386
imp 29387 89
imp 29388 89
all 29389
imp 29390 89
= 15160 17
imp 29392 89
imp 29391 29393
imp 29394 89
spec 29246 51 5655
spec 317 127 5655
mp 29391 5655 29397
spec 56 17 5655
mp 29392 29398 29399
intro 29400
mp 29395 29396 29401
intro 29402
mp 29248 5655 29403
intro 21101
mp 29251 29404 29405
intro 29406
mp 29254 29377 29407
intro 29408
mp 29257 29376 29409
intro 29410
mp 29260 29375 29411
mp 996 5655 29412
intro 29413
gen 29414
mp 1724 5655 29415
intro 29416
dne 29417
intro 29418
gen 29419
intro 29420
gen 29421
gen 29422
mp 3773 29239 29423
intro 29424
= 17 150
imp 24144 4258
imp 29427 89
imp 29428 89
all 29429
= 127 148
= 1 1469
spec 16395 17 16396
refl 148
law 29434
subst 29432 148 15703 29433 29435
imp 2644 2638
imp 1069 2638
imp 21011 5181
imp 29439 89
imp 29440 89
imp 262 29441
imp 29442 89
imp 29443 89
all 29444
imp 29445 89
imp 29446 89
all 29447
imp 29448 89
imp 29449 1699
imp 29450 89
imp 29451 89
all 29452
imp 29453 89
imp 29454 5611
imp 29455 89
imp 29456 89
imp 29438 29457
imp 29458 89
imp 29459 89
imp 29437 29460
imp 29461 89
imp 29462 89
all 29463
imp 29464 89
imp 2919 29465
imp 2921 2059
imp 29467 89
imp 29466 29468
imp 29469 89
imp 23904 1388
imp 2677 23907
imp 29472 89
imp 29473 89
all 29474
imp 29475 89
imp 23913 2727
imp 2626 29477
imp 29478 89
imp 29476 29479
imp 29480 89
imp 29481 89
imp 29471 29482
imp 29483 89
imp 29484 89
imp 2645 29485
imp 29486 89
imp 29487 89
all 29488
imp 29489 89
imp 2919 29490
imp 29491 2923
imp 29492 89
* 1930 17
= 29494 0
imp 29495 2059
* 1532 127
= 64 29497
imp 29498 89
imp 4236 29499
imp 29500 89
imp 29501 89
all 29502
imp 29503 89
imp 29495 89
imp 29505 2727
imp 2626 29506
imp 29507 89
imp 29504 29508
imp 29509 89
imp 29510 89
imp 29496 29511
imp 29512 89
imp 29513 89
imp 4222 29514
imp 29515 89
imp 29516 89
all 29517
imp 29518 89
imp 2919 29519
imp 29520 4255
imp 29521 89
= 29497 0
imp 29523 2638
* 1496 142
= 64 29525
imp 29526 89
imp 27725 29527
imp 29528 89
imp 29529 89
all 29530
imp 29531 89
imp 29523 89
imp 29533 5723
imp 4771 29534
imp 29535 89
imp 29532 29536
imp 29537 89
imp 29538 89
imp 29524 29539
imp 29540 89
imp 29541 89
imp 27714 29542
imp 29543 89
imp 29544 89
all 29545
imp 29546 89
imp 2637 29547
imp 5739 2059
imp 29549 89
imp 29548 29550
imp 29551 89
imp 24266 2059
imp 18146 24269
imp 29554 89
imp 29555 89
all 29556
imp 29557 89
imp 24275 5723
imp 4771 29559
imp 29560 89
imp 29558 29561
imp 29562 89
imp 29563 89
imp 29553 29564
imp 29565 89
imp 29566 89
imp 18132 29567
imp 29568 89
imp 29569 89
all 29570
imp 29571 89
imp 2637 29572
imp 5739 1388
imp 29574 89
imp 29573 29575
imp 29576 89
imp 4837 1391
imp 29578 89
imp 29579 89
all 29580
imp 29581 89
imp 29582 6403
imp 29583 89
imp 29584 89
imp 1389 29585
imp 29586 89
imp 29587 89
imp 4823 29588
imp 29589 89
imp 29590 89
all 29591
imp 29592 89
imp 2637 29593
imp 29594 5741
imp 29595 89
= 142 128
imp 29596 29597
imp 29577 29598
imp 29552 29599
= 29525 0
imp 29601 4486
* 3667 282
= 64 29603
imp 29604 89
imp 18821 29605
imp 29606 89
imp 29607 89
all 29608
imp 29609 89
imp 29601 89
imp 29611 5828
imp 5131 29612
imp 29613 89
imp 29610 29614
imp 29615 89
imp 29616 89
imp 29602 29617
imp 29618 89
imp 29619 89
imp 24612 29620
imp 29621 89
imp 29622 89
all 29623
imp 29624 89
imp 5781 29625
imp 29626 24631
imp 29627 89
imp 24343 1069
imp 7123 24346
imp 29630 89
imp 29631 89
all 29632
imp 29633 89
imp 24352 5828
imp 5131 29635
imp 29636 89
imp 29634 29637
imp 29638 89
imp 29639 89
imp 29629 29640
imp 29641 89
imp 29642 89
imp 7108 29643
imp 29644 89
imp 29645 89
all 29646
imp 29647 89
imp 5781 29648
imp 29649 22787
imp 29650 89
imp 29362 89
all 29652
imp 29653 89
imp 5781 29654
imp 29655 5846
imp 29656 89
imp 29657 9741
imp 29651 29658
imp 29628 29659
all 29660
= 29603 0
imp 29662 1388
* 3205 599
= 64 29664
imp 29665 89
imp 5301 29666
imp 29667 89
imp 29668 89
all 29669
imp 29670 89
imp 29662 89
imp 29672 5207
imp 5201 29673
imp 29674 89
imp 29671 29675
imp 29676 89
imp 29677 89
imp 29663 29678
imp 29679 89
imp 29680 89
imp 5287 29681
imp 29682 89
imp 29683 89
all 29684
imp 29685 89
imp 5142 29686
imp 29687 5320
imp 29688 89
imp 24420 1069
imp 6551 24423
imp 29691 89
imp 29692 89
all 29693
imp 29694 89
imp 24429 5207
imp 5201 29696
imp 29697 89
imp 29695 29698
imp 29699 89
imp 29700 89
imp 29690 29701
imp 29702 89
imp 29703 89
imp 6537 29704
imp 29705 89
imp 29706 89
all 29707
imp 29708 89
imp 5142 29709
imp 29710 6573
imp 29711 89
imp 5142 26656
imp 29713 6005
imp 29714 89
imp 29715 2896
imp 29712 29716
imp 29689 29717
all 29718
all 29719
* 3205 142
= 29721 0
imp 29722 1388
* 3072 282
= 64 29724
imp 29725 89
imp 13112 29726
imp 29727 89
imp 29728 89
all 29729
imp 29730 89
imp 29722 89
imp 29732 6161
imp 6155 29733
imp 29734 89
imp 29731 29735
imp 29736 89
imp 29737 89
imp 29723 29738
imp 29739 89
imp 29740 89
imp 13098 29741
imp 29742 89
imp 29743 89
all 29744
imp 29745 89
imp 6110 29746
imp 29747 13131
imp 29748 89
= 3205 0
imp 29750 1069
= 64 3072
imp 29752 89
imp 6699 29753
imp 29754 89
imp 29755 89
all 29756
imp 29757 89
imp 29750 89
imp 29759 6161
imp 6155 29760
imp 29761 89
imp 29758 29762
imp 29763 89
imp 29764 89
imp 29751 29765
imp 29766 89
imp 29767 89
imp 6685 29768
imp 29769 89
imp 29770 89
all 29771
imp 29772 89
imp 6110 29773
imp 29774 6721
imp 29775 89
imp 6146 2137
imp 29777 89
imp 29778 89
all 29779
imp 29780 89
imp 2102 6161
imp 6155 29782
imp 29783 89
imp 29781 29784
imp 29785 89
imp 29786 89
imp 2121 29787
imp 29788 89
imp 29789 89
imp 6116 29790
imp 29791 89
imp 29792 89
all 29793
imp 29794 89
imp 6110 29795
imp 29796 6179
imp 29797 89
imp 29798 2896
imp 29776 29799
imp 29749 29800
all 29801
all 29802
all 29803
imp 207 29804
imp 23913 29805
imp 13285 2823
imp 29807 89
imp 29808 89
all 29809
imp 29810 89
imp 2791 6264
imp 6258 29812
imp 29813 89
imp 29811 29814
imp 29815 89
imp 29816 89
imp 2821 29817
imp 29818 89
imp 29819 89
imp 13271 29820
imp 29821 89
imp 29822 89
all 29823
imp 29824 89
imp 6213 29825
imp 29826 13304
imp 29827 89
imp 6857 2845
imp 29829 89
imp 29830 89
all 29831
imp 29832 89
imp 2639 6264
imp 6258 29834
imp 29835 89
imp 29833 29836
imp 29837 89
imp 29838 89
imp 2843 29839
imp 29840 89
imp 29841 89
imp 6843 29842
imp 29843 89
imp 29844 89
all 29845
imp 29846 89
imp 6213 29847
imp 29848 6879
imp 29849 89
imp 7702 2896
imp 29850 29851
imp 29828 29852
all 29853
all 29854
all 29855
imp 207 29856
imp 2820 29857
all 29858
spec 2945 282 5655
spec 29859 876 29860
spec 29806 5 29861
mp 23884 29862 25616
= 0 5
spec 9132 5 9133
imp 1494 21024
imp 29866 89
imp 29867 89
imp 262 29868
imp 29869 89
imp 29870 89
all 29871
imp 29872 89
imp 29873 89
all 29874
imp 29875 89
imp 5127 332
spec 2997 599 5655
spec 29877 5 29878
mp 29876 29879 5655
mp 328 29865 29880
mp 29864 29881 17603
intro 29882
mp 2820 29863 29883
spec 29720 127 29884
spec 29661 17 29885
spec 29600 142 29886
imp 27725 3377
imp 29888 89
imp 29889 89
all 29890
imp 29891 89
imp 29892 7573
imp 29893 89
imp 29894 89
imp 5149 29895
imp 29896 89
imp 29897 89
imp 27714 29898
imp 29899 89
imp 29900 89
all 29901
imp 29902 89
imp 2637 29903
imp 29904 29550
imp 29905 89
s 29525
+ 29907 1
= 29908 20848
imp 29909 89
all 29910
imp 29911 89
+ 20853 29525
= 17 29913
imp 29914 89
all 29915
imp 29916 89
imp 29917 89
imp 29912 29918
imp 29919 89
imp 29920 89
imp 24120 29921
imp 29922 89
imp 29923 89
imp 262 29924
imp 29925 89
imp 29926 89
all 29927
imp 29928 89
imp 29929 89
all 29930
imp 29931 89
= 649 24164
imp 29933 89
all 29934
imp 29935 89
+ 24169 142
= 17 29937
imp 29938 89
all 29939
imp 29940 89
imp 29941 89
imp 29936 29942
imp 29943 89
imp 29944 89
imp 24161 29945
imp 29946 89
imp 29947 89
imp 262 29948
imp 29949 89
imp 29950 89
all 29951
imp 29952 89
imp 29953 89
all 29954
imp 29955 89
imp 24189 119
imp 29956 29957
= 649 24235
imp 29959 89
all 29960
imp 29961 89
+ 24240 142
= 17 29963
imp 29964 89
all 29965
imp 29966 89
imp 29967 89
imp 29962 29968
imp 29969 89
imp 29970 89
imp 24232 29971
imp 29972 89
imp 29973 89
imp 262 29974
imp 29975 89
imp 29976 89
all 29977
imp 29978 89
imp 29979 89
all 29980
imp 29981 89
imp 24260 119
imp 29982 29983
all 29984
spec 3013 876 5655
spec 29985 1 29986
spec 29958 1567 29987
mp 24144 29988 5655
* 3667 127
s 29990
+ 29991 1
= 29992 24164
imp 29993 89
all 29994
imp 29995 89
+ 24169 29990
= 17 29997
imp 29998 89
all 29999
imp 30000 89
imp 30001 89
imp 29996 30002
imp 30003 89
imp 30004 89
imp 24161 30005
imp 30006 89
imp 30007 89
imp 262 30008
imp 30009 89
imp 30010 89
all 30011
imp 30012 89
imp 30013 89
all 30014
imp 30015 89
imp 5127 30016
spec 1692 599 5655
spec 30017 5 30018
mp 29876 30019 5655
mp 29932 29989 30020
subst 29906 1 1567 30021 5655
mp 29522 29887 30022
mp 29493 30023 5655
mp 29470 30024 5655
subst 8058 15703 148 29436 30025
intro 30026
mp 4257 5655 5655
intro 30028
intro 30029
mp 29427 5655 30030
intro 30031
dne 30032
mp 4257 30027 30033
intro 30034
mp 24144 5655 5655
intro 30036
intro 30037
mp 29427 5655 30038
intro 30039
dne 30040
mp 24144 30035 30041
intro 30042
mp 29428 30043 5655
mp 29431 5655 30044
intro 30045
gen 30046
mp 29430 5655 30047
intro 30048
dne 30049
intro 30050
mp 3660 5655 5655
intro 30052
intro 30053
mp 3662 5655 30054
intro 30055
dne 30056
mp 3660 30051 30057
intro 30058
mp 3612 5655 5655
intro 30060
intro 30061
mp 3662 5655 30062
intro 30063
dne 30064
mp 3612 30059 30065
intro 30066
mp 3663 30067 5655
mp 29426 5655 30068
intro 30069
gen 30070
mp 3665 5655 30071
intro 30072
dne 30073
intro 30074
intro 30075
intro 30076
gen 30077
gen 30078
gen 30079
gen 30080
gen 30081
mp 3767 29425 30082
intro 30083
imp 3612 3724
imp 30085 89
imp 30086 89
all 30087
imp 5625 8058
imp 29470 30089
imp 29596 119
imp 6419 30091
all 30092
spec 3503 1 5655
spec 3502 142 30094
spec 30093 127 30095
spec 30090 17 30096
imp 29449 3377
imp 30098 89
imp 30099 89
all 30100
imp 30101 89
imp 30102 3863
imp 30103 89
imp 30104 89
imp 5149 30105
imp 30106 89
imp 30107 89
imp 29437 30108
imp 30109 89
imp 30110 89
all 30111
imp 30112 89
imp 2919 30113
imp 30114 29468
imp 30115 89
imp 5244 2429
imp 1523 30117
imp 5127 119
imp 5434 30119
all 30120
spec 3013 282 5655
spec 30121 5 30122
spec 30118 1 30123
mp 1559 30124 5655
mp 3612 30125 5655
subst 30116 5 1 30126 5655
mp 3660 30097 30127
mp 3723 30128 5655
intro 30129
mp 3723 5655 5655
intro 30131
intro 30132
mp 30085 5655 30133
intro 30134
dne 30135
mp 3723 30130 30136
intro 30137
mp 30085 5655 30062
intro 30139
dne 30140
mp 3612 30138 30141
intro 30142
mp 30086 30143 5655
mp 19817 5655 30144
intro 30145
gen 30146
mp 30088 5655 30147
intro 30148
dne 30149
intro 30150
mp 3549 5655 5655
intro 30152
intro 30153
mp 3551 5655 30154
intro 30155
dne 30156
mp 3549 30151 30157
intro 30158
mp 3515 5655 5655
intro 30160
intro 30161
mp 3551 5655 30162
intro 30163
dne 30164
mp 3515 30159 30165
intro 30166
mp 3552 30167 5655
mp 37 5655 30168
intro 30169
gen 30170
mp 3554 5655 30171
intro 30172
dne 30173
intro 30174
intro 30175
gen 30176
gen 30177
gen 30178
gen 30179
mp 3588 30084 30180
intro 30181
mp 3495 5655 5655
intro 30183
intro 30184
mp 3497 5655 30185
intro 30186
dne 30187
mp 3398 30188 5655
subst 1373 1 0 30189 7299
mp 3399 5655 5655
intro 30191
intro 30192
mp 3476 5655 30193
intro 30194
dne 30195
mp 3398 30196 5655
subst 2429 0 1 30190 30197
mp 119 5655 30198
intro 30199
imp 1957 2845
imp 30201 89
imp 30202 89
all 30203
imp 30204 89
imp 2639 1922
imp 1884 30206
imp 30207 89
imp 30205 30208
imp 30209 89
imp 30210 89
imp 2646 30211
imp 30212 89
imp 30213 89
imp 3523 30214
imp 30215 89
imp 30216 89
all 30217
imp 30218 89
imp 1914 2845
imp 30220 89
imp 30221 89
all 30222
imp 30223 89
imp 30224 30208
imp 30225 89
imp 30226 89
imp 4086 30227
imp 30228 89
imp 30229 89
imp 3433 30230
imp 30231 89
imp 30232 89
all 30233
imp 30234 89
imp 30235 2429
imp 30219 30236
imp 4365 8381
imp 30238 89
imp 30239 89
all 30240
imp 30241 89
imp 8387 2147
imp 2101 30243
imp 30244 89
imp 30242 30245
imp 30246 89
imp 30247 89
imp 4487 30248
imp 30249 89
imp 30250 89
imp 4351 30251
imp 30252 89
imp 30253 89
all 30254
imp 30255 89
imp 2135 8381
imp 30257 89
imp 30258 89
all 30259
imp 30260 89
imp 30261 30245
imp 30262 89
imp 30263 89
imp 4505 30264
imp 30265 89
imp 30266 89
imp 2120 30267
imp 30268 89
imp 30269 89
all 30270
imp 30271 89
imp 30272 119
imp 30256 30273
all 30274
imp 2879 1391
imp 30276 89
imp 30277 89
all 30278
imp 30279 89
imp 30280 5472
imp 30281 89
imp 30282 89
imp 1389 30283
imp 30284 89
imp 30285 89
imp 2865 30286
imp 30287 89
imp 30288 89
all 30289
imp 30290 89
imp 30291 119
imp 5483 30292
all 30293
all 30294
spec 3454 17 5655
spec 30295 127 30296
spec 30275 5 30297
spec 30237 1 30298
mp 3475 5655 5655
intro 30300
intro 30301
mp 3476 5655 30302
intro 30303
dne 30304
mp 2614 30305 5655
mp 3474 30299 30306
mp 3494 5655 5655
intro 30308
intro 30309
mp 3497 5655 30310
intro 30311
dne 30312
mp 2614 30313 5655
mp 3493 30307 30314
mp 119 5655 30315
intro 30316
mp 3398 30200 30317
intro 30318
dne 30319
intro 30320
intro 30321
gen 30322
gen 30323
gen 30324
gen 30325
mp 3504 30182 30326
intro 30327
imp 4365 2137
imp 30329 89
imp 30330 89
all 30331
imp 30332 89
imp 30333 2150
imp 30334 89
imp 30335 89
imp 2703 30336
imp 30337 89
imp 30338 89
imp 4351 30339
imp 30340 89
imp 30341 89
all 30342
= 1999 282
imp 30344 89
imp 2090 30345
imp 30346 89
imp 30347 89
all 30348
imp 30349 89
= 2103 17
imp 30351 89
all 30352
imp 30353 89
imp 30354 89
imp 2102 30355
imp 2101 30356
imp 30357 89
imp 30350 30358
imp 30359 89
imp 30360 89
imp 2060 30361
imp 30362 89
imp 30363 89
imp 2058 30364
imp 30365 89
imp 2677 2845
imp 30367 89
imp 30368 89
all 30369
imp 30370 89
imp 30371 2853
imp 30372 89
imp 30373 89
imp 2646 30374
imp 30375 89
imp 30376 89
imp 2645 30377
imp 30378 89
imp 30379 19837
imp 29300 30380
= 3968 606
imp 30382 89
imp 27725 30383
imp 30384 89
imp 30385 89
all 30386
imp 30387 89
= 5718 142
imp 30389 89
all 30390
imp 30391 89
imp 30392 89
imp 8387 30393
imp 4771 30394
imp 30395 89
imp 30388 30396
imp 30397 89
imp 30398 89
imp 18906 30399
imp 30400 89
imp 30401 89
imp 27714 30402
imp 30403 89
imp 26540 19855
imp 30404 30405
all 30406
imp 6577 4486
imp 18821 27044
imp 30409 89
imp 30410 89
all 30411
imp 30412 89
imp 30413 27057
imp 30414 89
imp 30415 89
imp 30408 30416
imp 30417 89
imp 30418 89
imp 24612 30419
imp 30420 89
imp 26599 19875
imp 30421 30422
all 30423
all 30424
imp 5301 27109
imp 30426 89
imp 30427 89
all 30428
imp 30429 89
imp 30430 27122
imp 30431 89
imp 30432 89
imp 18598 30433
imp 30434 89
imp 30435 89
imp 5287 30436
imp 30437 89
imp 5983 8741
imp 30439 89
imp 30440 89
all 30441
imp 30442 89
imp 8747 5207
imp 5201 30444
imp 30445 89
imp 30443 30446
imp 30447 89
imp 30448 89
imp 8725 30449
imp 30450 89
imp 30451 89
imp 5969 30452
imp 30453 89
imp 30454 2159
imp 30438 30455
all 30456
all 30457
all 30458
imp 13112 2092
imp 30460 89
imp 30461 89
all 30462
imp 30463 89
imp 2102 27207
imp 6155 30465
imp 30466 89
imp 30464 30467
imp 30468 89
imp 30469 89
imp 2060 30470
imp 30471 89
imp 30472 89
imp 13098 30473
imp 30474 89
imp 29792 2159
imp 30475 30476
all 30477
all 30478
all 30479
all 30480
spec 2166 282 5655
spec 30481 142 30482
spec 30459 127 30483
spec 30425 5 30484
spec 30407 17 30485
spec 30381 1 30486
mp 30366 30487 5655
mp 30341 30488 5655
mp 19817 5655 30489
intro 30490
gen 30491
mp 30343 5655 30492
intro 30493
dne 30494
mp 37 5655 30495
intro 30496
gen 30497
mp 3431 5655 30498
intro 30499
dne 30500
intro 30501
intro 30502
gen 30503
gen 30504
gen 30505
gen 30506
mp 3455 30328 30507
intro 30508
imp 2984 89
all 30510
spec 1696 5 5655
imp 3582 89
all 30513
imp 30514 89
imp 2614 1725
imp 30516 3496
imp 30517 89
imp 30518 89
all 30519
spec 1734 1 5655
spec 1733 5 30521
imp 3612 4387
imp 30523 89
imp 30524 89
all 30525
imp 30526 89
imp 30527 89
all 30528
imp 30529 89
spec 30528 1 5655
imp 1566 1851
imp 30532 89
imp 30533 89
imp 262 30534
imp 30535 89
imp 30536 89
all 30537
imp 30538 89
imp 30539 89
all 30540
imp 30541 89
imp 30542 30519
imp 30543 89
spec 3580 5 5655
mp 30542 5655 5655
mp 30518 30546 5655
intro 30547
mp 30544 30545 30548
intro 30549
mp 3582 30531 30550
intro 30551
mp 30530 5655 30552
intro 30553
gen 30554
mp 30520 30522 30555
intro 30556
dne 30557
mp 30515 5655 30558
intro 30559
gen 30560
mp 30511 30512 30561
intro 30562
dne 30563
gen 30564
gen 30565
mp 3413 30509 30566
intro 30567
* 2414 17
= 30569 1
* 69 127
* 436 142
= 30572 1
* 1341 127
= 16288 4480
+ 2754 1
= 30576 599
imp 30577 89
all 30578
imp 30579 89
imp 30580 2059
= 2053 2753
imp 30582 89
all 30583
imp 30584 89
= 3025 3314
= 184 15371
imp 30587 89
all 30588
imp 30589 89
imp 30590 1491
all 30591
all 30592
* 15324 5
s 30594
= 1495 30595
imp 30596 89
all 30597
imp 30598 89
* 1 30595
+ 30600 282
= 17 30601
imp 30602 89
all 30603
imp 30604 89
imp 30605 89
imp 30599 30606
imp 30607 89
imp 30608 89
imp 30593 30609
imp 30610 89
imp 30611 89
imp 262 30612
imp 30613 89
imp 30614 89
all 30615
imp 30616 89
imp 30617 89
all 30618
imp 30619 89
imp 30620 3108
imp 30621 89
imp 30622 89
imp 30586 30623
imp 30624 89
imp 30625 89
all 30626
imp 30627 89
imp 30628 89
all 30629
imp 30630 89
imp 30631 89
all 30632
imp 30633 89
imp 30634 89
all 30635
imp 30636 89
imp 30585 30637
imp 30638 89
imp 30581 30639
imp 30640 89
= 13690 3147
+ 1471 1524
= 184 30643
imp 30644 89
all 30645
imp 30646 89
imp 30647 1491
all 30648
all 30649
* 14464 5
s 30651
= 649 30652
imp 30653 89
all 30654
imp 30655 89
* 1 30652
+ 30657 142
= 17 30658
imp 30659 89
all 30660
imp 30661 89
imp 30662 89
imp 30656 30663
imp 30664 89
imp 30665 89
imp 30650 30666
imp 30667 89
imp 30668 89
imp 262 30669
imp 30670 89
imp 30671 89
all 30672
imp 30673 89
imp 30674 89
all 30675
imp 30676 89
* 70 142
= 30678 5
imp 5244 30679
imp 3286 30680
imp 30677 30681
imp 30642 30682
imp 30641 30683
+ 3323 1
= 30685 606
imp 30686 89
all 30687
imp 30688 89
imp 30689 2638
= 2640 3322
imp 30691 89
all 30692
imp 30693 89
= 5883 30643
= 184 15428
imp 30696 89
all 30697
imp 30698 89
imp 30699 1491
all 30700
all 30701
* 15329 5
s 30703
= 1495 30704
imp 30705 89
all 30706
imp 30707 89
* 1 30704
+ 30709 282
= 17 30710
imp 30711 89
all 30712
imp 30713 89
imp 30714 89
imp 30708 30715
imp 30716 89
imp 30717 89
imp 30702 30718
imp 30719 89
imp 30720 89
imp 262 30721
imp 30722 89
imp 30723 89
all 30724
imp 30725 89
imp 30726 89
all 30727
imp 30728 89
* 59 810
= 30730 17
imp 30731 89
imp 1593 30732
imp 30733 89
imp 30734 89
imp 5944 30735
imp 30736 89
imp 30737 89
imp 30729 30738
imp 30739 89
imp 30740 89
imp 30695 30741
imp 30742 89
imp 30743 89
all 30744
imp 30745 89
imp 30746 89
all 30747
imp 30748 89
imp 30749 89
all 30750
imp 30751 89
imp 30752 89
all 30753
imp 30754 89
imp 30694 30755
imp 30756 89
imp 30690 30757
imp 30758 89
= 13657 2753
= 184 3169
imp 30761 89
all 30762
imp 30763 89
imp 30764 1491
all 30765
all 30766
s 3314
* 30768 5
s 30769
= 1495 30770
imp 30771 89
all 30772
imp 30773 89
* 1 30770
+ 30775 282
= 17 30776
imp 30777 89
all 30778
imp 30779 89
imp 30780 89
imp 30774 30781
imp 30782 89
imp 30783 89
imp 30767 30784
imp 30785 89
imp 30786 89
imp 262 30787
imp 30788 89
imp 30789 89
all 30790
imp 30791 89
imp 30792 89
all 30793
imp 30794 89
imp 5127 5575
imp 29876 30796
imp 30795 30797
imp 30760 30798
imp 30759 30799
all 30800
+ 14464 1
= 30802 777
imp 30803 89
all 30804
imp 30805 89
imp 30806 4486
= 4762 2745
imp 30808 89
all 30809
imp 30810 89
= 6635 3169
+ 6043 5885
= 184 30813
imp 30814 89
all 30815
imp 30816 89
imp 30817 1491
all 30818
all 30819
* 15372 5
s 30821
= 1495 30822
imp 30823 89
all 30824
imp 30825 89
* 1 30822
+ 30827 282
= 17 30828
imp 30829 89
all 30830
imp 30831 89
imp 30832 89
imp 30826 30833
imp 30834 89
imp 30835 89
imp 30820 30836
imp 30837 89
imp 30838 89
imp 262 30839
imp 30840 89
imp 30841 89
all 30842
imp 30843 89
imp 30844 89
all 30845
imp 30846 89
* 59 1524
= 30848 17
imp 30849 89
imp 1593 30850
imp 30851 89
imp 30852 89
imp 6660 30853
imp 30854 89
imp 30855 89
imp 30847 30856
imp 30857 89
imp 30858 89
imp 30812 30859
imp 30860 89
imp 30861 89
all 30862
imp 30863 89
imp 30864 89
all 30865
imp 30866 89
imp 30867 89
all 30868
imp 30869 89
imp 30870 89
all 30871
imp 30872 89
imp 30811 30873
imp 30874 89
imp 30807 30875
imp 30876 89
= 13667 3322
= 184 15323
imp 30879 89
all 30880
imp 30881 89
imp 30882 1491
all 30883
all 30884
s 30643
* 30886 5
s 30887
= 1495 30888
imp 30889 89
all 30890
imp 30891 89
* 1 30888
+ 30893 282
= 17 30894
imp 30895 89
all 30896
imp 30897 89
imp 30898 89
imp 30892 30899
imp 30900 89
imp 30901 89
imp 30885 30902
imp 30903 89
imp 30904 89
imp 262 30905
imp 30906 89
imp 30907 89
all 30908
imp 30909 89
imp 30910 89
all 30911
imp 30912 89
imp 9475 5436
imp 5434 30914
imp 30913 30915
imp 30878 30916
imp 30877 30917
all 30918
all 30919
+ 30768 1
= 30921 810
imp 30922 89
all 30923
imp 30924 89
imp 30925 6577
= 5782 3314
imp 30927 89
all 30928
imp 30929 89
+ 2647 127
= 30931 15323
+ 6786 6043
= 184 30933
imp 30934 89
all 30935
imp 30936 89
imp 30937 1491
all 30938
all 30939
* 15429 5
s 30941
= 1495 30942
imp 30943 89
all 30944
imp 30945 89
* 1 30942
+ 30947 282
= 17 30948
imp 30949 89
all 30950
imp 30951 89
imp 30952 89
imp 30946 30953
imp 30954 89
imp 30955 89
imp 30940 30956
imp 30957 89
imp 30958 89
imp 262 30959
imp 30960 89
imp 30961 89
all 30962
imp 30963 89
imp 30964 89
all 30965
imp 30966 89
= 649 6053
imp 30968 89
all 30969
imp 30970 89
+ 6058 142
= 17 30972
imp 30973 89
all 30974
imp 30975 89
imp 30976 89
imp 30971 30977
imp 30978 89
imp 30979 89
imp 6050 30980
imp 30981 89
imp 30982 89
imp 262 30983
imp 30984 89
imp 30985 89
all 30986
imp 30987 89
imp 30988 89
all 30989
imp 30990 89
* 59 1471
= 30992 17
imp 30993 89
imp 1593 30994
imp 30995 89
imp 30996 89
imp 30991 30997
imp 30998 89
imp 30999 89
imp 30967 31000
imp 31001 89
imp 31002 89
imp 30932 31003
imp 31004 89
imp 31005 89
all 31006
imp 31007 89
imp 31008 89
all 31009
imp 31010 89
imp 31011 89
all 31012
imp 31013 89
imp 31014 89
all 31015
imp 31016 89
imp 30930 31017
imp 31018 89
imp 30926 31019
imp 31020 89
imp 1593 3234
imp 3232 31022
imp 3197 31023
imp 3160 31024
imp 31021 31025
all 31026
all 31027
all 31028
+ 30886 1
= 31030 1524
imp 31031 89
all 31032
imp 31033 89
imp 31034 2059
= 5143 30643
imp 31036 89
all 31037
imp 31038 89
+ 3035 127
= 31040 3161
+ 7777 6786
= 184 31042
imp 31043 89
all 31044
imp 31045 89
imp 31046 1491
all 31047
all 31048
s 30813
* 31050 5
s 31051
= 1495 31052
imp 31053 89
all 31054
imp 31055 89
* 1 31052
+ 31057 282
= 17 31058
imp 31059 89
all 31060
imp 31061 89
imp 31062 89
imp 31056 31063
imp 31064 89
imp 31065 89
imp 31049 31066
imp 31067 89
imp 31068 89
imp 262 31069
imp 31070 89
imp 31071 89
all 31072
imp 31073 89
imp 31074 89
all 31075
imp 31076 89
imp 10424 3105
imp 31078 89
imp 31079 89
imp 31077 31080
imp 31081 89
imp 31082 89
imp 31041 31083
imp 31084 89
imp 31085 89
all 31086
imp 31087 89
imp 31088 89
all 31089
imp 31090 89
imp 31091 89
all 31092
imp 31093 89
imp 31094 89
all 31095
imp 31096 89
imp 31039 31097
imp 31098 89
imp 31035 31099
imp 31100 89
imp 3099 3130
imp 30620 31102
imp 30586 31103
imp 31101 31104
all 31105
all 31106
all 31107
all 31108
+ 3170 1
= 31110 599
imp 31111 89
all 31112
imp 31113 89
imp 31114 2059
= 2053 3169
imp 31116 89
all 31117
imp 31118 89
= 3025 15371
+ 7870 7777
= 184 31121
imp 31122 89
all 31123
imp 31124 89
imp 31125 1491
all 31126
all 31127
s 30933
* 31129 5
s 31130
= 1495 31131
imp 31132 89
all 31133
imp 31134 89
* 1 31131
+ 31136 282
= 17 31137
imp 31138 89
all 31139
imp 31140 89
imp 31141 89
imp 31135 31142
imp 31143 89
imp 31144 89
imp 31128 31145
imp 31146 89
imp 31147 89
imp 262 31148
imp 31149 89
imp 31150 89
all 31151
imp 31152 89
imp 31153 89
all 31154
imp 31155 89
imp 31156 3108
imp 31157 89
imp 31158 89
imp 31120 31159
imp 31160 89
imp 31161 89
all 31162
imp 31163 89
imp 31164 89
all 31165
imp 31166 89
imp 31167 89
all 31168
imp 31169 89
imp 31170 89
all 31171
imp 31172 89
imp 31119 31173
imp 31174 89
imp 31115 31175
imp 31176 89
= 1469 30643
imp 30729 3131
imp 31178 31179
imp 31177 31180
all 31181
all 31182
all 31183
all 31184
all 31185
spec 3140 4480 5655
spec 31186 142 31187
spec 31109 127 31188
spec 31029 282 31189
spec 30920 1 31190
spec 30801 5 31191
spec 30684 17 31192
mp 3262 31193 5655
= 1 3147
spec 24492 142 24493
refl 4480
law 31197
subst 31195 4480 16288 31196 31198
mp 30575 31194 31199
mp 3350 31200 5655
mp 3313 31201 5655
mp 3286 31202 5655
* 5 2542
* 2542 142
= 1 31205
* 2542 1
* 17 341
= 31207 31208
spec 27681 17 27682
spec 31209 127 31210
refl 30574
law 31212
subst 31206 30574 31204 31211 31213
= 30572 3968
refl 30571
law 31216
subst 31215 69 1341 22304 31217
subst 30573 30574 31204 31211 31218
subst 30573 31204 30574 31214 31219
subst 30573 30574 1 31203 31220
= 1 30572
subst 31222 30571 31204 31219 31217
* 2542 5
* 26703 17
= 31225 1
* 17 962
* 127 2537
= 31228 1
* 127 70
= 1871 31230
* 2321 1
* 142 59
= 31232 31233
all 31234
spec 86 17 5655
spec 31235 5 31236
spec 31231 127 31237
subst 31222 30571 31227 31238 31217
subst 31229 30571 30574 31218 31239
subst 31229 30574 31204 31211 31240
* 17 163
* 127 161
= 31243 341
spec 28001 5 28002
refl 31242
law 31246
subst 31244 163 962 31245 31247
* 26703 1
* 127 1706
= 31249 31250
spec 31235 127 31236
spec 31251 5 31252
subst 31226 31242 31227 31248 31253
subst 31226 31227 31204 31241 31254
= 30569 1999
refl 3351
law 31257
subst 31256 436 2542 28003 31258
subst 30570 31224 31204 31255 31259
subst 30570 31204 30571 31223 31260
subst 30570 30571 1 31221 31261
intro 31262
intro 31263
intro 31264
intro 31265
gen 31266
gen 31267
gen 31268
gen 31269
gen 31270
gen 31271
mp 3362 30568 31272
intro 31273
imp 3515 89
all 31275
spec 1696 127 5655
spec 9132 17 9133
spec 29877 17 29878
mp 1523 31279 5655
mp 580 31278 31280
mp 19774 31281 19218
intro 31282
= 82 0
* 69 0
= 31285 1
* 64 0
mul0 64
law 31288
* 1 0
= 31285 31290
* 59 0
refl 31292
law 31293
subst 31291 59 64 27673 31294
subst 31286 31287 0 31289 31295
subst 31284 0 142 9483 31296
* 69 282
= 1 31298
imp 5877 2638
imp 5920 30738
imp 31301 89
imp 31302 89
imp 5884 31303
imp 31304 89
imp 31305 89
all 31306
imp 31307 89
imp 31308 89
all 31309
imp 31310 89
imp 31311 89
all 31312
imp 31313 89
imp 31314 89
all 31315
imp 31316 89
imp 5882 31317
imp 31318 89
imp 31300 31319
imp 31320 89
= 1800 606
= 4937 5102
imp 31323 89
all 31324
imp 31325 89
+ 5107 599
= 17 31327
imp 31328 89
all 31329
imp 31330 89
imp 31331 89
imp 31326 31332
imp 31333 89
imp 31334 89
imp 5100 31335
imp 31336 89
imp 31337 89
imp 262 31338
imp 31339 89
imp 31340 89
all 31341
imp 31342 89
imp 31343 89
all 31344
imp 31345 89
* 70 282
= 31347 127
imp 3515 31348
imp 1523 31349
imp 31346 31350
imp 31322 31351
imp 31321 31352
imp 6629 4486
imp 6078 30856
imp 31355 89
imp 31356 89
imp 6636 31357
imp 31358 89
imp 31359 89
all 31360
imp 31361 89
imp 31362 89
all 31363
imp 31364 89
imp 31365 89
all 31366
imp 31367 89
imp 31368 89
all 31369
imp 31370 89
imp 6634 31371
imp 31372 89
imp 31354 31373
imp 31374 89
= 3979 777
= 3015 3207
imp 31377 89
all 31378
imp 31379 89
+ 3212 606
= 17 31381
imp 31382 89
all 31383
imp 31384 89
imp 31385 89
imp 31380 31386
imp 31387 89
imp 31388 89
imp 3204 31389
imp 31390 89
imp 31391 89
imp 262 31392
imp 31393 89
imp 31394 89
all 31395
imp 31396 89
imp 31397 89
all 31398
imp 31399 89
= 5435 142
imp 3612 31401
imp 5434 31402
imp 31400 31403
imp 31376 31404
imp 31375 31405
all 31406
= 6749 810
imp 31408 89
all 31409
imp 31410 89
imp 31411 6577
= 5782 1524
imp 31413 89
all 31414
imp 31415 89
= 30931 3035
imp 6821 31000
imp 31418 89
imp 31419 89
imp 31417 31420
imp 31421 89
imp 31422 89
all 31423
imp 31424 89
imp 31425 89
all 31426
imp 31427 89
imp 31428 89
all 31429
imp 31430 89
imp 31431 89
all 31432
imp 31433 89
imp 31416 31434
imp 31435 89
imp 31412 31436
imp 31437 89
= 1789 810
imp 5244 3234
imp 3232 31440
imp 5691 31441
imp 31439 31442
imp 31438 31443
all 31444
all 31445
= 6907 1524
imp 31447 89
all 31448
imp 31449 89
imp 31450 6725
= 5143 1471
imp 31452 89
all 31453
imp 31454 89
= 31040 3064
= 1495 10578
imp 31457 89
all 31458
imp 31459 89
+ 10583 282
= 17 31461
imp 31462 89
all 31463
imp 31464 89
imp 31465 89
imp 31460 31466
imp 31467 89
imp 31468 89
imp 10575 31469
imp 31470 89
imp 31471 89
imp 262 31472
imp 31473 89
imp 31474 89
all 31475
imp 31476 89
imp 31477 89
all 31478
imp 31479 89
* 59 2647
= 31481 17
imp 31482 89
imp 1593 31483
imp 31484 89
imp 31485 89
imp 10424 31486
imp 31487 89
imp 31488 89
imp 31480 31489
imp 31490 89
imp 31491 89
imp 31456 31492
imp 31493 89
imp 31494 89
all 31495
imp 31496 89
imp 31497 89
all 31498
imp 31499 89
imp 31500 89
all 31501
imp 31502 89
imp 31503 89
all 31504
imp 31505 89
imp 31455 31506
imp 31507 89
imp 31451 31508
imp 31509 89
imp 1593 3101
imp 3099 31511
imp 3063 31512
imp 3026 31513
imp 31510 31514
all 31515
all 31516
all 31517
= 14489 1471
imp 31519 89
all 31520
imp 31521 89
imp 31522 2059
= 6111 2647
imp 31524 89
all 31525
imp 31526 89
+ 3064 127
= 31528 3027
= 1495 9191
imp 31530 89
all 31531
imp 31532 89
+ 9196 282
= 17 31534
imp 31535 89
all 31536
imp 31537 89
imp 31538 89
imp 31533 31539
imp 31540 89
imp 31541 89
imp 9188 31542
imp 31543 89
imp 31544 89
imp 262 31545
imp 31546 89
imp 31547 89
all 31548
imp 31549 89
imp 31550 89
all 31551
imp 31552 89
imp 10603 3105
imp 31554 89
imp 31555 89
imp 31553 31556
imp 31557 89
imp 31558 89
imp 31529 31559
imp 31560 89
imp 31561 89
all 31562
imp 31563 89
imp 31564 89
all 31565
imp 31566 89
imp 31567 89
all 31568
imp 31569 89
imp 31570 89
all 31571
imp 31572 89
imp 31527 31573
imp 31574 89
imp 31523 31575
imp 31576 89
imp 5944 3130
imp 5920 31578
imp 5884 31579
imp 31577 31580
all 31581
all 31582
all 31583
all 31584
= 9135 599
imp 31586 89
all 31587
imp 31588 89
imp 31589 2059
= 2053 3035
imp 31591 89
all 31592
imp 31593 89
= 3025 5885
imp 9181 3108
imp 31596 89
imp 31597 89
imp 31595 31598
imp 31599 89
imp 31600 89
all 31601
imp 31602 89
imp 31603 89
all 31604
imp 31605 89
imp 31606 89
all 31607
imp 31608 89
imp 31609 89
all 31610
imp 31611 89
imp 31594 31612
imp 31613 89
imp 31590 31614
imp 31615 89
= 1469 2647
imp 6078 3131
imp 31617 31618
imp 31616 31619
all 31620
all 31621
all 31622
all 31623
all 31624
spec 3140 599 5655
spec 31625 282 31626
spec 31585 142 31627
spec 31518 127 31628
spec 31446 17 31629
spec 31407 5 31630
spec 31353 1 31631
mp 3129 31632 5655
mp 1470 31633 5655
mp 1523 31634 5655
mp 1559 31635 5655
mp 1593 31636 5655
refl 1594
law 31638
subst 31299 1594 17 31637 31639
subst 17678 1594 0 31297 31640
mp 1069 31283 31641
intro 31642
mp 2059 31643 19196
intro 31644
mp 19116 19123 31645
mp 4563 5655 31646
intro 31647
gen 31648
mp 7675 7676 31649
intro 31650
dne 31651
mp 447 5655 31652
intro 31653
gen 31654
mp 31276 31277 31655
intro 31656
dne 31657
mp 580 5655 31658
intro 31659
gen 31660
mp 31276 31277 31661
intro 31662
dne 31663
mp 328 5655 31664
intro 31665
gen 31666
mp 461 5655 31667
intro 31668
dne 31669
intro 31670
intro 31671
gen 31672
gen 31673
gen 31674
mp 3146 31274 31675
intro 31676
mp 3126 5655 5655
intro 31678
intro 31679
mp 3128 5655 31680
intro 31681
dne 31682
spec 3022 127 5655
mp 1470 31684 5655
intro 31685
mp 3024 31683 31686
= 31298 127
* 436 599
= 31689 142
* 2414 606
= 31691 282
* 2742 777
= 31693 599
* 2783 810
= 31695 1
= 6032 3038
imp 31697 89
all 31698
imp 31699 89
+ 3043 810
= 17 31701
imp 31702 89
all 31703
imp 31704 89
imp 31705 89
imp 31700 31706
imp 31707 89
imp 31708 89
imp 3034 31709
imp 31710 89
imp 31711 89
imp 262 31712
imp 31713 89
imp 31714 89
all 31715
imp 31716 89
imp 31717 89
all 31718
imp 31719 89
= 6749 5895
imp 31721 89
all 31722
imp 31723 89
+ 5900 1524
= 17 31725
imp 31726 89
all 31727
imp 31728 89
imp 31729 89
imp 31724 31730
imp 31731 89
imp 31732 89
imp 5892 31733
imp 31734 89
imp 31735 89
imp 262 31736
imp 31737 89
imp 31738 89
all 31739
imp 31740 89
imp 31741 89
all 31742
imp 31743 89
= 606 1
imp 11798 31745
imp 31744 31746
imp 9958 119
imp 30991 31748
all 31749
spec 3013 1524 5655
spec 31750 599 31751
spec 31747 17 31752
mp 31720 31753 5655
mp 3063 31754 5655
subst 2631 599 17 31755 15245
* 20718 810
= 31757 127
= 4842 3074
imp 31759 89
all 31760
imp 31761 89
+ 3079 777
= 17 31763
imp 31764 89
all 31765
imp 31766 89
imp 31767 89
imp 31762 31768
imp 31769 89
imp 31770 89
imp 3071 31771
imp 31772 89
imp 31773 89
imp 262 31774
imp 31775 89
imp 31776 89
all 31777
imp 31778 89
imp 31779 89
all 31780
imp 31781 89
imp 11586 16679
imp 31720 31783
imp 11798 119
imp 6660 31785
all 31786
spec 3013 810 5655
spec 31787 282 31788
spec 31784 5 31789
mp 31782 31790 5655
mp 3099 31791 5655
subst 2913 282 5 31792 9965
* 70 810
= 31794 127
imp 9475 23938
imp 10209 31796
imp 11347 119
imp 3099 31798
all 31799
spec 3013 606 5655
spec 31800 142 31801
spec 31797 1 31802
mp 9451 31803 5655
imp 10983 20099
imp 31805 89
imp 31806 89
imp 262 31807
imp 31808 89
imp 31809 89
all 31810
imp 31811 89
imp 31812 89
all 31813
imp 31814 89
= 3025 3971
= 15938 13849
= 142 777
imp 31817 31818
= 15794 13
imp 31820 19855
all 31821
spec 46 127 5655
spec 31822 606 31823
spec 31819 810 31824
= 27591 1
= 1 27359
refl 3971
law 31828
subst 31827 3971 1524 5655 31829
subst 31826 1524 3971 31830 5655
mp 31816 31825 31831
subst 31815 127 606 31832 5655
mp 5127 31804 31833
subst 3613 142 1 31834 9482
subst 31795 1 142 31835 5655
subst 31758 5 282 31793 31836
subst 31696 17 599 31756 31837
intro 31838
mp 3101 5655 5655
intro 31840
intro 31841
mp 3103 5655 31842
intro 31843
dne 31844
mp 3101 31839 31845
intro 31846
mp 1593 5655 5655
intro 31848
intro 31849
mp 3103 5655 31850
intro 31851
dne 31852
mp 1593 31847 31853
intro 31854
mp 3104 5655 5655
intro 31856
intro 31857
mp 3106 5655 31858
intro 31859
dne 31860
mp 3104 31855 31861
intro 31862
mp 3099 5655 5655
intro 31864
intro 31865
mp 3106 5655 31866
intro 31867
dne 31868
mp 3099 31863 31869
intro 31870
mp 3107 5655 5655
intro 31872
intro 31873
mp 3109 5655 31874
intro 31875
dne 31876
mp 3107 31871 31877
intro 31878
mp 3063 5655 5655
intro 31880
intro 31881
mp 3109 5655 31882
intro 31883
dne 31884
mp 3063 31879 31885
intro 31886
mp 3110 5655 5655
intro 31888
intro 31889
mp 3112 5655 31890
intro 31891
dne 31892
mp 3110 31887 31893
intro 31894
mp 3026 5655 5655
intro 31896
intro 31897
mp 3112 5655 31898
intro 31899
dne 31900
mp 3026 31895 31901
intro 31902
mp 3113 31903 5655
mp 31694 5655 31904
intro 31905
gen 31906
mp 3115 5655 31907
intro 31908
dne 31909
mp 31692 5655 31910
intro 31911
gen 31912
mp 3118 5655 31913
intro 31914
dne 31915
mp 31690 5655 31916
intro 31917
gen 31918
mp 3121 5655 31919
intro 31920
dne 31921
mp 31688 5655 31922
intro 31923
gen 31924
mp 3124 31687 31925
intro 31926
dne 31927
intro 31928
intro 31929
intro 31930
intro 31931
intro 31932
gen 31933
gen 31934
gen 31935
gen 31936
gen 31937
gen 31938
gen 31939
mp 3141 31677 31940
intro 31941
= 184 1930
imp 31943 89
all 31944
imp 31945 89
imp 31946 1491
all 31947
all 31948
* 28295 5
s 31950
= 649 31951
imp 31952 89
all 31953
imp 31954 89
* 1 31951
+ 31956 142
= 17 31957
imp 31958 89
all 31959
imp 31960 89
imp 31961 89
imp 31955 31962
imp 31963 89
imp 31964 89
imp 31949 31965
imp 31966 89
imp 31967 89
imp 262 31968
imp 31969 89
imp 31970 89
all 31971
imp 31972 89
imp 31973 89
all 31974
imp 31975 89
= 752 31951
imp 31977 89
all 31978
imp 31979 89
+ 31956 127
= 17 31981
imp 31982 89
all 31983
imp 31984 89
imp 31985 89
imp 31980 31986
imp 31987 89
imp 31988 89
imp 31949 31989
imp 31990 89
imp 31991 89
imp 262 31992
imp 31993 89
imp 31994 89
all 31995
imp 31996 89
imp 31997 89
all 31998
imp 31999 89
imp 32000 119
imp 31976 32001
all 32002
all 32003
imp 3013 32004
all 32005
all 17443
ind 3013
spec 2958 1 5655
mp 2957 32009 5655
subst 1373 1 51 32010 7299
spec 2958 5 5655
mp 17440 32012 5655
subst 2429 51 1 32011 32013
intro 32014
intro 32015
gen 32016
gen 32017
mp 32007 32008 32018
= 17 391
imp 32020 89
imp 1593 32021
imp 32022 89
imp 32023 89
all 32024
= 5 658
imp 32026 89
imp 3515 32027
imp 32028 89
imp 32029 89
all 32030
imp 32031 89
imp 23661 32032
spec 2994 17 5655
spec 32033 5 32034
mp 31976 32035 5655
= 17 658
imp 32037 89
imp 3515 32038
imp 32039 89
imp 32040 89
all 32041
= 649 20735
imp 32043 89
all 32044
imp 32045 89
+ 20740 142
= 17 32047
imp 32048 89
all 32049
imp 32050 89
imp 32051 89
imp 32046 32052
imp 32053 89
imp 32054 89
imp 23637 32055
imp 32056 89
imp 32057 89
imp 262 32058
imp 32059 89
imp 32060 89
all 32061
imp 32062 89
imp 32063 89
all 32064
imp 32065 89
imp 20764 1491
all 32067
all 32068
= 752 20773
imp 32070 89
all 32071
imp 32072 89
+ 20778 127
= 17 32074
imp 32075 89
all 32076
imp 32077 89
imp 32078 89
imp 32073 32079
imp 32080 89
imp 32081 89
imp 32069 32082
imp 32083 89
imp 32084 89
imp 262 32085
imp 32086 89
imp 32087 89
all 32088
imp 32089 89
imp 32090 89
all 32091
imp 32092 89
* 650 1
= 5 32094
imp 32095 89
imp 3612 32096
imp 32097 89
imp 32098 89
all 32099
imp 32100 89
imp 32093 32101
spec 2994 127 5655
spec 32102 5 32103
mp 32066 32104 5655
* 650 17
= 32106 1
mp 32037 5655 5655
intro 32108
intro 32109
mp 32039 5655 32110
intro 32111
dne 32112
subst 2204 17 658 32113 19217
= 32106 32094
imp 3612 2429
imp 3286 32116
imp 5244 119
imp 29876 32118
all 32119
spec 32120 5 5655
spec 32117 1 32121
= 127 655
imp 32123 89
imp 3313 32124
mp 3313 5655 5655
intro 32126
intro 32127
mp 32125 5655 32128
intro 32129
dne 32130
mp 3313 32122 32131
mp 32039 5655 30162
intro 32133
dne 32134
mp 3515 32132 32135
refl 655
law 32137
subst 32115 5 1 32136 32138
subst 32107 658 17 32114 32139
mp 32123 5655 5655
intro 32141
intro 32142
mp 32125 5655 32143
intro 32144
dne 32145
subst 8058 655 17 32140 32146
mp 19817 5655 32147
intro 32148
gen 32149
mp 32042 32105 32150
intro 32151
dne 32152
mp 37 5655 32153
intro 32154
gen 32155
mp 32025 32036 32156
intro 32157
dne 32158
intro 32159
intro 32160
gen 32161
gen 32162
intro 32163
gen 32164
mp 32006 32019 32165
mp 3014 31942 32166
intro 32167
imp 2970 332
all 32169
imp 2997 32170
all 32171
imp 2957 332
all 32173
ind 2997
spec 323 0 5655
subst 332 51 1 32011 32176
intro 32177
gen 32178
mp 32174 32175 32179
= 5 391
imp 32181 89
imp 1593 32182
imp 32183 89
imp 32184 89
all 32185
imp 32186 89
imp 32000 32187
spec 2994 5 5655
spec 32188 1 32189
mp 2970 32190 5655
subst 1381 5 2985 5655 7496
= 319 386
imp 32193 89
all 32194
imp 32195 89
= 319 648
imp 32197 89
all 32198
imp 32199 89
= 319 655
imp 32201 89
all 32202
imp 32203 89
imp 332 32204
imp 32200 32205
spec 339 183 5655
spec 32206 1 32207
spec 323 17 5655
mp 32196 32208 32209
imp 1593 332
spec 32211 1 5655
mp 2984 32212 5655
mp 332 32210 32213
subst 332 2985 5 32192 32214
intro 32215
mp 2986 5655 5655
intro 32217
intro 32218
mp 2988 5655 32219
intro 32220
dne 32221
mp 2986 32216 32222
intro 32223
mp 2984 5655 5655
intro 32225
intro 32226
mp 2988 5655 32227
intro 32228
dne 32229
mp 2984 32224 32230
intro 32231
mp 2989 32232 5655
mp 328 5655 32233
intro 32234
gen 32235
mp 2991 32191 32236
intro 32237
dne 32238
intro 32239
gen 32240
intro 32241
gen 32242
mp 32172 32180 32243
mp 2998 32168 32244
intro 32245
imp 32025 89
= 127 658
imp 32248 89
imp 3515 32249
imp 32250 89
imp 32251 89
all 32252
imp 32253 89
s 32106
= 7 32255
imp 32256 89
all 32257
imp 32258 89
* 1 32255
+ 32260 5
= 127 32261
imp 32262 89
all 32263
imp 32264 89
imp 32265 89
imp 32259 32266
imp 32267 89
imp 32268 89
all 32269
= 282 274
imp 32271 89
all 32272
imp 32273 89
imp 32274 89
imp 272 32275
imp 32276 89
imp 32277 89
all 32278
imp 32279 89
all 32280
spec 423 5 5655
spec 32281 1 32282
spec 421 127 32283
= 142 32094
imp 32285 89
imp 3612 32286
imp 32287 89
imp 32288 89
all 32289
imp 32290 89
spec 32289 1 5655
= 142 255
imp 32293 89
all 32294
imp 32295 89
imp 32296 89
imp 253 32297
imp 32298 89
= 599 274
imp 32300 89
all 32301
imp 32302 89
imp 32303 89
imp 272 32304
imp 32305 89
= 599 1483
imp 32307 89
all 32308
imp 32309 89
imp 32310 89
imp 1482 32311
imp 32312 89
imp 32306 32313
imp 1563 32314
all 32315
all 32316
= 184 1568
imp 32318 89
all 32319
imp 32320 89
+ 1573 17
= 142 32322
imp 32323 89
all 32324
imp 32325 89
imp 32326 89
imp 32321 32327
imp 32328 89
imp 32329 89
imp 32317 32330
imp 32331 89
imp 32332 89
imp 32299 32333
imp 32334 89
imp 32335 89
all 32336
imp 32337 89
spec 3513 17 5655
= 247 15161
imp 32340 89
all 32341
imp 32342 89
* 1 15161
+ 32344 51
= 127 32345
imp 32346 89
all 32347
imp 32348 89
imp 32349 89
imp 32343 32350
imp 32351 89
* 286 142
s 32353
= 1478 32354
imp 32355 89
all 32356
imp 32357 89
* 1 32354
+ 32359 1476
= 282 32360
imp 32361 89
all 32362
imp 32363 89
imp 32364 89
imp 32358 32365
imp 32366 89
imp 834 32367
imp 1074 32368
all 32369
all 32370
imp 32371 32269
imp 32372 89
imp 32373 89
imp 32352 32374
imp 32375 89
spec 32336 5 5655
mp 32352 5655 5655
= 752 1532
imp 32379 89
all 32380
imp 32381 89
= 7 471
imp 32383 89
all 32384
imp 32385 89
* 1 471
+ 32387 5
= 599 32388
imp 32389 89
all 32390
imp 32391 89
imp 32392 89
imp 32386 32393
imp 32394 89
+ 10985 1
* 1299 282
s 32397
= 32396 32398
imp 32399 89
all 32400
imp 32401 89
* 1 32398
+ 32403 10984
= 599 32404
imp 32405 89
all 32406
imp 32407 89
imp 32408 89
imp 32402 32409
imp 32410 89
imp 32395 32411
imp 32382 32412
* 286 599
s 32414
= 1478 32415
imp 32416 89
all 32417
imp 32418 89
* 1 32415
+ 32420 1476
= 606 32421
imp 32422 89
all 32423
imp 32424 89
imp 32425 89
imp 32419 32426
imp 32427 89
imp 615 32428
imp 20764 32429
all 32430
spec 32431 5 5655
spec 32413 1 32432
= 2640 1930
imp 32434 89
all 32435
imp 32436 89
imp 14079 5572
imp 19865 32438
spec 20572 599 20573
spec 32439 876 32440
mp 1074 32441 5655
spec 117 599 5655
mp 32437 32442 32443
mp 31946 32433 32444
mp 834 32445 5655
intro 32446
intro 32447
gen 32448
gen 32449
mp 32371 5655 32450
mp 32268 32451 5655
intro 32452
mp 32373 32378 32453
intro 32454
mp 32376 32377 32455
intro 32456
mp 32338 32339 32457
intro 32458
mp 3515 5655 32459
+ 1095 1
* 28295 17
s 32462
= 32461 32463
imp 32464 89
all 32465
imp 32466 89
* 1 32463
+ 32468 1094
= 127 32469
imp 32470 89
all 32471
imp 32472 89
imp 32473 89
imp 32467 32474
imp 32475 89
= 649 32463
imp 32477 89
all 32478
imp 32479 89
+ 32468 142
= 127 32481
imp 32482 89
all 32483
imp 32484 89
imp 32485 89
imp 32480 32486
imp 32487 89
* 20733 127
s 32489
= 1495 32490
imp 32491 89
all 32492
imp 32493 89
* 1 32490
+ 32495 282
= 142 32496
imp 32497 89
all 32498
imp 32499 89
imp 32500 89
imp 32494 32501
imp 32502 89
= 7 32490
imp 32504 89
all 32505
imp 32506 89
+ 32495 5
= 142 32508
imp 32509 89
all 32510
imp 32511 89
imp 32512 89
imp 32507 32513
imp 32514 89
imp 32515 8058
imp 32503 32516
* 20771 142
s 32518
= 184 32519
imp 32520 89
all 32521
imp 32522 89
* 1 32519
+ 32524 17
= 282 32525
imp 32526 89
all 32527
imp 32528 89
imp 32529 89
imp 32523 32530
imp 32531 89
= 7 32519
imp 32533 89
all 32534
imp 32535 89
+ 32524 5
= 282 32537
imp 32538 89
all 32539
imp 32540 89
imp 32541 89
imp 32536 32542
imp 32543 89
imp 32544 119
imp 32532 32545
all 32546
= 184 471
imp 32548 89
all 32549
imp 32550 89
+ 32387 17
= 599 32552
imp 32553 89
all 32554
imp 32555 89
imp 32556 89
imp 32551 32557
imp 32558 89
imp 32395 119
imp 32559 32560
all 32561
all 32562
= 606 549
imp 32564 89
all 32565
imp 32566 89
imp 32567 89
imp 547 32568
imp 32569 89
= 606 704
imp 32571 89
all 32572
imp 32573 89
imp 32574 89
imp 703 32575
imp 32576 89
imp 32577 119
imp 32570 32578
all 32579
all 32580
all 32581
spec 717 17 5655
spec 32582 5 32583
spec 32563 648 32584
spec 32547 127 32585
spec 32517 658 32586
mp 32488 32587 5655
* 876 127
s 32589
= 7 32590
imp 32591 89
all 32592
imp 32593 89
* 1 32590
+ 32595 5
= 142 32596
imp 32597 89
all 32598
imp 32599 89
imp 32600 89
imp 32594 32601
imp 32602 89
+ 1568 1
= 32604 32490
imp 32605 89
all 32606
imp 32607 89
+ 32495 1567
= 142 32609
imp 32610 89
all 32611
imp 32612 89
imp 32613 89
imp 32608 32614
imp 32615 89
imp 32603 32616
imp 28288 32617
imp 31946 32368
all 32619
spec 32620 142 5655
spec 32618 1 32621
mp 28284 32622 28293
mp 32268 32623 5655
mp 32476 32588 32624
mp 32248 32460 32625
intro 32626
mp 32251 32292 32627
intro 32628
mp 32291 5655 32629
intro 32630
gen 32631
mp 32270 32284 32632
intro 32633
dne 32634
intro 32635
mp 1196 5655 5655
intro 32637
intro 32638
mp 2960 5655 32639
intro 32640
dne 32641
mp 1196 32636 32642
intro 32643
mp 1663 5655 5655
intro 32645
intro 32646
mp 2960 5655 32647
intro 32648
dne 32649
mp 1663 32644 32650
intro 32651
mp 2961 5655 5655
intro 32653
intro 32654
mp 2963 5655 32655
intro 32656
dne 32657
mp 2961 32652 32658
intro 32659
mp 262 5655 5655
intro 32661
intro 32662
mp 2963 5655 32663
intro 32664
dne 32665
mp 262 32660 32666
intro 32667
mp 2964 32668 5655
mp 32254 5655 32669
intro 32670
gen 32671
mp 2966 5655 32672
intro 32673
dne 32674
mp 32247 5655 32675
intro 32676
gen 32677
mp 2969 5655 32678
intro 32679
dne 32680
intro 32681
gen 32682
gen 32683
mp 2995 32246 32684
intro 32685
= 5 51
= 17 51
= 649 15161
imp 32689 89
all 32690
imp 32691 89
+ 32344 142
= 127 32693
imp 32694 89
all 32695
imp 32696 89
imp 32697 89
imp 32692 32698
imp 32699 89
= 7 15161
imp 32701 89
all 32702
imp 32703 89
+ 32344 5
= 127 32705
imp 32706 89
all 32707
imp 32708 89
imp 32709 89
imp 32704 32710
imp 32711 89
imp 32712 17678
imp 32700 32713
* 51 127
s 32715
= 184 32716
imp 32717 89
all 32718
imp 32719 89
* 1 32716
+ 32721 17
= 142 32722
imp 32723 89
all 32724
imp 32725 89
imp 32726 89
imp 32720 32727
imp 32728 89
= 7 32716
imp 32730 89
all 32731
imp 32732 89
+ 32721 5
= 142 32734
imp 32735 89
all 32736
imp 32737 89
imp 32738 89
imp 32733 32739
imp 32740 89
imp 32741 119
imp 32729 32742
all 32743
= 599 549
imp 32745 89
all 32746
imp 32747 89
imp 32748 89
imp 547 32749
imp 32750 89
= 599 704
imp 32752 89
all 32753
imp 32754 89
imp 32755 89
imp 703 32756
imp 32757 89
imp 32758 119
imp 32751 32759
all 32760
all 32761
all 32762
spec 717 5 5655
spec 32763 1 32764
spec 715 0 32765
spec 32744 17 32766
spec 32714 51 32767
mp 949 32768 5655
mp 262 32769 5655
intro 32770
mp 949 5655 5655
intro 32772
intro 32773
mp 2947 5655 32774
intro 32775
dne 32776
mp 949 32771 32777
intro 32778
mp 1635 5655 5655
intro 32780
intro 32781
mp 2947 5655 32782
intro 32783
dne 32784
mp 1635 32779 32785
intro 32786
mp 2948 5655 5655
intro 32788
intro 32789
mp 2950 5655 32790
intro 32791
dne 32792
mp 2948 32787 32793
intro 32794
mp 2950 5655 32663
intro 32796
dne 32797
mp 262 32795 32798
intro 32799
mp 2951 32800 5655
mp 32688 5655 32801
intro 32802
gen 32803
mp 2953 5655 32804
intro 32805
dne 32806
mp 32687 5655 32807
intro 32808
gen 32809
mp 2956 5655 32810
intro 32811
dne 32812
intro 32813
gen 32814
mp 2959 32686 32815
intro 32816
= 1 18
= 13 0
mp 2927 5655 5655
intro 32820
intro 32821
mp 2929 5655 32822
intro 32823
dne 32824
mp 2921 32825 5655
subst 1381 5 0 32826 7496
mp 2932 5655 5655
intro 32828
intro 32829
mp 2934 5655 32830
intro 32831
dne 32832
mp 2921 32833 5655
subst 1373 1 0 32834 7299
subst 16946 0 1 32835 16949
subst 32819 0 5 32827 32836
refl 8
law 32838
subst 32818 8 0 32837 32839
mp 2922 5655 5655
intro 32841
intro 32842
mp 2924 5655 32843
intro 32844
dne 32845
mp 2921 32846 5655
subst 17678 0 8 32840 32847
mp 2896 5655 32848
intro 32849
imp 26460 2059
imp 18146 26463
imp 32852 89
imp 32853 89
all 32854
imp 32855 89
imp 26469 5723
imp 4771 32857
imp 32858 89
imp 32856 32859
imp 32860 89
imp 32861 89
imp 32851 32862
imp 32863 89
imp 32864 89
imp 18132 32865
imp 32866 89
imp 32867 89
all 32868
imp 32869 89
imp 7565 8381
imp 32871 89
imp 32872 89
all 32873
imp 32874 89
imp 32875 26532
imp 32876 89
imp 32877 89
imp 9498 32878
imp 32879 89
imp 32880 89
imp 7551 32881
imp 32882 89
imp 32883 89
all 32884
imp 32885 89
imp 4837 2845
imp 32887 89
imp 32888 89
all 32889
imp 32890 89
imp 2639 5723
imp 4771 32892
imp 32893 89
imp 32891 32894
imp 32895 89
imp 32896 89
imp 4086 32897
imp 32898 89
imp 32899 89
imp 4823 32900
imp 32901 89
imp 32902 89
all 32903
imp 32904 89
= 127 25
imp 32905 32906
imp 32886 32907
imp 32870 32908
= 4317 0
imp 32910 2638
= 64 3826
imp 32912 89
imp 23118 32913
imp 32914 89
imp 32915 89
all 32916
imp 32917 89
imp 32910 89
imp 32919 5828
imp 5131 32920
imp 32921 89
imp 32918 32922
imp 32923 89
imp 32924 89
imp 32911 32925
imp 32926 89
imp 32927 89
imp 23104 32928
imp 32929 89
imp 32930 89
all 32931
imp 32932 89
imp 7123 8561
imp 32934 89
imp 32935 89
all 32936
imp 32937 89
imp 32938 26591
imp 32939 89
imp 32940 89
imp 7109 32941
imp 32942 89
imp 32943 89
imp 7108 32944
imp 32945 89
imp 32946 89
all 32947
imp 32948 89
imp 5817 8381
imp 32950 89
imp 32951 89
all 32952
imp 32953 89
imp 8387 5828
imp 5131 32955
imp 32956 89
imp 32954 32957
imp 32958 89
imp 32959 89
imp 4505 32960
imp 32961 89
imp 32962 89
imp 5787 32963
imp 32964 89
imp 32965 89
all 32966
imp 32967 89
imp 32968 9650
imp 32949 32969
imp 32933 32970
all 32971
= 3826 0
imp 32973 1388
= 64 4309
imp 32975 89
imp 5301 32976
imp 32977 89
imp 32978 89
all 32979
imp 32980 89
imp 32973 89
imp 32982 5207
imp 5201 32983
imp 32984 89
imp 32981 32985
imp 32986 89
imp 32987 89
imp 32974 32988
imp 32989 89
imp 32990 89
imp 5287 32991
imp 32992 89
imp 32993 89
all 32994
imp 32995 89
imp 6551 8741
imp 32997 89
imp 32998 89
all 32999
imp 33000 89
imp 33001 30446
imp 33002 89
imp 33003 89
imp 7146 33004
imp 33005 89
imp 33006 89
imp 6537 33007
imp 33008 89
imp 33009 89
all 33010
imp 33011 89
imp 5983 8561
imp 33013 89
imp 33014 89
all 33015
imp 33016 89
imp 8567 5207
imp 5201 33018
imp 33019 89
imp 33017 33020
imp 33021 89
imp 33022 89
imp 8545 33023
imp 33024 89
imp 33025 89
imp 5969 33026
imp 33027 89
imp 33028 89
all 33029
imp 33030 89
imp 33031 2896
imp 33012 33032
imp 32996 33033
all 33034
all 33035
= 19328 0
imp 33037 1388
* 1524 282
= 64 33039
imp 33040 89
imp 13112 33041
imp 33042 89
imp 33043 89
all 33044
imp 33045 89
imp 33037 89
imp 33047 6161
imp 6155 33048
imp 33049 89
imp 33046 33050
imp 33051 89
imp 33052 89
imp 33038 33053
imp 33054 89
imp 33055 89
imp 13098 33056
imp 33057 89
imp 33058 89
all 33059
imp 33060 89
imp 6883 1069
imp 6699 9796
imp 33063 89
imp 33064 89
all 33065
imp 33066 89
imp 9802 6161
imp 6155 33068
imp 33069 89
imp 33067 33070
imp 33071 89
imp 33072 89
imp 33062 33073
imp 33074 89
imp 33075 89
imp 6685 33076
imp 33077 89
imp 33078 89
all 33079
imp 33080 89
imp 29795 2896
imp 33081 33082
imp 33061 33083
all 33084
all 33085
all 33086
imp 207 33087
imp 2639 33088
imp 2637 33089
imp 7699 2896
imp 29847 33091
imp 29825 33092
all 33093
all 33094
all 33095
imp 207 33096
imp 2820 33097
imp 5781 33098
all 33099
spec 2907 282 5655
spec 33100 142 33101
spec 33090 127 33102
mp 2919 33103 5655
mp 2102 33104 5655
mp 1397 33105 5655
spec 33036 17 33106
spec 32972 5 33107
spec 32909 1 33108
mp 2920 5655 5655
intro 33110
intro 33111
mp 2924 5655 33112
intro 33113
dne 33114
mp 2919 33115 5655
mp 2842 33109 33116
mp 2926 5655 5655
intro 33118
intro 33119
mp 2929 5655 33120
intro 33121
dne 33122
mp 2919 33123 5655
mp 2864 33117 33124
mp 2931 5655 5655
intro 33126
intro 33127
mp 2934 5655 33128
intro 33129
dne 33130
mp 2919 33131 5655
mp 2895 33125 33132
mp 2896 5655 33133
intro 33134
mp 2921 32850 33135
intro 33136
dne 33137
intro 33138
intro 33139
intro 33140
gen 33141
gen 33142
gen 33143
intro 33144
intro 33145
gen 33146
gen 33147
gen 33148
mp 2946 32817 33149
intro 33150
= 127 18
imp 4801 2845
imp 33153 89
imp 33154 89
all 33155
imp 33156 89
imp 33157 32894
imp 33158 89
imp 33159 89
imp 2843 33160
imp 33161 89
imp 33162 89
imp 4767 33163
imp 33164 89
imp 33165 89
all 33166
= 142 2739
imp 32973 996
imp 5983 32976
imp 33170 89
imp 33171 89
all 33172
imp 33173 89
imp 33174 32985
imp 33175 89
imp 33176 89
imp 33169 33177
imp 33178 89
imp 33179 89
imp 5969 33180
imp 33181 89
imp 33182 89
all 33183
imp 33184 89
= 1 8022
imp 33185 33186
imp 4766 2740
imp 26460 2740
imp 2749 4787
all 33190
all 33191
imp 33192 2770
imp 33193 89
imp 33194 89
imp 262 33195
imp 33196 89
imp 33197 89
all 33198
imp 33199 89
imp 33200 89
all 33201
imp 33202 89
= 2782 4317
imp 33204 89
imp 33203 33205
imp 33206 89
imp 33207 89
all 33208
imp 33209 89
= 5718 69
imp 33211 89
all 33212
imp 33213 89
imp 33214 89
imp 26469 33215
imp 4771 33216
imp 33217 89
imp 33210 33218
imp 33219 89
imp 33220 89
imp 33189 33221
imp 33222 89
imp 33223 89
imp 33188 33224
imp 33225 89
= 8022 0
imp 5786 33227
imp 32910 33227
imp 3318 5803
all 33230
all 33231
imp 33232 3339
imp 33233 89
imp 33234 89
imp 262 33235
imp 33236 89
imp 33237 89
all 33238
imp 33239 89
imp 33240 89
all 33241
imp 33242 89
imp 33243 32913
imp 33244 89
imp 33245 89
all 33246
imp 33247 89
imp 33248 32922
imp 33249 89
imp 33250 89
imp 33229 33251
imp 33252 89
imp 33253 89
imp 33228 33254
imp 33255 89
= 4309 0
imp 33257 996
= 64 3817
imp 33259 89
imp 6146 33260
imp 33261 89
imp 33262 89
all 33263
imp 33264 89
imp 33257 89
imp 33266 6161
imp 6155 33267
imp 33268 89
imp 33265 33269
imp 33270 89
imp 33271 89
imp 33258 33272
imp 33273 89
imp 33274 89
imp 6116 33275
imp 33276 89
imp 33277 89
all 33278
imp 33279 89
= 1 4480
imp 33280 33281
all 33282
imp 33256 33283
= 3817 0
imp 33285 996
= 64 23788
imp 33287 89
imp 6249 33288
imp 33289 89
imp 33290 89
all 33291
imp 33292 89
imp 33285 89
imp 33294 6264
imp 6258 33295
imp 33296 89
imp 33293 33297
imp 33298 89
imp 33299 89
imp 33286 33300
imp 33301 89
imp 33302 89
imp 6219 33303
imp 33304 89
imp 33305 89
all 33306
imp 33307 89
imp 33308 1381
all 33309
imp 33182 33310
all 33311
imp 7747 1381
all 33313
imp 6172 33314
all 33315
all 33316
spec 2176 606 5655
spec 33317 2783 33318
spec 33312 2739 33319
spec 33284 59 33320
imp 7565 26994
imp 33322 89
imp 33323 89
all 33324
imp 33325 89
imp 33326 27007
imp 33327 89
imp 33328 89
imp 9498 33329
imp 33330 89
imp 33331 89
imp 7551 33332
imp 33333 89
imp 22860 27044
imp 33335 89
imp 33336 89
all 33337
imp 33338 89
imp 33339 27057
imp 33340 89
imp 33341 89
imp 12831 33342
imp 33343 89
imp 33344 89
imp 22846 33345
imp 33346 89
imp 6484 8381
imp 33348 89
imp 33349 89
all 33350
imp 33351 89
imp 33352 32957
imp 33353 89
imp 33354 89
imp 9498 33355
imp 33356 89
imp 33357 89
imp 6470 33358
imp 33359 89
* 1 163
= 33361 3826
imp 33362 89
imp 33243 33363
imp 33364 89
imp 33365 89
all 33366
imp 33367 89
= 5823 163
imp 33369 89
all 33370
imp 33371 89
imp 33372 89
imp 32919 33373
imp 5131 33374
imp 33375 89
imp 33368 33376
imp 33377 89
imp 33378 89
imp 33229 33379
imp 33380 89
imp 33381 89
imp 33228 33382
imp 33383 89
imp 33360 33384
imp 33347 33385
imp 8387 33386
imp 8567 33387
imp 5142 33388
imp 6725 2638
= 1999 810
imp 33391 89
imp 5192 33392
imp 33393 89
imp 33394 89
all 33395
imp 33396 89
= 5202 17
imp 33398 89
all 33399
imp 33400 89
imp 33401 89
imp 8747 33402
imp 5201 33403
imp 33404 89
imp 33397 33405
imp 33406 89
imp 33407 89
imp 33390 33408
imp 33409 89
imp 33410 89
imp 5148 33411
imp 33412 89
imp 5259 8561
imp 33414 89
imp 33415 89
all 33416
imp 33417 89
imp 33418 33020
imp 33419 89
imp 33420 89
imp 12831 33421
imp 33422 89
imp 33423 89
imp 5245 33424
imp 33425 89
= 4480 0
imp 5147 33427
imp 32973 33427
imp 30647 5165
all 33430
all 33431
= 752 30652
imp 33433 89
all 33434
imp 33435 89
+ 30657 127
= 17 33437
imp 33438 89
all 33439
imp 33440 89
imp 33441 89
imp 33436 33442
imp 33443 89
imp 33444 89
imp 33432 33445
imp 33446 89
imp 33447 89
imp 262 33448
imp 33449 89
imp 33450 89
all 33451
imp 33452 89
imp 33453 89
all 33454
imp 33455 89
= 2782 4309
imp 33457 89
imp 33456 33458
imp 33459 89
imp 33460 89
all 33461
imp 33462 89
= 5202 69
imp 33464 89
all 33465
imp 33466 89
imp 33467 89
imp 32982 33468
imp 5201 33469
imp 33470 89
imp 33463 33471
imp 33472 89
imp 33473 89
imp 33429 33474
imp 33475 89
imp 33476 89
imp 33428 33477
imp 33478 89
imp 33426 33479
imp 33413 33480
imp 8567 33481
imp 8747 33482
imp 6110 33483
all 33484
imp 6115 4486
imp 6883 4486
imp 5097 6132
all 33488
all 33489
imp 33490 5116
imp 33491 89
imp 33492 89
imp 262 33493
imp 33494 89
imp 33495 89
all 33496
imp 33497 89
imp 33498 89
all 33499
imp 33500 89
= 1999 1524
imp 33502 89
imp 33501 33503
imp 33504 89
imp 33505 89
all 33506
imp 33507 89
= 6156 17
imp 33509 89
all 33510
imp 33511 89
imp 33512 89
imp 9802 33513
imp 6155 33514
imp 33515 89
imp 33508 33516
imp 33517 89
imp 33518 89
imp 33487 33519
imp 33520 89
imp 33521 89
imp 33486 33522
imp 33523 89
imp 6699 8741
imp 33525 89
imp 33526 89
all 33527
imp 33528 89
imp 8747 6161
imp 6155 33530
imp 33531 89
imp 33529 33532
imp 33533 89
imp 33534 89
imp 7146 33535
imp 33536 89
imp 33537 89
imp 6685 33538
imp 33539 89
= 26320 0
imp 6115 33541
imp 33257 33541
= 184 10971
imp 33544 89
all 33545
imp 33546 89
imp 33547 6132
all 33548
all 33549
+ 1524 599
s 33551
* 33552 5
s 33553
= 752 33554
imp 33555 89
all 33556
imp 33557 89
* 1 33554
+ 33559 127
= 17 33560
imp 33561 89
all 33562
imp 33563 89
imp 33564 89
imp 33558 33565
imp 33566 89
imp 33567 89
imp 33550 33568
imp 33569 89
imp 33570 89
imp 262 33571
imp 33572 89
imp 33573 89
all 33574
imp 33575 89
imp 33576 89
all 33577
imp 33578 89
= 2782 3817
imp 33580 89
imp 33579 33581
imp 33582 89
imp 33583 89
all 33584
imp 33585 89
= 6156 69
imp 33587 89
all 33588
imp 33589 89
imp 33590 89
imp 33266 33591
imp 6155 33592
imp 33593 89
imp 33586 33594
imp 33595 89
imp 33596 89
imp 33543 33597
imp 33598 89
imp 33599 89
imp 33542 33600
imp 33601 89
imp 33540 33602
imp 33524 33603
imp 8747 33604
imp 9802 33605
imp 6213 33606
all 33607
all 33608
= 1999 1471
imp 33610 89
imp 13285 33611
imp 33612 89
imp 33613 89
all 33614
imp 33615 89
= 6259 17
imp 33617 89
all 33618
imp 33619 89
imp 33620 89
imp 8772 33621
imp 6258 33622
imp 33623 89
imp 33616 33624
imp 33625 89
imp 33626 89
imp 17918 33627
imp 33628 89
imp 33629 89
imp 13271 33630
imp 33631 89
imp 6857 9796
imp 33633 89
imp 33634 89
all 33635
imp 33636 89
imp 9802 6264
imp 6258 33638
imp 33639 89
imp 33637 33640
imp 33641 89
imp 33642 89
imp 33062 33643
imp 33644 89
imp 33645 89
imp 6843 33646
imp 33647 89
imp 6218 2740
imp 33285 2740
imp 2749 6235
all 33651
all 33652
imp 33653 2770
imp 33654 89
imp 33655 89
imp 262 33656
imp 33657 89
imp 33658 89
all 33659
imp 33660 89
imp 33661 89
all 33662
imp 33663 89
= 2782 23788
imp 33665 89
imp 33664 33666
imp 33667 89
imp 33668 89
all 33669
imp 33670 89
= 6259 69
imp 33672 89
all 33673
imp 33674 89
imp 33675 89
imp 33294 33676
imp 6258 33677
imp 33678 89
imp 33671 33679
imp 33680 89
imp 33681 89
imp 33650 33682
imp 33683 89
imp 33684 89
imp 33649 33685
imp 33686 89
imp 33648 33687
imp 33632 33688
imp 9802 33689
imp 8772 33690
imp 6945 33691
all 33692
all 33693
all 33694
imp 8168 1388
= 1999 2647
imp 33697 89
imp 17279 33698
imp 33699 89
imp 33700 89
all 33701
imp 33702 89
= 6991 17
imp 33704 89
all 33705
imp 33706 89
imp 33707 89
imp 8204 33708
imp 6990 33709
imp 33710 89
imp 33703 33711
imp 33712 89
imp 33713 89
imp 33696 33714
imp 33715 89
imp 33716 89
imp 17265 33717
imp 33718 89
imp 6981 2137
imp 33720 89
imp 33721 89
all 33722
imp 33723 89
imp 33724 7736
imp 33725 89
imp 33726 89
imp 2703 33727
imp 33728 89
imp 33729 89
imp 6951 33730
imp 33731 89
imp 6950 2740
= 17919 0
imp 33734 2740
imp 2749 6967
all 33736
all 33737
imp 33738 2770
imp 33739 89
imp 33740 89
imp 262 33741
imp 33742 89
imp 33743 89
all 33744
imp 33745 89
imp 33746 89
all 33747
imp 33748 89
* 2647 282
= 2782 33750
imp 33751 89
imp 33749 33752
imp 33753 89
imp 33754 89
all 33755
imp 33756 89
imp 33734 89
= 6991 69
imp 33759 89
all 33760
imp 33761 89
imp 33762 89
imp 33758 33763
imp 6990 33764
imp 33765 89
imp 33757 33766
imp 33767 89
imp 33768 89
imp 33735 33769
imp 33770 89
imp 33771 89
imp 33733 33772
imp 33773 89
imp 33732 33774
imp 33719 33775
imp 2102 33776
imp 8204 33777
imp 7770 33778
all 33779
all 33780
all 33781
all 33782
imp 16748 2679
imp 33784 89
imp 33785 89
all 33786
imp 33787 89
= 7817 17
imp 33789 89
all 33790
imp 33791 89
imp 33792 89
imp 2639 33793
imp 7816 33794
imp 33795 89
imp 33788 33796
imp 33797 89
imp 33798 89
imp 2646 33799
imp 33800 89
imp 33801 89
imp 16734 33802
imp 33803 89
imp 16700 2137
imp 33805 89
imp 33806 89
all 33807
imp 33808 89
imp 33809 7825
imp 33810 89
imp 33811 89
imp 2703 33812
imp 33813 89
imp 33814 89
imp 16686 33815
imp 33816 89
imp 7775 2740
imp 2749 7793
all 33819
all 33820
imp 33821 2770
imp 33822 89
imp 33823 89
imp 262 33824
imp 33825 89
imp 33826 89
all 33827
imp 33828 89
imp 33829 89
all 33830
imp 33831 89
imp 33832 2785
imp 33833 89
imp 33834 89
all 33835
imp 33836 89
= 7817 69
imp 33838 89
all 33839
imp 33840 89
imp 33841 89
imp 2791 33842
imp 7816 33843
imp 33844 89
imp 33837 33845
imp 33846 89
imp 33847 89
imp 2744 33848
imp 33849 89
imp 33850 89
imp 33818 33851
imp 33852 89
imp 33817 33853
imp 33804 33854
imp 2102 33855
imp 2639 33856
imp 7860 33857
all 33858
all 33859
all 33860
all 33861
all 33862
spec 2818 606 5655
spec 33863 599 33864
spec 33783 282 33865
spec 33695 127 33866
spec 33609 17 33867
spec 33485 5 33868
spec 33389 1 33869
mp 5781 33870 5655
mp 8387 33871 5655
mp 2639 33872 5655
mp 33334 33873 5655
mp 33165 33874 5655
mp 33226 33321 33875
spec 33187 142 33876
mp 32933 33877 5655
mp 33168 5655 33878
intro 33879
gen 33880
mp 33167 5655 33881
intro 33882
dne 33883
mp 33152 5655 33884
intro 33885
gen 33886
mp 2863 5655 33887
intro 33888
dne 33889
intro 33890
intro 33891
intro 33892
gen 33893
gen 33894
gen 33895
intro 33896
intro 33897
intro 33898
gen 33899
gen 33900
gen 33901
mp 2908 33151 33902
intro 33903
imp 4766 33227
imp 26460 33227
imp 3318 4787
all 33907
all 33908
imp 33909 3339
imp 33910 89
imp 33911 89
imp 262 33912
imp 33913 89
imp 33914 89
all 33915
imp 33916 89
imp 33917 89
all 33918
imp 33919 89
* 1 436
= 33921 4317
imp 33922 89
imp 33920 33923
imp 33924 89
imp 33925 89
all 33926
imp 33927 89
= 5718 436
imp 33929 89
all 33930
imp 33931 89
imp 33932 89
imp 26469 33933
imp 4771 33934
imp 33935 89
imp 33928 33936
imp 33937 89
imp 33938 89
imp 33906 33939
imp 33940 89
imp 33941 89
imp 33905 33942
imp 33943 89
imp 7565 2679
imp 33945 89
imp 33946 89
all 33947
imp 33948 89
imp 2639 27004
imp 4771 33950
imp 33951 89
imp 33949 33952
imp 33953 89
imp 33954 89
imp 2646 33955
imp 33956 89
imp 33957 89
imp 7551 33958
imp 33959 89
imp 5786 33427
imp 32910 33427
imp 30647 5803
all 33963
all 33964
imp 33965 33445
imp 33966 89
imp 33967 89
imp 262 33968
imp 33969 89
imp 33970 89
all 33971
imp 33972 89
imp 33973 89
all 33974
imp 33975 89
* 1 2414
= 33977 3826
imp 33978 89
imp 33976 33979
imp 33980 89
imp 33981 89
all 33982
imp 33983 89
= 5823 2414
imp 33985 89
all 33986
imp 33987 89
imp 33988 89
imp 32919 33989
imp 5131 33990
imp 33991 89
imp 33984 33992
imp 33993 89
imp 33994 89
imp 33962 33995
imp 33996 89
imp 33997 89
imp 33961 33998
imp 33999 89
= 5143 5
imp 34001 89
all 34002
imp 34003 89
imp 34004 1288
imp 5201 34005
spec 27428 777 27429
spec 34006 51 34007
mp 5131 5655 5655
intro 34009
intro 34010
mp 5141 5655 34011
intro 34012
dne 34013
mp 5131 34008 34014
mp 5786 34015 5655
mp 27422 27423 34016
intro 34017
dne 34018
intro 34019
mp 33961 5655 34020
= 0 4317
= 319 3826
imp 34023 89
all 34024
imp 34025 89
spec 9132 4317 9133
= 319 22024
imp 34028 89
all 34029
imp 34030 89
imp 332 34031
imp 6730 34032
spec 339 606 5655
spec 34033 599 34034
mp 6582 34035 19320
mp 4479 34036 15203
mp 34026 34027 34037
= 1 3826
refl 4317
law 34040
subst 34039 4317 0 5655 34041
mp 34022 34038 34042
intro 34043
mp 32910 34044 5655
intro 34045
dne 34046
intro 34047
mp 33962 5655 34048
= 27518 3325
imp 34050 89
all 34051
imp 34052 89
+ 3330 2414
= 17 34054
imp 34055 89
all 34056
imp 34057 89
imp 34058 89
imp 34053 34059
imp 34060 89
imp 34061 89
imp 33909 34062
imp 34063 89
imp 34064 89
imp 262 34065
imp 34066 89
imp 34067 89
all 34068
imp 34069 89
imp 34070 89
all 34071
imp 34072 89
* 59 436
= 34074 4317
imp 34075 89
imp 34073 34076
imp 34077 89
spec 33982 59 5655
= 1799 30652
imp 34080 89
all 34081
imp 34082 89
+ 30657 1797
= 17 34084
imp 34085 89
all 34086
imp 34087 89
imp 34088 89
imp 34083 34089
imp 34090 89
imp 34091 89
imp 33965 34092
imp 34093 89
imp 34094 89
imp 262 34095
imp 34096 89
imp 34097 89
all 34098
imp 34099 89
imp 34100 89
all 34101
imp 34102 89
imp 22860 34103
imp 27587 5165
all 34105
all 34106
* 599 127
s 34108
+ 34109 1
= 34110 27594
imp 34111 89
all 34112
imp 34113 89
+ 27599 34108
= 17 34115
imp 34116 89
all 34117
imp 34118 89
imp 34119 89
imp 34114 34120
imp 34121 89
imp 34122 89
imp 34107 34123
imp 34124 89
imp 34125 89
imp 262 34126
imp 34127 89
imp 34128 89
all 34129
imp 34130 89
imp 34131 89
all 34132
imp 34133 89
imp 6744 34134
all 34135
imp 18743 6132
all 34137
all 34138
= 1799 18753
imp 34140 89
all 34141
imp 34142 89
+ 18758 1797
= 17 34144
imp 34145 89
all 34146
imp 34147 89
imp 34148 89
imp 34143 34149
imp 34150 89
imp 34151 89
imp 34139 34152
imp 34153 89
imp 34154 89
imp 262 34155
imp 34156 89
imp 34157 89
all 34158
imp 34159 89
imp 34160 89
all 34161
imp 34162 89
imp 6902 34163
all 34164
all 34165
imp 23118 34166
spec 18881 282 18882
spec 34167 5 34168
mp 20249 34169 5655
spec 34136 142 34170
spec 34104 1 34171
mp 7565 34172 5655
mp 34073 5655 34173
* 69 2414
= 34175 1
* 962 1999
* 2537 962
= 34178 1
* 606 1999
* 777 962
= 34181 5718
refl 34180
law 34183
subst 34182 1999 599 5655 34184
= 34178 27659
refl 34177
law 34187
subst 34186 962 606 5655 34188
subst 34179 34180 4317 34185 34189
* 1 31204
= 1 34178
* 1 2542
* 5 34193
* 5 26703
* 17 34195
= 34196 1
* 64 2542
spec 27664 2542 27666
* 59 2542
* 69 26703
* 1 26703
= 34201 34202
refl 34200
law 34204
subst 34203 59 64 27673 34205
= 1 34201
spec 84 2542 27683
subst 34207 34200 34194 34208 34205
subst 34197 34200 34198 34206 34209
subst 34197 34198 34191 34199 34210
* 127 1999
* 5 34212
* 142 962
* 17 34214
= 34215 70
= 34214 1
* 5 2414
= 34218 59
refl 33921
law 34220
subst 34219 436 2542 28003 34221
* 1223 17
* 1028 1
* 5 1706
= 34224 34225
spec 85 127 27665
spec 34226 17 34227
* 341 17
* 2321 127
= 34230 1223
spec 28001 1 28002
refl 34229
law 34233
subst 34231 341 1223 34232 34234
= 1 34230
* 2289 1
* 282 59
= 34237 34238
all 34239
spec 86 127 5655
spec 34240 1 34241
spec 31234 17 34242
subst 34236 34229 34212 34243 34234
subst 34217 34229 34223 34235 34244
subst 34217 34223 33921 34228 34245
subst 34217 33921 34193 34222 34246
refl 34213
law 34248
subst 34216 34212 34193 34247 34249
* 2537 1
* 17 1706
= 34251 34252
spec 27681 127 27682
spec 34253 1999 34254
subst 34179 34213 34194 34250 34255
subst 34179 34194 34191 34211 34256
subst 34192 34177 34191 34257 34188
* 64 436
* 1341 2414
= 34260 27662
refl 34259
law 34262
subst 34261 436 2542 28003 34263
= 34175 33977
refl 34074
law 34266
subst 34265 59 64 27673 34267
subst 34176 34259 34198 34264 34268
subst 34176 34198 34191 34199 34269
subst 34176 34191 34177 34258 34270
subst 34176 34177 4317 34190 34271
mp 34075 34174 34272
intro 34273
mp 34078 34079 34274
intro 34275
mp 33984 5655 34276
= 5823 142
imp 34278 89
all 34279
imp 34280 89
imp 34281 89
= 5202 282
imp 34283 89
all 34284
imp 34285 89
imp 34286 89
= 5202 2289
imp 34288 89
all 34289
imp 34290 89
imp 34291 89
imp 5207 34292
imp 34287 34293
imp 6110 34294
imp 6161 33591
imp 33513 34296
imp 6213 34297
all 34298
spec 2621 777 5655
spec 34299 127 34300
spec 34295 17 34301
mp 5142 34302 5655
= 3968 777
imp 34304 89
imp 23118 34305
imp 34306 89
imp 34307 89
all 34308
imp 34309 89
imp 8567 34282
imp 5131 34311
imp 34312 89
imp 34310 34313
imp 34314 89
imp 34315 89
imp 17772 34316
imp 34317 89
imp 34318 89
imp 23104 34319
imp 34320 89
imp 23197 8741
imp 34322 89
imp 34323 89
all 34324
imp 34325 89
imp 34326 30446
imp 34327 89
imp 34328 89
imp 17816 34329
imp 34330 89
imp 34331 89
imp 23183 34332
imp 34333 89
imp 34334 30445
imp 6146 9796
imp 34336 89
imp 34337 89
all 34338
imp 34339 89
imp 34340 33070
imp 34341 89
imp 34342 89
imp 9794 34343
imp 34344 89
imp 34345 89
imp 6116 34346
imp 34347 89
imp 34348 33069
all 34349
imp 6275 6266
all 34351
all 34352
spec 2039 777 5655
spec 34353 606 34354
spec 34350 282 34355
spec 34335 127 34356
mp 34321 34357 5655
mp 5131 34358 34014
mp 8567 34359 5655
mp 34282 34303 34360
imp 22860 29307
imp 34362 89
imp 34363 89
all 34364
imp 34365 89
imp 8387 27054
imp 5131 34367
imp 34368 89
imp 34366 34369
imp 34370 89
imp 34371 89
imp 17715 34372
imp 34373 89
imp 34374 89
imp 22846 34375
imp 34376 89
imp 5192 8561
imp 34378 89
imp 34379 89
all 34380
imp 34381 89
imp 34382 33020
imp 34383 89
imp 34384 89
imp 17772 34385
imp 34386 89
imp 34387 89
imp 5148 34388
imp 34389 89
imp 34390 33019
imp 6146 8741
imp 34392 89
imp 34393 89
all 34394
imp 34395 89
imp 34396 33532
imp 34397 89
imp 34398 89
imp 8725 34399
imp 34400 89
imp 34401 89
imp 6116 34402
imp 34403 89
imp 34404 33531
all 34405
spec 34353 599 34354
spec 34406 142 34407
spec 34391 17 34408
mp 34377 34409 5655
mp 5131 34410 34014
mp 8387 34411 5655
mp 27054 34361 34412
intro 34413
intro 34414
mp 33991 34277 34415
intro 34416
mp 33994 34049 34417
intro 34418
mp 33997 34021 34419
intro 34420
intro 34421
mp 2678 5655 5655
intro 34423
intro 34424
mp 33945 5655 34425
intro 34426
dne 34427
mp 2678 34422 34428
intro 34429
mp 7565 5655 5655
intro 34431
intro 34432
mp 33945 5655 34433
intro 34434
dne 34435
mp 7565 34430 34436
intro 34437
mp 33946 34438 5655
mp 34000 5655 34439
intro 34440
gen 34441
mp 33948 5655 34442
intro 34443
dne 34444
intro 34445
mp 33951 5655 5655
intro 34447
intro 34448
mp 33953 5655 34449
intro 34450
dne 34451
mp 33951 34446 34452
intro 34453
mp 33949 5655 5655
intro 34455
intro 34456
mp 33953 5655 34457
intro 34458
dne 34459
mp 33949 34454 34460
intro 34461
mp 33954 5655 5655
intro 34463
intro 34464
mp 33956 5655 34465
intro 34466
dne 34467
mp 33954 34462 34468
intro 34469
mp 2646 5655 5655
intro 34471
intro 34472
mp 33956 5655 34473
intro 34474
dne 34475
mp 2646 34470 34476
intro 34477
mp 33957 5655 5655
intro 34479
intro 34480
mp 33959 5655 34481
intro 34482
dne 34483
mp 33957 34478 34484
intro 34485
mp 7551 5655 5655
intro 34487
intro 34488
mp 33959 5655 34489
intro 34490
dne 34491
mp 7551 34486 34492
intro 34493
mp 33960 34494 5655
intro 34495
mp 2680 5655 34425
intro 34497
dne 34498
mp 2678 34496 34499
intro 34500
mp 2677 5655 5655
intro 34502
intro 34503
mp 2680 5655 34504
intro 34505
dne 34506
mp 2677 34501 34507
intro 34508
mp 2681 34509 5655
mp 33944 5655 34510
intro 34511
gen 34512
mp 2683 5655 34513
intro 34514
dne 34515
intro 34516
mp 2692 5655 5655
intro 34518
intro 34519
mp 2694 5655 34520
intro 34521
dne 34522
mp 2692 34517 34523
intro 34524
mp 2684 5655 5655
intro 34526
intro 34527
mp 2694 5655 34528
intro 34529
dne 34530
mp 2684 34525 34531
intro 34532
mp 2695 5655 5655
intro 34534
intro 34535
mp 2697 5655 34536
intro 34537
dne 34538
mp 2695 34533 34539
intro 34540
mp 2697 5655 34473
intro 34542
dne 34543
mp 2646 34541 34544
intro 34545
mp 2698 5655 5655
intro 34547
intro 34548
mp 2700 5655 34549
intro 34550
dne 34551
mp 2698 34546 34552
intro 34553
mp 2645 5655 5655
intro 34555
intro 34556
mp 2700 5655 34557
intro 34558
dne 34559
mp 2645 34554 34560
intro 34561
mp 2701 34562 5655
intro 34563
intro 34564
intro 34565
intro 34566
intro 34567
gen 34568
gen 34569
gen 34570
gen 34571
gen 34572
gen 34573
gen 34574
mp 2819 33904 34575
intro 34576
imp 349 1401
imp 1401 349
imp 34579 89
imp 34578 34580
imp 584 2581
all 34582
imp 455 1181
imp 371 34584
all 34585
= 59 161
imp 34587 89
all 34588
imp 34589 89
imp 34590 371
imp 371 34590
imp 34592 89
imp 34591 34593
imp 34594 89
imp 34586 34595
all 34596
spec 2607 5 5655
spec 34597 1 34598
spec 2605 17 34599
mp 3519 5655 5655
intro 34601
intro 34602
mp 3521 5655 34603
intro 34604
dne 34605
spec 3518 1 34606
mp 584 34607 5655
mp 1372 34608 5655
subst 584 1 127 34609 5655
mp 2347 5655 34610
intro 34611
dne 34612
intro 34613
intro 34614
gen 34615
mp 34583 34600 34616
mp 34578 5655 5655
intro 34618
intro 34619
mp 34581 34617 34620
intro 34621
dne 34622
mp 349 34623 5655
mp 1401 5655 34624
intro 34625
intro 34626
intro 34627
intro 34628
gen 34629
gen 34630
gen 34631
mp 2622 34577 34632
intro 34633
imp 2546 371
imp 371 2546
imp 34636 89
imp 34635 34637
= 59 26703
imp 34639 89
all 34640
imp 34641 89
imp 34642 503
imp 503 34642
imp 34644 89
imp 34643 34645
imp 34646 89
imp 34586 34647
imp 34590 584
imp 584 34590
imp 34650 89
imp 34649 34651
imp 34652 89
imp 2583 34653
all 34654
spec 2595 5 5655
spec 34655 17 34656
spec 34648 1 34657
mp 2599 34658 5655
mp 34635 5655 5655
intro 34660
intro 34661
mp 34638 34659 34662
intro 34663
dne 34664
subst 1739 69 1341 22304 5655
mp 2546 34665 34666
intro 34667
mp 2600 5655 34668
= 1 436
subst 34670 69 1341 22304 29102
= 70 163
imp 34672 89
all 34673
imp 34674 89
imp 29192 34675
spec 352 1 5655
spec 351 5 34677
spec 34676 17 34678
mp 371 34679 5655
subst 1739 1341 69 34671 34680
intro 34681
mp 2601 34669 34682
intro 34683
intro 34684
gen 34685
gen 34686
gen 34687
mp 2608 34634 34688
intro 34689
= 59 163
imp 34691 89
all 34692
imp 34693 89
imp 503 2568
imp 371 34695
all 34696
imp 34697 89
imp 2564 34698
imp 34699 89
imp 34700 89
imp 97 34701
imp 34702 89
= 55 127
imp 34704 89
all 34705
imp 34706 89
imp 584 2568
imp 503 34708
all 34709
imp 34710 89
imp 34707 34711
imp 34712 89
imp 34713 89
imp 2564 34714
imp 34715 89
= 59 2414
imp 34717 89
all 34718
imp 34719 89
* 142 51
= 59 34721
imp 34722 89
all 34723
imp 34724 89
imp 34720 34725
imp 34590 34726
imp 34716 34727
= 55 142
imp 34729 89
all 34730
imp 34731 89
imp 455 2568
imp 584 34733
all 34734
imp 34735 89
imp 34732 34736
imp 34737 89
imp 34738 89
imp 34707 34739
imp 34740 89
= 59 22408
imp 34742 89
all 34743
imp 34744 89
imp 2541 34745
imp 2546 34746
imp 34741 34747
all 34748
imp 2522 584
imp 455 34750
all 34751
imp 34752 89
imp 2514 34753
imp 34754 89
imp 34755 89
imp 2518 34756
imp 34757 89
imp 2536 2546
imp 2541 34759
imp 34758 34760
all 34761
all 34762
spec 2553 1 5655
spec 2552 5 34764
spec 34763 51 34765
spec 34749 17 34766
spec 34728 1 34767
spec 2579 1 5655
spec 2578 5 34769
mp 2583 34770 5655
mp 34703 34768 34771
= 1999 70
spec 34692 17 5655
spec 22302 1 22303
subst 29164 70 1999 34775 29161
mp 34773 34774 34776
intro 34777
mp 34694 34772 34778
mp 2587 34779 5655
subst 1739 22408 17 22419 34780
intro 34781
mp 2588 5655 34782
= 70 142
imp 34784 89
all 34785
imp 34786 89
= 70 2321
imp 34788 89
all 34789
imp 34790 89
imp 34787 34791
spec 351 17 34677
spec 34792 5 34793
mp 503 34794 5655
intro 34795
mp 2589 34783 34796
intro 34797
intro 34798
gen 34799
gen 34800
gen 34801
mp 2596 34690 34802
intro 34803
spec 97 5 5655
mp 2564 5655 34805
mp 97 5655 17579
spec 2556 1 5655
spec 2555 51 34808
spec 34582 1 5655
mp 503 34810 5655
mp 371 34811 5655
mp 1181 34809 34812
intro 34813
intro 34814
gen 34815
mp 2571 34807 34816
intro 34817
mp 2574 34806 34818
intro 34819
intro 34820
gen 34821
gen 34822
mp 2580 34804 34823
intro 34824
spec 92 5 5655
subst 1401 5 1 5655 34826
intro 34827
gen 34828
gen 34829
mp 2557 34825 34830
intro 34831
= 59 26499
imp 34833 89
all 34834
imp 34835 89
= 59 884
imp 34837 89
all 34838
imp 34839 89
= 59 26502
imp 34841 89
all 34842
imp 34843 89
= 59 4063
imp 34845 89
all 34846
imp 34847 89
imp 34848 371
imp 34844 34849
all 34850
imp 34851 89
imp 34840 34852
imp 34853 89
imp 34854 89
imp 34836 34855
imp 34856 89
imp 34857 89
all 34858
* 282 777
= 59 34860
imp 34861 89
all 34862
imp 34863 89
imp 34864 2241
all 34865
imp 34866 89
imp 371 34867
imp 34868 89
imp 34869 89
imp 34844 34870
imp 34871 89
imp 34872 89
all 34873
imp 34874 89
spec 2505 1028 5655
spec 34875 962 34876
= 70 26703
imp 34878 89
all 34879
imp 34880 89
= 341 884
imp 34882 89
all 34883
imp 34884 89
= 341 26499
imp 34886 89
all 34887
imp 34888 89
mp 34854 5655 5655
intro 34890
intro 34891
mp 34856 5655 34892
intro 34893
dne 34894
mp 34851 5655 5655
intro 34896
intro 34897
mp 34853 34895 34898
intro 34899
dne 34900
spec 34850 17 34901
= 2532 2532
spec 34887 282 5655
refl 2532
law 34905
mp 34903 34904 34906
intro 34907
mp 34889 34902 34908
= 2537 2537
spec 34883 142 5655
refl 2537
law 34912
mp 34910 34911 34913
intro 34914
mp 34885 34909 34915
* 142 282
= 341 34917
imp 34918 89
all 34919
imp 34920 89
= 70 34917
imp 34922 89
all 34923
imp 34924 89
imp 1401 1710
imp 2347 34926
imp 1739 1921
imp 2010 34928
all 34929
spec 1743 17 5655
spec 34930 5 34931
spec 34927 26703 34932
= 341 4063
imp 34934 89
all 34935
imp 34936 89
= 341 26502
imp 34938 89
all 34939
imp 34940 89
= 59 26744
imp 34942 89
all 34943
imp 34944 89
imp 34945 503
imp 34864 34946
= 70 4063
imp 34948 89
all 34949
imp 34950 89
all 34947
imp 34952 89
imp 34951 34953
= 70 26502
imp 34955 89
all 34956
imp 34957 89
imp 34954 89
imp 34959 89
imp 34958 34960
mp 34959 5655 5655
intro 34962
intro 34963
mp 34961 5655 34964
intro 34965
dne 34966
mp 34952 5655 5655
intro 34968
intro 34969
mp 34954 34967 34970
intro 34971
dne 34972
spec 34947 17 34973
mp 34941 34974 5655
mp 34937 34975 5655
mp 345 34933 34976
= 59 28887
imp 34978 89
all 34979
imp 34980 89
* 22134 1
= 34982 2289
imp 34983 89
all 34984
imp 34985 89
imp 1739 34986
* 21692 1
= 34988 18552
imp 34989 89
all 34990
imp 34991 89
imp 1739 34992
all 34993
spec 2509 127 5655
spec 34994 1 34995
spec 34987 142 34996
imp 2912 2522
imp 2630 34998
= 1917 599
imp 35000 89
all 35001
imp 35002 89
all 34999
imp 35004 89
imp 35003 35005
= 1917 606
imp 35007 89
all 35008
imp 35009 89
imp 35006 89
imp 35011 89
imp 35010 35012
mp 35011 5655 5655
intro 35014
intro 35015
mp 35013 5655 35016
intro 35017
dne 35018
mp 35004 5655 5655
intro 35020
intro 35021
mp 35006 35019 35022
intro 35023
dne 35024
spec 34999 1 35025
= 31232 26502
imp 35027 89
all 35028
imp 35029 89
imp 34986 1739
imp 2102 35031
imp 34992 1739
imp 2639 35033
all 35034
spec 1879 127 5655
spec 35035 1 35036
spec 35032 599 35037
mp 1397 35038 5655
= 1 2321
refl 341
law 35041
subst 35040 341 5 5655 35042
mp 34958 5655 5655
intro 35044
intro 35045
mp 34961 5655 35046
intro 35047
dne 35048
subst 34864 5 341 35043 35049
mp 35030 35039 35050
mp 2912 35026 35051
= 31232 4063
imp 35053 89
all 35054
imp 35055 89
spec 35032 282 35037
mp 1397 35057 5655
mp 34951 5655 5655
intro 35059
intro 35060
mp 34954 34967 35061
intro 35062
dne 35063
subst 34945 5 341 35043 35064
mp 35056 35058 35065
mp 2522 35052 35066
mp 455 34997 35067
subst 34981 341 5 5655 35068
mp 34925 34977 35069
mp 34921 5655 35070
intro 35071
gen 35072
mp 1400 34916 35073
intro 35074
dne 35075
mp 34881 5655 35076
intro 35077
gen 35078
mp 34859 34877 35079
intro 35080
dne 35081
mp 2546 5655 35082
intro 35083
= 1 2542
= 1223 0
spec 49 17 5655
subst 35086 0 5 17603 35087
refl 1341
law 35089
subst 35085 1341 0 35088 35090
spec 102 1 5655
subst 1739 0 1341 35091 35092
mp 2546 5655 35093
intro 35094
mp 2820 35084 35095
intro 35096
dne 35097
intro 35098
intro 35099
intro 35100
gen 35101
gen 35102
gen 35103
gen 35104
gen 35105
mp 2554 34832 35106
intro 35107
* 2414 1
= 35109 161
imp 35110 89
all 35111
imp 35112 89
spec 35111 1 5655
* 2414 5
= 35115 1
* 142 163
= 35117 1706
refl 31230
law 35119
subst 35118 70 5 5655 35120
= 1 35117
= 35117 1
subst 35118 70 1999 34775 35120
subst 35123 34212 34193 34247 35124
subst 35122 31230 34193 35125 35120
* 26703 5
= 35127 1
* 17 1223
* 127 1028
= 35130 1
* 1999 127
* 962 1
* 5 341
= 35133 35134
spec 85 17 27665
spec 35135 127 35136
* 70 127
* 163 142
= 35139 3968
refl 35138
law 35141
subst 35140 70 1999 34775 35142
= 1 35139
spec 31235 1 31236
spec 27680 127 35145
subst 35144 35138 35129 35146 35142
subst 35131 35138 35132 35143 35147
subst 35131 35132 34193 35137 35148
* 127 2321
= 35150 341
refl 31208
law 35152
subst 35151 341 1223 34232 35153
spec 31251 1 31252
subst 35128 31208 35129 35154 35155
subst 35128 35129 34193 35149 35156
= 35115 64
refl 1871
law 35159
subst 35158 436 2542 28003 35160
subst 35116 31207 34193 35157 35161
subst 35116 34193 31230 35126 35162
subst 35116 31230 163 35121 35163
mp 1872 35114 35164
intro 35165
mp 35113 5655 35166
intro 35167
gen 35168
mp 1738 5655 35169
intro 35170
dne 35171
intro 35172
gen 35173
gen 35174
gen 35175
mp 2510 35108 35176
intro 35177
= 25 17
imp 35179 89
all 35180
imp 35181 89
imp 455 2241
all 35183
imp 35184 89
imp 371 35185
imp 35186 89
imp 35187 89
imp 584 35188
imp 35189 89
imp 35190 89
all 35191
imp 35192 89
imp 19288 35193
imp 17666 2500
all 35195
spec 2503 5 5655
spec 35196 5 35197
spec 35194 1 35198
spec 107 5 5655
mp 35182 35199 35200
gen 35201
gen 35202
mp 2506 35178 35203
intro 35204
= 25 386
imp 35206 89
all 35207
imp 35208 89
imp 35209 2500
all 35210
all 35211
imp 2503 35212
all 35213
imp 20114 2500
all 35215
all 35216
ind 2503
imp 503 2180
all 35219
imp 35220 89
imp 92 35221
imp 35222 89
imp 35223 89
imp 371 35224
imp 35225 89
spec 2498 1 5655
= 70 17
imp 35228 89
all 35229
imp 35230 89
imp 503 503
imp 371 35232
all 35233
imp 35234 89
imp 35231 35235
imp 35236 89
imp 35237 89
imp 1739 35238
imp 35239 89
mp 20114 20115 5655
subst 1381 5 0 35241 7496
spec 2188 1 5655
subst 35240 0 5 35242 35243
mp 35226 35227 35244
intro 35245
intro 35246
gen 35247
gen 35248
mp 35217 35218 35249
imp 1069 1373
= 2206 17
imp 35252 89
all 35253
imp 35254 89
imp 35255 89
imp 510 35256
imp 35257 89
imp 580 35258
imp 35259 89
imp 35251 35260
imp 35261 89
imp 35262 89
all 35263
spec 2239 1 5655
spec 2238 5 35265
imp 2491 89
all 35267
imp 35268 89
imp 2373 89
all 35270
imp 7387 2500
imp 4873 2500
all 35273
spec 35274 1 5655
spec 35272 17 35275
= 7 648
imp 35277 89
all 35278
imp 35279 89
spec 354 127 7074
= 128 648
imp 35282 89
all 35283
imp 35284 89
spec 29067 386 29068
mp 35259 5655 5655
intro 35287
intro 35288
mp 35261 5655 35289
intro 35290
dne 35291
mp 580 35292 19785
mp 35257 35293 22458
intro 35294
dne 35295
mp 510 35286 35296
mp 35285 35297 5655
mp 35280 35281 35298
mp 451 35276 35299
imp 2522 2357
all 35301
imp 35302 89
imp 584 35303
imp 35304 89
imp 35305 89
imp 455 35306
imp 35307 89
imp 35308 89
all 35309
imp 35310 89
spec 35309 1 5655
= 17 127
imp 2059 35313
+ 1917 127
= 35315 142
imp 35316 89
all 35317
imp 35318 89
imp 35319 89
imp 2413 35320
imp 35321 89
imp 4563 35322
imp 35323 89
imp 35314 35324
imp 35325 89
imp 2522 371
imp 584 35327
all 35328
imp 35329 89
imp 455 35330
imp 35331 89
imp 35332 89
imp 503 35333
imp 35334 89
imp 35335 35308
imp 35326 35336
= 5 142
imp 2638 35338
+ 2103 17
= 35340 282
imp 35341 89
all 35342
imp 35343 89
imp 35344 89
imp 770 35345
imp 35346 89
imp 4894 35347
imp 35348 89
imp 35339 35349
imp 35350 89
imp 2912 371
imp 503 35352
all 35353
imp 35354 89
imp 2522 35355
imp 35356 89
imp 35357 89
imp 371 35358
imp 35359 89
imp 2912 35327
all 35361
imp 35362 89
imp 455 35363
imp 35364 89
imp 35365 89
imp 2522 35366
imp 35367 89
imp 35360 35368
imp 35351 35369
all 35370
imp 4486 2466
= 23462 127
imp 35373 89
all 35374
imp 35375 89
imp 35376 89
imp 1074 35377
imp 35378 89
imp 4479 35379
imp 35380 89
imp 35372 35381
imp 35382 89
imp 2630 371
imp 503 35384
all 35385
imp 35386 89
imp 2912 35387
imp 35388 89
imp 35389 89
imp 371 35390
imp 35391 89
imp 2630 2250
all 35393
imp 35394 89
imp 503 35395
imp 35396 89
imp 35397 89
imp 2912 35398
imp 35399 89
imp 35392 35400
imp 35383 35401
all 35402
all 35403
spec 2496 127 5655
spec 35404 17 35405
spec 35371 5 35406
spec 35337 1 35407
mp 2483 35408 5655
mp 2373 35409 5655
mp 2491 35312 35410
intro 35411
mp 35311 5655 35412
intro 35413
gen 35414
mp 35271 35300 35415
intro 35416
dne 35417
mp 35269 5655 35418
intro 35419
gen 35420
mp 35264 35266 35421
intro 35422
dne 35423
mp 2500 5655 35424
intro 35425
subst 35240 0 5 17603 35243
mp 35226 35227 35427
intro 35428
mp 2500 5655 35429
intro 35430
mp 2820 35426 35431
intro 35432
dne 35433
intro 35434
gen 35435
gen 35436
intro 35437
gen 35438
mp 35214 35250 35439
mp 2504 35205 35440
intro 35441
imp 455 35327
all 35443
imp 35444 89
imp 455 35445
imp 35446 89
imp 35447 89
imp 584 35448
imp 35449 89
imp 35450 35308
imp 2522 2241
all 35452
imp 35453 89
imp 371 35454
imp 35455 89
imp 35456 89
imp 455 35457
imp 35458 89
imp 503 35327
all 35460
imp 35461 89
imp 455 35462
imp 35463 89
imp 35464 89
imp 371 35465
imp 35466 89
imp 35459 35467
all 35468
spec 2261 17 5655
spec 35469 127 35470
spec 35451 1 35471
+ 142 1917
= 2299 35473
imp 35474 89
all 35475
imp 35476 89
imp 35477 89
all 35478
imp 35479 89
+ 142 18552
+ 282 2103
= 35481 35482
imp 35483 89
all 35484
imp 35485 89
imp 35486 89
all 35487
imp 35488 89
imp 35335 35450
imp 35489 35490
+ 282 4520
+ 127 2685
= 35492 35493
imp 35494 89
all 35495
imp 35496 89
imp 35497 89
all 35498
imp 35499 89
imp 455 35352
all 35501
imp 35502 89
imp 2522 35503
imp 35504 89
imp 35505 89
imp 584 35506
imp 35507 89
imp 35508 35360
imp 35500 35509
all 35510
+ 142 18943
+ 127 5718
= 35512 35513
imp 35514 89
all 35515
imp 35516 89
imp 35517 89
all 35518
imp 35519 89
imp 584 35384
all 35521
imp 35522 89
imp 2912 35523
imp 35524 89
imp 35525 89
imp 503 35526
imp 35527 89
imp 35528 35392
imp 35520 35529
all 35530
all 35531
spec 2378 127 5655
spec 35532 5 35533
spec 35511 17 35534
spec 35491 1 35535
imp 2059 2204
= 22634 142
imp 35538 89
all 35539
imp 35540 89
imp 35541 89
imp 2423 35542
imp 35543 89
imp 4563 35544
imp 35545 89
imp 35537 35546
imp 35547 89
+ 17 18552
= 35549 35482
imp 35550 89
all 35551
imp 35552 89
imp 35553 89
all 35554
imp 35555 89
imp 35548 35556
+ 599 341
= 2277 35558
imp 35559 89
all 35560
imp 35561 89
imp 35562 89
all 35563
imp 35564 89
imp 22589 35565
all 35566
spec 2464 17 5655
spec 35567 127 35568
spec 35557 5 35569
mp 2483 35570 5655
mp 35480 35536 35571
mp 2373 35572 5655
mp 2365 35472 35573
intro 35574
intro 35575
gen 35576
gen 35577
gen 35578
gen 35579
mp 2497 35442 35580
intro 35581
imp 4701 89
all 35583
= 2190 282
imp 35585 89
imp 510 35586
imp 35587 89
imp 35588 89
all 35589
imp 35590 89
imp 328 35591
imp 35592 89
imp 997 35593
imp 35594 89
imp 35595 89
all 35596
imp 35597 89
spec 2408 17 5655
spec 35598 5 35599
+ 282 1706
= 2322 35601
imp 35602 89
all 35603
imp 35604 89
imp 35605 89
all 35606
imp 35607 89
spec 35606 1 5655
+ 5 70
+ 127 19664
= 35610 35611
spec 2456 0 5655
= 2277 1
+ 163 17
= 35615 1
* 127 0
+ 142 35617
= 1 35618
= 35618 1
= 35618 143
refl 35611
law 35622
subst 35621 19664 0 23776 35623
subst 35620 21336 127 21342 35624
subst 35619 35611 127 35625 35623
= 5 127
imp 1069 35627
+ 341 17
= 35629 142
imp 35630 89
all 35631
imp 35632 89
imp 35633 89
imp 827 35634
imp 35635 89
imp 580 35636
imp 35637 89
imp 35628 35638
imp 35639 89
imp 19796 89
imp 22619 4461
imp 35641 35642
spec 22648 1 22677
spec 35643 5 35644
mp 4701 35645 5655
mp 35640 35646 5655
subst 35616 127 35611 35626 35647
+ 1999 5
= 1 35615
= 35615 42
refl 2224
law 35652
subst 35651 70 1999 34775 35653
subst 35650 2224 35649 35654 35653
+ 5 1999
spec 17682 1999 17683
= 2277 25
refl 35610
law 35659
subst 35658 70 1999 34775 35660
subst 35614 35656 35649 35657 35661
subst 35614 35649 2224 35655 35662
subst 35614 2224 35611 35648 35663
mp 35612 35613 35664
intro 35665
mp 2458 35609 35666
intro 35667
mp 35608 5655 35668
intro 35669
gen 35670
mp 35584 35600 35671
intro 35672
dne 35673
intro 35674
gen 35675
gen 35676
gen 35677
mp 2465 35582 35678
intro 35679
imp 22619 2388
imp 22606 35681
imp 447 35682
imp 22645 2428
imp 22632 35684
imp 4563 35685
all 35686
imp 22671 21583
imp 22659 35688
imp 580 35689
all 35690
all 35691
spec 2446 127 5655
spec 35692 17 35693
spec 35687 5 35694
spec 35683 1 35695
mp 580 35696 19785
mp 2395 35697 5655
mp 2217 35698 5655
mp 2193 35699 22450
intro 35700
dne 35701
mp 2191 5655 35702
intro 35703
mp 2205 5655 5655
intro 35705
intro 35706
mp 2216 5655 35707
intro 35708
dne 35709
mp 1069 35710 5655
spec 3 1 5655
= 436 1
spec 49 5 5655
= 436 1999
subst 35715 17 0 5655 29102
subst 35713 17641 0 35714 35716
subst 22315 69 0 35717 22317
subst 22298 2 1 35712 35718
subst 22298 1 127 35711 35719
mp 2191 5655 35720
intro 35721
mp 1705 35704 35722
intro 35723
dne 35724
intro 35725
intro 35726
gen 35727
gen 35728
gen 35729
gen 35730
mp 2453 35680 35731
intro 35732
mp 580 19773 5655
= 532 142
imp 35735 89
imp 2471 35736
imp 35737 89
= 2472 282
imp 35739 89
all 35740
imp 35741 89
imp 35742 89
imp 2471 35743
imp 35744 89
imp 2413 35740
imp 35746 89
= 4750 599
imp 35748 89
imp 4749 35749
imp 35750 89
imp 2466 89
imp 17678 35752
+ 2289 1
= 35754 599
imp 35755 89
imp 4749 35756
imp 35757 89
imp 29301 2430
imp 35759 89
imp 35758 35760
imp 19832 35761
spec 19861 1 19917
spec 35762 17 35763
mp 19823 35764 5655
mp 35747 35765 5655
mp 2466 5655 5655
intro 35767
intro 35768
mp 35753 35766 35769
intro 35770
dne 35771
subst 35751 5 17 35772 5655
intro 35773
mp 2413 5655 5655
mp 35739 35775 5655
intro 35776
mp 35747 35774 35777
mp 2419 5655 35778
intro 35779
gen 35780
mp 35741 5655 35781
intro 35782
dne 35783
intro 35784
mp 35742 5655 5655
intro 35786
intro 35787
mp 35744 5655 35788
intro 35789
dne 35790
mp 35742 35785 35791
intro 35792
mp 2471 5655 5655
intro 35794
intro 35795
mp 35744 5655 35796
intro 35797
dne 35798
mp 2471 35793 35799
intro 35800
imp 1388 35338
imp 447 35745
imp 35803 89
imp 35802 35804
mp 35803 5655 5655
intro 35806
intro 35807
mp 35805 5655 35808
intro 35809
dne 35810
mp 447 35811 5655
mp 35745 35801 35812
intro 35813
mp 2385 35814 19958
intro 35815
mp 2383 35816 19966
intro 35817
mp 2388 35818 5655
mp 35738 5655 35819
intro 35820
gen 35821
mp 2390 35734 35822
intro 35823
dne 35824
intro 35825
intro 35826
intro 35827
gen 35828
gen 35829
gen 35830
gen 35831
mp 2447 35733 35832
intro 35833
imp 4601 332
imp 32200 35835
spec 15259 183 15260
spec 35836 142 35837
spec 15275 17 15276
mp 19779 35839 19428
mp 32196 35838 35840
intro 35775
intro 35842
mp 2418 5655 35843
intro 35844
dne 35845
mp 2413 35841 35846
mp 4563 25012 35847
= 142 17
imp 2159 89
imp 35849 35850
imp 35851 89
= 649 6
imp 35853 89
all 35854
imp 35855 89
* 208 142
+ 35857 127
= 35858 599
imp 35859 89
imp 35856 35860
imp 35861 89
* 208 17
+ 35863 5
= 35864 599
imp 35865 89
imp 188 35866
imp 35867 89
= 1978 127
imp 35869 89
all 35870
imp 35871 89
imp 4936 23938
imp 11051 35873
spec 229 142 5655
spec 35874 17 35875
= 752 183
imp 35877 89
all 35878
imp 35879 89
* 6 127
+ 35881 17
= 35882 606
+ 58 142
= 35884 606
imp 35885 451
imp 35883 35886
imp 35880 35887
= 649 386
imp 35889 89
all 35890
imp 35891 89
+ 1476 127
= 35893 777
+ 2985 282
= 35895 777
imp 35896 219
imp 35894 35897
imp 35892 35898
all 35899
= 1495 648
imp 35901 89
all 35902
imp 35903 89
+ 10984 142
= 35905 810
= 674 810
imp 35907 219
imp 35906 35908
imp 35904 35909
all 35910
all 35911
= 656 1524
= 659 1524
imp 35914 219
imp 35913 35915
imp 654 35916
all 35917
all 35918
all 35919
= 656 1471
= 659 1471
imp 35922 219
imp 35921 35923
imp 654 35924
all 35925
all 35926
all 35927
all 35928
spec 668 599 5655
spec 35929 1 35930
spec 35920 5 35931
spec 35912 127 35932
spec 35900 17 35933
spec 35888 142 35934
mp 188 35935 5655
mp 35865 35936 5655
mp 35859 35937 5655
mp 35872 35876 35938
= 1495 183
imp 35940 89
all 35941
imp 35942 89
* 6 282
+ 35944 142
= 35945 606
+ 58 17
= 35947 606
imp 35948 4936
imp 35946 35949
imp 35943 35950
= 4937 386
imp 35952 89
all 35953
imp 35954 89
+ 1476 282
= 35956 777
+ 2985 127
= 35958 777
imp 35959 219
imp 35957 35960
imp 35955 35961
all 35962
= 3015 648
imp 35964 89
all 35965
imp 35966 89
+ 10984 599
= 35968 810
imp 35969 35908
imp 35967 35970
all 35971
all 35972
spec 35920 127 35931
spec 35973 5 35974
spec 35963 142 35975
spec 35951 17 35976
mp 35856 35977 5655
mp 35859 35978 5655
mp 35865 35979 5655
mp 19232 35939 35980
mp 35849 5655 35981
+ 35857 5
= 35858 35983
= 15938 42
imp 35985 35849
spec 31822 5 31823
spec 35986 35857 35987
= 35945 1
= 35882 35947
subst 3613 142 17 35981 9482
refl 35864
law 35992
subst 35990 17 142 35991 35993
= 1 35882
subst 35995 35864 599 5655 35993
subst 31745 35864 35983 35994 35996
subst 35989 599 35983 35997 5655
mp 35984 35988 35998
mp 2159 35982 35999
intro 36000
intro 36001
mp 35865 5655 5655
intro 36003
intro 36004
mp 35867 5655 36005
intro 36006
dne 36007
mp 35865 36002 36008
intro 36009
mp 188 5655 5655
intro 36011
intro 36012
mp 35867 5655 36013
intro 36014
dne 36015
mp 188 36010 36016
intro 36017
+ 1223 17
= 36019 606
imp 36020 89
imp 5572 36021
imp 36022 89
subst 36023 282 208 5655 5655
mp 35868 36018 36024
intro 36025
mp 35859 5655 5655
intro 36027
intro 36028
mp 35861 5655 36029
intro 36030
dne 36031
mp 35859 36026 36032
intro 36033
mp 35856 5655 5655
intro 36035
intro 36036
mp 35861 5655 36037
intro 36038
dne 36039
mp 35856 36034 36040
intro 36041
+ 20718 142
= 36043 606
imp 36044 89
imp 5855 36045
imp 36046 89
subst 36047 282 208 5655 5655
mp 35862 36042 36048
mp 35852 5655 36049
intro 36050
gen 36051
mp 25011 35848 36052
intro 36053
dne 36054
intro 36055
intro 36056
gen 36057
gen 36058
gen 36059
gen 36060
gen 36061
gen 36062
mp 2440 35834 36063
intro 36064
= 2190 142
imp 36066 89
imp 510 36067
imp 36068 89
imp 36069 89
all 36070
imp 36071 89
imp 36072 89
all 36073
imp 36074 89
imp 332 36075
spec 2202 5 5655
spec 36076 1 36077
mp 332 36078 29149
imp 35584 89
imp 22165 89
all 36081
imp 36082 89
spec 36081 5 5655
imp 2388 22606
imp 2428 22632
all 36086
imp 21583 22659
all 36088
all 36089
spec 2399 127 5655
spec 36090 17 36091
spec 36087 5 36092
spec 36085 1 36093
mp 2194 36094 5655
mp 2395 36084 36095
intro 36096
mp 36083 5655 36097
intro 36098
gen 36099
mp 2196 5655 36100
intro 36101
dne 36102
mp 36080 5655 36103
intro 36104
gen 36105
mp 2199 36079 36106
intro 36107
dne 36108
mp 2407 5655 36109
intro 36110
+ 19736 1
= 36112 17
imp 36113 89
imp 466 36114
imp 36115 89
imp 36116 89
all 36117
imp 36118 89
imp 332 36119
imp 36120 89
imp 930 36121
imp 36122 89
spec 2405 0 5655
mp 930 5655 19734
dne 29110
intro 36126
mp 36120 36125 36127
intro 36128
mp 36123 36124 36129
intro 36130
mp 2407 5655 36131
intro 36132
mp 207 36111 36133
intro 36134
dne 36135
gen 36136
gen 36137
mp 2409 36065 36138
intro 36139
imp 201 332
imp 1294 36141
spec 15259 208 15260
spec 36142 17 36143
spec 15275 1 15276
mp 112 36145 7498
mp 323 36144 36146
mp 510 36147 22461
mp 580 31278 36148
mp 19774 36149 19218
intro 36150
dne 36151
intro 36152
mp 1070 5655 36153
spec 2389 1 5655
mp 2194 36155 5655
intro 36156
intro 36157
mp 2392 36154 36158
intro 36159
intro 36160
gen 36161
gen 36162
gen 36163
gen 36164
mp 2400 36140 36165
intro 36166
+ 127 69
+ 0 70
= 36168 36169
imp 36170 89
all 36171
imp 36172 89
imp 36173 89
all 36174
imp 36175 89
spec 2287 1 5655
spec 2286 5 36177
+ 142 69
= 36179 36169
imp 36180 89
all 36181
imp 36182 89
imp 36183 89
all 36184
imp 36185 89
+ 142 70
= 36168 36187
imp 36188 89
all 36189
imp 36190 89
imp 36191 89
all 36192
imp 36193 89
+ 142 163
+ 282 341
= 36195 36196
imp 36197 89
all 36198
imp 36199 89
imp 36200 89
all 36201
imp 36202 89
+ 282 163
+ 17 341
= 36204 36205
imp 36206 89
all 36207
imp 36208 89
imp 36209 89
all 36210
imp 36211 89
= 36195 36205
imp 36213 89
all 36214
imp 36215 89
imp 36216 89
all 36217
imp 36218 89
imp 36212 36219
imp 36203 36220
+ 282 2321
= 36222 2332
imp 36223 89
all 36224
imp 36225 89
imp 36226 89
all 36227
imp 36228 89
= 36222 2323
imp 36230 89
all 36231
imp 36232 89
imp 36233 89
all 36234
imp 36235 89
imp 2330 36236
imp 36229 36237
all 36238
spec 2319 1 5655
spec 2318 5 36240
spec 36239 17 36241
spec 36221 0 36242
+ 127 70
= 36179 36244
imp 36245 89
all 36246
imp 36247 89
imp 36248 89
all 36249
imp 36250 89
= 2277 36196
imp 36252 89
all 36253
imp 36254 89
imp 36255 89
all 36256
imp 36257 89
imp 36212 36258
spec 2342 1 5655
spec 2341 17 36260
spec 36259 5 36261
= 70 282
imp 36263 89
all 36264
imp 36265 89
+ 282 18552
+ 17 2103
= 36267 36268
imp 36269 89
all 36270
imp 36271 89
imp 36272 89
all 36273
imp 36274 89
imp 36275 36212
imp 36266 36276
= 341 599
imp 36278 89
all 36279
imp 36280 89
+ 127 4520
+ 17 2685
= 36282 36283
imp 36284 89
all 36285
imp 36286 89
imp 36287 89
all 36288
imp 36289 89
imp 36290 2330
imp 36281 36291
all 36292
spec 2352 1 5655
spec 2351 127 36294
spec 36293 17 36295
spec 36277 5 36296
mp 2362 5655 5655
intro 36298
intro 36299
mp 2364 5655 36300
intro 36301
dne 36302
mp 584 5655 5655
intro 36304
intro 36305
mp 2361 36303 36306
intro 36307
dne 36308
mp 584 36297 36309
mp 2298 36310 5655
mp 36251 36262 36311
mp 36194 36243 36312
spec 2355 1 5655
spec 2354 17 36314
mp 503 5655 5655
intro 36316
intro 36317
mp 2364 5655 36318
intro 36319
dne 36320
mp 503 36315 36321
mp 36186 36313 36322
mp 36176 36178 36323
mp 371 5655 36324
mp 584 5655 36309
imp 2522 503
imp 455 36327
all 36328
imp 36329 89
imp 36266 36330
imp 36331 89
imp 36332 89
imp 34787 36333
mp 36332 5655 5655
intro 36335
intro 36336
mp 36334 5655 36337
intro 36338
dne 36339
mp 36329 5655 5655
intro 36341
intro 36342
mp 36331 36340 36343
intro 36344
dne 36345
spec 36328 1 36346
+ 282 69
= 36348 36169
imp 36349 89
all 36350
imp 36351 89
imp 36352 89
all 36353
imp 36354 89
spec 2286 127 36177
= 36348 36187
imp 36357 89
all 36358
imp 36359 89
imp 36360 89
all 36361
imp 36362 89
+ 599 163
= 36364 36196
imp 36365 89
all 36366
imp 36367 89
imp 36368 89
all 36369
imp 36370 89
= 36364 36205
imp 36372 89
all 36373
imp 36374 89
imp 36375 89
all 36376
imp 36377 89
imp 36212 36378
imp 36371 36379
+ 606 2321
= 36381 2332
imp 36382 89
all 36383
imp 36384 89
imp 36385 89
all 36386
imp 36387 89
= 36381 2323
imp 36389 89
all 36390
imp 36391 89
imp 36392 89
all 36393
imp 36394 89
imp 2330 36395
imp 36388 36396
all 36397
spec 2318 127 36240
spec 36398 17 36399
spec 36380 0 36400
+ 282 70
= 36179 36402
imp 36403 89
all 36404
imp 36405 89
imp 36406 89
all 36407
imp 36408 89
spec 36259 127 36261
= 70 599
imp 36411 89
all 36412
imp 36413 89
= 35492 36283
imp 36415 89
all 36416
imp 36417 89
imp 36418 89
all 36419
imp 36420 89
imp 36421 36212
imp 36414 36422
= 341 606
imp 36424 89
all 36425
imp 36426 89
+ 127 18943
+ 17 5718
= 36428 36429
imp 36430 89
all 36431
imp 36432 89
imp 36433 89
all 36434
imp 36435 89
imp 36436 2330
imp 36427 36437
all 36438
spec 2351 142 36294
spec 36439 17 36440
spec 36423 127 36441
mp 455 36442 5655
+ 142 2103
= 36267 36444
imp 36445 89
all 36446
imp 36447 89
imp 36448 89
all 36449
imp 36450 89
+ 599 4520
= 36452 36283
imp 36453 89
all 36454
imp 36455 89
imp 36456 89
all 36457
imp 36458 89
+ 17 4520
+ 599 2685
= 36460 36461
imp 36462 89
all 36463
imp 36464 89
imp 36465 89
all 36466
imp 36467 89
imp 36459 36468
+ 17 18943
= 36470 35513
imp 36471 89
all 36472
imp 36473 89
imp 36474 89
all 36475
imp 36476 89
imp 36436 36477
all 36478
spec 2342 142 5655
spec 36479 127 36480
spec 36469 17 36481
mp 36451 36482 5655
mp 35489 36443 36483
mp 36409 36410 36484
mp 36363 36401 36485
mp 503 36315 5655
mp 36186 36486 36487
mp 36355 36356 36488
mp 584 36347 36489
mp 455 36490 5655
intro 36491
intro 36492
gen 36493
mp 2367 36326 36494
intro 36495
mp 2370 36325 36496
intro 36497
intro 36498
intro 36499
gen 36500
gen 36501
gen 36502
gen 36503
mp 2379 36167 36504
intro 36505
+ 0 1706
= 2322 36507
imp 36508 89
all 36509
imp 36510 89
imp 36511 89
all 36512
imp 36513 89
+ 17 35617
= 36515 2278
imp 36516 89
all 36517
imp 36518 89
spec 36512 0 5655
+ 5 19664
= 36521 36169
spec 36517 1 5655
= 36515 1
+ 0 163
= 1 36525
= 36525 1
+ 0 1999
spec 3 1999 5655
= 36525 2
refl 36169
law 36531
subst 36530 70 1999 34775 36532
subst 36527 36528 1999 36529 36533
subst 36526 36169 1999 36534 36532
subst 29152 1999 36169 36535 34775
subst 2429 70 36169 36536 29165
= 36515 25
refl 36521
law 36539
subst 36538 19664 0 23776 36540
subst 36524 21126 5 21914 36541
subst 36524 5 36169 36537 36542
mp 36522 36523 36543
intro 36544
mp 36519 36520 36545
intro 36546
mp 36514 5655 36547
intro 36548
gen 36549
mp 1738 5655 36550
intro 36551
dne 36552
intro 36553
gen 36554
gen 36555
mp 2356 36506 36556
intro 36557
+ 127 2103
= 35481 36559
imp 36560 89
all 36561
imp 36562 89
imp 36563 89
all 36564
imp 36565 89
+ 142 2685
= 35492 36567
imp 36568 89
all 36569
imp 36570 89
imp 36571 89
all 36572
imp 36573 89
+ 599 18943
+ 282 5718
= 36575 36576
imp 36577 89
all 36578
imp 36579 89
imp 36580 89
all 36581
imp 36582 89
* 606 436
+ 282 36584
= 36585 36567
imp 36586 89
all 36587
imp 36588 89
spec 36581 69 5655
* 599 69
+ 142 36591
* 599 70
+ 127 36593
= 36592 36594
spec 36587 70 5655
= 36585 1
* 21692 5
+ 142 36598
* 4492 17
+ 282 36600
= 36601 1
+ 282 21692
= 36603 1
= 35481 1
+ 127 34988
* 4492 5
+ 142 36607
= 36608 1
* 1 21610
+ 36610 127
* 606 163
+ 142 36612
= 1 36613
= 36613 1
+ 127 36610
spec 21331 36610 21332
= 36613 143
= 36612 1
* 599 1999
* 606 962
= 36621 1
* 1 21692
* 5 4492
= 36624 59
refl 36623
law 36626
subst 36625 21692 21610 21702 36627
* 27016 17
* 845 1
* 5 2685
= 36630 36631
spec 85 599 27665
spec 36632 17 36633
* 2103 17
* 4520 127
= 36636 1223
spec 21700 1 21701
refl 36635
law 36639
subst 36637 2103 27016 36638 36640
= 1 36636
* 4520 1
* 606 59
= 36643 36644
* 18943 1
* 777 59
= 36646 36647
all 36648
spec 86 599 5655
spec 36649 1 36650
spec 36645 17 36651
subst 36642 36635 36620 36652 36640
subst 36622 36635 36629 36641 36653
subst 36622 36629 36623 36634 36654
subst 36622 36623 36610 36628 36655
= 36612 2685
refl 36593
law 36658
subst 36657 70 1999 34775 36659
subst 36619 36620 36610 36656 36660
refl 36594
law 36662
subst 36618 36593 36610 36661 36663
subst 36615 36616 36611 36617 36664
subst 36614 36594 36611 36665 36663
= 36608 143
= 36607 1
* 21610 1
* 21626 5
= 36670 1
* 17 27016
* 127 845
= 36673 1
* 1999 599
spec 35135 599 35136
* 70 599
* 163 606
= 36678 21699
refl 36677
law 36680
subst 36679 70 1999 34775 36681
= 1 36678
spec 27680 599 35145
subst 36683 36677 36672 36684 36681
subst 36674 36677 36675 36682 36685
subst 36674 36675 36610 36676 36686
* 17 2103
* 127 4520
= 36689 341
refl 36688
law 36691
subst 36690 2103 27016 36638 36692
* 21626 1
* 127 2685
= 36694 36695
spec 31235 599 31236
spec 36696 1 36697
subst 36671 36688 36672 36693 36698
subst 36671 36672 36610 36687 36699
= 36607 64
refl 34988
law 36702
subst 36701 21692 21610 21702 36703
subst 36668 36669 36610 36700 36704
refl 36606
law 36706
subst 36667 34988 36610 36705 36707
subst 36609 36616 36611 36617 36708
subst 36609 36611 36594 36666 36709
+ 142 64
= 35481 36711
= 1 4492
refl 21692
law 36714
subst 36713 21692 282 5655 36715
refl 2291
law 36717
subst 36712 282 21692 36716 36718
subst 36605 36606 36594 36710 36719
subst 36604 2291 36594 36720 5655
+ 282 1999
= 36601 36722
refl 36599
law 36724
subst 36723 21692 282 5655 36725
subst 36602 2290 36594 36721 36726
* 5 21610
+ 36728 142
= 1 36601
+ 142 36728
spec 16395 36728 16396
= 36601 1978
= 36600 1
* 21610 5
* 21626 17
= 36736 1
* 17 1151
* 127 20703
= 36739 1
* 1341 599
spec 31209 599 31210
* 69 599
* 436 606
= 36744 21699
refl 36743
law 36746
subst 36745 69 1341 22304 36747
= 1 36744
spec 31231 599 31237
subst 36749 36743 36738 36750 36747
subst 36740 36743 36741 36748 36751
subst 36740 36741 36728 36742 36752
* 17 18552
* 127 4506
= 36755 341
refl 36754
law 36757
subst 36756 18552 1151 21708 36758
spec 36696 5 36697
subst 36737 36754 36738 36759 36760
subst 36737 36738 36728 36753 36761
= 36600 1999
refl 36598
law 36764
subst 36763 21692 21610 21702 36765
subst 36734 36735 36728 36762 36766
subst 36733 36598 36728 36767 36725
subst 36602 36731 36729 36732 36768
subst 36730 36599 36729 36769 36725
= 36585 1978
= 36584 1
* 599 1341
* 606 2542
= 36774 1
* 5 21692
* 17 4492
= 36777 70
refl 36776
law 36779
subst 36778 21692 21610 21702 36780
* 1151 17
* 20703 1
* 17 2685
= 36783 36784
spec 27681 599 27682
spec 36785 17 36786
* 18552 17
* 4506 127
= 36789 1223
refl 36788
law 36791
subst 36790 18552 1151 21708 36792
= 1 36789
* 4506 1
* 606 70
= 36795 36796
spec 36649 5 36650
spec 36797 17 36798
subst 36794 36788 36773 36799 36792
subst 36775 36788 36782 36793 36800
subst 36775 36782 36776 36787 36801
subst 36775 36776 36728 36781 36802
= 36584 2685
refl 36591
law 36805
subst 36804 69 1341 22304 36806
subst 36772 36773 36728 36803 36807
refl 36592
law 36809
subst 36771 36591 36728 36808 36810
subst 36597 36731 36729 36732 36811
subst 36597 36729 36599 36770 36812
subst 36597 36599 36594 36727 36813
mp 36595 36596 36814
intro 36815
mp 36589 36590 36816
intro 36817
mp 36583 5655 36818
intro 36819
gen 36820
mp 2294 5655 36821
intro 36822
dne 36823
mp 36574 5655 36824
intro 36825
gen 36826
mp 2297 5655 36827
intro 36828
dne 36829
mp 36566 5655 36830
intro 36831
gen 36832
mp 2346 5655 36833
intro 36834
dne 36835
intro 36836
intro 36837
gen 36838
gen 36839
gen 36840
gen 36841
mp 2353 36558 36842
intro 36843
spec 35487 1 5655
= 2323 2322
spec 35475 5 5655
+ 142 22134
= 1 36848
refl 2322
law 36850
subst 36849 2322 2323 5655 36851
mp 36846 36847 36852
intro 36853
mp 35477 36845 36854
intro 36855
mp 35489 5655 36856
intro 36857
gen 36858
mp 2326 5655 36859
intro 36860
dne 36861
mp 35480 5655 36862
intro 36863
gen 36864
mp 2329 5655 36865
intro 36866
dne 36867
intro 36868
gen 36869
gen 36870
gen 36871
mp 2343 36844 36872
intro 36873
= 36267 36559
imp 36875 89
all 36876
imp 36877 89
imp 36878 89
all 36879
imp 36880 89
= 36452 36567
imp 36882 89
all 36883
imp 36884 89
imp 36885 89
all 36886
imp 36887 89
+ 606 18943
= 36889 36576
imp 36890 89
all 36891
imp 36892 89
imp 36893 89
all 36894
imp 36895 89
+ 777 22024
+ 599 5823
= 36897 36898
imp 36899 89
all 36900
imp 36901 89
imp 36902 89
all 36903
imp 36904 89
* 777 148
+ 606 36906
= 36907 36576
imp 36908 89
all 36909
imp 36910 89
spec 36903 150 5655
* 606 150
+ 599 36913
+ 142 21713
= 36914 36915
spec 36909 25 5655
= 36907 1
+ 599 4492
+ 36919 4520
* 777 142
+ 606 36921
+ 36922 18930
= 36923 1
+ 282 4506
+ 36925 4520
+ 599 18566
+ 36927 18930
= 36928 1
+ 35492 4506
+ 599 18930
+ 36931 18566
= 36932 1
+ 36567 4506
+ 282 18943
+ 36935 18566
= 36936 1
+ 20703 142
+ 21699 36938
* 777 150
+ 282 36940
= 1 36941
= 36941 1
+ 21699 20703
+ 142 36944
+ 998 20730
+ 282 36946
= 36947 1
+ 142 20703
+ 21699 36949
+ 282 20730
+ 998 36951
+ 998 1
= 36952 36953
spec 16395 20703 16396
refl 36950
law 36956
subst 36954 36949 36938 36955 36957
+ 282 36953
+ 998 1978
= 36959 36960
spec 16407 21699 16408
spec 36961 20703 36962
subst 36948 36950 36939 36958 36963
= 36941 1978
= 36940 1
* 606 42
* 777 8059
= 36968 1
+ 2685 4506
+ 18943 18566
= 36971 1
+ 21699 4506
+ 998 18566
= 36974 36953
= 5718 27133
spec 66 606 5655
spec 36976 17 36977
refl 36973
law 36979
subst 36975 4506 20703 36978 36980
+ 1 18566
= 36971 36982
spec 36976 1 36977
refl 36970
law 36985
subst 36983 2685 21699 36984 36986
subst 36972 36973 36944 36981 36987
* 810 8
+ 22024 5823
= 36989 36990
all 36991
spec 74 606 5655
spec 36992 1 36993
spec 21718 17 36994
subst 36969 36970 36944 36988 36995
= 36940 5718
refl 21713
law 36998
subst 36997 25 42 16608 36999
subst 36966 36967 36944 36996 37000
refl 36915
law 37002
subst 36965 21713 36944 37001 37003
subst 36943 36945 36939 36964 37004
subst 36942 36915 36939 37005 37003
+ 21699 142
+ 37007 20703
+ 998 282
+ 37009 20730
= 37010 1
+ 37009 1
= 37012 36960
* 17 810
+ 37014 5
+ 37015 1
+ 37014 8
= 37016 37017
all 37018
spec 23 21699 5655
spec 37019 142 37020
spec 37013 20703 37021
subst 37011 36950 36939 36958 37022
+ 37007 4506
+ 37009 18566
= 37025 37012
refl 37024
law 37027
subst 37026 4506 20703 36978 37028
= 36936 36982
= 36935 1
+ 142 21699
spec 16395 21699 16396
= 36935 1978
refl 36567
law 37035
subst 37034 2685 21699 36984 37036
subst 37031 37032 37007 37033 37037
refl 36934
law 37039
subst 37030 36567 37007 37038 37040
subst 36937 37024 37008 37029 37041
subst 36937 37008 36939 37023 37042
subst 36937 36939 36915 37006 37043
= 36932 36982
refl 36930
law 37046
subst 37045 35492 36567 5655 37047
subst 36933 36934 36915 37044 37048
+ 20703 282
+ 845 37050
= 1 36932
+ 845 282
+ 37053 20703
* 17 777
+ 37055 599
+ 37056 20730
= 37057 1
+ 282 20703
+ 845 37059
+ 599 20730
+ 37055 37061
+ 37055 1
= 37062 37063
spec 24492 20703 24493
refl 37060
law 37066
subst 37064 37059 37050 37065 37067
+ 37056 1
+ 37055 2053
= 37069 37070
+ 20885 5
+ 37072 1
+ 20885 8
= 37073 37074
all 37075
spec 23 845 5655
spec 37076 282 37077
spec 37071 20703 37078
subst 37058 37060 37051 37068 37079
+ 37053 4506
+ 37056 18566
= 37082 37069
refl 37081
law 37084
subst 37083 4506 20703 36978 37085
= 36931 1
+ 282 845
spec 24492 845 24493
= 36931 2053
spec 36976 5 36977
refl 35492
law 37092
subst 37090 4520 845 37091 37093
subst 37087 37088 37053 37089 37094
subst 37045 35492 37053 37095 37047
subst 36933 37081 37054 37086 37096
subst 36933 37054 37051 37080 37097
subst 37052 36930 37051 37098 37047
+ 37050 845
+ 20730 599
+ 37101 37055
= 37102 1
+ 20703 37053
+ 20730 37063
+ 20730 1
+ 37055 37106
= 37105 37107
+ 20768 8
+ 20768 1
+ 5 37110
= 37109 37111
all 37112
spec 34 20703 5655
spec 37113 845 37114
spec 37108 282 37115
+ 20703 37088
+ 599 37055
+ 20730 37118
= 37119 37106
refl 37117
law 37121
subst 37120 37088 37053 37089 37122
+ 37101 1
+ 20730 2053
= 37124 37125
+ 20768 5
+ 37127 1
= 37128 37109
all 37129
spec 23 20703 5655
spec 37130 282 37131
spec 37126 845 37132
subst 37103 37117 37104 37123 37133
subst 37103 37104 37051 37116 37134
+ 37050 4520
+ 37101 18930
= 37137 37124
refl 37136
law 37139
subst 37138 4520 845 37091 37140
+ 1 18930
= 36928 37142
= 36927 1
= 36927 2053
refl 36925
law 37146
subst 37145 4506 20703 36978 37147
subst 37144 37059 37050 37065 37148
refl 36926
law 37150
subst 37143 36925 37050 37149 37151
subst 36929 37136 37100 37141 37152
subst 36929 37100 37051 37135 37153
subst 36929 37051 36930 37099 37154
subst 36929 36930 36915 37049 37155
= 36923 37142
refl 36920
law 37158
subst 37157 36919 36925 5655 37159
subst 36924 36926 36915 37156 37160
+ 21626 599
+ 845 37162
= 1 36923
+ 37162 845
+ 21850 606
+ 37166 37055
= 37167 1
+ 845 599
+ 21626 37169
+ 21850 37063
+ 37055 21852
= 37171 37172
* 282 810
+ 37174 8
+ 37174 1
+ 5 37176
= 37175 37177
all 37178
spec 34 21626 5655
spec 37179 845 37180
spec 37173 599 37181
+ 599 845
+ 21626 37183
+ 606 37055
+ 21850 37185
= 37186 21852
spec 15088 845 15089
refl 37184
law 37189
subst 37187 37183 37169 37188 37190
+ 37166 1
+ 21850 2640
= 37192 37193
+ 37174 5
+ 37195 1
= 37196 37175
all 37197
spec 23 21626 5655
spec 37198 599 37199
spec 37194 845 37200
subst 37168 37184 37170 37191 37201
subst 37168 37170 37163 37182 37202
+ 37162 4520
+ 37166 18930
= 37205 37192
refl 37204
law 37207
subst 37206 4520 845 37091 37208
= 36922 1
+ 599 21626
spec 15088 21626 15089
= 36922 2640
spec 36976 127 36977
refl 36919
law 37215
subst 37213 4492 21626 37214 37216
subst 37210 37211 37162 37212 37217
subst 37157 36919 37162 37218 37159
subst 36924 37204 37165 37209 37219
subst 36924 37165 37163 37203 37220
subst 37164 36920 37163 37221 37159
+ 845 21626
+ 599 37223
+ 37055 21850
+ 606 37225
= 37226 1
+ 845 37211
+ 606 21850
+ 37055 37229
= 37230 37063
refl 37228
law 37232
subst 37231 37211 37162 37212 37233
+ 606 37063
+ 37055 2640
= 37235 37236
spec 21643 845 21644
spec 37237 21626 37238
subst 37227 37228 37163 37234 37239
= 36907 2640
= 36906 1
* 606 8059
* 777 15703
= 37244 1
+ 4520 4492
+ 18930 36921
= 37247 1
+ 845 4492
+ 37055 36921
= 37250 37063
refl 37249
law 37252
subst 37251 4492 21626 37214 37253
+ 1 36921
= 37247 37255
refl 37246
law 37257
subst 37256 4520 845 37091 37258
subst 37248 37249 37223 37254 37259
* 777 25
+ 18930 5718
= 37261 37262
spec 36992 5 36993
spec 37263 127 37264
subst 37245 37246 37223 37260 37265
= 36906 5718
spec 21331 5 21332
refl 36913
law 37269
subst 37267 150 8059 37268 37270
subst 37242 37243 37223 37266 37271
refl 36914
law 37273
subst 37241 36913 37223 37272 37274
subst 36918 37224 37163 37240 37275
subst 36918 37163 36920 37222 37276
subst 36918 36920 36915 37161 37277
mp 36916 36917 37278
intro 37279
mp 36911 36912 37280
intro 37281
mp 36905 5655 37282
intro 37283
gen 37284
mp 36570 5655 37285
intro 37286
dne 37287
mp 36896 5655 37288
intro 37289
gen 37290
mp 36573 5655 37291
intro 37292
dne 37293
mp 36888 5655 37294
intro 37295
gen 37296
mp 2294 5655 37297
intro 37298
dne 37299
mp 36881 5655 37300
intro 37301
gen 37302
mp 2297 5655 37303
intro 37304
dne 37305
intro 37306
intro 37307
gen 37308
gen 37309
gen 37310
gen 37311
mp 2320 36874 37312
intro 37313
+ 127 161
= 1706 37315
imp 37316 89
all 37317
imp 37318 89
= 1706 161
imp 37320 89
all 37321
imp 37322 89
= 1917 16432
imp 37324 89
all 37325
imp 37326 89
= 1917 142
imp 37328 89
all 37329
imp 37330 89
imp 37327 37331
imp 1921 37332
= 2103 18
imp 37334 89
all 37335
imp 37336 89
imp 37337 30354
imp 2146 37338
all 37339
spec 2275 127 5655
spec 37340 17 37341
spec 37333 163 37342
= 163 163
spec 37321 5 5655
refl 163
law 37346
mp 37344 37345 37347
intro 37348
mp 37323 37343 37349
= 341 2277
spec 37317 1 5655
= 2321 1
= 1 37315
refl 2277
law 37355
subst 37354 2277 2278 5655 37356
+ 0 2321
= 1 37358
= 37358 1
+ 0 1223
spec 3 1223 5655
= 37358 2
refl 2278
law 37364
subst 37363 341 1223 34232 37365
subst 37360 37361 1223 37362 37366
subst 37359 2278 1223 37367 37365
subst 37353 1223 2278 37368 34232
subst 37353 2278 2277 37357 37369
mp 37351 37352 37370
intro 37371
mp 37319 37350 37372
mp 2347 5655 37373
intro 37374
gen 37375
mp 2281 5655 37376
intro 37377
dne 37378
mp 345 5655 37379
intro 37380
gen 37381
mp 2284 5655 37382
intro 37383
dne 37384
intro 37385
gen 37386
gen 37387
mp 2288 37314 37388
intro 37389
= 341 8069
imp 37391 89
all 37392
imp 37393 89
= 1706 17
imp 37395 89
all 37396
imp 37397 89
= 1706 18
imp 37399 89
all 37400
imp 37401 89
imp 37402 1710
imp 37398 37403
spec 29095 1 29096
spec 37404 5 37405
mp 1401 37406 5655
subst 1710 8 13 24514 5655
mp 37394 37407 37408
intro 37409
intro 37410
gen 37411
gen 37412
gen 37413
mp 2276 37390 37414
intro 37415
= 1706 2739
imp 37417 89
all 37418
= 1917 127
imp 37420 89
all 37421
imp 37422 89
+ 8022 1
= 37424 142
imp 37425 89
all 37426
imp 37427 89
spec 102 142 5655
subst 2146 0 17 19218 37429
intro 37430
= 128 0
imp 37432 89
all 37433
imp 37434 89
spec 2178 17 5655
+ 16276 1
+ 0 142
= 37437 37438
imp 37439 89
all 37440
imp 37441 89
+ 0 5
= 16433 37443
imp 37444 89
all 37445
imp 37446 89
= 143 0
imp 37448 89
all 37449
imp 37450 89
imp 37447 37451
= 16418 18
imp 37453 89
all 37454
imp 37455 89
imp 37456 20522
all 37457
spec 181 17 5655
spec 37458 0 37459
spec 37452 127 37460
= 37424 37438
imp 37462 89
all 37463
imp 37464 89
= 37437 8022
imp 37466 89
all 37467
imp 37468 89
= 16415 4480
imp 37470 89
all 37471
imp 37472 89
+ 4480 1
= 37474 5
imp 37475 89
all 37476
imp 37477 89
= 16415 5
imp 37479 89
all 37480
imp 37481 89
imp 37478 37482
imp 37473 37483
+ 0 127
+ 13690 1
= 37486 17
imp 37487 89
all 37488
imp 37489 89
= 37486 5
imp 37491 89
all 37492
imp 37493 89
imp 123 37494
imp 37490 37495
all 37496
spec 140 8071 5655
spec 37497 2739 37498
spec 37484 37485 37499
= 8071 2739
= 16276 1
imp 37502 37482
spec 125 8071 5655
spec 37503 2739 37504
spec 21331 17 21332
refl 2739
law 37507
subst 33186 2739 8071 37506 37508
mp 37501 37505 37509
mp 37469 37500 37510
= 143 37438
imp 37512 89
all 37513
imp 37514 89
= 37474 282
imp 37516 89
all 37517
imp 37518 89
imp 7662 37478
imp 37519 37520
+ 3147 1
= 37522 17
imp 37523 89
all 37524
imp 37525 89
= 37522 5
imp 37527 89
all 37528
imp 37529 89
imp 123 37530
imp 37526 37531
all 37532
spec 140 2739 5655
spec 37533 127 37534
spec 37521 37485 37535
mp 37428 37536 5655
= 127 37485
spec 20499 37485 20500
= 1 37438
spec 3 127 5655
refl 37485
law 37542
subst 37540 37485 127 37541 37543
mp 37538 37539 37544
mp 37515 37537 37545
mp 37465 37511 37546
mp 37442 37461 37547
mp 37435 37436 37548
mp 1069 37431 37549
intro 37550
= 35754 142
imp 37552 89
all 37553
imp 37554 89
= 37424 2289
imp 37556 89
all 37557
imp 37558 89
= 37474 21692
imp 37560 89
all 37561
imp 37562 89
= 22143 5
imp 37564 89
all 37565
imp 37566 89
imp 37567 37478
imp 37563 37568
spec 37533 1706 37534
spec 37569 127 37570
= 2739 1706
= 8022 1
imp 37573 37478
spec 125 2739 5655
spec 37574 1706 37575
= 1 2289
refl 1706
law 37578
subst 37577 1706 2739 5655 37579
mp 37572 37576 37580
mp 37559 37571 37581
= 22135 142
imp 37583 89
all 37584
imp 37585 89
= 35754 22134
imp 37587 89
all 37588
imp 37589 89
= 22143 34108
imp 37591 89
all 37592
imp 37593 89
+ 34108 1
= 37595 5
imp 37596 89
all 37597
imp 37598 89
imp 37599 37567
imp 37594 37600
= 4493 17
imp 37602 89
all 37603
imp 37604 89
= 4493 5
imp 37606 89
all 37607
imp 37608 89
imp 123 37609
imp 37605 37610
all 37611
spec 140 1706 5655
spec 37612 2321 37613
spec 37601 127 37614
= 2053 599
imp 37616 89
all 37617
imp 37618 89
= 22143 18552
imp 37620 89
all 37621
imp 37622 89
imp 123 37623
imp 37619 37624
= 4507 4520
imp 37626 89
all 37627
imp 37628 89
imp 123 37629
imp 15152 37630
all 37631
= 4762 127
imp 37633 89
all 37634
imp 37635 89
= 18931 163
imp 37637 89
all 37638
imp 37639 89
imp 123 37640
imp 37636 37641
all 37642
all 37643
spec 172 142 5655
spec 37644 142 37645
spec 37632 1 37646
spec 37625 5 37647
spec 107 142 5655
mp 19054 37648 37649
mp 219 37650 21091
mp 37590 37615 37651
= 2321 127
= 22134 1
imp 37654 37599
spec 125 2321 5655
spec 37655 127 37656
mp 37653 37657 5655
mp 37586 37652 37658
mp 37555 37582 37659
mp 37428 37551 37660
mp 37423 5655 37661
intro 37662
= 2103 142
imp 37664 89
all 37665
imp 37666 89
spec 37665 1 5655
= 35473 8022
+ 1 18552
= 37670 15938
= 18552 142
imp 37671 37672
= 21897 13
= 4506 5
imp 37674 37675
all 37676
spec 46 1917 5655
spec 37677 127 37678
spec 37673 142 37679
= 36267 1
+ 22134 1917
+ 34108 18552
= 37683 1
* 282 25
* 599 150
= 37686 1
= 37686 2103
refl 37685
law 37689
subst 37688 25 5 5655 37690
subst 37687 2289 8022 5655 37691
= 1 37686
* 599 128
+ 34108 2103
= 37694 37695
* 606 8
+ 4520 2685
= 37697 37698
all 37699
spec 74 282 5655
spec 37700 17 37701
spec 37696 1 37702
subst 37693 37685 37682 37703 37690
subst 37684 37685 8022 37692 37704
= 36267 37670
= 1 34108
refl 22134
law 37708
subst 37707 22134 142 5655 37709
refl 35473
law 37711
subst 37706 142 22134 37710 37712
subst 37681 37682 8022 37705 37713
mp 37669 37680 37714
mp 37420 37668 37715
intro 37716
mp 37667 5655 37717
intro 37718
gen 37719
mp 122 5655 37720
intro 37721
dne 37722
mp 37423 5655 37723
intro 37724
mp 215 37663 37725
intro 37726
dne 37727
mp 37423 5655 37728
intro 37729
gen 37730
mp 37419 5655 37731
intro 37732
dne 37733
mp 37398 5655 37734
intro 37735
gen 37736
mp 344 5655 37737
intro 37738
dne 37739
intro 37740
intro 37741
gen 37742
gen 37743
gen 37744
mp 2271 37416 37745
intro 37746
mp 2246 5655 5655
intro 37748
intro 37749
mp 2248 5655 37750
intro 37751
dne 37752
mp 371 5655 5655
intro 37754
intro 37755
mp 2245 37753 37756
intro 37757
dne 37758
mp 371 5655 37759
mp 2248 5655 36318
intro 37761
dne 37762
mp 503 5655 37763
imp 584 503
imp 455 37765
all 37766
imp 37767 89
imp 29192 37768
imp 37769 89
imp 37770 89
imp 34787 37771
mp 37770 5655 5655
intro 37773
intro 37774
mp 37772 5655 37775
intro 37776
dne 37777
mp 37767 5655 5655
intro 37779
intro 37780
mp 37769 37778 37781
intro 37782
dne 37783
spec 37766 1 37784
mp 584 37785 5655
mp 503 37786 5655
intro 37787
intro 37788
gen 37789
mp 2252 37764 37790
intro 37791
mp 2255 37760 37792
intro 37793
intro 37794
gen 37795
gen 37796
gen 37797
mp 2262 37747 37798
intro 37799
imp 22577 89
imp 22619 89
all 37802
imp 37803 89
spec 37802 1 5655
imp 2388 22619
imp 2428 22645
all 37807
imp 21583 22671
all 37809
all 37810
spec 2221 127 5655
spec 37811 17 37812
spec 37808 5 37813
spec 37806 1 37814
mp 2194 37815 5655
mp 2217 37805 37816
intro 37817
mp 37804 5655 37818
intro 37819
gen 37820
mp 2196 5655 37821
intro 37822
dne 37823
mp 37801 5655 37824
intro 37825
gen 37826
mp 2199 36079 37827
intro 37828
dne 37829
mp 2238 5655 37830
intro 37831
= 5 5
imp 206 37833
+ 59 17
= 37835 17
imp 37836 89
all 37837
imp 37838 89
imp 37839 89
imp 201 37840
imp 37841 89
imp 332 37842
imp 37843 89
imp 37834 37844
imp 37845 89
spec 2236 5 5655
intro 7496
mp 37834 5655 37848
mp 37843 37849 36127
intro 37850
mp 37846 37847 37851
intro 37852
mp 2238 5655 37853
intro 37854
mp 207 37832 37855
intro 37856
dne 37857
gen 37858
gen 37859
mp 2240 37800 37860
intro 37861
mp 2205 5655 36153
mp 510 5655 22461
spec 2208 5 5655
mp 2191 37865 22453
intro 37866
mp 2210 37864 37867
intro 37868
intro 37869
mp 2214 37863 37870
intro 37871
intro 37872
gen 37873
gen 37874
gen 37875
gen 37876
mp 2222 37862 37877
intro 37878
spec 425 1 5655
mp 332 37880 5655
imp 4697 89
all 37882
imp 37883 89
imp 35591 89
all 37885
imp 37886 89
subst 1381 5 208 5655 7496
+ 2985 5
= 37889 142
imp 37890 89
all 37891
imp 37892 89
imp 37893 89
imp 13182 37894
imp 37895 89
imp 37896 89
all 37897
spec 403 1 5655
spec 402 17 37899
+ 10984 1
= 37901 282
imp 37902 89
imp 35280 37903
imp 37904 89
imp 37905 89
all 37906
imp 37907 89
imp 37908 89
all 37909
imp 37910 89
= 7 650
imp 37912 89
all 37913
imp 37914 89
+ 655 1
= 37916 599
imp 37917 89
imp 37915 37918
imp 37919 89
imp 37920 89
all 37921
imp 37922 89
imp 37923 89
all 37924
imp 37925 89
spec 37924 1 5655
imp 673 37891
imp 37928 89
spec 37906 5 5655
mp 673 5655 5655
mp 37890 37931 5655
intro 37932
mp 37929 37930 37933
intro 37934
mp 37908 37927 37935
intro 37936
mp 37926 5655 37937
intro 37938
gen 37939
mp 37892 5655 37940
intro 37941
dne 37942
intro 37943
mp 37893 5655 5655
intro 37945
intro 37946
mp 37895 5655 37947
intro 37948
dne 37949
mp 37893 37944 37950
intro 37951
mp 13182 5655 5655
intro 37953
intro 37954
mp 37895 5655 37955
intro 37956
dne 37957
mp 13182 37952 37958
intro 37959
mp 37896 37960 5655
mp 37911 5655 37961
intro 37962
gen 37963
mp 37898 37900 37964
intro 37965
dne 37966
subst 37887 208 5 37888 37967
mp 37884 5655 37968
intro 37969
gen 37970
mp 211 37881 37971
intro 37972
dne 37973
intro 37974
gen 37975
gen 37976
mp 2203 37879 37977
intro 37978
mp 102 5655 35092
spec 92 1 5655
mp 92 5655 37981
gen 29405
mp 2182 37982 37983
intro 37984
mp 2185 37980 37985
intro 37986
gen 37987
mp 2189 37979 37988
intro 37989
spec 228 0 21128
mp 1340 37991 5655
mp 112 37992 7498
intro 37993
gen 37994
mp 2179 37990 37995
intro 37996
imp 2717 2679
imp 37998 89
imp 37999 89
all 38000
imp 38001 89
imp 38002 2693
imp 38003 89
imp 38004 89
imp 2843 38005
imp 38006 89
imp 38007 89
imp 2702 38008
imp 38009 89
imp 4236 2845
imp 38011 89
imp 38012 89
all 38013
imp 38014 89
imp 38015 2853
imp 38016 89
imp 38017 89
imp 7370 38018
imp 38019 89
imp 38020 89
imp 4222 38021
imp 38022 89
= 17 142
imp 38023 38024
imp 38010 38025
imp 26599 29301
imp 33347 38027
all 38028
all 38029
spec 30459 5 30483
spec 38030 1 38031
spec 29331 127 38032
spec 38026 17 38033
mp 2158 38034 5655
mp 2119 38035 5655
mp 35627 5655 38036
intro 38037
gen 38038
mp 2169 5655 38039
intro 38040
dne 38041
intro 38042
gen 38043
intro 38044
gen 38045
gen 38046
gen 38047
gen 38048
mp 2177 37997 38049
intro 38050
imp 2057 89
imp 4576 8058
imp 7662 38053
spec 229 127 5655
spec 38054 5 38055
imp 2090 2522
all 38057
imp 38058 1963
imp 1963 38058
imp 38060 89
imp 38059 38061
imp 2135 2136
all 38063
imp 2717 2844
all 38065
imp 4236 2912
all 38067
imp 38068 35872
imp 35872 38068
imp 38070 89
imp 38069 38071
imp 38072 89
imp 2727 38073
imp 38066 38074
imp 2639 38075
imp 2626 38076
imp 4837 8380
all 38078
imp 27725 2630
all 38080
imp 38081 4867
imp 4867 38081
imp 38083 89
imp 38082 38084
imp 38085 89
imp 5723 38086
imp 38079 38087
imp 8387 38088
imp 4771 38089
all 38090
imp 5817 1698
all 38092
imp 18821 584
all 38094
= 2640 17
imp 38096 89
all 38097
imp 38098 89
imp 38095 38099
imp 38099 38095
imp 38101 89
imp 38100 38102
imp 38103 89
imp 5828 38104
imp 38093 38105
imp 1705 38106
imp 5131 38107
all 38108
all 38109
imp 5983 1698
all 38111
imp 5301 584
all 38113
imp 38114 1963
imp 1963 38114
imp 38116 89
imp 38115 38117
imp 38118 89
imp 5207 38119
imp 38112 38120
imp 1705 38121
imp 5201 38122
all 38123
all 38124
all 38125
spec 1976 282 5655
spec 38126 127 38127
spec 38110 142 38128
spec 38091 5 38129
spec 38077 1 38130
imp 21238 89
imp 38132 4898
spec 646 282 5655
spec 38133 51 38134
mp 38052 38135 5655
mp 2101 38131 38136
mp 2102 38137 5655
imp 2861 38066
imp 26540 38079
all 38140
imp 5839 38093
all 38142
all 38143
spec 2034 282 5655
spec 38144 142 38145
spec 38141 5 38146
spec 38139 1 38147
mp 2158 38148 5655
mp 38064 38138 38149
imp 2861 2852
imp 26540 26531
all 38152
imp 5839 5830
all 38154
all 38155
spec 2039 282 5655
spec 38156 142 38157
spec 38153 5 38158
spec 38151 1 38159
mp 2158 38160 5655
mp 2101 38161 38136
mp 2102 38162 5655
mp 2147 38150 38163
mp 38059 5655 5655
intro 38165
intro 38166
mp 38062 38164 38167
intro 38168
dne 38169
imp 38023 38068
imp 4837 2630
all 38172
imp 26540 38173
all 38174
imp 5817 584
all 38176
imp 5839 38177
all 38178
all 38179
spec 2046 282 5655
spec 38180 142 38181
spec 38175 127 38182
spec 38171 17 38183
mp 2119 38184 5655
mp 38058 38170 38185
mp 1963 38056 38186
imp 2135 2522
all 38188
imp 38189 17666
imp 17666 38189
imp 38191 89
imp 38190 38192
imp 2090 2091
all 38194
imp 4236 2844
all 38196
imp 2717 2912
all 38198
imp 38199 19232
imp 19232 38199
imp 38201 89
imp 38200 38202
imp 38203 89
imp 2727 38204
imp 38197 38205
imp 2639 38206
imp 2626 38207
imp 7565 2630
all 38209
imp 38210 1963
imp 1963 38210
imp 38212 89
imp 38211 38213
imp 38214 89
imp 5723 38215
imp 38079 38216
imp 8387 38217
imp 4771 38218
all 38219
imp 22860 584
all 38221
imp 38222 20522
imp 20522 38222
imp 38224 89
imp 38223 38225
imp 38226 89
imp 5828 38227
imp 38093 38228
imp 1705 38229
imp 5131 38230
all 38231
all 38232
spec 38126 5 38127
spec 38233 142 38234
spec 38220 127 38235
spec 38208 17 38236
mp 2101 38237 38136
mp 2102 38238 5655
imp 38023 38197
spec 38141 127 38146
spec 38240 17 38241
mp 2119 38242 5655
mp 38195 38239 38243
imp 38023 2852
spec 38153 127 38158
spec 38245 17 38246
mp 2119 38247 5655
mp 2101 38248 38136
mp 2102 38249 5655
mp 2108 38244 38250
mp 38190 5655 5655
intro 38252
intro 38253
mp 38193 38251 38254
intro 38255
dne 38256
imp 2861 38199
spec 38175 5 38182
spec 38258 1 38259
mp 2158 38260 5655
mp 38189 38257 38261
mp 17666 38187 38262
mp 2159 5655 38263
intro 38264
imp 2135 1430
imp 38266 89
imp 38267 89
all 38268
imp 38269 89
imp 1436 2147
imp 2101 38271
imp 38272 89
imp 38270 38273
imp 38274 89
imp 38275 89
imp 1428 38276
imp 38277 89
imp 38278 89
imp 2120 38279
imp 38280 89
imp 7519 1069
imp 7541 996
all 38283
spec 1450 282 5655
spec 38284 5 38285
spec 38282 1 38286
= 1999 5
imp 38288 89
imp 2717 38289
imp 38290 89
imp 38291 89
all 38292
imp 38293 89
imp 207 2690
imp 2626 38295
imp 38296 89
imp 38294 38297
imp 38298 89
imp 38299 89
imp 19484 38300
imp 38301 89
imp 38302 89
imp 2702 38303
imp 38304 89
subst 38305 142 0 5655 5655
mp 38281 38287 38306
subst 1381 5 0 38307 7496
imp 35086 89
imp 2090 38309
imp 38310 89
imp 38311 89
all 38312
imp 38313 89
imp 1436 2108
imp 2101 38315
imp 38316 89
imp 38314 38317
imp 38318 89
imp 38319 89
imp 19124 38320
imp 38321 89
imp 38322 89
imp 2058 38323
imp 38324 89
imp 928 2059
imp 4236 1430
imp 38327 89
imp 38328 89
all 38329
imp 38330 89
imp 38331 7511
imp 38332 89
imp 38333 89
imp 38326 38334
imp 38335 89
imp 38336 89
imp 4222 38337
imp 38338 89
imp 38339 2059
spec 38284 127 38285
spec 38340 17 38341
= 3968 5
imp 38343 89
imp 4236 38344
imp 38345 89
imp 38346 89
all 38347
imp 38348 89
imp 207 27407
imp 2626 38350
imp 38351 89
imp 38349 38352
imp 38353 89
imp 38354 89
imp 19170 38355
imp 38356 89
imp 38357 89
imp 4222 38358
imp 38359 89
subst 38360 142 0 5655 5655
mp 38325 38342 38361
subst 8058 0 5 38308 38362
mp 2159 5655 38363
intro 38364
mp 2102 38265 38365
intro 38366
dne 38367
mp 2159 5655 38368
intro 38369
imp 2861 2702
imp 26540 4823
all 38372
imp 5839 5787
all 38374
all 38375
spec 2051 282 5655
spec 38376 142 38377
spec 38373 5 38378
spec 38371 1 38379
mp 2158 38380 5655
mp 2057 38381 5655
subst 1381 5 0 38382 7496
imp 38023 4222
spec 38373 127 38378
spec 38384 17 38385
mp 2119 38386 5655
mp 2057 38387 5655
subst 8058 0 5 38383 38388
mp 2159 5655 38389
intro 38390
mp 38052 38370 38391
intro 38392
dne 38393
intro 38394
intro 38395
gen 38396
gen 38397
gen 38398
gen 38399
gen 38400
gen 38401
mp 2167 38051 38402
intro 38403
mp 1067 5655 5655
intro 38405
mp 1713 5655 5655
intro 38407
intro 38408
mp 1715 5655 38409
intro 38410
dne 38411
mp 1713 38406 38412
intro 38413
mp 1704 5655 5655
intro 38415
intro 38416
mp 1715 5655 38417
intro 38418
dne 38419
mp 1704 38414 38420
intro 38421
mp 1716 5655 5655
intro 38423
intro 38424
mp 1718 5655 38425
intro 38426
dne 38427
mp 1716 38422 38428
intro 38429
mp 1718 5655 19988
intro 38431
dne 38432
mp 1070 38430 38433
intro 38434
mp 1719 5655 5655
intro 38436
intro 38437
mp 1721 5655 38438
intro 38439
dne 38440
mp 1719 38435 38441
intro 38442
mp 1068 5655 5655
intro 38444
intro 38445
mp 1721 5655 38446
intro 38447
dne 38448
mp 1068 38443 38449
intro 38450
mp 1722 38451 5655
intro 38452
intro 38453
gen 38454
gen 38455
gen 38456
gen 38457
mp 2052 38404 38458
intro 38459
spec 582 5 5655
imp 1998 2000
imp 2119 38462
imp 4236 2679
imp 38464 89
imp 38465 89
all 38466
imp 38467 89
imp 38468 2693
imp 38469 89
imp 38470 89
imp 7370 38471
imp 38472 89
imp 38473 89
imp 4222 38474
imp 38475 89
imp 2090 2136
imp 38476 38477
all 38478
imp 2879 2844
imp 27015 38480
all 38481
all 38482
imp 7123 2001
imp 38484 89
imp 38485 89
all 38486
imp 38487 89
= 5823 17
imp 38489 89
all 38490
imp 38491 89
imp 38492 89
imp 1397 38493
imp 5131 38494
imp 38495 89
imp 38488 38496
imp 38497 89
imp 38498 89
imp 1984 38499
imp 38500 89
imp 38501 89
imp 7108 38502
imp 38503 89
imp 4837 1698
imp 38504 38505
all 38506
all 38507
all 38508
spec 2028 142 5655
spec 38509 127 38510
spec 38483 17 38511
spec 38479 5 38512
spec 38463 1 38513
mp 2022 38514 5655
mp 1120 38515 5655
mp 1698 38461 38516
intro 38517
intro 38518
gen 38519
intro 38520
gen 38521
gen 38522
gen 38523
gen 38524
mp 2047 38460 38525
intro 38526
mp 1063 5655 5655
mp 1705 38528 5655
intro 38529
mp 1713 38530 38412
intro 38531
mp 1704 38532 38420
intro 38533
mp 1716 38534 38428
intro 38535
mp 1070 38536 38433
intro 38537
mp 1719 38538 38441
intro 38539
mp 1068 38540 38449
intro 38541
mp 1722 38542 5655
intro 38543
intro 38544
intro 38545
gen 38546
gen 38547
gen 38548
gen 38549
mp 2040 38527 38550
intro 38551
intro 38516
gen 38553
intro 38554
gen 38555
gen 38556
gen 38557
gen 38558
mp 2035 38552 38559
intro 38560
= 1341 142
imp 1987 1851
imp 38563 89
imp 38564 89
imp 262 38565
imp 38566 89
imp 38567 89
all 38568
imp 38569 89
imp 38570 89
all 38571
imp 38572 89
imp 2079 3302
imp 38574 89
imp 38575 89
imp 262 38576
imp 38577 89
imp 38578 89
all 38579
imp 38580 89
imp 38581 89
all 38582
imp 38583 89
imp 2090 119
imp 38584 38585
imp 4225 1548
imp 38587 89
imp 38588 89
imp 262 38589
imp 38590 89
imp 38591 89
all 38592
imp 38593 89
imp 38594 89
all 38595
imp 38596 89
imp 4236 119
imp 38597 38598
all 38599
imp 4826 1757
imp 38601 89
imp 38602 89
imp 262 38603
imp 38604 89
imp 38605 89
all 38606
imp 38607 89
imp 38608 89
all 38609
imp 38610 89
imp 4837 119
imp 38611 38612
all 38613
all 38614
spec 1773 282 5655
spec 38615 127 38616
spec 38600 1 38617
spec 38586 5 38618
mp 1998 38619 5655
mp 38573 38620 5655
subst 2091 1 5 38621 5655
intro 38622
mp 2000 5655 5655
intro 38624
intro 38625
mp 2002 5655 38626
intro 38627
dne 38628
mp 2000 38623 38629
intro 38630
mp 2002 5655 20315
intro 38632
dne 38633
mp 1998 38631 38634
intro 38635
mp 2003 38636 5655
mp 38562 5655 38637
intro 38638
gen 38639
mp 2005 5655 38640
intro 38641
dne 38642
intro 38643
mp 2013 5655 5655
intro 38645
intro 38646
mp 2015 5655 38647
intro 38648
dne 38649
mp 2013 38644 38650
intro 38651
mp 2006 5655 5655
intro 38653
intro 38654
mp 2015 5655 38655
intro 38656
dne 38657
mp 2006 38652 38658
intro 38659
mp 2016 5655 5655
intro 38661
intro 38662
mp 2018 5655 38663
intro 38664
dne 38665
mp 2016 38660 38666
intro 38667
mp 1984 5655 5655
intro 38669
intro 38670
mp 2018 5655 38671
intro 38672
dne 38673
mp 1984 38668 38674
intro 38675
mp 2019 5655 5655
intro 38677
intro 38678
mp 2021 5655 38679
intro 38680
dne 38681
mp 2019 38676 38682
intro 38683
mp 1983 5655 5655
intro 38685
intro 38686
mp 2021 5655 38687
intro 38688
dne 38689
mp 1983 38684 38690
intro 38691
mp 2022 38692 5655
intro 38693
intro 38694
gen 38695
gen 38696
gen 38697
gen 38698
gen 38699
mp 2029 38561 38700
intro 38701
imp 1914 89
all 38703
spec 5654 5 5656
imp 3635 89
all 38706
imp 6336 89
all 38708
imp 38709 89
spec 922 282 5655
spec 38710 142 38711
= 36783 282
imp 38713 89
all 38714
imp 38715 89
= 36783 2542
imp 38717 89
all 38718
imp 38719 89
* 20730 1
= 38721 163
imp 38722 89
all 38723
imp 38724 89
imp 38725 5722
imp 1705 38726
* 161 1
= 38728 2321
imp 38729 89
all 38730
imp 38731 89
imp 38732 1739
imp 1397 38733
all 38734
spec 1879 5 5655
spec 38735 599 38736
spec 38727 17 38737
subst 35085 1341 142 5655 35090
subst 23938 1341 0 35088 38739
mp 2059 5655 38740
intro 38741
mp 2820 38738 38742
= 38721 5
imp 38744 89
all 38745
imp 38746 89
subst 38747 142 1341 38739 5655
mp 38720 38743 38748
mp 29288 5655 38749
intro 38750
= 36783 5
imp 38752 89
all 38753
imp 38754 89
= 38721 17
imp 38756 89
all 38757
imp 38758 89
imp 1739 38747
imp 38759 38760
* 20768 1
= 38762 17
imp 38763 89
all 38764
imp 38765 89
= 38762 5
imp 38767 89
all 38768
imp 38769 89
imp 1739 38770
imp 38766 38771
all 38772
spec 1743 1151 5655
spec 38773 1 38774
spec 38761 142 38775
imp 20726 2076
all 38777
all 38778
= 20770 20735
imp 38780 89
all 38781
imp 38782 89
+ 20740 20768
= 17 38784
imp 38785 89
all 38786
imp 38787 89
imp 38788 89
imp 38783 38789
imp 38790 89
imp 38791 89
imp 38779 38792
imp 38793 89
imp 38794 89
imp 262 38795
imp 38796 89
imp 38797 89
all 38798
imp 38799 89
imp 38800 89
all 38801
imp 38802 89
= 649 599
imp 38804 89
all 38805
imp 38806 89
imp 20764 2663
all 38808
all 38809
* 282 1524
s 38811
+ 38812 1
= 38813 20773
imp 38814 89
all 38815
imp 38816 89
+ 20778 38811
= 17 38818
imp 38819 89
all 38820
imp 38821 89
imp 38822 89
imp 38817 38823
imp 38824 89
imp 38825 89
imp 38810 38826
imp 38827 89
imp 38828 89
imp 262 38829
imp 38830 89
imp 38831 89
all 38832
imp 38833 89
imp 38834 89
all 38835
imp 38836 89
imp 29449 38747
imp 38837 38838
imp 28280 38839
= 4937 777
imp 38841 89
all 38842
imp 38843 89
imp 3671 4787
all 38845
all 38846
imp 38847 20818
imp 38848 89
imp 38849 89
imp 262 38850
imp 38851 89
imp 38852 89
all 38853
imp 38854 89
imp 38855 89
all 38856
imp 38857 89
imp 5097 4787
all 38859
all 38860
imp 38861 5116
imp 38862 89
imp 38863 89
imp 262 38864
imp 38865 89
imp 38866 89
all 38867
imp 38868 89
imp 38869 89
all 38870
imp 38871 89
imp 38872 1739
imp 38858 38873
imp 38844 38874
all 38875
imp 20842 5803
all 38877
all 38878
imp 38879 20862
imp 38880 89
imp 38881 89
imp 262 38882
imp 38883 89
imp 38884 89
all 38885
imp 38886 89
imp 38887 89
all 38888
imp 38889 89
imp 5817 1739
imp 38890 38891
imp 20838 38892
all 38893
all 38894
imp 6540 1851
imp 38896 89
imp 38897 89
imp 262 38898
imp 38899 89
imp 38900 89
all 38901
imp 38902 89
imp 38903 89
all 38904
imp 38905 89
imp 5983 1739
imp 38906 38907
imp 147 38908
all 38909
all 38910
all 38911
spec 1869 599 5655
spec 38912 386 38913
spec 38895 282 38914
spec 38876 1151 38915
spec 38840 1 38916
= 2053 142
imp 38918 89
all 38919
imp 38920 89
imp 38921 89
spec 38133 127 38134
mp 38922 38923 5655
mp 38807 38917 38924
imp 4354 1851
imp 38926 89
imp 38927 89
imp 262 38928
imp 38929 89
imp 38930 89
all 38931
imp 38932 89
imp 38933 89
all 38934
imp 38935 89
= 20918 20773
imp 38937 89
all 38938
imp 38939 89
+ 20778 20916
= 17 38941
imp 38942 89
all 38943
imp 38944 89
imp 38945 89
imp 38940 38946
imp 38947 89
imp 38948 89
imp 38810 38949
imp 38950 89
imp 38951 89
imp 262 38952
imp 38953 89
imp 38954 89
all 38955
imp 38956 89
imp 38957 89
all 38958
imp 38959 89
imp 2677 38960
imp 880 4787
all 38962
all 38963
* 127 1471
s 38965
+ 38966 1
= 38967 889
imp 38968 89
all 38969
imp 38970 89
+ 894 38965
= 17 38972
imp 38973 89
all 38974
imp 38975 89
imp 38976 89
imp 38971 38977
imp 38978 89
imp 38979 89
imp 38964 38980
imp 38981 89
imp 38982 89
imp 262 38983
imp 38984 89
imp 38985 89
all 38986
imp 38987 89
imp 38988 89
all 38989
imp 38990 89
imp 5343 38991
all 38992
spec 917 599 5655
spec 38993 127 38994
spec 38961 5 38995
mp 38936 38996 5655
mp 38803 38925 38997
mp 3635 38998 5655
mp 38755 38776 38999
imp 29449 2522
spec 39001 1 5655
mp 3635 39002 5655
mp 455 39000 39003
mp 38716 38751 39004
intro 39005
imp 2677 2091
spec 39007 5 5655
mp 38936 39008 5655
mp 38562 39006 39009
mp 89 5655 39010
intro 39011
gen 39012
mp 38707 38712 39013
intro 39014
dne 39015
mp 89 5655 39016
intro 39017
gen 39018
mp 38704 38705 39019
intro 39020
dne 39021
intro 39022
dne 39023
intro 39024
mp 1964 5655 39025
imp 4365 89
all 39027
spec 38710 17 38711
imp 1739 1710
imp 37398 39030
all 39031
spec 1743 5 5655
spec 39032 1 39033
spec 1741 142 39034
= 2640 282
imp 39036 89
all 39037
imp 39038 89
imp 21011 1512
imp 39040 89
imp 39041 89
imp 262 39042
imp 39043 89
imp 39044 89
all 39045
imp 39046 89
imp 39047 89
all 39048
imp 39049 89
imp 2677 1401
imp 39050 39051
imp 39039 39052
= 4762 599
imp 39054 89
all 39055
imp 39056 89
imp 38861 5423
imp 39058 89
imp 39059 89
imp 262 39060
imp 39061 89
imp 39062 89
all 39063
imp 39064 89
imp 39065 89
all 39066
imp 39067 89
imp 18146 1739
imp 39068 39069
imp 39057 39070
all 39071
imp 3201 5803
all 39073
all 39074
imp 39075 3221
imp 39076 89
imp 39077 89
imp 262 39078
imp 39079 89
imp 39080 89
all 39081
imp 39082 89
imp 39083 89
all 39084
imp 39085 89
imp 39086 38891
imp 14103 39087
all 39088
all 39089
spec 38912 282 38913
spec 39090 127 39091
spec 39072 5 39092
spec 39053 1 39093
mp 38921 39094 5655
mp 21004 39095 5655
mp 4365 39096 5655
mp 1739 39035 39097
spec 453 17 5655
spec 39007 1 5655
mp 4365 39100 5655
mp 2000 39099 39101
intro 39102
mp 455 39098 39103
mp 36266 5655 39104
intro 39105
gen 39106
mp 39028 39029 39107
intro 39108
dne 39109
intro 39110
gen 39111
intro 39112
mp 1965 39026 39113
intro 39114
intro 39115
intro 39116
intro 39117
intro 39118
gen 39119
gen 39120
gen 39121
gen 39122
gen 39123
mp 1977 38702 39124
intro 39125
spec 343 1 5655
= 142 208
imp 39128 89
all 39129
spec 213 127 5655
mp 1397 39131 5655
= 163 17
* 163 208
= 39134 235
* 161 208
* 127 208
= 39136 39137
= 161 127
imp 39138 39139
* 1797 208
= 39141 236
= 1797 5
imp 39142 39143
all 39144
spec 244 163 5655
spec 39145 17 39146
spec 39140 1 39147
= 38728 341
* 161 282
= 39150 1
* 2742 17
= 39152 1
= 1917 20718
spec 66 142 5655
spec 39154 17 39155
subst 39153 161 2537 39156 5655
= 1 39152
* 34917 17
= 39159 1
* 142 2532
= 39161 1
* 962 142
spec 34253 142 34254
= 39150 20718
refl 35139
law 39166
subst 39165 163 962 31245 39167
= 1 39150
* 142 70
= 38728 39170
spec 34240 5 34241
spec 39171 142 39172
subst 39169 35139 35130 39173 39167
subst 39162 35139 39163 39168 39174
subst 39162 39163 34195 39164 39175
* 142 22134
= 39177 1706
spec 39154 5 39155
refl 35150
law 39180
subst 39178 2321 1028 39179 39181
* 34917 1
* 142 1917
= 39183 39184
spec 34240 142 34241
spec 39185 5 39186
subst 39160 35150 35130 39182 39187
subst 39160 35130 34195 39176 39188
= 39152 1999
spec 39154 127 39155
refl 35115
law 39192
subst 39190 2414 26703 39191 39193
subst 39153 35127 34195 39189 39194
subst 39158 35115 34195 39195 39193
subst 39151 39163 34195 39164 39168
subst 39151 34195 35115 39196 39197
subst 39151 35115 2537 39157 39198
subst 39149 142 208 5655 39199
mp 39135 39148 39200
mp 39133 5655 39201
intro 39202
gen 39203
mp 39130 39132 39204
intro 39205
dne 39206
mp 1736 39127 39207
intro 39208
mp 345 5655 39209
intro 39210
gen 39211
mp 1874 5655 39212
intro 39213
dne 39214
intro 39215
intro 39216
gen 39217
gen 39218
gen 39219
mp 1880 39126 39220
intro 39221
spec 38710 1 38711
imp 2079 10931
imp 39224 89
imp 39225 89
imp 262 39226
imp 39227 89
imp 39228 89
all 39229
imp 39230 89
imp 39231 89
all 39232
imp 39233 89
= 34110 1932
imp 39235 89
all 39236
imp 39237 89
+ 1937 34108
= 17 39239
imp 39240 89
all 39241
imp 39242 89
imp 39243 89
imp 39238 39244
imp 39245 89
imp 39246 89
imp 2079 39247
imp 39248 89
imp 39249 89
imp 262 39250
imp 39251 89
imp 39252 89
all 39253
imp 39254 89
imp 39255 89
all 39256
imp 39257 89
* 606 142
s 39259
+ 39260 1
= 39261 1534
imp 39262 89
all 39263
imp 39264 89
+ 1539 39259
= 17 39266
imp 39267 89
all 39268
imp 39269 89
imp 39270 89
imp 39265 39271
imp 39272 89
imp 39273 89
imp 4225 39274
imp 39275 89
imp 39276 89
imp 262 39277
imp 39278 89
imp 39279 89
all 39280
imp 39281 89
imp 39282 89
all 39283
imp 39284 89
imp 4236 37353
imp 39285 39286
imp 18783 21024
imp 39288 89
imp 39289 89
imp 262 39290
imp 39291 89
imp 39292 89
all 39293
imp 39294 89
imp 39295 89
all 39296
imp 39297 89
imp 27725 119
imp 39298 39299
all 39300
imp 5806 1757
imp 39302 89
imp 39303 89
imp 262 39304
imp 39305 89
imp 39306 89
all 39307
imp 39308 89
imp 39309 89
all 39310
imp 39311 89
imp 5817 119
imp 39312 39313
all 39314
all 39315
spec 1773 599 5655
spec 39316 142 39317
spec 39301 341 39318
spec 39287 17 39319
imp 598 2663
all 39321
all 39322
= 39261 10985
imp 39324 89
all 39325
imp 39326 89
+ 10990 39259
= 17 39328
imp 39329 89
all 39330
imp 39331 89
imp 39332 89
imp 39327 39333
imp 39334 89
imp 39335 89
imp 39323 39336
imp 39337 89
imp 39338 89
imp 262 39339
imp 39340 89
imp 39341 89
all 39342
imp 39343 89
imp 39344 89
all 39345
imp 39346 89
= 184 10966
imp 39348 89
all 39349
imp 39350 89
imp 39351 2663
all 39352
all 39353
s 4492
+ 39355 1
+ 810 282
s 39357
* 39358 5
s 39359
= 39356 39360
imp 39361 89
all 39362
imp 39363 89
* 1 39360
+ 39365 4492
= 17 39366
imp 39367 89
all 39368
imp 39369 89
imp 39370 89
imp 39364 39371
imp 39372 89
imp 39373 89
imp 39354 39374
imp 39375 89
imp 39376 89
imp 262 39377
imp 39378 89
imp 39379 89
all 39380
imp 39381 89
imp 39382 89
all 39383
imp 39384 89
imp 2879 39385
imp 27587 4787
all 39387
all 39388
= 18568 27594
imp 39390 89
all 39391
imp 39392 89
+ 27599 18566
= 17 39394
imp 39395 89
all 39396
imp 39397 89
imp 39398 89
imp 39393 39399
imp 39400 89
imp 39401 89
imp 39389 39402
imp 39403 89
imp 39404 89
imp 262 39405
imp 39406 89
imp 39407 89
all 39408
imp 39409 89
imp 39410 89
all 39411
imp 39412 89
imp 5343 39413
all 39414
= 4937 1534
imp 39416 89
all 39417
imp 39418 89
+ 1539 599
= 17 39420
imp 39421 89
all 39422
imp 39423 89
imp 39424 89
imp 39419 39425
imp 39426 89
imp 39427 89
imp 3624 39428
imp 39429 89
imp 39430 89
imp 262 39431
imp 39432 89
imp 39433 89
all 39434
imp 39435 89
imp 39436 89
all 39437
imp 39438 89
imp 18743 5803
all 39440
all 39441
imp 39442 34152
imp 39443 89
imp 39444 89
imp 262 39445
imp 39446 89
imp 39447 89
all 39448
imp 39449 89
imp 39450 89
all 39451
imp 39452 89
imp 6596 39453
all 39454
all 39455
imp 29449 39456
spec 27642 282 27643
spec 39457 127 39458
mp 39439 39459 5655
spec 39415 5 39460
spec 39386 1 39461
mp 5502 39462 5655
subst 39347 562 142 5655 39463
mp 39258 39320 39464
mp 39234 39465 5655
= 341 341
= 1706 2321
imp 39468 89
spec 39469 1 5655
mp 39467 39470 35042
intro 39471
subst 1921 341 17 39466 39472
mp 2347 5655 39473
intro 39474
gen 39475
mp 5653 39223 39476
intro 39477
dne 39478
mp 345 5655 39479
intro 39480
gen 39481
mp 146 5655 39482
intro 39483
dne 39484
intro 39485
intro 39486
intro 39487
gen 39488
gen 39489
gen 39490
gen 39491
gen 39492
mp 1870 39222 39493
intro 39494
imp 880 1090
all 39496
all 39497
imp 39498 1197
imp 39499 89
imp 39500 89
imp 262 39501
imp 39502 89
imp 39503 89
all 39504
imp 39505 89
imp 39506 89
all 39507
imp 39508 89
+ 777 876
= 184 39510
imp 39511 89
all 39512
imp 39513 89
imp 39514 1090
all 39515
all 39516
+ 599 648
s 39518
* 39519 5
s 39520
= 1799 39521
imp 39522 89
all 39523
imp 39524 89
* 1 39521
+ 39526 1797
= 17 39527
imp 39528 89
all 39529
imp 39530 89
imp 39531 89
imp 39525 39532
imp 39533 89
imp 39534 89
imp 39517 39535
imp 39536 89
imp 39537 89
imp 262 39538
imp 39539 89
imp 39540 89
all 39541
imp 39542 89
imp 39543 89
all 39544
imp 39545 89
imp 39509 39546
all 39547
imp 1830 39548
all 39549
imp 29380 950
imp 39551 89
imp 39552 89
imp 262 39553
imp 39554 89
imp 39555 89
all 39556
imp 39557 89
imp 39558 89
all 39559
imp 39560 89
= 184 15096
imp 39562 89
all 39563
imp 39564 89
imp 39565 1013
all 39566
all 39567
* 21362 5
s 39569
= 27518 39570
imp 39571 89
all 39572
imp 39573 89
* 1 39570
+ 39575 2414
= 17 39576
imp 39577 89
all 39578
imp 39579 89
imp 39580 89
imp 39574 39581
imp 39582 89
imp 39583 89
imp 39568 39584
imp 39585 89
imp 39586 89
imp 262 39587
imp 39588 89
imp 39589 89
all 39590
imp 39591 89
imp 39592 89
all 39593
imp 39594 89
imp 39561 39595
all 39596
ind 1830
+ 777 0
= 184 39599
imp 39600 89
all 39601
imp 39602 89
imp 39603 1090
all 39604
all 39605
* 15095 5
s 39607
= 752 39608
imp 39609 89
all 39610
imp 39611 89
* 1 39608
+ 39613 127
= 17 39614
imp 39615 89
all 39616
imp 39617 89
imp 39618 89
imp 39612 39619
imp 39620 89
imp 39621 89
imp 39606 39622
imp 39623 89
imp 39624 89
imp 262 39625
imp 39626 89
imp 39627 89
all 39628
imp 39629 89
imp 39630 89
all 39631
imp 39632 89
= 1 69
imp 20066 1181
spec 1183 127 5655
spec 39635 1 39636
mp 39561 39637 5655
subst 1373 1 51 39638 7299
spec 53 5 5655
subst 35228 51 1 39639 39640
refl 59
law 39642
subst 39634 59 5 39641 39643
imp 598 1090
all 39645
all 39646
= 1495 10985
imp 39648 89
all 39649
imp 39650 89
+ 10990 282
= 17 39652
imp 39653 89
all 39654
imp 39655 89
imp 39656 89
imp 39651 39657
imp 39658 89
imp 39659 89
imp 39647 39660
imp 39661 89
imp 39662 89
imp 262 39663
imp 39664 89
imp 39665 89
all 39666
imp 39667 89
imp 39668 89
all 39669
imp 39670 89
= 1 21336
refl 21910
law 39673
subst 39672 21910 17 21959 39674
subst 39671 17 21910 39675 5655
subst 39633 5 59 39644 39676
intro 39677
gen 39678
mp 39597 39598 39679
= 5 20718
imp 39681 89
imp 1914 39682
imp 39683 89
imp 39684 89
all 39685
imp 31946 1900
all 39687
all 39688
imp 39689 31989
imp 39690 89
imp 39691 89
imp 262 39692
imp 39693 89
imp 39694 89
all 39695
imp 39696 89
imp 39697 89
all 39698
imp 39699 89
= 5 27016
imp 39701 89
imp 4365 39702
imp 39703 89
imp 39704 89
all 39705
imp 39706 89
imp 39700 39707
imp 880 2076
all 39709
all 39710
imp 39711 1197
imp 39712 89
imp 39713 89
imp 262 39714
imp 39715 89
imp 39716 89
all 39717
imp 39718 89
imp 39719 89
all 39720
imp 39721 89
= 5 21699
imp 39723 89
imp 2879 39724
imp 39725 89
imp 39726 89
all 39727
imp 39728 89
imp 39722 39729
all 39730
spec 1233 142 5655
spec 39731 5 39732
spec 39708 1 39733
mp 39509 39734 5655
+ 810 1930
= 184 39736
imp 39737 89
all 39738
imp 39739 89
imp 39740 1900
all 39741
all 39742
s 4899
+ 39744 1
+ 606 650
s 39746
* 39747 5
s 39748
= 39745 39749
imp 39750 89
all 39751
imp 39752 89
* 1 39749
+ 39754 4899
= 17 39755
imp 39756 89
all 39757
imp 39758 89
imp 39759 89
imp 39753 39760
imp 39761 89
imp 39762 89
imp 39743 39763
imp 39764 89
imp 39765 89
imp 262 39766
imp 39767 89
imp 39768 89
all 39769
imp 39770 89
imp 39771 89
all 39772
imp 39773 89
+ 1524 1532
= 184 39775
imp 39776 89
all 39777
imp 39778 89
imp 39779 2076
all 39780
all 39781
s 39510
* 39783 5
s 39784
= 752 39785
imp 39786 89
all 39787
imp 39788 89
* 1 39785
+ 39790 127
= 17 39791
imp 39792 89
all 39793
imp 39794 89
imp 39795 89
imp 39789 39796
imp 39797 89
imp 39798 89
imp 39782 39799
imp 39800 89
imp 39801 89
imp 262 39802
imp 39803 89
imp 39804 89
all 39805
imp 39806 89
imp 39807 89
all 39808
imp 39809 89
* 341 282
* 2321 599
= 39812 1
* 127 20718
* 142 1151
= 39815 1706
subst 1381 5 20718 5655 7496
refl 39814
law 39818
subst 39816 20718 5 39817 39819
* 1 884
= 1 39815
= 39815 1
* 1223 282
spec 34226 282 34227
= 39812 27016
refl 39811
law 39827
subst 39826 341 1223 34232 39828
= 1 39812
spec 31234 282 34242
subst 39830 39811 39814 39831 39828
subst 39823 39811 39824 39829 39832
subst 39823 39824 39821 39825 39833
subst 39822 39814 39821 39834 39819
subst 39813 39824 39821 39825 39829
subst 39813 39821 39814 39835 39836
subst 39813 39814 163 39820 39837
imp 598 2076
all 39839
all 39840
* 39259 810
s 39842
+ 39843 1
= 39844 10985
imp 39845 89
all 39846
imp 39847 89
+ 10990 39842
= 17 39849
imp 39850 89
all 39851
imp 39852 89
imp 39853 89
imp 39848 39854
imp 39855 89
imp 39856 89
imp 39841 39857
imp 39858 89
imp 39859 89
imp 262 39860
imp 39861 89
imp 39862 89
all 39863
imp 39864 89
imp 39865 89
all 39866
imp 39867 89
+ 142 183
= 22488 1
+ 51 15703
+ 282 386
= 1 39872
= 39872 1
+ 142 21764
+ 282 21295
= 39876 1
+ 51 148
+ 51 1469
= 39879 319
refl 39878
law 39881
subst 39880 148 15703 29433 39882
spec 16403 17 16409
subst 39877 39878 39871 39883 39884
= 39872 1978
refl 39869
law 39887
subst 39886 183 21764 21969 39888
subst 39874 39875 39871 39885 39889
subst 39873 39869 39871 39890 39888
+ 15703 51
+ 15845 51
= 39893 1
+ 17 16556
spec 16351 142 16352
+ 17 16559
+ 127 16561
= 39898 128
refl 39897
law 39900
subst 39899 16559 16556 16564 39901
spec 16491 51 16492
subst 39894 39897 39895 39902 39903
subst 39894 39895 39871 39896 39904
s 15703
= 1 39893
+ 15703 0
s 39908
+ 15845 0
s 39910
= 39911 208
add0 15703
law 39913
refl 39909
law 39915
subst 39912 39908 15703 39914 39916
addS 15703 0
law 39918
subst 39894 39909 39906 39917 39919
refl 39892
law 39921
subst 39907 39892 39906 39920 39922
= 22488 208
refl 4439
law 39925
subst 39924 148 15703 29433 39926
subst 39870 39906 39892 39923 39927
subst 39870 39892 39871 39905 39928
subst 39870 39871 39869 39891 39929
imp 3975 1900
all 39931
all 39932
= 34110 3982
imp 39934 89
all 39935
imp 39936 89
+ 3987 34108
= 17 39938
imp 39939 89
all 39940
imp 39941 89
imp 39942 89
imp 39937 39943
imp 39944 89
imp 39945 89
imp 39933 39946
imp 39947 89
imp 39948 89
imp 262 39949
imp 39950 89
imp 39951 89
all 39952
imp 39953 89
imp 39954 89
all 39955
imp 39956 89
imp 27363 2076
all 39958
all 39959
imp 39960 27383
imp 39961 89
imp 39962 89
imp 262 39963
imp 39964 89
imp 39965 89
all 39966
imp 39967 89
imp 39968 89
all 39969
imp 39970 89
s 27359
= 184 39972
imp 39973 89
all 39974
imp 39975 89
imp 39976 2076
all 39977
all 39978
s 27367
* 39980 5
s 39981
= 20887 39982
imp 39983 89
all 39984
imp 39985 89
* 1 39982
+ 39987 20885
= 17 39988
imp 39989 89
all 39990
imp 39991 89
imp 39992 89
imp 39986 39993
imp 39994 89
imp 39995 89
imp 39979 39996
imp 39997 89
imp 39998 89
imp 262 39999
imp 40000 89
imp 40001 89
all 40002
imp 40003 89
imp 40004 89
all 40005
imp 40006 89
imp 39971 40007
spec 20944 148 20945
spec 40008 341 40009
= 39356 27369
imp 40011 89
all 40012
imp 40013 89
+ 27374 4492
= 17 40015
imp 40016 89
all 40017
imp 40018 89
imp 40019 89
imp 40014 40020
imp 40021 89
imp 40022 89
imp 39960 40023
imp 40024 89
imp 40025 89
imp 262 40026
imp 40027 89
imp 40028 89
all 40029
imp 40030 89
imp 40031 89
all 40032
imp 40033 89
imp 4365 40034
spec 40035 1 5655
mp 1914 40036 5655
mp 39957 40010 40037
subst 39868 4439 39869 39930 40038
subst 39810 39811 163 39838 40039
intro 40040
mp 39681 5655 5655
intro 40042
intro 40043
mp 39683 5655 40044
intro 40045
dne 40046
mp 39681 40041 40047
intro 40048
mp 1914 5655 5655
intro 40050
intro 40051
mp 39683 5655 40052
intro 40053
dne 40054
mp 1914 40049 40055
intro 40056
mp 39684 40057 5655
mp 39774 5655 40058
intro 40059
gen 40060
mp 39686 39735 40061
intro 40062
dne 40063
intro 40064
gen 40065
intro 40066
gen 40067
mp 39550 39680 40068
intro 40069
gen 40070
gen 40071
gen 40072
mp 1835 39495 40073
intro 40074
imp 31946 1013
all 40076
all 40077
imp 40078 31965
imp 40079 89
imp 40080 89
imp 262 40081
imp 40082 89
imp 40083 89
all 40084
imp 40085 89
imp 40086 89
all 40087
imp 40088 89
imp 40078 31989
imp 40090 89
imp 40091 89
imp 262 40092
imp 40093 89
imp 40094 89
all 40095
imp 40096 89
imp 40097 89
all 40098
imp 40099 89
imp 40100 119
imp 40089 40101
all 40102
all 40103
imp 1772 40104
all 40105
imp 937 17429
imp 40107 89
imp 40108 89
imp 262 40109
imp 40110 89
imp 40111 89
all 40112
imp 40113 89
imp 40114 89
all 40115
imp 40116 89
imp 961 119
imp 40117 40118
all 40119
all 40120
ind 1772
imp 39561 1181
spec 1183 17 5655
spec 40123 1 40124
mp 961 40125 5655
subst 1373 1 51 40126 7299
spec 40123 5 40124
mp 40117 40128 5655
subst 2429 51 1 40127 40129
intro 40130
intro 40131
gen 40132
gen 40133
mp 40121 40122 40134
= 17 3968
imp 40136 89
imp 3375 40137
imp 40138 89
imp 40139 89
all 40140
imp 20726 1090
all 40142
all 40143
imp 40144 23650
imp 40145 89
imp 40146 89
imp 262 40147
imp 40148 89
imp 40149 89
all 40150
imp 40151 89
imp 40152 89
all 40153
imp 40154 89
imp 1957 39682
imp 40156 89
imp 40157 89
all 40158
imp 40159 89
imp 40155 40160
imp 880 1900
all 40162
all 40163
imp 40164 1197
imp 40165 89
imp 40166 89
imp 262 40167
imp 40168 89
imp 40169 89
all 40170
imp 40171 89
imp 40172 89
all 40173
imp 40174 89
imp 2135 39702
imp 40176 89
imp 40177 89
all 40178
imp 40179 89
imp 40175 40180
all 40181
spec 1233 127 5655
spec 40182 17 40183
spec 40161 5 40184
mp 40089 40185 5655
= 17 20718
imp 40187 89
imp 1957 40188
imp 40189 89
imp 40190 89
all 40191
imp 40144 32055
imp 40193 89
imp 40194 89
imp 262 40195
imp 40196 89
imp 40197 89
all 40198
imp 40199 89
imp 40200 89
all 40201
imp 40202 89
imp 20764 1900
all 40204
all 40205
imp 40206 32082
imp 40207 89
imp 40208 89
imp 262 40209
imp 40210 89
imp 40211 89
all 40212
imp 40213 89
imp 40214 89
all 40215
imp 40216 89
imp 3635 39702
imp 40218 89
imp 40219 89
all 40220
imp 40221 89
imp 40217 40222
spec 39731 127 39732
spec 40223 5 40224
mp 40203 40225 5655
= 21610 1
mp 40187 5655 5655
intro 40228
intro 40229
mp 40189 5655 40230
intro 40231
dne 40232
subst 2204 17 20718 40233 19217
= 21610 27016
imp 1929 3302
imp 40236 89
imp 40237 89
imp 262 40238
imp 40239 89
imp 40240 89
all 40241
imp 40242 89
imp 40243 89
all 40244
imp 40245 89
imp 3624 3275
imp 40247 89
imp 40248 89
imp 262 40249
imp 40250 89
imp 40251 89
all 40252
imp 40253 89
imp 40254 89
all 40255
imp 40256 89
imp 3635 2429
imp 40257 40258
imp 29449 119
imp 21035 40260
all 40261
spec 40262 5 5655
spec 40259 1 40263
= 127 283
imp 40265 89
imp 40246 40266
mp 40246 5655 5655
intro 40268
intro 40269
mp 40267 5655 40270
intro 40271
dne 40272
mp 40246 40264 40273
mp 1957 5655 5655
intro 40275
intro 40276
mp 40189 5655 40277
intro 40278
dne 40279
mp 1957 40274 40280
subst 40235 5 1 40281 27478
subst 40227 20718 17 40234 40282
mp 40265 5655 5655
intro 40284
intro 40285
mp 40267 5655 40286
intro 40287
dne 40288
subst 8058 283 17 40283 40289
mp 19817 5655 40290
intro 40291
gen 40292
mp 40192 40226 40293
intro 40294
dne 40295
mp 37 5655 40296
intro 40297
gen 40298
mp 40141 40186 40299
intro 40300
dne 40301
intro 40302
intro 40303
gen 40304
gen 40305
intro 40306
gen 40307
mp 40106 40135 40308
gen 40309
mp 1774 40075 40310
intro 40311
= 31233 17
spec 37421 59 5655
* 282 69
= 40315 1
* 22134 5
= 40317 1
= 40317 64
refl 31232
law 40320
subst 40319 2321 127 5655 40321
subst 40318 341 17 5655 40322
= 1 40317
* 282 70
= 34982 40325
* 18552 1
* 599 59
= 40327 40328
all 40329
spec 86 142 5655
spec 40330 5 40331
spec 40326 1 40332
subst 40324 31232 31233 40333 40321
subst 40316 31232 17 40323 40334
mp 40313 40314 40335
intro 40336
mp 37423 5655 40337
intro 40338
gen 40339
mp 344 5655 40340
intro 40341
dne 40342
mp 37398 5655 40343
intro 40344
gen 40345
mp 344 5655 40346
intro 40347
dne 40348
intro 40349
intro 40350
gen 40351
gen 40352
gen 40353
mp 1744 40312 40354
intro 40355
imp 961 1699
imp 40357 89
imp 40358 89
all 40359
imp 40360 89
imp 1705 3768
imp 934 40362
imp 40363 89
imp 40361 40364
imp 40365 89
imp 40366 89
imp 29241 40367
imp 40368 89
imp 40369 89
imp 929 40370
imp 40371 89
imp 40372 89
all 40373
imp 40374 89
imp 1379 40375
imp 1380 928
imp 40377 89
imp 40376 40378
imp 40379 89
spec 1731 0 5655
mp 1379 5655 5655
intro 40382
dne 40383
intro 40384
mp 40376 5655 40385
mp 40377 40386 19734
intro 40387
mp 40380 40381 40388
intro 40389
mp 1733 5655 40390
intro 40391
imp 1416 89
all 40393
spec 1729 1 5655
spec 1728 5 40395
imp 3498 89
all 40397
imp 40398 89
spec 40397 1 5655
mp 1417 5655 21101
mp 1387 5655 5655
intro 40402
dne 40403
intro 40404
mp 1419 40401 40405
intro 40406
mp 1422 40400 40407
intro 40408
mp 40399 5655 40409
intro 40410
gen 40411
mp 40394 40396 40412
intro 40413
dne 40414
mp 1733 5655 40415
intro 40416
mp 1380 40392 40417
intro 40418
dne 40419
gen 40420
gen 40421
mp 1735 40356 40422
intro 40423
imp 29212 89
all 40425
imp 40426 89
spec 1729 5 5655
spec 40427 1 40428
imp 3449 89
all 40430
imp 40431 89
imp 2170 89
all 40433
imp 40434 89
spec 40433 5 5655
spec 3430 1 5655
mp 1722 40437 5655
intro 40438
mp 3432 40436 40439
intro 40440
mp 40435 5655 40441
intro 40442
gen 40443
mp 1724 5655 40444
intro 40445
dne 40446
mp 40432 5655 40447
intro 40448
gen 40449
mp 1727 40429 40450
intro 40451
dne 40452
gen 40453
gen 40454
mp 1730 40424 40455
intro 40456
imp 466 40427
all 40458
all 40459
imp 13182 40427
imp 2135 1699
imp 40462 89
imp 40463 89
all 40464
imp 40465 89
imp 1705 2147
imp 2101 40467
imp 40468 89
imp 40466 40469
imp 40470 89
imp 40471 89
imp 1070 40472
imp 40473 89
imp 40474 89
imp 2120 40475
imp 40476 89
imp 40477 89
all 40478
imp 40479 89
imp 40480 89
all 40481
imp 40482 89
imp 466 40483
all 40484
spec 40485 208 5655
spec 40461 1 40486
mp 13178 40487 13349
gen 40488
intro 40489
all 40461
imp 40459 40491
all 40492
imp 13359 1728
all 40494
ind 40459
mp 40495 40496 13378
imp 994 89
imp 20066 3377
imp 40499 89
imp 40500 89
all 40501
imp 40502 89
imp 40503 3385
imp 40504 89
imp 40505 89
imp 19663 40506
imp 40507 89
imp 40508 89
imp 29240 40509
imp 40510 89
imp 40511 89
all 40512
imp 40513 89
spec 40425 0 5655
imp 994 928
= 64 5
imp 40517 89
imp 39561 40518
imp 40519 89
imp 40520 89
all 40521
imp 40522 89
imp 207 1402
imp 990 40524
imp 40525 89
imp 40523 40526
imp 40527 89
imp 40528 89
imp 930 40529
imp 40530 89
imp 40531 89
imp 40516 40532
imp 40533 89
spec 40512 1 5655
mp 40516 5655 19734
imp 937 306
imp 40537 89
imp 40538 89
imp 262 40539
imp 40540 89
imp 40541 89
all 40542
imp 40543 89
imp 40544 89
all 40545
imp 40546 89
imp 56 89
imp 40547 40548
imp 40549 89
spec 40521 51 5655
spec 317 17 5655
mp 40547 5655 40552
mp 56 40553 26702
intro 40554
mp 40550 40551 40555
intro 40556
mp 40523 5655 40557
mp 40525 40558 29405
intro 40559
mp 40528 36125 40560
intro 40561
mp 40531 40536 40562
intro 40563
mp 40534 40535 40564
intro 40565
mp 40514 40515 40566
intro 40567
mp 40427 5655 40568
intro 40569
imp 2135 1391
imp 40571 89
imp 40572 89
all 40573
imp 40574 89
imp 1397 2147
imp 2101 40576
imp 40577 89
imp 40575 40578
imp 40579 89
imp 40580 89
imp 1389 40581
imp 40582 89
imp 40583 89
imp 2120 40584
imp 40585 89
imp 40586 89
all 40587
imp 40588 89
imp 40589 89
all 40590
imp 40591 89
imp 5622 89
all 40593
imp 40594 89
imp 510 40595
spec 40596 1 5655
+ 249 1
= 40598 17
imp 40599 89
all 40600
imp 40601 89
= 7 249
imp 40603 89
all 40604
imp 40605 89
= 184 15161
imp 40607 89
all 40608
imp 40609 89
= 15162 5
imp 40611 89
all 40612
imp 40613 89
imp 40614 201
imp 40610 40615
s 55
spec 13368 40617 13369
spec 40616 5 40618
= 208 40617
= 6 1
imp 40621 201
spec 125 208 5655
spec 40622 40617 40623
= 1 249
= 249 1
= 1 16283
= 16283 1
s 19747
= 21909 208
refl 40629
law 40631
subst 40630 19747 1 21133 40632
addS 1 0
law 40634
subst 40628 40629 208 40633 40635
refl 4175
law 40637
subst 40627 4175 208 40636 40638
= 249 208
refl 40617
law 40641
subst 40640 55 1 26702 40642
subst 40626 208 4175 40639 40643
subst 40626 4175 319 16455 40644
subst 40625 40617 319 40645 40642
subst 40621 4175 319 16455 40639
subst 40621 319 40617 40646 40647
mp 40620 40624 40648
mp 40606 40619 40649
= 2424 17
imp 40651 89
all 40652
imp 40653 89
= 40598 2321
imp 40655 89
all 40656
imp 40657 89
= 15162 22134
imp 40659 89
all 40660
imp 40661 89
= 22135 5
imp 40663 89
all 40664
imp 40665 89
imp 40666 40614
imp 40662 40667
+ 32716 1
= 40669 17
imp 40670 89
all 40671
imp 40672 89
= 40669 5
imp 40674 89
all 40675
imp 40676 89
imp 123 40677
imp 40673 40678
all 40679
spec 140 40617 5655
spec 40680 341 40681
spec 40668 5 40682
= 15162 2289
imp 40684 89
all 40685
imp 40686 89
imp 123 40687
imp 328 40688
imp 1884 40689
= 15162 18552
imp 40691 89
all 40692
imp 40693 89
imp 123 40694
imp 328 40695
imp 2101 40696
all 40697
spec 15179 127 15180
spec 40698 1 40699
spec 40690 1 40700
imp 1067 89
spec 7664 51 7665
mp 40702 40703 5655
mp 1063 40701 40704
= 1706 0
mul0 127
law 40707
subst 40706 0 1 17622 40708
subst 2429 341 0 40709 35043
mp 996 5655 40710
intro 40711
mp 206 40712 29146
intro 40713
mp 7209 29145 40714
mp 332 40705 40715
spec 107 1 5655
mp 107 40716 40717
mp 40658 40683 40718
imp 37353 40666
spec 125 341 5655
spec 40720 5 40721
mp 1398 40722 5655
mp 40654 40719 40723
mp 40602 40650 40724
mp 466 40597 40725
imp 2895 89
all 40727
imp 40728 89
imp 32905 89
all 40730
imp 40731 89
imp 32968 89
all 40733
imp 40734 89
= 386 0
imp 4766 40736
imp 2638 40736
imp 20764 4787
all 40739
all 40740
imp 40741 32082
imp 40742 89
imp 40743 89
imp 262 40744
imp 40745 89
imp 40746 89
all 40747
imp 40748 89
imp 40749 89
all 40750
imp 40751 89
imp 40752 2845
imp 40753 89
imp 40754 89
all 40755
imp 40756 89
imp 40757 32894
imp 40758 89
imp 40759 89
imp 40738 40760
imp 40761 89
imp 40762 89
imp 40737 40763
imp 40764 89
imp 40765 89
all 40766
imp 40767 89
spec 40733 183 5655
= 183 0
imp 2644 40770
imp 2059 40770
imp 20726 2663
all 40773
all 40774
imp 40775 23650
imp 40776 89
imp 40777 89
imp 262 40778
imp 40779 89
imp 40780 89
all 40781
imp 40782 89
imp 40783 89
all 40784
imp 40785 89
imp 40786 30345
imp 40787 89
imp 40788 89
all 40789
imp 40790 89
imp 2102 2690
imp 2626 40792
imp 40793 89
imp 40791 40794
imp 40795 89
imp 40796 89
imp 40772 40797
imp 40798 89
imp 40799 89
imp 40771 40800
imp 40801 89
spec 40766 5 5655
mp 2644 5655 5655
intro 40804
dne 40805
intro 40806
mp 40771 5655 40807
mp 2059 5655 5655
intro 40809
dne 40810
intro 40811
mp 40772 5655 40812
imp 31946 2076
all 40814
all 40815
= 20887 31951
imp 40817 89
all 40818
imp 40819 89
+ 31956 20885
= 17 40821
imp 40822 89
all 40823
imp 40824 89
imp 40825 89
imp 40820 40826
imp 40827 89
imp 40828 89
imp 40816 40829
imp 40830 89
imp 40831 89
imp 262 40832
imp 40833 89
imp 40834 89
all 40835
imp 40836 89
imp 40837 89
all 40838
imp 40839 89
* 27016 5
= 40841 142
imp 40842 89
imp 40840 40843
imp 40844 89
spec 40789 27016 5655
= 20918 20735
imp 40847 89
all 40848
imp 40849 89
+ 20740 20916
= 17 40851
imp 40852 89
all 40853
imp 40854 89
imp 40855 89
imp 40850 40856
imp 40857 89
imp 40858 89
imp 40775 40859
imp 40860 89
imp 40861 89
imp 262 40862
imp 40863 89
imp 40864 89
all 40865
imp 40866 89
imp 40867 89
all 40868
imp 40869 89
imp 2717 40870
spec 38993 17 38994
spec 40871 1 40872
mp 2135 40873 5655
mp 40840 5655 40874
* 845 17
= 40876 1
* 599 64
* 606 1341
= 40879 1
= 40879 2685
refl 40878
law 40882
subst 40881 64 127 5655 40883
subst 40880 34108 142 5655 40884
* 1 1151
= 1 40879
* 1 18552
* 5 4506
= 40889 59
refl 40888
law 40891
subst 40890 18552 1151 21708 40892
spec 36632 5 36633
* 2103 5
* 4520 17
= 40896 1999
refl 40895
law 40898
subst 40897 2103 27016 36638 40899
= 1 40896
spec 36645 5 36651
subst 40901 40895 40878 40902 40899
subst 40880 40895 40841 40900 40903
subst 40880 40841 40888 40894 40904
subst 40880 40888 40886 40893 40905
subst 40887 40878 40886 40906 40883
subst 40877 40888 40886 40893 40894
subst 40877 40886 40878 40907 40908
subst 40877 40878 142 40885 40909
mp 40842 40875 40910
intro 40911
mp 40845 40846 40912
intro 40913
mp 40791 5655 40914
= 2685 0
subst 3516 127 0 5655 11022
mul0 599
law 40918
subst 40916 0 127 40917 40919
= 1 39259
refl 34108
law 40922
subst 40921 34108 142 5655 40923
subst 23938 34108 0 40920 40924
mp 2059 5655 40925
intro 40926
mp 1397 23483 40927
intro 40928
intro 40929
mp 40793 40915 40930
intro 40931
mp 40796 40813 40932
intro 40933
mp 40799 40808 40934
intro 40935
mp 40802 40803 40936
intro 40937
mp 40768 40769 40938
intro 40939
intro 40940
mp 1698 5655 5655
intro 40942
intro 40943
mp 40462 5655 40944
intro 40945
dne 40946
mp 1698 40941 40947
intro 40948
mp 2135 5655 5655
intro 40950
intro 40951
mp 40462 5655 40952
intro 40953
dne 40954
mp 2135 40949 40955
intro 40956
mp 40463 40957 5655
mp 40735 5655 40958
intro 40959
gen 40960
mp 40465 5655 40961
intro 40962
dne 40963
intro 40964
mp 40468 5655 5655
intro 40966
intro 40967
mp 40470 5655 40968
intro 40969
dne 40970
mp 40468 40965 40971
intro 40972
mp 40466 5655 5655
intro 40974
intro 40975
mp 40470 5655 40976
intro 40977
dne 40978
mp 40466 40973 40979
intro 40980
mp 40471 5655 5655
intro 40982
intro 40983
mp 40473 5655 40984
intro 40985
dne 40986
mp 40471 40981 40987
intro 40988
mp 40473 5655 19988
intro 40990
dne 40991
mp 1070 40989 40992
intro 40993
mp 40474 5655 5655
intro 40995
intro 40996
mp 40476 5655 40997
intro 40998
dne 40999
mp 40474 40994 41000
intro 41001
mp 2120 5655 5655
intro 41003
intro 41004
mp 40476 5655 41005
intro 41006
dne 41007
mp 2120 41002 41008
intro 41009
mp 40477 41010 5655
mp 40732 5655 41011
intro 41012
gen 41013
mp 40479 5655 41014
intro 41015
dne 41016
mp 40729 5655 41017
intro 41018
gen 41019
mp 40482 40726 41020
intro 41021
dne 41022
mp 40592 5655 41023
intro 41024
gen 41025
mp 1400 5655 41026
intro 41027
dne 41028
mp 40427 5655 41029
intro 41030
mp 1402 40570 41031
intro 41032
dne 41033
mp 40427 5655 41034
intro 41035
mp 206 5655 5655
intro 41037
dne 41038
intro 41039
intro 41040
mp 40525 40558 41041
intro 41042
mp 40528 36125 41043
intro 41044
mp 40531 40536 41045
intro 41046
mp 40534 40535 41047
intro 41048
mp 40514 40515 41049
intro 41050
mp 40427 5655 41051
intro 41052
mp 207 41036 41053
intro 41054
dne 41055
mp 40427 5655 41056
intro 41057
imp 722 1288
imp 1063 41059
spec 27428 17 27429
spec 41060 51 41061
mp 990 41062 5655
mp 994 41063 5655
mp 27422 27423 41064
intro 41065
dne 41066
intro 41067
intro 41068
mp 40525 40558 41069
intro 41070
mp 40528 36125 41071
intro 41072
mp 40531 40536 41073
intro 41074
mp 40534 40535 41075
intro 41076
mp 40514 40515 41077
intro 41078
mp 40427 5655 41079
intro 41080
mp 40498 41058 41081
intro 41082
dne 41083
intro 41084
imp 2383 40595
spec 41086 1 5655
mp 510 41087 17354
intro 41088
gen 41089
mp 40485 41085 41090
intro 41091
gen 41092
intro 41093
gen 41094
mp 40493 40497 41095
mp 40460 40490 41096
gen 41097
mp 1730 40457 41098
intro 41099
imp 2970 89
all 41101
imp 41102 89
imp 1696 41103
all 41104
imp 2957 89
all 41106
imp 41107 89
ind 1696
spec 41106 51 5655
mp 1646 41110 5655
intro 41111
mp 41108 41109 41112
imp 32000 89
all 41114
imp 41115 89
spec 41114 58 5655
* 650 127
s 41118
+ 41119 1
= 41120 31951
imp 41121 89
all 41122
imp 41123 89
+ 31956 41118
= 17 41125
imp 41126 89
all 41127
imp 41128 89
imp 41129 89
imp 41124 41130
imp 41131 89
imp 41132 89
imp 31949 41133
imp 41134 89
imp 41135 89
imp 262 41136
imp 41137 89
imp 41138 89
all 41139
imp 41140 89
imp 41141 89
all 41142
imp 41143 89
imp 2984 41144
spec 1692 5 5655
spec 41145 1 41146
mp 1660 41147 5655
mp 1690 41117 41148
intro 41149
mp 41116 5655 41150
intro 41151
gen 41152
mp 1695 5655 41153
intro 41154
dne 41155
intro 41156
gen 41157
mp 41105 41113 41158
mp 1697 41100 41159
intro 41160
* 650 142
s 41162
+ 41163 1
= 41164 31951
imp 41165 89
all 41166
imp 41167 89
+ 31956 41162
= 17 41169
imp 41170 89
all 41171
imp 41172 89
imp 41173 89
imp 41168 41174
imp 41175 89
imp 41176 89
imp 31949 41177
imp 41178 89
imp 41179 89
imp 262 41180
imp 41181 89
imp 41182 89
all 41183
imp 41184 89
imp 41185 89
all 41186
imp 41187 89
* 876 282
s 41189
+ 41190 1
= 41191 20735
imp 41192 89
all 41193
imp 41194 89
+ 20740 41189
= 17 41196
imp 41197 89
all 41198
imp 41199 89
imp 41200 89
imp 41195 41201
imp 41202 89
imp 41203 89
imp 23637 41204
imp 41205 89
imp 41206 89
imp 262 41207
imp 41208 89
imp 41209 89
all 41210
imp 41211 89
imp 41212 89
all 41213
imp 41214 89
= 7 468
imp 41216 89
all 41217
imp 41218 89
* 1 468
+ 41220 5
= 599 41221
imp 41222 89
all 41223
imp 41224 89
imp 41225 89
imp 41219 41226
imp 41227 89
imp 41228 281
imp 20726 41229
all 41230
all 41231
imp 41232 89
imp 41203 41233
imp 41234 89
imp 41235 89
all 41236
imp 41237 89
imp 41238 89
all 41239
imp 615 281
imp 20764 41241
all 41242
all 41243
imp 41244 89
imp 32081 41245
imp 41246 89
imp 41247 89
all 41248
imp 41249 89
imp 41250 89
all 41251
imp 41252 89
* 386 17
= 810 779
imp 41255 89
all 41256
imp 41257 89
imp 41258 89
imp 776 41259
imp 41260 89
imp 41261 281
imp 770 41262
all 41263
all 41264
imp 41265 89
imp 766 41266
imp 41267 89
imp 41268 89
all 41269
imp 41270 89
imp 41271 89
all 41272
imp 41273 89
all 41274
all 41275
spec 802 5 5655
spec 41276 1 41277
spec 800 386 41278
spec 41253 41254 41279
* 1930 599
s 41281
+ 41282 1
= 41283 20773
imp 41284 89
all 41285
imp 41286 89
+ 20778 41281
= 17 41288
imp 41289 89
all 41290
imp 41291 89
imp 41292 89
imp 41287 41293
imp 41294 89
imp 41295 89
imp 32069 41296
imp 41297 89
imp 41298 89
imp 262 41299
imp 41300 89
imp 41301 89
all 41302
imp 41303 89
imp 41304 89
all 41305
imp 41306 89
* 1532 606
s 41308
+ 41309 1
= 41310 3677
imp 41311 89
all 41312
imp 41313 89
+ 3682 41308
= 17 41315
imp 41316 89
all 41317
imp 41318 89
imp 41319 89
imp 41314 41320
imp 41321 89
imp 41322 89
imp 3674 41323
imp 41324 89
imp 41325 89
imp 262 41326
imp 41327 89
imp 41328 89
all 41329
imp 41330 89
imp 41331 89
all 41332
imp 41333 89
= 127 255
imp 41335 89
all 41336
imp 41337 89
imp 41338 89
imp 253 41339
imp 41340 89
= 282 1483
imp 41342 89
all 41343
imp 41344 89
imp 41345 89
imp 1482 41346
imp 41347 89
imp 32277 41348
imp 20764 41349
all 41350
all 41351
= 127 41288
imp 41353 89
all 41354
imp 41355 89
imp 41356 89
imp 41287 41357
imp 41358 89
imp 41359 89
imp 41352 41360
imp 41361 89
imp 41362 89
imp 41341 41363
imp 41364 89
imp 41365 89
all 41366
imp 41367 89
spec 41332 5 5655
spec 41366 1 5655
= 247 32716
imp 41371 89
all 41372
imp 41373 89
+ 32721 51
= 142 41375
imp 41376 89
all 41377
imp 41378 89
imp 41379 89
imp 41374 41380
imp 41381 89
= 319 876
imp 41383 89
all 41384
imp 41385 89
* 51 142
s 41387
= 7 41388
imp 41389 89
all 41390
imp 41391 89
* 1 41388
+ 41393 5
= 282 41394
imp 41395 89
all 41396
imp 41397 89
imp 41398 89
imp 41392 41399
imp 41400 89
imp 41401 32712
imp 25607 41402
spec 41231 0 5655
spec 41403 51 41404
spec 323 282 5655
mp 41386 41405 41406
mp 41382 41407 5655
mp 262 5655 41408
= 5 606
imp 41410 89
* 286 282
s 41412
= 1478 41413
imp 41414 89
all 41415
imp 41416 89
* 1 41413
+ 41418 1476
= 599 41419
imp 41420 89
all 41421
imp 41422 89
imp 41423 89
imp 41417 41424
imp 41425 89
+ 286 1
= 41427 1532
imp 41428 89
all 41429
imp 41430 89
= 1300 1496
imp 41432 89
all 41433
imp 41434 89
* 1299 599
s 41436
= 7 41437
imp 41438 89
all 41439
imp 41440 89
* 1 41437
+ 41442 5
= 606 41443
imp 41444 89
all 41445
imp 41446 89
imp 41447 89
imp 41441 41448
imp 41449 89
* 1299 142
s 41451
= 7 41452
imp 41453 89
all 41454
imp 41455 89
* 1 41452
+ 41457 5
= 282 41458
imp 41459 89
all 41460
imp 41461 89
imp 41462 89
imp 41456 41463
imp 41464 89
imp 41450 41465
imp 41435 41466
imp 786 41228
imp 3671 41468
all 41469
spec 41470 6 5655
spec 41467 58 41471
= 1300 6
imp 41473 89
all 41474
imp 41475 89
imp 5572 41476
spec 190 6 5655
spec 41477 606 41478
mp 1563 41479 5655
mp 41431 41472 41480
* 386 599
s 41482
= 7 41483
imp 41484 89
all 41485
imp 41486 89
* 1 41483
+ 41488 5
= 606 41489
imp 41490 89
all 41491
imp 41492 89
imp 41493 89
imp 41487 41494
imp 41495 89
= 32396 41437
imp 41497 89
all 41498
imp 41499 89
+ 41442 10984
= 606 41501
imp 41502 89
all 41503
imp 41504 89
imp 41505 89
imp 41500 41506
imp 41507 89
imp 41496 41508
imp 19885 41509
* 286 606
s 41511
= 1478 41512
imp 41513 89
all 41514
imp 41515 89
* 1 41512
+ 41517 1476
= 777 41518
imp 41519 89
all 41520
imp 41521 89
imp 41522 89
imp 41516 41523
imp 41524 89
imp 786 41525
imp 1528 41526
all 41527
spec 41528 5 5655
spec 41510 1 41529
mp 1563 41530 5655
all 41470
imp 20842 820
all 41533
all 41534
= 752 1496
imp 41536 89
all 41537
imp 41538 89
imp 711 41496
imp 41539 41540
imp 41535 41541
* 183 810
s 41543
= 7 41544
imp 41545 89
all 41546
imp 41547 89
* 1 41544
+ 41549 5
= 1524 41550
imp 41551 89
all 41552
imp 41553 89
imp 41554 89
imp 41548 41555
imp 41556 89
imp 41557 786
imp 24158 41558
all 41559
all 41560
imp 41228 786
imp 3671 41562
imp 41561 41563
all 41564
* 183 1524
s 41566
= 7 41567
imp 41568 89
all 41569
imp 41570 89
* 1 41567
+ 41572 5
= 1471 41573
imp 41574 89
all 41575
imp 41576 89
imp 41577 89
imp 41571 41578
imp 41579 89
imp 41580 819
imp 598 41581
all 41582
all 41583
imp 615 819
imp 827 41585
imp 41584 41586
all 41587
all 41588
* 183 1471
s 41590
= 7 41591
imp 41592 89
all 41593
imp 41594 89
* 1 41591
+ 41596 5
= 2647 41597
imp 41598 89
all 41599
imp 41600 89
imp 41601 89
imp 41595 41602
imp 41603 89
= 1524 608
imp 41605 89
all 41606
imp 41607 89
imp 41608 89
imp 605 41609
imp 41610 89
imp 41604 41611
imp 598 41612
all 41613
all 41614
= 777 730
imp 41616 89
all 41617
imp 41618 89
imp 41619 89
imp 728 41620
imp 41621 89
imp 41622 41557
imp 827 41623
imp 41615 41624
all 41625
all 41626
all 41627
* 183 2647
s 41629
= 7 41630
imp 41631 89
all 41632
imp 41633 89
* 1 41630
+ 41635 5
= 3035 41636
imp 41637 89
all 41638
imp 41639 89
imp 41640 89
imp 41634 41641
imp 41642 89
imp 41643 615
imp 598 41644
all 41645
all 41646
imp 834 41580
imp 827 41648
imp 41647 41649
all 41650
all 41651
all 41652
all 41653
= 3064 812
imp 41655 89
all 41656
imp 41657 89
imp 41658 89
imp 809 41659
imp 41660 89
imp 41661 615
imp 598 41662
all 41663
all 41664
= 2647 608
imp 41666 89
all 41667
imp 41668 89
imp 41669 89
imp 605 41670
imp 41671 89
imp 834 41672
imp 827 41673
imp 41665 41674
all 41675
all 41676
all 41677
all 41678
all 41679
spec 843 282 5655
spec 41680 142 41681
spec 41654 127 41682
spec 41628 17 41683
spec 41589 1930 41684
spec 41565 5 41685
spec 41542 1 41686
mp 41532 41687 5655
mp 20726 41688 5655
mp 281 41689 5655
mp 41228 41531 41690
mp 41426 41481 41691
intro 41692
= 25 777
imp 41694 89
all 41695
imp 41696 89
imp 2430 5572
imp 136 41698
spec 225 5 5655
spec 41699 606 41700
spec 17350 606 17351
mp 20726 41702 5655
mp 41697 41701 41703
mp 41411 41704 5655
mp 1563 41693 41705
mp 1490 5655 41706
intro 41707
* 6 17
s 41709
+ 41710 1
* 27846 142
s 41712
= 41711 41713
imp 41714 89
all 41715
imp 41716 89
* 1 41713
+ 41718 41709
= 282 41719
imp 41720 89
all 41721
imp 41722 89
imp 41723 89
imp 41717 41724
imp 41725 89
subst 1381 5 606 5655 7496
+ 1498 1
* 20846 142
s 41729
= 41728 41730
imp 41731 89
all 41732
imp 41733 89
* 1 41730
+ 41735 1497
= 282 41736
imp 41737 89
all 41738
imp 41739 89
imp 41740 89
imp 41734 41741
imp 41742 89
s 29497
= 7 41744
imp 41745 89
all 41746
imp 41747 89
* 1 41744
+ 41749 5
= 142 41750
imp 41751 89
all 41752
imp 41753 89
imp 41754 89
imp 41748 41755
imp 41756 89
= 3015 41744
imp 41758 89
all 41759
imp 41760 89
+ 41749 606
= 142 41762
imp 41763 89
all 41764
imp 41765 89
imp 41766 89
imp 41761 41767
imp 41768 89
= 4842 29907
imp 41770 89
all 41771
imp 41772 89
* 1 29907
+ 41774 777
= 282 41775
imp 41776 89
all 41777
imp 41778 89
imp 41779 89
imp 41773 41780
imp 41781 89
= 7 29907
imp 41783 89
all 41784
imp 41785 89
+ 41774 5
= 282 41787
imp 41788 89
all 41789
imp 41790 89
imp 41791 89
imp 41786 41792
imp 41793 89
imp 41794 31745
imp 41782 41795
s 29603
= 184 41797
imp 41798 89
all 41799
imp 41800 89
* 1 41797
+ 41802 17
= 599 41803
imp 41804 89
all 41805
imp 41806 89
imp 41807 89
imp 41801 41808
imp 41809 89
= 7 41797
imp 41811 89
all 41812
imp 41813 89
+ 41802 5
= 599 41815
imp 41816 89
all 41817
imp 41818 89
imp 41819 89
imp 41814 41820
imp 41821 89
imp 41822 119
imp 41810 41823
all 41824
= 184 41483
imp 41826 89
all 41827
imp 41828 89
+ 41488 17
= 606 41830
imp 41831 89
all 41832
imp 41833 89
imp 41834 89
imp 41829 41835
imp 41836 89
imp 41496 119
imp 41837 41838
all 41839
all 41840
= 777 549
imp 41842 89
all 41843
imp 41844 89
imp 41845 89
imp 547 41846
imp 41847 89
= 777 704
imp 41849 89
all 41850
imp 41851 89
imp 41852 89
imp 703 41853
imp 41854 89
imp 41855 119
imp 41848 41856
all 41857
all 41858
all 41859
spec 717 127 5655
spec 41860 17 41861
spec 41841 606 41862
spec 41825 599 41863
spec 41796 1 41864
* 1532 282
s 41866
= 3015 41867
imp 41868 89
all 41869
imp 41870 89
* 1 41867
+ 41872 606
= 599 41873
imp 41874 89
all 41875
imp 41876 89
imp 41877 89
imp 41871 41878
imp 41879 89
= 4842 1532
imp 41881 89
all 41882
imp 41883 89
= 6032 1496
imp 41885 89
all 41886
imp 41887 89
* 1496 599
s 41889
= 7 41890
imp 41891 89
all 41892
imp 41893 89
* 1 41890
+ 41895 5
= 606 41896
imp 41897 89
all 41898
imp 41899 89
imp 41900 89
imp 41894 41901
imp 41902 89
imp 41903 41794
imp 41888 41904
spec 41470 606 5655
spec 41905 599 41906
spec 107 1930 5655
mp 41884 41907 41908
mp 41880 41909 5655
mp 41769 41865 41910
= 184 512
imp 41912 89
all 41913
imp 41914 89
* 1 512
+ 41916 17
= 282 41917
imp 41918 89
all 41919
imp 41920 89
imp 41921 89
imp 41915 41922
imp 41923 89
subst 41924 5 606 5655 5655
mp 41757 41911 41925
subst 41743 599 1 41926 5655
subst 41726 606 5 41727 41927
mp 1490 5655 41928
intro 41929
mp 41411 41708 41930
intro 41931
dne 41932
intro 41933
intro 41934
gen 41935
gen 41936
mp 23637 5655 41937
mp 41203 41938 5655
intro 41939
mp 41206 41409 41940
intro 41941
mp 41209 41370 41942
intro 41943
mp 41368 41369 41944
intro 41945
intro 41946
mp 41232 5655 5655
intro 41948
intro 41949
mp 41234 5655 41950
intro 41951
dne 41952
mp 41232 41947 41953
intro 41954
mp 41203 5655 5655
intro 41956
intro 41957
mp 41234 5655 41958
intro 41959
dne 41960
mp 41203 41955 41961
intro 41962
mp 41235 41963 5655
mp 41334 5655 41964
intro 41965
gen 41966
mp 41237 5655 41967
intro 41968
dne 41969
mp 41307 5655 41970
intro 41971
gen 41972
mp 41240 41280 41973
intro 41974
dne 41975
intro 41976
mp 766 5655 5655
intro 41978
intro 41979
mp 1650 5655 41980
intro 41981
dne 41982
mp 766 41977 41983
intro 41984
mp 1649 5655 5655
intro 41986
intro 41987
mp 1650 5655 41988
intro 41989
dne 41990
mp 1649 41985 41991
intro 41992
mp 1651 5655 5655
intro 41994
intro 41995
mp 1653 5655 41996
intro 41997
dne 41998
mp 1651 41993 41999
intro 42000
mp 1653 5655 32663
intro 42002
dne 42003
mp 262 42001 42004
intro 42005
mp 1654 42006 5655
mp 41215 5655 42007
intro 42008
gen 42009
mp 1656 5655 42010
intro 42011
dne 42012
mp 41188 5655 42013
intro 42014
gen 42015
mp 1659 5655 42016
intro 42017
dne 42018
intro 42019
gen 42020
gen 42021
mp 1693 41161 42022
intro 42023
= 51 255
imp 42025 89
all 42026
imp 42027 89
imp 42028 89
imp 253 42029
imp 42030 89
= 51 274
imp 42032 89
all 42033
imp 42034 89
imp 42035 89
imp 272 42036
imp 42037 89
= 51 1483
imp 42039 89
all 42040
imp 42041 89
imp 42042 89
imp 1482 42043
imp 42044 89
imp 42038 42045
imp 266 42046
all 42047
all 42048
imp 42031 89
imp 42049 42050
imp 42051 89
imp 42052 89
imp 42031 42053
imp 42054 89
imp 42055 89
all 42056
imp 42057 89
spec 1644 51 5655
s 26195
= 247 42060
imp 42061 89
all 42062
imp 42063 89
* 1 42060
+ 42065 51
= 51 42066
imp 42067 89
all 42068
imp 42069 89
imp 42070 89
imp 42064 42071
imp 42072 89
* 183 51
s 42074
= 7 42075
imp 42076 89
all 42077
imp 42078 89
* 1 42075
+ 42080 5
= 51 42081
imp 42082 89
all 42083
imp 42084 89
imp 42085 89
imp 42079 42086
imp 42087 89
* 286 51
s 42089
= 1478 42090
imp 42091 89
all 42092
imp 42093 89
* 1 42090
+ 42095 1476
= 51 42096
imp 42097 89
all 42098
imp 42099 89
imp 42100 89
imp 42094 42101
imp 42102 89
imp 42088 42103
imp 266 42104
all 42105
all 42106
imp 42073 89
imp 42107 42108
imp 42109 89
imp 42110 89
imp 42073 42111
imp 42112 89
spec 42056 51 5655
+ 246 0
= 42115 42060
spec 42062 0 5655
= 42115 1
+ 51 51
= 1 42060
= 42060 1
= 1 42119
= 42119 1
+ 51 0
s 42124
= 42125 208
add0 51
law 42127
refl 42125
law 42129
subst 42126 42124 51 42128 42130
addS 51 0
law 42132
subst 42123 42125 246 42131 42133
refl 42119
law 42135
subst 42122 42119 246 42134 42136
= 42060 208
refl 42060
law 42139
subst 42138 26195 51 26207 42140
subst 42121 246 42119 42137 42141
subst 42120 42060 42119 42142 42140
+ 42119 0
add0 42119
law 42145
= 42115 19747
refl 42115
law 42148
subst 42147 246 42119 42137 42149
subst 42118 42144 42119 42146 42150
subst 42118 42119 42060 42143 42151
mp 42116 42117 42152
intro 42153
mp 42064 5655 42154
* 0 42060
+ 42156 51
= 51 42157
spec 42068 0 5655
= 1 42157
= 42157 1
+ 0 51
spec 3 51 5655
= 42157 4175
= 42156 1
* 0 42119
spec 49 42119 5655
= 42156 48
refl 42156
law 42169
subst 42168 42060 42119 42142 42170
subst 42165 42166 0 42167 42171
refl 42157
law 42173
subst 42164 42156 0 42172 42174
subst 42161 42162 51 42163 42175
subst 42160 42157 51 42176 42174
mp 42158 42159 42177
intro 42178
mp 42070 42155 42179
intro 42180
mp 42073 5655 42181
= 2 17
imp 42183 89
all 42184
imp 42185 89
= 752 0
imp 42187 89
all 42188
imp 42189 89
imp 112 5572
imp 42190 42191
spec 20572 0 20573
spec 42192 5 42193
mp 266 42194 5655
spec 112 5 5655
mp 42186 42195 42196
mp 20558 20559 42197
intro 42198
dne 42199
intro 42200
intro 42201
gen 42202
gen 42203
mp 42107 5655 42204
mp 42073 42205 42181
intro 42206
mp 42110 42182 42207
intro 42208
mp 42113 42114 42209
intro 42210
mp 42058 42059 42211
intro 42212
mp 1646 42024 42213
intro 42214
imp 1243 206
= 18678 606
= 1495 5102
imp 42218 89
all 42219
imp 42220 89
+ 5107 282
= 17 42222
imp 42223 89
all 42224
imp 42225 89
imp 42226 89
imp 42221 42227
imp 42228 89
imp 42229 89
imp 5100 42230
imp 42231 89
imp 42232 89
imp 262 42233
imp 42234 89
imp 42235 89
all 42236
imp 42237 89
imp 42238 89
all 42239
imp 42240 89
imp 29876 1599
imp 42242 89
imp 42243 89
imp 42241 42244
imp 42245 89
imp 42246 89
imp 42217 42247
imp 42248 89
imp 42249 89
all 42250
imp 42251 89
imp 42252 89
all 42253
imp 42254 89
imp 42255 89
all 42256
imp 42257 89
imp 42258 89
all 42259
imp 42260 89
imp 4621 42261
imp 42262 89
imp 42216 42263
imp 42264 89
imp 42265 206
imp 1243 42266
imp 7339 206
= 1469 777
imp 5410 1602
imp 42270 89
imp 42271 89
imp 42269 42272
imp 42273 89
imp 42274 89
all 42275
imp 42276 89
imp 42277 89
all 42278
imp 42279 89
imp 42280 89
all 42281
imp 42282 89
imp 42283 89
all 42284
imp 42285 89
imp 7387 42286
imp 42287 89
imp 42268 42288
imp 42289 89
imp 42290 206
imp 7339 42291
all 42292
spec 1627 17 5655
spec 42293 5 42294
spec 42267 1 42295
mp 1467 42296 5655
mp 1623 42297 5655
intro 42298
gen 42299
intro 42300
gen 42301
gen 42302
mp 1632 42215 42303
intro 42304
mp 1468 5655 5655
intro 42306
intro 42307
mp 1622 5655 42308
intro 42309
dne 42310
mp 1467 42311 5655
intro 42312
intro 42313
gen 42314
gen 42315
gen 42316
mp 1628 42305 42317
intro 42318
mp 1459 5655 17482
intro 42320
dne 42321
mp 1418 42322 5655
mp 206 5655 42323
intro 42324
imp 1120 1430
imp 42326 89
imp 42327 89
all 42328
imp 42329 89
imp 1436 1711
imp 1063 42331
imp 42332 89
imp 42330 42333
imp 42334 89
imp 42335 89
imp 1428 42336
imp 42337 89
imp 42338 89
imp 1068 42339
imp 42340 89
imp 42341 89
all 42342
imp 42343 89
imp 42344 206
spec 1456 5 5655
spec 42345 1 42346
mp 1458 5655 5655
intro 42348
intro 42349
mp 1459 5655 42350
intro 42351
dne 42352
mp 1387 42353 5655
mp 1454 42347 42354
mp 206 5655 42355
intro 42356
mp 1418 42325 42357
intro 42358
dne 42359
intro 42360
gen 42361
gen 42362
mp 1463 42319 42363
intro 42364
imp 3375 1430
imp 42366 89
imp 42367 89
all 42368
imp 42369 89
imp 42370 42333
imp 42371 89
imp 42372 89
imp 7503 42373
imp 42374 89
imp 42375 89
imp 3363 42376
imp 42377 89
imp 42378 1069
imp 1914 1430
imp 42380 89
imp 42381 89
all 42382
imp 42383 89
imp 1436 1922
imp 1884 42385
imp 42386 89
imp 42384 42387
imp 42388 89
imp 42389 89
imp 1428 42390
imp 42391 89
imp 42392 89
imp 3433 42393
imp 42394 89
imp 42395 996
all 42396
spec 1450 17 5655
spec 42397 5 42398
spec 42379 1 42399
mp 1447 42400 5655
mp 996 5655 42401
intro 42402
gen 42403
mp 1453 5655 42404
intro 42405
dne 42406
intro 42407
gen 42408
gen 42409
mp 1457 42365 42410
intro 42411
mp 928 5655 7217
intro 42413
mp 1438 5655 5655
intro 42415
intro 42416
mp 1440 5655 42417
intro 42418
dne 42419
mp 1438 42414 42420
intro 42421
mp 1435 5655 5655
intro 42423
intro 42424
mp 1440 5655 42425
intro 42426
dne 42427
mp 1435 42422 42428
intro 42429
mp 1441 5655 5655
intro 42431
intro 42432
mp 1443 5655 42433
intro 42434
dne 42435
mp 1441 42430 42436
intro 42437
mp 1428 5655 5655
intro 42439
intro 42440
mp 1443 5655 42441
intro 42442
dne 42443
mp 1428 42438 42444
intro 42445
mp 1444 5655 5655
intro 42447
intro 42448
mp 1446 5655 42449
intro 42450
dne 42451
mp 1444 42446 42452
intro 42453
mp 1257 5655 5655
intro 42455
intro 42456
mp 1446 5655 42457
intro 42458
dne 42459
mp 1257 42454 42460
intro 42461
mp 1447 42462 5655
intro 42463
gen 42464
gen 42465
gen 42466
mp 1451 42412 42467
intro 42468
intro 29185
gen 42470
intro 42471
gen 42472
gen 42473
mp 1427 42469 42474
intro 42475
imp 927 89
spec 213 1 5655
mp 207 42478 5655
imp 1788 1128
imp 42480 89
imp 42481 89
all 42482
imp 42483 89
imp 580 42484
imp 1063 42485
imp 42486 89
imp 4401 42487
imp 42488 89
imp 42489 89
imp 17764 42490
imp 42491 89
imp 42492 89
all 42493
imp 42494 89
= 752 1151
imp 42496 89
all 42497
imp 42498 89
imp 42499 89
imp 367 42500
imp 42501 89
imp 42502 89
imp 3965 42503
imp 42504 89
imp 42505 89
all 42506
imp 42507 89
imp 328 42508
imp 1884 42509
imp 42510 89
imp 997 42511
imp 42512 89
imp 42513 89
imp 5002 42514
imp 42515 89
imp 42516 89
all 42517
imp 42518 89
= 1300 1151
imp 42520 89
all 42521
imp 42522 89
imp 42523 89
imp 1298 42524
imp 42525 89
imp 42526 89
imp 3965 42527
imp 42528 89
imp 42529 89
all 42530
imp 42531 89
imp 1294 42532
imp 1884 42533
imp 42534 89
imp 1290 42535
imp 42536 89
imp 42537 89
imp 5002 42538
imp 42539 89
imp 42540 89
all 42541
imp 42542 89
spec 1326 17 5655
imp 19362 2383
spec 646 17 5655
spec 42545 51 42546
mp 40498 42547 5655
mp 990 42544 42548
spec 42543 1 42549
subst 42519 208 5 37888 42550
mp 42495 5655 42551
intro 42552
gen 42553
mp 211 42479 42554
intro 42555
dne 42556
mp 1369 5655 42557
intro 42558
spec 1367 0 5655
imp 39561 1266
imp 42561 89
imp 42562 89
all 42563
imp 42564 89
imp 332 42565
imp 990 42566
imp 42567 89
imp 930 42568
imp 42569 89
imp 42570 89
imp 40516 42571
imp 42572 89
spec 1362 5 5655
subst 42573 0 1 17622 42574
mp 983 42560 42575
intro 42576
mp 1369 5655 42577
intro 42578
mp 207 42559 42579
intro 42580
dne 42581
mp 1369 5655 42582
intro 42583
imp 994 42573
spec 1365 5 5655
spec 42585 1 42586
mp 927 42587 5655
mp 983 42560 42588
intro 42589
mp 1369 5655 42590
intro 42591
mp 42477 42584 42592
intro 42593
dne 42594
gen 42595
gen 42596
mp 1371 42476 42597
intro 42598
mp 929 5655 19734
imp 136 1288
imp 990 42601
spec 27428 5 27429
spec 42602 51 42603
mp 934 42604 5655
mp 927 42605 5655
mp 27422 27423 42606
intro 42607
dne 42608
intro 42609
intro 42610
mp 977 36125 42611
intro 42612
mp 980 42600 42613
intro 42614
intro 42615
gen 42616
gen 42617
mp 1366 42599 42618
intro 42619
mp 1332 5655 19734
mp 1333 5655 19734
spec 196 0 5655
imp 16946 89
all 42624
imp 42625 89
imp 112 332
imp 1337 42627
spec 15259 0 15260
spec 42628 0 42629
mp 1337 42630 5655
spec 107 0 5655
mp 42626 42631 42632
mp 1337 42623 42633
intro 42634
dne 42635
intro 42636
intro 42637
mp 1356 42622 42638
intro 42639
mp 1359 42621 42640
intro 42641
gen 42642
mp 1363 42620 42643
intro 42644
= 27846 0
imp 42646 206
= 319 286
imp 42648 89
all 42649
imp 42650 89
= 8 1299
imp 42652 89
all 42653
imp 42654 89
s 1299
+ 42656 1
= 42657 1028
imp 42658 89
all 42659
imp 42660 89
imp 42661 89
imp 42655 42662
imp 42663 89
imp 42664 89
imp 1027 42665
imp 42666 89
imp 42667 89
all 42668
imp 42669 89
imp 42651 42670
imp 990 42671
imp 42672 89
imp 42647 42673
imp 42674 89
imp 42675 89
imp 995 42676
imp 42677 89
imp 42678 89
all 42679
imp 42680 89
imp 1324 42681
all 42682
imp 5049 206
= 319 51
imp 42685 89
all 42686
imp 42687 89
= 247 962
imp 42689 89
all 42690
imp 42691 89
imp 42692 89
imp 1331 42693
imp 42694 89
imp 42695 89
imp 875 42696
imp 42697 89
imp 42698 89
all 42699
imp 42700 89
imp 42688 42701
imp 934 42702
imp 42703 89
imp 42684 42704
imp 42705 89
imp 42706 89
imp 4667 42707
imp 42708 89
imp 42709 89
all 42710
imp 42711 89
ind 1324
imp 5049 928
= 247 1341
imp 42715 89
all 42716
imp 42717 89
imp 42718 89
imp 1331 42719
imp 42720 89
imp 42721 89
imp 1180 42722
imp 42723 89
imp 42724 89
all 42725
imp 42726 89
imp 42688 42727
imp 1288 42728
imp 42729 89
imp 42714 42730
imp 42731 89
imp 42732 89
imp 1332 42733
imp 42734 89
spec 42710 0 5655
spec 985 1 5655
spec 984 51 42737
mp 1288 42738 5655
mp 42735 42736 42739
intro 42740
mp 42712 42713 42741
= 286 0
imp 42743 206
= 319 1299
imp 42745 89
all 42746
imp 42747 89
= 8 887
imp 42749 89
all 42750
imp 42751 89
s 887
+ 42753 1
= 42754 283
imp 42755 89
all 42756
imp 42757 89
imp 42758 89
imp 42752 42759
imp 42760 89
imp 42761 89
imp 1788 42762
imp 42763 89
imp 42764 89
all 42765
imp 42766 89
imp 42748 42767
imp 1063 42768
imp 42769 89
imp 42744 42770
imp 42771 89
imp 42772 89
imp 17764 42773
imp 42774 89
imp 42775 89
all 42776
imp 42777 89
imp 40770 206
= 8 648
imp 42780 89
all 42781
imp 42782 89
+ 887 1
= 42784 283
imp 42785 89
all 42786
imp 42787 89
imp 42788 89
imp 42783 42789
imp 42790 89
imp 42791 89
imp 1788 42792
imp 42793 89
imp 42794 89
all 42795
imp 42796 89
imp 32196 42797
imp 1063 42798
imp 42799 89
imp 42779 42800
imp 42801 89
imp 42802 89
imp 17764 42803
imp 42804 89
imp 42805 42797
imp 32196 42806
imp 1063 42807
imp 42516 42508
imp 328 42809
imp 1884 42810
all 42811
spec 1054 17 5655
spec 42812 6 42813
spec 42808 1 42814
mp 990 42815 5655
spec 323 5 5655
mp 1294 42816 42817
mp 1321 42818 5655
= 1299 0
imp 42820 206
= 319 887
imp 42822 89
all 42823
imp 42824 89
= 8 28295
imp 42826 89
all 42827
imp 42828 89
s 28295
+ 42830 1
= 42831 1151
imp 42832 89
all 42833
imp 42834 89
imp 42835 89
imp 42829 42836
imp 42837 89
imp 42838 89
imp 3965 42839
imp 42840 89
imp 42841 89
all 42842
imp 42843 89
imp 42825 42844
imp 1884 42845
imp 42846 89
imp 42821 42847
imp 42848 89
imp 42849 89
imp 5002 42850
imp 42851 89
imp 42852 89
all 42853
imp 42854 89
imp 1067 1289
imp 42743 1289
imp 31946 1090
all 42858
all 42859
imp 42860 31989
imp 42861 89
imp 42862 89
imp 262 42863
imp 42864 89
imp 42865 89
all 42866
imp 42867 89
imp 42868 89
all 42869
imp 42870 89
imp 42871 42762
imp 42872 89
imp 42873 89
all 42874
imp 42875 89
imp 42748 42876
imp 1063 42877
imp 42878 89
imp 42857 42879
imp 42880 89
imp 42881 89
imp 42856 42882
imp 42883 89
spec 42853 6 5655
imp 1982 40770
imp 206 40770
imp 20729 23650
imp 42888 89
imp 42889 89
imp 262 42890
imp 42891 89
imp 42892 89
all 42893
imp 42894 89
imp 42895 89
all 42896
imp 42897 89
= 184 1151
imp 42899 89
all 42900
imp 42901 89
imp 42902 89
imp 219 42903
imp 42904 89
imp 42905 89
imp 42898 42906
imp 42907 89
imp 42908 89
all 42909
imp 42910 89
imp 332 42911
imp 1884 42912
imp 42913 89
imp 42887 42914
imp 42915 89
imp 42916 89
imp 42886 42917
imp 42918 89
+ 1028 1
= 42920 1299
imp 42921 89
all 42922
imp 42923 89
+ 2532 1
= 42925 5
imp 42926 89
all 42927
imp 42928 89
= 8 2532
imp 42930 89
all 42931
imp 42932 89
= 1028 1
imp 42933 42934
imp 42929 42935
spec 229 1223 5655
spec 42936 286 42937
= 42754 5
imp 42939 89
all 42940
imp 42941 89
imp 42942 89
imp 42943 42752
spec 1058 286 5655
spec 42944 1223 42945
mp 42662 42946 5655
mp 42924 42938 42947
mp 1304 42948 5655
imp 880 1013
all 42950
all 42951
s 26499
+ 42953 1
= 42954 889
imp 42955 89
all 42956
imp 42957 89
+ 894 26499
= 17 42959
imp 42960 89
all 42961
imp 42962 89
imp 42963 89
imp 42958 42964
imp 42965 89
imp 42966 89
imp 42952 42967
imp 42968 89
imp 42969 89
imp 262 42970
imp 42971 89
imp 42972 89
all 42973
imp 42974 89
imp 42975 89
all 42976
imp 42977 89
imp 42871 42919
imp 1884 42979
= 184 845
imp 42981 89
all 42982
imp 42983 89
imp 42984 89
imp 219 42985
imp 42986 89
imp 42987 89
imp 2135 42988
imp 42989 89
imp 42990 89
all 42991
imp 42992 89
imp 332 42993
imp 2101 42994
imp 42995 89
imp 1258 42996
imp 42997 89
imp 42998 89
imp 2120 42999
imp 43000 89
imp 3965 43001
imp 2101 43002
all 43003
spec 1283 127 5655
spec 43004 6 43005
spec 42980 1223 43006
mp 1063 43007 5655
s 21626
+ 43009 1
= 43010 31951
imp 43011 89
all 43012
imp 43013 89
+ 31956 21626
= 17 43015
imp 43016 89
all 43017
imp 43018 89
imp 43019 89
imp 43014 43020
imp 43021 89
imp 43022 89
imp 42860 43023
imp 43024 89
imp 43025 89
imp 262 43026
imp 43027 89
imp 43028 89
all 43029
imp 43030 89
imp 43031 89
all 43032
imp 43033 89
imp 1120 43034
= 20732 889
imp 43036 89
all 43037
imp 43038 89
+ 894 20730
= 17 43040
imp 43041 89
all 43042
imp 43043 89
imp 43044 89
imp 43039 43045
imp 43046 89
imp 43047 89
imp 40164 43048
imp 43049 89
imp 43050 89
imp 262 43051
imp 43052 89
imp 43053 89
all 43054
imp 43055 89
imp 43056 89
all 43057
imp 43058 89
imp 3965 43059
all 43060
spec 917 127 5655
spec 43061 5 43062
spec 43035 1 43063
mp 1027 43064 5655
mp 42978 43008 43065
subst 42919 1223 286 42949 43066
mp 42884 42885 43067
intro 43068
mp 42855 5655 43069
intro 43070
imp 42743 996
imp 1120 42762
imp 43073 89
imp 43074 89
all 43075
imp 43076 89
imp 42748 43077
imp 1063 43078
imp 43079 89
imp 43072 43080
imp 43081 89
imp 43082 89
imp 1068 43083
imp 43084 89
spec 42853 5 5655
imp 42820 1069
imp 1998 42839
imp 43088 89
imp 43089 89
all 43090
imp 43091 89
imp 42825 43092
imp 1884 43093
imp 43094 89
imp 43087 43095
imp 43096 89
imp 43097 89
imp 1983 43098
imp 43099 89
imp 42758 43100
imp 42752 43101
imp 1120 43102
imp 42825 43103
imp 1884 43104
= 319 28295
imp 43106 89
all 43107
imp 43108 89
= 887 0
imp 43110 996
= 8 20733
imp 43112 89
all 43113
imp 43114 89
s 20733
+ 43116 1
= 43117 845
imp 43118 89
all 43119
imp 43120 89
imp 43121 89
imp 43115 43122
imp 43123 89
imp 43124 89
imp 2135 43125
imp 43126 89
imp 43127 89
all 43128
imp 43129 89
imp 43109 43130
imp 2101 43131
imp 43132 89
imp 43111 43133
imp 43134 89
imp 43135 89
imp 2120 43136
imp 43137 89
imp 42835 43138
imp 42829 43139
imp 3965 43140
imp 43109 43141
imp 2101 43142
all 43143
= 752 845
imp 43145 89
all 43146
imp 43147 89
= 649 998
imp 43149 89
all 43150
imp 43151 89
imp 43152 89
imp 451 43153
imp 43154 89
imp 43155 89
imp 2879 43156
imp 43157 89
imp 43158 89
all 43159
imp 43160 89
imp 580 43161
imp 2626 43162
imp 43163 89
imp 1070 43164
imp 43165 89
imp 43166 89
imp 2865 43167
imp 43168 89
imp 43148 43169
imp 367 43170
imp 5502 43171
imp 580 43172
imp 2626 43173
all 43174
all 43175
spec 1149 127 5655
spec 43176 286 43177
spec 43144 5 43178
spec 43105 1 43179
mp 1063 43180 5655
spec 323 183 5655
mp 42748 43181 43182
mp 1027 43183 5655
= 752 1299
imp 43185 89
all 43186
imp 43187 89
= 25 648
imp 43189 89
all 43190
imp 43191 89
imp 4601 123
imp 43192 43193
spec 140 1 5655
spec 139 183 43195
spec 43194 286 43196
mp 1298 43197 5655
spec 117 183 5655
mp 43188 43198 43199
mp 42655 43184 43200
mp 42661 43201 5655
mp 43085 43086 43202
intro 43203
mp 42855 5655 43204
intro 43205
mp 42662 43071 43206
intro 43207
dne 43208
intro 43209
mp 1304 5655 5655
intro 43211
intro 43212
mp 1306 5655 43213
intro 43214
dne 43215
mp 1304 43210 43216
intro 43217
mp 1298 5655 5655
intro 43219
intro 43220
mp 1306 5655 43221
intro 43222
dne 43223
mp 1298 43218 43224
intro 43225
mp 1307 5655 5655
intro 43227
intro 43228
mp 1309 5655 43229
intro 43230
dne 43231
mp 1307 43226 43232
intro 43233
mp 1027 5655 5655
intro 43235
intro 43236
mp 1309 5655 43237
intro 43238
dne 43239
mp 1027 43234 43240
intro 43241
mp 1310 43242 5655
mp 42855 5655 43243
intro 43244
gen 43245
mp 1312 42819 43246
intro 43247
dne 43248
mp 42778 5655 43249
intro 43250
gen 43251
mp 1323 5655 43252
intro 43253
dne 43254
intro 43255
gen 43256
mp 42683 42742 43257
intro 43258
gen 43259
mp 1327 42645 43260
intro 43261
= 7 962
imp 43263 89
all 43264
imp 43265 89
= 752 283
imp 43267 89
all 43268
imp 43269 89
imp 43270 89
imp 367 43271
imp 43272 89
imp 43273 89
imp 3375 43274
imp 43275 89
imp 43276 89
all 43277
imp 43278 89
imp 328 43279
imp 1063 43280
imp 43281 89
imp 3364 43282
imp 43283 89
imp 43284 89
imp 3363 43285
imp 43286 89
imp 1262 43287
imp 219 43288
imp 1222 43289
imp 328 43290
imp 1063 43291
imp 1914 5010
imp 43293 89
imp 43294 89
all 43295
imp 43296 89
imp 580 43297
imp 1884 43298
imp 43299 89
imp 1070 43300
imp 43301 89
imp 43302 89
imp 3433 43303
imp 43304 89
imp 43270 43305
imp 367 43306
imp 1788 43307
imp 580 43308
imp 1884 43309
all 43310
= 649 845
imp 43312 89
all 43313
imp 43314 89
imp 43315 89
imp 451 43316
imp 43317 89
imp 43318 89
imp 2135 43319
imp 43320 89
imp 43321 89
all 43322
imp 43323 89
imp 580 43324
imp 2101 43325
imp 43326 89
imp 1070 43327
imp 43328 89
imp 43329 89
imp 2120 43330
imp 43331 89
imp 42499 43332
imp 367 43333
imp 3965 43334
imp 580 43335
imp 2101 43336
all 43337
all 43338
spec 1149 17 5655
spec 43339 1 43340
spec 43311 5 43341
spec 43292 1 43342
mp 990 43343 5655
imp 1222 332
imp 1788 332
all 43346
spec 1238 17 5655
mp 580 43348 20674
spec 43347 5 43349
spec 43345 1 43350
mp 875 43351 5655
mp 332 43344 43352
mp 875 43353 5655
mp 107 43354 40717
= 40598 962
imp 43356 89
all 43357
imp 43358 89
spec 40616 1999 40618
mp 40606 43360 40649
= 4402 962
imp 43362 89
all 43363
imp 43364 89
= 40598 163
imp 43366 89
all 43367
imp 43368 89
= 15162 161
imp 43370 89
all 43371
imp 43372 89
imp 22111 40614
imp 43373 43374
spec 40680 70 40681
spec 43375 1999 43376
= 15162 2321
imp 43378 89
all 43379
imp 43380 89
imp 123 43381
imp 328 43382
imp 1063 43383
all 40690
spec 15179 17 15180
spec 43385 1 43386
spec 43384 1 43387
mp 990 43388 5655
mp 332 43389 43352
mp 107 43390 40717
mp 43369 43377 43391
spec 29153 1999 29154
mp 27671 43393 34775
mp 43365 43392 43394
mp 43359 43361 43395
mp 43266 43355 43396
intro 43397
intro 43398
gen 43399
gen 43400
gen 43401
mp 1284 43262 43402
intro 43403
* 648 17
+ 43405 1
= 43406 163
imp 43407 89
all 43408
imp 43409 89
= 1245 43405
imp 43411 89
all 43412
imp 43413 89
= 1799 41118
imp 43415 89
all 43416
imp 43417 89
+ 41118 1
= 43419 5
imp 43420 89
all 43421
imp 43422 89
= 1799 5
imp 43424 89
all 43425
imp 43426 89
imp 43423 43427
imp 43418 43428
= 39745 17
imp 43430 89
all 43431
imp 43432 89
= 39745 5
imp 43434 89
all 43435
imp 43436 89
imp 123 43437
imp 43433 43438
all 43439
s 163
spec 140 43441 5655
spec 43440 10984 43442
spec 43429 70 43443
+ 161 51
+ 43445 1
= 43446 43405
imp 43447 89
all 43448
imp 43449 89
= 1245 43445
imp 43451 89
all 43452
imp 43453 89
+ 1797 51
= 1799 43455
imp 43456 89
all 43457
imp 43458 89
+ 43455 1
= 43460 5
imp 43461 89
all 43462
imp 43463 89
imp 43464 43427
imp 43459 43465
+ 163 51
spec 43440 43467 43442
spec 43466 10984 43468
= 43441 43467
= 1244 1
imp 43471 43427
spec 125 43441 5655
spec 43472 43467 43473
+ 51 962
= 1 43445
= 43445 1
+ 962 51
+ 2537 1
+ 1 2537
= 43479 43480
spec 15 962 5655
spec 43481 51 43482
= 43445 4175
refl 43467
law 43485
subst 43484 163 962 31245 43486
subst 43477 43478 43475 43483 43487
subst 43476 43467 43475 43488 43486
s 962
+ 2537 51
= 1 43491
= 43491 1
+ 962 0
s 43494
+ 2537 0
s 43496
= 43497 208
add0 962
law 43499
refl 43495
law 43501
subst 43498 43494 962 43500 43502
addS 962 0
law 43504
subst 43493 43495 43490 43503 43505
refl 43478
law 43507
subst 43492 43478 43490 43506 43508
= 1244 208
refl 43441
law 43511
subst 43510 163 962 31245 43512
subst 43471 43490 43478 43509 43513
subst 43471 43478 43475 43483 43514
subst 43471 43475 43467 43489 43515
mp 43470 43474 43516
mp 43454 43469 43517
+ 161 17
+ 43519 1
= 43520 43405
imp 43521 89
all 43522
imp 43523 89
= 43446 43519
imp 43525 89
all 43526
imp 43527 89
+ 1797 127
= 43460 43529
imp 43530 89
all 43531
imp 43532 89
+ 43529 1
= 43534 5
imp 43535 89
all 43536
imp 43537 89
imp 43538 43464
imp 43533 43539
+ 4899 51
+ 43541 1
= 43542 17
imp 43543 89
all 43544
imp 43545 89
= 43542 5
imp 43547 89
all 43548
imp 43549 89
imp 123 43550
imp 43546 43551
all 43552
+ 163 5
spec 140 43467 5655
spec 43553 43554 43555
spec 43540 10984 43556
= 162 161
imp 43558 89
all 43559
imp 43560 89
= 4977 1797
imp 43562 89
all 43563
imp 43564 89
+ 1797 5
= 43460 43566
imp 43567 89
all 43568
imp 43569 89
imp 332 43570
imp 43565 43571
= 4900 4899
imp 43573 89
all 43574
imp 43575 89
+ 4899 17
+ 43577 1
= 43578 23505
imp 43579 89
all 43580
imp 43581 89
imp 123 43582
imp 43576 43583
all 43584
= 17717 127
imp 43586 89
all 43587
imp 43588 89
+ 23506 1
= 43590 150
imp 43591 89
all 43592
imp 43593 89
imp 123 43594
imp 43589 43595
all 43596
all 43597
spec 159 163 5655
spec 43598 163 43599
spec 43585 51 43600
spec 43572 5 43601
spec 107 163 5655
mp 43561 43602 43603
mp 328 43604 5655
mp 43528 43557 43605
= 43554 10984
= 43519 1
imp 43608 43538
spec 125 43554 5655
spec 43609 10984 43610
+ 5 962
= 1 43405
= 43405 1
* 21295 5
* 16556 17
= 43616 1
+ 248 163
+ 15160 161
= 43619 1
+ 5 163
+ 17 161
= 43622 25
refl 43621
law 43624
subst 43623 163 962 31245 43625
+ 1 161
= 43619 43627
spec 56 5 5655
refl 43618
law 43630
subst 43628 248 5 43629 43631
subst 43620 43621 43612 43626 43632
* 16556 1
+ 55 1706
= 43634 43635
spec 26233 127 26234
spec 43636 5 43637
subst 43617 43618 43612 43633 43638
= 43405 1999
refl 10984
law 43641
subst 43640 386 21295 21352 43642
subst 43614 43615 43612 43639 43643
subst 43613 10984 43612 43644 43642
+ 962 5
spec 43481 5 43482
= 43519 42
refl 43554
law 43649
subst 43648 163 962 31245 43650
subst 43608 43646 43612 43647 43651
subst 43608 43612 10984 43645 43652
mp 43607 43611 43653
mp 43524 43606 43654
mp 43450 43518 43655
mp 43414 43444 43656
= 43419 2321
imp 43658 89
all 43659
imp 43660 89
imp 136 43661
imp 5379 43662
* 876 17
+ 43664 1
= 43665 2289
imp 43666 89
all 43667
imp 43668 89
imp 123 43669
imp 5661 43670
all 43671
+ 29494 1
= 43673 163
imp 43674 89
all 43675
imp 43676 89
imp 123 43677
imp 20838 43678
all 43679
all 43680
spec 172 386 5655
spec 43681 17 43682
spec 43672 5 43683
spec 43663 1 43684
mp 1243 43685 5655
mp 123 43686 5655
mp 43410 43657 43687
intro 43688
intro 43689
intro 43690
gen 43691
gen 43692
gen 43693
gen 43694
mp 1256 43404 43695
intro 43696
imp 1208 332
all 43698
imp 1236 43699
all 43700
imp 1180 332
all 43702
ind 1236
imp 961 1181
spec 1183 5 5655
spec 43705 1 43706
mp 1180 43707 5655
subst 1373 1 51 43708 7299
spec 107 51 5655
subst 332 51 1 43709 43710
intro 43711
gen 43712
mp 43703 43704 43713
= 5 3968
imp 43715 89
imp 3375 43716
imp 43717 89
imp 43718 89
all 43719
imp 43720 89
imp 40100 43721
imp 39686 89
imp 39509 43723
all 43724
spec 1233 17 5655
spec 43725 5 43726
spec 43722 1 43727
mp 1208 43728 5655
mp 1224 5655 5655
intro 43730
intro 43731
mp 1226 5655 43732
intro 43733
dne 43734
subst 1381 5 1223 43735 7496
spec 339 1 5655
spec 338 127 43737
imp 3375 332
spec 43739 1 5655
mp 1222 5655 5655
intro 43741
intro 43742
mp 1226 5655 43743
intro 43744
dne 43745
mp 1222 43740 43746
mp 332 43738 43747
mp 447 43748 5655
subst 332 1223 5 43736 43749
mp 328 5655 43750
intro 43751
gen 43752
mp 1229 43729 43753
intro 43754
dne 43755
intro 43756
gen 43757
intro 43758
gen 43759
mp 43701 43714 43760
intro 43761
gen 43762
mp 1239 43697 43763
intro 43764
imp 40141 89
= 127 20718
imp 43767 89
imp 1957 43768
imp 43769 89
imp 43770 89
all 43771
imp 43772 89
= 142 27016
imp 43774 89
imp 3635 43775
imp 43776 89
imp 43777 89
all 43778
imp 43779 89
spec 43778 1 5655
= 599 1082
imp 43782 89
all 43783
imp 43784 89
imp 43785 89
imp 1081 43786
imp 43787 89
imp 32306 43788
imp 1563 43789
all 43790
all 43791
imp 43792 32330
imp 43793 89
imp 43794 89
imp 32299 43795
imp 43796 89
imp 43797 89
all 43798
imp 43799 89
spec 1955 17 5655
= 1000 32354
imp 43802 89
all 43803
imp 43804 89
+ 32359 998
= 282 43806
imp 43807 89
all 43808
imp 43809 89
imp 43810 89
imp 43805 43811
imp 43812 89
imp 834 43813
imp 1074 43814
all 43815
all 43816
imp 43817 32269
imp 43818 89
imp 43819 89
imp 32352 43820
imp 43821 89
spec 43798 5 5655
= 1077 32398
imp 43824 89
all 43825
imp 43826 89
+ 32403 1075
= 599 43828
imp 43829 89
all 43830
imp 43831 89
imp 43832 89
imp 43827 43833
imp 43834 89
imp 32395 43835
imp 32382 43836
= 1887 32415
imp 43838 89
all 43839
imp 43840 89
+ 32420 1885
= 606 43842
imp 43843 89
all 43844
imp 43845 89
imp 43846 89
imp 43841 43847
imp 43848 89
imp 615 43849
imp 20764 43850
all 43851
spec 43852 5 5655
spec 43837 1 43853
mp 31946 43854 32444
mp 834 43855 5655
intro 43856
intro 43857
gen 43858
gen 43859
mp 43817 5655 43860
mp 32268 43861 5655
intro 43862
mp 43819 32378 43863
intro 43864
mp 43822 43823 43865
intro 43866
mp 43800 43801 43867
intro 43868
mp 1957 5655 43869
= 1153 32463
imp 43871 89
all 43872
imp 43873 89
+ 32468 1151
= 127 43875
imp 43876 89
all 43877
imp 43878 89
imp 43879 89
imp 43874 43880
imp 43881 89
spec 32517 20718 32586
mp 32488 43883 5655
= 847 32490
imp 43885 89
all 43886
imp 43887 89
+ 32495 845
= 142 43889
imp 43890 89
all 43891
imp 43892 89
imp 43893 89
imp 43888 43894
imp 43895 89
imp 32603 43896
imp 28288 43897
imp 31946 43814
all 43899
spec 43900 142 5655
spec 43898 1 43901
mp 28284 43902 28293
mp 32268 43903 5655
mp 43882 43884 43904
mp 43767 43870 43905
intro 43906
mp 43770 43781 43907
intro 43908
mp 43780 5655 43909
intro 43910
gen 43911
mp 32270 32284 43912
intro 43913
dne 43914
intro 43915
mp 1198 5655 32639
intro 43917
dne 43918
mp 1196 43916 43919
intro 43920
mp 883 5655 5655
intro 43922
intro 43923
mp 1198 5655 43924
intro 43925
dne 43926
mp 883 43921 43927
intro 43928
mp 1199 5655 5655
intro 43930
intro 43931
mp 1201 5655 43932
intro 43933
dne 43934
mp 1199 43929 43935
intro 43936
mp 1201 5655 32663
intro 43938
dne 43939
mp 262 43937 43940
intro 43941
mp 1202 43942 5655
mp 43773 5655 43943
intro 43944
gen 43945
mp 1204 5655 43946
intro 43947
dne 43948
mp 43766 5655 43949
intro 43950
gen 43951
mp 1207 5655 43952
intro 43953
dne 43954
intro 43955
gen 43956
gen 43957
gen 43958
mp 1234 43765 43959
intro 43960
mp 1170 5655 32774
intro 43962
dne 43963
mp 949 32771 43964
intro 43965
mp 1169 5655 5655
intro 43967
intro 43968
mp 1170 5655 43969
intro 43970
dne 43971
mp 1169 43966 43972
intro 43973
mp 1171 5655 5655
intro 43975
intro 43976
mp 1173 5655 43977
intro 43978
dne 43979
mp 1171 43974 43980
intro 43981
mp 1173 5655 32663
intro 43983
dne 43984
mp 262 43982 43985
intro 43986
mp 1174 43987 5655
mp 32688 5655 43988
intro 43989
gen 43990
mp 1176 5655 43991
intro 43992
dne 43993
mp 32687 5655 43994
intro 43995
gen 43996
mp 1179 5655 43997
intro 43998
dne 43999
intro 44000
gen 44001
gen 44002
mp 1184 43961 44003
intro 44004
imp 7662 1288
imp 1884 44006
spec 27428 127 27429
spec 44007 51 44008
mp 1063 44009 5655
mp 1067 44010 5655
mp 27422 27423 44011
intro 44012
dne 44013
intro 44014
mp 1068 5655 44015
spec 20669 0 20670
mp 580 44017 5655
imp 17678 722
spec 125 17 5655
spec 44019 0 44020
mp 1069 44021 5655
mp 37435 44018 44022
mp 1337 42623 44023
intro 44024
dne 44025
intro 44026
mp 1070 5655 44027
spec 1131 1 5655
mp 367 5655 5655
mp 1032 44030 5655
intro 44031
mp 1035 43235 44032
intro 44033
mp 1038 44029 44034
intro 44035
intro 44036
intro 44037
mp 1135 44028 44038
intro 44039
mp 1138 44016 44040
intro 44041
intro 44042
intro 44043
intro 44044
intro 44045
intro 44046
gen 44047
gen 44048
gen 44049
gen 44050
mp 1150 44005 44051
intro 44052
mp 201 5655 22239
intro 44054
dne 44055
intro 44056
gen 44057
gen 44058
mp 1059 44053 44059
intro 44060
mp 1046 5655 5655
intro 44062
intro 44063
mp 1048 5655 44064
intro 44065
dne 44066
mp 1043 5655 5655
intro 44068
intro 44069
mp 1045 44067 44070
intro 44071
dne 44072
mp 990 44073 5655
mp 328 44074 5655
intro 44075
intro 44076
intro 44077
gen 44078
gen 44079
gen 44080
mp 1055 44061 44081
intro 44082
imp 1169 306
imp 44084 89
imp 44085 89
imp 262 44086
imp 44087 89
imp 44088 89
all 44089
imp 44090 89
imp 44091 89
all 44092
imp 44093 89
= 7 15160
imp 44095 89
all 44096
imp 44097 89
imp 44098 89
imp 332 44099
imp 44100 89
imp 44101 89
imp 44094 44102
imp 44103 89
spec 973 51 5655
spec 317 5 5655
mp 44094 5655 44106
mp 332 5655 5655
= 1 15160
refl 248
law 44110
subst 44109 248 5 43629 44111
subst 201 5 248 44112 5655
mp 44098 44108 44113
intro 44114
mp 44101 44107 44115
intro 44116
mp 44104 44105 44117
intro 44118
intro 44119
intro 44120
mp 977 36125 44121
intro 44122
mp 980 42600 44123
intro 44124
intro 44125
gen 44126
gen 44127
mp 986 44083 44128
intro 44129
imp 1208 89
all 44131
imp 44132 89
imp 921 44133
all 44134
imp 1180 89
all 44136
imp 44137 89
ind 921
spec 44136 51 5655
mp 317 44140 26734
intro 44141
mp 44138 44139 44142
imp 40100 89
all 44144
imp 44145 89
spec 44144 1999 5655
= 42954 31951
imp 44148 89
all 44149
imp 44150 89
+ 31956 26499
= 17 44152
imp 44153 89
all 44154
imp 44155 89
imp 44156 89
imp 44151 44157
imp 44158 89
imp 44159 89
imp 40078 44160
imp 44161 89
imp 44162 89
imp 262 44163
imp 44164 89
imp 44165 89
all 44166
imp 44167 89
imp 44168 89
all 44169
imp 44170 89
imp 1222 44171
= 43010 889
imp 44173 89
all 44174
imp 44175 89
+ 894 21626
= 17 44177
imp 44178 89
all 44179
imp 44180 89
imp 44181 89
imp 44176 44182
imp 44183 89
imp 44184 89
imp 39498 44185
imp 44186 89
imp 44187 89
imp 262 44188
imp 44189 89
imp 44190 89
all 44191
imp 44192 89
imp 44193 89
all 44194
imp 44195 89
imp 1788 44196
all 44197
spec 917 17 5655
spec 44198 5 44199
spec 44172 1 44200
mp 875 44201 5655
mp 914 44147 44202
intro 44203
mp 44146 5655 44204
intro 44205
gen 44206
mp 920 5655 44207
intro 44208
dne 44209
intro 44210
gen 44211
mp 44135 44143 44212
gen 44213
mp 923 44130 44214
intro 44215
s 4063
+ 44217 1
= 44218 31951
imp 44219 89
all 44220
imp 44221 89
+ 31956 4063
= 17 44223
imp 44224 89
all 44225
imp 44226 89
imp 44227 89
imp 44222 44228
imp 44229 89
imp 44230 89
imp 40078 44231
imp 44232 89
imp 44233 89
imp 262 44234
imp 44235 89
imp 44236 89
all 44237
imp 44238 89
imp 44239 89
all 44240
imp 44241 89
s 26744
+ 44243 1
= 44244 20735
imp 44245 89
all 44246
imp 44247 89
+ 20740 26744
= 17 44249
imp 44250 89
all 44251
imp 44252 89
imp 44253 89
imp 44248 44254
imp 44255 89
imp 44256 89
imp 40144 44257
imp 44258 89
imp 44259 89
imp 262 44260
imp 44261 89
imp 44262 89
all 44263
imp 44264 89
imp 44265 89
all 44266
imp 44267 89
imp 44256 41233
imp 44269 89
imp 44270 89
all 44271
imp 44272 89
imp 44273 89
all 44274
spec 41253 2537 41279
s 26769
+ 44277 1
= 44278 20773
imp 44279 89
all 44280
imp 44281 89
+ 20778 26769
= 17 44283
imp 44284 89
all 44285
imp 44286 89
imp 44287 89
imp 44282 44288
imp 44289 89
imp 44290 89
imp 40206 44291
imp 44292 89
imp 44293 89
imp 262 44294
imp 44295 89
imp 44296 89
all 44297
imp 44298 89
imp 44299 89
all 44300
imp 44301 89
imp 3671 2076
all 44303
all 44304
s 26903
+ 44306 1
= 44307 3677
imp 44308 89
all 44309
imp 44310 89
+ 3682 26903
= 17 44312
imp 44313 89
all 44314
imp 44315 89
imp 44316 89
imp 44311 44317
imp 44318 89
imp 44319 89
imp 44305 44320
imp 44321 89
imp 44322 89
imp 262 44323
imp 44324 89
imp 44325 89
all 44326
imp 44327 89
imp 44328 89
all 44329
imp 44330 89
= 282 1892
imp 44332 89
all 44333
imp 44334 89
imp 44335 89
imp 1891 44336
imp 44337 89
imp 32277 44338
imp 20764 44339
all 44340
all 44341
= 127 44283
imp 44343 89
all 44344
imp 44345 89
imp 44346 89
imp 44282 44347
imp 44348 89
imp 44349 89
imp 44342 44350
imp 44351 89
imp 44352 89
imp 41341 44353
imp 44354 89
imp 44355 89
all 44356
imp 44357 89
spec 44329 5 5655
spec 44356 1 5655
= 1077 41413
imp 44361 89
all 44362
imp 44363 89
+ 41418 1075
= 599 44365
imp 44366 89
all 44367
imp 44368 89
imp 44369 89
imp 44364 44370
imp 44371 89
spec 41467 27133 41471
mp 41431 44373 41480
= 1887 41437
imp 44375 89
all 44376
imp 44377 89
+ 41442 1885
= 606 44379
imp 44380 89
all 44381
imp 44382 89
imp 44383 89
imp 44378 44384
imp 44385 89
imp 41496 44386
imp 19885 44387
= 2063 41512
imp 44389 89
all 44390
imp 44391 89
+ 41517 2061
= 777 44393
imp 44394 89
all 44395
imp 44396 89
imp 44397 89
imp 44392 44398
imp 44399 89
imp 786 44400
imp 1528 44401
all 44402
spec 44403 5 5655
spec 44388 1 44404
mp 1563 44405 5655
mp 41228 44406 41690
mp 44372 44374 44407
intro 44408
mp 1563 44409 41705
mp 1089 5655 44410
intro 44411
* 17 1524
s 44413
+ 44414 1
= 44415 41713
imp 44416 89
all 44417
imp 44418 89
+ 41718 44413
= 282 44420
imp 44421 89
all 44422
imp 44423 89
imp 44424 89
imp 44419 44425
imp 44426 89
= 1887 41730
imp 44428 89
all 44429
imp 44430 89
+ 41735 1885
= 282 44432
imp 44433 89
all 44434
imp 44435 89
imp 44436 89
imp 44431 44437
imp 44438 89
subst 44439 599 1 41926 5655
subst 44427 606 5 41727 44440
mp 1089 5655 44441
intro 44442
mp 41411 44412 44443
intro 44444
dne 44445
intro 44446
intro 44447
gen 44448
gen 44449
mp 40144 5655 44450
mp 44256 44451 5655
intro 44452
mp 44259 41409 44453
intro 44454
mp 44262 44360 44455
intro 44456
mp 44358 44359 44457
intro 44458
intro 44459
mp 44269 5655 41950
intro 44461
dne 44462
mp 41232 44460 44463
intro 44464
mp 44256 5655 5655
intro 44466
intro 44467
mp 44269 5655 44468
intro 44469
dne 44470
mp 44256 44465 44471
intro 44472
mp 44270 44473 5655
mp 44331 5655 44474
intro 44475
gen 44476
mp 44272 5655 44477
intro 44478
dne 44479
mp 44302 5655 44480
intro 44481
gen 44482
mp 44275 44276 44483
intro 44484
dne 44485
intro 44486
mp 865 5655 41980
intro 44488
dne 44489
mp 766 44487 44490
intro 44491
mp 863 5655 5655
intro 44493
intro 44494
mp 865 5655 44495
intro 44496
dne 44497
mp 863 44492 44498
intro 44499
mp 866 5655 5655
intro 44501
intro 44502
mp 868 5655 44503
intro 44504
dne 44505
mp 866 44500 44506
intro 44507
mp 868 5655 32663
intro 44509
dne 44510
mp 262 44508 44511
intro 44512
mp 869 44513 5655
mp 44268 5655 44514
intro 44515
gen 44516
mp 871 5655 44517
intro 44518
dne 44519
mp 44242 5655 44520
intro 44521
gen 44522
mp 874 5655 44523
intro 44524
dne 44525
intro 44526
gen 44527
gen 44528
gen 44529
mp 918 44216 44530
intro 44531
s 26123
= 7 44533
imp 44534 89
all 44535
imp 44536 89
* 1 44533
+ 44538 5
= 777 44539
imp 44540 89
all 44541
imp 44542 89
imp 44543 89
imp 44537 44544
imp 44545 89
imp 44546 89
all 44547
imp 819 89
all 44549
imp 44550 89
= 1524 274
imp 44552 89
all 44553
imp 44554 89
imp 44555 89
imp 272 44556
imp 44557 89
imp 44558 89
all 44559
imp 44560 89
all 44561
spec 423 599 5655
spec 44562 282 44563
spec 44551 5 44564
= 184 44533
imp 44566 89
all 44567
imp 44568 89
+ 44538 17
= 777 44570
imp 44571 89
all 44572
imp 44573 89
imp 44574 89
imp 44569 44575
imp 44576 89
* 648 777
s 44578
= 7 44579
imp 44580 89
all 44581
imp 44582 89
* 1 44579
+ 44584 5
= 810 44585
imp 44586 89
all 44587
imp 44588 89
imp 44589 89
imp 44583 44590
imp 44591 89
* 648 599
s 44593
= 184 44594
imp 44595 89
all 44596
imp 44597 89
* 1 44594
+ 44599 17
= 606 44600
imp 44601 89
all 44602
imp 44603 89
imp 44604 89
imp 44598 44605
imp 44606 89
= 7 44594
imp 44608 89
all 44609
imp 44610 89
+ 44599 5
= 606 44612
imp 44613 89
all 44614
imp 44615 89
imp 44616 89
imp 44611 44617
imp 44618 89
imp 44619 119
imp 44607 44620
* 650 606
s 44622
= 184 44623
imp 44624 89
all 44625
imp 44626 89
* 1 44623
+ 44628 17
= 777 44629
imp 44630 89
all 44631
imp 44632 89
imp 44633 89
imp 44627 44634
imp 44635 89
= 7 44623
imp 44637 89
all 44638
imp 44639 89
+ 44628 5
= 777 44641
imp 44642 89
all 44643
imp 44644 89
imp 44645 89
imp 44640 44646
imp 44647 89
imp 44648 119
imp 44636 44649
all 44650
* 386 777
s 44652
= 184 44653
imp 44654 89
all 44655
imp 44656 89
* 1 44653
+ 44658 17
= 810 44659
imp 44660 89
all 44661
imp 44662 89
imp 44663 89
imp 44657 44664
imp 44665 89
= 7 44653
imp 44667 89
all 44668
imp 44669 89
+ 44658 5
= 810 44671
imp 44672 89
all 44673
imp 44674 89
imp 44675 89
imp 44670 44676
imp 44677 89
imp 44678 119
imp 44666 44679
all 44680
all 44681
= 1524 549
imp 44683 89
all 44684
imp 44685 89
imp 44686 89
imp 547 44687
imp 44688 89
= 1524 704
imp 44690 89
all 44691
imp 44692 89
imp 44693 89
imp 703 44694
imp 44695 89
imp 44696 119
imp 44689 44697
all 44698
all 44699
all 44700
spec 717 282 5655
spec 44701 142 44702
spec 44682 17 44703
spec 44651 1 44704
spec 44621 5 44705
= 649 282
imp 44707 89
all 44708
imp 44709 89
imp 44592 44619
imp 44710 44711
imp 770 41558
all 44713
spec 44714 17 5655
spec 44712 1 44715
mp 20563 44716 5655
mp 44546 44717 5655
mp 32395 44706 44718
mp 32559 44719 5655
subst 44592 1 5 44720 5655
mp 44577 5655 44721
intro 44722
gen 44723
mp 44548 44565 44724
intro 44725
dne 44726
intro 44727
intro 44728
intro 44729
gen 44730
gen 44731
gen 44732
gen 44733
gen 44734
gen 44735
gen 44736
mp 844 44532 44737
intro 44738
imp 451 371
imp 332 44740
all 44741
+ 11658 1
= 44743 5
imp 44744 89
all 44745
imp 44746 89
imp 44747 89
imp 44742 44748
imp 44749 89
imp 44750 89
imp 332 44751
imp 44752 89
imp 44753 89
all 44754
+ 18678 1
= 44756 5
imp 44757 89
all 44758
imp 44759 89
imp 44760 89
imp 374 44761
imp 44762 89
imp 44763 89
imp 332 44764
imp 44765 89
imp 44766 89
all 44767
imp 44768 89
spec 384 128 5655
spec 44769 5 44770
imp 819 281
imp 1074 44772
all 44773
all 44774
imp 44775 89
imp 1756 44776
imp 44777 89
imp 44778 89
all 44779
imp 44780 89
imp 44781 89
all 44782
imp 44783 89
imp 786 737
imp 770 44785
all 44786
all 44787
imp 44788 89
all 44789
imp 4576 371
imp 332 44791
all 44792
imp 819 737
imp 1074 44794
all 44795
all 44796
imp 44797 89
all 44798
imp 44799 89
imp 11051 44800
imp 44793 44801
imp 332 44802
imp 41557 737
imp 598 44804
all 44805
all 44806
imp 44807 89
all 44808
imp 44809 89
imp 21238 44810
imp 374 44811
imp 332 44812
all 44813
= 1471 608
imp 44815 89
all 44816
imp 44817 89
imp 44818 89
imp 605 44819
imp 44820 89
imp 44821 737
imp 598 44822
all 44823
all 44824
imp 44825 89
all 44826
imp 44827 89
imp 14079 44828
imp 374 44829
imp 332 44830
all 44831
all 44832
spec 750 142 5655
spec 44833 127 44834
spec 44814 17 44835
spec 44803 1 44836
mp 332 44837 5655
mp 44742 44838 5655
= 1978 11658
imp 44840 89
all 44841
imp 44842 89
= 2053 18678
imp 44844 89
all 44845
imp 44846 89
imp 44760 11051
imp 44847 44848
imp 123 21238
imp 38099 44850
all 44851
spec 140 142 5655
spec 44852 16432 44853
spec 44849 1 44854
= 16432 16432
spec 44841 5 5655
refl 16432
law 44858
mp 44856 44857 44859
intro 44860
mp 44843 44855 44861
mp 44747 44862 5655
mp 7662 44839 44863
imp 41557 281
imp 1563 44865
all 44866
all 44867
imp 44868 89
imp 4048 44869
imp 44870 89
imp 44871 89
all 44872
imp 44873 89
imp 44874 89
all 44875
imp 44876 89
= 649 41119
imp 44878 89
all 44879
imp 44880 89
* 1 41119
+ 44882 142
= 5 44883
imp 44884 89
all 44885
imp 44886 89
imp 44887 89
imp 44881 44888
imp 44889 89
= 142 41221
imp 44891 89
all 44892
imp 44893 89
imp 44894 89
imp 41219 44895
imp 44896 89
= 127 41221
imp 44898 89
all 44899
imp 44900 89
imp 44901 89
imp 41219 44902
imp 44903 89
imp 44897 44904
imp 1074 44905
all 44906
all 44907
imp 44908 89
imp 44890 44909
imp 44910 89
imp 44911 89
all 44912
imp 4576 503
imp 332 44914
all 44915
imp 4936 584
imp 332 44917
all 44918
* 876 142
s 44920
= 184 44921
imp 44922 89
all 44923
imp 44924 89
* 1 44921
+ 44926 17
= 5 44927
imp 44928 89
all 44929
imp 44930 89
imp 44931 89
imp 44925 44932
imp 44933 89
= 282 608
imp 44935 89
all 44936
imp 44937 89
imp 44938 89
imp 605 44939
imp 44940 89
imp 44941 622
imp 1563 44942
all 44943
all 44944
imp 44945 89
imp 44934 44946
imp 44947 89
imp 44948 89
all 44949
imp 44950 89
imp 367 44951
imp 44919 44952
imp 580 44953
imp 367 455
imp 332 44955
all 44956
= 5 32552
imp 44958 89
all 44959
imp 44960 89
imp 44961 89
imp 32551 44962
imp 44963 89
= 599 779
imp 44965 89
all 44966
imp 44967 89
imp 44968 89
imp 776 44969
imp 44970 89
= 127 779
imp 44972 89
all 44973
imp 44974 89
imp 44975 89
imp 776 44976
imp 44977 89
imp 44971 44978
imp 598 44979
all 44980
all 44981
imp 44982 89
imp 44964 44983
imp 44984 89
imp 44985 89
all 44986
imp 44987 89
imp 451 44988
imp 44957 44989
imp 447 44990
all 44991
spec 638 1 5655
spec 637 5 44993
spec 44992 127 44994
spec 44954 17 44995
mp 328 44996 5655
mp 44916 44997 5655
= 44756 17
imp 44999 89
all 45000
imp 45001 89
= 128 18678
imp 45003 89
all 45004
imp 45005 89
= 143 18460
imp 45007 89
all 45008
imp 45009 89
= 18461 5
imp 45011 89
all 45012
imp 45013 89
imp 45014 722
imp 45010 45015
spec 20525 11658 20526
spec 45016 5 45017
= 26792 11658
spec 45004 282 5655
spec 8097 282 8098
mp 45019 45020 45021
intro 45022
mp 45006 45018 45023
mp 45002 45024 5655
mp 132 44998 45025
imp 41580 281
imp 1926 45027
all 45028
all 45029
imp 45030 89
imp 26980 45031
imp 45032 89
imp 45033 89
all 45034
imp 45035 89
imp 45036 89
all 45037
imp 45038 89
spec 45037 1 5655
imp 819 44904
imp 1074 45041
all 45042
all 45043
imp 45044 89
imp 44890 45045
imp 45046 89
spec 44872 17 5655
mp 44890 5655 5655
= 282 41489
imp 45050 89
all 45051
imp 45052 89
imp 45053 89
imp 41487 45054
imp 45055 89
= 142 41489
imp 45057 89
all 45058
imp 45059 89
imp 45060 89
imp 41487 45061
imp 45062 89
imp 45056 45063
imp 19865 45064
= 282 779
imp 45066 89
all 45067
imp 45068 89
imp 45069 89
imp 776 45070
imp 45071 89
imp 44971 45072
imp 1926 45073
all 45074
spec 45075 5 5655
spec 45065 1 45076
mp 1074 45077 5655
* 386 810
s 45079
= 7 45080
imp 45081 89
all 45082
imp 45083 89
* 1 45080
+ 45085 5
= 1524 45086
imp 45087 89
all 45088
imp 45089 89
imp 45090 89
imp 45084 45091
imp 45092 89
imp 45093 45056
imp 19865 45094
imp 41580 44971
imp 1926 45096
all 45097
spec 45098 5 5655
spec 45095 1 45099
mp 1074 45100 5655
mp 819 45101 5655
mp 44897 45078 45102
intro 45103
intro 45104
gen 45105
gen 45106
mp 45044 45049 45107
intro 45108
mp 45047 45048 45109
intro 45110
mp 44874 45040 45111
intro 45112
intro 45113
mp 44908 5655 5655
intro 45115
intro 45116
mp 44910 5655 45117
intro 45118
dne 45119
mp 44908 45114 45120
intro 45121
intro 45049
intro 45123
mp 44910 5655 45124
intro 45125
dne 45126
mp 44890 45122 45127
intro 45128
mp 44911 45129 5655
mp 45039 5655 45130
intro 45131
gen 45132
mp 44913 45026 45133
intro 45134
dne 45135
mp 44877 5655 45136
intro 45137
gen 45138
mp 44790 44864 45139
intro 45140
dne 45141
intro 45142
mp 44747 5655 5655
intro 45144
intro 45145
mp 44749 5655 45146
intro 45147
dne 45148
mp 44747 45143 45149
intro 45150
mp 44742 5655 5655
intro 45152
intro 45153
mp 44749 5655 45154
intro 45155
dne 45156
mp 44742 45151 45157
intro 45158
mp 44750 5655 5655
intro 45160
intro 45161
mp 44752 5655 45162
intro 45163
dne 45164
mp 44750 45159 45165
intro 45166
intro 44108
intro 45168
mp 44752 5655 45169
intro 45170
dne 45171
mp 332 45167 45172
intro 45173
mp 44753 45174 5655
mp 44784 5655 45175
intro 45176
gen 45177
mp 44755 44771 45178
intro 45179
dne 45180
gen 45181
gen 45182
gen 45183
gen 45184
mp 803 44739 45185
intro 45186
imp 786 44904
imp 2471 45188
all 45189
all 45190
imp 45191 89
all 45192
imp 45193 89
imp 367 45194
all 45195
spec 45195 5 5655
mp 35182 45197 35200
intro 45198
= 184 648
imp 45200 89
all 45201
imp 45202 89
imp 45203 45188
all 45204
all 45205
imp 45206 89
all 45207
imp 45208 89
imp 510 45209
imp 45195 45210
all 45211
imp 266 738
all 45213
all 45214
imp 45215 89
all 45216
imp 45217 89
imp 42186 45218
ind 45195
= 0 274
imp 45221 89
all 45222
imp 45223 89
imp 45224 89
imp 272 45225
imp 45226 89
imp 41228 45227
imp 266 45228
all 45229
all 45230
spec 45216 0 5655
mp 45231 45232 42204
intro 45233
intro 45234
mp 45219 45220 45235
= 184 650
imp 45237 89
all 45238
imp 45239 89
imp 819 622
imp 45240 45241
all 45242
all 45243
imp 45244 89
all 45245
imp 45246 89
imp 41496 89
all 45248
imp 786 89
all 45250
imp 45251 89
= 810 274
imp 45253 89
all 45254
imp 45255 89
imp 45256 89
imp 272 45257
imp 45258 89
imp 45259 89
all 45260
imp 45261 89
all 45262
spec 423 282 5655
spec 45263 142 45264
spec 45252 5 45265
imp 41557 44978
imp 880 45267
all 45268
all 45269
imp 45270 89
all 45271
imp 45272 89
* 648 282
s 45274
= 184 45275
imp 45276 89
all 45277
imp 45278 89
* 1 45275
+ 45280 17
= 5 45281
imp 45282 89
all 45283
imp 45284 89
imp 45285 89
imp 45279 45286
imp 45287 89
imp 45072 44978
imp 770 45289
all 45290
all 45291
imp 45292 89
imp 45288 45293
imp 45294 89
imp 45295 89
all 45296
imp 4576 2522
imp 332 45298
all 45299
* 650 599
s 45301
= 184 45302
imp 45303 89
all 45304
imp 45305 89
* 1 45302
+ 45307 17
= 5 45308
imp 45309 89
all 45310
imp 45311 89
imp 45312 89
imp 45306 45313
imp 45314 89
= 599 812
imp 45316 89
all 45317
imp 45318 89
imp 45319 89
imp 809 45320
imp 45321 89
= 127 812
imp 45323 89
all 45324
imp 45325 89
imp 45326 89
imp 809 45327
imp 45328 89
imp 45322 45329
imp 1074 45330
all 45331
all 45332
imp 45333 89
imp 45315 45334
imp 45335 89
imp 45336 89
all 45337
imp 45338 89
imp 4576 45339
imp 45300 45340
imp 4563 45341
imp 367 2912
imp 332 45343
all 45344
= 5 44570
imp 45346 89
all 45347
imp 45348 89
imp 45349 89
imp 44569 45350
imp 45351 89
= 606 41550
imp 45353 89
all 45354
imp 45355 89
imp 45356 89
imp 41548 45357
imp 45358 89
= 127 41550
imp 45360 89
all 45361
imp 45362 89
imp 45363 89
imp 41548 45364
imp 45365 89
imp 45359 45366
imp 598 45367
all 45368
all 45369
imp 45370 89
imp 45352 45371
imp 45372 89
imp 45373 89
all 45374
imp 45375 89
imp 4936 45376
imp 45345 45377
imp 4894 45378
all 45379
= 777 608
imp 45381 89
all 45382
imp 45383 89
imp 45384 89
imp 605 45385
imp 45386 89
imp 45387 622
imp 598 45388
all 45389
all 45390
imp 45391 89
imp 594 45392
imp 45393 89
imp 45394 89
all 45395
imp 45396 89
imp 367 45397
imp 587 45398
imp 580 45399
all 45400
all 45401
spec 638 5 5655
spec 45402 127 45403
spec 45380 17 45404
spec 45342 1 45405
mp 447 45406 5655
imp 6340 2522
imp 332 45408
spec 45409 1 5655
mp 332 45410 5655
= 143 599
imp 45412 89
all 45413
imp 45414 89
imp 7662 123
imp 7387 45416
spec 139 127 43195
spec 45417 282 45418
mp 451 45419 5655
mp 45415 45420 5655
mp 4936 45411 45421
intro 45422
intro 45423
gen 45424
mp 458 45407 45425
= 2640 142
imp 45427 89
all 45428
imp 45429 89
imp 14079 123
imp 41697 45431
spec 139 599 43195
spec 45432 127 45433
* 648 606
s 45435
= 7 45436
imp 45437 89
all 45438
imp 45439 89
* 1 45436
+ 45441 5
= 777 45442
imp 45443 89
all 45444
imp 45445 89
imp 45446 89
imp 45440 45447
imp 45448 89
imp 45449 4841
imp 819 6600
all 45451
imp 44558 6748
all 45453
all 45454
spec 643 599 5655
spec 45455 282 45456
spec 45452 17 45457
spec 45450 1 45458
mp 41496 45459 5655
mp 6340 45434 45460
mp 45430 45461 5655
mp 451 45426 45462
imp 41580 45329
imp 31946 45464
all 45465
all 45466
imp 45467 89
all 45468
imp 45469 89
spec 45468 1 5655
imp 23469 89
= 752 606
imp 45473 89
all 45474
imp 45475 89
= 599 44671
imp 45477 89
all 45478
imp 45479 89
imp 45480 89
imp 44670 45481
imp 45482 89
= 142 44671
imp 45484 89
all 45485
imp 45486 89
imp 45487 89
imp 44670 45488
imp 45489 89
imp 45483 45490
imp 45476 45491
= 282 41550
imp 45493 89
all 45494
imp 45495 89
imp 45496 89
imp 41548 45497
imp 45498 89
imp 45359 45499
imp 1563 45500
all 45501
spec 45502 5 5655
spec 45492 1 45503
mp 770 45504 5655
* 386 1524
s 45506
= 7 45507
imp 45508 89
all 45509
imp 45510 89
* 1 45507
+ 45512 5
= 1471 45513
imp 45514 89
all 45515
imp 45516 89
imp 45517 89
imp 45511 45518
imp 45519 89
imp 45520 45483
imp 45476 45521
imp 41604 45359
imp 1563 45523
all 45524
spec 45525 5 5655
spec 45522 1 45526
mp 770 45527 5655
mp 41557 45528 5655
mp 45072 45505 45529
intro 45530
spec 41699 282 41700
spec 17350 282 17351
mp 880 45533 5655
mp 4873 45532 45534
mp 45472 45535 5655
mp 770 45531 45536
mp 44978 5655 45537
intro 45538
* 6 777
s 45540
= 184 45541
imp 45542 89
all 45543
imp 45544 89
* 1 45541
+ 45546 17
= 142 45547
imp 45548 89
all 45549
imp 45550 89
imp 45551 89
imp 45545 45552
imp 45553 89
subst 1381 5 282 5655 7496
* 876 810
s 45556
= 7 45557
imp 45558 89
all 45559
imp 45560 89
* 1 45557
+ 45562 5
= 1524 45563
imp 45564 89
all 45565
imp 45566 89
imp 45567 89
imp 45561 45568
imp 45569 89
* 1930 777
s 45571
= 7 45572
imp 45573 89
all 45574
imp 45575 89
* 1 45572
+ 45577 5
= 142 45578
imp 45579 89
all 45580
imp 45581 89
imp 45582 89
imp 45576 45583
imp 45584 89
= 649 45557
imp 45586 89
all 45587
imp 45588 89
+ 45562 142
= 1524 45590
imp 45591 89
all 45592
imp 45593 89
imp 45594 89
imp 45589 45595
imp 45596 89
* 1930 1524
s 45598
= 1495 45599
imp 45600 89
all 45601
imp 45602 89
* 1 45599
+ 45604 282
= 1471 45605
imp 45606 89
all 45607
imp 45608 89
imp 45609 89
imp 45603 45610
imp 45611 89
= 7 45599
imp 45613 89
all 45614
imp 45615 89
+ 45604 5
= 1471 45617
imp 45618 89
all 45619
imp 45620 89
imp 45621 89
imp 45616 45622
imp 45623 89
imp 45624 8058
imp 45612 45625
* 1532 1471
s 45627
= 184 45628
imp 45629 89
all 45630
imp 45631 89
* 1 45628
+ 45633 17
= 2647 45634
imp 45635 89
all 45636
imp 45637 89
imp 45638 89
imp 45632 45639
imp 45640 89
= 7 45628
imp 45642 89
all 45643
imp 45644 89
+ 45633 5
= 2647 45646
imp 45647 89
all 45648
imp 45649 89
imp 45650 89
imp 45645 45651
imp 45652 89
imp 45653 119
imp 45641 45654
all 45655
* 386 2647
s 45657
= 184 45658
imp 45659 89
all 45660
imp 45661 89
* 1 45658
+ 45663 17
= 3035 45664
imp 45665 89
all 45666
imp 45667 89
imp 45668 89
imp 45662 45669
imp 45670 89
= 7 45658
imp 45672 89
all 45673
imp 45674 89
+ 45663 5
= 3035 45676
imp 45677 89
all 45678
imp 45679 89
imp 45680 89
imp 45675 45681
imp 45682 89
imp 45683 119
imp 45671 45684
all 45685
all 45686
= 3064 549
imp 45688 89
all 45689
imp 45690 89
imp 45691 89
imp 547 45692
imp 45693 89
= 3064 704
imp 45695 89
all 45696
imp 45697 89
imp 45698 89
imp 703 45699
imp 45700 89
imp 45701 119
imp 45694 45702
all 45703
all 45704
all 45705
spec 717 810 5655
spec 45706 777 45707
spec 45687 282 45708
spec 45656 127 45709
spec 45626 1 45710
mp 45597 45711 5655
mp 45570 45712 5655
subst 45585 127 1 45713 5655
intro 45714
* 6 1524
s 45716
= 184 45717
imp 45718 89
all 45719
imp 45720 89
* 1 45717
+ 45722 17
= 1471 45723
imp 45724 89
all 45725
imp 45726 89
imp 45727 89
imp 45721 45728
imp 45729 89
subst 2913 282 5 45555 9965
subst 45730 5 282 45731 5655
mp 45570 45715 45732
subst 45554 282 5 45555 45733
mp 44978 5655 45734
intro 45735
mp 45472 45539 45736
intro 45737
dne 45738
intro 45739
intro 45740
gen 45741
gen 45742
mp 45270 45471 45743
intro 45744
intro 45745
mp 45292 5655 5655
intro 45747
intro 45748
mp 45294 5655 45749
intro 45750
dne 45751
mp 45292 45746 45752
intro 45753
mp 45288 5655 5655
intro 45755
intro 45756
mp 45294 5655 45757
intro 45758
dne 45759
mp 45288 45754 45760
intro 45761
mp 45295 45762 5655
mp 45470 5655 45763
intro 45764
gen 45765
mp 45297 45463 45766
intro 45767
dne 45768
mp 45273 5655 45769
intro 45770
gen 45771
mp 45249 45266 45772
intro 45773
dne 45774
mp 45247 5655 45775
intro 45776
gen 45777
mp 45193 44030 45778
intro 45779
dne 45780
intro 45781
= 25 183
imp 45783 89
all 45784
imp 45785 89
imp 201 123
imp 45786 45787
spec 139 208 43195
spec 45788 17 45789
spec 117 1 5655
mp 117 45790 45791
mp 510 45792 5655
mp 367 45782 45793
intro 45794
intro 45795
gen 45796
mp 45212 45236 45797
mp 45196 45199 45798
intro 45799
intro 45800
intro 45801
gen 45802
gen 45803
gen 45804
gen 45805
mp 751 45187 45806
intro 45807
+ 557 5
= 45809 282
imp 45810 89
all 45811
imp 45812 89
imp 45813 89
imp 703 45814
imp 45815 89
+ 557 17
= 45817 282
imp 45818 89
all 45819
imp 45820 89
imp 45821 89
imp 547 45822
imp 45823 89
= 752 45275
imp 45825 89
all 45826
imp 45827 89
* 45275 1
+ 45829 127
= 45830 599
imp 45831 89
all 45832
imp 45833 89
imp 45834 89
imp 45828 45835
imp 45836 89
= 7 45275
imp 45838 89
all 45839
imp 45840 89
+ 45829 5
= 45842 599
imp 45843 89
all 45844
imp 45845 89
imp 45846 89
imp 45841 45847
imp 45848 89
imp 45849 2429
imp 45837 45850
* 45302 1
+ 45852 17
= 45853 606
imp 45854 89
all 45855
imp 45856 89
imp 45857 89
imp 45306 45858
imp 45859 89
= 7 45302
imp 45861 89
all 45862
imp 45863 89
+ 45852 5
= 45865 606
imp 45866 89
all 45867
imp 45868 89
imp 45869 89
imp 45864 45870
imp 45871 89
imp 45872 119
imp 45860 45873
all 45874
= 674 777
imp 45876 89
all 45877
imp 45878 89
imp 45879 89
imp 673 45880
imp 45881 89
= 392 777
imp 45883 89
all 45884
imp 45885 89
imp 45886 89
imp 390 45887
imp 45888 89
imp 45889 119
imp 45882 45890
all 45891
all 45892
spec 693 142 5655
spec 45893 267 45894
spec 45875 5 45895
spec 45851 1 45896
+ 45280 5
= 599 45898
imp 45899 89
all 45900
imp 45901 89
imp 45902 89
imp 45841 45903
imp 45904 89
imp 45905 45849
* 601 1
+ 45907 5
= 45908 606
imp 45909 89
all 45910
imp 45911 89
imp 45912 89
imp 605 45913
imp 45914 89
imp 615 45915
all 45916
= 777 274
imp 45918 89
all 45919
imp 45920 89
imp 45921 89
imp 272 45922
imp 45923 89
= 406 777
imp 45925 89
all 45926
imp 45927 89
imp 45928 89
imp 272 45929
imp 45930 89
imp 45924 45931
all 45932
all 45933
spec 698 142 5655
spec 45934 127 45935
spec 45917 17 45936
spec 45906 5 45937
mp 556 45938 5655
mp 45824 45897 45939
spec 45906 1 45937
mp 711 45941 5655
mp 45816 45940 45942
intro 45943
intro 45944
gen 45945
gen 45946
gen 45947
gen 45948
gen 45949
mp 718 45808 45950
intro 45951
mp 272 5655 5655
intro 45953
intro 45954
mp 280 5655 45955
intro 45956
dne 45957
mp 272 5655 45958
mp 278 5655 5655
intro 45960
intro 45961
mp 280 5655 45962
intro 45963
dne 45964
spec 45819 1 5655
* 515 5
+ 45967 17
= 45968 1
subst 3613 142 274 5655 9482
= 45968 42
= 557 548
spec 66 268 5655
spec 45972 1 45973
refl 406
law 45975
subst 45971 405 273 45974 45976
subst 45969 274 142 45970 45977
mp 407 45966 45978
intro 45979
mp 45821 5655 45980
intro 45981
gen 45982
mp 277 45965 45983
intro 45984
dne 45985
mp 410 45959 45986
intro 45987
intro 45988
gen 45989
gen 45990
gen 45991
gen 45992
mp 699 45952 45993
intro 45994
imp 660 89
all 45996
+ 655 17
= 656 45998
= 15938 4103
imp 46000 19837
spec 31822 17 31823
spec 46001 655 46002
+ 32106 142
= 46004 1
+ 32094 127
+ 32106 127
= 46006 46007
= 752 650
imp 46009 89
all 46010
imp 46011 89
= 649 876
imp 46013 89
all 46014
imp 46015 89
+ 1094 127
= 46017 599
+ 32094 142
= 46019 599
imp 46020 219
imp 46018 46021
imp 46016 46022
= 1495 1930
imp 46024 89
all 46025
imp 46026 89
+ 1567 142
= 46028 606
* 876 1
+ 46030 282
= 46031 606
imp 46032 219
imp 46029 46033
imp 46027 46034
all 46035
= 4937 1532
imp 46037 89
all 46038
imp 46039 89
+ 1931 282
= 46041 777
* 1930 1
+ 46043 17
= 46044 777
imp 46045 219
imp 46042 46046
imp 46040 46047
all 46048
all 46049
= 649 1496
imp 46051 89
all 46052
imp 46053 89
+ 1533 127
= 46055 810
* 1532 1
+ 46057 17
= 46058 810
imp 46059 219
imp 46056 46060
imp 46054 46061
all 46062
all 46063
all 46064
all 35920
spec 668 282 5655
spec 46066 142 46067
spec 46065 17 46068
spec 46050 127 46069
spec 46036 1 46070
spec 46023 5 46071
mp 46012 46072 5655
mp 660 46073 5655
mp 657 46074 5655
mp 123 17588 46075
= 1495 876
imp 46077 89
all 46078
imp 46079 89
= 46004 599
= 46006 599
imp 46082 367
imp 46081 46083
imp 46080 46084
= 4937 1930
imp 46086 89
all 46087
imp 46088 89
+ 1567 282
= 46090 606
+ 46030 142
= 46092 606
imp 46093 219
imp 46091 46094
imp 46089 46095
all 46096
= 3015 1532
imp 46098 89
all 46099
imp 46100 89
+ 1931 599
= 46102 777
imp 46103 46046
imp 46101 46104
all 46105
all 46106
spec 46065 127 46068
spec 46107 17 46108
spec 46097 5 46109
spec 46085 1 46110
mp 654 46111 5655
mp 657 46112 5655
mp 660 46113 5655
mp 219 46076 46114
subst 1381 5 1 46115 7496
subst 1373 1 5 46116 7299
refl 45998
law 46118
subst 46008 5 1 46117 46119
= 1 46017
refl 659
law 46122
subst 46121 659 282 5655 46123
subst 16679 659 45998 46120 46124
subst 46005 282 45998 46125 5655
mp 45999 46003 46126
mp 19817 5655 46127
intro 46128
gen 46129
mp 45997 5655 46130
intro 46131
dne 46132
mp 37 5655 46133
intro 46134
gen 46135
mp 677 5655 46136
intro 46137
dne 46138
intro 46139
mp 685 5655 5655
intro 46141
intro 46142
mp 687 5655 46143
intro 46144
dne 46145
mp 685 46140 46146
intro 46147
mp 390 5655 5655
intro 46149
intro 46150
mp 687 5655 46151
intro 46152
dne 46153
mp 390 46148 46154
intro 46155
mp 688 46156 5655
intro 46157
mp 678 5655 5655
intro 46159
intro 46160
mp 680 5655 46161
intro 46162
dne 46163
mp 678 46158 46164
intro 46165
intro 37931
intro 46167
mp 680 5655 46168
intro 46169
dne 46170
mp 673 46166 46171
intro 46172
mp 681 46173 5655
intro 46174
intro 46175
gen 46176
gen 46177
gen 46178
gen 46179
mp 694 45995 46180
intro 46181
s 46004
+ 46183 1
= 46184 46004
imp 46185 89
all 46186
imp 46187 89
spec 196 656 5655
+ 46017 1
= 46190 46004
imp 46191 89
all 46192
imp 46193 89
= 46184 46017
imp 46195 89
all 46196
imp 46197 89
+ 32589 282
s 46199
+ 46200 1
+ 43664 142
= 46201 46202
imp 46203 89
all 46204
imp 46205 89
+ 46202 1
= 46207 5
imp 46208 89
all 46209
imp 46210 89
= 46201 5
imp 46212 89
all 46213
imp 46214 89
imp 46211 46215
imp 46206 46216
* 1930 142
+ 46218 599
s 46219
+ 46220 1
= 46221 17
imp 46222 89
all 46223
imp 46224 89
= 46221 5
imp 46226 89
all 46227
imp 46228 89
imp 123 46229
imp 46225 46230
all 46231
s 656
spec 140 46233 5655
spec 46232 659 46234
spec 46217 656 46235
+ 32106 650
+ 46237 1
= 46238 46017
imp 46239 89
all 46240
imp 46241 89
= 46184 46237
imp 46243 89
all 46244
imp 46245 89
+ 32589 876
= 46201 46247
imp 46248 89
all 46249
imp 46250 89
+ 46247 1
= 46252 5
imp 46253 89
all 46254
imp 46255 89
imp 46256 46215
imp 46251 46257
+ 655 648
spec 46232 46259 46234
spec 46258 659 46260
+ 32106 648
+ 46262 1
= 46263 46237
imp 46264 89
all 46265
imp 46266 89
= 46184 46262
imp 46268 89
all 46269
imp 46270 89
+ 32589 650
= 46201 46272
imp 46273 89
all 46274
imp 46275 89
+ 46272 1
= 46277 5
imp 46278 89
all 46279
imp 46280 89
imp 46281 46215
imp 46276 46282
+ 655 386
spec 46232 46284 46234
spec 46283 46259 46285
= 46233 46284
= 46183 1
imp 46288 46215
spec 125 46233 5655
spec 46289 46284 46290
= 1 46262
addS 655 127
law 46293
refl 46284
law 46295
subst 46292 46284 46233 46294 46296
mp 46287 46291 46297
mp 46271 46286 46298
+ 32106 1
= 46300 32106
imp 46301 89
all 46302
imp 46303 89
+ 32589 1
= 46305 32589
imp 46306 89
all 46307
imp 46308 89
+ 32589 5
= 46277 46310
imp 46311 89
all 46312
imp 46313 89
imp 5855 46314
imp 46309 46315
+ 46218 1
= 46317 46218
imp 46318 89
all 46319
imp 46320 89
+ 46218 17
+ 46322 1
+ 46218 5
= 46323 46324
imp 46325 89
all 46326
imp 46327 89
imp 123 46328
imp 46321 46329
all 46330
+ 41866 1
= 46332 127
imp 46333 89
all 46334
imp 46335 89
+ 41866 17
+ 46337 1
= 46338 150
imp 46339 89
all 46340
imp 46341 89
imp 123 46342
imp 46336 46343
all 46344
all 46345
spec 159 655 5655
spec 46346 655 46347
spec 46331 386 46348
spec 46316 648 46349
spec 107 655 5655
mp 46304 46350 46351
mp 654 46352 5655
mp 46267 46299 46353
mp 46246 46261 46354
+ 1094 1
= 46356 46017
imp 46357 89
all 46358
imp 46359 89
= 46238 1094
imp 46361 89
all 46362
imp 46363 89
= 46252 43664
imp 46365 89
all 46366
imp 46367 89
= 43665 5
imp 46369 89
all 46370
imp 46371 89
imp 46372 46256
imp 46368 46373
+ 46218 1930
+ 46375 1
= 46376 17
imp 46377 89
all 46378
imp 46379 89
= 46376 5
imp 46381 89
all 46382
imp 46383 89
imp 123 46384
imp 46380 46385
all 46386
spec 140 46259 5655
spec 46387 658 46388
spec 46374 659 46389
* 650 183
+ 46391 1
= 46392 1094
imp 46393 89
all 46394
imp 46395 89
= 46238 46391
imp 46397 89
all 46398
imp 46399 89
* 876 386
= 46252 46401
imp 46402 89
all 46403
imp 46404 89
+ 46401 1
= 46406 5
imp 46407 89
all 46408
imp 46409 89
imp 46410 46256
imp 46405 46411
* 648 6
spec 46387 46413 46388
spec 46412 658 46414
= 46259 46413
= 46237 1
imp 46417 46256
spec 125 46259 5655
spec 46418 46413 46419
= 1 46391
mulS 648 5
law 46422
refl 46413
law 46424
subst 46421 46413 46259 46423 46425
mp 46416 46420 46426
mp 46400 46415 46427
= 46406 1567
imp 46429 89
all 46430
imp 46431 89
imp 5572 46432
imp 28288 46433
= 3015 1930
imp 46435 89
all 46436
imp 46437 89
= 43673 1931
imp 46439 89
all 46440
imp 46441 89
imp 123 46442
imp 46438 46443
all 46444
* 1532 17
+ 46446 1
= 46447 163
imp 46448 89
all 46449
imp 46450 89
imp 123 46451
imp 21506 46452
all 46453
all 46454
spec 172 648 5655
spec 46455 648 46456
spec 46445 6 46457
spec 46434 1 46458
mp 28284 46459 28293
mp 201 46460 5655
mp 46396 46428 46461
mp 46364 46390 46462
= 659 659
spec 46358 17 5655
mp 46464 46465 46123
intro 46466
mp 46360 46463 46467
mp 46242 46355 46468
mp 46198 46236 46469
= 659 656
= 46017 1
imp 46472 46211
spec 125 659 5655
spec 46473 656 46474
= 1 46004
refl 656
law 46477
subst 46476 656 282 5655 46478
subst 46472 282 656 46479 5655
mp 46471 46475 46480
mp 46194 46470 46481
mp 46188 46189 46482
intro 46483
mp 201 46484 22239
intro 46485
dne 46486
intro 46487
intro 46488
intro 46489
gen 46490
gen 46491
gen 46492
gen 46493
gen 46494
gen 46495
mp 669 46182 46496
intro 46497
imp 1373 89
spec 225 1 5655
spec 224 5 46500
mp 219 46501 21091
imp 2429 136
spec 125 5 5655
spec 46503 1 46504
subst 1373 1 5 5655 7299
mp 119 46505 46506
mp 123 5655 46507
intro 46508
mp 46499 46502 46509
intro 46510
gen 46511
gen 46512
mp 647 46498 46513
intro 46514
+ 5 273
= 46516 142
spec 7385 273 5655
* 5 515
+ 17 46519
= 46520 1
spec 17682 273 17683
subst 46521 274 142 45970 46522
mp 46517 46518 46523
intro 46524
mp 7387 5655 46525
intro 46526
gen 46527
mp 277 45965 46528
intro 46529
dne 46530
intro 46531
gen 46532
gen 46533
gen 46534
gen 46535
mp 644 46515 46536
intro 46537
s 35944
* 46539 1
* 45275 17
s 46541
= 46540 46542
imp 46543 89
all 46544
imp 46545 89
imp 2383 46546
all 46547
imp 46548 89
all 46549
imp 219 455
imp 332 46551
all 46552
* 6 599
s 46554
* 46555 1
* 41483 17
s 46557
= 46556 46558
imp 46559 89
all 46560
imp 46561 89
imp 510 46562
all 46563
imp 46564 89
all 46565
imp 46566 89
imp 46553 46567
imp 447 46568
spec 529 17 5655
spec 46569 5 46570
mp 580 46571 5655
mp 587 46572 5655
+ 45280 127
= 5 46574
imp 46575 89
all 46576
imp 46577 89
imp 46578 89
imp 45828 46579
imp 46580 89
imp 786 44978
imp 770 46582
all 46583
all 46584
imp 46585 89
imp 46581 46586
imp 46587 89
imp 46588 89
all 46589
imp 46590 89
s 45967
* 514 282
+ 46593 17
* 46592 46594
+ 282 46595
= 46596 549
imp 46597 89
all 46598
imp 46599 89
imp 46600 89
imp 547 46601
imp 46602 89
* 45302 127
s 46604
* 45301 606
+ 46606 142
* 46605 46607
+ 606 46608
= 46609 608
imp 46610 89
all 46611
imp 46612 89
imp 46613 89
imp 605 46614
imp 46615 89
imp 615 46616
imp 598 46617
all 46618
all 46619
imp 46620 89
imp 46603 46621
imp 46622 89
s 405
* 267 142
+ 46625 5
* 46624 46626
+ 142 46627
spec 46589 46628 5655
= 25 514
imp 46630 89
all 46631
imp 46632 89
imp 136 17349
spec 190 5 5655
spec 46634 267 46635
= 143 514
imp 46637 89
all 46638
imp 46639 89
imp 7662 136
imp 19232 46641
spec 6392 127 6393
spec 46642 267 46643
mp 17666 46644 5655
+ 41387 1
= 46646 514
imp 46647 89
all 46648
imp 46649 89
= 143 41387
imp 46651 89
all 46652
imp 46653 89
* 51 282
= 1978 46655
imp 46656 89
all 46657
imp 46658 89
+ 46655 1
= 46660 5
imp 46661 89
all 46662
imp 46663 89
imp 46664 7662
imp 46659 46665
spec 11054 32715 11056
spec 46666 267 46667
= 127 32715
spec 20499 32715 20500
= 1 41387
spec 56 127 5655
refl 32715
law 46673
subst 46671 32715 127 46672 46674
mp 46669 46670 46675
mp 46654 46668 46676
= 46660 655
imp 46678 89
all 46679
imp 46680 89
imp 7662 46681
imp 32200 46682
+ 15160 1
= 46684 1094
imp 46685 89
all 46686
imp 46687 89
imp 123 46688
imp 28354 46689
all 46690
= 46684 163
imp 46692 89
all 46693
imp 46694 89
imp 123 46695
imp 580 46696
all 46697
all 46698
spec 172 51 5655
spec 46699 183 46700
spec 46691 127 46701
spec 46683 127 46702
mp 32196 46703 32209
mp 19008 46704 19202
mp 46650 46677 46705
mp 46640 46645 46706
mp 46633 46636 46707
mp 547 5655 46708
* 1 46626
+ 46710 142
* 46711 268
+ 46712 5
= 46628 46713
spec 46598 46711 5655
s 557
* 46716 46594
+ 282 46717
* 1 46594
+ 46719 282
* 46720 515
+ 46721 17
= 46718 46722
s 45829
* 45274 599
+ 46725 5
* 46724 46726
+ 599 46727
* 1 46726
+ 46729 599
* 46730 45275
+ 46731 5
= 46728 46732
all 46733
s 45852
* 45301 17
+ 46736 5
* 46735 46737
+ 17 46738
* 1 46737
+ 46740 17
* 46741 45302
+ 46742 5
= 46739 46743
all 46744
all 46745
spec 542 267 5655
spec 46746 142 46747
spec 46734 5 46748
spec 46723 1 46749
mp 46714 46715 46750
intro 46751
mp 46600 46709 46752
intro 46753
mp 46603 5655 46754
= 45907 46608
imp 46756 89
all 46757
imp 46758 89
* 44533 1
= 46760 5
imp 46761 89
all 46762
imp 46763 89
= 18495 44570
imp 46765 89
all 46766
imp 46767 89
imp 46768 89
imp 44569 46769
imp 46770 89
imp 46764 46771
imp 44577 46772
+ 46725 127
* 46542 46774
= 184 44579
imp 46776 89
all 46777
imp 46778 89
+ 44584 17
= 810 46780
imp 46781 89
all 46782
imp 46783 89
imp 46784 89
imp 46779 46785
imp 46786 89
* 44579 1
= 46788 5
imp 46789 89
all 46790
imp 46791 89
= 8061 46780
imp 46793 89
all 46794
imp 46795 89
imp 46796 89
imp 46779 46797
imp 46798 89
imp 46792 46799
imp 46787 46800
all 46801
= 184 45080
imp 46803 89
all 46804
imp 46805 89
+ 45085 17
= 1524 46807
imp 46808 89
all 46809
imp 46810 89
imp 46811 89
imp 46806 46812
imp 46813 89
* 45080 1
= 46815 5
imp 46816 89
all 46817
imp 46818 89
= 7989 46807
imp 46820 89
all 46821
imp 46822 89
imp 46823 89
imp 46806 46824
imp 46825 89
imp 46819 46826
imp 46814 46827
all 46828
all 46829
= 1471 549
imp 46831 89
all 46832
imp 46833 89
imp 46834 89
imp 547 46835
imp 46836 89
= 7987 549
imp 46838 89
all 46839
imp 46840 89
imp 46841 89
imp 547 46842
imp 46843 89
imp 561 46844
imp 46837 46845
all 46846
all 46847
all 46848
spec 575 599 5655
spec 46849 282 46850
spec 46830 5 46851
spec 46802 1 46852
spec 46773 46775 46853
mp 615 46854 5655
= 45907 46605
imp 46856 89
all 46857
imp 46858 89
* 876 606
s 46860
* 46861 142
s 46862
= 46760 46863
imp 46864 89
all 46865
imp 46866 89
* 46863 5
= 46760 46868
imp 46869 89
all 46870
imp 46871 89
imp 46867 46872
= 46788 17
imp 46874 89
all 46875
imp 46876 89
= 46788 69
imp 46878 89
all 46879
imp 46880 89
imp 46877 46881
all 46882
spec 352 46539 5655
spec 46883 46542 46884
spec 46873 46774 46885
* 6 606
s 46887
* 46888 1
= 46889 46863
imp 46890 89
all 46891
imp 46892 89
imp 4749 46893
spec 46894 5 5655
mp 598 46895 5655
mp 46859 46886 46896
mp 46759 46855 46897
intro 46898
intro 46899
gen 46900
gen 46901
mp 46620 46755 46902
intro 46903
mp 46623 46629 46904
intro 46905
mp 46591 5655 46906
intro 46907
gen 46908
mp 46550 46573 46909
intro 46910
dne 46911
intro 46912
intro 46913
intro 46914
gen 46915
gen 46916
gen 46917
gen 46918
mp 639 46538 46919
intro 46920
mp 547 5655 5655
intro 46922
intro 46923
mp 555 5655 46924
intro 46925
dne 46926
mp 547 5655 46927
mp 553 5655 5655
intro 46929
intro 46930
mp 555 5655 46931
intro 46932
dne 46933
= 26320 46574
imp 46935 89
all 46936
imp 46937 89
= 45829 17
imp 46939 89
all 46940
+ 45307 142
= 5385 46942
imp 46943 89
all 46944
imp 46945 89
* 8 45275
+ 46947 127
= 26320 46948
spec 46944 8 5655
* 18 45302
+ 46951 142
= 4103 46952
* 5 45275
+ 46954 127
subst 2631 599 46955 5655 15245
* 17 45302
+ 46957 142
+ 46958 1
= 46959 46952
* 45302 5
= 1 46961
refl 45829
law 46963
subst 46962 45829 17 5655 46964
subst 2204 17 45829 46965 19217
+ 46958 46961
= 46967 1
* 1 34917
* 5 34917
+ 283 127
+ 46970 46971
+ 5 46972
+ 20718 46973
+ 46969 46974
+ 1 46975
= 1 46952
= 46952 1
+ 46970 283
+ 5 46979
+ 20718 46980
+ 46969 46981
+ 1 46982
+ 46983 127
* 5 28887
* 17 28887
+ 46986 21610
+ 17 46987
+ 1151 46988
+ 46985 46989
+ 5 46990
+ 46991 142
= 46992 1
+ 46982 127
+ 1 46994
+ 46990 142
+ 5 46996
= 46997 8
= 46996 1
+ 46981 127
+ 46969 47000
+ 46989 142
+ 46985 47002
+ 46985 1
= 47003 47004
= 47002 1
+ 46980 127
+ 20718 47007
+ 46988 142
+ 1151 47009
= 47010 20698
= 47009 1
+ 46979 127
+ 5 47013
+ 46987 142
+ 17 47015
= 47016 25
+ 46987 1
+ 21610 1
+ 46986 47019
= 47018 47020
* 127 28893
+ 47022 5
+ 47023 1
+ 47022 8
= 47024 47025
all 47026
spec 23 46970 5655
spec 47027 283 47028
spec 47021 127 47029
refl 47014
law 47031
subst 47017 47013 46972 47030 47032
+ 46988 1
+ 17 47018
= 47034 47035
spec 8114 46979 8115
spec 47036 127 47037
subst 47012 47014 46973 47033 47038
refl 47008
law 47040
subst 47011 47007 46973 47039 47041
+ 46989 1
+ 1151 47034
= 47043 47044
+ 20703 5
+ 47046 1
+ 20703 8
= 47047 47048
all 47049
spec 23 20718 5655
spec 47050 46980 47051
spec 47045 127 47052
subst 47006 47008 46974 47042 47053
refl 47001
law 47055
subst 47005 47000 46974 47054 47056
+ 46990 1
+ 46985 47043
= 47058 47059
* 17 28893
+ 47061 5
+ 47062 1
+ 47061 8
= 47063 47064
all 47065
spec 23 46969 5655
spec 47066 46981 47067
spec 47060 127 47068
subst 46999 47001 46975 47057 47069
refl 46995
law 47071
subst 46998 46994 46975 47070 47072
+ 46991 1
+ 5 47058
= 47074 47075
spec 22 46982 16544
spec 47076 127 47077
subst 46993 46995 46976 47073 47078
= 46952 15938
= 46951 1
+ 34917 282
+ 51 47082
* 13 47083
+ 28887 599
+ 51 47085
* 8069 47086
= 47087 1
+ 46969 20718
+ 1 47089
+ 47090 46980
+ 46985 1151
+ 5 47092
+ 47093 46988
= 47094 1
+ 47089 46980
+ 1 47096
+ 47092 46988
+ 5 47098
= 47099 8
+ 47092 1
+ 46985 20698
= 47101 47102
spec 47066 20718 47067
spec 47103 46980 47104
refl 47097
law 47106
subst 47100 47096 46982 47105 47107
+ 47093 1
+ 5 47101
= 47109 47110
spec 22 47089 16544
spec 47111 46980 47112
subst 47095 47097 46983 47108 47113
* 1 47083
* 5 47083
+ 47115 47116
* 5 47086
* 17 47086
+ 47118 47119
= 47120 1
+ 47090 47116
+ 47093 47119
= 47123 47109
= 47119 1
* 5 51
* 5 47082
+ 47126 47127
* 17 47085
+ 22408 47129
= 47130 1
+ 5 47127
+ 17 47129
= 47133 25
+ 28887 1
* 17 47135
+ 46986 70
= 47136 47137
* 127 8
+ 163 341
= 47139 47140
all 47141
spec 74 5 5655
spec 47142 34917 47143
spec 47138 282 47144
refl 47132
law 47146
subst 47134 47127 46979 47145 47147
+ 1 47129
= 47130 47149
refl 47128
law 47151
subst 47150 47126 5 39640 47152
subst 47131 47132 46980 47148 47153
* 17 319
+ 22408 70
= 47155 47156
spec 47142 51 47143
spec 47157 47082 47158
subst 47125 47128 46980 47154 47159
refl 47122
law 47161
subst 47124 47116 46980 47160 47162
+ 1 47119
= 47120 47164
= 47118 1
* 1 47082
+ 52 47167
* 5 47085
+ 47126 47169
= 47170 1
+ 1 47167
+ 5 47169
= 47173 8
* 5 47135
+ 46985 59
= 47175 47176
spec 74 1 5655
spec 73 34917 47178
spec 47177 282 47179
refl 47172
law 47181
subst 47174 47167 47089 47180 47182
+ 1 47169
= 47170 47184
spec 53 1 5655
refl 47168
law 47187
subst 47185 52 1 47186 47188
subst 47171 47172 47090 47183 47189
* 5 319
+ 47126 59
= 47191 47192
spec 73 51 47178
spec 47193 47082 47194
subst 47166 47168 47090 47190 47195
refl 47117
law 47197
subst 47165 47115 47090 47196 47198
subst 47121 47122 47091 47163 47199
* 8069 1
+ 59 70
= 47201 47202
spec 80 1 5655
spec 79 5 47204
spec 47203 47083 47205
subst 47088 47117 47091 47200 47206
subst 47088 47091 46983 47114 47207
* 13 45275
* 8069 45302
= 47210 47201
= 45302 1
+ 47082 51
+ 47085 51
= 47214 1
+ 34917 21297
+ 28887 319
+ 51 47135
= 47217 47218
+ 28893 8
+ 5 28905
= 47220 47221
all 47222
spec 34 34917 5655
spec 47223 51 47224
spec 47219 282 47225
+ 34917 16561
+ 28887 15087
= 47228 47135
refl 47227
law 47230
subst 47229 16561 21297 24494 47231
+ 47085 1
+ 28887 2053
= 47233 47234
+ 28893 5
+ 47236 1
= 47237 47220
all 47238
spec 23 34917 5655
spec 47239 282 47240
spec 47235 51 47241
subst 47215 47227 47216 47232 47242
subst 47215 47216 47083 47226 47243
s 47082
= 1 47214
+ 47082 0
s 47247
+ 47085 0
s 47249
= 47250 208
add0 47082
law 47252
refl 47248
law 47254
subst 47251 47247 47082 47253 47255
addS 47082 0
law 47257
subst 47215 47248 47245 47256 47258
refl 47213
law 47260
subst 47246 47213 47245 47259 47261
= 45302 208
= 45301 1
* 16556 282
* 21297 599
= 47266 1
+ 282 34917
spec 24492 34917 24493
+ 46655 34917
+ 15075 28887
+ 1 28887
= 47271 47272
spec 56 282 5655
refl 47270
law 47275
subst 47273 46655 282 47274 47276
* 21297 1
+ 55 1917
= 47278 47279
spec 26233 142 26234
spec 47280 282 47281
subst 47267 47270 47268 47277 47282
subst 47267 47268 47082 47269 47283
= 45301 27016
refl 45274
law 47286
subst 47285 648 16556 21375 47287
subst 47264 47265 47082 47284 47288
refl 45275
law 47290
subst 47263 45274 47082 47289 47291
subst 47212 47245 47213 47262 47292
subst 47212 47213 47083 47244 47293
refl 47209
law 47295
subst 47211 45275 47083 47294 47296
= 46951 45307
refl 46947
law 47299
subst 47298 8 13 24514 47300
subst 47081 47209 47084 47297 47301
subst 47081 47084 46983 47208 47302
refl 46948
law 47304
subst 47080 46947 46983 47303 47305
subst 46978 46984 46976 47079 47306
subst 46977 46948 46976 47307 47305
+ 46973 47090
+ 21610 142
+ 46986 47310
+ 17 47311
+ 47312 47093
= 47313 1
+ 20718 46972
+ 46969 47315
+ 1 47316
+ 5 47317
+ 1151 47311
+ 46985 47319
+ 5 47320
+ 17 47321
= 47322 1
+ 5 47316
+ 1 47324
+ 17 47320
+ 5 47326
= 47327 8
= 47326 1
+ 5 47315
+ 46969 47330
+ 17 47319
+ 46985 47332
= 47333 47004
+ 17 20698
+ 1151 25
= 47335 47336
spec 16308 20718 16309
spec 47337 46972 47338
refl 47331
law 47340
subst 47334 47330 46974 47339 47341
+ 17 47004
+ 46985 25
= 47343 47344
spec 16308 46969 16309
spec 47345 47315 47346
subst 47329 47331 46975 47342 47347
refl 47325
law 47349
subst 47328 47324 46975 47348 47350
spec 32 47316 16310
subst 47323 47325 46976 47351 47352
+ 46972 47090
+ 5 47354
+ 47311 47093
+ 17 47356
= 47357 25
= 47356 1
+ 20718 46971
+ 46969 47360
+ 1 47361
+ 46970 47362
+ 1151 47310
+ 46985 47364
+ 5 47365
+ 46986 47366
= 47367 1
+ 46970 47361
+ 1 47369
+ 46986 47365
+ 5 47371
= 47372 8
= 47371 1
+ 46970 47360
+ 46969 47375
+ 46986 47364
+ 46985 47377
= 47378 47004
+ 46986 20698
+ 46986 1
+ 1151 47381
= 47380 47382
+ 47022 1
+ 5 47384
= 47025 47385
all 47386
spec 34 46970 5655
spec 47387 20718 47388
spec 47383 46971 47389
refl 47376
law 47391
subst 47379 47375 47315 47390 47392
+ 46986 47004
+ 46985 47381
= 47394 47395
spec 47387 46969 47388
spec 47396 47360 47397
subst 47374 47376 47316 47393 47398
refl 47370
law 47400
subst 47373 47369 47316 47399 47401
+ 46986 8
+ 5 47381
= 47403 47404
spec 47387 1 47388
spec 47405 47361 47406
subst 47368 47370 47317 47402 47407
+ 46971 47090
+ 46970 47409
+ 47310 47093
+ 46986 47411
= 47412 47381
= 47411 1
+ 20718 127
+ 46969 47415
+ 1 47416
+ 283 47417
+ 1151 142
+ 46985 47419
+ 5 47420
+ 21610 47421
= 47422 1
+ 283 47416
+ 1 47424
+ 21610 47420
+ 5 47426
= 47427 8
= 47426 1
+ 283 47415
+ 46969 47430
+ 21610 47419
+ 46985 47432
= 47433 47004
+ 21610 20698
+ 1151 47019
= 47435 47436
+ 21626 8
+ 5 21636
= 47438 47439
all 47440
spec 34 283 5655
spec 47441 20718 47442
spec 47437 127 47443
refl 47431
law 47445
subst 47434 47430 47360 47444 47446
+ 21610 47004
+ 46985 47019
= 47448 47449
spec 47441 46969 47442
spec 47450 47415 47451
subst 47429 47431 47361 47447 47452
refl 47425
law 47454
subst 47428 47424 47361 47453 47455
+ 21610 8
+ 5 47019
= 47457 47458
spec 47441 1 47442
spec 47459 47416 47460
subst 47423 47425 47362 47456 47461
+ 127 47090
+ 283 47463
+ 142 47093
+ 21610 47465
= 47466 47019
= 47465 1
+ 127 47089
+ 1 47469
+ 142 47092
+ 5 47471
= 47472 8
= 47471 1
+ 127 20718
+ 46969 47475
+ 142 1151
+ 46985 47477
= 47478 47004
spec 21331 20718 21332
refl 47476
law 47481
subst 47479 47475 47415 47480 47482
+ 142 47004
+ 46985 143
= 47484 47485
spec 16375 46969 16376
spec 47486 20718 47487
subst 47474 47476 47416 47483 47488
refl 47470
law 47490
subst 47473 47469 47416 47489 47491
spec 16341 47089 16377
subst 47468 47470 47417 47492 47493
refl 47464
law 47495
subst 47467 47463 47417 47494 47496
+ 47310 1
+ 21610 143
= 47498 47499
+ 21626 5
+ 47501 1
= 47502 47438
all 47503
spec 23 283 5655
spec 47504 127 47505
spec 47500 47090 47506
subst 47414 47464 47418 47497 47507
subst 47414 47418 47362 47462 47508
refl 47410
law 47510
subst 47413 47409 47362 47509 47511
+ 47311 1
+ 46986 47498
= 47513 47514
spec 47027 46971 47028
spec 47515 47090 47516
subst 47359 47410 47363 47512 47517
subst 47359 47363 47317 47408 47518
refl 47355
law 47520
subst 47358 47354 47317 47519 47521
+ 47312 1
+ 17 47513
= 47523 47524
spec 8114 46972 8115
spec 47525 47090 47526
subst 47314 47355 47318 47522 47527
subst 47314 47318 46976 47353 47528
+ 46973 45829
+ 47312 46961
= 47531 47523
= 46961 1
* 47083 1
* 47086 5
= 47535 1
* 47082 1
+ 55 47537
* 47085 5
+ 248 47539
= 47540 1
+ 1 47537
+ 5 47539
= 47543 8
= 47539 1
+ 39183 1917
* 28887 5
+ 47547 18552
= 47548 1
+ 46969 1917
+ 46985 18552
= 47551 47004
= 2103 27016
spec 66 282 5655
spec 47553 1 47554
refl 47550
law 47556
subst 47552 1917 20718 47555 47557
= 47548 37670
= 47547 1
* 142 20718
* 282 1151
= 47562 1
* 3968 282
* 283 1
* 5 1917
= 47565 47566
spec 85 142 27665
spec 47567 282 47568
* 1706 282
* 2289 599
= 47571 27016
spec 39154 1 39155
refl 47570
law 47574
subst 47572 1706 3968 47573 47575
= 1 47571
spec 40330 1 40331
spec 34239 282 47578
subst 47577 47570 47561 47579 47575
subst 47563 47570 47564 47576 47580
subst 47563 47564 46969 47569 47581
* 282 18552
= 47583 1917
refl 39184
law 47585
subst 47584 1917 20718 47555 47586
* 28887 1
* 282 2103
= 47588 47589
spec 40330 282 40331
spec 47590 1 47591
subst 47560 39184 47561 47587 47592
subst 47560 47561 46969 47582 47593
refl 47546
law 47595
subst 47559 39183 46969 47594 47596
subst 47549 47550 47089 47558 47597
* 47085 1
+ 47588 2103
= 47599 47600
* 47236 1
* 28893 1
+ 47603 59
= 47602 47604
all 47605
spec 80 34917 5655
spec 47606 282 47607
spec 47601 1 47608
subst 47545 47546 47089 47598 47609
refl 47542
law 47611
subst 47544 47537 47089 47610 47612
+ 1 47539
= 47540 47614
refl 47538
law 47616
subst 47615 55 1 26702 47617
subst 47541 47542 47090 47613 47618
* 47086 1
+ 55 47599
= 47620 47621
spec 26233 47082 26234
spec 47622 1 47623
subst 47536 47538 47090 47619 47624
= 46961 64
subst 47626 45275 47083 47294 46964
subst 47533 47534 47090 47625 47627
refl 47530
law 47629
subst 47532 45829 47090 47628 47630
+ 1 46961
= 46967 47632
= 46958 1
= 46958 15938
= 46957 1
= 46957 70
refl 46954
law 47638
subst 47637 45275 47083 47294 47639
subst 47636 47116 46980 47160 47640
refl 46955
law 47642
subst 47635 46954 46980 47641 47643
subst 47634 47007 46973 47039 47644
+ 46955 45829
refl 47646
law 47647
subst 47633 46955 46973 47645 47648
subst 46968 47530 47309 47631 47649
subst 46968 47309 46976 47529 47650
subst 46968 46976 46948 47308 47651
subst 46960 45829 17 46966 47652
subst 46953 46955 599 46956 47653
mp 46949 46950 47654
intro 47655
mp 46946 5655 47656
intro 47657
gen 47658
mp 46941 5655 47659
intro 47660
dne 47661
mp 46938 5655 47662
intro 47663
gen 47664
mp 552 46934 47665
intro 47666
dne 47667
mp 566 46928 47668
intro 47669
intro 47670
intro 47671
gen 47672
gen 47673
gen 47674
gen 47675
gen 47676
mp 576 46921 47677
intro 47678
* 753 2415
+ 127 47680
= 47681 1
* 127 127
* 17 47683
* 1 47684
+ 17 2542
+ 5 47686
+ 47685 47687
+ 34193 47688
+ 27659 47689
+ 64 47690
* 5 2415
+ 47692 127
* 47693 648
+ 47694 17
= 1 47695
= 47695 1
+ 47685 47686
+ 34193 47698
+ 27659 47699
+ 64 47700
+ 47701 5
* 5 2537
* 142 142
* 127 47704
* 5 47705
+ 127 26703
+ 47706 47707
+ 34195 47708
+ 47703 47709
+ 1341 47710
+ 47711 17
= 47712 1
+ 47700 5
+ 64 47714
+ 47710 17
+ 1341 47716
= 47717 22309
= 47716 1
+ 47699 5
+ 27659 47720
+ 47709 17
+ 47703 47722
+ 47703 1
= 47723 47724
= 47722 1
+ 47698 5
+ 34193 47727
+ 47708 17
+ 34195 47729
+ 34195 1
= 47730 47731
= 47729 1
+ 47686 5
+ 47685 47734
+ 47707 17
+ 47706 47736
+ 47706 1
= 47737 47738
= 47736 1
+ 5 2542
+ 17 47741
spec 16465 2542 16466
+ 2542 5
+ 17 47744
+ 26703 17
+ 127 47746
= 47747 128
+ 26703 1
+ 1 26703
= 47749 47750
spec 15 2542 5655
spec 47751 5 47752
refl 47745
law 47754
subst 47748 47744 47741 47753 47755
+ 47707 1
+ 127 47749
= 47757 47758
spec 16435 2542 16436
spec 47759 5 47760
subst 47740 47745 47742 47756 47761
subst 47740 47742 47687 47743 47762
refl 47735
law 47764
subst 47739 47734 47687 47763 47765
+ 47708 1
+ 47706 47757
= 47767 47768
* 282 282
* 142 47770
* 17 47771
+ 47772 5
+ 47773 1
+ 47772 8
= 47774 47775
all 47776
spec 23 47685 5655
spec 47777 47686 47778
spec 47769 5 47779
subst 47733 47735 47688 47766 47780
refl 47728
law 47782
subst 47732 47727 47688 47781 47783
+ 47709 1
+ 34195 47767
= 47785 47786
* 17 34917
+ 47788 5
+ 47789 1
+ 47788 8
= 47790 47791
all 47792
spec 23 34193 5655
spec 47793 47698 47794
spec 47787 5 47795
subst 47726 47728 47689 47784 47796
refl 47721
law 47798
subst 47725 47720 47689 47797 47799
+ 47710 1
+ 47703 47785
= 47801 47802
* 17 884
+ 47804 5
+ 47805 1
+ 47804 8
= 47806 47807
all 47808
spec 23 27659 5655
spec 47809 47699 47810
spec 47803 5 47811
subst 47719 47721 47690 47800 47812
refl 47715
law 47814
subst 47718 47714 47690 47813 47815
+ 47711 1
+ 1341 47801
= 47817 47818
+ 47744 1
+ 2542 8
= 47820 47821
all 47822
spec 23 64 5655
spec 47823 47700 47824
spec 47819 5 47825
subst 47713 47715 47691 47816 47826
= 47695 42
= 47694 1
+ 34193 17
+ 64 47830
* 47831 21295
+ 34195 127
+ 1341 47833
* 47834 16556
= 47835 1
+ 64 27659
+ 47837 47699
+ 1341 47703
+ 47839 1
+ 1341 47724
= 47840 47841
spec 47823 27659 47824
spec 47842 47699 47843
* 64 21295
* 47830 21295
+ 47845 47846
* 1341 16556
* 47833 16556
+ 47848 47849
= 47850 1
+ 47837 47846
+ 47839 47849
= 47853 47840
= 47849 1
+ 34193 47685
+ 47856 47686
+ 34195 47706
+ 47858 1
+ 34195 47738
= 47859 47860
spec 47793 47685 47794
spec 47861 47686 47862
* 34193 21295
* 17 21295
+ 47864 47865
* 34195 16556
* 127 16556
+ 47867 47868
= 47869 1
+ 47856 47865
+ 47858 47868
= 47872 47859
= 47868 1
+ 22408 2542
+ 22410 26703
= 47876 47750
refl 47875
law 47878
subst 47877 22408 17 22419 47879
spec 22426 127 22432
subst 47874 47875 47686 47880 47881
refl 47871
law 47883
subst 47873 47865 47686 47882 47884
+ 1 47868
= 47869 47886
= 47867 1
* 34193 51
* 34193 127
+ 47889 47890
* 34195 51
* 34195 142
+ 47892 47893
= 47894 1
+ 34193 47890
+ 34195 47893
= 47897 47731
= 47893 1
* 2542 127
* 1 47900
* 26703 142
* 5 47902
= 47903 59
spec 31251 127 31252
refl 47901
law 47906
subst 47904 47900 47684 47905 47907
* 34195 1
* 5 31249
= 47909 47910
spec 85 2542 27665
spec 47911 127 47912
subst 47899 47901 47685 47908 47913
refl 47896
law 47915
subst 47898 47890 47685 47914 47916
+ 1 47893
= 47894 47918
spec 53 34193 5655
refl 47891
law 47921
subst 47919 47889 34193 47920 47922
subst 47895 47896 47856 47917 47923
* 34195 319
+ 47892 47909
= 47925 47926
* 47788 8
* 47788 5
* 47788 1
+ 47929 47930
= 47928 47931
all 47932
spec 74 34193 5655
spec 47933 51 47934
spec 47927 127 47935
subst 47888 47891 47856 47924 47936
refl 47866
law 47938
subst 47887 47864 47856 47937 47939
subst 47870 47871 47857 47885 47940
* 47833 1
+ 47909 341
= 47942 47943
* 47789 1
+ 47930 59
= 47945 47946
all 47947
spec 80 34193 5655
spec 47948 17 47949
spec 47944 21295 47950
subst 47855 47866 47857 47941 47951
subst 47855 47857 47699 47863 47952
refl 47852
law 47954
subst 47854 47846 47699 47953 47955
+ 1 47849
= 47850 47957
= 47848 1
* 64 51
+ 47960 27511
* 1341 51
+ 47962 27651
= 47963 1
+ 64 27511
+ 1341 27651
= 47966 22309
refl 47965
law 47968
subst 47967 27511 27659 27667 47969
+ 1 27651
= 47963 47971
spec 53 64 5655
refl 47961
law 47974
subst 47972 47960 64 47973 47975
subst 47964 47965 47837 47970 47976
* 1341 319
+ 47962 27662
= 47978 47979
* 2542 8
+ 31224 31207
= 47981 47982
all 47983
spec 74 64 5655
spec 47984 51 47985
spec 47980 127 47986
subst 47959 47961 47837 47977 47987
refl 47847
law 47989
subst 47958 47845 47837 47988 47990
subst 47851 47852 47838 47956 47991
* 47834 1
+ 27662 47942
= 47993 47994
* 47744 1
+ 31207 59
= 47996 47997
all 47998
spec 80 64 5655
spec 47999 47830 48000
spec 47995 21295 48001
subst 47836 47847 47838 47992 48002
subst 47836 47838 47701 47844 48003
* 47831 386
* 47834 648
= 48006 47993
refl 48005
law 48008
subst 48007 386 21295 21352 48009
* 1 648
= 47694 48011
= 47693 1
+ 64 34193
+ 48014 17
+ 1341 34195
+ 48016 1
+ 1341 47731
= 48017 48018
spec 47823 34193 47824
spec 48019 17 48020
= 47693 4103
= 47692 1
* 1 47741
* 5 25
+ 1341 59
= 48025 48026
spec 73 5 47178
spec 48027 2542 48028
= 47692 59
= 2415 1
= 2415 42
refl 532
law 48033
subst 48032 436 2542 28003 48034
subst 48031 47744 47741 47753 48035
refl 535
law 48037
subst 48030 532 47741 48036 48038
subst 48023 48024 48014 48029 48039
refl 536
law 48041
subst 48022 535 48014 48040 48042
subst 48013 48015 47831 48021 48043
refl 537
law 48045
subst 48012 536 47831 48044 48046
subst 47829 48005 47832 48010 48047
subst 47829 47832 47701 48004 48048
refl 538
law 48050
subst 47828 537 47701 48049 48051
subst 47697 47702 47691 47827 48052
subst 47696 538 47691 48053 48051
+ 47685 47741
+ 34193 48055
+ 27659 48056
+ 64 48057
+ 17 48058
+ 17 26703
+ 47706 48060
+ 34195 48061
+ 47703 48062
+ 1341 48063
+ 127 48064
= 48065 1
+ 17 48057
+ 64 48067
+ 127 48063
+ 1341 48069
= 48070 22309
= 48069 1
+ 17 48056
+ 27659 48073
+ 127 48062
+ 47703 48075
= 48076 47724
= 48075 1
+ 17 48055
+ 34193 48079
+ 127 48061
+ 34195 48081
= 48082 47731
= 48081 1
+ 47685 47742
+ 127 48060
+ 47706 48086
= 48087 47738
refl 48085
law 48089
subst 48088 47742 47687 47743 48090
+ 127 47738
+ 47706 128
= 48092 48093
spec 16342 47685 16343
spec 48094 47741 48095
subst 48084 48085 47688 48091 48096
refl 48080
law 48098
subst 48083 48079 47688 48097 48099
+ 127 47731
+ 34195 128
= 48101 48102
spec 16342 34193 16343
spec 48103 48055 48104
subst 48078 48080 47689 48100 48105
refl 48074
law 48107
subst 48077 48073 47689 48106 48108
+ 127 47724
+ 47703 128
= 48110 48111
spec 16342 27659 16343
spec 48112 48056 48113
subst 48072 48074 47690 48109 48114
refl 48068
law 48116
subst 48071 48067 47690 48115 48117
+ 127 22309
+ 1341 128
= 48119 48120
spec 16342 64 16343
spec 48121 48057 48122
subst 48066 48068 47691 48118 48123
= 47681 128
= 47680 1
+ 1 1223
+ 51 48127
* 48128 47741
+ 5 1028
+ 51 48130
* 48131 48060
= 48132 1
+ 27659 47856
+ 64 48134
+ 47741 48135
+ 47703 47858
+ 1341 48137
+ 48060 48138
= 48139 1
+ 47685 2542
+ 34193 48141
+ 27659 48142
+ 64 48143
+ 5 48144
+ 47706 26703
+ 34195 48146
+ 47703 48147
+ 1341 48148
+ 17 48149
= 48150 1
+ 5 48143
+ 64 48152
+ 17 48148
+ 1341 48154
= 48155 22309
= 48154 1
+ 5 48142
+ 27659 48158
+ 17 48147
+ 47703 48160
= 48161 47724
= 48160 1
+ 5 48141
+ 34193 48164
+ 17 48146
+ 34195 48166
= 48167 47731
+ 17 47738
+ 47706 25
= 48169 48170
spec 16308 47685 16309
spec 48171 2542 48172
refl 48165
law 48174
subst 48168 48164 48055 48173 48175
+ 17 47731
+ 34195 25
= 48177 48178
spec 16308 34193 16309
spec 48179 48141 48180
subst 48163 48165 48056 48176 48181
refl 48159
law 48183
subst 48162 48158 48056 48182 48184
+ 17 47724
+ 47703 25
= 48186 48187
spec 16308 27659 16309
spec 48188 48142 48189
subst 48157 48159 48057 48185 48190
refl 48153
law 48192
subst 48156 48152 48057 48191 48193
+ 17 22309
+ 1341 25
= 48195 48196
spec 16308 64 16309
spec 48197 48143 48198
subst 48151 48153 48058 48194 48199
+ 2542 48135
+ 5 48201
+ 26703 48138
+ 17 48203
= 48204 25
= 48203 1
+ 2542 48134
+ 64 48207
+ 26703 48137
+ 1341 48209
= 48210 22309
= 48209 1
+ 2542 47856
+ 27659 48213
+ 26703 47858
+ 47703 48215
= 48216 47724
= 48215 1
+ 2542 47685
+ 34193 48219
+ 26703 47706
+ 34195 48221
= 48222 47731
spec 47751 47685 47752
refl 48220
law 48225
subst 48223 48219 48141 48224 48226
+ 26703 47731
+ 34195 47749
= 48228 48229
+ 34917 8
+ 34917 1
+ 5 48232
= 48231 48233
all 48234
spec 34 2542 5655
spec 48235 34193 48236
spec 48230 47685 48237
subst 48218 48220 48142 48227 48238
refl 48214
law 48240
subst 48217 48213 48142 48239 48241
+ 26703 47724
+ 47703 47749
= 48243 48244
spec 48235 27659 48236
spec 48245 47856 48246
subst 48212 48214 48143 48242 48247
refl 48208
law 48249
subst 48211 48207 48143 48248 48250
+ 26703 22309
+ 1341 47749
= 48252 48253
spec 48235 64 48236
spec 48254 48134 48255
subst 48206 48208 48144 48251 48256
refl 48202
law 48258
subst 48205 48201 48144 48257 48259
+ 48060 1
+ 17 47749
= 48261 48262
spec 8114 2542 8115
spec 48263 48135 48264
subst 48140 48202 48145 48260 48265
subst 48140 48145 48058 48200 48266
* 51 47741
* 48127 47741
+ 48268 48269
* 51 48060
* 48130 48060
+ 48271 48272
= 48273 1
+ 47741 48269
+ 48060 48272
= 48276 48261
= 48272 1
+ 27659 47685
+ 48014 48279
+ 47703 47706
+ 48016 48281
= 48282 1
+ 34193 48279
+ 64 48284
+ 34195 48281
+ 1341 48286
= 48287 22309
+ 34195 47724
+ 47703 47731
= 48289 48290
+ 47788 1
+ 5 48292
= 47791 48293
all 48294
spec 34 34193 5655
spec 48295 27659 48296
spec 48291 47685 48297
refl 48285
law 48299
subst 48288 48284 48134 48298 48300
spec 48019 48279 48020
subst 48283 48285 48135 48301 48302
* 1223 47741
+ 48024 48304
* 5 48060
* 1028 48060
+ 48306 48307
= 48308 1
+ 48014 48304
+ 48016 48307
= 48311 48017
= 48307 1
* 1223 5
* 1223 2542
+ 48314 48315
* 1028 17
* 1028 26703
+ 48317 48318
= 48319 1
+ 27659 48315
+ 47703 48318
= 48322 47724
= 48318 1
* 127 2542
* 1 48325
* 142 26703
* 5 48327
= 48328 59
= 48327 1
* 436 127
* 2414 142
= 48332 3968
refl 48331
law 48334
subst 48333 436 2542 28003 48335
= 1 48332
* 142 341
= 35109 48338
spec 34240 17 34241
spec 48339 127 48340
subst 48337 48331 48325 48341 48335
subst 48330 48331 47900 48336 48342
subst 48330 47900 47684 47905 48343
refl 48326
law 48345
subst 48329 48325 47684 48344 48346
spec 34226 2542 34227
subst 48324 48326 47685 48347 48348
refl 48321
law 48350
subst 48323 48315 47685 48349 48351
+ 1 48318
= 48319 48353
= 48317 1
* 5 161
= 48356 59
refl 33361
law 48358
subst 48357 163 962 31245 48359
spec 34226 5 34227
subst 48355 33361 27659 48360 48361
refl 48316
law 48363
subst 48354 48314 27659 48362 48364
subst 48320 48321 48279 48352 48365
* 1028 25
+ 48317 34224
= 48367 48368
* 2532 8
* 2532 5
* 2532 1
+ 48371 48372
= 48370 48373
all 48374
spec 74 1223 5655
spec 48375 5 48376
spec 48369 2542 48377
subst 48313 48316 48279 48366 48378
refl 48310
law 48380
subst 48312 48304 48279 48379 48381
+ 1 48307
= 48308 48383
refl 48305
law 48385
subst 48384 48024 48014 48029 48386
subst 48309 48310 48280 48382 48387
* 48130 1
+ 59 34224
= 48389 48390
spec 79 1223 47204
spec 48391 47741 48392
subst 48278 48305 48280 48388 48393
subst 48278 48280 48135 48303 48394
refl 48275
law 48396
subst 48277 48269 48135 48395 48397
+ 1 48272
= 48273 48399
= 48271 1
* 51 2542
+ 248 48402
* 51 26703
+ 15160 48404
= 48405 1
+ 5 48402
+ 17 48404
= 48408 25
spec 56 2542 5655
refl 48407
law 48411
subst 48409 48402 2542 48410 48412
+ 1 48404
= 48405 48414
refl 48403
law 48416
subst 48415 248 5 43629 48417
subst 48406 48407 47741 48413 48418
* 51 25
+ 15160 55
= 48420 48421
spec 26218 5 26219
spec 48422 2542 48423
subst 48401 48403 47741 48419 48424
refl 48270
law 48426
subst 48400 48268 47741 48425 48427
subst 48274 48275 48136 48398 48428
* 48131 1
+ 55 48389
= 48430 48431
spec 26233 48127 26234
spec 48432 47741 48433
subst 48133 48270 48136 48429 48434
subst 48133 48136 48058 48267 48435
* 48128 532
* 48131 2415
= 48438 48430
refl 48437
law 48440
subst 48439 532 47741 48036 48441
* 1 2415
= 47680 48443
= 753 1
+ 48127 51
+ 48130 51
= 48447 1
+ 51 1223
+ 1 48449
spec 16513 1223 16515
+ 1223 51
+ 1 48452
+ 1028 51
+ 5 48454
= 48455 8
+ 1 1028
= 42920 48457
spec 15 1223 5655
spec 48458 51 48459
refl 48453
law 48461
subst 48456 48452 48449 48460 48462
+ 48130 1
+ 5 42920
= 48464 48465
spec 22 1223 16544
spec 48466 51 48467
subst 48448 48453 48450 48463 48468
subst 48448 48450 48128 48451 48469
s 48127
= 1 48447
+ 48127 0
s 48473
+ 48130 0
s 48475
= 48476 208
add0 48127
law 48478
refl 48474
law 48480
subst 48477 48473 48127 48479 48481
addS 48127 0
law 48483
subst 48448 48474 48471 48482 48484
refl 48446
law 48486
subst 48472 48446 48471 48485 48487
= 753 208
= 655 1
* 16556 5
= 48491 1
+ 248 2321
= 48493 1
+ 1 341
+ 5 2321
= 48496 8
refl 48495
law 48498
subst 48497 341 1223 34232 48499
+ 1 2321
= 48493 48501
refl 26228
law 48503
subst 48502 55 1 26702 48504
subst 48494 48495 48127 48500 48505
spec 43636 1 43637
subst 48492 26228 48127 48506 48507
= 655 64
refl 391
law 48510
subst 48509 386 21295 21352 48511
subst 48490 26227 48127 48508 48512
refl 531
law 48514
subst 48489 391 48127 48513 48515
subst 48445 48471 48446 48488 48516
subst 48445 48446 48128 48470 48517
refl 533
law 48519
subst 48444 531 48128 48518 48520
subst 48126 48437 48129 48442 48521
subst 48126 48129 48058 48436 48522
refl 534
law 48524
subst 48125 533 48058 48523 48525
subst 47682 48059 47691 48124 48526
subst 47682 47691 538 48054 48527
gen 48528
gen 48529
gen 48530
gen 48531
mp 543 47679 48532
intro 48533
imp 510 46546
all 48535
imp 48536 89
all 48537
imp 48538 89
imp 219 48539
all 48540
spec 48540 1 5655
mp 107 48542 40717
intro 48543
imp 390 46546
all 48545
imp 48546 89
all 48547
imp 48548 89
imp 466 48549
imp 48540 48550
all 48551
imp 13359 521
all 48553
imp 48554 89
all 48555
imp 48556 89
imp 112 48557
ind 48540
s 35881
* 48560 1
* 268 0
s 48562
= 48561 48563
imp 48564 89
all 48565
imp 48566 89
imp 13359 48567
all 48568
spec 48555 0 5655
mp 48569 48570 13378
intro 48571
intro 48572
mp 48558 48559 48573
spec 45788 5 45789
mp 117 48575 45791
mp 466 48576 5655
mp 219 5655 48577
* 45302 17
s 48579
= 46556 48580
imp 48581 89
all 48582
imp 48583 89
imp 35280 48584
all 48585
imp 48586 89
all 48587
imp 48588 89
* 471 5
= 48590 46724
imp 48591 89
all 48592
imp 48593 89
imp 48594 89
all 48595
* 601 5
= 48597 46735
imp 48598 89
all 48599
imp 48600 89
imp 48601 89
all 48602
imp 48603 89
imp 2383 48604
imp 19008 48605
imp 45300 48606
imp 4563 48607
imp 4936 2912
imp 332 48609
all 48610
* 772 5
s 46760
= 48612 48613
imp 48614 89
all 48615
imp 48616 89
imp 48617 89
all 48618
imp 48619 89
imp 466 48620
imp 7387 48621
imp 48611 48622
imp 4894 48623
all 48624
imp 451 2630
imp 332 48626
all 48627
* 805 5
* 44653 1
s 48630
= 48629 48631
imp 48632 89
all 48633
imp 48634 89
imp 48635 89
all 48636
imp 48637 89
imp 466 48638
imp 462 48639
imp 48628 48640
imp 4479 48641
all 48642
all 48643
spec 487 127 5655
spec 48644 17 48645
spec 48625 17 48646
spec 48608 5 48647
mp 447 48648 5655
mp 458 48649 5655
mp 19288 48650 19323
mp 827 48651 5655
* 46861 17
s 48653
= 46889 48654
imp 48655 89
all 48656
imp 48657 89
imp 37915 48658
all 48659
imp 48660 89
all 48661
imp 48662 89
= 7 876
imp 48664 89
all 48665
imp 48666 89
* 45541 1
* 45572 17
s 48669
= 48668 48670
imp 48671 89
all 48672
imp 48673 89
imp 48667 48674
all 48675
imp 48676 89
all 48677
imp 48678 89
* 142 48654
+ 48680 17
* 46861 48681
s 48682
= 46889 48683
imp 48684 89
all 48685
imp 48686 89
imp 37915 48687
all 48688
* 17 46724
+ 48690 1
spec 48677 48691 5655
* 805 1
= 48693 5
imp 48694 89
all 48695
imp 48696 89
s 46961
* 46605 48698
* 127 48698
+ 48700 5
* 45302 48701
s 48702
= 1 48683
* 46861 1
s 48705
* 142 48706
+ 48707 1
* 46861 48708
s 48709
* 46863 48706
= 48710 48711
* 45572 1
s 48713
* 5 48714
+ 48715 1
* 45572 48716
s 48717
* 45572 5
s 48719
* 48720 48714
= 48718 48721
all 48722
spec 498 45302 5655
spec 48723 127 48724
spec 48712 5 48725
refl 48703
law 48727
subst 48704 48703 48699 48726 48728
imp 3516 89
* 46863 48654
= 46889 48731
imp 48732 89
all 48733
imp 48734 89
* 45572 282
s 48736
= 48693 48737
imp 48738 89
all 48739
imp 48740 89
* 48737 5
= 48693 48742
imp 48743 89
all 48744
imp 48745 89
imp 48741 48746
= 46815 17
imp 48748 89
all 48749
imp 48750 89
= 46815 69
imp 48752 89
all 48753
imp 48754 89
imp 48751 48755
all 48756
* 208 599
s 48758
spec 352 48759 5655
spec 48757 46605 48760
spec 48747 48698 48761
= 48668 48737
imp 48763 89
all 48764
imp 48765 89
imp 4749 48766
spec 48767 1 5655
spec 224 142 46500
spec 354 142 7074
mp 37915 48770 5655
mp 4576 48769 48771
mp 48730 48772 5655
mp 2423 48768 48773
mp 46893 48762 48774
mp 48735 5655 48775
intro 48776
* 45572 127
s 48778
* 48737 48779
= 48668 48780
imp 48781 89
all 48782
imp 48783 89
subst 1373 1 142 5655 7299
* 876 777
s 48786
* 48787 1
= 48788 5
imp 48789 89
all 48790
imp 48791 89
* 48698 46605
= 1 48731
* 46863 1
* 1 46863
= 48795 48796
spec 66 46605 5655
spec 48797 48698 48798
refl 48699
law 48800
subst 48794 48699 48793 48799 48801
* 44623 1
= 48803 48654
imp 48804 89
all 48805
imp 48806 89
= 48788 48779
imp 48808 89
all 48809
imp 48810 89
* 48779 5
= 48788 48812
imp 48813 89
all 48814
imp 48815 89
imp 48811 48816
* 1930 810
s 48818
* 48819 1
= 48820 17
imp 48821 89
all 48822
imp 48823 89
= 48820 69
imp 48825 89
all 48826
imp 48827 89
imp 48824 48828
all 48829
spec 352 44594 5655
spec 48830 48698 48831
spec 48817 46605 48832
* 44594 17
= 48834 48698
spec 48805 17 5655
mp 48835 48836 5655
intro 48837
mp 48807 48833 48838
subst 48792 48793 48699 48802 48839
subst 48784 142 1 48785 48840
mp 48735 5655 48841
intro 48842
mp 48730 48777 48843
intro 48844
dne 48845
subst 48697 48699 48703 48729 48846
intro 48847
gen 48848
mp 48689 48692 48849
intro 48850
mp 48679 5655 48851
intro 48852
gen 48853
mp 48593 5655 48854
intro 48855
dne 48856
mp 48663 5655 48857
intro 48858
gen 48859
mp 48596 48652 48860
intro 48861
dne 48862
mp 48589 5655 48863
intro 48864
gen 48865
mp 48538 48578 48866
intro 48867
dne 48868
intro 48869
intro 48870
gen 48871
mp 48552 48574 48872
mp 48541 48544 48873
intro 48874
intro 48875
gen 48876
gen 48877
mp 530 48534 48878
intro 48879
* 17 43441
+ 48881 5
* 127 48882
s 48883
= 48884 1
* 17 17
* 5 48886
* 1 48887
+ 1999 1341
+ 48888 48889
+ 51 48890
s 436
* 48892 43441
= 1 48893
= 48893 1
+ 51 1341
+ 51 1999
* 48896 48897
+ 51 2542
* 48899 43475
= 48900 1
+ 48888 1341
+ 48897 48902
* 5 47684
+ 48904 2542
+ 43475 48905
= 48906 1
+ 1999 48902
+ 51 48908
+ 962 48905
+ 51 48910
= 48911 319
+ 48904 1
+ 962 48913
+ 962 1
+ 48904 48915
= 48914 48916
+ 2537 8
+ 5 43479
= 48918 48919
all 48920
spec 34 1999 5655
spec 48921 48888 48922
spec 48917 1341 48923
refl 48909
law 48925
subst 48912 48908 48890 48924 48926
+ 43475 1
+ 51 48915
= 48928 48929
spec 21321 1999 21322
spec 48930 48902 48931
subst 48907 48909 48891 48927 48932
* 51 48897
* 1341 48897
+ 48934 48935
* 51 43475
* 2542 43475
+ 48937 48938
= 48939 1
+ 48897 48935
+ 43475 48938
= 48942 48928
= 48938 1
+ 1341 48888
spec 22312 48888 22313
* 1341 1999
+ 47962 48947
* 2542 51
* 2542 962
+ 48949 48950
= 48951 1
+ 1341 48947
+ 2542 48950
= 48954 22310
= 48950 1
* 1 48886
* 5 48957
* 5 47683
* 17 48959
= 48960 1
* 64 48886
spec 27664 48886 27666
* 59 48886
* 69 47683
* 1 47683
= 48965 48966
refl 48964
law 48968
subst 48967 59 64 27673 48969
= 1 48965
spec 84 48886 27683
subst 48971 48964 48958 48972 48969
subst 48961 48964 48962 48970 48973
subst 48961 48962 48888 48963 48974
* 17 1999
* 5 48976
* 127 962
* 17 48978
= 48979 70
= 48978 1
* 1999 17
spec 35135 17 35136
* 70 17
* 163 127
= 48985 1223
refl 48984
law 48987
subst 48986 70 1999 34775 48988
= 1 48985
spec 27680 17 35145
subst 48990 48984 48976 48991 48988
subst 48981 48984 48982 48989 48992
subst 48981 48982 48957 48983 48993
refl 48977
law 48995
subst 48980 48976 48957 48994 48996
spec 31209 1999 31210
subst 48956 48977 48958 48997 48998
subst 48956 48958 48888 48975 48999
refl 48953
law 49001
subst 48955 48947 48888 49000 49002
+ 1 48950
= 48951 49004
spec 53 1341 5655
refl 48948
law 49007
subst 49005 47962 1341 49006 49008
subst 48952 48953 48945 49003 49009
* 2542 319
+ 48949 31207
= 49011 49012
* 26703 8
+ 35127 31249
= 49014 49015
all 49016
spec 74 1341 5655
spec 49017 51 49018
spec 49013 1999 49019
subst 48944 48948 48945 49010 49020
subst 48944 48945 48902 48946 49021
refl 48941
law 49023
subst 48943 48935 48902 49022 49024
+ 1 48938
= 48939 49026
= 48937 1
* 51 1999
+ 26195 49029
* 51 962
+ 26195 49031
= 49032 1
+ 51 49029
+ 51 49031
= 49035 319
spec 56 1999 5655
refl 49034
law 49038
subst 49036 49029 1999 49037 49039
+ 1 49031
= 49032 49041
refl 49030
law 49043
subst 49042 26195 51 26207 49044
subst 49033 49034 48897 49040 49045
spec 26214 1999 26220
subst 49028 49030 48897 49046 49047
refl 48936
law 49049
subst 49027 48934 48897 49048 49050
subst 48940 48941 48903 49025 49051
* 48899 1
+ 55 31207
= 49053 49054
spec 26233 1341 26234
spec 49055 48897 49056
subst 48901 48936 48903 49052 49057
subst 48901 48903 48891 48933 49058
* 48896 489
* 48899 43441
= 49061 49053
= 43441 1
+ 1999 51
+ 1 962
= 48915 49065
spec 15 1999 5655
spec 49066 51 49067
s 1999
= 1 43478
= 43478 1
+ 1999 0
s 49072
= 43495 208
add0 1999
law 49075
refl 49073
law 49077
subst 49074 49072 1999 49076 49078
addS 1999 0
law 49080
subst 49071 49073 49069 49079 49081
refl 49064
law 49083
subst 49070 49064 49069 49082 49084
= 43441 208
refl 489
law 49087
subst 49086 70 1999 34775 49088
subst 49063 49069 49064 49085 49089
subst 49063 49064 48897 49068 49090
refl 49060
law 49092
subst 49062 489 48897 49091 49093
* 1 43441
= 48893 49095
= 48892 1
+ 1341 51
spec 22312 51 22313
s 1341
+ 2542 51
= 1 49101
= 49101 1
+ 1341 0
s 49104
s 28007
= 49106 208
add0 1341
law 49108
refl 49105
law 49110
subst 49107 49104 1341 49109 49111
addS 1341 0
law 49113
subst 49103 49105 49100 49112 49114
refl 49098
law 49116
subst 49102 49098 49100 49115 49117
= 48892 208
refl 494
law 49120
subst 49119 69 1341 22304 49121
subst 49097 49100 49098 49118 49122
subst 49097 49098 48896 49099 49123
refl 495
law 49125
subst 49096 494 48896 49124 49126
subst 48895 49060 48898 49094 49127
subst 48895 48898 48891 49059 49128
subst 48894 495 48891 49129 49126
+ 48890 51
+ 962 2542
+ 48904 49132
+ 49133 51
= 49134 1
+ 51 48889
+ 48888 49136
+ 48904 319
+ 51 48913
= 49138 49139
* 17 47705
+ 49141 8
+ 49141 1
+ 5 49143
= 49142 49144
all 49145
spec 34 48888 5655
spec 49146 51 49147
spec 49140 48889 49148
+ 48889 51
+ 48888 49150
+ 49132 51
+ 48904 49152
= 49153 48913
= 49152 1
+ 1999 48896
+ 962 319
= 49157 48929
spec 48921 51 48922
spec 49158 1341 49159
+ 1999 49098
+ 962 49101
= 49162 48915
refl 49161
law 49164
subst 49163 49098 48896 49099 49165
+ 49132 1
+ 962 22310
= 49167 49168
+ 2537 5
+ 49170 1
= 49171 48918
all 49172
spec 23 1999 5655
spec 49173 1341 49174
spec 49169 51 49175
subst 49155 49161 49156 49166 49176
subst 49155 49156 49136 49160 49177
refl 49151
law 49179
subst 49154 49150 49136 49178 49180
+ 49133 1
+ 48904 49167
= 49182 49183
+ 49141 5
+ 49185 1
= 49186 49142
all 49187
spec 23 48888 5655
spec 49188 48889 49189
spec 49184 51 49190
subst 49135 49151 49137 49181 49191
subst 49135 49137 48891 49149 49192
s 48890
= 1 49134
+ 48890 0
s 49196
+ 49133 0
s 49198
= 49199 208
add0 48890
law 49201
refl 49197
law 49203
subst 49200 49196 48890 49202 49204
addS 48890 0
law 49206
subst 49135 49197 49194 49205 49207
refl 49131
law 49209
subst 49195 49131 49194 49208 49210
= 48884 208
= 48883 1
* 1 1341
+ 49214 5
+ 1 49215
* 17 49216
+ 31204 17
+ 5 49218
* 127 49219
= 49220 1
* 17 49215
+ 70 49222
* 127 49218
+ 163 49224
= 49225 1
+ 1999 49222
+ 962 49224
= 49228 48915
= 49224 1
* 17 49214
+ 49231 69
* 127 31204
+ 49233 436
= 49234 1
+ 48888 69
+ 48904 436
= 49237 48913
refl 49236
law 49239
subst 49238 69 1341 22304 49240
= 49234 22417
= 49233 1
* 17 1341
* 1 49244
* 5 48325
= 49246 59
= 48325 1
* 1341 17
spec 31209 17 31210
* 69 17
= 48331 1223
refl 49251
law 49253
subst 49252 69 1341 22304 49254
= 1 48331
spec 31231 17 31237
subst 49256 49251 49244 49257 49254
subst 49248 49251 49249 49255 49258
subst 49248 49249 48887 49250 49259
refl 49245
law 49261
subst 49247 49244 48887 49260 49262
* 1999 1341
spec 35135 1341 35136
* 70 1341
* 163 2542
= 49267 34193
refl 49266
law 49269
subst 49268 70 1999 34775 49270
= 1 49267
spec 27680 1341 35145
subst 49272 49266 49231 49273 49270
subst 49243 49266 49264 49271 49274
subst 49243 49264 49245 49265 49275
subst 49243 49245 48888 49263 49276
refl 49232
law 49278
subst 49242 49231 48888 49277 49279
subst 49235 49236 48902 49241 49280
+ 31204 1
* 127 49282
+ 49233 341
= 49283 49284
spec 22430 49214 22431
spec 49285 5 49286
subst 49230 49232 48902 49281 49287
refl 49227
law 49289
subst 49229 49222 48902 49288 49290
+ 1 49224
= 49225 49292
refl 49223
law 49294
subst 49293 70 1999 34775 49295
subst 49226 49227 48908 49291 49296
spec 22430 1 22431
spec 47141 49215 49298
subst 49221 49223 48908 49297 49299
subst 49221 48908 48890 48924 49300
= 48883 341
= 48882 1
+ 49215 1
+ 49218 5
= 49305 1
+ 49214 13
+ 31204 8
+ 5 49282
= 49308 49309
* 17 26703
+ 49311 8
+ 49311 1
+ 5 49313
= 49312 49314
all 49315
spec 34 49214 5655
spec 49316 1 49317
spec 49310 5 49318
+ 49214 8
+ 31204 18
= 49321 49282
refl 49320
law 49323
subst 49322 8 13 24514 49324
+ 49218 1
+ 31204 25
= 49326 49327
+ 49311 5
+ 49329 1
= 49330 49312
all 49331
spec 23 49214 5655
spec 49332 5 49333
spec 49328 1 49334
subst 49306 49320 49307 49325 49335
subst 49306 49307 49216 49319 49336
= 48882 13
= 48881 1
* 5 48897
* 17 43475
= 49341 1
+ 5 49214
spec 17682 49214 17683
* 5 1999
+ 47126 49345
+ 22408 31227
= 49347 1
+ 5 49345
+ 17 31227
= 49350 25
= 31227 1
* 64 17
spec 27664 17 27666
* 59 17
= 30571 1223
refl 49355
law 49357
subst 49356 59 64 27673 49358
= 1 30571
spec 84 17 27683
subst 49360 49355 49345 49361 49358
subst 49352 49355 49353 49359 49362
subst 49352 49353 49214 49354 49363
refl 49349
law 49365
subst 49351 49345 49214 49364 49366
+ 1 31227
= 49347 49368
refl 49346
law 49370
subst 49369 47126 5 39640 49371
subst 49348 49349 49343 49367 49372
spec 47157 1999 47158
subst 49342 49346 49343 49373 49374
subst 49342 49343 49215 49344 49375
= 48881 70
refl 490
law 49378
subst 49377 489 48897 49091 49379
subst 49339 49340 49215 49376 49380
refl 491
law 49382
subst 49338 490 49215 49381 49383
subst 49303 49304 49216 49337 49384
refl 492
law 49386
subst 49302 491 49216 49385 49387
subst 49213 49217 48890 49301 49388
refl 493
law 49390
subst 49212 492 48890 49389 49391
subst 48885 49194 49131 49211 49392
subst 48885 49131 48891 49193 49393
subst 48885 48891 495 49130 49394
gen 49395
gen 49396
gen 49397
mp 499 48880 49398
intro 49399
* 41483 5
* 44594 1
s 49402
= 49401 49403
imp 49404 89
all 49405
imp 49406 89
imp 49407 89
all 49408
imp 49409 89
= 58 282
imp 49411 89
all 49412
spec 45299 208 5655
spec 323 1 5655
mp 323 49414 49415
spec 29067 127 29068
+ 208 5
= 49418 17
spec 508 5 5655
+ 6 17
= 49421 1
+ 51 13
+ 183 5
= 1 49424
= 49424 1
+ 21764 5
= 49427 1
+ 51 18
= 49429 319
refl 16512
law 49431
subst 49430 8 13 24514 49432
+ 21764 1
= 49434 16316
spec 21321 5 21322
spec 49435 1 49436
subst 49428 16512 49423 49433 49437
= 49424 13
refl 7
law 49440
subst 49439 6 16291 21922 49441
subst 49426 21319 49423 49438 49442
subst 49425 7 49423 49443 49441
+ 319 5
spec 21321 1 21322
spec 21320 5 49446
= 49421 42
refl 49418
law 49449
subst 49448 208 319 40647 49450
subst 49422 49445 49423 49447 49451
subst 49422 49423 7 49444 49452
subst 49422 7 17 5655 49453
mp 49419 49420 49454
intro 49455
mp 510 49417 49456
mp 4621 49457 5655
mp 2383 49416 49458
* 45436 5
s 48803
= 49460 49461
imp 49462 89
all 49463
imp 49464 89
imp 49465 89
all 49466
imp 49467 89
* 41483 1
* 41482 41482
* 41482 49470
s 49471
= 49469 49472
imp 49473 89
all 49474
= 319 41482
imp 49476 89
all 49477
imp 49478 89
spec 434 467 5655
spec 32206 282 32207
mp 32196 49481 32209
mp 4894 49482 5655
mp 49479 49480 49483
* 650 777
s 49485
* 49486 5
s 48788
= 49487 49488
imp 49489 89
all 49490
imp 49491 89
imp 49492 89
all 49493
imp 49494 89
* 648 45435
* 43405 49496
+ 49497 5
* 45436 49498
= 49499 49461
imp 49500 89
all 49501
imp 49502 89
* 386 41482
* 10984 49504
+ 49505 1
spec 49493 49506 5655
* 41483 49506
* 44594 49505
s 49509
= 49508 49510
spec 49501 49505 5655
= 49499 1
* 41483 49505
+ 49514 49469
* 45436 49497
+ 49516 49460
= 49517 1
+ 49514 49472
* 45435 45435
* 45435 49520
s 49521
+ 49516 49522
= 49523 1
* 600 49505
s 49525
+ 49514 49526
* 26123 49497
s 49528
+ 49516 49529
= 49530 1
+ 41483 600
* 49532 49505
s 49533
+ 45436 26123
* 49535 49497
s 49536
* 1 49497
s 49538
= 49537 49539
= 1 44623
= 44623 1
+ 386 183
* 49543 599
s 49544
* 21283 606
s 49546
= 49547 1
+ 41482 600
s 49549
= 1 49535
+ 45436 1
+ 45435 1
s 49553
= 49552 49554
spec 11 41482 5655
spec 49555 600 49556
refl 49532
law 49558
subst 49551 49532 49550 49557 49559
= 49547 208
* 21283 1
+ 658 391
= 49562 49563
+ 650 5
* 49565 1
+ 32094 59
= 49566 49567
all 49568
spec 80 386 5655
spec 49569 183 49570
spec 49564 599 49571
refl 49545
law 49573
subst 49561 49544 49549 49572 49574
subst 49548 49550 49532 49560 49575
s 21699
= 44623 49577
+ 386 17
s 49579
= 1 21283
addS 386 17
law 49582
refl 49543
law 49584
subst 49581 49543 49580 49583 49585
= 650 208
+ 648 127
= 1 49588
refl 49579
law 49590
subst 49589 49579 142 5655 49591
refl 648
law 49593
subst 49587 142 49579 49592 49594
subst 21358 49580 49543 49586 49595
refl 44594
law 49597
subst 49578 648 49543 49596 49598
subst 49542 49545 49532 49576 49599
subst 49541 44594 49532 49600 49598
refl 49534
law 49602
subst 49540 49532 44594 49601 49603
+ 49514 49525
s 49605
+ 49516 49528
s 49607
= 49608 208
= 1 49536
* 49535 1
* 45436 1
* 26123 1
+ 49612 49613
= 49611 49614
+ 49486 5
* 49616 1
* 49486 1
+ 49618 59
= 49617 49619
all 49620
spec 80 41483 5655
spec 49621 600 49622
spec 49615 49505 49623
refl 49533
law 49625
subst 49610 49533 49605 49624 49626
refl 49606
law 49628
subst 49609 49605 49533 49627 49629
addS 49514 49525
law 49631
subst 49531 49606 49534 49630 49632
subst 49531 49534 49510 49604 49633
+ 49516 208
= 49523 49635
= 1 49528
= 49528 1
* 183 10984
* 599 49504
* 49639 49640
* 606 49496
* 1 49642
= 49643 49521
* 386 43405
= 1 49645
= 49645 1
* 386 1476
* 648 41254
= 49649 658
refl 49648
law 49651
subst 49650 1476 599 5655 49652
+ 31204 962
+ 1341 49654
+ 5 49655
= 1 49649
= 49649 1
+ 5 1341
* 21295 49659
* 16556 47686
= 49661 1
+ 49659 49654
+ 47686 1
+ 17 22310
= 49664 49665
spec 8114 1341 8115
spec 49666 49654 49667
* 51 49659
* 127 49659
+ 49669 49670
* 51 47686
* 142 47686
+ 49672 49673
= 49674 1
+ 49659 49670
+ 47686 49673
= 49677 49664
= 49673 1
+ 962 31204
spec 43481 31204 43482
* 127 1341
+ 163 49682
* 142 2542
+ 161 49684
= 49685 1
+ 962 49682
+ 2537 49684
= 49688 43479
= 49684 1
* 5 436
* 17 2414
= 49692 70
refl 49691
law 49694
subst 49693 436 2542 28003 49695
* 962 17
spec 34253 17 34254
* 163 17
* 161 127
= 49700 1223
refl 49699
law 49702
subst 49701 163 962 31245 49703
= 1 49700
spec 39171 17 39172
subst 49705 49699 49682 49706 49703
subst 49690 49699 49697 49704 49707
subst 49690 49697 49691 49698 49708
subst 49690 49691 31204 49696 49709
refl 49687
law 49711
subst 49689 49682 31204 49710 49712
+ 1 49684
= 49685 49714
refl 49683
law 49716
subst 49715 163 962 31245 49717
subst 49686 49687 49680 49713 49718
* 142 25
+ 161 1706
= 49720 49721
* 282 8
+ 2289 1917
= 49723 49724
all 49725
spec 74 127 5655
spec 49726 5 49727
spec 49722 1341 49728
subst 49679 49683 49680 49719 49729
subst 49679 49680 49654 49681 49730
refl 49676
law 49732
subst 49678 49670 49654 49731 49733
+ 1 49673
= 49674 49735
= 49672 1
* 51 1341
+ 248 49738
+ 15160 48402
= 49740 1
+ 5 49738
+ 17 48402
= 49743 25
spec 56 1341 5655
refl 49742
law 49746
subst 49744 49738 1341 49745 49747
+ 1 48402
= 49740 49749
refl 49739
law 49751
subst 49750 248 5 43629 49752
subst 49741 49742 49659 49748 49753
spec 48422 1341 48423
subst 49737 49739 49659 49754 49755
refl 49671
law 49757
subst 49736 49669 49659 49756 49758
subst 49675 49676 49663 49734 49759
spec 43636 49659 43637
subst 49662 49671 49663 49760 49761
subst 49662 49663 49656 49668 49762
* 21295 1476
* 16556 41254
= 49765 43634
= 41254 1
* 21764 5
* 21295 17
= 49769 1
+ 248 69
+ 15160 436
= 49772 1
+ 5 69
+ 17 436
= 49775 25
refl 49774
law 49777
subst 49776 69 1341 22304 49778
= 49772 22417
refl 49771
law 49781
subst 49780 248 5 43629 49782
subst 49773 49774 49659 49779 49783
spec 26229 5 26235
subst 49770 49771 49659 49784 49785
= 41254 1999
refl 1476
law 49788
subst 49787 183 21764 21969 49789
subst 49767 49768 49659 49786 49790
refl 49764
law 49792
subst 49766 1476 49659 49791 49793
* 1 41254
= 49649 49795
subst 49796 386 21295 21352 49652
subst 49658 49764 49660 49794 49797
subst 49658 49660 49656 49763 49798
subst 49657 49648 49656 49799 49652
* 21764 43612
+ 17 2537
* 21295 49802
= 49803 1
+ 1341 31204
+ 43612 49805
+ 2542 49311
+ 49802 49807
= 49808 1
+ 962 49805
+ 5 49810
+ 2537 49807
+ 17 49812
= 49813 25
= 49812 1
+ 1341 49680
+ 2537 49311
+ 2542 49817
= 49818 22310
refl 49816
law 49820
subst 49819 49680 49654 49681 49821
+ 2537 22310
+ 2542 43479
= 49823 49824
+ 884 8
+ 884 1
+ 5 49827
= 49826 49828
all 49829
spec 34 962 5655
spec 49830 1341 49831
spec 49825 31204 49832
subst 49815 49816 49655 49822 49833
refl 49811
law 49835
subst 49814 49810 49655 49834 49836
+ 49802 1
+ 17 43479
= 49838 49839
spec 8114 962 8115
spec 49840 49805 49841
subst 49809 49811 49656 49837 49842
* 51 43612
* 17 43612
+ 49844 49845
* 51 49802
* 127 49802
+ 49847 49848
= 49849 1
+ 43612 49845
+ 49802 49848
= 49852 49838
= 49848 1
+ 69 31227
+ 436 31228
= 49856 1
+ 1341 31227
+ 2542 31228
= 49859 22310
refl 49858
law 49861
subst 49860 31227 31204 31241 49862
+ 1 31228
= 49856 49864
refl 49855
law 49866
subst 49865 69 1341 22304 49867
subst 49857 49858 49805 49863 49868
* 127 25
+ 436 341
= 49870 49871
spec 22430 5 22431
spec 49872 962 49873
subst 49854 49855 49805 49869 49874
refl 49851
law 49876
subst 49853 49845 49805 49875 49877
+ 1 49848
= 49849 49879
= 49847 1
+ 248 49031
* 51 2537
+ 15160 49883
= 49884 1
+ 5 49031
+ 17 49883
= 49887 25
spec 56 962 5655
refl 49886
law 49890
subst 49888 49031 962 49889 49891
+ 1 49883
= 49884 49893
refl 49882
law 49895
subst 49894 248 5 43629 49896
subst 49885 49886 43612 49892 49897
spec 48422 962 48423
subst 49881 49882 43612 49898 49899
refl 49846
law 49901
subst 49880 49844 43612 49900 49902
subst 49850 49851 49806 49878 49903
spec 26229 43612 26235
subst 49804 49846 49806 49904 49905
subst 49804 49806 49656 49843 49906
* 21764 10984
* 21295 43405
= 49909 26227
refl 49908
law 49911
subst 49910 10984 43612 43644 49912
* 1 43405
= 49645 49914
refl 49639
law 49916
subst 49915 183 21764 21969 49917
subst 49647 49908 49801 49913 49918
subst 49647 49801 49656 49907 49919
subst 49647 49656 49648 49800 49920
subst 49647 49648 41482 49653 49921
subst 49646 49639 41482 49922 49917
* 45435 1
= 49924 49521
= 1 49642
= 49642 1
* 599 386
* 49928 41482
* 606 648
* 49930 45435
* 1 45435
= 49931 49932
spec 21700 386 21701
refl 49929
law 49935
subst 49933 49928 41482 49934 49936
= 1 49931
* 49930 1
* 606 658
= 49939 49940
spec 36649 386 36650
spec 49941 41482 49942
subst 49938 49929 49640 49943 49936
subst 49927 49929 49470 49937 49944
refl 49640
law 49946
subst 49926 49640 49470 49945 49947
refl 49471
law 49949
subst 49925 49470 49640 49948 49950
subst 49644 41482 49639 49923 49951
* 43405 1
* 26123 49953
* 49645 2685
= 49954 49955
* 44578 59
* 655 5718
= 49957 49958
all 49959
* 32106 59
* 1094 70
= 49961 49962
all 49963
all 49964
spec 442 183 5655
spec 49965 599 49966
spec 49960 10984 49967
spec 49956 49504 49968
subst 49638 49641 49471 49952 49969
refl 49525
law 49971
subst 49637 49525 49471 49970 49972
refl 49519
law 49974
subst 49636 49471 49525 49973 49975
subst 49524 49527 49510 49634 49976
+ 49516 1
= 49517 49978
refl 49515
law 49980
subst 49979 49469 49472 5655 49981
subst 49518 49519 49510 49977 49982
+ 49497 1
* 45436 49984
+ 49516 49612
= 49985 49986
* 49486 8
+ 49487 49618
= 49988 49989
all 49990
spec 74 41483 5655
spec 49991 49505 49992
spec 49987 1 49993
subst 49513 49515 49510 49983 49994
mp 49511 49512 49995
intro 49996
mp 49503 49507 49997
intro 49998
mp 49495 5655 49999
intro 50000
gen 50001
mp 49475 49484 50002
intro 50003
dne 50004
mp 49468 5655 50005
intro 50006
gen 50007
mp 49413 49459 50008
intro 50009
dne 50010
mp 49410 5655 50011
intro 50012
gen 50013
mp 465 5655 50014
intro 50015
dne 50016
intro 50017
intro 50018
intro 50019
intro 50020
gen 50021
gen 50022
gen 50023
gen 50024
mp 488 49400 50025
intro 50026
* 2414 69
= 50028 1
* 127 83
* 127 69
* 142 50031
= 50032 1
* 127 27663
* 161 163
= 1 50035
spec 39171 70 39172
refl 438
law 50038
subst 50036 438 50034 50037 50039
= 50032 1706
= 50031 1
= 1 31242
= 31242 1
= 31242 70
refl 27663
law 50046
subst 50045 70 1999 34775 50047
subst 50044 49345 49214 49364 50048
subst 50043 27663 49214 50049 50047
* 17 64
= 49682 1
= 49691 59
refl 2782
law 50054
subst 50053 69 1341 22304 50055
* 1999 5
spec 35135 5 35136
* 70 5
= 49699 1999
refl 50059
law 50061
subst 50060 70 1999 34775 50062
= 1 49699
spec 27680 5 35145
subst 50064 50059 50051 50065 50062
subst 50052 50059 50057 50063 50066
subst 50052 50057 2782 50058 50067
subst 50052 2782 49214 50056 50068
= 50031 341
refl 83
law 50071
subst 50070 59 64 27673 50072
subst 50042 50051 49214 50069 50073
subst 50042 49214 27663 50050 50074
refl 50030
law 50076
subst 50041 83 27663 50075 50077
subst 50033 50034 438 50040 50078
spec 48339 59 48340
subst 50029 50030 438 50079 50080
gen 50081
gen 50082
gen 50083
gen 50084
mp 443 50027 50085
intro 50086
* 17 48886
s 50088
= 2985 50089
imp 50090 89
all 50091
imp 50092 89
s 59
* 6 50094
= 50095 429
spec 50091 50094 5655
s 64
* 208 50098
* 1 1
* 1 50100
s 50101
= 50099 50102
* 6 5
s 50104
* 27846 50105
= 50106 1
+ 50100 50101
+ 50100 50108
+ 50100 50109
+ 1 50110
+ 1 50111
+ 1 50112
+ 51 50113
+ 51 50114
* 208 208
* 208 50116
s 50117
* 6 6
* 6 50119
s 50120
= 1 50121
= 50121 1
+ 50114 51
+ 427 428
+ 427 50125
+ 427 50126
+ 5 50127
+ 5 50128
+ 5 50129
+ 51 50130
+ 50131 51
= 50132 1
+ 50113 51
+ 51 50134
+ 50130 51
+ 51 50136
= 50137 319
= 50136 1
+ 51 50112
+ 1 50140
spec 16513 50112 16515
+ 50112 51
+ 1 50143
+ 50129 51
+ 5 50145
= 50146 8
= 50145 1
+ 51 50111
+ 1 50149
spec 16513 50111 16515
+ 50111 51
+ 1 50152
+ 50128 51
+ 5 50154
= 50155 8
= 50154 1
+ 51 50110
+ 1 50158
spec 16513 50110 16515
+ 50110 51
+ 1 50161
+ 50127 51
+ 5 50163
= 50164 8
= 50163 1
+ 51 50109
+ 50100 50167
+ 427 319
+ 427 1
+ 51 50170
= 50169 50171
+ 48886 8
+ 48886 1
+ 5 50174
= 50173 50175
all 50176
spec 34 50100 5655
spec 50177 51 50178
spec 50172 50109 50179
+ 50109 51
+ 50100 50181
+ 50126 51
+ 427 50183
= 50184 50170
= 50183 1
+ 51 50108
+ 50100 50187
spec 50172 50108 50179
+ 50108 51
+ 50100 50190
+ 50125 51
+ 427 50192
= 50193 50170
= 50192 1
+ 51 50101
+ 50100 50196
spec 50172 50101 50179
+ 50101 51
+ 50100 50199
+ 428 51
+ 427 50201
= 50202 50170
+ 428 1
+ 1 428
= 50204 50205
spec 15 50101 5655
spec 50206 51 50207
refl 50200
law 50209
subst 50203 50199 50196 50208 50210
+ 50125 1
+ 427 50204
= 50212 50213
+ 48886 5
+ 50215 1
= 50216 50173
all 50217
spec 23 50100 5655
spec 50218 50101 50219
spec 50214 51 50220
subst 50195 50200 50197 50211 50221
subst 50195 50197 50187 50198 50222
refl 50191
law 50224
subst 50194 50190 50187 50223 50225
+ 50126 1
+ 427 50212
= 50227 50228
spec 50218 50108 50219
spec 50229 51 50230
subst 50186 50191 50188 50226 50231
subst 50186 50188 50167 50189 50232
refl 50182
law 50234
subst 50185 50181 50167 50233 50235
+ 50127 1
+ 427 50227
= 50237 50238
spec 50218 50109 50219
spec 50239 51 50240
subst 50166 50182 50168 50236 50241
subst 50166 50168 50158 50180 50242
refl 50162
law 50244
subst 50165 50161 50158 50243 50245
+ 50128 1
+ 5 50237
= 50247 50248
spec 22 50110 16544
spec 50249 51 50250
subst 50157 50162 50159 50246 50251
subst 50157 50159 50149 50160 50252
refl 50153
law 50254
subst 50156 50152 50149 50253 50255
+ 50129 1
+ 5 50247
= 50257 50258
spec 22 50111 16544
spec 50259 51 50260
subst 50148 50153 50150 50256 50261
subst 50148 50150 50140 50151 50262
refl 50144
law 50264
subst 50147 50143 50140 50263 50265
+ 50130 1
+ 5 50257
= 50267 50268
spec 22 50112 16544
spec 50269 51 50270
subst 50139 50144 50141 50266 50271
subst 50139 50141 50114 50142 50272
refl 50135
law 50274
subst 50138 50134 50114 50273 50275
+ 50131 1
+ 51 50267
= 50277 50278
spec 21321 50113 21322
spec 50279 51 50280
subst 50133 50135 50115 50276 50281
s 50114
= 1 50132
+ 50114 0
s 50285
+ 50131 0
s 50287
= 50288 208
add0 50114
law 50290
refl 50286
law 50292
subst 50289 50285 50114 50291 50293
addS 50114 0
law 50295
subst 50133 50286 50283 50294 50296
refl 50124
law 50298
subst 50284 50124 50283 50297 50299
= 50121 208
= 50120 1
+ 1 50100
+ 1 50303
+ 51 50304
* 319 50305
+ 5 427
+ 5 50307
+ 51 50308
* 16291 50309
= 50310 1
+ 1 50109
+ 50305 50312
+ 5 50126
+ 50309 50314
= 50315 1
+ 50304 50312
+ 51 50317
+ 50308 50314
+ 51 50319
= 50320 319
= 50319 1
+ 50303 50312
+ 1 50323
+ 50307 50314
+ 5 50325
= 50326 8
= 50325 1
+ 50100 50312
+ 1 50329
+ 427 50314
+ 5 50331
= 50332 8
+ 427 8
+ 5 50170
= 50334 50335
spec 50177 1 50178
spec 50336 50109 50337
refl 50330
law 50339
subst 50333 50329 50111 50338 50340
+ 50307 1
= 50342 50335
spec 22 50100 16544
spec 50343 50312 50344
subst 50328 50330 50112 50341 50345
refl 50324
law 50347
subst 50327 50323 50112 50346 50348
+ 50308 1
+ 5 50342
= 50350 50351
spec 22 50303 16544
spec 50352 50312 50353
subst 50322 50324 50113 50349 50354
refl 50318
law 50356
subst 50321 50317 50113 50355 50357
+ 50309 1
+ 51 50350
= 50359 50360
spec 21321 50304 21322
spec 50361 50312 50362
subst 50316 50318 50114 50358 50363
* 51 50305
* 1 50305
+ 50365 50366
* 51 50309
* 5 50309
+ 50368 50369
= 50370 1
+ 50305 50366
+ 50309 50369
= 50373 50359
= 50369 1
* 1 50304
+ 52 50376
* 5 50308
+ 47126 50378
= 50379 1
+ 1 50376
+ 5 50378
= 50382 8
= 50378 1
* 1 50303
+ 50100 50385
* 5 50307
+ 427 50387
= 50388 50170
* 5 8
+ 427 59
= 50390 50391
spec 73 1 47178
spec 50392 50100 50393
refl 50386
law 50395
subst 50389 50385 50108 50394 50396
spec 50392 50303 50393
subst 50384 50386 50109 50397 50398
refl 50381
law 50400
subst 50383 50376 50109 50399 50401
+ 1 50378
= 50379 50403
refl 50377
law 50405
subst 50404 52 1 47186 50406
subst 50380 50381 50312 50402 50407
spec 47193 50304 47194
subst 50375 50377 50312 50408 50409
refl 50372
law 50411
subst 50374 50366 50312 50410 50412
+ 1 50369
= 50370 50414
= 50368 1
* 51 50304
+ 26195 50417
* 51 50308
+ 26195 50419
= 50420 1
+ 51 50417
+ 51 50419
= 50423 319
= 50419 1
* 51 50303
+ 55 50426
* 51 50307
+ 248 50428
= 50429 1
+ 1 50426
+ 5 50428
= 50432 8
= 50428 1
* 51 50100
+ 55 50435
* 51 427
+ 248 50437
= 50438 1
+ 1 50435
+ 5 50437
= 50441 8
spec 56 50100 5655
refl 50440
law 50444
subst 50442 50435 50100 50443 50445
+ 1 50437
= 50438 50447
refl 50436
law 50449
subst 50448 55 1 26702 50450
subst 50439 50440 50303 50446 50451
spec 26218 1 26219
spec 26217 50100 50453
subst 50434 50436 50303 50452 50454
refl 50431
law 50456
subst 50433 50426 50303 50455 50457
+ 1 50428
= 50429 50459
refl 50427
law 50461
subst 50460 55 1 26702 50462
subst 50430 50431 50304 50458 50463
spec 26217 50303 50453
subst 50425 50427 50304 50464 50465
refl 50422
law 50467
subst 50424 50417 50304 50466 50468
+ 1 50419
= 50420 50470
refl 50418
law 50472
subst 50471 26195 51 26207 50473
subst 50421 50422 50305 50469 50474
spec 26214 50304 26220
subst 50416 50418 50305 50475 50476
refl 50367
law 50478
subst 50415 50365 50305 50477 50479
subst 50371 50372 50313 50413 50480
spec 26233 1 26234
spec 26232 50305 50482
subst 50311 50367 50313 50481 50483
subst 50311 50313 50114 50364 50484
* 319 50116
* 16291 50119
= 50487 26230
= 50119 1
* 319 319
* 16291 16291
= 50491 1
+ 319 50303
spec 21320 50303 49446
* 1 319
+ 26212 50495
* 51 16291
* 5 16291
+ 50497 50498
= 50499 1
+ 319 50495
+ 16291 50498
= 50502 21319
= 50498 1
+ 52 50100
+ 47126 427
+ 1 427
= 50506 50507
refl 50505
law 50509
subst 50508 52 1 47186 50510
spec 47193 1 47194
subst 50504 50505 50303 50511 50512
refl 50501
law 50514
subst 50503 50495 50303 50513 50515
+ 1 50498
= 50499 50517
= 50497 1
+ 26195 248
= 50520 1
+ 51 55
+ 51 248
= 50523 319
refl 50522
law 50525
subst 50524 55 1 26702 50526
+ 1 248
= 50520 50528
refl 26213
law 50530
subst 50529 26195 51 26207 50531
subst 50521 50522 319 50527 50532
spec 26214 1 26220
subst 50519 26213 319 50533 50534
refl 50496
law 50536
subst 50518 26212 319 50535 50537
subst 50500 50501 50493 50516 50538
spec 26232 319 50482
subst 50492 50496 50493 50539 50540
subst 50492 50493 50305 50494 50541
* 319 208
* 16291 6
= 50544 26230
refl 50543
law 50546
subst 50545 208 319 40647 50547
* 1 6
= 50119 50549
refl 50116
law 50551
subst 50550 208 319 40647 50552
subst 50489 50543 50490 50548 50553
subst 50489 50490 50305 50542 50554
refl 50486
law 50556
subst 50488 50116 50305 50555 50557
* 1 50119
= 50120 50559
refl 50117
law 50561
subst 50560 208 319 40647 50562
subst 50302 50486 50306 50558 50563
subst 50302 50306 50114 50485 50564
refl 50118
law 50566
subst 50301 50117 50114 50565 50567
subst 50123 50283 50124 50300 50568
subst 50123 50124 50115 50282 50569
subst 50122 50118 50115 50570 50567
+ 51 319
+ 51 50303
* 50572 50573
+ 51 16291
+ 51 50307
* 50575 50576
= 50577 1
+ 1 50312
+ 51 50579
+ 50573 50580
+ 5 50314
+ 51 50582
+ 50576 50583
= 50584 1
+ 50303 50580
+ 51 50586
+ 50307 50583
+ 51 50588
= 50589 319
= 50588 1
+ 50100 50580
+ 1 50592
+ 427 50583
+ 5 50594
= 50595 8
= 50594 1
+ 50100 50579
+ 51 50598
+ 427 50582
+ 51 50600
= 50601 319
= 50600 1
spec 50336 50312 50337
subst 50603 50330 50112 50341 50604
refl 50599
law 50606
subst 50602 50598 50112 50605 50607
spec 50172 50579 50179
subst 50597 50599 50140 50608 50609
refl 50593
law 50611
subst 50596 50592 50140 50610 50612
spec 50343 50580 50344
subst 50591 50593 50141 50613 50614
subst 50591 50141 50114 50142 50615
refl 50587
law 50617
subst 50590 50586 50114 50616 50618
+ 50576 1
+ 51 50342
= 50620 50621
spec 21321 50303 21322
spec 50622 50580 50623
subst 50585 50587 50115 50619 50624
* 51 50573
* 319 50573
+ 50626 50627
* 51 50576
* 16291 50576
+ 50629 50630
= 50631 1
+ 50573 50627
+ 50576 50630
= 50634 50620
= 50630 1
+ 1 50108
+ 50573 50637
+ 5 50125
+ 50576 50639
= 50640 1
+ 50303 50637
+ 51 50642
+ 50307 50639
+ 51 50644
= 50645 319
= 50644 1
+ 50100 50637
+ 1 50648
+ 427 50639
+ 5 50650
= 50651 8
spec 50336 50108 50337
refl 50649
law 50654
subst 50652 50648 50312 50653 50655
spec 50343 50637 50344
subst 50647 50649 50579 50656 50657
refl 50643
law 50659
subst 50646 50642 50579 50658 50660
spec 50622 50637 50623
subst 50641 50643 50580 50661 50662
* 1 50573
+ 50626 50664
* 5 50576
+ 50629 50666
= 50667 1
+ 50573 50664
+ 50576 50666
= 50670 50620
= 50666 1
+ 52 50385
+ 47126 50387
= 50674 1
+ 1 50385
+ 5 50387
= 50677 8
refl 50676
law 50679
subst 50678 50385 50108 50394 50680
+ 1 50387
= 50674 50682
refl 50673
law 50684
subst 50683 52 1 47186 50685
subst 50675 50676 50637 50681 50686
spec 47193 50303 47194
subst 50672 50673 50637 50687 50688
refl 50669
law 50690
subst 50671 50664 50637 50689 50691
+ 1 50666
= 50667 50693
= 50629 1
+ 26195 50426
+ 26195 50428
= 50697 1
+ 51 50426
+ 51 50428
= 50700 319
refl 50699
law 50702
subst 50701 50426 50303 50455 50703
= 50697 50459
refl 50696
law 50706
subst 50705 26195 51 26207 50707
subst 50698 50699 50573 50704 50708
spec 26214 50303 26220
subst 50695 50696 50573 50709 50710
refl 50665
law 50712
subst 50694 50626 50573 50711 50713
subst 50668 50669 50638 50692 50714
spec 26232 50573 50482
subst 50636 50665 50638 50715 50716
subst 50636 50638 50580 50663 50717
refl 50633
law 50719
subst 50635 50627 50580 50718 50720
+ 1 50630
= 50631 50722
refl 50628
law 50724
subst 50723 50626 50573 50711 50725
subst 50632 50633 50581 50721 50726
* 50575 1
+ 55 26230
= 50728 50729
spec 26233 319 26234
spec 50730 50573 50731
subst 50578 50628 50581 50727 50732
subst 50578 50581 50115 50625 50733
* 208 1
s 50735
* 50572 50736
* 50575 50105
= 50738 50728
= 50105 1
+ 50303 51
+ 50307 51
= 50742 1
+ 51 50100
+ 1 50744
spec 16513 50100 16515
+ 50100 51
+ 1 50747
+ 427 51
+ 5 50749
= 50750 8
= 50170 50507
spec 15 50100 5655
spec 50752 51 50753
refl 50748
law 50755
subst 50751 50747 50744 50754 50756
spec 50343 51 50344
subst 50743 50748 50745 50757 50758
subst 50743 50745 50573 50746 50759
s 50303
= 1 50742
+ 50303 0
s 50763
+ 50307 0
s 50765
= 50766 208
add0 50303
law 50768
refl 50764
law 50770
subst 50767 50763 50303 50769 50771
addS 50303 0
law 50773
subst 50743 50764 50761 50772 50774
refl 50741
law 50776
subst 50762 50741 50761 50775 50777
= 50105 208
= 50104 1
* 319 1
* 16291 5
= 50782 1
+ 55 50100
+ 248 427
= 50785 50507
refl 50784
law 50787
subst 50786 55 1 26702 50788
spec 26232 1 50482
subst 50783 50784 50303 50789 50790
= 50104 64
refl 50735
law 50793
subst 50792 208 319 40647 50794
subst 50780 50781 50303 50791 50795
refl 50736
law 50797
subst 50779 50735 50303 50796 50798
subst 50740 50761 50741 50778 50799
subst 50740 50741 50573 50760 50800
refl 50737
law 50802
subst 50739 50736 50573 50801 50803
* 1 50105
= 50106 50805
s 208
= 27846 1
+ 319 51
+ 16291 51
= 50810 1
+ 51 4175
+ 51 16283
= 50813 319
refl 50812
law 50815
subst 50814 4175 319 16455 50816
spec 21320 51 49446
subst 50811 50812 50572 50817 50818
s 319
= 1 50810
+ 319 0
s 50822
+ 16291 0
s 50824
= 50825 208
add0 319
law 50827
refl 50823
law 50829
subst 50826 50822 319 50828 50830
addS 319 0
law 50832
subst 50811 50823 50820 50831 50833
refl 50809
law 50835
subst 50821 50809 50820 50834 50836
= 27846 208
refl 50807
law 50839
subst 50838 208 319 40647 50840
subst 50808 50820 50809 50837 50841
subst 50808 50809 50572 50819 50842
* 50807 50736
refl 50844
law 50845
subst 50806 50807 50572 50843 50846
subst 50107 50737 50574 50804 50847
subst 50107 50574 50115 50734 50848
subst 50107 50115 50118 50571 50849
subst 50103 208 5 37888 50850
mp 50096 50097 50851
intro 50852
mp 50093 5655 50853
intro 50854
gen 50855
mp 211 37881 50856
intro 50857
dne 50858
intro 50859
gen 50860
mp 435 50087 50861
intro 50862
mp 207 42478 29110
intro 50864
gen 50865
mp 426 50863 50866
intro 50867
imp 413 89
all 50869
= 45809 17
imp 50871 89
all 50872
imp 50873 89
imp 50874 89
imp 703 50875
imp 50876 89
imp 50877 89
all 50878
imp 50879 89
* 208 5
spec 403 50881 5655
spec 50880 17 50882
imp 711 89
all 50884
imp 50885 89
spec 50884 1 5655
imp 45816 711
* 468 1
+ 50889 5
= 50890 599
imp 50891 89
all 50892
imp 50893 89
imp 50894 89
imp 41219 50895
imp 50896 89
imp 50897 41228
all 50898
= 406 606
imp 50900 89
all 50901
imp 50902 89
imp 50903 89
imp 272 50904
imp 50905 89
= 606 274
imp 50907 89
all 50908
imp 50909 89
imp 50910 89
imp 272 50911
imp 50912 89
imp 50906 50913
all 50914
all 50915
spec 417 127 5655
spec 50916 17 50917
spec 50899 5 50918
spec 50888 1 50919
mp 413 50920 5655
mp 281 50887 50921
intro 50922
mp 50886 5655 50923
intro 50924
gen 50925
mp 50870 50883 50926
intro 50927
dne 50928
gen 50929
gen 50930
gen 50931
mp 424 50868 50932
intro 50933
mp 412 5655 45955
intro 50935
dne 50936
mp 272 5655 50937
mp 410 5655 5655
intro 50939
intro 50940
mp 412 5655 50941
intro 50942
dne 50943
spec 551 1 5655
= 1 45968
subst 50946 406 142 5655 45976
subst 23938 406 274 45977 50947
mp 275 50945 50948
intro 50949
mp 553 5655 50950
intro 50951
gen 50952
mp 409 50944 50953
intro 50954
dne 50955
mp 278 50938 50956
intro 50957
intro 50958
gen 50959
gen 50960
gen 50961
gen 50962
mp 418 50934 50963
intro 50964
= 392 183
imp 50966 89
all 50967
imp 50968 89
imp 50969 89
imp 390 50970
imp 50971 89
imp 50972 89
all 50973
imp 50974 89
imp 402 50975
all 50976
= 37889 0
imp 50978 89
all 50979
imp 50980 89
imp 50981 89
imp 13182 50982
imp 50983 89
imp 50984 89
all 50985
imp 50986 89
ind 402
+ 58 0
= 50989 0
imp 50990 89
all 50991
imp 50992 89
imp 50993 89
imp 323 50994
imp 50995 89
spec 50985 0 5655
mp 323 5655 49415
* 208 0
+ 50999 0
= 51000 0
spec 50991 0 5655
* 6 0
+ 51003 0
= 51004 1
mul0 208
law 51006
add0 50999
law 51008
subst 51005 50999 0 51007 51009
mp 51001 51002 51010
intro 51011
mp 50993 50998 51012
intro 51013
mp 50996 50997 51014
intro 51015
mp 50987 50988 51016
+ 658 5
= 51018 386
imp 51019 89
all 51020
imp 51021 89
imp 51022 89
imp 35280 51023
imp 51024 89
imp 51025 89
all 51026
imp 51027 89
mp 396 5655 5655
intro 51029
intro 51030
mp 398 5655 51031
intro 51032
dne 51033
+ 32094 5
= 51035 648
imp 51036 89
all 51037
imp 51038 89
imp 51039 89
imp 37915 51040
imp 51041 89
imp 51042 89
all 51043
imp 51044 89
= 6 386
imp 51046 89
= 41427 648
imp 51048 89
all 51049
imp 51050 89
+ 658 183
= 51052 386
imp 51053 89
all 51054
imp 51055 89
imp 51056 89
imp 51051 51057
imp 51058 89
spec 51043 6 5655
imp 21907 89
= 1300 5
imp 51062 89
all 51063
imp 51064 89
imp 51061 51065
imp 5572 51066
spec 225 6 5655
spec 51067 386 51068
mp 45203 51069 5655
mp 51047 51070 5655
mp 51051 5655 51071
+ 391 6
= 51073 183
spec 51054 1 5655
+ 655 183
= 51076 1
s 392
s 45998
= 51079 208
refl 51078
law 51081
subst 51080 392 17 5655 51082
addS 391 5
law 51084
subst 51077 51078 183 51083 51085
mp 51074 51075 51086
intro 51087
mp 51056 51072 51088
intro 51089
mp 51059 51060 51090
intro 51091
mp 51045 5655 51092
intro 51093
+ 658 0
= 51095 386
imp 51096 89
all 51097
imp 51098 89
imp 51099 89
imp 32200 51100
imp 51101 89
spec 51043 0 5655
spec 323 127 5655
mp 32200 5655 51104
* 386 208
+ 51106 0
= 51107 183
spec 51097 208 5655
+ 46413 0
= 51110 1
+ 391 386
= 46259 1
+ 64 1
+ 64 183
= 51114 51115
= 1 648
= 1 183
refl 6
law 51119
subst 51118 6 386 5655 51120
subst 51117 386 6 51121 22325
+ 58 6
refl 51123
law 51124
subst 51116 6 386 51122 51125
subst 51113 51073 183 51086 51126
mulS 386 1
law 51128
add0 51106
law 51130
subst 51111 51106 51112 51129 51131
subst 51111 51112 183 51127 51132
mp 51108 51109 51133
intro 51134
mp 51099 51105 51135
intro 51136
mp 51102 51103 51137
intro 51138
mp 51045 5655 51139
intro 51140
mp 51047 51094 51141
intro 51142
dne 51143
mp 51045 5655 51144
intro 51145
gen 51146
mp 395 51034 51147
intro 51148
dne 51149
intro 51150
mp 398 5655 46151
intro 51152
dne 51153
mp 390 51151 51154
mp 51028 5655 51155
intro 51156
gen 51157
mp 401 5655 51158
intro 51159
dne 51160
intro 51161
gen 51162
mp 50977 51017 51163
gen 51164
mp 404 50965 51165
intro 51166
imp 1298 371
imp 332 51168
all 51169
imp 51170 375
imp 51171 89
imp 51172 89
imp 332 51173
imp 51174 89
imp 51175 89
all 51176
imp 51177 89
imp 383 51178
all 51179
imp 1340 371
imp 332 51181
all 51182
imp 51183 215
imp 51184 89
imp 51185 89
imp 332 51186
imp 51187 89
imp 51188 89
all 51189
imp 51190 89
ind 383
= 59 183
imp 51193 89
all 51194
imp 51195 89
imp 1340 51196
imp 332 51197
all 51198
imp 117 89
imp 51199 51200
imp 51201 89
imp 51202 89
imp 323 51203
imp 51204 89
spec 51189 208 5655
spec 15258 0 20377
mp 332 51207 5655
mp 1340 51208 5655
mp 1337 42623 51209
intro 51210
dne 51211
intro 51212
intro 51213
gen 51214
mp 51199 5655 51215
mp 117 51216 45791
intro 51217
mp 51202 50998 51218
intro 51219
mp 51205 51206 51220
intro 51221
mp 51191 51192 51222
imp 42783 371
imp 332 51224
all 51225
imp 51226 19362
imp 51227 89
imp 51228 89
imp 332 51229
imp 51230 89
imp 51231 89
all 51232
imp 51233 89
* 5 183
= 319 51235
imp 51236 89
all 51237
imp 51238 89
* 17 386
= 59 51240
imp 51241 89
all 51242
imp 51243 89
imp 1298 51244
imp 332 51245
all 51246
= 128 51235
imp 51248 89
all 51249
imp 51250 89
imp 51251 89
imp 51247 51252
imp 51253 89
imp 51254 89
imp 51239 51255
imp 51256 89
spec 51232 50549 5655
spec 338 6 43737
mp 332 51259 5655
mp 1294 51260 42817
mp 51239 5655 51261
imp 51118 89
spec 34676 183 34678
imp 451 503
imp 332 51265
spec 51266 1 5655
mp 332 51267 5655
spec 354 17 7074
spec 224 183 46500
mp 1298 51270 5655
mp 51263 51271 5655
mp 390 51269 51272
mp 367 51268 51273
mp 371 51264 51274
mp 51244 5655 51275
intro 51276
= 64 51235
spec 51242 5 5655
= 1999 51240
subst 1373 1 183 5655 7299
* 1 386
= 391 51282
spec 66 183 5655
spec 51283 5 51284
subst 51280 183 1 51281 51285
mp 51278 51279 51286
intro 51287
mp 51244 5655 51288
intro 51289
mp 51263 51277 51290
intro 51291
dne 51292
intro 51293
intro 51294
gen 51295
mp 51247 5655 51296
= 8 51235
imp 51298 89
all 51299
imp 51300 89
spec 20525 1 20526
spec 6391 50549 51302
mp 136 51303 5655
spec 362 1 5655
spec 361 6 51305
mp 1294 51306 42817
mp 51301 51304 51307
mp 51251 51297 51308
intro 51309
mp 51254 51262 51310
intro 51311
mp 51257 51258 51312
intro 51313
intro 51314
mp 136 5655 5655
intro 51316
intro 51317
mp 376 5655 51318
intro 51319
dne 51320
mp 136 51315 51321
intro 51322
mp 374 5655 5655
intro 51324
intro 51325
mp 376 5655 51326
intro 51327
dne 51328
mp 374 51323 51329
intro 51330
mp 377 5655 5655
intro 51332
intro 51333
mp 379 5655 51334
intro 51335
dne 51336
mp 377 51331 51337
intro 51338
mp 379 5655 45169
intro 51340
dne 51341
mp 332 51339 51342
intro 51343
mp 380 51344 5655
mp 51234 5655 51345
intro 51346
gen 51347
mp 382 5655 51348
intro 51349
dne 51350
intro 51351
gen 51352
mp 51180 51223 51353
gen 51354
mp 385 51167 51355
intro 51356
+ 22408 1
= 51358 69
imp 51359 89
all 51360
imp 51361 89
= 25 22408
imp 51363 89
all 51364
imp 51365 89
= 128 22410
imp 51367 89
all 51368
imp 51369 89
+ 22410 1
= 51371 5
imp 51372 89
all 51373
imp 51374 89
imp 51375 136
imp 51370 51376
spec 6392 47126 6393
spec 51377 59 51378
= 5 47126
spec 46503 47126 46504
= 1 22408
refl 47126
law 51383
subst 51382 47126 5 39640 51384
mp 51380 51381 51385
mp 51366 51379 51386
= 51371 163
imp 51388 89
all 51389
imp 51390 89
imp 332 51391
imp 19288 51392
all 22133
= 22135 163
imp 51395 89
all 51396
imp 51397 89
imp 123 51398
imp 35872 51399
all 51400
all 51401
spec 172 5 5655
spec 51402 5 51403
spec 51394 51 51404
spec 51393 1 51405
mp 35182 51406 35200
mp 332 51407 5655
mp 51362 51387 51408
intro 51409
gen 51410
gen 51411
mp 363 51357 51412
intro 51413
+ 17680 1
= 51415 16283
imp 51416 89
all 51417
imp 51418 89
= 16433 18
imp 51420 89
all 51421
imp 51422 89
imp 51423 1963
all 51424
spec 181 5 5655
spec 51425 1 51426
spec 179 51 51427
= 184 16283
imp 51429 89
all 51430
imp 51431 89
= 51415 183
imp 51433 89
all 51434
imp 51435 89
+ 21330 1
= 51437 386
imp 51438 89
all 51439
imp 51440 89
= 51437 5
imp 51442 89
all 51443
imp 51444 89
imp 5572 51445
imp 51441 51446
+ 16559 1
= 51448 17
imp 51449 89
all 51450
imp 51451 89
= 51448 5
imp 51453 89
all 51454
imp 51455 89
imp 123 51456
imp 51452 51457
all 51458
spec 140 16283 5655
spec 51459 6 51460
spec 51447 4175 51461
= 16283 6
imp 21908 51445
spec 125 16283 5655
spec 51464 6 51465
subst 51118 6 16291 21922 51120
subst 21908 16291 6 51467 17684
mp 51463 51466 51468
mp 51436 51462 51469
= 7 16283
imp 51471 89
all 51472
imp 51473 89
imp 201 5572
imp 35880 51475
spec 20572 208 20573
spec 51476 4175 51477
mp 188 51478 5655
= 208 4175
spec 40622 4175 40623
subst 40627 4175 319 16455 40638
subst 40621 319 4175 51482 40647
mp 51480 51481 51483
mp 51474 51479 51484
mp 51432 51470 51485
mp 51419 51428 51486
intro 51487
gen 51488
gen 51489
mp 356 51414 51490
intro 51491
= 1706 436
imp 51493 89
all 51494
imp 51495 89
* 127 64
= 51497 69
spec 51494 64 5655
* 142 1341
= 51500 1
* 341 5
* 2321 17
= 51503 1999
refl 51502
law 51505
subst 51504 341 17 5655 51506
= 1 51503
spec 31234 5 34242
subst 51508 51502 51497 51509 51506
subst 51501 51502 69 51507 51510
mp 51498 51499 51511
intro 51512
mp 51496 5655 51513
intro 51514
gen 51515
mp 344 5655 51516
intro 51517
dne 51518
intro 51519
gen 51520
gen 51521
gen 51522
mp 353 51492 51523
intro 51524
+ 26195 1
= 51526 69
imp 51527 89
all 51528
imp 51529 89
= 319 26195
imp 51531 89
all 51532
imp 51533 89
= 51526 5
imp 51535 89
all 51536
imp 51537 89
imp 51538 332
imp 51534 51539
spec 15259 26195 15260
spec 51540 59 51541
= 51 26195
= 51 1
imp 51544 332
spec 125 51 5655
spec 51545 26195 51546
= 1 26195
refl 26195
law 51549
subst 51548 26195 51 26207 51550
mp 51543 51547 51551
mp 51534 51542 51552
= 51526 163
imp 51554 89
all 51555
imp 51556 89
imp 332 51557
imp 580 51558
= 46684 2321
imp 51560 89
all 51561
imp 51562 89
imp 123 51563
imp 447 51564
all 51565
spec 46699 5 46700
spec 51566 51 51567
spec 51559 1 51568
mp 328 51569 5655
mp 332 51570 5655
mp 51530 51553 51571
intro 51572
intro 51573
gen 51574
gen 51575
mp 340 51525 51576
intro 51577
gen 36146
mp 324 51578 51579
intro 51580
s 1028
+ 51582 1
= 51583 288
imp 51584 89
all 51585
imp 51586 89
+ 293 1028
= 51 51588
imp 51589 89
all 51590
imp 51591 89
imp 51592 89
imp 51587 51593
imp 51594 89
imp 42038 51595
imp 266 51596
all 51597
all 51598
imp 51599 42050
imp 51600 89
imp 51601 89
imp 42031 51602
imp 51603 89
imp 51604 89
all 51605
imp 51606 89
spec 315 51 5655
+ 43490 1
= 51609 42090
imp 51610 89
all 51611
imp 51612 89
+ 42095 962
= 51 51614
imp 51615 89
all 51616
imp 51617 89
imp 51618 89
imp 51613 51619
imp 51620 89
imp 42088 51621
imp 266 51622
all 51623
all 51624
imp 51625 42108
imp 51626 89
imp 51627 89
imp 42073 51628
imp 51629 89
spec 51605 51 5655
mp 51625 5655 42204
mp 42073 51632 42181
intro 51633
mp 51627 42182 51634
intro 51635
mp 51630 51631 51636
intro 51637
mp 51607 51608 51638
intro 51639
gen 51640
mp 318 51581 51641
intro 51642
imp 132 89
= 236 235
= 235 39137
imp 51646 35313
imp 4621 51647
= 39137 236
imp 51649 2159
imp 1963 51650
all 51651
spec 241 5 5655
spec 51652 17 51653
spec 51648 1 51654
spec 19363 5 19364
mp 51644 51656 5655
mp 462 51655 51657
* 127 6
= 1 51659
refl 235
law 51661
subst 51660 235 236 5655 51662
mp 51645 51658 51663
subst 1381 5 17 51664 7496
mp 37 5655 51665
intro 51666
= 39137 235
imp 51668 19817
imp 147 51669
* 142 208
= 51671 236
imp 51672 29301
imp 20522 51673
all 51674
spec 241 17 5655
spec 51675 5 51676
spec 51670 1 51677
mp 132 51678 5655
mp 237 51679 5655
mp 37 5655 51680
intro 51681
mp 51644 51667 51682
intro 51683
dne 51684
intro 51685
gen 51686
gen 51687
gen 51688
mp 245 51643 51689
intro 51690
= 50549 0
= 142 143
= 1 21338
refl 21336
law 51695
subst 51694 21336 127 21342 51696
subst 51693 0 1 17622 51697
subst 8058 128 17 5655 51698
intro 51699
= 51114 0
= 22309 0
imp 51702 206
spec 233 64 5655
spec 51703 1 51704
+ 1341 5
= 51706 1
= 1 51235
mulS 1 5
law 51709
refl 50549
law 51711
subst 51708 50549 51114 51710 51712
subst 51707 50549 0 5655 51713
mp 51701 51705 51714
mp 206 51700 51715
intro 51716
+ 51659 50549
+ 51659 0
= 51718 51719
+ 1 51235
= 51721 19747
= 51235 0
imp 51722 51723
+ 1 51240
= 51725 13
= 51240 5
imp 51726 51727
all 51728
spec 46 50549 5655
spec 51729 0 51730
spec 51724 51659 51731
* 142 183
+ 51733 51235
= 51734 1
* 128 6
* 16432 183
= 51737 1
+ 51733 0
= 1 51739
add0 51659
law 51741
refl 51719
law 51743
subst 51740 51719 51659 51742 51744
= 1 51733
refl 51659
law 51747
subst 51746 51659 4451 5655 51748
subst 22402 51659 51719 51745 51749
* 1 183
= 51737 51751
refl 51736
law 51753
subst 51752 128 17 5655 51754
subst 51738 4451 51719 51750 51755
+ 962 127
+ 64 51757
+ 1 51758
= 1 51737
* 4103 16291
* 26740 21764
= 51762 1
+ 1 64
+ 51764 51757
+ 49659 1
+ 5 22309
= 51766 51767
spec 22 64 16544
spec 51768 51757 51769
* 1 16291
* 127 16291
+ 51771 51772
* 5 21764
* 142 21764
+ 51774 51775
= 51776 1
+ 51764 51772
+ 49659 51775
= 51779 51766
= 51775 1
+ 127 962
spec 21331 962 21332
+ 22410 163
+ 34721 161
= 51785 1
+ 127 163
+ 142 161
= 51788 143
refl 51787
law 51790
subst 51789 163 962 31245 51791
= 51785 43627
spec 53 127 5655
refl 51784
law 51795
subst 51793 22410 127 51794 51796
subst 51786 51787 51782 51792 51797
* 142 319
+ 34721 1706
= 51799 51800
spec 49726 51 49727
spec 51801 5 51802
subst 51781 51784 51782 51798 51803
subst 51781 51782 51757 51783 51804
refl 51778
law 51806
subst 51780 51772 51757 51805 51807
+ 1 51775
= 51776 51809
= 51774 1
+ 52 64
+ 47126 1341
= 51813 22299
refl 51812
law 51815
subst 51814 52 1 47186 51816
spec 47193 5 47194
subst 51811 51812 51764 51817 51818
refl 51773
law 51820
subst 51810 51771 51764 51819 51821
subst 51777 51778 51765 51808 51822
* 26740 1
+ 59 1706
= 51824 51825
spec 79 127 47204
spec 51826 16291 51827
subst 51763 51773 51765 51823 51828
subst 51763 51765 51759 51770 51829
* 4103 6
* 26740 183
= 51832 51824
refl 51831
law 51834
subst 51833 6 16291 21922 51835
spec 21331 1 21332
subst 51752 128 4103 51837 51754
subst 51738 51831 51761 51836 51838
subst 51738 51761 51759 51830 51839
subst 51760 51736 51759 51840 51754
+ 51757 51764
+ 2537 142
+ 51843 49659
= 51844 1
+ 64 127
+ 1 51846
+ 962 51847
+ 1341 142
+ 5 51849
+ 2537 51850
= 51851 1
+ 962 51846
+ 1 51853
+ 2537 51849
+ 5 51855
= 51856 8
+ 2537 22309
+ 1341 43479
= 51858 51859
spec 49830 64 49831
spec 51860 127 51861
refl 51854
law 51863
subst 51857 51853 51758 51862 51864
spec 49830 1 49831
spec 48920 51846 51866
subst 51852 51854 51759 51865 51867
+ 127 51764
+ 962 51869
+ 142 49659
+ 2537 51871
= 51872 43479
= 51871 1
+ 127 64
+ 1 51875
+ 142 1341
+ 5 51877
= 51878 8
spec 21331 64 21332
refl 51876
law 51881
subst 51879 51875 51846 51880 51882
spec 16341 64 16377
subst 51874 51876 51847 51883 51884
refl 51870
law 51886
subst 51873 51869 51847 51885 51887
+ 51843 1
+ 2537 143
= 51889 51890
+ 884 5
+ 51892 1
= 51893 49826
all 51894
spec 23 962 5655
spec 51895 127 51896
spec 51891 51764 51897
subst 51845 51870 51848 51888 51898
subst 51845 51848 51759 51868 51899
+ 51757 50549
+ 51843 51235
= 51902 51889
= 51235 1
= 51235 59
subst 51905 6 16291 21922 51712
subst 51904 51771 51764 51819 51906
refl 51901
law 51908
subst 51903 50549 51764 51907 51909
= 51734 51721
= 51733 1
= 51733 1706
subst 51913 6 16291 21922 51748
subst 51912 51772 51757 51805 51914
refl 51718
law 51916
subst 51911 51659 51757 51915 51917
subst 51735 51901 51842 51910 51918
subst 51735 51842 51759 51900 51919
subst 51735 51759 51736 51841 51920
subst 51735 51736 51719 51756 51921
mp 51720 51732 51922
mp 51692 51717 51923
mp 19817 5655 51924
intro 51925
gen 51926
mp 131 5655 51927
intro 51928
dne 51929
intro 51930
intro 51931
gen 51932
gen 51933
gen 51934
mp 242 51691 51935
intro 51936
+ 5 208
= 51938 0
= 208 0
imp 51939 51940
imp 232 51941
all 51942
= 19747 0
imp 51944 928
ind 232
mp 51945 51946 19734
= 9 0
nz 8
law 51949
= 21169 1
+ 17 6
= 1 51952
addS 5 1
law 51954
refl 51938
law 51956
subst 51953 51938 9 51955 51957
subst 51951 51938 0 5655 51958
mp 51948 51950 51959
intro 51960
dne 51961
intro 51962
intro 51963
gen 51964
mp 51943 51947 51965
gen 51966
mp 234 51937 51967
intro 51968
spec 20572 1 20573
spec 13367 5 51970
spec 41699 1 41700
mp 123 51972 5655
mp 202 51973 5655
mp 201 51971 51974
mp 219 51975 5655
mp 20558 20559 51976
intro 51977
dne 51978
intro 51979
intro 51980
gen 51981
gen 51982
mp 230 51969 51983
intro 51984
spec 1241 1 5655
+ 648 5
= 51987 1
= 1 148
refl 150
law 51990
subst 51989 150 17 5655 51991
subst 2204 17 150 51992 19217
= 51987 143
+ 51 4103
+ 127 208
+ 142 6
= 1 51997
= 51997 1
+ 142 16291
= 52000 1
+ 51 16432
= 52002 319
refl 16350
law 52004
subst 52003 128 4103 51837 52005
spec 16384 1 16385
subst 52001 16350 51995 52006 52007
= 51997 143
refl 51996
law 52010
subst 52009 208 319 40647 52011
subst 51999 16349 51995 52008 52012
subst 51998 51996 51995 52013 52011
+ 21295 1
+ 16556 5
= 52016 1
+ 16556 1
= 52018 16383
spec 21321 127 21322
spec 52019 1 52020
subst 52017 16350 51995 52006 52021
= 51987 13
refl 752
law 52024
subst 52023 386 21295 21352 52025
subst 51988 52015 51995 52022 52026
subst 51988 51995 51996 52014 52027
subst 51994 208 5 37888 52028
subst 51988 150 17 51993 52029
mp 1464 51986 52030
intro 52031
mp 1243 5655 52032
intro 52033
gen 52034
mp 211 42479 52035
intro 52036
dne 52037
mp 1467 5655 52038
intro 52039
= 127 128
subst 52041 0 1 17622 39675
subst 17678 25 5 5655 52042
mp 37 5655 52043
intro 52044
dne 52045
mp 1467 5655 52046
intro 52047
mp 207 52040 52048
intro 52049
dne 52050
mp 1467 5655 52051
intro 52052
gen 52053
mp 122 5655 52054
intro 52055
dne 52056
intro 52057
intro 52058
gen 52059
gen 52060
mp 226 51985 52061
intro 52062
= 8 183
imp 52064 89
all 52065
imp 52066 89
imp 1056 52067
all 52068
imp 221 52069
all 52070
imp 112 89
imp 52072 1340
all 52073
ind 221
mp 112 5655 7498
intro 52076
dne 52077
intro 52078
gen 52079
mp 52074 52075 52080
spec 189 17 20679
spec 19363 1 5655
imp 722 35856
spec 190 17 5655
spec 52084 1 52085
mp 136 52086 5655
subst 4601 208 5 37888 52087
mp 1467 5655 52088
intro 52089
mp 375 52083 52090
mp 367 52082 52091
subst 42783 208 5 37888 52092
mp 35209 5655 52093
intro 52094
gen 52095
mp 211 42479 52096
intro 52097
dne 52098
mp 52067 5655 52099
intro 52100
spec 112 6 5655
subst 1298 0 1 17622 52102
mp 52067 5655 52103
intro 52104
mp 207 52101 52105
intro 52106
dne 52107
intro 52108
gen 52109
intro 52110
gen 52111
mp 52071 52081 52112
mp 222 52063 52113
intro 52114
imp 51940 89
= 6 208
imp 52117 89
all 52118
imp 52119 89
imp 52116 52120
imp 213 52121
all 52122
= 0 208
imp 52124 89
all 52125
imp 52126 89
imp 1436 52127
ind 213
dne 42414
intro 52130
mp 52128 52129 52131
= 208 208
spec 52118 1 5655
refl 208
law 52135
mp 52133 52134 52136
intro 52137
intro 52138
intro 52139
gen 52140
mp 52123 52132 52141
mp 214 52115 52142
intro 52143
mp 201 51971 5655
spec 124 5 17530
subst 1381 5 1 5655 7496
mp 1373 52146 52147
mp 219 52145 52148
mp 20558 20559 52149
intro 52150
intro 52151
gen 52152
gen 52153
mp 205 52144 52154
intro 52155
nz 1
law 52157
= 51938 21126
+ 1 6
= 52160 19747
imp 52161 1289
= 23667 13
= 183 5
imp 52163 52164
all 52165
spec 46 208 5655
spec 52166 0 52167
spec 52162 5 52168
= 51952 1
= 1 21910
refl 21126
law 52172
subst 52171 21126 5 21914 52173
subst 49426 5 21126 52174 5655
+ 17 16291
= 52176 1
spec 16317 1 16318
subst 52177 16512 49423 49433 52178
= 51952 25
subst 52180 208 319 40647 51957
subst 52170 16511 49423 52179 52181
subst 52170 49423 7 49444 52182
subst 52170 7 21126 52175 52183
mp 52159 52169 52184
mp 51940 52158 52185
mp 89 5655 52186
intro 52187
gen 52188
mp 194 5655 52189
intro 52190
dne 52191
intro 52192
gen 52193
mp 197 52156 52194
intro 52195
spec 35878 1 5655
= 22518 208
subst 20466 25 5 5655 20468
subst 1381 5 25 52199 7496
= 22518 1
+ 51 42
s 25
= 1 22519
= 22519 1
+ 42 51
+ 8059 51
= 52207 1
+ 1 21764
spec 16513 17 16515
+ 1 17680
+ 5 21330
= 52212 8
refl 52211
law 52214
subst 52213 17680 21764 21770 52215
= 20412 16306
spec 22 17 16544
spec 52217 51 52218
subst 52208 52211 52209 52216 52219
subst 52208 52209 52202 52210 52220
s 42
= 1 52207
+ 42 0
s 52224
+ 8059 0
s 52226
= 52227 208
add0 42
law 52229
refl 52225
law 52231
subst 52228 52224 42 52230 52232
addS 42 0
law 52234
subst 52208 52225 52222 52233 52235
refl 52206
law 52237
subst 52223 52206 52222 52236 52238
= 22519 208
refl 52203
law 52241
subst 52240 25 42 16608 52242
subst 52205 52222 52206 52239 52243
subst 52205 52206 52202 52221 52244
subst 52204 52203 52202 52245 52242
+ 21295 5
= 52247 1
+ 51 150
= 52249 319
refl 16316
law 52251
subst 52250 25 42 16608 52252
= 52015 16350
spec 21321 17 21322
spec 52254 1 52255
subst 52248 16316 52202 52253 52256
= 22518 13
refl 184
law 52259
subst 52258 183 21764 21969 52260
subst 52201 49434 52202 52257 52261
subst 52201 52202 52203 52246 52262
subst 52198 25 5 52200 52263
mp 185 52197 52264
intro 52265
mp 35880 5655 52266
intro 52267
gen 52268
mp 122 5655 52269
intro 52270
dne 52271
intro 52272
gen 52273
gen 52274
mp 191 52196 52275
intro 52276
spec 145 1 5655
+ 128 5
= 52279 18
= 16433 128
= 16432 127
imp 52281 52282
= 44743 8
= 11658 5
imp 52284 52285
all 52286
spec 40 128 5655
spec 52287 17 52288
spec 52283 5 52289
+ 16432 17
= 52291 1
+ 1 8059
+ 148 5
= 1 52294
= 52294 1
+ 15703 5
= 52297 1
+ 5 4103
spec 32 127 16310
+ 17 16432
= 52301 25
refl 16306
law 52303
subst 52302 128 4103 51837 52304
+ 17 143
= 20433 52306
spec 8114 127 8115
spec 52307 1 52308
subst 52298 16306 52299 52305 52309
subst 52298 52299 52293 52300 52310
= 52294 13
refl 174
law 52313
subst 52312 150 8059 37268 52314
subst 52296 20412 52293 52311 52315
subst 52295 174 52293 52316 52314
+ 4103 5
+ 26740 17
= 52319 1
+ 1 150
+ 5 148
= 52322 8
refl 52321
law 52324
subst 52323 150 8059 37268 52325
+ 26740 1
= 52327 16340
spec 22 127 16544
spec 52328 5 52329
subst 52320 52321 52293 52326 52330
= 52291 42
refl 52279
law 52333
subst 52332 128 4103 51837 52334
subst 52292 52318 52293 52331 52335
subst 52292 52293 174 52317 52336
subst 52292 174 18 5655 52337
mp 52280 52290 52338
mp 129 52278 52339
intro 52340
mp 147 5655 52341
intro 52342
gen 52343
mp 177 5655 52344
intro 52345
dne 52346
intro 52347
gen 52348
gen 52349
gen 52350
mp 182 52277 52351
intro 52352
= 4977 161
imp 52354 89
all 52355
imp 52356 89
= 4900 1797
imp 52358 89
all 52359
imp 52360 89
+ 962 1706
+ 1797 52362
= 52363 161
spec 52359 52362 5655
+ 2537 64
+ 4899 52366
= 52367 1223
= 1 26320
refl 562
law 52370
subst 52369 562 142 5655 52371
subst 3613 142 562 52372 9482
* 26320 5
+ 2537 52374
+ 4899 52375
* 26320 1
= 52376 52377
= 1 16432
refl 128
law 52380
subst 52379 128 17 5655 52381
subst 2204 17 128 52382 19217
= 52376 1
+ 962 884
+ 20718 52385
+ 64 52386
* 562 128
* 26320 16432
= 1 52389
= 52389 1
* 16363 4103
* 24113 26740
= 52393 1
+ 64 962
+ 20718 884
+ 52395 52396
+ 1341 2537
+ 1151 4063
+ 52398 52399
= 52400 1
+ 962 52396
+ 64 52402
+ 2537 52399
+ 1341 52404
= 52405 22309
+ 2537 20698
+ 1151 43479
= 52407 52408
spec 49830 20718 49831
spec 52409 884 52410
refl 52403
law 52412
subst 52406 52402 52386 52411 52413
+ 52398 1
= 52415 51859
spec 47823 962 47824
spec 52416 52396 52417
subst 52401 52403 52387 52414 52418
* 5 4103
* 282 4103
+ 52420 52421
* 17 26740
* 599 26740
+ 52423 52424
= 52425 1
+ 52395 52421
+ 52398 52424
= 52428 52415
= 52424 1
+ 1917 1797
+ 18552 4899
= 52432 1
+ 20718 1797
+ 1151 4899
= 52435 20698
spec 47553 127 47554
refl 52434
law 52438
subst 52436 1797 884 52437 52439
+ 1 4899
= 52432 52441
refl 52431
law 52443
subst 52442 1917 20718 47555 52444
subst 52433 52434 52396 52440 52445
* 599 8
+ 18552 2103
= 52447 52448
spec 37700 1 37701
spec 52449 127 52450
subst 52430 52431 52396 52446 52451
refl 52427
law 52453
subst 52429 52421 52396 52452 52454
+ 1 52424
= 52425 52456
= 52423 1
+ 59 962
+ 69 2537
= 52460 43480
refl 52459
law 52462
subst 52461 59 64 27673 52463
spec 47142 1 47143
spec 72 127 52465
subst 52458 52459 52395 52464 52466
refl 52422
law 52468
subst 52457 52420 52395 52467 52469
subst 52426 52427 52397 52455 52470
* 24113 1
+ 70 2103
= 52472 52473
* 150 1
+ 341 59
= 52475 52476
all 52477
spec 80 5 5655
spec 52478 282 52479
spec 52474 4103 52480
subst 52394 52422 52397 52471 52481
subst 52394 52397 52387 52419 52482
* 16363 128
* 24113 16432
= 52485 52472
refl 52484
law 52487
subst 52486 128 4103 51837 52488
* 1 16432
= 52389 52490
spec 24492 5 24493
refl 52388
law 52493
subst 52491 562 16363 52492 52494
subst 52391 52484 52392 52489 52495
subst 52391 52392 52387 52483 52496
subst 52390 52388 52387 52497 52494
+ 20718 962
+ 64 52499
+ 884 52500
+ 1151 2537
+ 1341 52502
+ 4063 52503
= 52504 1
+ 884 52499
+ 64 52506
+ 4063 52502
+ 1341 52508
= 52509 22309
= 52508 1
+ 884 962
+ 20718 52512
+ 4063 2537
+ 1151 52514
= 52515 20698
+ 4063 1
+ 1 4063
= 52517 52518
spec 15 884 5655
spec 52519 962 52520
refl 52513
law 52522
subst 52516 52512 52385 52521 52523
+ 4063 20698
+ 1151 52517
= 52525 52526
+ 26744 8
+ 26744 1
+ 5 52529
= 52528 52530
all 52531
spec 34 884 5655
spec 52532 20718 52533
spec 52527 962 52534
subst 52511 52513 52386 52524 52535
refl 52507
law 52537
subst 52510 52506 52386 52536 52538
+ 4063 22309
+ 1341 52517
= 52540 52541
spec 52532 64 52533
spec 52542 52499 52543
subst 52505 52507 52387 52539 52544
* 562 1
+ 962 52546
+ 884 52547
+ 4063 52375
= 52549 52517
= 52375 1
+ 64 20718
+ 962 52552
+ 1341 1151
+ 2537 52554
= 52555 1
+ 962 20718
+ 64 52557
+ 2537 1151
+ 1341 52559
= 52560 22309
spec 43481 20718 43482
refl 52558
law 52563
subst 52561 52557 52499 52562 52564
spec 51860 20718 51861
subst 52556 52558 52500 52565 52566
= 52375 43479
= 52374 1
* 16363 1
* 24113 5
= 52571 1
+ 59 1917
+ 69 18552
= 52574 1
+ 64 1917
+ 1341 18552
= 52577 22309
refl 52576
law 52579
subst 52578 1917 20718 47555 52580
= 52574 37670
refl 52573
law 52583
subst 52582 59 64 27673 52584
subst 52575 52576 52552 52581 52585
spec 52474 1 52480
subst 52572 52573 52552 52586 52587
= 52374 64
refl 52546
law 52590
subst 52589 562 16363 52492 52591
subst 52569 52570 52552 52588 52592
refl 52547
law 52594
subst 52568 52546 52552 52593 52595
subst 52551 52553 52500 52567 52596
refl 52548
law 52598
subst 52550 52547 52500 52597 52599
+ 1 52375
= 52376 52601
+ 1797 52547
refl 52603
law 52604
subst 52602 1797 884 52437 52605
subst 52384 52548 52501 52600 52606
subst 52384 52501 52387 52545 52607
subst 52384 52387 52388 52498 52608
subst 52378 128 17 52383 52609
subst 52368 562 142 52373 52610
mp 52364 52365 52611
intro 52612
mp 52361 5655 52613
intro 52614
gen 52615
mp 131 5655 52616
intro 52617
dne 52618
mp 52357 5655 52619
intro 52620
gen 52621
mp 146 5655 52622
intro 52623
dne 52624
intro 52625
intro 52626
gen 52627
gen 52628
gen 52629
gen 52630
mp 173 52353 52631
intro 52632
= 20482 148
imp 52634 89
all 52635
imp 52636 89
+ 1800 1
= 52638 1469
imp 52639 89
all 52640
imp 52641 89
+ 1469 8
= 52643 148
spec 52640 8 5655
+ 1800 18
= 52646 4103
+ 26320 1
= 52646 52648
= 52646 1
+ 5 15845
+ 1 52651
+ 562 128
+ 26320 16432
= 1 52654
= 52654 1
+ 16363 4103
+ 24113 26740
= 52658 1
+ 1 15845
+ 5 52660
spec 32 15845 16310
+ 282 4103
+ 5 52663
+ 599 26740
+ 17 52665
= 52666 25
= 52665 1
+ 1 1469
+ 5 1800
= 52670 8
spec 24492 127 24493
refl 52669
law 52673
subst 52671 1469 15845 52672 52674
+ 606 8
+ 5 2640
= 52676 52677
all 52678
spec 34 282 5655
spec 52679 1 52680
spec 16406 127 52681
subst 52668 52669 52660 52675 52682
refl 52664
law 52684
subst 52667 52663 52660 52683 52685
spec 24539 4103 24540
subst 52659 52664 52661 52686 52687
subst 52659 52661 52652 52662 52688
+ 16363 128
+ 24113 16432
= 52691 24537
refl 52690
law 52693
subst 52692 128 4103 51837 52694
+ 1 16432
= 52654 52696
refl 52653
law 52698
subst 52697 562 16363 52492 52699
subst 52656 52690 52657 52695 52700
subst 52656 52657 52652 52689 52701
subst 52655 52653 52652 52702 52699
+ 15845 13
+ 142 599
+ 52705 8069
= 52706 1
+ 127 24463
+ 142 24522
= 52709 1
+ 127 16363
+ 1 52711
+ 142 24113
+ 5 52713
= 52714 8
+ 142 25
= 52716 52306
spec 16375 5 16376
spec 52717 282 52718
refl 52712
law 52720
subst 52715 52711 52651 52719 52721
spec 16341 16363 16377
subst 52710 52712 52652 52722 52723
+ 282 13
+ 127 52725
+ 599 8069
+ 142 52727
= 52728 143
= 52727 1
+ 1 562
+ 5 26320
= 52732 8
refl 52731
law 52734
subst 52733 562 16363 52492 52735
spec 16406 5 52681
subst 52730 52731 24463 52736 52737
refl 52726
law 52739
subst 52729 52725 24463 52738 52740
+ 52705 1
+ 142 2053
= 52742 52743
spec 16420 282 16421
spec 52744 13 52745
subst 52707 52726 52708 52741 52746
subst 52707 52708 52652 52724 52747
+ 15845 8
+ 52705 18
= 52750 52742
refl 52749
law 52752
subst 52751 8 13 24514 52753
+ 1 18
= 52646 52755
refl 52643
law 52757
subst 52756 1469 15845 52672 52758
subst 52650 52749 52704 52754 52759
subst 52650 52704 52652 52748 52760
subst 52650 52652 52653 52703 52761
subst 52649 128 17 52383 52762
subst 52647 562 142 52373 52763
mp 52644 52645 52764
intro 52765
mp 52642 5655 52766
intro 52767
gen 52768
mp 131 5655 52769
intro 52770
dne 52771
mp 52637 5655 52772
intro 52773
gen 52774
mp 146 5655 52775
intro 52776
dne 52777
intro 52778
intro 52779
gen 52780
gen 52781
gen 52782
gen 52783
mp 160 52633 52784
intro 52785
= 16339 17
spec 35870 8 5655
+ 282 18
= 52789 1
= 52789 13
= 1 11658
subst 52792 16432 127 5655 44859
subst 3516 127 16432 52793 11022
+ 1 26740
= 1 11659
= 11659 1
+ 26792 5
= 52798 1
+ 5 15938
spec 32 142 16310
+ 17 562
= 52802 25
refl 16340
law 52804
subst 52803 143 15938 16397 52805
+ 26792 1
= 52807 16482
spec 8114 142 8115
spec 52808 1 52809
subst 52799 16340 52800 52806 52810
subst 52799 52800 52795 52801 52811
= 11659 13
spec 16395 5 16396
refl 16433
law 52815
subst 52813 16432 26740 52814 52816
subst 52797 52327 52795 52812 52817
subst 52796 16433 52795 52818 52816
+ 142 13
+ 282 8069
= 52821 1
+ 5 11658
= 52823 8
refl 52696
law 52825
subst 52824 16432 26740 52814 52826
spec 16407 1 16408
spec 16374 5 52828
subst 52822 52696 52795 52827 52829
= 52789 1978
refl 16339
law 52832
subst 52831 8 13 24514 52833
subst 52790 52820 52795 52830 52834
subst 52790 52795 16433 52819 52835
subst 52791 16432 127 52794 52836
subst 52790 128 17 52383 52837
mp 52787 52788 52838
intro 52839
mp 35872 5655 52840
intro 52841
gen 52842
mp 131 5655 52843
intro 52844
dne 52845
mp 1963 5655 52846
intro 52847
gen 52848
mp 131 5655 52849
intro 52850
dne 52851
intro 52852
intro 52853
gen 52854
gen 52855
gen 52856
mp 141 52786 52857
intro 52858
spec 121 0 5655
= 21910 1
subst 52861 5 1 5655 21914
mp 21127 52860 52862
intro 52863
intro 52864
gen 52865
gen 52866
mp 126 52859 52867
intro 52868
= 4175 208
spec 115 51 5655
= 1 6
subst 52872 208 319 40647 52136
subst 40628 319 208 52873 16455
mp 52870 52871 52874
intro 52875
gen 52876
mp 118 52869 52877
intro 52878
spec 110 1 5655
mp 3 52880 35712
intro 52881
gen 52882
mp 113 52879 52883
intro 52884
= 19747 1
spec 105 0 5655
mp 52886 52887 21133
intro 52888
gen 52889
mp 108 52885 52890
intro 52891
= 31290 0
spec 100 0 5655
mul0 1
law 52895
mp 52893 52894 52896
intro 52897
gen 52898
mp 103 52892 52899
intro 52900
spec 95 1 5655
mp 56 52902 26702
intro 52903
gen 52904
mp 98 52901 52905
intro 52906
spec 90 51 5655
mp 53 52908 47186
intro 52909
gen 52910
mp 93 52907 52911
intro 52912
* 69 208
* 17 236
= 52914 52915
imp 84 52916
all 52917
* 5 31290
= 31292 52919
ind 84
= 19664 70
= 1 19736
refl 31290
law 52924
subst 52923 31290 0 52896 52925
refl 19736
law 52927
subst 52922 0 31290 52926 52928
= 1 19664
subst 52930 19736 0 19750 52928
subst 7208 19736 52919 52929 52931
mul0 59
law 52933
subst 31286 0 52919 52932 52934
mp 52920 52921 52935
* 436 6
= 52937 1
+ 82 69
+ 3351 436
= 52940 1
+ 83 69
+ 50031 436
= 52943 1
+ 59 5
* 17 52945
+ 69 17
* 127 52947
= 52948 341
= 1 4451
mulS 5 1
law 52951
refl 236
law 52953
subst 52950 236 52945 52952 52954
refl 52946
law 52956
subst 52949 52945 236 52955 52957
= 1 52948
* 127 2190
+ 50031 341
= 52960 52961
spec 22430 59 22431
spec 52962 5 52963
subst 52959 52946 52942 52964 52957
subst 52944 52946 52915 52958 52965
= 52940 22417
refl 52939
law 52968
subst 52967 82 83 5655 52969
subst 52941 52942 52915 52966 52970
mulS 69 1
law 52972
subst 52938 52939 52915 52971 52973
intro 52974
gen 52975
mp 52918 52936 52976
gen 52977
gen 52978
mp 87 52913 52979
intro 52980
* 2739 5
= 52982 1
* 1 18
* 5 2739
= 52985 1
+ 1999 64
+ 962 1341
= 52988 1
+ 70 64
+ 163 1341
= 52991 4402
spec 66 1 5655
spec 65 5 52993
refl 52990
law 52995
subst 52992 64 59 52994 52996
= 52988 22299
spec 65 17 52993
refl 52987
law 53000
subst 52998 1999 70 52999 53001
subst 52989 52990 77 52997 53002
* 5 128
+ 962 59
= 53004 53005
spec 73 17 47178
spec 53006 5 53007
subst 52986 52987 77 53003 53008
* 2739 1
* 1 2739
= 53010 53011
spec 66 18 5655
spec 53012 1 53013
subst 52983 52984 77 53009 53014
gen 53015
gen 53016
gen 53017
mp 81 52981 53018
intro 53019
* 17 51938
+ 69 235
= 53021 53022
imp 72 53023
all 53024
* 5 19747
+ 59 19736
= 53026 53027
ind 72
* 17 21126
= 53030 1
= 69 1
+ 59 0
+ 69 0
= 53034 2190
refl 53033
law 53036
subst 53035 0 19736 52931 53037
= 1 53034
add0 59
law 53040
subst 53039 53033 59 53041 53037
subst 53032 53033 53027 53038 53042
= 53030 70
refl 53026
law 53045
subst 53044 19747 1 21133 53046
subst 53031 59 53027 53043 53047
mp 53028 53029 53048
* 127 51952
= 53050 1
* 17 9
* 127 21169
= 53053 1
+ 68 17
* 127 18
+ 53056 127
= 53057 1
+ 71 17
+ 436 163
+ 53060 127
= 53061 1
+ 70 17
+ 69 53063
+ 163 127
+ 436 53065
= 53066 2384
mulS 17 1
law 53068
subst 51660 235 53063 53069 51662
refl 53064
law 53071
subst 53067 53063 235 53070 53072
+ 53060 1
+ 436 4402
= 53074 53075
+ 19819 1
+ 2414 8
= 53077 53078
all 53079
spec 23 69 5655
spec 53080 70 53081
spec 53076 17 53082
subst 53062 53064 53022 53073 53083
= 53057 4103
refl 53055
law 53086
subst 53085 68 71 5655 53087
subst 53058 53059 53022 53084 53088
mulS 17 8
law 53090
subst 53054 53055 53022 53089 53091
= 53050 341
refl 53021
law 53094
subst 53093 51938 9 51955 53095
subst 53051 53052 53022 53092 53096
intro 53097
gen 53098
mp 53025 53049 53099
gen 53100
gen 53101
mp 75 53020 53102
intro 53103
= 236 50881
imp 65 53105
all 53106
= 31290 48
ind 65
= 19736 1
subst 17642 48 0 17640 17644
subst 53110 0 48 53111 52896
mp 53108 53109 53112
= 4451 1
= 52947 1
+ 64 5
= 1 41709
spec 62 1 5655
spec 61 5 53118
refl 50881
law 53120
subst 53117 50881 53116 53119 53121
= 52947 42
refl 52945
law 53124
subst 53123 59 64 5655 53125
subst 53115 53116 50881 53122 53126
subst 53114 52945 50881 53127 52952
intro 53128
gen 53129
mp 53107 53113 53130
gen 53131
mp 67 53104 53132
intro 53133
* 6 208
+ 236 208
= 53135 53136
imp 61 53137
all 53138
+ 31290 0
= 50999 53140
ind 61
= 51003 1
= 1 19737
add0 31290
law 53145
refl 53140
law 53147
subst 53144 53140 31290 53146 53148
subst 7208 31290 53140 53149 52926
subst 53143 0 53140 53150 51007
mp 53141 53142 53151
* 183 6
= 53153 1
+ 1476 183
= 53155 1
+ 60 6
+ 69 5
+ 53158 183
= 53159 1
+ 60 5
s 53161
+ 53158 17
s 53163
= 53164 1
+ 52945 1
s 53166
+ 52947 5
s 53168
= 53169 1
+ 52945 208
+ 52947 6
= 53172 52160
refl 53171
law 53174
subst 53173 52945 236 52955 53175
= 1 53172
addS 52945 1
law 53178
subst 53177 53171 53167 53179 53175
subst 53170 53171 53136 53176 53180
= 53164 208
+ 53158 1
+ 2190 5
= 53183 53184
+ 532 1
+ 2384 5
= 53186 53187
all 53188
spec 29 59 5655
spec 53189 1 53190
spec 53185 5 53191
refl 53162
law 53193
subst 53182 53161 53166 53192 53194
subst 53165 53167 53136 53181 53195
addS 60 5
law 53197
subst 53160 53162 53136 53196 53198
= 53155 23667
subst 53200 58 60 5655 51125
subst 53156 53157 53136 53199 53201
mulS 6 1
law 53203
subst 53154 51123 53136 53202 53204
intro 53205
gen 53206
mp 53139 53152 53207
gen 53208
mp 63 53134 53209
intro 53210
* 51 208
= 53212 208
imp 56 53213
all 53214
* 51 0
= 53216 0
ind 56
mul0 51
law 53219
mp 53217 53218 53220
* 51 6
= 53222 1
+ 55 51
+ 248 51
= 53225 1
+ 55 0
s 53227
+ 248 0
s 53229
= 53230 1
subst 40640 55 1 5655 40642
= 53230 208
add0 55
law 53234
refl 53228
law 53236
subst 53233 53227 55 53235 53237
subst 53231 40617 208 53232 53238
addS 55 0
law 53240
subst 53226 53228 208 53239 53241
mulS 51 1
law 53243
subst 53223 53224 208 53242 53244
intro 53245
gen 53246
mp 53215 53221 53247
mp 57 53211 53248
intro 53249
= 47126 1
+ 31290 1
+ 19736 5
= 53253 1
= 53253 13
refl 53252
law 53256
subst 53255 31290 0 52896 53257
subst 53254 2 1 35712 53258
mulS 1 0
law 53260
subst 53251 53252 1 53259 53261
gen 53262
mp 54 53250 53263
intro 53264
* 0 208
= 53266 0
imp 49 53267
all 53268
* 0 0
= 53270 0
ind 49
mul0 0
law 53273
mp 53271 53272 53274
* 0 6
= 53276 1
+ 48 0
+ 17641 0
= 53279 1
add0 48
law 53281
subst 53280 48 0 5655 53282
mulS 0 1
law 53284
subst 53277 53278 0 53283 53285
intro 53286
gen 53287
mp 53269 53275 53288
mp 50 53265 53289
intro 53290
= 128 25
imp 53292 19817
= 143 8
imp 53294 29301
all 53295
spec 40 17 5655
spec 53296 5 53297
spec 53293 1 53298
= 150 1
spec 14 5 16454
subst 8060 13 8 53301 5655
subst 53300 42 8 53302 16608
mp 36 53299 53303
intro 53304
gen 53305
gen 53306
gen 53307
mp 47 53291 53308
intro 53309
+ 17 208
= 53311 51938
imp 53312 37
imp 38 53313
all 53314
= 21126 19747
imp 53316 119
ind 38
subst 52861 19747 1 21133 5655
subst 2429 21126 1 53319 52174
intro 53320
mp 53317 53318 53321
= 52203 9
inj 25 8
law 53324
+ 127 6
= 53326 1
subst 53327 51938 9 51955 5655
= 1 53326
addS 17 1
law 53330
refl 53311
law 53332
subst 53329 53311 52203 53331 53333
subst 52205 53311 9 53328 53334
mp 53323 53325 53335
mp 36 5655 53336
intro 53337
intro 53338
gen 53339
mp 53315 53322 53340
gen 53341
gen 53342
mp 41 53310 53343
intro 53344
+ 127 18
= 53346 1
subst 16600 16601 31 16612 16618
= 1 5357
+ 2739 1
= 53350 16464
spec 16435 5 16436
spec 53351 1 53352
subst 53349 19 20 53353 16617
subst 53347 19 31 53348 53354
gen 53355
gen 53356
gen 53357
mp 35 53345 53358
intro 53359
+ 17 13
+ 150 17
= 1 53362
spec 16435 1 16436
spec 8113 5 53364
refl 26
law 53366
subst 53363 26 53361 53365 53367
= 53346 128
refl 20
law 53370
subst 53369 8 13 24514 53371
subst 53347 53361 26 53368 53372
subst 16600 20 26 53373 53353
gen 53374
gen 53375
gen 53376
mp 30 53360 53377
intro 53378
+ 18 208
+ 17 51938
= 53380 53381
imp 21 53382
all 53383
+ 8 0
+ 5 19747
= 53385 53386
ind 21
+ 18 0
= 53389 1
= 18 25
subst 53391 1 19747 23731 32839
add0 8
law 53393
subst 53390 8 53386 53392 53394
mp 53387 53388 53395
+ 2739 6
= 53397 1
s 19
s 5357
= 53400 1
s 20
s 53346
= 53403 1
+ 17 9
+ 127 21169
= 53406 128
refl 53405
law 53408
subst 53407 9 51938 51958 53409
= 1 53406
addS 17 8
law 53412
subst 53411 53405 53402 53413 53409
subst 53404 53405 53381 53410 53414
= 53400 208
refl 53399
law 53417
subst 53416 19 20 5655 53418
subst 53401 53402 53381 53415 53419
addS 18 1
law 53421
subst 53398 53399 53381 53420 53422
intro 53423
gen 53424
mp 53384 53396 53425
gen 53426
gen 53427
mp 24 53379 53428
intro 53429
= 51938 49418
imp 14 53431
all 53432
= 19747 2
ind 14
= 1 37443
refl 2
law 53437
subst 53436 2 1 35712 53438
subst 21127 1 2 53439 21133
mp 53434 53435 53440
s 13
= 1 49421
spec 11 1 5655
spec 10 5 53444
subst 53443 49418 53442 53445 49450
= 21169 208
refl 9
law 53448
subst 53447 8 13 5655 53449
subst 51951 53442 49418 53446 53450
subst 52170 9 49418 53451 51955
intro 53452
gen 53453
mp 53433 53441 53454
gen 53455
mp 16 53430 53456
intro 53457
+ 6 208
s 51938
= 53459 53460
imp 10 53461
all 53462
+ 208 0
= 53464 40629
ind 10
+ 6 0
= 53467 1
subst 52117 1 19747 23731 52136
add0 208
law 53470
subst 53468 208 40629 53469 53471
mp 53465 53466 53472
+ 183 6
= 53474 1
s 7
s 49424
= 53477 1
s 9
= 21206 208
refl 53479
law 53481
subst 53480 9 51938 51958 53482
= 53477 208
refl 53476
law 53485
subst 53484 7 9 5655 53486
subst 53478 53479 53460 53483 53487
addS 6 1
law 53489
subst 53475 53476 53460 53488 53490
intro 53491
gen 53492
mp 53463 53473 53493
gen 53494
mp 12 53458 53495
intro 53496
+ 0 208
= 53498 208
imp 3 53499
all 53500
= 19746 0
ind 3
mp 53502 53503 16949
+ 0 6
= 53505 1
s 2
s 37443
= 53508 208
refl 53507
law 53510
subst 53509 2 1 5655 53511
addS 0 1
law 53513
subst 53506 53507 208 53512 53514
intro 53515
gen 53516
mp 53501 53504 53517
mp 4 53497 53518"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 10
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 12
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 3
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 9
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 12
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 7
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 8
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 9
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 4
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 8
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 8
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 4
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 2
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take Peanis.Theory.pa part21.rest 5
theorem result22 : part22.passed := by decide +kernel
noncomputable def part23 := take Peanis.Theory.pa part22.rest 6
theorem result23 : part23.passed := by decide +kernel
noncomputable def part24 := take Peanis.Theory.pa part23.rest 7
theorem result24 : part24.passed := by decide +kernel
noncomputable def part25 := take Peanis.Theory.pa part24.rest 10
theorem result25 : part25.passed := by decide +kernel
noncomputable def part26 := take Peanis.Theory.pa part25.rest 1
theorem result26 : part26.passed := by decide +kernel
noncomputable def part27 := take Peanis.Theory.pa part26.rest 3
theorem result27 : part27.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part27.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 1 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 10 result9
    (link Peanis.Theory.pa target part9.rest 12 result10
    (link Peanis.Theory.pa target part10.rest 3 result11
    (link Peanis.Theory.pa target part11.rest 9 result12
    (link Peanis.Theory.pa target part12.rest 12 result13
    (link Peanis.Theory.pa target part13.rest 7 result14
    (link Peanis.Theory.pa target part14.rest 8 result15
    (link Peanis.Theory.pa target part15.rest 9 result16
    (link Peanis.Theory.pa target part16.rest 4 result17
    (link Peanis.Theory.pa target part17.rest 8 result18
    (link Peanis.Theory.pa target part18.rest 8 result19
    (link Peanis.Theory.pa target part19.rest 4 result20
    (link Peanis.Theory.pa target part20.rest 2 result21
    (link Peanis.Theory.pa target part21.rest 5 result22
    (link Peanis.Theory.pa target part22.rest 6 result23
    (link Peanis.Theory.pa target part23.rest 7 result24
    (link Peanis.Theory.pa target part24.rest 10 result25
    (link Peanis.Theory.pa target part25.rest 1 result26
    (link Peanis.Theory.pa target part26.rest 3 result27 bodyOk))))))))))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n3) → False)) → False))) → (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → (n3 = 0)) → ((((∀ n5 : Nat, (((n2 + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n2 + n5) = n1) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n2) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n2) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n3) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n3 = 0) → (n4 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n3) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n3 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → False) → (n4 = 0)) → False)) → False) → ((∀ n5 : Nat, (((n4 + n5) = (Nat.succ 0)) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ (Nat.succ 0)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ n1) + n4) = n3)))) → (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((n2 + n5) = n1)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n2 + n5) = n1) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n2)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n2) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n3) = n6))))))))))) → (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n3 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))))))) ∧ ((n6 * n5) = n3))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n3 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → False) → (n4 = 0))) → (∃ n5 : Nat, ((n4 + n5) = (Nat.succ 0))))))))))) :=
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
