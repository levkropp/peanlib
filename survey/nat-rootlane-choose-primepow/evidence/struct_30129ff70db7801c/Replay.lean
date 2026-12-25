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
v n3
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n4
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
* 1 11
s 27
= 4 28
imp 29 7
all 30
imp 31 7
v n2
* 3 28
+ 34 1
= 33 35
imp 36 7
all 37
imp 38 7
imp 39 7
imp 32 40
imp 41 7
s 33
+ 43 3
v n7
= 44 45
imp 46 7
all 47
imp 48 7
s 11
+ 50 3
* 43 5
s 52
= 51 53
imp 54 7
all 55
imp 56 7
* 3 53
+ 58 11
= 13 59
imp 60 7
all 61
imp 62 7
imp 63 7
imp 57 64
imp 65 7
v n8
* 11 67
s 68
+ 69 3
s 43
* 71 5
s 72
= 70 73
imp 74 7
all 75
imp 76 7
* 3 73
+ 78 68
= 13 79
imp 80 7
all 81
imp 82 7
imp 83 7
imp 77 84
imp 85 7
imp 66 86
imp 49 87
all 88
all 89
s 5
+ 91 3
v n5
s 93
* 94 11
s 95
= 92 96
imp 97 7
all 98
imp 99 7
* 3 96
+ 101 5
= 33 102
imp 103 7
all 104
imp 105 7
imp 106 7
imp 100 107
imp 108 7
imp 109 7
imp 90 110
imp 111 7
imp 112 7
imp 42 113
imp 114 7
imp 115 7
all 116
imp 117 7
imp 118 7
all 119
imp 120 7
+ 33 3
= 122 11
imp 123 7
all 124
imp 125 7
imp 121 126
all 127
= 3 0
imp 129 7
v n11
= 44 131
imp 132 7
all 133
imp 134 7
v n12
* 11 136
s 137
+ 138 3
= 139 73
imp 140 7
all 141
imp 142 7
+ 78 137
= 13 144
imp 145 7
all 146
imp 147 7
imp 148 7
imp 143 149
imp 150 7
imp 66 151
imp 135 152
all 153
all 154
s 45
+ 156 3
v n9
s 158
* 159 11
s 160
= 157 161
imp 162 7
all 163
imp 164 7
* 3 161
+ 166 45
= 33 167
imp 168 7
all 169
imp 170 7
imp 171 7
imp 165 172
imp 173 7
imp 174 7
imp 155 175
imp 176 7
imp 177 7
imp 42 178
imp 179 7
imp 180 7
all 181
imp 182 7
imp 183 7
all 184
imp 185 7
+ 94 3
v n6
= 187 188
imp 189 7
all 190
imp 191 7
= 5 0
imp 192 193
+ 188 3
= 195 93
imp 196 7
all 197
imp 198 7
+ 158 5
= 200 67
v n13
= 44 202
imp 203 7
all 204
imp 205 7
* 43 11
s 207
+ 208 3
= 209 73
imp 210 7
all 211
imp 212 7
+ 78 207
= 13 214
imp 215 7
all 216
imp 217 7
imp 218 7
imp 213 219
imp 220 7
imp 66 221
imp 206 222
all 223
all 224
s 131
* 226 11
s 227
= 187 228
imp 229 7
all 230
imp 231 7
* 3 228
+ 233 93
= 33 234
imp 235 7
all 236
imp 237 7
imp 238 7
imp 232 239
imp 240 7
imp 241 7
imp 225 242
imp 243 7
imp 244 7
imp 42 245
imp 246 7
imp 247 7
all 248
imp 249 7
imp 250 7
all 251
imp 252 7
v n14
= 44 254
imp 255 7
all 256
imp 257 7
imp 258 222
all 259
all 260
s 13
+ 262 3
s 136
* 264 11
s 265
= 263 266
imp 267 7
all 268
imp 269 7
* 3 266
+ 271 13
= 33 272
imp 273 7
all 274
imp 275 7
imp 276 7
imp 270 277
imp 278 7
imp 279 7
imp 261 280
imp 281 7
imp 282 7
imp 42 283
imp 284 7
imp 285 7
all 286
imp 287 7
imp 288 7
all 289
imp 290 7
= 44 67
imp 292 7
all 293
imp 294 7
imp 295 222
all 296
all 297
s 188
* 299 11
s 300
= 92 301
imp 302 7
all 303
imp 304 7
* 3 301
+ 306 5
= 33 307
imp 308 7
all 309
imp 310 7
imp 311 7
imp 305 312
imp 313 7
imp 314 7
imp 298 315
imp 316 7
imp 317 7
imp 42 318
imp 319 7
imp 320 7
all 321
imp 322 7
imp 323 7
all 324
imp 325 7
* 12 45
= 327 33
imp 328 7
imp 326 329
imp 330 7
imp 331 7
imp 291 332
imp 333 7
imp 334 7
imp 253 335
imp 336 7
imp 337 7
imp 201 338
imp 339 7
imp 340 7
all 341
imp 342 7
imp 343 7
all 344
imp 345 7
imp 346 7
all 347
imp 348 7
imp 349 7
all 350
imp 351 7
imp 199 352
imp 353 7
imp 194 354
imp 355 7
= 4 67
imp 357 7
all 358
imp 359 7
= 12 158
imp 361 7
all 362
imp 363 7
= 3 67
imp 19 365
imp 364 366
all 367
imp 368 7
imp 360 369
imp 370 7
+ 158 3
= 372 1
imp 373 7
all 374
imp 375 7
imp 376 193
= 13 0
imp 378 193
= 44 158
imp 380 7
all 381
imp 382 7
* 11 254
s 384
+ 385 3
= 386 73
imp 387 7
all 388
imp 389 7
+ 78 384
= 13 391
imp 392 7
all 393
imp 394 7
imp 395 7
imp 390 396
imp 397 7
imp 66 398
imp 383 399
all 400
all 401
* 156 11
s 403
= 92 404
imp 405 7
all 406
imp 407 7
* 3 404
+ 409 5
= 33 410
imp 411 7
all 412
imp 413 7
imp 414 7
imp 408 415
imp 416 7
imp 417 7
imp 402 418
imp 419 7
imp 420 7
imp 42 421
imp 422 7
imp 423 7
all 424
imp 425 7
imp 426 7
all 427
imp 428 7
* 3 11
= 430 93
imp 431 7
imp 429 432
imp 433 7
imp 434 7
all 435
imp 436 7
= 4 158
imp 438 7
all 439
imp 440 7
imp 378 7
* 158 3
= 443 11
imp 444 7
all 445
imp 446 7
imp 447 7
imp 442 448
imp 441 449
imp 450 7
imp 437 451
imp 452 7
imp 453 7
imp 379 454
imp 455 7
imp 456 7
imp 377 457
imp 458 7
imp 459 7
all 460
imp 461 7
imp 371 462
imp 371 7
= 33 0
imp 464 465
imp 466 7
imp 463 467
imp 468 7
imp 376 465
= 188 0
imp 471 465
imp 295 399
all 473
all 474
imp 475 315
imp 476 7
imp 477 7
imp 42 478
imp 479 7
imp 480 7
all 481
imp 482 7
imp 483 7
all 484
imp 485 7
= 430 45
imp 487 7
imp 486 488
imp 489 7
imp 490 7
all 491
imp 492 7
imp 471 7
imp 494 448
imp 441 495
imp 496 7
imp 493 497
imp 498 7
imp 499 7
imp 472 500
imp 501 7
imp 502 7
imp 470 503
imp 504 7
imp 505 7
all 506
imp 507 7
imp 371 508
= 11 0
imp 464 510
imp 511 7
imp 509 512
imp 513 7
= 122 45
imp 515 7
all 516
imp 517 7
+ 11 3
= 519 188
imp 518 520
+ 45 3
= 522 33
imp 523 7
all 524
imp 525 7
imp 526 129
imp 527 7
imp 521 528
imp 529 7
= 33 3
imp 530 531
imp 514 532
imp 469 533
imp 356 534
imp 186 535
all 536
all 537
all 538
all 539
all 540
imp 130 541
imp 128 542
imp 26 543
all 544
all 545
all 546"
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
+ 127 17
= 25 246
imp 247 89
all 248
imp 249 89
= 8 18
imp 250 251
+ 246 1
= 253 17
imp 254 89
all 255
imp 256 89
imp 257 206
imp 258 89
imp 252 259
imp 260 89
= 1 17
imp 261 262
all 263
all 264
all 265
+ 51 1
= 267 5
imp 268 89
all 269
imp 270 89
imp 271 212
all 272
= 7 17
imp 274 89
all 275
imp 276 89
imp 215 277
all 278
all 279
s 142
+ 281 1
v n5
s 283
= 282 284
imp 285 89
all 286
imp 287 89
* 281 5
+ 289 127
= 290 283
* 281 1
+ 292 17
= 293 283
imp 294 219
imp 291 295
imp 288 296
all 297
all 298
all 299
all 300
all 301
all 302
s 127
= 184 304
imp 305 89
all 306
imp 307 89
* 304 1
+ 309 17
= 310 142
imp 311 89
all 312
imp 313 89
imp 314 89
imp 308 315
imp 316 89
= 7 304
imp 318 89
all 319
imp 320 89
+ 309 5
= 322 142
imp 323 89
all 324
imp 325 89
imp 326 89
imp 321 327
imp 328 89
imp 329 119
imp 317 330
all 331
all 332
all 333
all 334
* 183 127
s 336
= 7 337
imp 338 89
all 339
imp 340 89
* 1 337
+ 342 5
= 142 343
imp 344 89
all 345
imp 346 89
imp 347 89
imp 341 348
imp 349 89
* 337 1
+ 351 5
= 352 142
imp 353 89
all 354
imp 355 89
imp 356 89
imp 341 357
imp 358 89
imp 350 359
all 360
all 361
all 362
all 363
* 304 142
s 365
= 184 366
imp 367 89
all 368
imp 369 89
* 1 366
+ 371 17
= 283 372
imp 373 89
all 374
imp 375 89
imp 376 89
imp 370 377
imp 378 89
= 7 366
imp 380 89
all 381
imp 382 89
+ 371 5
= 283 384
imp 385 89
all 386
imp 387 89
imp 388 89
imp 383 389
imp 390 89
imp 391 119
imp 379 392
all 393
all 394
all 395
all 396
all 397
s 51
+ 399 1
* 51 5
s 401
= 400 402
imp 403 89
all 404
imp 405 89
* 1 402
+ 407 51
= 17 408
imp 409 89
all 410
imp 411 89
imp 412 89
imp 406 413
imp 414 89
= 184 0
imp 416 89
all 417
imp 418 89
v n6
* 5 420
s 421
+ 422 1
s 183
* 424 127
s 425
= 423 426
imp 427 89
all 428
imp 429 89
* 1 426
+ 431 421
= 142 432
imp 433 89
all 434
imp 435 89
imp 436 89
imp 430 437
imp 438 89
imp 350 439
imp 419 440
all 441
all 442
+ 304 1
= 444 402
imp 445 89
all 446
imp 447 89
+ 407 127
= 17 449
imp 450 89
all 451
imp 452 89
imp 453 89
imp 448 454
imp 455 89
imp 456 89
imp 443 457
imp 458 89
imp 459 89
imp 415 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 465 89
all 466
imp 467 89
= 1 51
imp 468 469
all 470
all 471
= 267 6
imp 473 89
all 474
imp 475 89
all 476
= 322 17
imp 478 89
all 479
imp 480 89
imp 481 89
imp 321 482
imp 483 89
imp 484 89
all 485
imp 486 89
all 487
all 488
imp 359 350
all 490
all 491
all 492
all 493
imp 350 89
all 495
imp 496 89
all 497
all 498
all 499
s 420
= 184 501
imp 502 89
all 503
imp 504 89
v n7
* 5 506
s 507
+ 508 1
= 509 426
imp 510 89
all 511
imp 512 89
+ 431 507
= 142 514
imp 515 89
all 516
imp 517 89
imp 518 89
imp 513 519
imp 520 89
imp 350 521
imp 505 522
all 523
all 524
s 281
* 526 5
s 527
= 444 528
imp 529 89
all 530
imp 531 89
* 1 528
+ 533 127
= 17 534
imp 535 89
all 536
imp 537 89
imp 538 89
imp 532 539
imp 540 89
imp 541 89
imp 525 542
imp 543 89
imp 544 89
imp 415 545
imp 546 89
imp 547 89
all 548
imp 549 89
imp 550 89
all 551
imp 552 89
= 184 506
imp 554 89
all 555
imp 556 89
v n8
* 5 558
s 559
+ 560 1
= 561 426
imp 562 89
all 563
imp 564 89
+ 431 559
= 142 566
imp 567 89
all 568
imp 569 89
imp 570 89
imp 565 571
imp 572 89
imp 350 573
imp 557 574
all 575
all 576
* 284 5
s 578
= 444 579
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
imp 577 593
imp 594 89
imp 595 89
imp 415 596
imp 597 89
imp 598 89
all 599
imp 600 89
imp 601 89
all 602
imp 603 89
* 1 127
= 5 605
imp 606 89
imp 604 607
imp 608 89
imp 609 89
all 610
imp 611 89
imp 553 612
all 613
all 614
all 615
= 267 17
imp 617 89
all 618
imp 619 89
= 267 69
imp 621 89
all 622
imp 623 89
imp 271 624
imp 620 625
all 626
all 627
= 184 420
imp 629 89
all 630
imp 631 89
imp 632 522
all 633
all 634
s 289
= 444 636
imp 637 89
all 638
imp 639 89
* 1 636
+ 641 127
= 17 642
imp 643 89
all 644
imp 645 89
imp 646 89
imp 640 647
imp 648 89
imp 649 89
imp 635 650
imp 651 89
imp 652 89
imp 415 653
imp 654 89
imp 655 89
all 656
imp 657 89
imp 658 89
all 659
imp 660 89
imp 661 271
all 662
all 663
imp 271 664
all 665
= 0 0
imp 201 667
+ 142 127
= 669 283
v n10
= 184 671
imp 672 89
all 673
imp 674 89
* 183 5
s 676
+ 677 1
= 678 426
imp 679 89
all 680
imp 681 89
+ 431 676
= 142 683
imp 684 89
all 685
imp 686 89
imp 687 89
imp 682 688
imp 689 89
imp 350 690
imp 675 691
all 692
all 693
+ 284 1
s 558
* 696 5
s 697
= 695 698
imp 699 89
all 700
imp 701 89
* 1 698
+ 703 283
= 17 704
imp 705 89
all 706
imp 707 89
imp 708 89
imp 702 709
imp 710 89
imp 711 89
imp 694 712
imp 713 89
imp 714 89
imp 415 715
imp 716 89
imp 717 89
all 718
imp 719 89
imp 720 89
all 721
imp 722 89
v n9
= 184 724
imp 725 89
all 726
imp 727 89
imp 728 691
all 729
all 730
s 506
* 732 5
s 733
= 282 734
imp 735 89
all 736
imp 737 89
* 1 734
+ 739 142
= 17 740
imp 741 89
all 742
imp 743 89
imp 744 89
imp 738 745
imp 746 89
imp 747 89
imp 731 748
imp 749 89
imp 750 89
imp 415 751
imp 752 89
imp 753 89
all 754
imp 755 89
imp 756 89
all 757
imp 758 89
= 184 558
imp 760 89
all 761
imp 762 89
imp 763 691
all 764
all 765
* 501 5
s 767
= 444 768
imp 769 89
all 770
imp 771 89
* 1 768
+ 773 127
= 17 774
imp 775 89
all 776
imp 777 89
imp 778 89
imp 772 779
imp 780 89
imp 781 89
imp 766 782
imp 783 89
imp 784 89
imp 415 785
imp 786 89
imp 787 89
all 788
imp 789 89
imp 790 89
all 791
imp 792 89
* 59 0
= 794 17
imp 795 89
imp 793 796
imp 797 89
imp 798 89
imp 759 799
imp 800 89
imp 801 89
imp 723 802
imp 803 89
imp 804 89
imp 670 805
imp 806 89
imp 807 89
all 808
imp 809 89
imp 810 89
all 811
imp 812 89
imp 813 89
all 814
imp 815 89
imp 816 89
all 817
imp 818 89
imp 219 819
imp 820 89
imp 668 821
imp 822 89
imp 201 823
all 824
all 825
imp 419 691
all 827
all 828
imp 415 89
imp 829 830
imp 831 89
imp 832 89
imp 415 833
imp 834 89
imp 835 89
all 836
imp 837 89
imp 838 89
all 839
imp 840 89
* 127 1
= 842 17
imp 843 89
all 844
imp 845 89
= 842 69
imp 847 89
all 848
imp 849 89
imp 846 850
all 851
all 852
all 853
imp 188 123
all 855
all 856
= 25 69
imp 858 89
all 859
imp 860 89
imp 271 861
all 862
all 863
= 8 127
imp 865 89
all 866
imp 867 89
= 59 17
imp 869 89
all 870
imp 871 89
imp 868 872
imp 271 873
all 874
imp 136 89
imp 875 876
imp 877 89
imp 878 89
imp 271 879
imp 880 89
imp 881 89
all 882
imp 883 89
all 884
all 885
* 5 5
* 5 887
s 888
= 58 889
imp 890 89
all 891
imp 892 89
imp 271 893
all 894
* 127 17
* 896 59
* 163 70
= 897 898
all 899
all 900
all 901
all 902
= 267 142
imp 904 89
all 905
imp 906 89
= 8 142
imp 908 89
all 909
imp 910 89
= 59 283
imp 912 89
all 913
imp 914 89
imp 911 915
imp 271 916
all 917
= 25 127
imp 919 89
all 920
imp 921 89
* 183 283
s 923
* 924 5
* 304 283
s 926
* 927 1
s 928
= 925 929
imp 930 89
all 931
imp 932 89
imp 933 89
all 934
imp 935 89
imp 277 936
imp 922 937
imp 918 938
imp 907 939
all 940
all 941
all 942
all 943
s 70
* 5 945
+ 946 1
* 17 947
s 948
s 69
* 950 945
= 949 951
all 952
all 953
all 954
= 59 127
imp 956 89
all 957
imp 958 89
imp 219 959
imp 271 960
all 961
= 7 127
imp 963 89
all 964
imp 965 89
* 6 142
s 967
* 968 1
* 366 17
s 970
= 969 971
imp 972 89
all 973
imp 974 89
imp 966 975
all 976
imp 977 89
all 978
imp 979 89
imp 962 980
imp 620 981
all 982
all 983
s 309
+ 896 5
* 985 986
+ 17 987
* 1 986
+ 989 17
* 990 304
+ 991 5
= 988 992
all 993
all 994
all 995
all 996
* 366 1
= 998 5
imp 999 89
all 1000
imp 1001 89
+ 283 5
= 1003 372
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 370 1008
imp 1009 89
imp 1002 1010
imp 379 1011
all 1012
all 1013
all 1014
all 1015
all 1016
= 267 127
imp 1018 89
all 1019
imp 1020 89
= 59 142
imp 1022 89
all 1023
imp 1024 89
imp 868 1025
imp 271 1026
all 1027
= 5 372
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
imp 370 1033
imp 1034 89
= 184 283
imp 1036 89
all 1037
imp 1038 89
* 183 420
s 1040
= 7 1041
imp 1042 89
all 1043
imp 1044 89
* 1 1041
+ 1046 5
= 506 1047
imp 1048 89
all 1049
imp 1050 89
imp 1051 89
imp 1045 1052
imp 1053 89
= 127 1047
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
imp 1045 1059
imp 1060 89
imp 1054 1061
imp 1039 1062
all 1063
all 1064
imp 1065 89
imp 1035 1066
imp 1067 89
imp 1068 89
all 1069
imp 1070 89
imp 868 1071
imp 1028 1072
imp 1021 1073
all 1074
all 1075
all 1076
all 1077
imp 350 911
all 1079
all 1080
all 1081
all 1082
= 143 5
imp 1084 89
all 1085
imp 1086 89
* 183 142
s 1088
= 7 1089
imp 1090 89
all 1091
imp 1092 89
* 1 1089
+ 1094 5
= 127 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
imp 1093 1100
imp 1101 89
imp 1054 1102
imp 1039 1103
all 1104
all 1105
imp 1106 89
all 1107
imp 1108 89
imp 1087 1109
imp 875 1110
imp 271 1111
all 1112
all 1113
all 1114
all 1115
* 183 506
s 1117
= 7 1118
imp 1119 89
all 1120
imp 1121 89
* 1 1118
+ 1123 5
= 558 1124
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
imp 1122 1129
imp 1130 89
imp 1131 350
imp 632 1132
all 1133
all 1134
imp 1135 89
imp 649 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
all 1144
all 1145
all 1146
all 1147
* 183 558
s 1149
= 7 1150
imp 1151 89
all 1152
imp 1153 89
* 1 1150
+ 1155 5
= 724 1156
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
imp 1154 1161
imp 1162 89
imp 1163 1054
imp 1039 1164
all 1165
all 1166
= 184 127
imp 1168 89
all 1169
imp 1170 89
= 283 1095
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
imp 1093 1176
imp 1177 89
imp 1178 1054
imp 1171 1179
imp 1167 1180
all 1181
all 1182
all 1183
all 1184
all 1185
all 1186
all 1187
imp 632 691
all 1189
all 1190
imp 1191 650
imp 1192 89
imp 1193 89
imp 415 1194
imp 1195 89
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
imp 505 691
all 1203
all 1204
* 281 127
s 1206
+ 1207 1
= 1208 528
imp 1209 89
all 1210
imp 1211 89
+ 533 1206
= 17 1213
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
imp 1212 1218
imp 1219 89
imp 1220 89
imp 1205 1221
imp 1222 89
imp 1223 89
imp 415 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1202 1232
all 1233
all 1234
imp 1202 89
all 1236
imp 1237 89
all 1238
+ 283 127
= 1240 420
v n11
= 184 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 691
all 1247
all 1248
s 724
* 1250 5
s 1251
= 695 1252
imp 1253 89
all 1254
imp 1255 89
* 1 1252
+ 1257 283
= 17 1258
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
imp 1256 1263
imp 1264 89
imp 1265 89
imp 1249 1266
imp 1267 89
imp 1268 89
imp 415 1269
imp 1270 89
imp 1271 89
all 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
= 282 698
imp 1278 89
all 1279
imp 1280 89
+ 703 142
= 17 1282
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
imp 1281 1287
imp 1288 89
imp 1289 89
imp 694 1290
imp 1291 89
imp 1292 89
imp 415 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
* 59 142
= 1302 17
+ 732 1
= 1304 420
imp 1305 89
all 1306
imp 1307 89
= 142 0
imp 1308 1309
+ 420 1
= 1311 506
imp 1312 89
all 1313
imp 1314 89
+ 724 127
= 1316 671
v n15
= 184 1318
imp 1319 89
all 1320
imp 1321 89
imp 1322 691
all 1323
all 1324
v n13
s 1326
* 1327 5
s 1328
= 695 1329
imp 1330 89
all 1331
imp 1332 89
* 1 1329
+ 1334 283
= 17 1335
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
imp 1333 1340
imp 1341 89
imp 1342 89
imp 1325 1343
imp 1344 89
imp 1345 89
imp 415 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
v n14
= 184 1355
imp 1356 89
all 1357
imp 1358 89
imp 1359 691
all 1360
all 1361
v n12
s 1363
* 1364 5
s 1365
= 282 1366
imp 1367 89
all 1368
imp 1369 89
* 1 1366
+ 1371 142
= 17 1372
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1370 1377
imp 1378 89
imp 1379 89
imp 1362 1380
imp 1381 89
imp 1382 89
imp 415 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
* 59 558
= 1392 17
imp 1393 89
imp 793 1394
imp 1395 89
imp 1396 89
imp 1391 1397
imp 1398 89
imp 1399 89
imp 1354 1400
imp 1401 89
imp 1402 89
imp 1317 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1315 1417
imp 1418 89
imp 1310 1419
imp 1420 89
imp 1303 1421
imp 793 1422
imp 1301 1423
imp 1277 1424
imp 1241 1425
all 1426
all 1427
all 1428
all 1429
all 1430
all 1431
all 1432
= 7 0
imp 1434 89
all 1435
imp 1436 89
= 51 0
imp 1437 1438
+ 0 127
= 1440 142
= 695 734
imp 1442 89
all 1443
imp 1444 89
+ 739 283
= 17 1446
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
imp 1445 1451
imp 1452 89
imp 1453 89
imp 731 1454
imp 1455 89
imp 1456 89
imp 415 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
= 282 402
imp 1466 89
all 1467
imp 1468 89
+ 407 142
= 17 1470
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
imp 1469 1475
imp 1476 89
imp 1477 89
imp 829 1478
imp 1479 89
imp 1480 89
imp 415 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
all 1487
imp 1488 89
* 59 51
= 1490 17
imp 1491 89
imp 793 1492
imp 1493 89
imp 1494 89
imp 1489 1495
imp 1496 89
imp 1497 89
imp 1465 1498
imp 1499 89
imp 1500 89
imp 1441 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 112 1515
imp 1516 89
imp 1439 1517
imp 1518 89
all 1519
imp 201 89
imp 1521 219
all 1522
all 1523
imp 829 457
imp 1525 89
imp 1526 89
imp 415 1527
imp 1528 89
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 469
all 1536
imp 1205 542
imp 1538 89
imp 1539 89
imp 415 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 557 691
all 1549
all 1550
imp 1551 593
imp 1552 89
imp 1553 89
imp 415 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
* 183 1
= 5 1563
imp 1564 89
imp 1562 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 1548 1570
all 1571
all 1572
= 282 579
imp 1574 89
all 1575
imp 1576 89
+ 584 142
= 17 1578
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 1577 1583
imp 1584 89
imp 1585 89
imp 1551 1586
imp 1587 89
imp 1588 89
imp 415 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
imp 1562 119
imp 1597 1598
all 1599
all 1600
all 1601
imp 793 1303
imp 1301 1603
imp 1277 1604
imp 1241 1605
imp 1421 1606
all 1607
all 1608
all 1609
all 1610
all 1611
all 1612
all 1613
+ 304 17
= 1615 142
= 695 142
imp 1617 89
all 1618
imp 1619 89
= 5 0
imp 1620 1621
= 143 283
imp 1623 89
all 1624
imp 1625 89
+ 506 127
= 1627 558
= 184 1326
imp 1629 89
all 1630
imp 1631 89
imp 1632 691
all 1633
all 1634
s 1242
* 1636 5
s 1637
= 695 1638
imp 1639 89
all 1640
imp 1641 89
* 1 1638
+ 1643 283
= 17 1644
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
imp 1642 1649
imp 1650 89
imp 1651 89
imp 1635 1652
imp 1653 89
imp 1654 89
imp 415 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
= 184 1363
imp 1664 89
all 1665
imp 1666 89
imp 1667 691
all 1668
all 1669
s 671
* 1671 5
s 1672
= 282 1673
imp 1674 89
all 1675
imp 1676 89
* 1 1673
+ 1678 142
= 17 1679
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
imp 1677 1684
imp 1685 89
imp 1686 89
imp 1670 1687
imp 1688 89
imp 1689 89
imp 415 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
* 59 283
= 1699 17
imp 1700 89
imp 793 1701
imp 1702 89
imp 1703 89
imp 1698 1704
imp 1705 89
imp 1706 89
imp 1663 1707
imp 1708 89
imp 1709 89
imp 1628 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1626 1724
imp 1725 89
imp 1622 1726
imp 1727 89
= 695 281
imp 1729 89
all 1730
imp 1731 89
imp 1732 206
= 282 283
imp 1734 89
all 1735
imp 1736 89
+ 732 127
= 1738 558
= 184 1364
imp 1740 89
all 1741
imp 1742 89
imp 1743 691
all 1744
all 1745
s 1671
* 1747 5
s 1748
= 282 1749
imp 1750 89
all 1751
imp 1752 89
* 1 1749
+ 1754 142
= 17 1755
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
imp 1753 1760
imp 1761 89
imp 1762 89
imp 1746 1763
imp 1764 89
imp 1765 89
imp 415 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1303 89
imp 793 1775
imp 1776 89
imp 1777 89
imp 1774 1778
imp 1779 89
imp 1780 89
imp 1663 1781
imp 1782 89
imp 1783 89
imp 1739 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
all 1796
imp 1797 89
imp 1737 1798
imp 1799 89
imp 1733 1800
imp 1801 89
s 284
+ 1803 1
= 1804 281
imp 1805 89
all 1806
imp 1807 89
imp 1808 231
= 1738 696
= 184 1327
imp 1811 89
all 1812
imp 1813 89
imp 1814 691
all 1815
all 1816
s 1636
* 1818 5
s 1819
= 695 1820
imp 1821 89
all 1822
imp 1823 89
* 1 1820
+ 1825 283
= 17 1826
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
imp 1824 1831
imp 1832 89
imp 1833 89
imp 1817 1834
imp 1835 89
imp 1836 89
imp 415 1837
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
+ 283 142
* 59 1846
= 1847 17
imp 1848 89
imp 793 1849
imp 1850 89
imp 1851 89
imp 1774 1852
imp 1853 89
imp 1854 89
imp 1845 1855
imp 1856 89
imp 1857 89
imp 1810 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 288 1872
imp 1873 89
imp 1809 1874
imp 1875 89
imp 1802 1876
imp 1728 1877
imp 1616 1878
all 1879
all 1880
all 1881
all 1882
all 1883
imp 1202 271
all 1885
all 1886
= 444 17
imp 1888 89
all 1889
imp 1890 89
imp 1891 206
imp 1301 1778
imp 1893 89
imp 1894 89
imp 1277 1895
imp 1896 89
imp 1897 89
imp 1241 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 922 1912
imp 1913 89
imp 1892 1914
imp 1915 89
imp 1916 206
imp 1891 1917
all 1918
all 1919
all 1920
= 282 127
imp 1922 89
all 1923
imp 1924 89
imp 1925 1621
= 128 142
imp 1927 89
all 1928
imp 1929 89
+ 420 127
= 1931 506
= 695 1673
imp 1933 89
all 1934
imp 1935 89
+ 1678 283
= 17 1937
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
imp 1936 1942
imp 1943 89
imp 1944 89
imp 1670 1945
imp 1946 89
imp 1947 89
imp 415 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
= 282 1252
imp 1957 89
all 1958
imp 1959 89
+ 1257 142
= 17 1961
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
imp 1960 1966
imp 1967 89
imp 1968 89
imp 1249 1969
imp 1970 89
imp 1971 89
imp 415 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
imp 1980 1704
imp 1981 89
imp 1982 89
imp 1956 1983
imp 1984 89
imp 1985 89
imp 1932 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
imp 1930 2000
imp 2001 89
imp 1926 2002
imp 2003 89
imp 1925 206
imp 1980 1778
imp 2006 89
imp 2007 89
imp 1956 2008
imp 2009 89
imp 2010 89
imp 1932 2011
imp 2012 89
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 1930 2025
imp 2026 89
imp 2005 2027
imp 2028 89
imp 2029 119
imp 2004 2030
all 2031
all 2032
all 2033
all 2034
imp 195 1438
= 669 142
imp 759 1495
imp 2038 89
imp 2039 89
imp 1465 2040
imp 2041 89
imp 2042 89
imp 2037 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 107 2057
imp 2058 89
imp 2036 2059
imp 2060 89
all 2061
= 282 304
imp 2063 89
all 2064
imp 2065 89
imp 2066 206
= 444 142
imp 2068 89
all 2069
imp 2070 89
+ 501 127
= 2072 506
= 184 1636
imp 2074 89
all 2075
imp 2076 89
imp 2077 691
all 2078
all 2079
s 1250
* 2081 5
s 2082
= 282 2083
imp 2084 89
all 2085
imp 2086 89
* 1 2083
+ 2088 142
= 17 2089
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
imp 2087 2094
imp 2095 89
imp 2096 89
imp 2080 2097
imp 2098 89
imp 2099 89
imp 415 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 2108 1778
imp 2109 89
imp 2110 89
imp 1956 2111
imp 2112 89
imp 2113 89
imp 2073 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
imp 2071 2128
imp 2129 89
imp 2067 2130
imp 2131 89
+ 526 1
= 2133 304
imp 2134 89
all 2135
imp 2136 89
imp 2137 231
= 444 281
imp 2139 89
all 2140
imp 2141 89
= 2072 732
= 695 1749
imp 2144 89
all 2145
imp 2146 89
+ 1754 283
= 17 2148
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
imp 2147 2153
imp 2154 89
imp 2155 89
imp 1746 2156
imp 2157 89
imp 2158 89
imp 415 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
imp 2108 1852
imp 2168 89
imp 2169 89
imp 2167 2170
imp 2171 89
imp 2172 89
imp 2143 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 2142 2187
imp 2188 89
imp 2138 2189
imp 2190 89
imp 2132 2191
imp 2004 2192
all 2193
all 2194
all 2195
all 2196
imp 1916 89
all 2198
imp 2199 89
all 2200
all 2201
* 5 283
s 2203
+ 2204 1
= 2205 426
imp 2206 89
all 2207
imp 2208 89
+ 431 2203
= 142 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 2209 2215
imp 2216 89
imp 350 2217
imp 419 2218
all 2219
all 2220
imp 2221 830
imp 2222 89
imp 2223 89
imp 415 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
all 2232
s 161
+ 2234 1
= 2235 163
imp 2236 89
all 2237
imp 2238 89
imp 123 2239
imp 620 2240
imp 1925 2241
all 2242
all 2243
all 2244
all 2245
* 127 283
s 2247
+ 2248 1
= 2249 528
imp 2250 89
all 2251
imp 2252 89
+ 533 2247
= 17 2254
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
imp 2253 2259
imp 2260 89
imp 2261 89
imp 525 2262
imp 2263 89
imp 2264 89
imp 415 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
imp 2270 89
all 2271
imp 2272 89
imp 661 2273
all 2274
all 2275
all 2276
= 143 51
imp 2278 89
all 2279
imp 2280 89
imp 2281 1621
= 17 0
imp 2283 1621
* 5 724
s 2285
+ 2286 1
= 2287 426
imp 2288 89
all 2289
imp 2290 89
+ 431 2285
= 142 2292
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
imp 2291 2297
imp 2298 89
imp 350 2299
imp 557 2300
all 2301
all 2302
imp 2303 593
imp 2304 89
imp 2305 89
imp 415 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
= 64 127
imp 2315 89
imp 2314 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
= 400 142
imp 2322 89
all 2323
imp 2324 89
imp 2283 89
* 142 1
= 2327 5
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
imp 2326 2332
imp 2325 2333
imp 2334 89
imp 2321 2335
imp 2336 89
imp 2337 89
imp 2284 2338
imp 2339 89
imp 2340 89
imp 2282 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
all 2349
all 2350
= 400 17
imp 2352 89
all 2353
imp 2354 89
imp 469 89
imp 2356 262
imp 959 2357
all 2358
imp 2359 89
imp 2355 2360
imp 2361 89
= 128 51
imp 2363 89
all 2364
imp 2365 89
imp 2366 1621
= 127 0
imp 2368 1621
= 64 142
imp 2370 89
imp 604 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
= 400 127
imp 2377 89
all 2378
imp 2379 89
imp 2368 89
= 842 5
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
imp 2381 2386
imp 2380 2387
imp 2388 89
imp 2376 2389
imp 2390 89
imp 2391 89
imp 2369 2392
imp 2393 89
imp 2394 89
imp 2367 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 2362 2400
imp 2362 89
imp 2402 206
imp 2403 89
imp 2401 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
all 2409
all 2410
imp 661 89
all 2412
imp 2413 89
all 2414
all 2415
= 70 5
imp 2417 89
all 2418
imp 2419 89
imp 2420 2385
imp 846 2421
all 2422
all 2423
all 2424
imp 577 1586
imp 2426 89
imp 2427 89
imp 415 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 604 119
imp 2436 2437
all 2438
all 2439
all 2440
all 2441
imp 632 2300
all 2443
all 2444
imp 2445 650
imp 2446 89
imp 2447 89
imp 415 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
+ 558 420
= 184 2457
imp 2458 89
all 2459
imp 2460 89
imp 2461 2300
all 2462
all 2463
* 283 127
s 2465
+ 2466 1
+ 420 142
s 2468
* 2469 5
s 2470
= 2467 2471
imp 2472 89
all 2473
imp 2474 89
* 1 2471
+ 2476 2465
= 17 2477
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
imp 2475 2482
imp 2483 89
imp 2484 89
imp 2464 2485
imp 2486 89
imp 2487 89
imp 415 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
imp 2456 2496
all 2497
all 2498
imp 661 2499
all 2500
all 2501
all 2502
imp 763 2300
all 2504
all 2505
= 282 768
imp 2507 89
all 2508
imp 2509 89
+ 773 142
= 17 2511
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
imp 2510 2516
imp 2517 89
imp 2518 89
imp 2506 2519
imp 2520 89
imp 2521 89
imp 415 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2314 2420
imp 2530 2531
imp 147 2532
all 2533
all 2534
all 2535
all 2536
all 2537
* 896 1
= 2539 163
imp 2540 89
all 2541
imp 2542 89
imp 2543 2420
imp 2326 2544
all 2545
all 2546
all 2547
= 400 283
imp 2549 89
all 2550
imp 2551 89
* 5 671
s 2553
+ 2554 1
= 2555 426
imp 2556 89
all 2557
imp 2558 89
+ 431 2553
= 142 2560
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 2559 2565
imp 2566 89
imp 350 2567
imp 557 2568
all 2569
all 2570
imp 2571 593
imp 2572 89
imp 2573 89
imp 415 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
imp 2579 89
all 2580
imp 2581 89
imp 2582 2315
all 2583
* 283 1
= 2585 5
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
imp 728 2568
all 2591
all 2592
= 444 734
imp 2594 89
all 2595
imp 2596 89
+ 739 127
= 17 2598
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 2597 2603
imp 2604 89
imp 2605 89
imp 2593 2606
imp 2607 89
imp 2608 89
imp 415 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 1025
all 2618
= 143 17
imp 2620 89
all 2621
imp 2622 89
imp 2619 2623
imp 2623 2619
imp 2625 89
imp 2624 2626
imp 2627 89
imp 2590 2628
imp 2584 2629
imp 2326 2630
imp 2552 2631
all 2632
all 2633
all 2634
all 2635
all 2636
+ 283 1
= 2638 51
imp 2639 89
all 2640
imp 2641 89
imp 2642 2283
imp 2368 2283
imp 763 2568
all 2645
all 2646
imp 2647 782
imp 2648 89
imp 2649 89
imp 415 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
* 1 17
= 2659 142
imp 2660 89
imp 2658 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
= 2585 17
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
imp 2381 2671
imp 2552 2672
imp 2673 89
imp 2666 2674
imp 2675 89
imp 2676 89
imp 2644 2677
imp 2678 89
imp 2679 89
imp 2643 2680
imp 2681 89
imp 2314 2315
imp 2682 2683
all 2684
all 2685
all 2686
all 2687
all 2688
all 2683
imp 2343 2690
all 2691
all 2692
all 2693
all 2694
imp 2343 2334
all 2696
all 2697
all 2698
all 2699
imp 2314 1025
all 2701
imp 2343 2702
all 2703
all 2704
all 2705
all 2706
imp 667 1621
= 64 0
imp 2709 89
imp 604 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 667 89
imp 2716 2386
imp 2380 2717
imp 2718 89
imp 2715 2719
imp 2720 89
imp 2721 89
imp 2708 2722
imp 2723 89
imp 2724 89
imp 2367 2725
imp 2726 89
imp 2727 1621
all 2728
all 2729
all 2730
imp 2343 2282
all 2732
all 2733
all 2734
all 2735
= 1311 51
imp 2737 89
all 2738
imp 2739 89
imp 2740 2368
imp 1309 2368
* 5 1242
s 2743
+ 2744 1
= 2745 426
imp 2746 89
all 2747
imp 2748 89
+ 431 2743
= 142 2750
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
imp 2749 2755
imp 2756 89
imp 350 2757
imp 728 2758
all 2759
all 2760
imp 2761 2606
imp 2762 89
imp 2763 89
imp 415 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
= 605 283
imp 2773 89
imp 2772 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
= 400 420
imp 2780 89
all 2781
imp 2782 89
imp 1309 89
* 420 1
= 2785 127
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
imp 2784 2790
imp 2783 2791
imp 2792 89
imp 2779 2793
imp 2794 89
imp 2795 89
imp 2742 2796
imp 2797 89
imp 2798 89
imp 2741 2799
imp 2800 89
imp 2740 1621
imp 1309 1621
imp 557 2758
all 2804
all 2805
imp 2806 593
imp 2807 89
imp 2808 89
imp 415 2809
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
= 64 283
imp 2818 89
imp 2817 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
= 2785 5
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
imp 2784 2829
imp 2783 2830
imp 2831 89
imp 2824 2832
imp 2833 89
imp 2834 89
imp 2803 2835
imp 2836 89
imp 2837 89
imp 2802 2838
imp 2839 89
= 127 5
imp 2840 2841
imp 2801 2842
all 2843
all 2844
all 2845
all 2846
all 2847
all 2848
imp 2840 89
all 2850
imp 2851 89
imp 2852 262
all 2853
imp 2343 2854
all 2855
all 2856
all 2857
all 2858
imp 231 89
all 2860
imp 2861 89
imp 2862 206
all 2863
imp 872 872
imp 102 2865
all 2866
imp 2867 89
imp 92 2868
imp 2869 89
imp 2870 89
imp 102 2871
imp 2872 89
all 2873
+ 69 1
= 2875 127
imp 2876 89
imp 966 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 271 2885
all 2886
all 2887
= 1 127
imp 2283 2889
+ 842 5
= 2891 142
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
imp 966 2896
imp 2897 89
imp 1021 2898
imp 2899 89
imp 2890 2900
imp 2901 89
imp 2879 2902
all 2903
all 2904
all 2905
all 2906
imp 1621 262
+ 70 5
= 2909 127
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
imp 277 2914
imp 2915 89
imp 620 2916
imp 2917 89
imp 2908 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
all 2923
all 2924
imp 959 872
imp 1025 2926
all 2927
imp 2928 89
imp 872 2929
imp 2930 89
imp 2931 89
imp 959 2932
imp 2933 89
imp 1025 872
imp 959 2935
all 2936
imp 2937 89
imp 959 2938
imp 2939 89
imp 2940 89
imp 872 2941
imp 2942 89
imp 2934 2943
all 2944
all 2945
all 2946
= 842 18
imp 2948 89
all 2949
imp 2950 89
imp 2951 2385
imp 846 2952
all 2953
all 2954
all 2955
imp 2951 846
imp 2385 2957
all 2958
all 2959
all 2960
+ 17 163
+ 0 842
= 2962 2963
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2970 2420
all 2971
all 2972
* 283 5
+ 142 2974
+ 127 2585
= 2975 2976
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
+ 127 2974
+ 17 2585
= 2984 2985
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
= 2975 2985
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 2992 2999
imp 2983 3000
all 3001
all 3002
all 3003
all 3004
* 142 5
+ 127 3006
+ 17 2327
= 3007 3008
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
+ 17 3006
+ 127 2327
= 3016 3017
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3015 3024
all 3025
all 3026
all 3027
= 2327 127
imp 3029 89
all 3030
imp 3031 89
imp 3015 2992
imp 3032 3033
all 3034
all 3035
all 3036
all 3037
imp 2420 2970
all 3039
all 3040
imp 915 872
imp 1025 3042
all 3043
imp 3044 89
imp 1025 3045
imp 3046 89
imp 3047 89
imp 959 3048
imp 3049 89
imp 959 3042
all 3051
imp 3052 89
imp 1025 3053
imp 3054 89
imp 3055 89
imp 872 3056
imp 3057 89
imp 3050 3058
imp 2983 3059
all 3060
all 3061
all 3062
all 3063
= 7 142
imp 3065 89
all 3066
imp 3067 89
+ 896 1
= 3069 142
imp 3070 89
imp 3068 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 1021 3076
imp 3077 89
imp 2284 3078
imp 3079 89
imp 2879 3080
all 3081
all 3082
all 3083
all 3084
imp 1621 206
imp 620 2882
imp 3087 89
imp 3086 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
all 3093
all 3094
= 444 283
imp 3096 89
all 3097
imp 3098 89
* 142 127
+ 3100 17
= 3101 283
imp 3102 89
imp 3099 3103
imp 3104 89
= 7 283
imp 3106 89
all 3107
imp 3108 89
+ 3006 1
= 3110 283
imp 3111 89
imp 3109 3112
imp 3113 89
= 17 1
imp 3115 89
imp 2841 3116
imp 3117 89
imp 3114 3118
imp 3105 3119
all 3120
all 3121
all 3122
all 3123
all 3124
all 3125
imp 2902 2879
imp 3080 3127
imp 1021 3128
all 3129
all 3130
all 3131
all 3132
imp 2902 2876
imp 3080 3134
all 3135
all 3136
all 3137
all 3138
+ 142 842
= 2962 3140
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
imp 2920 3147
all 3148
all 3149
all 3150
= 5 17
imp 2368 3152
= 184 142
imp 3154 89
all 3155
imp 3156 89
+ 2327 17
= 3158 127
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
imp 3157 3163
imp 3164 89
imp 907 3165
imp 3166 89
imp 3153 3167
imp 3168 89
imp 915 2935
all 3170
imp 3171 89
imp 959 3172
imp 3173 89
imp 3174 89
imp 1025 3175
imp 3176 89
imp 3058 3177
imp 3169 3178
all 3179
all 3180
all 3181
all 3182
imp 2934 89
all 3184
imp 3185 89
imp 922 3186
all 3187
all 3188
all 3189
all 3186
all 3191
imp 2420 2543
all 3193
all 3194
all 3195
= 842 283
imp 3197 89
all 3198
imp 3199 89
= 842 142
imp 3201 89
all 3202
imp 3203 89
= 59 420
imp 3205 89
all 3206
imp 3207 89
imp 915 1025
imp 3208 3209
all 3210
imp 3211 89
imp 3204 3212
imp 3213 89
imp 3214 89
imp 3200 3215
imp 3216 89
* 17 283
= 59 3218
imp 3219 89
all 3220
imp 3221 89
* 17 142
= 59 3223
imp 3224 89
all 3225
imp 3226 89
* 17 127
= 59 3228
imp 3229 89
all 3230
imp 3231 89
imp 3227 3232
imp 3222 3233
imp 3217 3234
all 3235
all 3236
all 3237
all 3238
all 3239
imp 119 2420
all 3241
all 3242
imp 872 469
imp 959 3244
all 3245
= 55 17
imp 3247 89
all 3248
imp 3249 89
= 59 51
imp 3251 89
all 3252
imp 3253 89
imp 872 3254
imp 959 3255
all 3256
imp 3257 89
imp 97 3258
imp 3259 89
imp 3260 89
imp 3250 3261
imp 3262 89
imp 3246 3263
all 3264
all 3265
imp 959 469
imp 872 3267
all 3268
= 59 896
imp 3270 89
all 3271
imp 3272 89
imp 3273 959
imp 959 3273
imp 3275 89
imp 3274 3276
imp 3277 89
imp 3269 3278
all 3279
all 3280
all 3281
imp 1025 469
imp 872 3283
all 3284
imp 3273 872
imp 872 3273
imp 3287 89
imp 3286 3288
imp 3289 89
imp 3285 3290
all 3291
all 3292
all 3293
imp 2356 2889
imp 1025 3295
all 3296
imp 3297 89
imp 2380 3298
imp 3299 89
imp 846 89
imp 850 89
imp 2386 3302
imp 3301 3303
imp 3300 3304
all 3305
all 3306
all 3307
= 400 506
imp 3309 89
all 3310
imp 3311 89
= 59 558
imp 3313 89
all 3314
imp 3315 89
= 1 506
imp 2356 3317
imp 3316 3318
all 3319
imp 3320 89
imp 3312 3321
imp 3322 89
= 283 0
imp 3324 89
+ 506 1
= 3326 51
imp 3327 89
all 3328
imp 3329 89
imp 3330 2368
imp 3324 2368
* 5 1363
s 3333
+ 3334 1
= 3335 426
imp 3336 89
all 3337
imp 3338 89
+ 431 3333
= 142 3340
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
imp 3339 3345
imp 3346 89
imp 350 3347
imp 728 3348
all 3349
all 3350
imp 3351 2606
imp 3352 89
imp 3353 89
imp 415 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
= 2659 420
imp 3363 89
imp 3362 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
* 506 1
= 3370 17
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
imp 3325 3375
imp 3312 3376
imp 3377 89
imp 3369 3378
imp 3379 89
imp 3380 89
imp 3332 3381
imp 3382 89
imp 3383 89
imp 3331 3384
imp 3385 89
imp 3330 2283
imp 1309 2283
imp 763 3348
all 3389
all 3390
imp 3391 782
imp 3392 89
imp 3393 89
imp 415 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 3402 2819
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
= 3370 5
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
imp 2784 3412
imp 3312 3413
imp 3414 89
imp 3407 3415
imp 3416 89
imp 3417 89
imp 3388 3418
imp 3419 89
imp 3420 89
imp 3387 3421
imp 3422 89
= 246 0
imp 3330 3424
* 283 142
= 3426 0
imp 3427 3424
+ 724 558
= 184 3429
imp 3430 89
all 3431
imp 3432 89
imp 3433 3348
all 3434
all 3435
+ 506 420
s 3437
* 3438 5
s 3439
= 444 3440
imp 3441 89
all 3442
imp 3443 89
* 1 3440
+ 3445 127
= 17 3446
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
imp 3444 3451
imp 3452 89
imp 3453 89
imp 3436 3454
imp 3455 89
imp 3456 89
imp 415 3457
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
* 1 69
* 420 283
= 3466 3467
imp 3468 89
imp 3465 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3427 89
= 3370 69
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
imp 3475 3480
imp 3312 3481
imp 3482 89
imp 3474 3483
imp 3484 89
imp 3485 89
imp 3428 3486
imp 3487 89
imp 3488 89
imp 3425 3489
imp 3490 89
imp 3423 3491
imp 3386 3492
imp 2784 3493
imp 3325 3494
imp 3323 3495
all 3496
all 3497
all 3498
all 3499
all 3500
all 3501
all 3502
imp 1621 89
imp 3427 2368
= 64 3467
imp 3506 89
imp 3362 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3475 3412
imp 3312 3513
imp 3514 89
imp 3512 3515
imp 3516 89
imp 3517 89
imp 3505 3518
imp 3519 89
imp 3520 89
imp 3331 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3324 2283
= 64 420
imp 3528 89
imp 3402 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3325 3412
imp 3312 3535
imp 3536 89
imp 3534 3537
imp 3538 89
imp 3539 89
imp 3527 3540
imp 3541 89
imp 3542 89
imp 3387 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 3330 1621
imp 557 3348
all 3550
all 3551
imp 3552 593
imp 3553 89
imp 3554 89
imp 415 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
imp 3563 2819
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 3568 3415
imp 3569 89
imp 3570 89
imp 2803 3571
imp 3572 89
imp 3573 89
imp 3549 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
= 17 8
imp 3579 3580
imp 3548 3581
imp 3526 3582
all 3583
all 3584
all 3585
imp 207 3586
imp 3504 3587
imp 3300 3588
all 3589
all 3590
all 3591
= 59 506
imp 3593 89
all 3594
imp 3595 89
= 1 420
imp 2356 3597
imp 3596 3598
all 3599
imp 3600 89
imp 2783 3601
imp 3602 89
imp 3603 3526
imp 3603 89
imp 3605 2283
imp 3606 89
imp 3604 3607
imp 3608 89
imp 3603 3548
imp 3605 1621
imp 3611 89
imp 3610 3612
imp 3613 89
imp 3603 3579
imp 3605 206
imp 3616 89
imp 3615 3617
imp 3618 89
imp 3619 3580
imp 3614 3620
imp 3609 3621
all 3622
all 3623
all 3624
imp 207 3625
imp 3504 3626
all 3627
all 3628
all 3629
imp 1916 271
imp 922 3631
all 3632
all 3633
all 3634
imp 2137 206
imp 2167 2111
imp 3637 89
imp 3638 89
imp 2143 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 2142 3653
imp 3654 89
imp 3636 3655
imp 3656 89
* 304 5
* 1 183
= 3658 3659
imp 3657 3660
imp 2004 3661
all 3662
all 3663
all 3664
all 3665
imp 207 123
imp 2420 3667
all 3668
all 3669
= 48 5
imp 3671 89
all 3672
imp 3673 89
imp 3674 206
all 3675
imp 872 119
imp 2420 3677
all 3678
all 3679
imp 3254 469
all 3681
imp 206 1621
= 52 5
imp 3684 89
imp 604 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
= 842 51
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
imp 207 3695
imp 2380 3696
imp 3697 89
imp 3690 3698
imp 3699 89
imp 3700 89
imp 3683 3701
imp 3702 89
imp 3703 89
imp 2367 3704
imp 3705 89
imp 661 3706
imp 2380 3707
all 3708
all 3709
all 3710
imp 2642 1621
imp 2582 2316
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 2326 2590
imp 2552 3718
imp 3719 89
imp 3717 3720
imp 3721 89
imp 3722 89
imp 2284 3723
imp 3724 89
imp 3725 89
imp 3712 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 3731 262
imp 2436 3732
all 3733
all 3734
imp 2355 3735
all 3736
all 3737
imp 2406 2400
imp 2362 3739
all 3740
all 3741
all 3742
= 1 142
imp 2356 3744
imp 915 3745
all 3746
imp 3747 89
imp 2325 3748
imp 3749 89
imp 3750 3731
imp 3750 89
imp 3752 206
imp 3753 89
imp 3751 3754
imp 3755 89
imp 3756 262
imp 2436 3757
all 3758
all 3759
imp 2362 3760
all 3761
all 3762
+ 420 283
s 3764
+ 3765 1
= 3766 283
imp 3767 89
all 3768
imp 3769 89
imp 3770 2368
= 2638 3764
imp 3772 89
all 3773
imp 3774 89
+ 558 127
= 3776 3429
+ 1355 1326
= 184 3778
imp 3779 89
all 3780
imp 3781 89
imp 3782 691
all 3783
all 3784
+ 1363 1242
s 3786
* 3787 5
s 3788
= 695 3789
imp 3790 89
all 3791
imp 3792 89
* 1 3789
+ 3794 283
= 17 3795
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
imp 3793 3800
imp 3801 89
imp 3802 89
imp 3785 3803
imp 3804 89
imp 3805 89
imp 415 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
= 282 1638
imp 3815 89
all 3816
imp 3817 89
+ 1643 142
= 17 3819
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
imp 3818 3824
imp 3825 89
imp 3826 89
imp 1635 3827
imp 3828 89
imp 3829 89
imp 415 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
* 59 506
= 3839 17
imp 3840 89
imp 793 3841
imp 3842 89
imp 3843 89
imp 3838 3844
imp 3845 89
imp 3846 89
imp 3814 3847
imp 3848 89
imp 3849 89
imp 3777 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3775 3864
imp 3865 89
imp 3771 3866
imp 3867 89
+ 671 724
= 184 3869
imp 3870 89
all 3871
imp 3872 89
imp 3873 691
all 3874
all 3875
+ 558 506
s 3877
* 3878 5
s 3879
= 444 3880
imp 3881 89
all 3882
imp 3883 89
* 1 3880
+ 3885 127
= 17 3886
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
imp 3884 3891
imp 3892 89
imp 3893 89
imp 3876 3894
imp 3895 89
imp 3896 89
imp 415 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
* 896 5
= 3906 1
imp 3905 3907
imp 759 3908
imp 723 3909
imp 3868 3910
all 3911
all 3912
all 3913
all 3914
all 3915
all 3916
imp 2420 89
imp 2346 206
all 3919
imp 3918 3920
all 3921
all 3922
= 25 51
imp 3924 89
all 3925
imp 3926 89
imp 3927 3920
all 3928
all 3929
imp 1438 1621
= 64 51
imp 3932 89
imp 604 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 1438 89
imp 3939 2386
imp 2380 3940
imp 3941 89
imp 3938 3942
imp 3943 89
imp 3944 89
imp 3931 3945
imp 3946 89
imp 3947 89
imp 2367 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 3953 206
all 3954
all 3955
imp 2362 3953
imp 3957 2404
imp 3958 89
imp 3959 206
all 3960
all 3961
imp 2281 2283
imp 1621 2283
imp 2506 782
imp 3965 89
imp 3966 89
imp 415 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
= 64 17
imp 3976 89
imp 3975 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 3504 2332
imp 2325 3983
imp 3984 89
imp 3982 3985
imp 3986 89
imp 3987 89
imp 3964 3988
imp 3989 89
imp 3990 89
imp 3963 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3300 3996
imp 3300 89
imp 3998 1621
imp 3999 89
imp 3997 4000
imp 4001 89
imp 4002 89
imp 1535 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 4008 206
all 4009
all 4010
imp 793 4003
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
all 4019
all 4020
imp 2658 2371
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 2381 2590
imp 2552 4027
imp 4028 89
imp 4026 4029
imp 4030 89
imp 4031 89
imp 2644 4032
imp 4033 89
imp 4034 89
imp 2643 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 2582 2371
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 4045 4029
imp 4046 89
imp 4047 89
imp 2369 4048
imp 4049 89
imp 4050 89
imp 3712 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 4056 119
imp 4040 4057
all 4058
all 4059
all 4060
all 4061
imp 3975 2819
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
imp 2784 2332
imp 2325 4068
imp 4069 89
imp 4067 4070
imp 4071 89
imp 4072 89
imp 3388 4073
imp 4074 89
imp 4075 89
imp 3963 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 3300 4081
imp 4082 4000
imp 4083 89
imp 2314 2819
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4089 4070
imp 4090 89
imp 4091 89
imp 2803 4092
imp 4093 89
imp 4094 89
imp 2282 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 3300 4100
imp 3998 206
imp 4102 89
imp 4101 4103
imp 4104 89
imp 4105 119
imp 4084 4106
all 4107
all 4108
all 4109
all 4110
imp 731 2606
imp 4112 89
imp 4113 89
imp 415 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 2642 2368
imp 1621 2368
imp 2617 3977
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 3504 2590
imp 2552 4130
imp 4131 89
imp 4129 4132
imp 4133 89
imp 4134 89
imp 4124 4135
imp 4136 89
imp 4137 89
imp 4123 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 3750 4143
imp 3752 2283
imp 4145 89
imp 4144 4146
imp 4147 89
imp 4148 89
imp 4122 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 2658 3977
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 4132
imp 4160 89
imp 4161 89
imp 3964 4162
imp 4163 89
imp 4164 89
imp 2643 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 3750 4170
imp 3752 1621
imp 4172 89
imp 4171 4173
imp 4174 89
imp 4175 89
imp 4122 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 4181 119
imp 4154 4182
all 4183
all 4184
all 4185
all 4186
= 444 698
imp 4188 89
all 4189
imp 4190 89
+ 703 127
= 17 4192
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
imp 4191 4197
imp 4198 89
imp 4199 89
imp 694 4200
imp 4201 89
imp 4202 89
imp 415 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
= 1 283
imp 2356 4212
imp 3208 4213
all 4214
imp 4215 89
imp 2552 4216
imp 4217 89
imp 2740 1309
imp 1621 1309
imp 675 2758
all 4221
all 4222
imp 4223 4200
imp 4224 89
imp 4225 89
imp 415 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
imp 4234 3977
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 3504 2829
imp 2783 4240
imp 4241 89
imp 4239 4242
imp 4243 89
imp 4244 89
imp 4220 4245
imp 4246 89
imp 4247 89
imp 4219 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 4218 4253
imp 4218 89
imp 4255 2368
imp 4256 89
imp 4254 4257
imp 4258 89
imp 4259 89
imp 4211 4260
imp 4261 89
imp 4262 89
all 4263
imp 4264 89
= 184 1671
imp 4266 89
all 4267
imp 4268 89
imp 4269 691
all 4270
all 4271
s 696
* 4273 5
s 4274
= 444 4275
imp 4276 89
all 4277
imp 4278 89
* 1 4275
+ 4280 127
= 17 4281
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
imp 4279 4286
imp 4287 89
imp 4288 89
imp 4272 4289
imp 4290 89
imp 4291 89
imp 415 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 2772 3977
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4305 4242
imp 4306 89
imp 4307 89
imp 4124 4308
imp 4309 89
imp 4310 89
imp 2741 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 4218 4316
imp 4255 2283
imp 4318 89
imp 4317 4319
imp 4320 89
imp 4321 89
imp 4300 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
= 284 0
imp 4328 1621
= 64 501
imp 4330 89
imp 2582 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 4328 89
imp 4337 2590
imp 2552 4338
imp 4339 89
imp 4336 4340
imp 4341 89
imp 4342 89
imp 4329 4343
imp 4344 89
imp 4345 89
imp 3712 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 3750 4351
imp 4352 3754
imp 4353 89
= 5 25
imp 4354 4355
imp 4327 4356
imp 4265 4357
all 4358
all 4359
all 4360
all 4361
all 4362
imp 872 89
imp 2406 206
all 4365
imp 4364 4366
all 4367
all 4368
= 3101 0
imp 4370 1621
+ 3426 127
= 64 4372
imp 4373 89
imp 2582 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 4370 89
imp 4380 2590
imp 2552 4381
imp 4382 89
imp 4379 4383
imp 4384 89
imp 4385 89
imp 4371 4386
imp 4387 89
imp 4388 89
imp 3712 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
imp 3750 4394
imp 4395 3754
imp 4396 89
imp 4397 206
all 4398
imp 966 4399
imp 271 4400
all 4401
all 4402
all 4403
* 671 724
+ 4405 558
= 184 4406
imp 4407 89
all 4408
imp 4409 89
imp 4410 691
all 4411
all 4412
* 558 506
+ 4414 420
s 4415
* 4416 5
s 4417
= 444 4418
imp 4419 89
all 4420
imp 4421 89
* 1 4418
+ 4423 127
= 17 4424
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
imp 4422 4429
imp 4430 89
imp 4431 89
imp 4413 4432
imp 4433 89
imp 4434 89
imp 415 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 3362 3977
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 3504 3412
imp 3312 4449
imp 4450 89
imp 4448 4451
imp 4452 89
imp 4453 89
imp 4124 4454
imp 4455 89
imp 4456 89
imp 3331 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 3603 4462
imp 4463 3607
imp 4464 89
imp 4465 89
imp 4443 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
= 184 4405
imp 4472 89
all 4473
imp 4474 89
imp 4475 691
all 4476
all 4477
s 4414
* 4479 5
s 4480
= 444 4481
imp 4482 89
all 4483
imp 4484 89
* 1 4481
+ 4486 127
= 17 4487
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
imp 4485 4492
imp 4493 89
imp 4494 89
imp 4478 4495
imp 4496 89
imp 4497 89
imp 415 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
imp 3402 3977
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4511 4451
imp 4512 89
imp 4513 89
imp 3964 4514
imp 4515 89
imp 4516 89
imp 3387 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 3603 4522
imp 4523 3612
imp 4524 89
imp 4525 89
imp 4506 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 4531 119
imp 4471 4532
all 4533
all 4534
imp 966 4535
all 4536
all 4537
all 4538
imp 632 2568
all 4540
all 4541
imp 4542 650
imp 4543 89
imp 4544 89
imp 415 4545
imp 4546 89
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
all 4551
imp 4552 89
= 150 0
imp 2740 4554
* 1 142
= 4556 0
imp 4557 4554
+ 724 506
= 184 4559
imp 4560 89
all 4561
imp 4562 89
imp 4563 2758
all 4564
all 4565
+ 506 283
s 4567
* 4568 5
s 4569
= 444 4570
imp 4571 89
all 4572
imp 4573 89
* 1 4570
+ 4575 127
= 17 4576
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
imp 4574 4581
imp 4582 89
imp 4583 89
imp 4566 4584
imp 4585 89
imp 4586 89
imp 415 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
= 605 2203
imp 4596 89
imp 4595 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 4557 89
imp 4603 2790
imp 2783 4604
imp 4605 89
imp 4602 4606
imp 4607 89
imp 4608 89
imp 4558 4609
imp 4610 89
imp 4611 89
imp 4555 4612
imp 4613 89
imp 4553 4614
imp 2801 4615
imp 2784 4616
imp 2783 4617
all 4618
all 4619
all 4620
all 4621
all 4622
all 4623
= 695 768
imp 4625 89
all 4626
imp 4627 89
+ 773 283
= 17 4629
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
imp 4628 4634
imp 4635 89
imp 4636 89
imp 2647 4637
imp 4638 89
imp 4639 89
imp 415 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
= 2247 0
imp 4649 2283
* 142 420
= 64 4651
imp 4652 89
imp 3402 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4649 89
imp 4659 3412
imp 3312 4660
imp 4661 89
imp 4658 4662
imp 4663 89
imp 4664 89
imp 4650 4665
imp 4666 89
imp 4667 89
imp 3387 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
imp 3324 1621
imp 3563 3529
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 4679 3537
imp 4680 89
imp 4681 89
imp 4674 4682
imp 4683 89
imp 4684 89
imp 3549 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
+ 1 127
= 5 4691
imp 4690 4692
imp 4673 4693
imp 4648 4694
all 4695
all 4696
all 4697
imp 3504 4698
imp 2380 4699
all 4700
all 4701
all 4702
= 184 51
imp 4704 89
all 4705
imp 4706 89
imp 4707 2218
all 4708
all 4709
* 399 5
s 4711
= 444 4712
imp 4713 89
all 4714
imp 4715 89
* 1 4712
+ 4717 127
= 17 4718
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
imp 4716 4723
imp 4724 89
imp 4725 89
imp 4710 4726
imp 4727 89
imp 4728 89
imp 415 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
all 4737
= 3100 0
imp 4739 2283
= 64 3426
imp 4741 89
imp 2658 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 4739 89
imp 4748 2590
imp 2552 4749
imp 4750 89
imp 4747 4751
imp 4752 89
imp 4753 89
imp 4740 4754
imp 4755 89
imp 4756 89
imp 2643 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
+ 1 51
= 5 4763
imp 4056 4764
imp 4762 4765
all 4766
all 4767
imp 207 4768
imp 2355 4769
all 4770
all 4771
* 671 1250
= 184 4773
imp 4774 89
all 4775
imp 4776 89
imp 4777 691
all 4778
all 4779
* 558 732
s 4781
* 4782 5
s 4783
= 444 4784
imp 4785 89
all 4786
imp 4787 89
* 1 4784
+ 4789 127
= 17 4790
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
imp 4788 4795
imp 4796 89
imp 4797 89
imp 4780 4798
imp 4799 89
imp 4800 89
imp 415 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 3330 1309
imp 675 3348
all 4811
all 4812
imp 4813 4200
imp 4814 89
imp 4815 89
imp 415 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 4824 3977
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4829 4451
imp 4830 89
imp 4831 89
imp 4220 4832
imp 4833 89
imp 4834 89
imp 4810 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 3603 4840
imp 3605 2368
imp 4842 89
imp 4841 4843
imp 4844 89
imp 4845 89
imp 4809 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 4506 4466
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
= 281 0
imp 4857 1621
= 64 284
imp 4859 89
imp 2817 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
imp 4857 89
imp 4866 2829
imp 2783 4867
imp 4868 89
imp 4865 4869
imp 4870 89
imp 4871 89
imp 4858 4872
imp 4873 89
imp 4874 89
imp 2802 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
imp 4218 4880
imp 4255 206
imp 4882 89
imp 4881 4883
imp 4884 89
+ 8 51
= 17 4886
imp 4885 4887
imp 4856 4888
imp 4851 4889
all 4890
all 4891
all 4892
imp 2362 4893
all 4894
all 4895
= 400 5
imp 4897 89
all 4898
imp 4899 89
= 1 5
imp 2356 4901
imp 872 4902
all 4903
imp 4904 89
imp 4900 4905
imp 4906 89
* 724 558
= 184 4908
imp 4909 89
all 4910
imp 4911 89
imp 4912 691
all 4913
all 4914
* 506 420
s 4916
* 4917 5
s 4918
= 444 4919
imp 4920 89
all 4921
imp 4922 89
* 1 4919
+ 4924 127
= 17 4925
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
imp 4923 4930
imp 4931 89
imp 4932 89
imp 4915 4933
imp 4934 89
imp 4935 89
imp 415 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 4944 4322
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
imp 2740 2283
imp 763 2758
all 4951
all 4952
imp 4953 782
imp 4954 89
imp 4955 89
imp 415 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4964 3977
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4969 4242
imp 4970 89
imp 4971 89
imp 3964 4972
imp 4973 89
imp 4974 89
imp 4950 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 4218 4980
imp 4255 1621
imp 4982 89
imp 4981 4983
imp 4984 89
imp 4985 89
imp 793 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
= 5 42
imp 4991 4992
imp 4949 4993
all 4994
all 4995
all 4996
imp 4907 4997
all 4998
imp 2283 206
+ 163 1
= 5001 17
imp 5002 89
imp 3068 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
imp 1021 5008
imp 5009 89
imp 5000 5010
imp 5011 89
imp 4122 4466
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 793 4526
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 5022 4992
imp 5017 5023
all 5024
all 5025
imp 5012 5026
imp 3300 5027
all 5028
all 5029
all 5030
all 2877
imp 5032 89
imp 3090 5033
all 5034
all 5035
all 5036
s 148
+ 5038 1
= 5039 150
imp 5040 89
all 5041
imp 5042 89
imp 123 5043
imp 1925 5044
all 5045
all 5046
all 5047
all 5048
* 17 6
= 444 5050
imp 5051 89
all 5052
imp 5053 89
imp 3090 5054
imp 620 5055
all 5056
all 5057
all 5058
= 5001 142
imp 5060 89
all 5061
imp 5062 89
imp 219 5063
imp 5063 219
imp 5065 89
imp 5064 5066
imp 5067 89
imp 3080 5068
imp 1021 5069
all 5070
all 5071
all 5072
all 5073
= 162 127
imp 5075 89
all 5076
imp 5077 89
* 142 183
= 444 5079
imp 5080 89
all 5081
imp 5082 89
imp 2368 206
= 3110 127
imp 5085 89
imp 3109 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 907 5091
imp 5092 89
imp 5084 5093
imp 5094 89
imp 5095 4901
imp 5083 5096
imp 5078 5097
imp 907 5098
all 5099
all 5100
all 5101
all 5102
* 127 6
= 183 5104
imp 5105 5096
imp 907 5106
all 5107
all 5108
all 5109
all 5110
= 184 732
imp 5112 89
all 5113
imp 5114 89
imp 5115 574
all 5116
all 5117
* 1803 5
s 5119
= 444 5120
imp 5121 89
all 5122
imp 5123 89
* 1 5120
+ 5125 127
= 17 5126
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
imp 5124 5131
imp 5132 89
imp 5133 89
imp 5118 5134
imp 5135 89
imp 5136 89
imp 415 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
* 5 127
= 1 5146
imp 5145 5147
imp 2436 5148
all 5149
all 5150
all 5151
all 5152
s 163
+ 5154 1
= 5155 69
imp 5156 89
all 5157
imp 5158 89
imp 5159 1891
all 5160
all 5161
all 5162
= 267 506
imp 5164 89
all 5165
imp 5166 89
= 420 0
imp 5168 2283
= 7 558
imp 5170 89
all 5171
imp 5172 89
* 506 127
+ 5174 1
= 5175 283
imp 5176 89
imp 5173 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5167 5182
imp 5183 89
imp 5169 5184
imp 5185 89
imp 5168 1621
* 506 17
+ 5188 1
= 5189 142
imp 5190 89
imp 5173 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 5167 5196
imp 5197 89
imp 5187 5198
imp 5199 89
imp 5168 206
* 506 5
+ 5202 1
= 5203 420
imp 5204 89
imp 5173 5205
imp 5206 89
imp 5207 89
all 5208
imp 5209 89
imp 5167 5210
imp 5211 89
imp 5201 5212
imp 5213 89
* 420 208
= 284 5215
= 1 18
imp 5216 5217
imp 5214 5218
imp 5200 5219
imp 5186 5220
imp 670 5221
imp 5167 5222
all 5223
all 5224
all 5225
all 5226
all 5227
all 5228
all 5229
* 5 1326
s 5231
+ 5232 1
= 5233 426
imp 5234 89
all 5235
imp 5236 89
+ 431 5231
= 142 5238
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
imp 5237 5243
imp 5244 89
imp 350 5245
imp 1667 5246
all 5247
all 5248
+ 1250 1
= 5250 1673
imp 5251 89
all 5252
imp 5253 89
+ 1678 724
= 17 5255
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
imp 5254 5260
imp 5261 89
imp 5262 89
imp 5249 5263
imp 5264 89
imp 5265 89
imp 415 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
= 284 420
= 444 1252
imp 5276 89
all 5277
imp 5278 89
+ 1257 127
= 17 5280
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
imp 5279 5285
imp 5286 89
imp 5287 89
imp 1249 5288
imp 5289 89
imp 5290 89
imp 415 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
= 400 671
imp 5300 89
all 5301
imp 5302 89
= 59 1242
imp 5304 89
all 5305
imp 5306 89
= 1 671
imp 2356 5308
imp 5307 5309
all 5310
imp 5311 89
imp 5303 5312
imp 5313 89
+ 1242 1
= 5315 51
imp 5316 89
all 5317
imp 5318 89
imp 5319 1309
v n16
* 5 5321
s 5322
+ 5323 1
= 5324 426
imp 5325 89
all 5326
imp 5327 89
+ 431 5322
= 142 5329
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
imp 5328 5334
imp 5335 89
imp 350 5336
imp 675 5337
all 5338
all 5339
imp 5340 4200
imp 5341 89
imp 5342 89
imp 415 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 5351 3977
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
= 400 1242
imp 5357 89
all 5358
imp 5359 89
* 1242 1
= 5361 5
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
imp 3504 5366
imp 5360 5367
imp 5368 89
imp 5356 5369
imp 5370 89
imp 5371 89
imp 4220 5372
imp 5373 89
imp 5374 89
imp 5320 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
imp 5314 5380
imp 5314 89
imp 5382 2368
imp 5383 89
imp 5381 5384
imp 5385 89
imp 5386 89
imp 5299 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
imp 5319 2368
imp 728 5337
all 5394
all 5395
imp 5396 2606
imp 5397 89
imp 5398 89
imp 415 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 5407 3977
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
imp 5412 5369
imp 5413 89
imp 5414 89
imp 4124 5415
imp 5416 89
imp 5417 89
imp 5393 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
imp 5314 5423
imp 5382 2283
imp 5425 89
imp 5424 5426
imp 5427 89
imp 5428 89
imp 4211 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
imp 5319 2283
imp 763 5337
all 5436
all 5437
imp 5438 782
imp 5439 89
imp 5440 89
imp 415 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 5449 3977
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 5454 5369
imp 5455 89
imp 5456 89
imp 3964 5457
imp 5458 89
imp 5459 89
imp 5435 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5314 5465
imp 5382 1621
imp 5467 89
imp 5466 5468
imp 5469 89
imp 5470 89
imp 4122 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 5476 3580
imp 5434 5477
imp 5392 5478
imp 670 5479
imp 5275 5480
imp 5274 5481
all 5482
all 5483
all 5484
all 5485
all 5486
all 5487
all 5488
all 5489
imp 4907 5490
all 5491
imp 2506 4637
imp 5493 89
imp 5494 89
imp 415 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
= 6 17
+ 558 1
= 5505 51
imp 5506 89
all 5507
imp 5508 89
imp 5509 1621
imp 557 5246
all 5511
all 5512
imp 5513 593
imp 5514 89
imp 5515 89
imp 415 5516
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 5524 2316
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
= 400 558
imp 5530 89
all 5531
imp 5532 89
* 558 1
= 5534 5
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
imp 2326 5539
imp 5533 5540
imp 5541 89
imp 5529 5542
imp 5543 89
imp 5544 89
imp 2284 5545
imp 5546 89
imp 5547 89
imp 5510 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 3323 5553
imp 3323 89
imp 5555 206
imp 5556 89
imp 5554 5557
imp 5558 89
imp 5559 206
imp 2004 5560
all 5561
all 5562
imp 219 5563
imp 5504 5564
imp 5503 5565
imp 4218 5566
all 5567
all 5568
all 5569
all 5570
all 5571
imp 604 123
all 5573
+ 501 1
= 5575 698
imp 5576 89
all 5577
imp 5578 89
+ 703 420
= 17 5580
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
imp 5579 5585
imp 5586 89
imp 5587 89
imp 4223 5588
imp 5589 89
imp 5590 89
imp 415 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 1737 2283
= 2638 142
imp 5601 89
all 5602
imp 5603 89
= 3776 506
* 59 420
= 5606 17
imp 5607 89
imp 793 5608
imp 5609 89
imp 5610 89
imp 3838 5611
imp 5612 89
imp 5613 89
imp 1956 5614
imp 5615 89
imp 5616 89
imp 5605 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
imp 5604 5631
imp 5632 89
imp 5600 5633
imp 5634 89
imp 5509 2283
imp 763 5246
all 5637
all 5638
imp 5639 782
imp 5640 89
imp 5641 89
imp 415 5642
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
imp 5647 89
all 5648
imp 5649 89
imp 5650 2371
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
imp 2381 5539
imp 5533 5656
imp 5657 89
imp 5655 5658
imp 5659 89
imp 5660 89
imp 2644 5661
imp 5662 89
imp 5663 89
imp 5636 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 3323 5669
imp 5555 1621
imp 5671 89
imp 5670 5672
imp 5673 89
imp 5524 3529
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
imp 3325 5539
imp 5533 5680
imp 5681 89
imp 5679 5682
imp 5683 89
imp 5684 89
imp 4674 5685
imp 5686 89
imp 5687 89
imp 5510 5688
imp 5689 89
imp 5690 89
all 5691
imp 5692 89
imp 3323 5693
imp 5694 5557
imp 5695 89
= 8 283
imp 5696 5697
imp 5674 5698
imp 5635 5699
imp 5599 5700
all 5701
all 5702
all 5703
all 5704
imp 207 5705
imp 5574 5706
imp 3300 5707
all 5708
all 5709
all 5710
= 128 669
imp 5712 89
all 5713
imp 5714 89
imp 5715 247
+ 669 1
= 5717 127
imp 5718 89
all 5719
imp 5720 89
imp 5721 206
imp 5722 89
imp 5716 5723
imp 5724 89
imp 5725 2889
+ 283 17
= 25 5727
imp 5728 89
all 5729
imp 5730 89
+ 142 5
= 8 5732
imp 5731 5733
+ 5727 1
= 5735 17
imp 5736 89
all 5737
imp 5738 89
imp 5739 206
imp 5740 89
imp 5734 5741
imp 5742 89
imp 5743 3744
all 5744
hyp
spec 265 17 5746
spec 5745 5 5747
spec 5726 1 5748
= 18 1
imp 136 5750
imp 868 1621
imp 5752 89
imp 5751 5753
imp 5754 89
= 1 246
= 59 724
imp 5757 89
all 5758
imp 5759 89
= 1 558
imp 2356 5761
imp 5760 5762
all 5763
imp 5764 89
imp 5533 5765
imp 5766 89
+ 724 1
= 5768 51
imp 5769 89
all 5770
imp 5771 89
imp 5772 2283
* 5 1355
s 5774
+ 5775 1
= 5776 426
imp 5777 89
all 5778
imp 5779 89
+ 431 5774
= 142 5781
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
imp 5780 5786
imp 5787 89
imp 350 5788
imp 763 5789
all 5790
all 5791
imp 5792 782
imp 5793 89
imp 5794 89
imp 415 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
= 64 506
imp 5804 89
imp 5803 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
= 400 724
imp 5811 89
all 5812
imp 5813 89
imp 5168 89
* 724 1
= 5816 5
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
imp 5815 5821
imp 5814 5822
imp 5823 89
imp 5810 5824
imp 5825 89
imp 5826 89
imp 5169 5827
imp 5828 89
imp 5829 89
imp 5773 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 5767 5835
imp 5767 89
imp 5837 1621
imp 5838 89
imp 5836 5839
imp 5840 89
imp 5772 2368
imp 728 5789
all 5843
all 5844
imp 5845 2606
imp 5846 89
imp 5847 89
imp 415 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
imp 5856 2819
imp 5857 89
imp 5858 89
all 5859
imp 5860 89
imp 2784 5821
imp 5814 5862
imp 5863 89
imp 5861 5864
imp 5865 89
imp 5866 89
imp 2742 5867
imp 5868 89
imp 5869 89
imp 5842 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
imp 5767 5875
imp 5837 2283
imp 5877 89
imp 5876 5878
imp 5879 89
= 695 420
imp 5881 89
all 5882
imp 5883 89
imp 5884 2368
= 1311 283
imp 5886 89
all 5887
imp 5888 89
= 1316 558
imp 1391 3844
imp 5891 89
imp 5892 89
imp 1663 5893
imp 5894 89
imp 5895 89
imp 5890 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
imp 5907 89
all 5908
imp 5909 89
imp 5889 5910
imp 5911 89
imp 5885 5912
imp 5913 89
imp 1246 3348
all 5915
all 5916
= 1304 1252
imp 5918 89
all 5919
imp 5920 89
+ 1257 506
= 17 5922
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
imp 5921 5927
imp 5928 89
imp 5929 89
imp 5917 5930
imp 5931 89
imp 5932 89
imp 415 5933
imp 5934 89
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
+ 696 1
= 5942 1673
imp 5943 89
all 5944
imp 5945 89
+ 1678 558
= 17 5947
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
imp 5946 5952
imp 5953 89
imp 5954 89
imp 5249 5955
imp 5956 89
imp 5957 89
imp 415 5958
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
all 5964
imp 5965 89
= 5575 506
imp 5967 89
all 5968
imp 5969 89
imp 5970 1309
= 3326 420
imp 5972 89
all 5973
imp 5974 89
+ 671 127
= 5976 724
= 695 1366
imp 5978 89
all 5979
imp 5980 89
+ 1371 283
= 17 5982
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 5981 5987
imp 5988 89
imp 5989 89
imp 1362 5990
imp 5991 89
imp 5992 89
imp 415 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
= 282 1329
imp 6002 89
all 6003
imp 6004 89
+ 1334 142
= 17 6006
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
imp 6005 6011
imp 6012 89
imp 6013 89
imp 1325 6014
imp 6015 89
imp 6016 89
imp 415 6017
imp 6018 89
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
all 6023
imp 6024 89
imp 6025 1397
imp 6026 89
imp 6027 89
imp 6001 6028
imp 6029 89
imp 6030 89
imp 5977 6031
imp 6032 89
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
all 6043
imp 6044 89
imp 5975 6045
imp 6046 89
imp 5971 6047
imp 6048 89
= 59 671
imp 6050 89
all 6051
imp 6052 89
= 1 724
imp 2356 6054
imp 6053 6055
all 6056
imp 6057 89
imp 5814 6058
imp 6059 89
+ 671 1
= 6061 51
imp 6062 89
all 6063
imp 6064 89
imp 6065 1309
imp 3324 1309
* 5 1318
s 6068
+ 6069 1
= 6070 426
imp 6071 89
all 6072
imp 6073 89
+ 431 6068
= 142 6075
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
imp 6074 6080
imp 6081 89
imp 350 6082
imp 675 6083
all 6084
all 6085
imp 6086 4200
imp 6087 89
imp 6088 89
imp 415 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
imp 6097 3529
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
* 671 1
= 6103 5
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
imp 3325 6108
imp 5303 6109
imp 6110 89
imp 6102 6111
imp 6112 89
imp 6113 89
imp 6067 6114
imp 6115 89
imp 6116 89
imp 6066 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
imp 6060 6122
imp 6060 89
imp 6124 2368
imp 6125 89
imp 6123 6126
imp 6127 89
imp 6065 1621
= 506 0
imp 6130 1621
imp 557 6083
all 6132
all 6133
imp 6134 593
imp 6135 89
imp 6136 89
imp 415 6137
imp 6138 89
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
all 6143
imp 6144 89
= 64 558
imp 6146 89
imp 6145 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6130 89
imp 6153 6108
imp 5303 6154
imp 6155 89
imp 6152 6156
imp 6157 89
imp 6158 89
imp 6131 6159
imp 6160 89
imp 6161 89
imp 6129 6162
imp 6163 89
imp 6164 89
all 6165
imp 6166 89
imp 6060 6167
imp 6124 206
imp 6169 89
imp 6168 6170
imp 6171 89
= 128 506
imp 6172 6173
imp 6128 6174
imp 6049 6175
imp 5966 6176
imp 1632 5789
all 6178
all 6179
= 5250 1638
imp 6181 89
all 6182
imp 6183 89
+ 1643 724
= 17 6185
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
imp 6184 6190
imp 6191 89
imp 6192 89
imp 6180 6193
imp 6194 89
imp 6195 89
imp 415 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
= 1304 558
imp 6205 89
all 6206
imp 6207 89
imp 6208 3324
= 5505 506
imp 6210 89
all 6211
imp 6212 89
+ 1242 127
= 6214 671
= 184 5321
imp 6216 89
all 6217
imp 6218 89
imp 6219 691
all 6220
all 6221
s 1355
* 6223 5
s 6224
= 282 6225
imp 6226 89
all 6227
imp 6228 89
* 1 6225
+ 6230 142
= 17 6231
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
imp 6229 6236
imp 6237 89
imp 6238 89
imp 6222 6239
imp 6240 89
imp 6241 89
imp 415 6242
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
* 59 724
= 6251 17
imp 6252 89
imp 793 6253
imp 6254 89
imp 6255 89
imp 6250 6256
imp 6257 89
imp 6258 89
imp 1354 6259
imp 6260 89
imp 6261 89
imp 6215 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
imp 6213 6276
imp 6277 89
imp 6209 6278
imp 6279 89
imp 5449 5805
imp 6281 89
imp 6282 89
all 6283
imp 6284 89
imp 5815 5366
imp 5360 6286
imp 6287 89
imp 6285 6288
imp 6289 89
imp 6290 89
imp 5169 6291
imp 6292 89
imp 6293 89
imp 5435 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 5314 6299
imp 6300 5468
imp 6301 89
imp 5319 1621
= 558 0
imp 6304 1621
imp 557 5337
all 6306
all 6307
imp 6308 593
imp 6309 89
imp 6310 89
imp 415 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
= 64 724
imp 6320 89
imp 6319 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
imp 6304 89
imp 6327 5366
imp 5360 6328
imp 6329 89
imp 6326 6330
imp 6331 89
imp 6332 89
imp 6305 6333
imp 6334 89
imp 6335 89
imp 6303 6336
imp 6337 89
imp 6338 89
all 6339
imp 6340 89
imp 5314 6341
imp 5382 206
imp 6343 89
imp 6342 6344
imp 6345 89
= 8 558
imp 6346 6347
imp 6302 6348
imp 6280 6349
imp 6204 6350
all 6351
imp 1359 6083
all 6353
all 6354
+ 1671 1
= 6356 1366
imp 6357 89
all 6358
imp 6359 89
+ 1371 671
= 17 6361
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
imp 6360 6366
imp 6367 89
imp 6368 89
imp 6355 6369
imp 6370 89
imp 6371 89
imp 415 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
= 5942 724
imp 6381 89
all 6382
imp 6383 89
imp 6384 2283
= 5768 558
imp 6386 89
all 6387
imp 6388 89
+ 1363 127
= 6390 1242
= 695 6225
imp 6392 89
all 6393
imp 6394 89
+ 6230 283
= 17 6396
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
imp 6395 6401
imp 6402 89
imp 6403 89
imp 6222 6404
imp 6405 89
imp 6406 89
imp 415 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
v n17
= 184 6416
imp 6417 89
all 6418
imp 6419 89
imp 6420 691
all 6421
all 6422
s 1318
* 6424 5
s 6425
= 282 6426
imp 6427 89
all 6428
imp 6429 89
* 1 6426
+ 6431 142
= 17 6432
imp 6433 89
all 6434
imp 6435 89
imp 6436 89
imp 6430 6437
imp 6438 89
imp 6439 89
imp 6423 6440
imp 6441 89
imp 6442 89
imp 415 6443
imp 6444 89
imp 6445 89
all 6446
imp 6447 89
imp 6448 89
all 6449
imp 6450 89
imp 6451 5611
imp 6452 89
imp 6453 89
imp 6415 6454
imp 6455 89
imp 6456 89
imp 6391 6457
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 6389 6471
imp 6472 89
imp 6385 6473
imp 6474 89
= 59 1363
imp 6476 89
all 6477
imp 6478 89
= 1 1242
imp 2356 6480
imp 6479 6481
all 6482
imp 6483 89
imp 5360 6484
imp 6485 89
+ 1363 1
= 6487 51
imp 6488 89
all 6489
imp 6490 89
imp 6491 2283
* 5 6416
s 6493
+ 6494 1
= 6495 426
imp 6496 89
all 6497
imp 6498 89
+ 431 6493
= 142 6500
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
imp 6499 6505
imp 6506 89
imp 350 6507
imp 763 6508
all 6509
all 6510
imp 6511 782
imp 6512 89
imp 6513 89
imp 415 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
imp 6519 89
all 6520
imp 6521 89
imp 6522 2371
imp 6523 89
imp 6524 89
all 6525
imp 6526 89
= 400 1363
imp 6528 89
all 6529
imp 6530 89
* 1363 1
= 6532 5
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
imp 2381 6537
imp 6531 6538
imp 6539 89
imp 6527 6540
imp 6541 89
imp 6542 89
imp 2644 6543
imp 6544 89
imp 6545 89
imp 6492 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
imp 6486 6551
imp 6486 89
imp 6553 1621
imp 6554 89
imp 6552 6555
imp 6556 89
imp 6491 1621
= 724 0
imp 6559 1621
imp 557 6508
all 6561
all 6562
imp 6563 593
imp 6564 89
imp 6565 89
imp 415 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
all 6572
imp 6573 89
= 64 671
imp 6575 89
imp 6574 6576
imp 6577 89
imp 6578 89
all 6579
imp 6580 89
imp 6559 89
imp 6582 6537
imp 6531 6583
imp 6584 89
imp 6581 6585
imp 6586 89
imp 6587 89
imp 6560 6588
imp 6589 89
imp 6590 89
imp 6558 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
imp 6486 6596
imp 6553 206
imp 6598 89
imp 6597 6599
imp 6600 89
= 8 724
imp 6601 6602
imp 6557 6603
imp 6475 6604
imp 6380 6605
all 6606
all 6607
imp 1322 5337
all 6609
all 6610
= 5575 1329
imp 6612 89
all 6613
imp 6614 89
+ 1334 420
= 17 6616
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
imp 6615 6621
imp 6622 89
imp 6623 89
imp 6611 6624
imp 6625 89
imp 6626 89
imp 415 6627
imp 6628 89
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
= 282 671
imp 6636 89
all 6637
imp 6638 89
imp 6639 2283
= 6061 142
imp 6641 89
all 6642
imp 6643 89
+ 1326 127
= 6645 506
v n18
= 184 6647
imp 6648 89
all 6649
imp 6650 89
imp 6651 691
all 6652
all 6653
s 5321
* 6655 5
s 6656
= 282 6657
imp 6658 89
all 6659
imp 6660 89
* 1 6657
+ 6662 142
= 17 6663
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
imp 6661 6668
imp 6669 89
imp 6670 89
imp 6654 6671
imp 6672 89
imp 6673 89
imp 415 6674
imp 6675 89
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
all 6680
imp 6681 89
imp 6682 5611
imp 6683 89
imp 6684 89
imp 1956 6685
imp 6686 89
imp 6687 89
imp 6646 6688
imp 6689 89
imp 6690 89
all 6691
imp 6692 89
imp 6693 89
all 6694
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
imp 6699 89
all 6700
imp 6701 89
imp 6644 6702
imp 6703 89
imp 6640 6704
imp 6705 89
= 59 1326
imp 6707 89
all 6708
imp 6709 89
= 1 1363
imp 2356 6711
imp 6710 6712
all 6713
imp 6714 89
imp 6531 6715
imp 6716 89
+ 1326 1
= 6718 51
imp 6719 89
all 6720
imp 6721 89
imp 6722 2283
* 5 6647
s 6724
+ 6725 1
= 6726 426
imp 6727 89
all 6728
imp 6729 89
+ 431 6724
= 142 6731
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
imp 6730 6736
imp 6737 89
imp 350 6738
imp 763 6739
all 6740
all 6741
imp 6742 782
imp 6743 89
imp 6744 89
imp 415 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
all 6751
imp 6752 89
imp 6753 2371
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
= 400 1326
imp 6759 89
all 6760
imp 6761 89
* 1326 1
= 6763 5
imp 6764 89
all 6765
imp 6766 89
imp 6767 89
imp 2381 6768
imp 6762 6769
imp 6770 89
imp 6758 6771
imp 6772 89
imp 6773 89
imp 2644 6774
imp 6775 89
imp 6776 89
imp 6723 6777
imp 6778 89
imp 6779 89
all 6780
imp 6781 89
imp 6717 6782
imp 6717 89
imp 6784 1621
imp 6785 89
imp 6783 6786
imp 6787 89
imp 6722 1621
= 671 0
imp 6790 1621
imp 557 6739
all 6792
all 6793
imp 6794 593
imp 6795 89
imp 6796 89
imp 415 6797
imp 6798 89
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
all 6803
imp 6804 89
= 64 1242
imp 6806 89
imp 6805 6807
imp 6808 89
imp 6809 89
all 6810
imp 6811 89
imp 6790 89
imp 6813 6768
imp 6762 6814
imp 6815 89
imp 6812 6816
imp 6817 89
imp 6818 89
imp 6791 6819
imp 6820 89
imp 6821 89
imp 6789 6822
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
imp 6717 6827
imp 6784 206
imp 6829 89
imp 6828 6830
imp 6831 89
= 8 671
imp 6832 6833
imp 6788 6834
imp 6706 6835
imp 6635 6836
all 6837
all 6838
all 6839
= 444 1673
imp 6841 89
all 6842
imp 6843 89
+ 1678 127
= 17 6845
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
imp 6844 6850
imp 6851 89
imp 6852 89
imp 5249 6853
imp 6854 89
imp 6855 89
imp 415 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
= 3326 5
imp 6865 89
all 6866
imp 6867 89
imp 6864 6868
all 6869
= 444 1638
imp 6871 89
all 6872
imp 6873 89
+ 1643 127
= 17 6875
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
imp 6874 6880
imp 6881 89
imp 6882 89
imp 6180 6883
imp 6884 89
imp 6885 89
imp 415 6886
imp 6887 89
imp 6888 89
all 6889
imp 6890 89
imp 6891 89
all 6892
imp 6893 89
imp 6894 123
all 6895
imp 6219 6508
all 6897
all 6898
= 5575 6225
imp 6900 89
all 6901
imp 6902 89
+ 6230 420
= 17 6904
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
imp 6903 6909
imp 6910 89
imp 6911 89
imp 6899 6912
imp 6913 89
imp 6914 89
imp 415 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
= 59 1355
imp 6924 89
all 6925
imp 6926 89
= 1 1326
imp 2356 6928
imp 6927 6929
all 6930
imp 6931 89
imp 6762 6932
imp 6933 89
+ 1355 1
= 6935 51
imp 6936 89
all 6937
imp 6938 89
imp 6939 2283
v n19
* 5 6941
s 6942
+ 6943 1
= 6944 426
imp 6945 89
all 6946
imp 6947 89
+ 431 6942
= 142 6949
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
imp 6948 6954
imp 6955 89
imp 350 6956
imp 763 6957
all 6958
all 6959
imp 6960 782
imp 6961 89
imp 6962 89
imp 415 6963
imp 6964 89
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
all 6969
imp 6970 89
imp 6971 2371
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
= 400 1355
imp 6977 89
all 6978
imp 6979 89
* 1355 1
= 6981 5
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
imp 2381 6986
imp 6980 6987
imp 6988 89
imp 6976 6989
imp 6990 89
imp 6991 89
imp 2644 6992
imp 6993 89
imp 6994 89
imp 6940 6995
imp 6996 89
imp 6997 89
all 6998
imp 6999 89
imp 6934 7000
imp 6934 89
imp 7002 1621
imp 7003 89
imp 7001 7004
imp 7005 89
imp 6939 1621
imp 557 6957
all 7008
all 7009
imp 7010 593
imp 7011 89
imp 7012 89
imp 415 7013
imp 7014 89
imp 7015 89
all 7016
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
imp 7021 3529
imp 7022 89
imp 7023 89
all 7024
imp 7025 89
imp 3325 6986
imp 6980 7027
imp 7028 89
imp 7026 7029
imp 7030 89
imp 7031 89
imp 4674 7032
imp 7033 89
imp 7034 89
imp 7007 7035
imp 7036 89
imp 7037 89
all 7038
imp 7039 89
imp 6934 7040
imp 7002 206
imp 7042 89
imp 7041 7043
imp 7044 89
= 8 1242
imp 7045 7046
imp 7006 7047
imp 5635 7048
imp 6923 7049
all 7050
all 7051
all 7052
all 7053
imp 207 7054
imp 6896 7055
imp 6060 7056
imp 6145 123
all 7058
imp 675 6739
all 7060
all 7061
imp 7062 5588
imp 7063 89
imp 7064 89
imp 415 7065
imp 7066 89
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
all 7071
imp 7072 89
= 59 1318
imp 7074 89
all 7075
imp 7076 89
= 1 1355
imp 2356 7078
imp 7077 7079
all 7080
imp 7081 89
imp 6980 7082
imp 7083 89
+ 1318 1
= 7085 51
imp 7086 89
all 7087
imp 7088 89
imp 7089 2283
v n20
* 5 7091
s 7092
+ 7093 1
= 7094 426
imp 7095 89
all 7096
imp 7097 89
+ 431 7092
= 142 7099
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
imp 7098 7104
imp 7105 89
imp 350 7106
imp 763 7107
all 7108
all 7109
imp 7110 782
imp 7111 89
imp 7112 89
imp 415 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
all 7119
imp 7120 89
imp 7121 2371
imp 7122 89
imp 7123 89
all 7124
imp 7125 89
= 400 1318
imp 7127 89
all 7128
imp 7129 89
* 1318 1
= 7131 5
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
imp 2381 7136
imp 7130 7137
imp 7138 89
imp 7126 7139
imp 7140 89
imp 7141 89
imp 2644 7142
imp 7143 89
imp 7144 89
imp 7090 7145
imp 7146 89
imp 7147 89
all 7148
imp 7149 89
imp 7084 7150
imp 7084 89
imp 7152 1621
imp 7153 89
imp 7151 7154
imp 7155 89
imp 7089 1621
imp 557 7107
all 7158
all 7159
imp 7160 593
imp 7161 89
imp 7162 89
imp 415 7163
imp 7164 89
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
all 7169
imp 7170 89
imp 7171 3529
imp 7172 89
imp 7173 89
all 7174
imp 7175 89
imp 3325 7136
imp 7130 7177
imp 7178 89
imp 7176 7179
imp 7180 89
imp 7181 89
imp 4674 7182
imp 7183 89
imp 7184 89
imp 7157 7185
imp 7186 89
imp 7187 89
all 7188
imp 7189 89
imp 7084 7190
imp 7152 206
imp 7192 89
imp 7191 7193
imp 7194 89
imp 7195 5697
imp 7156 7196
imp 5635 7197
imp 7073 7198
all 7199
all 7200
all 7201
all 7202
imp 207 7203
imp 7059 7204
imp 5314 7205
all 7206
spec 5710 506 5746
spec 7207 420 7208
spec 7057 283 7209
mp 5767 7210 5746
mp 6870 7211 5746
mp 3325 7212 5746
spec 6840 142 7213
spec 6608 127 7214
spec 6352 17 7215
spec 6177 5 7216
mp 5941 7217 5746
mp 5914 7218 5746
mp 5880 7219 5746
mp 5841 7220 5746
refl 18
law 7222
subst 5756 18 420 7221 7223
subst 5755 420 18 7224 5746
mp 261 5749 7225
refl 1
law 7227
subst 4901 1 17 7226 7228
intro 7229
intro 7230
intro 7231
intro 7232
intro 7233
gen 7234
gen 7235
gen 7236
gen 7237
gen 7238
intro 7239
intro 7240
intro 7241
gen 7242
gen 7243
gen 7244
intro 7245
= 142 208
imp 7247 89
all 7248
spec 272 127 5746
imp 5917 5288
imp 7251 89
imp 7252 89
imp 415 7253
imp 7254 89
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
imp 7261 271
imp 632 5246
all 7263
all 7264
imp 7265 650
imp 7266 89
imp 7267 89
imp 415 7268
imp 7269 89
imp 7270 89
all 7271
imp 7272 89
imp 7273 89
all 7274
imp 7275 89
imp 7276 271
all 7277
spec 665 420 5746
= 267 399
imp 7280 89
all 7281
imp 7282 89
imp 4900 271
imp 7283 7284
imp 123 271
imp 620 7286
all 7287
spec 140 51 5746
spec 7288 399 7289
spec 7285 420 7290
spec 117 51 5746
mp 7283 7291 7292
mp 3312 5746 5746
intro 7294
intro 7295
mp 3322 5746 7296
intro 7297
dne 7298
mp 3312 7293 7299
mp 5167 7279 7300
spec 7278 283 7301
spec 7262 127 7302
mp 5599 7303 5746
mp 907 7250 7304
= 18 420
= 420 208
imp 7307 89
all 7308
spec 213 283 5746
mp 3325 7310 5746
= 246 506
= 282 17
imp 7313 89
all 7314
imp 7315 89
imp 7316 206
= 25 142
imp 7318 89
all 7319
imp 7320 89
= 1240 506
imp 1956 1895
imp 7323 89
imp 7324 89
imp 7322 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
all 7337
imp 7338 89
imp 7321 7339
imp 7340 89
imp 7317 7341
imp 7342 89
imp 7343 89
all 7344
imp 7345 89
spec 2201 5 5746
spec 7346 1 7347
= 669 558
imp 6574 2316
imp 7350 89
imp 7351 89
all 7352
imp 7353 89
imp 2326 6537
imp 6531 7355
imp 7356 89
imp 7354 7357
imp 7358 89
imp 7359 89
imp 2284 7360
imp 7361 89
imp 7362 89
imp 6558 7363
imp 7364 89
imp 7365 89
all 7366
imp 7367 89
imp 6486 7368
imp 7369 6599
imp 7370 89
imp 7371 89
all 7372
spec 2410 1 5746
spec 2409 724 7374
= 1846 724
imp 6805 6576
imp 7377 89
imp 7378 89
all 7379
imp 7380 89
imp 6582 6768
imp 6762 7382
imp 7383 89
imp 7381 7384
imp 7385 89
imp 7386 89
imp 6560 7387
imp 7388 89
imp 7389 89
imp 6789 7390
imp 7391 89
imp 7392 89
all 7393
imp 7394 89
imp 6717 7395
imp 7396 6830
imp 7397 89
imp 7398 89
all 7399
imp 604 6807
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
imp 6813 2386
imp 2380 7406
imp 7407 89
imp 7405 7408
imp 7409 89
imp 7410 89
imp 6791 7411
imp 7412 89
imp 7413 89
imp 2367 7414
imp 7415 89
imp 7416 89
all 7417
imp 7418 89
imp 2362 7419
imp 7420 2404
imp 7421 89
imp 7422 89
all 7423
imp 7424 89
spec 2410 506 5746
spec 7425 671 7426
= 3764 671
* 671 142
= 7429 0
imp 7430 1621
* 1242 283
= 64 7432
imp 7433 89
imp 7021 7434
imp 7435 89
imp 7436 89
all 7437
imp 7438 89
imp 7430 89
imp 7440 6986
imp 6980 7441
imp 7442 89
imp 7439 7443
imp 7444 89
imp 7445 89
imp 7431 7446
imp 7447 89
imp 7448 89
imp 7007 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
imp 6934 7454
imp 7455 7043
imp 7456 89
imp 7457 89
all 7458
= 7432 0
imp 7460 1621
* 1363 420
= 64 7462
imp 7463 89
imp 604 7464
imp 7465 89
imp 7466 89
all 7467
imp 7468 89
imp 7460 89
imp 7470 2386
imp 2380 7471
imp 7472 89
imp 7469 7473
imp 7474 89
imp 7475 89
imp 7461 7476
imp 7477 89
imp 7478 89
imp 2367 7479
imp 7480 89
imp 7481 89
all 7482
imp 7483 89
imp 2362 7484
imp 7485 2404
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
* 558 17
spec 2410 7491 5746
spec 7490 1242 7492
= 3437 1242
= 3877 1
+ 5 17
= 4691 1363
imp 6790 2283
imp 6971 6807
imp 7499 89
imp 7500 89
all 7501
imp 7502 89
imp 6813 6986
imp 6980 7504
imp 7505 89
imp 7503 7506
imp 7507 89
imp 7508 89
imp 7498 7509
imp 7510 89
imp 7511 89
imp 6940 7512
imp 7513 89
imp 7514 89
all 7515
imp 7516 89
imp 6934 7517
imp 7518 7004
imp 7519 89
+ 1364 1
= 7521 6225
imp 7522 89
all 7523
imp 7524 89
+ 6230 1363
= 17 7526
imp 7527 89
all 7528
imp 7529 89
imp 7530 89
imp 7525 7531
imp 7532 89
imp 7533 89
imp 6899 7534
imp 7535 89
imp 7536 89
imp 415 7537
imp 7538 89
imp 7539 89
all 7540
imp 7541 89
imp 7542 89
all 7543
imp 7544 89
imp 6420 6739
all 7546
all 7547
+ 1327 1
= 7549 6426
imp 7550 89
all 7551
imp 7552 89
+ 6431 1326
= 17 7554
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
imp 7553 7559
imp 7560 89
imp 7561 89
imp 7548 7562
imp 7563 89
imp 7564 89
imp 415 7565
imp 7566 89
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
all 7571
imp 7572 89
= 1242 0
imp 7574 1621
= 64 1363
imp 7576 89
imp 7171 7577
imp 7578 89
imp 7579 89
all 7580
imp 7581 89
imp 7574 89
imp 7583 7136
imp 7130 7584
imp 7585 89
imp 7582 7586
imp 7587 89
imp 7588 89
imp 7575 7589
imp 7590 89
imp 7591 89
imp 7157 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
imp 7084 7597
imp 7598 7193
imp 7599 89
imp 7600 6711
imp 7573 7601
imp 6651 6957
all 7603
all 7604
imp 7605 6671
imp 7606 89
imp 7607 89
imp 415 7608
imp 7609 89
imp 7610 89
all 7611
imp 7612 89
imp 7613 89
all 7614
imp 7615 89
= 59 5321
imp 7617 89
all 7618
imp 7619 89
= 1 1318
imp 2356 7621
imp 7620 7622
all 7623
imp 7624 89
imp 7130 7625
imp 7626 89
+ 5321 1
= 7628 51
imp 7629 89
all 7630
imp 7631 89
imp 7632 1621
v n21
* 5 7634
s 7635
+ 7636 1
= 7637 426
imp 7638 89
all 7639
imp 7640 89
+ 431 7635
= 142 7642
imp 7643 89
all 7644
imp 7645 89
imp 7646 89
imp 7641 7647
imp 7648 89
imp 350 7649
imp 557 7650
all 7651
all 7652
imp 7653 593
imp 7654 89
imp 7655 89
imp 415 7656
imp 7657 89
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
all 7662
imp 7663 89
imp 7664 2316
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
= 400 5321
imp 7670 89
all 7671
imp 7672 89
* 5321 1
= 7674 5
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
imp 2326 7679
imp 7673 7680
imp 7681 89
imp 7669 7682
imp 7683 89
imp 7684 89
imp 2284 7685
imp 7686 89
imp 7687 89
imp 7633 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
imp 7627 7693
imp 7627 89
imp 7695 206
imp 7696 89
imp 7694 7697
imp 7698 89
imp 7699 6928
imp 7616 7700
all 7701
imp 7160 1586
imp 7703 89
imp 7704 89
imp 415 7705
imp 7706 89
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
= 59 6416
imp 7714 89
all 7715
imp 7716 89
= 1 5321
imp 2356 7718
imp 7717 7719
all 7720
imp 7721 89
imp 7673 7722
imp 7723 89
+ 6416 1
= 7725 51
imp 7726 89
all 7727
imp 7728 89
imp 7729 1621
v n22
* 5 7731
s 7732
+ 7733 1
= 7734 426
imp 7735 89
all 7736
imp 7737 89
+ 431 7732
= 142 7739
imp 7740 89
all 7741
imp 7742 89
imp 7743 89
imp 7738 7744
imp 7745 89
imp 350 7746
imp 557 7747
all 7748
all 7749
imp 7750 593
imp 7751 89
imp 7752 89
imp 415 7753
imp 7754 89
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
imp 7761 2316
imp 7762 89
imp 7763 89
all 7764
imp 7765 89
= 400 6416
imp 7767 89
all 7768
imp 7769 89
* 6416 1
= 7771 5
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
imp 2326 7776
imp 7770 7777
imp 7778 89
imp 7766 7779
imp 7780 89
imp 7781 89
imp 2284 7782
imp 7783 89
imp 7784 89
imp 7730 7785
imp 7786 89
imp 7787 89
all 7788
imp 7789 89
imp 7724 7790
imp 7724 89
imp 7792 206
imp 7793 89
imp 7791 7794
imp 7795 89
imp 7796 262
imp 7713 7797
all 7798
all 7799
imp 7084 7800
spec 3762 1363 5746
spec 7801 1242 7802
mp 6934 7803 5746
spec 7702 724 7804
spec 7602 5 7805
mp 7545 7806 5746
mp 7520 7807 5746
refl 5
law 7809
subst 262 5 1242 7808 7810
= 6487 1363
imp 6939 2368
imp 728 6957
all 7814
all 7815
imp 7816 2606
imp 7817 89
imp 7818 89
imp 415 7819
imp 7820 89
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
all 7825
imp 7826 89
imp 7827 2819
imp 7828 89
imp 7829 89
all 7830
imp 7831 89
imp 2784 6986
imp 6980 7833
imp 7834 89
imp 7832 7835
imp 7836 89
imp 7837 89
imp 2742 7838
imp 7839 89
imp 7840 89
imp 7813 7841
imp 7842 89
imp 7843 89
all 7844
imp 7845 89
imp 6934 7846
imp 7002 2283
imp 7848 89
imp 7847 7849
imp 7850 89
= 5575 283
imp 7852 89
all 7853
imp 7854 89
imp 7855 2368
= 2638 420
imp 7857 89
all 7858
imp 7859 89
= 3776 724
imp 6001 3847
imp 7862 89
imp 7863 89
imp 7861 7864
imp 7865 89
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
all 7870
imp 7871 89
imp 7872 89
all 7873
imp 7874 89
imp 7875 89
all 7876
imp 7877 89
imp 7860 7878
imp 7879 89
imp 7856 7880
imp 7881 89
imp 7195 206
imp 1421 7883
= 5942 506
imp 7885 89
all 7886
imp 7887 89
imp 7888 1621
= 3326 558
imp 7890 89
all 7891
imp 7892 89
= 5976 1242
imp 6025 1704
imp 7895 89
imp 7896 89
imp 6415 7897
imp 7898 89
imp 7899 89
imp 7894 7900
imp 7901 89
imp 7902 89
all 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
imp 7908 89
all 7909
imp 7910 89
imp 7911 89
all 7912
imp 7913 89
imp 7893 7914
imp 7915 89
imp 7889 7916
imp 7917 89
imp 7699 206
imp 7918 7919
all 7920
= 284 724
= 501 671
= 8 506
imp 7924 89
all 7925
imp 7926 89
= 5250 127
imp 7928 89
all 7929
imp 7930 89
imp 7931 1621
= 128 724
imp 7933 89
all 7934
imp 7935 89
= 1931 1363
= 695 6426
imp 7938 89
all 7939
imp 7940 89
+ 6431 283
= 17 7942
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
imp 7941 7947
imp 7948 89
imp 7949 89
imp 6423 7950
imp 7951 89
imp 7952 89
imp 415 7953
imp 7954 89
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
all 7959
imp 7960 89
imp 7961 1983
imp 7962 89
imp 7963 89
imp 7937 7964
imp 7965 89
imp 7966 89
all 7967
imp 7968 89
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
all 7976
imp 7977 89
imp 7936 7978
imp 7979 89
imp 7932 7980
imp 7981 89
imp 7796 206
imp 7982 7983
all 7984
all 7985
imp 7927 7986
imp 7923 7987
imp 7573 7988
imp 7084 7989
+ 6223 1
= 7991 6657
imp 7992 89
all 7993
imp 7994 89
+ 6662 1355
= 17 7996
imp 7997 89
all 7998
imp 7999 89
imp 8000 89
imp 7995 8001
imp 8002 89
imp 8003 89
imp 7605 8004
imp 8005 89
imp 8006 89
imp 415 8007
imp 8008 89
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
all 8013
imp 8014 89
= 6 1242
= 59 6647
imp 8017 89
all 8018
imp 8019 89
= 1 6416
imp 2356 8021
imp 8020 8022
all 8023
imp 8024 89
imp 7770 8025
imp 8026 89
+ 6647 1
= 8028 51
imp 8029 89
all 8030
imp 8031 89
imp 8032 1621
v n23
* 5 8034
s 8035
+ 8036 1
= 8037 426
imp 8038 89
all 8039
imp 8040 89
+ 431 8035
= 142 8042
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
imp 8041 8047
imp 8048 89
imp 350 8049
imp 557 8050
all 8051
all 8052
imp 8053 593
imp 8054 89
imp 8055 89
imp 415 8056
imp 8057 89
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
imp 8064 2316
imp 8065 89
imp 8066 89
all 8067
imp 8068 89
= 400 6647
imp 8070 89
all 8071
imp 8072 89
* 6647 1
= 8074 5
imp 8075 89
all 8076
imp 8077 89
imp 8078 89
imp 2326 8079
imp 8073 8080
imp 8081 89
imp 8069 8082
imp 8083 89
imp 8084 89
imp 2284 8085
imp 8086 89
imp 8087 89
imp 8033 8088
imp 8089 89
imp 8090 89
all 8091
imp 8092 89
imp 8027 8093
imp 8027 89
imp 8095 206
imp 8096 89
imp 8094 8097
imp 8098 89
imp 8099 206
imp 2004 8100
all 8101
all 8102
imp 219 8103
imp 8016 8104
imp 8015 8105
imp 7627 8106
all 8107
= 184 6941
imp 8109 89
all 8110
imp 8111 89
imp 8112 7107
all 8113
all 8114
s 6416
* 8116 5
s 8117
= 695 8118
imp 8119 89
all 8120
imp 8121 89
* 1 8118
+ 8123 283
= 17 8124
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
imp 8122 8129
imp 8130 89
imp 8131 89
imp 8115 8132
imp 8133 89
imp 8134 89
imp 415 8135
imp 8136 89
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
all 8141
imp 8142 89
= 59 6941
imp 8144 89
all 8145
imp 8146 89
= 1 6647
imp 2356 8148
imp 8147 8149
all 8150
imp 8151 89
imp 8073 8152
imp 8153 89
+ 6941 1
= 8155 51
imp 8156 89
all 8157
imp 8158 89
imp 8159 1621
v n24
* 5 8161
s 8162
+ 8163 1
= 8164 426
imp 8165 89
all 8166
imp 8167 89
+ 431 8162
= 142 8169
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
imp 8168 8174
imp 8175 89
imp 350 8176
imp 557 8177
all 8178
all 8179
imp 8180 593
imp 8181 89
imp 8182 89
imp 415 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
imp 8188 89
all 8189
imp 8190 89
imp 8191 2316
imp 8192 89
imp 8193 89
all 8194
imp 8195 89
= 400 6941
imp 8197 89
all 8198
imp 8199 89
* 6941 1
= 8201 5
imp 8202 89
all 8203
imp 8204 89
imp 8205 89
imp 2326 8206
imp 8200 8207
imp 8208 89
imp 8196 8209
imp 8210 89
imp 8211 89
imp 2284 8212
imp 8213 89
imp 8214 89
imp 8160 8215
imp 8216 89
imp 8217 89
all 8218
imp 8219 89
imp 8154 8220
imp 8154 89
imp 8222 206
imp 8223 89
imp 8221 8224
imp 8225 89
imp 8226 206
imp 2004 8227
all 8228
all 8229
imp 219 8230
imp 5504 8231
imp 8143 8232
imp 7724 8233
all 8234
all 8235
imp 763 7650
all 8237
all 8238
imp 8239 4637
imp 8240 89
imp 8241 89
imp 415 8242
imp 8243 89
imp 8244 89
all 8245
imp 8246 89
imp 8247 89
all 8248
imp 8249 89
= 59 7091
imp 8251 89
all 8252
imp 8253 89
= 1 6941
imp 2356 8255
imp 8254 8256
all 8257
imp 8258 89
imp 8200 8259
imp 8260 89
+ 7091 1
= 8262 51
imp 8263 89
all 8264
imp 8265 89
imp 8266 1621
v n25
* 5 8268
s 8269
+ 8270 1
= 8271 426
imp 8272 89
all 8273
imp 8274 89
+ 431 8269
= 142 8276
imp 8277 89
all 8278
imp 8279 89
imp 8280 89
imp 8275 8281
imp 8282 89
imp 350 8283
imp 557 8284
all 8285
all 8286
imp 8287 593
imp 8288 89
imp 8289 89
imp 415 8290
imp 8291 89
imp 8292 89
all 8293
imp 8294 89
imp 8295 89
all 8296
imp 8297 89
imp 8298 2316
imp 8299 89
imp 8300 89
all 8301
imp 8302 89
= 400 7091
imp 8304 89
all 8305
imp 8306 89
* 7091 1
= 8308 5
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
imp 2326 8313
imp 8307 8314
imp 8315 89
imp 8303 8316
imp 8317 89
imp 8318 89
imp 2284 8319
imp 8320 89
imp 8321 89
imp 8267 8322
imp 8323 89
imp 8324 89
all 8325
imp 8326 89
imp 8261 8327
imp 8261 89
imp 8329 206
imp 8330 89
imp 8328 8331
imp 8332 89
imp 8333 206
imp 2004 8334
all 8335
all 8336
imp 219 8337
imp 5504 8338
imp 8250 8339
imp 8027 8340
all 8341
all 8342
all 8343
spec 5571 1363 5746
spec 8344 1242 8345
spec 8236 724 8346
spec 8108 283 8347
spec 7990 142 8348
mp 6934 8349 5746
mp 7545 8350 5746
refl 724
law 8352
subst 5308 724 284 5746 8353
mp 7922 8351 8354
= 695 501
imp 8356 89
all 8357
imp 8358 89
= 5575 6
imp 8360 89
all 8361
imp 8362 89
= 1311 5
imp 8364 89
all 8365
imp 8366 89
imp 8363 8367
spec 856 142 5746
spec 8368 283 8369
= 5575 5
imp 8371 89
all 8372
imp 8373 89
imp 7046 89
all 8375
imp 8376 89
= 444 6426
imp 8378 89
all 8379
imp 8380 89
+ 6431 127
= 17 8382
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
imp 8381 8387
imp 8388 89
imp 8389 89
imp 7548 8390
imp 8391 89
imp 8392 89
imp 415 8393
imp 8394 89
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
all 8399
imp 8400 89
= 6487 5
imp 8402 89
all 8403
imp 8404 89
imp 8401 8405
spec 8406 724 5746
mp 7545 8407 5746
subst 8377 671 281 5746 8408
subst 8374 724 284 5746 8409
mp 8359 8370 8410
mp 7860 8355 8411
spec 7921 127 8412
spec 7884 17 8413
mp 7882 8414 5746
mp 7851 8415 5746
refl 17
law 8417
subst 2889 17 0 8416 8418
add0 1242
law 8420
subst 7812 0 17 8419 8421
subst 7497 1242 5 7811 8422
imp 7460 2283
imp 7121 7464
imp 8425 89
imp 8426 89
all 8427
imp 8428 89
imp 7470 7136
imp 7130 8430
imp 8431 89
imp 8429 8432
imp 8433 89
imp 8434 89
imp 8424 8435
imp 8436 89
imp 8437 89
imp 7090 8438
imp 8439 89
imp 8440 89
all 8441
imp 8442 89
imp 7084 8443
imp 8444 7154
imp 8445 89
imp 7089 2368
imp 7574 2368
imp 728 7107
all 8449
all 8450
imp 8451 2606
imp 8452 89
imp 8453 89
imp 415 8454
imp 8455 89
imp 8456 89
all 8457
imp 8458 89
imp 8459 89
all 8460
imp 8461 89
imp 8462 7577
imp 8463 89
imp 8464 89
all 8465
imp 8466 89
imp 8467 7586
imp 8468 89
imp 8469 89
imp 8448 8470
imp 8471 89
imp 8472 89
imp 8447 8473
imp 8474 89
imp 8475 89
all 8476
imp 8477 89
imp 7084 8478
imp 7152 2283
imp 8480 89
imp 8479 8481
imp 8482 89
imp 7195 4355
imp 8483 8484
imp 8446 8485
imp 7632 2368
= 7462 0
imp 8488 2368
imp 728 7650
all 8490
all 8491
imp 8492 2606
imp 8493 89
imp 8494 89
imp 415 8495
imp 8496 89
imp 8497 89
all 8498
imp 8499 89
imp 8500 89
all 8501
imp 8502 89
* 1326 506
= 64 8504
imp 8505 89
imp 8503 8506
imp 8507 89
imp 8508 89
all 8509
imp 8510 89
imp 8488 89
imp 8512 7679
imp 7673 8513
imp 8514 89
imp 8511 8515
imp 8516 89
imp 8517 89
imp 8489 8518
imp 8519 89
imp 8520 89
imp 8487 8521
imp 8522 89
imp 8523 89
all 8524
imp 8525 89
imp 7627 8526
imp 7695 2283
imp 8528 89
imp 8527 8529
imp 8530 89
imp 7632 2283
= 1363 0
imp 8533 2283
imp 8239 782
imp 8535 89
imp 8536 89
imp 415 8537
imp 8538 89
imp 8539 89
all 8540
imp 8541 89
imp 8542 89
all 8543
imp 8544 89
= 64 1326
imp 8546 89
imp 8545 8547
imp 8548 89
imp 8549 89
all 8550
imp 8551 89
imp 8533 89
imp 8553 7679
imp 7673 8554
imp 8555 89
imp 8552 8556
imp 8557 89
imp 8558 89
imp 8534 8559
imp 8560 89
imp 8561 89
imp 8532 8562
imp 8563 89
imp 8564 89
all 8565
imp 8566 89
imp 7627 8567
imp 7695 1621
imp 8569 89
imp 8568 8570
imp 8571 89
imp 7664 5805
imp 8573 89
imp 8574 89
all 8575
imp 8576 89
imp 5815 7679
imp 7673 8578
imp 8579 89
imp 8577 8580
imp 8581 89
imp 8582 89
imp 5187 8583
imp 8584 89
imp 8585 89
imp 7633 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
imp 7627 8591
imp 8592 7697
imp 8593 89
imp 8594 3580
imp 8572 8595
imp 8531 8596
all 8597
imp 7729 2368
= 8504 0
imp 8600 2368
imp 728 7747
all 8602
all 8603
imp 8604 2606
imp 8605 89
imp 8606 89
imp 415 8607
imp 8608 89
imp 8609 89
all 8610
imp 8611 89
imp 8612 89
all 8613
imp 8614 89
* 1355 558
= 64 8616
imp 8617 89
imp 8615 8618
imp 8619 89
imp 8620 89
all 8621
imp 8622 89
imp 8600 89
imp 8624 7776
imp 7770 8625
imp 8626 89
imp 8623 8627
imp 8628 89
imp 8629 89
imp 8601 8630
imp 8631 89
imp 8632 89
imp 8599 8633
imp 8634 89
imp 8635 89
all 8636
imp 8637 89
imp 7724 8638
imp 7792 2283
imp 8640 89
imp 8639 8641
imp 8642 89
imp 7729 2283
= 1326 0
imp 8645 2283
imp 763 7747
all 8647
all 8648
imp 8649 782
imp 8650 89
imp 8651 89
imp 415 8652
imp 8653 89
imp 8654 89
all 8655
imp 8656 89
imp 8657 89
all 8658
imp 8659 89
= 64 1355
imp 8661 89
imp 8660 8662
imp 8663 89
imp 8664 89
all 8665
imp 8666 89
imp 8645 89
imp 8668 7776
imp 7770 8669
imp 8670 89
imp 8667 8671
imp 8672 89
imp 8673 89
imp 8646 8674
imp 8675 89
imp 8676 89
imp 8644 8677
imp 8678 89
imp 8679 89
all 8680
imp 8681 89
imp 7724 8682
imp 7792 1621
imp 8684 89
imp 8683 8685
imp 8686 89
imp 7761 6147
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
imp 6153 7776
imp 7770 8693
imp 8694 89
imp 8692 8695
imp 8696 89
imp 8697 89
imp 6131 8698
imp 8699 89
imp 8700 89
imp 7730 8701
imp 8702 89
imp 8703 89
all 8704
imp 8705 89
imp 7724 8706
imp 8707 7794
imp 8708 89
imp 8709 3580
imp 8687 8710
imp 8643 8711
all 8712
all 8713
imp 8032 2368
* 1355 142
= 8716 0
imp 8717 2368
imp 728 8050
all 8719
all 8720
imp 8721 2606
imp 8722 89
imp 8723 89
imp 415 8724
imp 8725 89
imp 8726 89
all 8727
imp 8728 89
imp 8729 89
all 8730
imp 8731 89
* 1318 283
= 64 8733
imp 8734 89
imp 8732 8735
imp 8736 89
imp 8737 89
all 8738
imp 8739 89
imp 8717 89
imp 8741 8079
imp 8073 8742
imp 8743 89
imp 8740 8744
imp 8745 89
imp 8746 89
imp 8718 8747
imp 8748 89
imp 8749 89
imp 8715 8750
imp 8751 89
imp 8752 89
all 8753
imp 8754 89
imp 8027 8755
imp 8095 2283
imp 8757 89
imp 8756 8758
imp 8759 89
imp 8032 2283
= 1355 0
imp 8762 2283
imp 763 8050
all 8764
all 8765
imp 8766 782
imp 8767 89
imp 8768 89
imp 415 8769
imp 8770 89
imp 8771 89
all 8772
imp 8773 89
imp 8774 89
all 8775
imp 8776 89
= 64 1318
imp 8778 89
imp 8777 8779
imp 8780 89
imp 8781 89
all 8782
imp 8783 89
imp 8762 89
imp 8785 8079
imp 8073 8786
imp 8787 89
imp 8784 8788
imp 8789 89
imp 8790 89
imp 8763 8791
imp 8792 89
imp 8793 89
imp 8761 8794
imp 8795 89
imp 8796 89
all 8797
imp 8798 89
imp 8027 8799
imp 8095 1621
imp 8801 89
imp 8800 8802
imp 8803 89
imp 8064 2819
imp 8805 89
imp 8806 89
all 8807
imp 8808 89
imp 2784 8079
imp 8073 8810
imp 8811 89
imp 8809 8812
imp 8813 89
imp 8814 89
imp 2803 8815
imp 8816 89
imp 8817 89
imp 8033 8818
imp 8819 89
imp 8820 89
all 8821
imp 8822 89
imp 8027 8823
imp 8824 8097
imp 8825 89
imp 8826 3580
imp 8804 8827
imp 8760 8828
all 8829
all 8830
all 8831
imp 207 8832
imp 6813 8833
imp 8159 2368
imp 728 8177
all 8836
all 8837
imp 8838 2606
imp 8839 89
imp 8840 89
imp 415 8841
imp 8842 89
imp 8843 89
all 8844
imp 8845 89
imp 8846 89
all 8847
imp 8848 89
imp 8849 3507
imp 8850 89
imp 8851 89
all 8852
imp 8853 89
imp 3475 8206
imp 8200 8855
imp 8856 89
imp 8854 8857
imp 8858 89
imp 8859 89
imp 3505 8860
imp 8861 89
imp 8862 89
imp 8835 8863
imp 8864 89
imp 8865 89
all 8866
imp 8867 89
imp 8154 8868
imp 8222 2283
imp 8870 89
imp 8869 8871
imp 8872 89
imp 8159 2283
imp 763 8177
all 8875
all 8876
imp 8877 782
imp 8878 89
imp 8879 89
imp 415 8880
imp 8881 89
imp 8882 89
all 8883
imp 8884 89
imp 8885 89
all 8886
imp 8887 89
imp 8888 3529
imp 8889 89
imp 8890 89
all 8891
imp 8892 89
imp 3325 8206
imp 8200 8894
imp 8895 89
imp 8893 8896
imp 8897 89
imp 8898 89
imp 3527 8899
imp 8900 89
imp 8901 89
imp 8874 8902
imp 8903 89
imp 8904 89
all 8905
imp 8906 89
imp 8154 8907
imp 8222 1621
imp 8909 89
imp 8908 8910
imp 8911 89
imp 8191 2819
imp 8913 89
imp 8914 89
all 8915
imp 8916 89
imp 2784 8206
imp 8200 8918
imp 8919 89
imp 8917 8920
imp 8921 89
imp 8922 89
imp 2803 8923
imp 8924 89
imp 8925 89
imp 8160 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
imp 8154 8931
imp 8932 8224
imp 8933 89
imp 8934 3580
imp 8912 8935
imp 8873 8936
all 8937
all 8938
all 8939
imp 207 8940
imp 3504 8941
all 8942
spec 3629 1363 5746
spec 8943 724 8944
spec 8834 127 8945
= 0 724
= 267 671
imp 8948 89
all 8949
imp 8950 89
= 0 1
imp 8952 89
imp 271 8953
spec 204 0 5746
spec 8954 724 8955
imp 8401 271
imp 632 6957
all 8958
all 8959
imp 8960 650
imp 8961 89
imp 8962 89
imp 415 8963
imp 8964 89
imp 8965 89
all 8966
imp 8967 89
imp 8968 89
all 8969
imp 8970 89
imp 8971 271
all 8972
= 267 1326
imp 8974 89
all 8975
imp 8976 89
spec 665 1363 5746
spec 7285 1363 7290
mp 7283 8979 7292
mp 6762 5746 5746
intro 8981
intro 8982
mp 6933 5746 8983
intro 8984
dne 8985
mp 6762 8980 8986
mp 8977 8978 8987
spec 8973 1242 8988
spec 8957 724 8989
mp 7545 8990 5746
mp 8951 8956 8991
subst 5308 724 0 5746 8353
mp 8947 8992 8993
intro 8994
mp 6582 8946 8995
= 0 127
spec 8954 127 8955
imp 1308 206
imp 1391 1778
imp 9000 89
imp 9001 89
imp 1354 9002
imp 9003 89
imp 9004 89
imp 1317 9005
imp 9006 89
imp 9007 89
all 9008
imp 9009 89
imp 9010 89
all 9011
imp 9012 89
imp 9013 89
all 9014
imp 9015 89
imp 9016 89
all 9017
imp 9018 89
imp 1315 9019
imp 9020 89
imp 8999 9021
imp 9022 89
imp 9023 271
imp 1315 9024
= 25 558
imp 9026 89
all 9027
imp 9028 89
= 5942 17
imp 9030 89
all 9031
imp 9032 89
imp 9033 206
= 1240 1242
imp 6415 1895
imp 9036 89
imp 9037 89
imp 9035 9038
imp 9039 89
imp 9040 89
all 9041
imp 9042 89
imp 9043 89
all 9044
imp 9045 89
imp 9046 89
all 9047
imp 9048 89
imp 9049 89
all 9050
imp 9051 89
imp 9029 9052
imp 9053 89
imp 9034 9054
imp 9055 89
imp 9056 271
imp 9029 9057
all 9058
spec 3634 283 5746
spec 9059 142 9060
spec 9025 127 9061
mp 7860 9062 8411
mp 7882 9063 5746
mp 907 8998 9064
refl 127
law 9066
subst 3744 127 0 5746 9067
mp 8997 9065 9068
intro 9069
mp 2381 8996 9070
spec 8714 1 9071
spec 8598 5 9072
spec 8486 17 9073
mp 7457 9074 5746
mp 7520 9075 5746
mp 7851 9076 5746
subst 119 7496 1242 8423 9077
imp 6939 6130
imp 7574 6130
imp 1632 6957
all 9081
all 9082
imp 9083 6883
imp 9084 89
imp 9085 89
imp 415 9086
imp 9087 89
imp 9088 89
all 9089
imp 9090 89
imp 9091 89
all 9092
imp 9093 89
imp 9094 7577
imp 9095 89
imp 9096 89
all 9097
imp 9098 89
imp 7583 6986
imp 6980 9100
imp 9101 89
imp 9099 9102
imp 9103 89
imp 9104 89
imp 9080 9105
imp 9106 89
imp 9107 89
imp 9079 9108
imp 9109 89
imp 9110 89
all 9111
imp 9112 89
imp 6934 9113
imp 7002 5168
imp 9115 89
imp 9114 9116
imp 9117 89
imp 6939 6304
imp 6559 6304
imp 1359 6957
all 9121
all 9122
= 444 1366
imp 9124 89
all 9125
imp 9126 89
+ 1371 127
= 17 9128
imp 9129 89
all 9130
imp 9131 89
imp 9132 89
imp 9127 9133
imp 9134 89
imp 9135 89
imp 9123 9136
imp 9137 89
imp 9138 89
imp 415 9139
imp 9140 89
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
all 9145
imp 9146 89
imp 9147 6576
imp 9148 89
imp 9149 89
all 9150
imp 9151 89
imp 6582 6986
imp 6980 9153
imp 9154 89
imp 9152 9155
imp 9156 89
imp 9157 89
imp 9120 9158
imp 9159 89
imp 9160 89
imp 9119 9161
imp 9162 89
imp 9163 89
all 9164
imp 9165 89
imp 6934 9166
imp 7002 6130
imp 9168 89
imp 9167 9169
imp 9170 89
* 724 1242
= 9172 0
imp 9173 1621
* 671 1363
= 64 9175
imp 9176 89
imp 7021 9177
imp 9178 89
imp 9179 89
all 9180
imp 9181 89
imp 9173 89
imp 9183 6986
imp 6980 9184
imp 9185 89
imp 9182 9186
imp 9187 89
imp 9188 89
imp 9174 9189
imp 9190 89
imp 9191 89
imp 7007 9192
imp 9193 89
imp 9194 89
all 9195
imp 9196 89
imp 6934 9197
imp 9198 7043
imp 9199 89
= 9175 0
imp 9201 2283
* 1242 1326
= 64 9203
imp 9204 89
imp 7121 9205
imp 9206 89
imp 9207 89
all 9208
imp 9209 89
imp 9201 89
imp 9211 7136
imp 7130 9212
imp 9213 89
imp 9210 9214
imp 9215 89
imp 9216 89
imp 9202 9217
imp 9218 89
imp 9219 89
imp 7090 9220
imp 9221 89
imp 9222 89
all 9223
imp 9224 89
imp 7084 9225
imp 9226 7154
imp 9227 89
imp 7089 6559
imp 6790 6559
imp 1322 7107
all 9231
all 9232
= 444 1329
imp 9234 89
all 9235
imp 9236 89
+ 1334 127
= 17 9238
imp 9239 89
all 9240
imp 9241 89
imp 9242 89
imp 9237 9243
imp 9244 89
imp 9245 89
imp 9233 9246
imp 9247 89
imp 9248 89
imp 415 9249
imp 9250 89
imp 9251 89
all 9252
imp 9253 89
imp 9254 89
all 9255
imp 9256 89
imp 9257 6807
imp 9258 89
imp 9259 89
all 9260
imp 9261 89
imp 6813 7136
imp 7130 9263
imp 9264 89
imp 9262 9265
imp 9266 89
imp 9267 89
imp 9230 9268
imp 9269 89
imp 9270 89
imp 9229 9271
imp 9272 89
imp 9273 89
all 9274
imp 9275 89
imp 7084 9276
imp 7152 6304
imp 9278 89
imp 9277 9279
imp 9280 89
imp 8533 1621
imp 7171 8547
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
imp 8553 7136
imp 7130 9288
imp 9289 89
imp 9287 9290
imp 9291 89
imp 9292 89
imp 9282 9293
imp 9294 89
imp 9295 89
imp 7157 9296
imp 9297 89
imp 9298 89
all 9299
imp 9300 89
imp 7084 9301
imp 9302 7193
imp 9303 89
= 5 5505
imp 9304 9305
imp 9281 9306
imp 9228 9307
= 9203 0
imp 9309 2368
* 1363 1355
= 64 9311
imp 9312 89
imp 8503 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
imp 9309 89
imp 9319 7679
imp 7673 9320
imp 9321 89
imp 9318 9322
imp 9323 89
imp 9324 89
imp 9310 9325
imp 9326 89
imp 9327 89
imp 8487 9328
imp 9329 89
imp 9330 89
all 9331
imp 9332 89
imp 7627 9333
imp 9334 8529
imp 9335 89
imp 7574 2283
imp 8545 7577
imp 9338 89
imp 9339 89
all 9340
imp 9341 89
imp 7583 7679
imp 7673 9343
imp 9344 89
imp 9342 9345
imp 9346 89
imp 9347 89
imp 9337 9348
imp 9349 89
imp 9350 89
imp 8532 9351
imp 9352 89
imp 9353 89
all 9354
imp 9355 89
imp 7627 9356
imp 9357 8570
imp 9358 89
imp 8645 1621
imp 7664 8662
imp 9361 89
imp 9362 89
all 9363
imp 9364 89
imp 8668 7679
imp 7673 9366
imp 9367 89
imp 9365 9368
imp 9369 89
imp 9370 89
imp 9360 9371
imp 9372 89
imp 9373 89
imp 7633 9374
imp 9375 89
imp 9376 89
all 9377
imp 9378 89
imp 7627 9379
imp 9380 7697
imp 9381 89
imp 9382 3580
imp 9359 9383
imp 9336 9384
all 9385
= 9311 0
imp 9387 2368
* 1326 1318
= 64 9389
imp 9390 89
imp 8615 9391
imp 9392 89
imp 9393 89
all 9394
imp 9395 89
imp 9387 89
imp 9397 7776
imp 7770 9398
imp 9399 89
imp 9396 9400
imp 9401 89
imp 9402 89
imp 9388 9403
imp 9404 89
imp 9405 89
imp 8599 9406
imp 9407 89
imp 9408 89
all 9409
imp 9410 89
imp 7724 9411
imp 9412 8641
imp 9413 89
imp 8660 8547
imp 9415 89
imp 9416 89
all 9417
imp 9418 89
imp 8553 7776
imp 7770 9420
imp 9421 89
imp 9419 9422
imp 9423 89
imp 9424 89
imp 8534 9425
imp 9426 89
imp 9427 89
imp 8644 9428
imp 9429 89
imp 9430 89
all 9431
imp 9432 89
imp 7724 9433
imp 9434 8685
imp 9435 89
imp 8762 1621
imp 7761 8779
imp 9438 89
imp 9439 89
all 9440
imp 9441 89
imp 8785 7776
imp 7770 9443
imp 9444 89
imp 9442 9445
imp 9446 89
imp 9447 89
imp 9437 9448
imp 9449 89
imp 9450 89
imp 7730 9451
imp 9452 89
imp 9453 89
all 9454
imp 9455 89
imp 7724 9456
imp 9457 7794
imp 9458 89
imp 9459 3580
imp 9436 9460
imp 9414 9461
all 9462
all 9463
* 1326 142
= 9465 0
imp 9466 2368
* 1355 283
= 64 9468
imp 9469 89
imp 8732 9470
imp 9471 89
imp 9472 89
all 9473
imp 9474 89
imp 9466 89
imp 9476 8079
imp 8073 9477
imp 9478 89
imp 9475 9479
imp 9480 89
imp 9481 89
imp 9467 9482
imp 9483 89
imp 9484 89
imp 8715 9485
imp 9486 89
imp 9487 89
all 9488
imp 9489 89
imp 8027 9490
imp 9491 8758
imp 9492 89
imp 8777 8662
imp 9494 89
imp 9495 89
all 9496
imp 9497 89
imp 8668 8079
imp 8073 9499
imp 9500 89
imp 9498 9501
imp 9502 89
imp 9503 89
imp 8646 9504
imp 9505 89
imp 9506 89
imp 8761 9507
imp 9508 89
imp 9509 89
all 9510
imp 9511 89
imp 8027 9512
imp 9513 8802
imp 9514 89
imp 9515 8827
imp 9493 9516
all 9517
all 9518
all 9519
imp 207 9520
imp 6582 9521
spec 8943 558 8944
spec 9522 671 9523
= 0 558
= 267 724
imp 9526 89
all 9527
imp 9528 89
spec 8954 558 8955
= 6356 1242
imp 9531 89
all 9532
imp 9533 89
imp 9534 6304
= 5315 671
imp 9536 89
all 9537
imp 9538 89
+ 1355 127
= 9540 1326
= 695 6657
imp 9542 89
all 9543
imp 9544 89
+ 6662 283
= 17 9546
imp 9547 89
all 9548
imp 9549 89
imp 9550 89
imp 9545 9551
imp 9552 89
imp 9553 89
imp 6654 9554
imp 9555 89
imp 9556 89
imp 415 9557
imp 9558 89
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
all 9563
imp 9564 89
imp 8112 691
all 9566
all 9567
= 282 8118
imp 9569 89
all 9570
imp 9571 89
+ 8123 142
= 17 9573
imp 9574 89
all 9575
imp 9576 89
imp 9577 89
imp 9572 9578
imp 9579 89
imp 9580 89
imp 9568 9581
imp 9582 89
imp 9583 89
imp 415 9584
imp 9585 89
imp 9586 89
all 9587
imp 9588 89
imp 9589 89
all 9590
imp 9591 89
* 59 1363
= 9593 17
imp 9594 89
imp 793 9595
imp 9596 89
imp 9597 89
imp 9592 9598
imp 9599 89
imp 9600 89
imp 9565 9601
imp 9602 89
imp 9603 89
imp 9541 9604
imp 9605 89
imp 9606 89
all 9607
imp 9608 89
imp 9609 89
all 9610
imp 9611 89
imp 9612 89
all 9613
imp 9614 89
imp 9615 89
all 9616
imp 9617 89
imp 9539 9618
imp 9619 89
imp 9535 9620
imp 9621 89
= 6487 1242
imp 9623 89
all 9624
imp 9625 89
+ 1636 1
= 9627 1363
imp 9628 89
all 9629
imp 9630 89
imp 9631 206
+ 1318 127
= 9633 1355
imp 9568 8132
imp 9635 89
imp 9636 89
imp 415 9637
imp 9638 89
imp 9639 89
all 9640
imp 9641 89
imp 9642 89
all 9643
imp 9644 89
= 184 7091
imp 9646 89
all 9647
imp 9648 89
imp 9649 691
all 9650
all 9651
s 6647
* 9653 5
s 9654
= 282 9655
imp 9656 89
all 9657
imp 9658 89
* 1 9655
+ 9660 142
= 17 9661
imp 9662 89
all 9663
imp 9664 89
imp 9665 89
imp 9659 9666
imp 9667 89
imp 9668 89
imp 9652 9669
imp 9670 89
imp 9671 89
imp 415 9672
imp 9673 89
imp 9674 89
all 9675
imp 9676 89
imp 9677 89
all 9678
imp 9679 89
imp 9680 1778
imp 9681 89
imp 9682 89
imp 9645 9683
imp 9684 89
imp 9685 89
imp 9634 9686
imp 9687 89
imp 9688 89
all 9689
imp 9690 89
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
all 9695
imp 9696 89
imp 9697 89
all 9698
imp 9699 89
imp 9626 9700
imp 9701 89
imp 9632 9702
imp 9703 89
imp 9704 271
imp 9626 9705
= 25 1363
imp 9707 89
all 9708
imp 9709 89
= 7521 17
imp 9711 89
all 9712
imp 9713 89
imp 9714 206
= 1240 1318
= 695 9655
imp 9717 89
all 9718
imp 9719 89
+ 9660 283
= 17 9721
imp 9722 89
all 9723
imp 9724 89
imp 9725 89
imp 9720 9726
imp 9727 89
imp 9728 89
imp 9652 9729
imp 9730 89
imp 9731 89
imp 415 9732
imp 9733 89
imp 9734 89
all 9735
imp 9736 89
imp 9737 89
all 9738
imp 9739 89
imp 9740 1895
imp 9741 89
imp 9742 89
imp 9716 9743
imp 9744 89
imp 9745 89
all 9746
imp 9747 89
imp 9748 89
all 9749
imp 9750 89
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
all 9755
imp 9756 89
imp 9710 9757
imp 9758 89
imp 9715 9759
imp 9760 89
imp 9761 271
imp 9710 9762
all 9763
spec 3634 724 5746
spec 9764 671 9765
spec 9706 558 9766
mp 9539 9767 8408
mp 9622 9768 5746
mp 9529 9530 9769
refl 558
law 9771
subst 6054 558 0 5746 9772
mp 9525 9770 9773
intro 9774
mp 6327 9524 9775
mp 6813 9776 5746
spec 9464 1 9777
spec 9386 506 9778
spec 9308 420 9779
imp 7121 3977
imp 9781 89
imp 9782 89
all 9783
imp 9784 89
imp 3504 7136
imp 7130 9786
imp 9787 89
imp 9785 9788
imp 9789 89
imp 9790 89
imp 3964 9791
imp 9792 89
imp 9793 89
imp 7090 9794
imp 9795 89
imp 9796 89
all 9797
imp 9798 89
imp 7084 9799
imp 9800 7154
imp 9801 89
* 724 127
* 558 671
= 7429 1
* 284 127
* 501 142
= 9807 1
* 558 281
* 724 284
= 9810 5816
refl 671
law 9812
subst 6480 671 281 5746 9813
refl 9809
law 9815
subst 9811 281 671 9814 9816
s 501
+ 9818 1
= 9819 284
imp 9820 89
all 9821
imp 9822 89
imp 9823 6304
+ 696 127
= 9825 1250
= 184 6223
imp 9827 89
all 9828
imp 9829 89
imp 9830 691
all 9831
all 9832
s 1364
* 9834 5
s 9835
= 695 9836
imp 9837 89
all 9838
imp 9839 89
* 1 9836
+ 9841 283
= 17 9842
imp 9843 89
all 9844
imp 9845 89
imp 9846 89
imp 9840 9847
imp 9848 89
imp 9849 89
imp 9833 9850
imp 9851 89
imp 9852 89
imp 415 9853
imp 9854 89
imp 9855 89
all 9856
imp 9857 89
imp 9858 89
all 9859
imp 9860 89
= 282 1820
imp 9862 89
all 9863
imp 9864 89
+ 1825 142
= 17 9866
imp 9867 89
all 9868
imp 9869 89
imp 9870 89
imp 9865 9871
imp 9872 89
imp 9873 89
imp 1817 9874
imp 9875 89
imp 9876 89
imp 415 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
imp 9882 89
all 9883
imp 9884 89
imp 9885 9598
imp 9886 89
imp 9887 89
imp 9861 9888
imp 9889 89
imp 9890 89
imp 9826 9891
imp 9892 89
imp 9893 89
all 9894
imp 9895 89
imp 9896 89
all 9897
imp 9898 89
imp 9899 89
all 9900
imp 9901 89
imp 9902 89
all 9903
imp 9904 89
imp 8359 9905
imp 9906 89
imp 9824 9907
imp 9908 89
s 732
+ 9910 1
= 9911 501
imp 9912 89
all 9913
imp 9914 89
imp 9915 206
= 5575 732
imp 9917 89
all 9918
imp 9919 89
+ 1250 127
= 9921 1671
= 184 6424
imp 9923 89
all 9924
imp 9925 89
imp 9926 691
all 9927
all 9928
s 1327
* 9930 5
s 9931
= 695 9932
imp 9933 89
all 9934
imp 9935 89
* 1 9932
+ 9937 283
= 17 9938
imp 9939 89
all 9940
imp 9941 89
imp 9942 89
imp 9936 9943
imp 9944 89
imp 9945 89
imp 9929 9946
imp 9947 89
imp 9948 89
imp 415 9949
imp 9950 89
imp 9951 89
all 9952
imp 9953 89
imp 9954 89
all 9955
imp 9956 89
= 282 9836
imp 9958 89
all 9959
imp 9960 89
+ 9841 142
= 17 9962
imp 9963 89
all 9964
imp 9965 89
imp 9966 89
imp 9961 9967
imp 9968 89
imp 9969 89
imp 9833 9970
imp 9971 89
imp 9972 89
imp 415 9973
imp 9974 89
imp 9975 89
all 9976
imp 9977 89
imp 9978 89
all 9979
imp 9980 89
imp 9981 1778
imp 9982 89
imp 9983 89
imp 9957 9984
imp 9985 89
imp 9986 89
imp 9922 9987
imp 9988 89
imp 9989 89
all 9990
imp 9991 89
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
all 9996
imp 9997 89
imp 9998 89
all 9999
imp 10000 89
imp 9920 10001
imp 10002 89
imp 9916 10003
imp 10004 89
* 1 284
= 9807 10006
imp 10005 10007
imp 1421 10008
+ 4273 1
= 10010 732
imp 10011 89
all 10012
imp 10013 89
imp 10014 206
= 1304 696
imp 10016 89
all 10017
imp 10018 89
+ 1671 127
= 10020 1636
= 184 6655
imp 10022 89
all 10023
imp 10024 89
imp 10025 691
all 10026
all 10027
s 6223
* 10029 5
s 10030
= 695 10031
imp 10032 89
all 10033
imp 10034 89
* 1 10031
+ 10036 283
= 17 10037
imp 10038 89
all 10039
imp 10040 89
imp 10041 89
imp 10035 10042
imp 10043 89
imp 10044 89
imp 10028 10045
imp 10046 89
imp 10047 89
imp 415 10048
imp 10049 89
imp 10050 89
all 10051
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
= 282 9932
imp 10057 89
all 10058
imp 10059 89
+ 9937 142
= 17 10061
imp 10062 89
all 10063
imp 10064 89
imp 10065 89
imp 10060 10066
imp 10067 89
imp 10068 89
imp 9929 10069
imp 10070 89
imp 10071 89
imp 415 10072
imp 10073 89
imp 10074 89
all 10075
imp 10076 89
imp 10077 89
all 10078
imp 10079 89
imp 10080 1778
imp 10081 89
imp 10082 89
imp 10056 10083
imp 10084 89
imp 10085 89
imp 10021 10086
imp 10087 89
imp 10088 89
all 10089
imp 10090 89
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
imp 10097 89
all 10098
imp 10099 89
imp 10019 10100
imp 10101 89
imp 10015 10102
imp 10103 89
* 1 501
= 733 10105
imp 10104 10106
imp 7918 10107
all 10108
+ 2081 1
= 10110 304
imp 10111 89
all 10112
imp 10113 89
imp 10114 206
= 444 1250
imp 10116 89
all 10117
imp 10118 89
= 2072 1364
= 184 8116
imp 10121 89
all 10122
imp 10123 89
imp 10124 691
all 10125
all 10126
s 6424
* 10128 5
s 10129
= 695 10130
imp 10131 89
all 10132
imp 10133 89
* 1 10130
+ 10135 283
= 17 10136
imp 10137 89
all 10138
imp 10139 89
imp 10140 89
imp 10134 10141
imp 10142 89
imp 10143 89
imp 10127 10144
imp 10145 89
imp 10146 89
imp 415 10147
imp 10148 89
imp 10149 89
all 10150
imp 10151 89
imp 10152 89
all 10153
imp 10154 89
imp 10155 2111
imp 10156 89
imp 10157 89
imp 10120 10158
imp 10159 89
imp 10160 89
all 10161
imp 10162 89
imp 10163 89
all 10164
imp 10165 89
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
all 10170
imp 10171 89
imp 10119 10172
imp 10173 89
imp 10115 10174
imp 10175 89
= 697 3659
imp 10176 10177
imp 7982 10178
all 10179
all 10180
spec 3665 283 5746
spec 10181 142 10182
spec 10109 127 10183
spec 10009 558 10184
mp 7882 10185 5746
= 7 501
imp 10187 89
all 10188
imp 10189 89
imp 10190 6559
= 9921 142
* 59 1326
= 10193 17
imp 10194 89
imp 793 10195
imp 10196 89
imp 10197 89
imp 9981 10198
imp 10199 89
imp 10200 89
imp 1465 10201
imp 10202 89
imp 10203 89
imp 10192 10204
imp 10205 89
imp 10206 89
all 10207
imp 10208 89
imp 10209 89
all 10210
imp 10211 89
imp 10212 89
all 10213
imp 10214 89
imp 10215 89
all 10216
imp 10217 89
imp 8374 10218
imp 10219 89
imp 10191 10220
imp 10221 89
= 9627 5
imp 10223 89
all 10224
imp 10225 89
imp 10226 6559
= 669 1355
imp 759 10198
imp 10229 89
imp 10230 89
imp 9645 10231
imp 10232 89
imp 10233 89
imp 10228 10234
imp 10235 89
imp 10236 89
all 10237
imp 10238 89
imp 10239 89
all 10240
imp 10241 89
imp 10242 89
all 10243
imp 10244 89
imp 10245 89
all 10246
imp 10247 89
imp 8377 10248
imp 10249 89
imp 10227 10250
imp 10251 89
subst 10252 671 281 5746 5746
subst 10222 724 284 5746 10253
mp 9909 10186 10254
subst 9808 9809 9804 9817 10255
= 7429 4556
refl 9803
law 10258
subst 10257 724 284 5746 10259
subst 9805 9806 9804 10256 10260
subst 9802 9803 9804 10261 5746
mp 9200 9780 10262
mp 9171 10263 5746
mp 9118 10264 5746
subst 4901 1 3437 10265 7228
subst 7495 1 1242 9078 10266
mp 7494 5746 10267
intro 10268
gen 10269
mp 7459 7493 10270
intro 10271
dne 10272
mp 7428 5746 10273
intro 10274
gen 10275
mp 7400 7427 10276
intro 10277
dne 10278
mp 7376 5746 10279
intro 10280
gen 10281
mp 7373 7375 10282
intro 10283
dne 10284
mp 7349 5746 10285
intro 10286
gen 10287
mp 2199 7348 10288
intro 10289
dne 10290
mp 7312 5746 10291
intro 10292
gen 10293
mp 7309 7311 10294
intro 10295
dne 10296
mp 7306 5746 10297
intro 10298
gen 10299
mp 7249 7305 10300
intro 10301
dne 10302
intro 10303
intro 10304
intro 10305
intro 10306
gen 10307
gen 10308
gen 10309
gen 10310
intro 10311
intro 10312
intro 10313
gen 10314
gen 10315
gen 10316
mp 5711 7246 10317
intro 10318
imp 4211 89
all 10320
spec 1238 142 5746
imp 793 89
all 10323
spec 1238 17 5746
imp 6805 2819
imp 10326 89
imp 10327 89
all 10328
imp 10329 89
imp 2784 6768
imp 6762 10331
imp 10332 89
imp 10330 10333
imp 10334 89
imp 10335 89
imp 2803 10336
imp 10337 89
imp 10338 89
imp 6789 10339
imp 10340 89
imp 10341 89
all 10342
imp 10343 89
imp 6717 10344
imp 10345 6830
imp 10346 89
imp 10347 89
all 10348
imp 604 3529
imp 10350 89
imp 10351 89
all 10352
imp 10353 89
imp 3325 2386
imp 2380 10355
imp 10356 89
imp 10354 10357
imp 10358 89
imp 10359 89
imp 4674 10360
imp 10361 89
imp 10362 89
imp 2367 10363
imp 10364 89
imp 10365 89
all 10366
imp 10367 89
imp 2362 10368
imp 10369 2404
imp 10370 89
imp 10371 89
all 10372
imp 10373 89
spec 2410 17 5746
spec 10374 671 10375
imp 7021 2819
imp 10377 89
imp 10378 89
all 10379
imp 10380 89
imp 10381 7835
imp 10382 89
imp 10383 89
imp 2803 10384
imp 10385 89
imp 10386 89
imp 7007 10387
imp 10388 89
imp 10389 89
all 10390
imp 10391 89
imp 6934 10392
imp 10393 7043
imp 10394 89
imp 10395 89
all 10396
spec 10374 1242 10375
imp 7171 2819
imp 10399 89
imp 10400 89
all 10401
imp 10402 89
imp 2784 7136
imp 7130 10404
imp 10405 89
imp 10403 10406
imp 10407 89
imp 10408 89
imp 2803 10409
imp 10410 89
imp 10411 89
imp 7157 10412
imp 10413 89
imp 10414 89
all 10415
imp 10416 89
imp 7084 10417
imp 10418 7193
imp 10419 89
imp 10420 89
all 10421
spec 10374 1363 10375
* 671 283
= 10424 0
imp 10425 1621
* 1242 420
= 64 10427
imp 10428 89
imp 7664 10429
imp 10430 89
imp 10431 89
all 10432
imp 10433 89
imp 10425 89
imp 10435 7679
imp 7673 10436
imp 10437 89
imp 10434 10438
imp 10439 89
imp 10440 89
imp 10426 10441
imp 10442 89
imp 10443 89
imp 7633 10444
imp 10445 89
imp 10446 89
all 10447
imp 10448 89
imp 7627 10449
imp 10450 7697
imp 10451 89
imp 10452 89
all 10453
= 10427 0
imp 10455 1621
* 1363 506
= 64 10457
imp 10458 89
imp 604 10459
imp 10460 89
imp 10461 89
all 10462
imp 10463 89
imp 10455 89
imp 10465 2386
imp 2380 10466
imp 10467 89
imp 10464 10468
imp 10469 89
imp 10470 89
imp 10456 10471
imp 10472 89
imp 10473 89
imp 2367 10474
imp 10475 89
imp 10476 89
all 10477
imp 10478 89
imp 2362 10479
imp 10480 2404
imp 10481 89
imp 10482 89
all 10483
imp 10484 89
* 558 127
spec 2410 10486 5746
spec 10485 1326 10487
= 5768 0
imp 10489 89
all 10490
imp 10491 89
spec 2863 558 5746
+ 724 246
+ 10494 1
+ 0 246
= 10495 10496
imp 10497 89
all 10498
imp 10499 89
+ 671 5
+ 10501 1
+ 0 5
= 10502 10503
imp 10504 89
all 10505
imp 10506 89
= 6061 0
imp 10508 89
all 10509
imp 10510 89
imp 10507 10511
+ 1242 5
+ 10513 1
= 10514 18
imp 10515 89
all 10516
imp 10517 89
= 5315 17
imp 10519 89
all 10520
imp 10521 89
imp 10518 10522
all 10523
spec 181 558 5746
spec 10524 0 10525
spec 10512 18 10526
= 143 10496
imp 10528 89
all 10529
imp 10530 89
= 10495 142
imp 10532 89
all 10533
imp 10534 89
+ 671 669
+ 10536 1
= 10537 283
imp 10538 89
all 10539
imp 10540 89
= 2638 5
imp 10542 89
all 10543
imp 10544 89
= 10537 5
imp 10546 89
all 10547
imp 10548 89
imp 10545 10549
imp 10541 10550
+ 0 18
+ 1242 1846
+ 10553 1
= 10554 17
imp 10555 89
all 10556
imp 10557 89
= 10554 5
imp 10559 89
all 10560
imp 10561 89
imp 123 10562
imp 10558 10563
all 10564
+ 558 18
spec 140 10566 5746
spec 10565 127 10567
spec 10551 10552 10568
= 10566 127
= 10494 1
imp 10571 10549
spec 125 10566 5746
spec 10572 127 10573
= 142 1
+ 5 127
= 10576 1
+ 558 5
+ 10578 17
+ 724 17
+ 10580 127
= 10581 1
+ 17 558
+ 5 10583
= 1 10494
+ 558 7496
+ 17 127
+ 724 10587
= 10588 1
+ 558 17
+ 5 10590
+ 17 1316
= 10592 25
+ 1 724
= 5768 10594
spec 15 558 5746
spec 10595 17 10596
refl 10591
law 10598
subst 10593 10590 10583 10597 10599
+ 724 25
+ 17 5768
= 10601 10602
+ 671 8
+ 5 6061
= 10604 10605
all 10606
spec 34 558 5746
spec 10607 5 10608
spec 10603 17 10609
subst 10589 10591 10584 10600 10610
= 10494 5768
= 128 4691
spec 15 17 5746
spec 10613 5 10614
refl 10566
law 10616
subst 10612 18 7496 10615 10617
subst 10571 10586 10584 10611 10618
subst 10585 10566 10584 10619 10617
+ 5 558
+ 10621 17
+ 17 724
+ 10623 127
= 10624 1
+ 10623 1
= 10626 10602
+ 127 8
= 174 10628
all 10629
spec 23 5 5746
spec 10630 558 10631
spec 10627 17 10632
subst 10625 10591 10584 10600 10633
= 10581 4691
spec 10595 5 10596
refl 10579
law 10637
subst 10635 10578 10621 10636 10638
subst 10582 10622 10584 10634 10639
subst 10582 10584 10566 10620 10640
= 10576 4691
imp 8545 3529
imp 10643 89
imp 10644 89
all 10645
imp 10646 89
imp 3325 7679
imp 7673 10648
imp 10649 89
imp 10647 10650
imp 10651 89
imp 10652 89
imp 3527 10653
imp 10654 89
imp 10655 89
imp 8532 10656
imp 10657 89
imp 10658 89
all 10659
imp 10660 89
imp 7627 10661
imp 10662 8570
imp 10663 89
imp 7632 6559
imp 1322 7650
all 10666
all 10667
imp 10668 9246
imp 10669 89
imp 10670 89
imp 415 10671
imp 10672 89
imp 10673 89
all 10674
imp 10675 89
imp 10676 89
all 10677
imp 10678 89
imp 10679 6807
imp 10680 89
imp 10681 89
all 10682
imp 10683 89
imp 6813 7679
imp 7673 10685
imp 10686 89
imp 10684 10687
imp 10688 89
imp 10689 89
imp 9230 10690
imp 10691 89
imp 10692 89
imp 10665 10693
imp 10694 89
imp 10695 89
all 10696
imp 10697 89
imp 7627 10698
imp 7695 6304
imp 10700 89
imp 10699 10701
imp 10702 89
imp 10455 2283
imp 8660 10459
imp 10705 89
imp 10706 89
all 10707
imp 10708 89
imp 10465 7776
imp 7770 10710
imp 10711 89
imp 10709 10712
imp 10713 89
imp 10714 89
imp 10704 10715
imp 10716 89
imp 10717 89
imp 8644 10718
imp 10719 89
imp 10720 89
all 10721
imp 10722 89
imp 7724 10723
imp 10724 8685
imp 10725 89
imp 7729 6790
imp 7574 6790
imp 6219 7747
all 10729
all 10730
= 444 6225
imp 10732 89
all 10733
imp 10734 89
+ 6230 127
= 17 10736
imp 10737 89
all 10738
imp 10739 89
imp 10740 89
imp 10735 10741
imp 10742 89
imp 10743 89
imp 10731 10744
imp 10745 89
imp 10746 89
imp 415 10747
imp 10748 89
imp 10749 89
all 10750
imp 10751 89
imp 10752 89
all 10753
imp 10754 89
imp 10755 7577
imp 10756 89
imp 10757 89
all 10758
imp 10759 89
imp 7583 7776
imp 7770 10761
imp 10762 89
imp 10760 10763
imp 10764 89
imp 10765 89
imp 10728 10766
imp 10767 89
imp 10768 89
imp 10727 10769
imp 10770 89
imp 10771 89
all 10772
imp 10773 89
imp 7724 10774
imp 7792 6559
imp 10776 89
imp 10775 10777
imp 10778 89
imp 7761 5805
imp 10780 89
imp 10781 89
all 10782
imp 10783 89
imp 5815 7776
imp 7770 10785
imp 10786 89
imp 10784 10787
imp 10788 89
imp 10789 89
imp 5187 10790
imp 10791 89
imp 10792 89
imp 7730 10793
imp 10794 89
imp 10795 89
all 10796
imp 10797 89
imp 7724 10798
imp 10799 7794
imp 10800 89
= 5 5768
imp 10801 10802
imp 10779 10803
imp 10726 10804
= 10457 0
imp 10806 2368
* 1326 558
= 64 10808
imp 10809 89
imp 8732 10810
imp 10811 89
imp 10812 89
all 10813
imp 10814 89
imp 10806 89
imp 10816 8079
imp 8073 10817
imp 10818 89
imp 10815 10819
imp 10820 89
imp 10821 89
imp 10807 10822
imp 10823 89
imp 10824 89
imp 8715 10825
imp 10826 89
imp 10827 89
all 10828
imp 10829 89
imp 8027 10830
imp 10831 8758
imp 10832 89
imp 8777 8547
imp 10834 89
imp 10835 89
all 10836
imp 10837 89
imp 8553 8079
imp 8073 10839
imp 10840 89
imp 10838 10841
imp 10842 89
imp 10843 89
imp 8534 10844
imp 10845 89
imp 10846 89
imp 8761 10847
imp 10848 89
imp 10849 89
all 10850
imp 10851 89
imp 8027 10852
imp 10853 8802
imp 10854 89
imp 8064 6147
imp 10856 89
imp 10857 89
all 10858
imp 10859 89
imp 6153 8079
imp 8073 10861
imp 10862 89
imp 10860 10863
imp 10864 89
imp 10865 89
imp 6131 10866
imp 10867 89
imp 10868 89
imp 8033 10869
imp 10870 89
imp 10871 89
all 10872
imp 10873 89
imp 8027 10874
imp 10875 8097
imp 10876 89
imp 10877 3580
imp 10855 10878
imp 10833 10879
all 10880
= 10808 0
imp 10882 2368
* 1355 724
= 64 10884
imp 10885 89
imp 8849 10886
imp 10887 89
imp 10888 89
all 10889
imp 10890 89
imp 10882 89
imp 10892 8206
imp 8200 10893
imp 10894 89
imp 10891 10895
imp 10896 89
imp 10897 89
imp 10883 10898
imp 10899 89
imp 10900 89
imp 8835 10901
imp 10902 89
imp 10903 89
all 10904
imp 10905 89
imp 8154 10906
imp 10907 8871
imp 10908 89
imp 8888 8662
imp 10910 89
imp 10911 89
all 10912
imp 10913 89
imp 8668 8206
imp 8200 10915
imp 10916 89
imp 10914 10917
imp 10918 89
imp 10919 89
imp 8646 10920
imp 10921 89
imp 10922 89
imp 8874 10923
imp 10924 89
imp 10925 89
all 10926
imp 10927 89
imp 8154 10928
imp 10929 8910
imp 10930 89
imp 8191 6321
imp 10932 89
imp 10933 89
all 10934
imp 10935 89
imp 6327 8206
imp 8200 10937
imp 10938 89
imp 10936 10939
imp 10940 89
imp 10941 89
imp 6305 10942
imp 10943 89
imp 10944 89
imp 8160 10945
imp 10946 89
imp 10947 89
all 10948
imp 10949 89
imp 8154 10950
imp 10951 8224
imp 10952 89
imp 10953 3580
imp 10931 10954
imp 10909 10955
all 10956
all 10957
imp 8266 2368
imp 728 8284
all 10960
all 10961
imp 10962 2606
imp 10963 89
imp 10964 89
imp 415 10965
imp 10966 89
imp 10967 89
all 10968
imp 10969 89
imp 10970 89
all 10971
imp 10972 89
imp 10973 8735
imp 10974 89
imp 10975 89
all 10976
imp 10977 89
imp 8741 8313
imp 8307 10979
imp 10980 89
imp 10978 10981
imp 10982 89
imp 10983 89
imp 8718 10984
imp 10985 89
imp 10986 89
imp 10959 10987
imp 10988 89
imp 10989 89
all 10990
imp 10991 89
imp 8261 10992
imp 8329 2283
imp 10994 89
imp 10993 10995
imp 10996 89
imp 8266 2283
imp 763 8284
all 10999
all 11000
imp 11001 782
imp 11002 89
imp 11003 89
imp 415 11004
imp 11005 89
imp 11006 89
all 11007
imp 11008 89
imp 11009 89
all 11010
imp 11011 89
imp 11012 8779
imp 11013 89
imp 11014 89
all 11015
imp 11016 89
imp 8785 8313
imp 8307 11018
imp 11019 89
imp 11017 11020
imp 11021 89
imp 11022 89
imp 8763 11023
imp 11024 89
imp 11025 89
imp 10998 11026
imp 11027 89
imp 11028 89
all 11029
imp 11030 89
imp 8261 11031
imp 8329 1621
imp 11033 89
imp 11032 11034
imp 11035 89
imp 8298 2819
imp 11037 89
imp 11038 89
all 11039
imp 11040 89
imp 2784 8313
imp 8307 11042
imp 11043 89
imp 11041 11044
imp 11045 89
imp 11046 89
imp 2803 11047
imp 11048 89
imp 11049 89
imp 8267 11050
imp 11051 89
imp 11052 89
all 11053
imp 11054 89
imp 8261 11055
imp 11056 8331
imp 11057 89
imp 11058 3580
imp 11036 11059
imp 10997 11060
all 11061
all 11062
all 11063
imp 207 11064
imp 6813 11065
= 59 7634
imp 11067 89
all 11068
imp 11069 89
= 1 7091
imp 2356 11071
imp 11070 11072
all 11073
imp 11074 89
imp 8307 11075
imp 11076 89
+ 7634 1
= 11078 51
imp 11079 89
all 11080
imp 11081 89
imp 11082 2368
v n26
* 5 11084
s 11085
+ 11086 1
= 11087 426
imp 11088 89
all 11089
imp 11090 89
+ 431 11085
= 142 11092
imp 11093 89
all 11094
imp 11095 89
imp 11096 89
imp 11091 11097
imp 11098 89
imp 350 11099
imp 728 11100
all 11101
all 11102
imp 11103 2606
imp 11104 89
imp 11105 89
imp 415 11106
imp 11107 89
imp 11108 89
all 11109
imp 11110 89
imp 11111 89
all 11112
imp 11113 89
imp 11114 3507
imp 11115 89
imp 11116 89
all 11117
imp 11118 89
= 400 7634
imp 11120 89
all 11121
imp 11122 89
* 7634 1
= 11124 5
imp 11125 89
all 11126
imp 11127 89
imp 11128 89
imp 3475 11129
imp 11123 11130
imp 11131 89
imp 11119 11132
imp 11133 89
imp 11134 89
imp 3505 11135
imp 11136 89
imp 11137 89
imp 11083 11138
imp 11139 89
imp 11140 89
all 11141
imp 11142 89
imp 11077 11143
imp 11077 89
imp 11145 2283
imp 11146 89
imp 11144 11147
imp 11148 89
imp 11082 2283
imp 763 11100
all 11151
all 11152
imp 11153 782
imp 11154 89
imp 11155 89
imp 415 11156
imp 11157 89
imp 11158 89
all 11159
imp 11160 89
imp 11161 89
all 11162
imp 11163 89
imp 11164 3529
imp 11165 89
imp 11166 89
all 11167
imp 11168 89
imp 3325 11129
imp 11123 11170
imp 11171 89
imp 11169 11172
imp 11173 89
imp 11174 89
imp 3527 11175
imp 11176 89
imp 11177 89
imp 11150 11178
imp 11179 89
imp 11180 89
all 11181
imp 11182 89
imp 11077 11183
imp 11145 1621
imp 11185 89
imp 11184 11186
imp 11187 89
imp 11082 1621
imp 557 11100
all 11190
all 11191
imp 11192 593
imp 11193 89
imp 11194 89
imp 415 11195
imp 11196 89
imp 11197 89
all 11198
imp 11199 89
imp 11200 89
all 11201
imp 11202 89
imp 11203 2819
imp 11204 89
imp 11205 89
all 11206
imp 11207 89
imp 2784 11129
imp 11123 11209
imp 11210 89
imp 11208 11211
imp 11212 89
imp 11213 89
imp 2803 11214
imp 11215 89
imp 11216 89
imp 11189 11217
imp 11218 89
imp 11219 89
all 11220
imp 11221 89
imp 11077 11222
imp 11145 206
imp 11224 89
imp 11223 11225
imp 11226 89
imp 11227 3580
imp 11188 11228
imp 11149 11229
all 11230
all 11231
all 11232
imp 207 11233
imp 3504 11234
all 11235
spec 3629 1355 5746
spec 11236 724 11237
spec 11066 142 11238
= 7521 1242
imp 11240 89
all 11241
imp 11242 89
imp 11243 6559
= 5315 1363
imp 11245 89
all 11246
imp 11247 89
= 9540 1318
imp 9592 10198
imp 11250 89
imp 11251 89
imp 9740 11252
imp 11253 89
imp 11254 89
imp 11249 11255
imp 11256 89
imp 11257 89
all 11258
imp 11259 89
imp 11260 89
all 11261
imp 11262 89
imp 11263 89
all 11264
imp 11265 89
imp 11266 89
all 11267
imp 11268 89
imp 11248 11269
imp 11270 89
imp 11244 11271
imp 11272 89
= 6487 1326
imp 11274 89
all 11275
imp 11276 89
= 7549 1363
imp 11278 89
all 11279
imp 11280 89
imp 11281 206
= 9633 5321
= 184 7634
imp 11284 89
all 11285
imp 11286 89
imp 11287 691
all 11288
all 11289
s 6941
* 11291 5
s 11292
= 695 11293
imp 11294 89
all 11295
imp 11296 89
* 1 11293
+ 11298 283
= 17 11299
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
imp 11297 11304
imp 11305 89
imp 11306 89
imp 11290 11307
imp 11308 89
imp 11309 89
imp 415 11310
imp 11311 89
imp 11312 89
all 11313
imp 11314 89
imp 11315 89
all 11316
imp 11317 89
imp 11318 9683
imp 11319 89
imp 11320 89
imp 11283 11321
imp 11322 89
imp 11323 89
all 11324
imp 11325 89
imp 11326 89
all 11327
imp 11328 89
imp 11329 89
all 11330
imp 11331 89
imp 11332 89
all 11333
imp 11334 89
imp 11277 11335
imp 11336 89
imp 11282 11337
imp 11338 89
imp 11339 271
imp 11277 11340
= 25 1355
imp 11342 89
all 11343
imp 11344 89
= 7991 17
imp 11346 89
all 11347
imp 11348 89
imp 11349 206
= 1240 6416
= 184 7731
imp 11352 89
all 11353
imp 11354 89
imp 11355 691
all 11356
all 11357
s 7091
* 11359 5
s 11360
= 695 11361
imp 11362 89
all 11363
imp 11364 89
* 1 11361
+ 11366 283
= 17 11367
imp 11368 89
all 11369
imp 11370 89
imp 11371 89
imp 11365 11372
imp 11373 89
imp 11374 89
imp 11358 11375
imp 11376 89
imp 11377 89
imp 415 11378
imp 11379 89
imp 11380 89
all 11381
imp 11382 89
imp 11383 89
all 11384
imp 11385 89
imp 11386 1895
imp 11387 89
imp 11388 89
imp 11351 11389
imp 11390 89
imp 11391 89
all 11392
imp 11393 89
imp 11394 89
all 11395
imp 11396 89
imp 11397 89
all 11398
imp 11399 89
imp 11400 89
all 11401
imp 11402 89
imp 11345 11403
imp 11404 89
imp 11350 11405
imp 11406 89
imp 11407 271
imp 11345 11408
all 11409
spec 3634 1242 5746
spec 11410 671 11411
spec 11341 724 11412
mp 11248 11413 5746
mp 11273 11414 5746
mp 8951 8956 11415
mp 8947 11416 8993
intro 11417
mp 6582 11239 11418
= 0 142
= 267 283
imp 11421 89
all 11422
imp 11423 89
spec 8954 142 8955
= 1304 1673
imp 11426 89
all 11427
imp 11428 89
+ 1678 506
= 17 11430
imp 11431 89
all 11432
imp 11433 89
imp 11434 89
imp 11429 11435
imp 11436 89
imp 11437 89
imp 1670 11438
imp 11439 89
imp 11440 89
imp 415 11441
imp 11442 89
imp 11443 89
all 11444
imp 11445 89
imp 11446 89
all 11447
imp 11448 89
imp 1635 6883
imp 11450 89
imp 11451 89
imp 415 11452
imp 11453 89
imp 11454 89
all 11455
imp 11456 89
imp 11457 89
all 11458
imp 11459 89
imp 11460 271
spec 1886 506 5746
spec 11461 142 11462
mp 11449 11463 5746
mp 11424 11425 11464
refl 142
law 11466
subst 4212 142 0 5746 11467
mp 11420 11465 11468
intro 11469
mp 2784 11419 11470
spec 10958 1 11471
spec 10881 558 11472
spec 10805 5 11473
mp 10452 11474 5746
mp 10703 11475 5746
mp 10664 11476 5746
refl 42
law 11478
subst 10642 1 10578 11477 11479
subst 10577 10579 10566 10641 11480
imp 5168 2368
imp 8503 5805
imp 11483 89
imp 11484 89
all 11485
imp 11486 89
imp 11487 8580
imp 11488 89
imp 11489 89
imp 11482 11490
imp 11491 89
imp 11492 89
imp 8487 11493
imp 11494 89
imp 11495 89
all 11496
imp 11497 89
imp 7627 11498
imp 11499 8529
imp 11500 89
imp 7632 1309
* 10424 420
= 11503 0
imp 11504 1309
imp 675 7650
all 11506
all 11507
imp 11508 4200
imp 11509 89
imp 11510 89
imp 415 11511
imp 11512 89
imp 11513 89
all 11514
imp 11515 89
imp 11516 89
all 11517
imp 11518 89
* 10427 506
= 64 11520
imp 11521 89
imp 11519 11522
imp 11523 89
imp 11524 89
all 11525
imp 11526 89
imp 11504 89
imp 11528 7679
imp 7673 11529
imp 11530 89
imp 11527 11531
imp 11532 89
imp 11533 89
imp 11505 11534
imp 11535 89
imp 11536 89
imp 11502 11537
imp 11538 89
imp 11539 89
all 11540
imp 11541 89
imp 7627 11542
imp 7695 2368
imp 11544 89
imp 11543 11545
imp 11546 89
imp 7729 3324
= 11520 0
imp 11549 3324
imp 1246 7747
all 11551
all 11552
imp 11553 5288
imp 11554 89
imp 11555 89
imp 415 11556
imp 11557 89
imp 11558 89
all 11559
imp 11560 89
imp 11561 89
all 11562
imp 11563 89
* 10457 558
= 64 11565
imp 11566 89
imp 11564 11567
imp 11568 89
imp 11569 89
all 11570
imp 11571 89
imp 11549 89
imp 11573 7776
imp 7770 11574
imp 11575 89
imp 11572 11576
imp 11577 89
imp 11578 89
imp 11550 11579
imp 11580 89
imp 11581 89
imp 11548 11582
imp 11583 89
imp 11584 89
all 11585
imp 11586 89
imp 7724 11587
imp 7792 1309
imp 11589 89
imp 11588 11590
imp 11591 89
= 142 8
imp 8709 11593
imp 10726 11594
imp 11592 11595
imp 8032 5168
= 11565 0
imp 11598 5168
imp 1667 8050
all 11600
all 11601
imp 11602 6853
imp 11603 89
imp 11604 89
imp 415 11605
imp 11606 89
imp 11607 89
all 11608
imp 11609 89
imp 11610 89
all 11611
imp 11612 89
* 10808 724
= 64 11614
imp 11615 89
imp 11613 11616
imp 11617 89
imp 11618 89
all 11619
imp 11620 89
imp 11598 89
imp 11622 8079
imp 8073 11623
imp 11624 89
imp 11621 11625
imp 11626 89
imp 11627 89
imp 11599 11628
imp 11629 89
imp 11630 89
imp 11597 11631
imp 11632 89
imp 11633 89
all 11634
imp 11635 89
imp 8027 11636
imp 8095 3324
imp 11638 89
imp 11637 11639
imp 11640 89
imp 10806 2283
imp 8777 10810
imp 11643 89
imp 11644 89
all 11645
imp 11646 89
imp 11647 10819
imp 11648 89
imp 11649 89
imp 11642 11650
imp 11651 89
imp 11652 89
imp 8761 11653
imp 11654 89
imp 11655 89
all 11656
imp 11657 89
imp 8027 11658
imp 11659 8802
imp 11660 89
imp 8064 6321
imp 11662 89
imp 11663 89
all 11664
imp 11665 89
imp 6327 8079
imp 8073 11667
imp 11668 89
imp 11666 11669
imp 11670 89
imp 11671 89
imp 6305 11672
imp 11673 89
imp 11674 89
imp 8033 11675
imp 11676 89
imp 11677 89
all 11678
imp 11679 89
imp 8027 11680
imp 11681 8097
imp 11682 89
= 283 8
imp 11683 11684
imp 11661 11685
imp 11641 11686
all 11687
= 11614 0
imp 11689 2368
* 10884 671
= 64 11691
imp 11692 89
imp 8849 11693
imp 11694 89
imp 11695 89
all 11696
imp 11697 89
imp 11689 89
imp 11699 8206
imp 8200 11700
imp 11701 89
imp 11698 11702
imp 11703 89
imp 11704 89
imp 11690 11705
imp 11706 89
imp 11707 89
imp 8835 11708
imp 11709 89
imp 11710 89
all 11711
imp 11712 89
imp 8154 11713
imp 11714 8871
imp 11715 89
imp 10882 2283
imp 8888 10886
imp 11718 89
imp 11719 89
all 11720
imp 11721 89
imp 11722 10895
imp 11723 89
imp 11724 89
imp 11717 11725
imp 11726 89
imp 11727 89
imp 8874 11728
imp 11729 89
imp 11730 89
all 11731
imp 11732 89
imp 8154 11733
imp 11734 8910
imp 11735 89
imp 8191 6576
imp 11737 89
imp 11738 89
all 11739
imp 11740 89
imp 6582 8206
imp 8200 11742
imp 11743 89
imp 11741 11744
imp 11745 89
imp 11746 89
imp 6560 11747
imp 11748 89
imp 11749 89
imp 8160 11750
imp 11751 89
imp 11752 89
all 11753
imp 11754 89
imp 8154 11755
imp 11756 8224
imp 11757 89
imp 11758 3580
imp 11736 11759
imp 11716 11760
all 11761
all 11762
* 724 142
= 11764 0
imp 11765 89
* 10884 142
= 11767 0
imp 11768 2368
* 1318 671
* 11770 283
= 64 11771
imp 11772 89
imp 10973 11773
imp 11774 89
imp 11775 89
all 11776
imp 11777 89
imp 11768 89
imp 11779 8313
imp 8307 11780
imp 11781 89
imp 11778 11782
imp 11783 89
imp 11784 89
imp 11769 11785
imp 11786 89
imp 11787 89
imp 10959 11788
imp 11789 89
imp 11790 89
all 11791
imp 11792 89
imp 8261 11793
imp 11794 10995
imp 11795 89
= 10884 0
imp 11797 2283
= 64 11770
imp 11799 89
imp 11012 11800
imp 11801 89
imp 11802 89
all 11803
imp 11804 89
imp 11797 89
imp 11806 8313
imp 8307 11807
imp 11808 89
imp 11805 11809
imp 11810 89
imp 11811 89
imp 11798 11812
imp 11813 89
imp 11814 89
imp 10998 11815
imp 11816 89
imp 11817 89
all 11818
imp 11819 89
imp 8261 11820
imp 11821 11034
imp 11822 89
imp 11823 11059
imp 11796 11824
all 11825
all 11826
all 11827
imp 207 11828
imp 10435 11829
spec 11236 11764 11237
spec 11830 283 11831
= 0 11764
= 267 10424
imp 11834 89
all 11835
imp 11836 89
spec 8954 11764 8955
= 267 1242
imp 11839 89
all 11840
imp 11841 89
* 1242 5
= 267 11843
imp 11844 89
all 11845
imp 11846 89
imp 271 11847
imp 11842 11848
spec 627 724 5746
spec 11849 142 11850
mp 8951 11851 11415
mp 11424 11852 11464
mp 11837 11838 11853
= 1 10424
refl 11764
law 11856
subst 11855 11764 0 5746 11857
mp 11833 11854 11858
intro 11859
mp 11766 11832 11860
= 0 283
= 267 420
imp 11863 89
all 11864
imp 11865 89
spec 8954 283 8955
= 5942 1329
imp 11868 89
all 11869
imp 11870 89
+ 1334 558
= 17 11872
imp 11873 89
all 11874
imp 11875 89
imp 11876 89
imp 11871 11877
imp 11878 89
imp 11879 89
imp 1325 11880
imp 11881 89
imp 11882 89
imp 415 11883
imp 11884 89
imp 11885 89
all 11886
imp 11887 89
imp 11888 89
all 11889
imp 11890 89
imp 6222 10744
imp 11892 89
imp 11893 89
imp 415 11894
imp 11895 89
imp 11896 89
all 11897
imp 11898 89
imp 11899 89
all 11900
imp 11901 89
imp 11902 271
spec 1886 671 5746
spec 11903 283 11904
mp 11891 11905 5746
mp 11866 11867 11906
refl 283
law 11908
subst 3597 283 0 5746 11909
mp 11862 11907 11910
intro 11911
mp 3325 11861 11912
spec 11763 127 11913
spec 11688 1 11914
spec 11596 17 11915
imp 1621 3324
imp 11564 3977
imp 11918 89
imp 11919 89
all 11920
imp 11921 89
imp 3504 7776
imp 7770 11923
imp 11924 89
imp 11922 11925
imp 11926 89
imp 11927 89
imp 11917 11928
imp 11929 89
imp 11930 89
imp 11548 11931
imp 11932 89
imp 11933 89
all 11934
imp 11935 89
imp 7724 11936
imp 11937 11590
imp 11938 89
* 11764 283
= 1 11503
+ 1363 1318
= 184 11942
imp 11943 89
all 11944
imp 11945 89
imp 11946 691
all 11947
all 11948
+ 671 1326
s 11950
* 11951 5
s 11952
= 5250 11953
imp 11954 89
all 11955
imp 11956 89
* 1 11953
+ 11958 724
= 17 11959
imp 11960 89
all 11961
imp 11962 89
imp 11963 89
imp 11957 11964
imp 11965 89
imp 11966 89
imp 11949 11967
imp 11968 89
imp 11969 89
imp 415 11970
imp 11971 89
imp 11972 89
all 11973
imp 11974 89
imp 11975 89
all 11976
imp 11977 89
+ 558 1242
s 11979
+ 11980 1
= 11981 1242
imp 11982 89
all 11983
imp 11984 89
imp 11985 6559
= 5315 11979
imp 11987 89
all 11988
imp 11989 89
+ 1242 1355
= 9540 11991
+ 5321 6941
= 184 11993
imp 11994 89
all 11995
imp 11996 89
imp 11997 691
all 11998
all 11999
+ 1355 6416
s 12001
* 12002 5
s 12003
= 695 12004
imp 12005 89
all 12006
imp 12007 89
* 1 12004
+ 12009 283
= 17 12010
imp 12011 89
all 12012
imp 12013 89
imp 12014 89
imp 12008 12015
imp 12016 89
imp 12017 89
imp 12000 12018
imp 12019 89
imp 12020 89
imp 415 12021
imp 12022 89
imp 12023 89
all 12024
imp 12025 89
imp 12026 89
all 12027
imp 12028 89
imp 12029 11252
imp 12030 89
imp 12031 89
imp 11992 12032
imp 12033 89
imp 12034 89
all 12035
imp 12036 89
imp 12037 89
all 12038
imp 12039 89
imp 12040 89
all 12041
imp 12042 89
imp 12043 89
all 12044
imp 12045 89
imp 11990 12046
imp 12047 89
imp 11986 12048
imp 12049 89
+ 724 1363
s 12051
+ 12052 1
= 12053 1363
imp 12054 89
all 12055
imp 12056 89
imp 12057 6790
= 6487 12051
imp 12059 89
all 12060
imp 12061 89
= 9633 11942
+ 6416 7091
= 184 12064
imp 12065 89
all 12066
imp 12067 89
imp 12068 691
all 12069
all 12070
+ 1318 6647
s 12072
* 12073 5
s 12074
= 695 12075
imp 12076 89
all 12077
imp 12078 89
* 1 12075
+ 12080 283
= 17 12081
imp 12082 89
all 12083
imp 12084 89
imp 12085 89
imp 12079 12086
imp 12087 89
imp 12088 89
imp 12071 12089
imp 12090 89
imp 12091 89
imp 415 12092
imp 12093 89
imp 12094 89
all 12095
imp 12096 89
imp 12097 89
all 12098
imp 12099 89
* 59 1355
= 12101 17
imp 12102 89
imp 793 12103
imp 12104 89
imp 12105 89
imp 9680 12106
imp 12107 89
imp 12108 89
imp 12100 12109
imp 12110 89
imp 12111 89
imp 12063 12112
imp 12113 89
imp 12114 89
all 12115
imp 12116 89
imp 12117 89
all 12118
imp 12119 89
imp 12120 89
all 12121
imp 12122 89
imp 12123 89
all 12124
imp 12125 89
imp 12062 12126
imp 12127 89
imp 12058 12128
imp 12129 89
= 5942 1638
imp 12131 89
all 12132
imp 12133 89
+ 1643 558
= 17 12135
imp 12136 89
all 12137
imp 12138 89
imp 12139 89
imp 12134 12140
imp 12141 89
imp 12142 89
imp 1635 12143
imp 12144 89
imp 12145 89
imp 415 12146
imp 12147 89
imp 12148 89
all 12149
imp 12150 89
imp 12151 89
all 12152
imp 12153 89
= 5250 6225
imp 12155 89
all 12156
imp 12157 89
+ 6230 724
= 17 12159
imp 12160 89
all 12161
imp 12162 89
imp 12163 89
imp 12158 12164
imp 12165 89
imp 12166 89
imp 6222 12167
imp 12168 89
imp 12169 89
imp 415 12170
imp 12171 89
imp 12172 89
all 12173
imp 12174 89
imp 12175 89
all 12176
imp 12177 89
+ 1326 5321
= 184 12179
imp 12180 89
all 12181
imp 12182 89
imp 12183 691
all 12184
all 12185
s 11991
* 12187 5
s 12188
= 444 12189
imp 12190 89
all 12191
imp 12192 89
* 1 12189
+ 12194 127
= 17 12195
imp 12196 89
all 12197
imp 12198 89
imp 12199 89
imp 12193 12200
imp 12201 89
imp 12202 89
imp 12186 12203
imp 12204 89
imp 12205 89
imp 415 12206
imp 12207 89
imp 12208 89
all 12209
imp 12210 89
imp 12211 89
all 12212
imp 12213 89
= 11503 1
imp 12214 12215
imp 12178 12216
imp 12154 12217
imp 12130 12218
+ 11951 1
= 12220 1326
imp 12221 89
all 12222
imp 12223 89
imp 12224 7574
= 6718 11950
imp 12226 89
all 12227
imp 12228 89
+ 5321 127
= 12230 12179
+ 6647 7634
= 184 12232
imp 12233 89
all 12234
imp 12235 89
imp 12236 691
all 12237
all 12238
s 11993
* 12240 5
s 12241
= 695 12242
imp 12243 89
all 12244
imp 12245 89
* 1 12242
+ 12247 283
= 17 12248
imp 12249 89
all 12250
imp 12251 89
imp 12252 89
imp 12246 12253
imp 12254 89
imp 12255 89
imp 12239 12256
imp 12257 89
imp 12258 89
imp 415 12259
imp 12260 89
imp 12261 89
all 12262
imp 12263 89
imp 12264 89
all 12265
imp 12266 89
= 282 11293
imp 12268 89
all 12269
imp 12270 89
+ 11298 142
= 17 12272
imp 12273 89
all 12274
imp 12275 89
imp 12276 89
imp 12271 12277
imp 12278 89
imp 12279 89
imp 11290 12280
imp 12281 89
imp 12282 89
imp 415 12283
imp 12284 89
imp 12285 89
all 12286
imp 12287 89
imp 12288 89
all 12289
imp 12290 89
* 59 1318
= 12292 17
imp 12293 89
imp 793 12294
imp 12295 89
imp 12296 89
imp 12291 12297
imp 12298 89
imp 12299 89
imp 12267 12300
imp 12301 89
imp 12302 89
imp 12231 12303
imp 12304 89
imp 12305 89
all 12306
imp 12307 89
imp 12308 89
all 12309
imp 12310 89
imp 12311 89
all 12312
imp 12313 89
imp 12314 89
all 12315
imp 12316 89
imp 12229 12317
imp 12318 89
imp 12225 12319
imp 12320 89
= 5250 1366
imp 12322 89
all 12323
imp 12324 89
+ 1371 724
= 17 12326
imp 12327 89
all 12328
imp 12329 89
imp 12330 89
imp 12325 12331
imp 12332 89
imp 12333 89
imp 1362 12334
imp 12335 89
imp 12336 89
imp 415 12337
imp 12338 89
imp 12339 89
all 12340
imp 12341 89
imp 12342 89
all 12343
imp 12344 89
= 184 12001
imp 12346 89
all 12347
imp 12348 89
imp 12349 691
all 12350
all 12351
s 11942
* 12353 5
s 12354
= 444 12355
imp 12356 89
all 12357
imp 12358 89
* 1 12355
+ 12360 127
= 17 12361
imp 12362 89
all 12363
imp 12364 89
imp 12365 89
imp 12359 12366
imp 12367 89
imp 12368 89
imp 12352 12369
imp 12370 89
imp 12371 89
imp 415 12372
imp 12373 89
imp 12374 89
all 12375
imp 12376 89
imp 12377 89
all 12378
imp 12379 89
* 10427 5
= 12381 1
imp 12380 12382
imp 6451 12383
imp 12345 12384
imp 12321 12385
all 12386
+ 12187 1
= 12388 1355
imp 12389 89
all 12390
imp 12391 89
imp 12392 8533
= 6935 11991
imp 12394 89
all 12395
imp 12396 89
+ 6416 127
= 12398 12001
+ 6941 7731
= 184 12400
imp 12401 89
all 12402
imp 12403 89
imp 12404 691
all 12405
all 12406
s 12064
* 12408 5
s 12409
= 695 12410
imp 12411 89
all 12412
imp 12413 89
* 1 12410
+ 12415 283
= 17 12416
imp 12417 89
all 12418
imp 12419 89
imp 12420 89
imp 12414 12421
imp 12422 89
imp 12423 89
imp 12407 12424
imp 12425 89
imp 12426 89
imp 415 12427
imp 12428 89
imp 12429 89
all 12430
imp 12431 89
imp 12432 89
all 12433
imp 12434 89
= 282 11361
imp 12436 89
all 12437
imp 12438 89
+ 11366 142
= 17 12440
imp 12441 89
all 12442
imp 12443 89
imp 12444 89
imp 12439 12445
imp 12446 89
imp 12447 89
imp 11358 12448
imp 12449 89
imp 12450 89
imp 415 12451
imp 12452 89
imp 12453 89
all 12454
imp 12455 89
imp 12456 89
all 12457
imp 12458 89
* 59 5321
= 12460 17
imp 12461 89
imp 793 12462
imp 12463 89
imp 12464 89
imp 12459 12465
imp 12466 89
imp 12467 89
imp 12435 12468
imp 12469 89
imp 12470 89
imp 12399 12471
imp 12472 89
imp 12473 89
all 12474
imp 12475 89
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
all 12480
imp 12481 89
imp 12482 89
all 12483
imp 12484 89
imp 12397 12485
imp 12486 89
imp 12393 12487
imp 12488 89
= 184 12072
imp 12490 89
all 12491
imp 12492 89
imp 12493 691
all 12494
all 12495
s 12179
* 12497 5
s 12498
= 444 12499
imp 12500 89
all 12501
imp 12502 89
* 1 12499
+ 12504 127
= 17 12505
imp 12506 89
all 12507
imp 12508 89
imp 12509 89
imp 12503 12510
imp 12511 89
imp 12512 89
imp 12496 12513
imp 12514 89
imp 12515 89
imp 415 12516
imp 12517 89
imp 12518 89
all 12519
imp 12520 89
imp 12521 89
all 12522
imp 12523 89
* 1363 17
* 12525 5
= 12526 1
imp 12524 12527
imp 6682 12528
imp 1354 12529
imp 12489 12530
all 12531
all 12532
+ 12353 1
= 12534 1318
imp 12535 89
all 12536
imp 12537 89
imp 12538 2368
= 7085 11942
imp 12540 89
all 12541
imp 12542 89
+ 6647 127
= 12544 12072
+ 7091 8034
= 184 12546
imp 12547 89
all 12548
imp 12549 89
imp 12550 691
all 12551
all 12552
s 12232
* 12554 5
s 12555
= 695 12556
imp 12557 89
all 12558
imp 12559 89
* 1 12556
+ 12561 283
= 17 12562
imp 12563 89
all 12564
imp 12565 89
imp 12566 89
imp 12560 12567
imp 12568 89
imp 12569 89
imp 12553 12570
imp 12571 89
imp 12572 89
imp 415 12573
imp 12574 89
imp 12575 89
all 12576
imp 12577 89
imp 12578 89
all 12579
imp 12580 89
= 184 8034
imp 12582 89
all 12583
imp 12584 89
imp 12585 691
all 12586
all 12587
s 7634
* 12589 5
s 12590
= 282 12591
imp 12592 89
all 12593
imp 12594 89
* 1 12591
+ 12596 142
= 17 12597
imp 12598 89
all 12599
imp 12600 89
imp 12601 89
imp 12595 12602
imp 12603 89
imp 12604 89
imp 12588 12605
imp 12606 89
imp 12607 89
imp 415 12608
imp 12609 89
imp 12610 89
all 12611
imp 12612 89
imp 12613 89
all 12614
imp 12615 89
imp 12616 3844
imp 12617 89
imp 12618 89
imp 12581 12619
imp 12620 89
imp 12621 89
imp 12545 12622
imp 12623 89
imp 12624 89
all 12625
imp 12626 89
imp 12627 89
all 12628
imp 12629 89
imp 12630 89
all 12631
imp 12632 89
imp 12633 89
all 12634
imp 12635 89
imp 12543 12636
imp 12637 89
imp 12539 12638
imp 12639 89
= 444 12004
imp 12641 89
all 12642
imp 12643 89
+ 12009 127
= 17 12645
imp 12646 89
all 12647
imp 12648 89
imp 12649 89
imp 12644 12650
imp 12651 89
imp 12652 89
imp 12000 12653
imp 12654 89
imp 12655 89
imp 415 12656
imp 12657 89
imp 12658 89
all 12659
imp 12660 89
imp 12661 89
all 12662
imp 12663 89
imp 12664 3907
imp 9592 12665
imp 6415 12666
imp 12640 12667
all 12668
all 12669
all 12670
+ 1326 283
s 12672
+ 12673 1
= 12674 283
imp 12675 89
all 12676
imp 12677 89
imp 12678 2368
= 2638 12672
imp 12680 89
all 12681
imp 12682 89
+ 5321 558
= 3776 12684
+ 7634 1326
= 184 12686
imp 12687 89
all 12688
imp 12689 89
imp 12690 691
all 12691
all 12692
+ 6941 1242
s 12694
* 12695 5
s 12696
= 695 12697
imp 12698 89
all 12699
imp 12700 89
* 1 12697
+ 12702 283
= 17 12703
imp 12704 89
all 12705
imp 12706 89
imp 12707 89
imp 12701 12708
imp 12709 89
imp 12710 89
imp 12693 12711
imp 12712 89
imp 12713 89
imp 415 12714
imp 12715 89
imp 12716 89
all 12717
imp 12718 89
imp 12719 89
all 12720
imp 12721 89
imp 12722 3847
imp 12723 89
imp 12724 89
imp 12685 12725
imp 12726 89
imp 12727 89
all 12728
imp 12729 89
imp 12730 89
all 12731
imp 12732 89
imp 12733 89
all 12734
imp 12735 89
imp 12736 89
all 12737
imp 12738 89
imp 12683 12739
imp 12740 89
imp 12679 12741
imp 12742 89
+ 6416 724
= 184 12744
imp 12745 89
all 12746
imp 12747 89
imp 12748 691
all 12749
all 12750
+ 1318 506
s 12752
* 12753 5
s 12754
= 444 12755
imp 12756 89
all 12757
imp 12758 89
* 1 12755
+ 12760 127
= 17 12761
imp 12762 89
all 12763
imp 12764 89
imp 12765 89
imp 12759 12766
imp 12767 89
imp 12768 89
imp 12751 12769
imp 12770 89
imp 12771 89
imp 415 12772
imp 12773 89
imp 12774 89
all 12775
imp 12776 89
imp 12777 89
all 12778
imp 12779 89
imp 12780 3907
imp 759 12781
imp 7961 12782
imp 12743 12783
all 12784
all 12785
all 12786
all 12787
spec 3916 506 5746
spec 12788 671 12789
spec 12671 724 12790
spec 12533 142 12791
spec 12387 283 12792
spec 12219 420 12793
= 7 1363
imp 12795 89
all 12796
imp 12797 89
imp 12798 6790
= 9633 142
imp 1465 12109
imp 12801 89
imp 12802 89
imp 12800 12803
imp 12804 89
imp 12805 89
all 12806
imp 12807 89
imp 12808 89
all 12809
imp 12810 89
imp 12811 89
all 12812
imp 12813 89
imp 12814 89
all 12815
imp 12816 89
imp 8405 12817
imp 12818 89
imp 12799 12819
imp 12820 89
+ 506 671
= 1363 1
+ 671 506
+ 1 1242
= 5315 12825
spec 15 671 5746
spec 12826 506 12827
+ 1242 558
= 1 12829
refl 12824
law 12831
subst 12830 12824 1242 5746 12832
subst 12823 12824 12822 12828 12833
subst 12821 1242 12822 12834 5746
mp 12050 12794 12835
mp 11449 12836 5746
mp 11891 12837 5746
imp 1039 691
all 12839
all 12840
s 3658
= 6356 12842
imp 12843 89
all 12844
imp 12845 89
* 1 12842
+ 12847 671
= 17 12848
imp 12849 89
all 12850
imp 12851 89
imp 12852 89
imp 12846 12853
imp 12854 89
imp 12855 89
imp 12841 12856
imp 12857 89
imp 12858 89
imp 415 12859
imp 12860 89
imp 12861 89
all 12862
imp 12863 89
imp 12864 89
all 12865
imp 12866 89
subst 12867 1242 12822 12834 5746
mp 11978 12838 12868
refl 11940
law 12870
subst 11941 11940 420 12869 12871
subst 11939 420 11940 12872 5746
mp 11547 11916 12873
mp 10452 12874 5746
mp 11501 12875 5746
subst 10575 42 10566 11481 12876
subst 3744 127 10566 12877 9067
mp 10570 10574 12878
mp 10535 10569 12879
= 253 10496
imp 12881 89
all 12882
imp 12883 89
= 143 246
imp 12885 89
all 12886
imp 12887 89
= 2638 669
imp 12889 89
all 12890
imp 12891 89
= 5717 5
imp 12893 89
all 12894
imp 12895 89
imp 12896 10545
imp 12892 12897
= 1311 17
imp 12899 89
all 12900
imp 12901 89
imp 123 8367
imp 12902 12903
all 12904
spec 140 127 5746
spec 12905 18 12906
spec 12898 10552 12907
= 127 18
imp 10575 10545
spec 125 127 5746
spec 12910 18 12911
imp 8615 3977
imp 12913 89
imp 12914 89
all 12915
imp 12916 89
imp 12917 11925
imp 12918 89
imp 12919 89
imp 4124 12920
imp 12921 89
imp 12922 89
imp 8599 12923
imp 12924 89
imp 12925 89
all 12926
imp 12927 89
imp 7724 12928
imp 12929 8641
imp 12930 89
imp 12931 89
imp 11460 12932
imp 12933 89
imp 12934 89
all 12935
imp 12936 89
imp 7729 1309
imp 675 7747
all 12939
all 12940
imp 12941 4200
imp 12942 89
imp 12943 89
imp 415 12944
imp 12945 89
imp 12946 89
all 12947
imp 12948 89
imp 12949 89
all 12950
imp 12951 89
imp 12952 3977
imp 12953 89
imp 12954 89
all 12955
imp 12956 89
imp 12957 11925
imp 12958 89
imp 12959 89
imp 4220 12960
imp 12961 89
imp 12962 89
imp 12938 12963
imp 12964 89
imp 12965 89
all 12966
imp 12967 89
imp 7724 12968
imp 7792 2368
imp 12970 89
imp 12969 12971
imp 12972 89
imp 12973 89
imp 11902 12974
imp 12975 89
imp 12976 89
all 12977
imp 12978 89
imp 6423 8390
imp 12980 89
imp 12981 89
imp 415 12982
imp 12983 89
imp 12984 89
all 12985
imp 12986 89
imp 12987 89
all 12988
imp 12989 89
imp 11939 89
imp 12990 12991
imp 12992 89
imp 12993 89
all 12994
imp 12995 89
= 12824 1242
= 1636 1363
+ 6424 1
= 12999 6657
imp 13000 89
all 13001
imp 13002 89
+ 6662 1318
= 17 13004
imp 13005 89
all 13006
imp 13007 89
imp 13008 89
imp 13003 13009
imp 13010 89
imp 13011 89
imp 7605 13012
imp 13013 89
imp 13014 89
imp 415 13015
imp 13016 89
imp 13017 89
all 13018
imp 13019 89
imp 13020 89
all 13021
imp 13022 89
+ 6655 1
= 13024 8118
imp 13025 89
all 13026
imp 13027 89
+ 8123 5321
= 17 13029
imp 13030 89
all 13031
imp 13032 89
imp 13033 89
imp 13028 13034
imp 13035 89
imp 13036 89
imp 8115 13037
imp 13038 89
imp 13039 89
imp 415 13040
imp 13041 89
imp 13042 89
all 13043
imp 13044 89
imp 13045 89
all 13046
imp 13047 89
= 1364 1326
= 12829 1363
= 444 6657
imp 13051 89
all 13052
imp 13053 89
+ 6662 127
= 17 13055
imp 13056 89
all 13057
imp 13058 89
imp 13059 89
imp 13054 13060
imp 13061 89
imp 13062 89
imp 6654 13063
imp 13064 89
imp 13065 89
imp 415 13066
imp 13067 89
imp 13068 89
all 13069
imp 13070 89
imp 13071 89
all 13072
imp 13073 89
imp 1621 5168
imp 11613 3977
imp 13076 89
imp 13077 89
all 13078
imp 13079 89
imp 3504 8079
imp 8073 13081
imp 13082 89
imp 13080 13083
imp 13084 89
imp 13085 89
imp 13075 13086
imp 13087 89
imp 13088 89
imp 11597 13089
imp 13090 89
imp 13091 89
all 13092
imp 13093 89
imp 8027 13094
imp 13095 11639
imp 13096 89
imp 13097 89
imp 13074 13098
imp 13099 89
imp 13100 89
all 13101
imp 13102 89
imp 8032 3324
imp 1246 8050
all 13105
all 13106
imp 13107 5288
imp 13108 89
imp 13109 89
imp 415 13110
imp 13111 89
imp 13112 89
all 13113
imp 13114 89
imp 13115 89
all 13116
imp 13117 89
imp 13118 3977
imp 13119 89
imp 13120 89
all 13121
imp 13122 89
imp 13123 13083
imp 13124 89
imp 13125 89
imp 11917 13126
imp 13127 89
imp 13128 89
imp 13104 13129
imp 13130 89
imp 13131 89
all 13132
imp 13133 89
imp 8027 13134
imp 8095 1309
imp 13136 89
imp 13135 13137
imp 13138 89
imp 13139 89
imp 12990 13140
imp 13141 89
imp 13142 89
all 13143
imp 13144 89
imp 1362 9136
imp 13146 89
imp 13147 89
imp 415 13148
imp 13149 89
imp 13150 89
all 13151
imp 13152 89
imp 13153 89
all 13154
imp 13155 89
imp 8777 3977
imp 13157 89
imp 13158 89
all 13159
imp 13160 89
imp 13161 13083
imp 13162 89
imp 13163 89
imp 3964 13164
imp 13165 89
imp 13166 89
imp 8761 13167
imp 13168 89
imp 13169 89
all 13170
imp 13171 89
imp 8027 13172
imp 13173 8802
imp 13174 89
imp 13175 89
imp 13156 13176
imp 13177 89
imp 13178 89
all 13179
imp 13180 89
= 142 128
imp 13181 13182
imp 13145 13183
imp 13103 13184
imp 13050 13185
imp 13049 13186
imp 13048 13187
imp 9649 7650
all 13189
all 13190
+ 8116 1
= 13192 9655
imp 13193 89
all 13194
imp 13195 89
+ 9660 6416
= 17 13197
imp 13198 89
all 13199
imp 13200 89
imp 13201 89
imp 13196 13202
imp 13203 89
imp 13204 89
imp 13191 13205
imp 13206 89
imp 13207 89
imp 415 13208
imp 13209 89
imp 13210 89
all 13211
imp 13212 89
imp 13213 89
all 13214
imp 13215 89
= 1327 1355
+ 1363 724
= 13218 1326
= 444 8118
imp 13220 89
all 13221
imp 13222 89
+ 8123 127
= 17 13224
imp 13225 89
all 13226
imp 13227 89
imp 13228 89
imp 13223 13229
imp 13230 89
imp 13231 89
imp 9568 13232
imp 13233 89
imp 13234 89
imp 415 13235
imp 13236 89
imp 13237 89
all 13238
imp 13239 89
imp 13240 89
all 13241
imp 13242 89
imp 8159 6130
imp 1621 6130
imp 1632 8177
all 13246
all 13247
imp 13248 6883
imp 13249 89
imp 13250 89
imp 415 13251
imp 13252 89
imp 13253 89
all 13254
imp 13255 89
imp 13256 89
all 13257
imp 13258 89
imp 13259 3977
imp 13260 89
imp 13261 89
all 13262
imp 13263 89
imp 3504 8206
imp 8200 13265
imp 13266 89
imp 13264 13267
imp 13268 89
imp 13269 89
imp 13245 13270
imp 13271 89
imp 13272 89
imp 13244 13273
imp 13274 89
imp 13275 89
all 13276
imp 13277 89
imp 8154 13278
imp 8222 5168
imp 13280 89
imp 13279 13281
imp 13282 89
imp 13283 89
imp 13243 13284
imp 13285 89
imp 13286 89
all 13287
imp 13288 89
imp 8849 3977
imp 13290 89
imp 13291 89
all 13292
imp 13293 89
imp 13294 13267
imp 13295 89
imp 13296 89
imp 4124 13297
imp 13298 89
imp 13299 89
imp 8835 13300
imp 13301 89
imp 13302 89
all 13303
imp 13304 89
imp 8154 13305
imp 13306 8871
imp 13307 89
imp 13308 89
imp 13074 13309
imp 13310 89
imp 13311 89
all 13312
imp 13313 89
imp 1325 9246
imp 13315 89
imp 13316 89
imp 415 13317
imp 13318 89
imp 13319 89
all 13320
imp 13321 89
imp 13322 89
all 13323
imp 13324 89
imp 8888 3977
imp 13326 89
imp 13327 89
all 13328
imp 13329 89
imp 13330 13267
imp 13331 89
imp 13332 89
imp 3964 13333
imp 13334 89
imp 13335 89
imp 8874 13336
imp 13337 89
imp 13338 89
all 13339
imp 13340 89
imp 8154 13341
imp 13342 8910
imp 13343 89
imp 13344 89
imp 13325 13345
imp 13346 89
imp 13347 89
all 13348
imp 13349 89
imp 13350 11684
imp 13314 13351
imp 13289 13352
imp 13219 13353
imp 13217 13354
imp 13216 13355
all 13356
imp 11287 7747
all 13358
all 13359
+ 9653 1
= 13361 11293
imp 13362 89
all 13363
imp 13364 89
+ 11298 6647
= 17 13366
imp 13367 89
all 13368
imp 13369 89
imp 13370 89
imp 13365 13371
imp 13372 89
imp 13373 89
imp 13360 13374
imp 13375 89
imp 13376 89
imp 415 13377
imp 13378 89
imp 13379 89
all 13380
imp 13381 89
imp 13382 89
all 13383
imp 13384 89
= 6223 1318
+ 1326 671
= 13387 1355
= 444 9655
imp 13389 89
all 13390
imp 13391 89
+ 9660 127
= 17 13393
imp 13394 89
all 13395
imp 13396 89
imp 13397 89
imp 13392 13398
imp 13399 89
imp 13400 89
imp 9652 13401
imp 13402 89
imp 13403 89
imp 415 13404
imp 13405 89
imp 13406 89
all 13407
imp 13408 89
imp 13409 89
all 13410
imp 13411 89
imp 8266 1309
imp 675 8284
all 13414
all 13415
imp 13416 4200
imp 13417 89
imp 13418 89
imp 415 13419
imp 13420 89
imp 13421 89
all 13422
imp 13423 89
imp 13424 89
all 13425
imp 13426 89
imp 13427 3977
imp 13428 89
imp 13429 89
all 13430
imp 13431 89
imp 3504 8313
imp 8307 13433
imp 13434 89
imp 13432 13435
imp 13436 89
imp 13437 89
imp 4220 13438
imp 13439 89
imp 13440 89
imp 13413 13441
imp 13442 89
imp 13443 89
all 13444
imp 13445 89
imp 8261 13446
imp 8329 2368
imp 13448 89
imp 13447 13449
imp 13450 89
imp 13451 89
imp 13412 13452
imp 13453 89
imp 13454 89
all 13455
imp 13456 89
imp 10973 3977
imp 13458 89
imp 13459 89
all 13460
imp 13461 89
imp 13462 13435
imp 13463 89
imp 13464 89
imp 4124 13465
imp 13466 89
imp 13467 89
imp 10959 13468
imp 13469 89
imp 13470 89
all 13471
imp 13472 89
imp 8261 13473
imp 13474 10995
imp 13475 89
imp 13476 89
imp 13243 13477
imp 13478 89
imp 13479 89
all 13480
imp 13481 89
imp 11012 3977
imp 13483 89
imp 13484 89
all 13485
imp 13486 89
imp 13487 13435
imp 13488 89
imp 13489 89
imp 3964 13490
imp 13491 89
imp 13492 89
imp 10998 13493
imp 13494 89
imp 13495 89
all 13496
imp 13497 89
imp 8261 13498
imp 13499 11034
imp 13500 89
imp 13501 89
imp 11902 13502
imp 13503 89
imp 13504 89
all 13505
imp 13506 89
imp 13507 3580
imp 13482 13508
imp 13457 13509
imp 13388 13510
imp 13386 13511
imp 13385 13512
all 13513
all 13514
imp 11355 8050
all 13516
all 13517
+ 11291 1
= 13519 11361
imp 13520 89
all 13521
imp 13522 89
+ 11366 6941
= 17 13524
imp 13525 89
all 13526
imp 13527 89
imp 13528 89
imp 13523 13529
imp 13530 89
imp 13531 89
imp 13518 13532
imp 13533 89
imp 13534 89
imp 415 13535
imp 13536 89
imp 13537 89
all 13538
imp 13539 89
imp 13540 89
all 13541
imp 13542 89
= 6424 5321
= 444 11293
imp 13545 89
all 13546
imp 13547 89
+ 11298 127
= 17 13549
imp 13550 89
all 13551
imp 13552 89
imp 13553 89
imp 13548 13554
imp 13555 89
imp 13556 89
imp 11290 13557
imp 13558 89
imp 13559 89
imp 415 13560
imp 13561 89
imp 13562 89
all 13563
imp 13564 89
imp 13565 89
all 13566
imp 13567 89
imp 11082 1309
imp 675 11100
all 13570
all 13571
imp 13572 4200
imp 13573 89
imp 13574 89
imp 415 13575
imp 13576 89
imp 13577 89
all 13578
imp 13579 89
imp 13580 89
all 13581
imp 13582 89
imp 13583 3977
imp 13584 89
imp 13585 89
all 13586
imp 13587 89
imp 3504 11129
imp 11123 13589
imp 13590 89
imp 13588 13591
imp 13592 89
imp 13593 89
imp 4220 13594
imp 13595 89
imp 13596 89
imp 13569 13597
imp 13598 89
imp 13599 89
all 13600
imp 13601 89
imp 11077 13602
imp 11145 2368
imp 13604 89
imp 13603 13605
imp 13606 89
imp 13607 89
imp 13568 13608
imp 13609 89
imp 13610 89
all 13611
imp 13612 89
imp 11114 3977
imp 13614 89
imp 13615 89
all 13616
imp 13617 89
imp 13618 13591
imp 13619 89
imp 13620 89
imp 4124 13621
imp 13622 89
imp 13623 89
imp 11083 13624
imp 13625 89
imp 13626 89
all 13627
imp 13628 89
imp 11077 13629
imp 13630 11147
imp 13631 89
imp 13632 89
imp 13412 13633
imp 13634 89
imp 13635 89
all 13636
imp 13637 89
imp 11164 3977
imp 13639 89
imp 13640 89
all 13641
imp 13642 89
imp 13643 13591
imp 13644 89
imp 13645 89
imp 3964 13646
imp 13647 89
imp 13648 89
imp 11150 13649
imp 13650 89
imp 13651 89
all 13652
imp 13653 89
imp 11077 13654
imp 13655 11186
imp 13656 89
imp 13657 89
imp 4122 13658
imp 13659 89
imp 13660 89
all 13661
imp 13662 89
imp 13663 3580
imp 13638 13664
imp 13613 13665
imp 11249 13666
imp 13544 13667
imp 13543 13668
all 13669
all 13670
all 13671
imp 12585 8177
all 13673
all 13674
+ 11359 1
= 13676 12591
imp 13677 89
all 13678
imp 13679 89
+ 12596 7091
= 17 13681
imp 13682 89
all 13683
imp 13684 89
imp 13685 89
imp 13680 13686
imp 13687 89
imp 13688 89
imp 13675 13689
imp 13690 89
imp 13691 89
imp 415 13692
imp 13693 89
imp 13694 89
all 13695
imp 13696 89
imp 13697 89
all 13698
imp 13699 89
= 6655 6416
= 669 5321
= 444 11361
imp 13703 89
all 13704
imp 13705 89
+ 11366 127
= 17 13707
imp 13708 89
all 13709
imp 13710 89
imp 13711 89
imp 13706 13712
imp 13713 89
imp 13714 89
imp 11358 13715
imp 13716 89
imp 13717 89
imp 415 13718
imp 13719 89
imp 13720 89
all 13721
imp 13722 89
imp 13723 89
all 13724
imp 13725 89
= 59 7731
imp 13727 89
all 13728
imp 13729 89
= 1 7634
imp 2356 13731
imp 13730 13732
all 13733
imp 13734 89
imp 11123 13735
imp 13736 89
+ 7731 1
= 13738 51
imp 13739 89
all 13740
imp 13741 89
imp 13742 1309
v n27
* 5 13744
s 13745
+ 13746 1
= 13747 426
imp 13748 89
all 13749
imp 13750 89
+ 431 13745
= 142 13752
imp 13753 89
all 13754
imp 13755 89
imp 13756 89
imp 13751 13757
imp 13758 89
imp 350 13759
imp 675 13760
all 13761
all 13762
imp 13763 4200
imp 13764 89
imp 13765 89
imp 415 13766
imp 13767 89
imp 13768 89
all 13769
imp 13770 89
imp 13771 89
all 13772
imp 13773 89
imp 13774 3977
imp 13775 89
imp 13776 89
all 13777
imp 13778 89
= 400 7731
imp 13780 89
all 13781
imp 13782 89
* 7731 1
= 13784 5
imp 13785 89
all 13786
imp 13787 89
imp 13788 89
imp 3504 13789
imp 13783 13790
imp 13791 89
imp 13779 13792
imp 13793 89
imp 13794 89
imp 4220 13795
imp 13796 89
imp 13797 89
imp 13743 13798
imp 13799 89
imp 13800 89
all 13801
imp 13802 89
imp 13737 13803
imp 13737 89
imp 13805 2368
imp 13806 89
imp 13804 13807
imp 13808 89
imp 13809 89
imp 13726 13810
imp 13811 89
imp 13812 89
all 13813
imp 13814 89
imp 13742 2368
imp 728 13760
all 13817
all 13818
imp 13819 2606
imp 13820 89
imp 13821 89
imp 415 13822
imp 13823 89
imp 13824 89
all 13825
imp 13826 89
imp 13827 89
all 13828
imp 13829 89
imp 13830 3977
imp 13831 89
imp 13832 89
all 13833
imp 13834 89
imp 13835 13792
imp 13836 89
imp 13837 89
imp 4124 13838
imp 13839 89
imp 13840 89
imp 13816 13841
imp 13842 89
imp 13843 89
all 13844
imp 13845 89
imp 13737 13846
imp 13805 2283
imp 13848 89
imp 13847 13849
imp 13850 89
imp 13851 89
imp 4211 13852
imp 13853 89
imp 13854 89
all 13855
imp 13856 89
imp 13742 2283
imp 763 13760
all 13859
all 13860
imp 13861 782
imp 13862 89
imp 13863 89
imp 415 13864
imp 13865 89
imp 13866 89
all 13867
imp 13868 89
imp 13869 89
all 13870
imp 13871 89
imp 13872 3977
imp 13873 89
imp 13874 89
all 13875
imp 13876 89
imp 13877 13792
imp 13878 89
imp 13879 89
imp 3964 13880
imp 13881 89
imp 13882 89
imp 13858 13883
imp 13884 89
imp 13885 89
all 13886
imp 13887 89
imp 13737 13888
imp 13805 1621
imp 13890 89
imp 13889 13891
imp 13892 89
imp 13893 89
imp 4122 13894
imp 13895 89
imp 13896 89
all 13897
imp 13898 89
imp 13899 3580
imp 13857 13900
imp 13815 13901
imp 13702 13902
imp 13701 13903
imp 13700 13904
all 13905
all 13906
all 13907
all 13908
= 184 8161
imp 13910 89
all 13911
imp 13912 89
imp 13913 8284
all 13914
all 13915
+ 12589 1
s 7731
* 13918 5
s 13919
= 13917 13920
imp 13921 89
all 13922
imp 13923 89
* 1 13920
+ 13925 7634
= 17 13926
imp 13927 89
all 13928
imp 13929 89
imp 13930 89
imp 13924 13931
imp 13932 89
imp 13933 89
imp 13916 13934
imp 13935 89
imp 13936 89
imp 415 13937
imp 13938 89
imp 13939 89
all 13940
imp 13941 89
imp 13942 89
all 13943
imp 13944 89
= 284 6647
= 59 8034
imp 13947 89
all 13948
imp 13949 89
= 1 7731
imp 2356 13951
imp 13950 13952
all 13953
imp 13954 89
imp 13783 13955
imp 13956 89
+ 8034 1
= 13958 51
imp 13959 89
all 13960
imp 13961 89
imp 13962 1309
v n28
* 5 13964
s 13965
+ 13966 1
= 13967 426
imp 13968 89
all 13969
imp 13970 89
+ 431 13965
= 142 13972
imp 13973 89
all 13974
imp 13975 89
imp 13976 89
imp 13971 13977
imp 13978 89
imp 350 13979
imp 675 13980
all 13981
all 13982
imp 13983 4200
imp 13984 89
imp 13985 89
imp 415 13986
imp 13987 89
imp 13988 89
all 13989
imp 13990 89
imp 13991 89
all 13992
imp 13993 89
imp 13994 3977
imp 13995 89
imp 13996 89
all 13997
imp 13998 89
= 400 8034
imp 14000 89
all 14001
imp 14002 89
* 8034 1
= 14004 5
imp 14005 89
all 14006
imp 14007 89
imp 14008 89
imp 3504 14009
imp 14003 14010
imp 14011 89
imp 13999 14012
imp 14013 89
imp 14014 89
imp 4220 14015
imp 14016 89
imp 14017 89
imp 13963 14018
imp 14019 89
imp 14020 89
all 14021
imp 14022 89
imp 13957 14023
imp 13957 89
imp 14025 2368
imp 14026 89
imp 14024 14027
imp 14028 89
imp 14029 89
imp 5299 14030
imp 14031 89
imp 14032 89
all 14033
imp 14034 89
imp 13962 2368
imp 728 13980
all 14037
all 14038
imp 14039 2606
imp 14040 89
imp 14041 89
imp 415 14042
imp 14043 89
imp 14044 89
all 14045
imp 14046 89
imp 14047 89
all 14048
imp 14049 89
imp 14050 3977
imp 14051 89
imp 14052 89
all 14053
imp 14054 89
imp 14055 14012
imp 14056 89
imp 14057 89
imp 4124 14058
imp 14059 89
imp 14060 89
imp 14036 14061
imp 14062 89
imp 14063 89
all 14064
imp 14065 89
imp 13957 14066
imp 14025 2283
imp 14068 89
imp 14067 14069
imp 14070 89
imp 14071 89
imp 4211 14072
imp 14073 89
imp 14074 89
all 14075
imp 14076 89
imp 13962 2283
imp 763 13980
all 14079
all 14080
imp 14081 782
imp 14082 89
imp 14083 89
imp 415 14084
imp 14085 89
imp 14086 89
all 14087
imp 14088 89
imp 14089 89
all 14090
imp 14091 89
imp 14092 3977
imp 14093 89
imp 14094 89
all 14095
imp 14096 89
imp 14097 14012
imp 14098 89
imp 14099 89
imp 3964 14100
imp 14101 89
imp 14102 89
imp 14078 14103
imp 14104 89
imp 14105 89
all 14106
imp 14107 89
imp 13957 14108
imp 14025 1621
imp 14110 89
imp 14109 14111
imp 14112 89
imp 14113 89
imp 4122 14114
imp 14115 89
imp 14116 89
all 14117
imp 14118 89
imp 14119 3580
imp 14077 14120
imp 14035 14121
imp 670 14122
imp 13946 14123
imp 13945 14124
all 14125
all 14126
all 14127
all 14128
all 14129
= 184 8268
imp 14131 89
all 14132
imp 14133 89
imp 14134 11100
all 14135
all 14136
s 8034
* 14138 5
s 14139
= 5250 14140
imp 14141 89
all 14142
imp 14143 89
* 1 14140
+ 14145 724
= 17 14146
imp 14147 89
all 14148
imp 14149 89
imp 14150 89
imp 14144 14151
imp 14152 89
imp 14153 89
imp 14137 14154
imp 14155 89
imp 14156 89
imp 415 14157
imp 14158 89
imp 14159 89
all 14160
imp 14161 89
imp 14162 89
all 14163
imp 14164 89
= 59 8161
imp 14166 89
all 14167
imp 14168 89
= 1 8034
imp 2356 14170
imp 14169 14171
all 14172
imp 14173 89
imp 14003 14174
imp 14175 89
+ 8161 1
= 14177 51
imp 14178 89
all 14179
imp 14180 89
imp 14181 1309
v n29
* 5 14183
s 14184
+ 14185 1
= 14186 426
imp 14187 89
all 14188
imp 14189 89
+ 431 14184
= 142 14191
imp 14192 89
all 14193
imp 14194 89
imp 14195 89
imp 14190 14196
imp 14197 89
imp 350 14198
imp 675 14199
all 14200
all 14201
imp 14202 4200
imp 14203 89
imp 14204 89
imp 415 14205
imp 14206 89
imp 14207 89
all 14208
imp 14209 89
imp 14210 89
all 14211
imp 14212 89
imp 14213 3977
imp 14214 89
imp 14215 89
all 14216
imp 14217 89
= 400 8161
imp 14219 89
all 14220
imp 14221 89
* 8161 1
= 14223 5
imp 14224 89
all 14225
imp 14226 89
imp 14227 89
imp 3504 14228
imp 14222 14229
imp 14230 89
imp 14218 14231
imp 14232 89
imp 14233 89
imp 4220 14234
imp 14235 89
imp 14236 89
imp 14182 14237
imp 14238 89
imp 14239 89
all 14240
imp 14241 89
imp 14176 14242
imp 14176 89
imp 14244 2368
imp 14245 89
imp 14243 14246
imp 14247 89
imp 14248 89
imp 5299 14249
imp 14250 89
imp 14251 89
all 14252
imp 14253 89
imp 14181 2368
imp 728 14199
all 14256
all 14257
imp 14258 2606
imp 14259 89
imp 14260 89
imp 415 14261
imp 14262 89
imp 14263 89
all 14264
imp 14265 89
imp 14266 89
all 14267
imp 14268 89
imp 14269 3977
imp 14270 89
imp 14271 89
all 14272
imp 14273 89
imp 14274 14231
imp 14275 89
imp 14276 89
imp 4124 14277
imp 14278 89
imp 14279 89
imp 14255 14280
imp 14281 89
imp 14282 89
all 14283
imp 14284 89
imp 14176 14285
imp 14244 2283
imp 14287 89
imp 14286 14288
imp 14289 89
imp 14290 89
imp 4211 14291
imp 14292 89
imp 14293 89
all 14294
imp 14295 89
imp 14181 2283
imp 763 14199
all 14298
all 14299
imp 14300 782
imp 14301 89
imp 14302 89
imp 415 14303
imp 14304 89
imp 14305 89
all 14306
imp 14307 89
imp 14308 89
all 14309
imp 14310 89
imp 14311 3977
imp 14312 89
imp 14313 89
all 14314
imp 14315 89
imp 14316 14231
imp 14317 89
imp 14318 89
imp 3964 14319
imp 14320 89
imp 14321 89
imp 14297 14322
imp 14323 89
imp 14324 89
all 14325
imp 14326 89
imp 14176 14327
imp 14244 1621
imp 14329 89
imp 14328 14330
imp 14331 89
imp 14332 89
imp 4122 14333
imp 14334 89
imp 14335 89
all 14336
imp 14337 89
imp 14338 3580
imp 14296 14339
imp 14254 14340
imp 670 14341
imp 5275 14342
imp 14165 14343
all 14344
all 14345
all 14346
all 14347
all 14348
all 14349
imp 1667 13760
all 14351
all 14352
imp 14353 5263
imp 14354 89
imp 14355 89
imp 415 14356
imp 14357 89
imp 14358 89
all 14359
imp 14360 89
imp 14361 89
all 14362
imp 14363 89
= 59 8268
imp 14365 89
all 14366
imp 14367 89
= 1 8161
imp 2356 14369
imp 14368 14370
all 14371
imp 14372 89
imp 14222 14373
imp 14374 89
+ 8268 1
= 14376 51
imp 14377 89
all 14378
imp 14379 89
imp 14380 1309
v n30
* 5 14382
s 14383
+ 14384 1
= 14385 426
imp 14386 89
all 14387
imp 14388 89
+ 431 14383
= 142 14390
imp 14391 89
all 14392
imp 14393 89
imp 14394 89
imp 14389 14395
imp 14396 89
imp 350 14397
imp 675 14398
all 14399
all 14400
imp 14401 4200
imp 14402 89
imp 14403 89
imp 415 14404
imp 14405 89
imp 14406 89
all 14407
imp 14408 89
imp 14409 89
all 14410
imp 14411 89
imp 14412 3977
imp 14413 89
imp 14414 89
all 14415
imp 14416 89
= 400 8268
imp 14418 89
all 14419
imp 14420 89
* 8268 1
= 14422 5
imp 14423 89
all 14424
imp 14425 89
imp 14426 89
imp 3504 14427
imp 14421 14428
imp 14429 89
imp 14417 14430
imp 14431 89
imp 14432 89
imp 4220 14433
imp 14434 89
imp 14435 89
imp 14381 14436
imp 14437 89
imp 14438 89
all 14439
imp 14440 89
imp 14375 14441
imp 14375 89
imp 14443 2368
imp 14444 89
imp 14442 14445
imp 14446 89
imp 14447 89
imp 5299 14448
imp 14449 89
imp 14450 89
all 14451
imp 14452 89
imp 14380 2368
imp 728 14398
all 14455
all 14456
imp 14457 2606
imp 14458 89
imp 14459 89
imp 415 14460
imp 14461 89
imp 14462 89
all 14463
imp 14464 89
imp 14465 89
all 14466
imp 14467 89
imp 14468 3977
imp 14469 89
imp 14470 89
all 14471
imp 14472 89
imp 14473 14430
imp 14474 89
imp 14475 89
imp 4124 14476
imp 14477 89
imp 14478 89
imp 14454 14479
imp 14480 89
imp 14481 89
all 14482
imp 14483 89
imp 14375 14484
imp 14443 2283
imp 14486 89
imp 14485 14487
imp 14488 89
imp 14489 89
imp 4211 14490
imp 14491 89
imp 14492 89
all 14493
imp 14494 89
imp 14380 2283
imp 763 14398
all 14497
all 14498
imp 14499 782
imp 14500 89
imp 14501 89
imp 415 14502
imp 14503 89
imp 14504 89
all 14505
imp 14506 89
imp 14507 89
all 14508
imp 14509 89
imp 14510 3977
imp 14511 89
imp 14512 89
all 14513
imp 14514 89
imp 14515 14430
imp 14516 89
imp 14517 89
imp 3964 14518
imp 14519 89
imp 14520 89
imp 14496 14521
imp 14522 89
imp 14523 89
all 14524
imp 14525 89
imp 14375 14526
imp 14443 1621
imp 14528 89
imp 14527 14529
imp 14530 89
imp 14531 89
imp 4122 14532
imp 14533 89
imp 14534 89
all 14535
imp 14536 89
imp 14537 3580
imp 14495 14538
imp 14453 14539
imp 670 14540
imp 5275 14541
imp 14364 14542
all 14543
all 14544
all 14545
all 14546
all 14547
all 14548
all 14549
spec 5491 1355 5746
mp 7627 14551 5746
spec 14550 1326 14552
spec 14350 1363 14553
spec 14130 1242 14554
spec 13909 671 14555
spec 13672 506 14556
spec 13515 127 14557
spec 13357 17 14558
spec 13188 5 14559
mp 13023 14560 5746
mp 12998 14561 5746
mp 12997 14562 5746
imp 6130 1309
imp 11519 6147
imp 14565 89
imp 14566 89
all 14567
imp 14568 89
imp 6153 7679
imp 7673 14570
imp 14571 89
imp 14569 14572
imp 14573 89
imp 14574 89
imp 14564 14575
imp 14576 89
imp 14577 89
imp 11502 14578
imp 14579 89
imp 14580 89
all 14581
imp 14582 89
imp 7627 14583
imp 14584 11545
imp 14585 89
imp 14586 89
imp 12178 14587
imp 14588 89
spec 12994 420 5746
mp 12178 5746 5746
mp 14586 14591 5746
intro 14592
mp 14589 14590 14593
intro 14594
mp 12996 14563 14595
imp 11501 89
imp 11891 14597
imp 14598 89
spec 12977 283 5746
mp 11891 5746 5746
mp 11501 14601 5746
intro 14602
mp 14599 14600 14603
intro 14604
mp 12979 14596 14605
imp 10664 89
imp 11449 14607
imp 14608 89
spec 12935 142 5746
mp 11449 5746 5746
mp 10664 14611 5746
intro 14612
mp 14609 14610 14613
intro 14614
mp 12937 14606 14615
mp 12909 12912 14616
mp 12888 12908 14617
= 18 10552
= 246 1
imp 14620 12896
spec 125 18 5746
spec 14621 10552 14622
= 1 10496
= 10496 1
+ 0 7496
spec 3 7496 5746
= 10496 2
refl 10552
law 14629
subst 14628 18 7496 10615 14630
subst 14625 14626 7496 14627 14631
subst 14624 10552 7496 14632 14630
subst 14620 7496 10552 14633 10615
mp 14619 14623 14634
mp 12884 14618 14635
mp 10531 12880 14636
mp 10500 10527 14637
mp 10492 10493 14638
mp 6304 5746 14639
intro 14640
gen 14641
mp 10454 10488 14642
intro 14643
dne 14644
mp 6130 5746 14645
intro 14646
gen 14647
mp 10422 10423 14648
intro 14649
dne 14650
mp 5168 5746 14651
intro 14652
gen 14653
mp 10397 10398 14654
intro 14655
dne 14656
mp 3324 5746 14657
intro 14658
gen 14659
mp 10349 10376 14660
intro 14661
dne 14662
mp 1309 5746 14663
intro 14664
gen 14665
mp 10324 10325 14666
intro 14667
dne 14668
mp 2368 5746 14669
intro 14670
gen 14671
mp 10321 10322 14672
intro 14673
dne 14674
mp 2283 5746 14675
intro 14676
gen 14677
mp 10321 10322 14678
intro 14679
dne 14680
mp 1621 5746 14681
intro 14682
gen 14683
mp 1929 5746 14684
intro 14685
dne 14686
intro 14687
intro 14688
gen 14689
gen 14690
intro 14691
intro 14692
intro 14693
intro 14694
gen 14695
gen 14696
gen 14697
gen 14698
gen 14699
mp 5572 10319 14700
intro 14701
imp 1743 5246
all 14703
all 14704
= 5250 1749
imp 14706 89
all 14707
imp 14708 89
+ 1754 724
= 17 14710
imp 14711 89
all 14712
imp 14713 89
imp 14714 89
imp 14709 14715
imp 14716 89
imp 14717 89
imp 14705 14718
imp 14719 89
imp 14720 89
imp 415 14721
imp 14722 89
imp 14723 89
all 14724
imp 14725 89
imp 14726 89
all 14727
imp 14728 89
imp 14729 5481
all 14730
all 14731
all 14732
all 14733
all 14734
all 14735
all 14736
imp 5489 14737
all 14738
imp 419 3348
all 14740
all 14741
= 5250 402
imp 14743 89
all 14744
imp 14745 89
+ 407 724
= 17 14747
imp 14748 89
all 14749
imp 14750 89
imp 14751 89
imp 14746 14752
imp 14753 89
imp 14754 89
imp 14742 14755
imp 14756 89
imp 14757 89
imp 415 14758
imp 14759 89
imp 14760 89
all 14761
imp 14762 89
imp 14763 89
all 14764
imp 14765 89
imp 6097 3977
imp 14767 89
imp 14768 89
all 14769
imp 14770 89
imp 3504 6108
imp 5303 14772
imp 14773 89
imp 14771 14774
imp 14775 89
imp 14776 89
imp 4220 14777
imp 14778 89
imp 14779 89
imp 6066 14780
imp 14781 89
imp 14782 89
all 14783
imp 14784 89
imp 6060 14785
imp 14786 6126
imp 14787 89
imp 14788 89
imp 5299 14789
imp 14790 89
imp 14791 89
all 14792
imp 14793 89
imp 6065 2368
imp 728 6083
all 14796
all 14797
imp 14798 2606
imp 14799 89
imp 14800 89
imp 415 14801
imp 14802 89
imp 14803 89
all 14804
imp 14805 89
imp 14806 89
all 14807
imp 14808 89
imp 14809 3977
imp 14810 89
imp 14811 89
all 14812
imp 14813 89
imp 14814 14774
imp 14815 89
imp 14816 89
imp 4124 14817
imp 14818 89
imp 14819 89
imp 14795 14820
imp 14821 89
imp 14822 89
all 14823
imp 14824 89
imp 6060 14825
imp 6124 2283
imp 14827 89
imp 14826 14828
imp 14829 89
imp 14830 89
imp 4211 14831
imp 14832 89
imp 14833 89
all 14834
imp 14835 89
imp 6065 2283
imp 763 6083
all 14838
all 14839
imp 14840 782
imp 14841 89
imp 14842 89
imp 415 14843
imp 14844 89
imp 14845 89
all 14846
imp 14847 89
imp 14848 89
all 14849
imp 14850 89
imp 14851 3977
imp 14852 89
imp 14853 89
all 14854
imp 14855 89
imp 14856 14774
imp 14857 89
imp 14858 89
imp 3964 14859
imp 14860 89
imp 14861 89
imp 14837 14862
imp 14863 89
imp 14864 89
all 14865
imp 14866 89
imp 6060 14867
imp 6124 1621
imp 14869 89
imp 14868 14870
imp 14871 89
imp 14872 89
imp 4122 14873
imp 14874 89
imp 14875 89
all 14876
imp 14877 89
imp 14878 3580
imp 14836 14879
imp 14794 14880
imp 670 14881
imp 5275 14882
imp 14766 14883
all 14884
all 14885
all 14886
all 14887
all 14888
all 14889
all 14890
ind 5489
= 127 1
= 0 13
imp 1535 14831
imp 14895 89
imp 14896 89
all 14897
imp 14898 89
imp 1535 5471
imp 14900 89
imp 14901 89
all 14902
imp 14903 89
imp 14904 206
spec 4010 506 5746
spec 14905 5 14906
imp 1202 5387
imp 14908 89
imp 14909 89
all 14910
imp 14911 89
= 2638 0
imp 14913 89
all 14914
imp 14915 89
spec 2863 142 5746
+ 1846 1
= 14918 0
imp 14919 89
all 14920
imp 14921 89
= 2638 1846
imp 14923 89
all 14924
imp 14925 89
= 1311 3764
imp 14927 89
all 14928
imp 14929 89
+ 3764 1
= 14931 5
imp 14932 89
all 14933
imp 14934 89
imp 14935 8367
imp 14930 14936
= 3326 17
imp 14938 89
all 14939
imp 14940 89
imp 123 6868
imp 14941 14942
all 14943
spec 140 142 5746
spec 14944 669 14945
spec 14937 0 14946
+ 283 0
+ 14948 1
= 14949 1846
imp 14950 89
all 14951
imp 14952 89
= 2638 14948
imp 14954 89
all 14955
imp 14956 89
+ 420 0
= 1311 14958
imp 14959 89
all 14960
imp 14961 89
+ 14958 1
= 14963 5
imp 14964 89
all 14965
imp 14966 89
imp 14967 8367
imp 14962 14968
+ 142 0
spec 14944 14970 14945
spec 14969 669 14971
= 142 14970
= 283 1
imp 14974 8367
spec 125 142 5746
spec 14975 14970 14976
= 1 14948
add0 142
law 14979
refl 14970
law 14981
subst 14978 14970 142 14980 14982
mp 14973 14977 14983
mp 14957 14972 14984
= 14918 1846
imp 14986 89
all 14987
imp 14988 89
= 14963 3764
imp 14990 89
all 14991
imp 14992 89
imp 14935 14967
imp 14993 14994
+ 506 0
+ 14996 1
= 14997 17
imp 14998 89
all 14999
imp 15000 89
= 14997 5
imp 15002 89
all 15003
imp 15004 89
imp 123 15005
imp 15001 15006
all 15007
spec 140 14970 5746
spec 15008 669 15009
spec 14995 669 15010
= 2 142
imp 15012 89
all 15013
imp 15014 89
= 2638 283
imp 15016 89
all 15017
imp 15018 89
= 1311 420
imp 15020 89
all 15021
imp 15022 89
+ 420 5
= 14963 15024
imp 15025 89
all 15026
imp 15027 89
imp 112 15028
imp 15023 15029
= 3326 506
imp 15031 89
all 15032
imp 15033 89
+ 506 17
+ 15035 1
+ 506 5
= 15036 15037
imp 15038 89
all 15039
imp 15040 89
imp 123 15041
imp 15034 15042
all 15043
= 5505 127
imp 15045 89
all 15046
imp 15047 89
+ 10590 1
= 15049 150
imp 15050 89
all 15051
imp 15052 89
imp 123 15053
imp 15048 15054
all 15055
all 15056
spec 159 142 5746
spec 15057 142 15058
spec 15044 0 15059
spec 15030 127 15060
spec 107 142 5746
mp 15019 15061 15062
spec 112 127 5746
mp 15015 15063 15064
mp 14953 15011 15065
= 669 669
= 1846 1
imp 15068 14935
spec 125 669 5746
spec 15069 669 15070
refl 669
law 15072
mp 15067 15071 15073
mp 14989 15066 15074
mp 14953 14985 15075
mp 14926 14947 15076
= 669 0
spec 15069 0 15070
= 1311 0
imp 15080 89
all 15081
imp 15082 89
spec 2863 283 5746
= 5575 51
imp 15085 89
all 15086
imp 15087 89
= 1304 6
imp 15089 89
all 15090
imp 15091 89
imp 15092 6868
spec 856 283 5746
spec 15093 0 15094
= 284 51
= 501 1
= 1304 5
imp 15098 89
all 15099
imp 15100 89
imp 15097 15101
spec 125 284 5746
spec 15102 51 15103
imp 419 5246
all 15105
all 15106
imp 15107 457
imp 15108 89
imp 15109 89
imp 415 15110
imp 15111 89
imp 15112 89
all 15113
imp 15114 89
imp 15115 89
all 15116
imp 15117 89
imp 15118 469
spec 471 506 5746
spec 15119 420 15120
mp 14766 15121 5746
subst 15097 420 51 15122 5746
mp 15096 15104 15123
mp 15088 15095 15124
mp 15083 15084 15125
subst 15068 283 0 15126 5746
subst 15068 669 0 15127 15073
mp 15078 15079 15128
mp 14922 15077 15129
mp 14916 14917 15130
subst 14912 142 0 15131 5746
mp 14899 14907 15132
subst 262 5 0 15133 7810
= 0 2
imp 1535 14873
imp 15136 89
imp 15137 89
all 15138
imp 15139 89
spec 14905 1 14906
imp 1202 5429
imp 15142 89
imp 15143 89
all 15144
imp 15145 89
= 143 0
imp 15147 89
all 15148
imp 15149 89
spec 2863 127 5746
+ 142 283
+ 15152 1
= 15153 0
imp 15154 89
all 15155
imp 15156 89
= 143 15152
imp 15158 89
all 15159
imp 15160 89
+ 283 420
= 2638 15162
imp 15163 89
all 15164
imp 15165 89
+ 15162 1
= 15167 5
imp 15168 89
all 15169
imp 15170 89
imp 15171 10545
imp 15166 15172
+ 127 142
spec 12905 15174 12906
spec 15173 0 15175
+ 14970 1
= 15177 15152
imp 15178 89
all 15179
imp 15180 89
= 143 14970
imp 15182 89
all 15183
imp 15184 89
= 14949 5
imp 15186 89
all 15187
imp 15188 89
imp 15189 10545
imp 14957 15190
+ 127 0
spec 12905 15192 12906
spec 15191 15174 15193
= 127 15192
spec 12910 15192 12911
= 1 14970
add0 127
law 15198
refl 15192
law 15200
subst 15197 15192 127 15199 15201
mp 15195 15196 15202
mp 15185 15194 15203
= 15153 15152
imp 15205 89
all 15206
imp 15207 89
= 14949 15162
imp 15209 89
all 15210
imp 15211 89
imp 15171 15189
imp 15212 15213
= 14963 17
imp 15215 89
all 15216
imp 15217 89
imp 123 14967
imp 15218 15219
all 15220
spec 140 15192 5746
spec 15221 15174 15222
spec 15214 15174 15223
= 2 283
imp 15225 89
all 15226
imp 15227 89
= 143 142
imp 15229 89
all 15230
imp 15231 89
= 14949 1003
imp 15233 89
all 15234
imp 15235 89
imp 112 15236
imp 15019 15237
+ 420 17
+ 15239 1
= 15240 15024
imp 15241 89
all 15242
imp 15243 89
imp 123 15244
imp 15023 15245
all 15246
= 3326 127
imp 15248 89
all 15249
imp 15250 89
= 15036 150
imp 15252 89
all 15253
imp 15254 89
imp 123 15255
imp 15251 15256
all 15257
all 15258
spec 159 127 5746
spec 15259 127 15260
spec 15247 0 15261
spec 15238 142 15262
spec 107 127 5746
mp 15232 15263 15264
spec 112 142 5746
mp 15228 15265 15266
mp 15181 15224 15267
= 15174 15174
= 15152 1
imp 15270 15171
spec 125 15174 5746
spec 15271 15174 15272
refl 15174
law 15274
mp 15269 15273 15275
mp 15208 15268 15276
mp 15181 15204 15277
mp 15161 15176 15278
= 15174 0
spec 15271 0 15272
= 1 1846
+ 1 283
= 2638 15283
spec 15 142 5746
spec 15284 127 15285
subst 15282 669 15174 15286 15073
subst 15270 669 0 15127 15287
mp 15280 15281 15288
mp 15157 15279 15289
mp 15150 15151 15290
subst 15146 127 0 15291 5746
mp 15140 15141 15292
subst 4901 1 0 15293 7228
+ 0 0
= 1 15295
add0 0
law 15297
refl 15295
law 15299
subst 15296 15295 0 15298 15300
subst 15135 0 1 15294 15301
subst 14894 0 5 15134 15302
imp 1535 14789
imp 15304 89
imp 15305 89
all 15306
imp 15307 89
spec 14905 17 14906
imp 5319 3324
imp 1246 5337
all 15311
all 15312
imp 15313 5288
imp 15314 89
imp 15315 89
imp 415 15316
imp 15317 89
imp 15318 89
all 15319
imp 15320 89
imp 15321 89
all 15322
imp 15323 89
imp 15324 3977
imp 15325 89
imp 15326 89
all 15327
imp 15328 89
imp 15329 5369
imp 15330 89
imp 15331 89
imp 11917 15332
imp 15333 89
imp 15334 89
imp 15310 15335
imp 15336 89
imp 15337 89
all 15338
imp 15339 89
imp 5314 15340
imp 5382 1309
imp 15342 89
imp 15341 15343
imp 15344 89
imp 15345 89
imp 1202 15346
imp 15347 89
imp 15348 89
all 15349
imp 15350 89
subst 15351 283 0 15126 5746
mp 15308 15309 15352
subst 14893 0 8 15303 15353
intro 15354
intro 15355
intro 15356
intro 15357
intro 15358
intro 15359
gen 15360
gen 15361
gen 15362
gen 15363
gen 15364
gen 15365
gen 15366
mp 14891 14892 15367
imp 6894 89
all 15369
imp 632 6083
all 15371
all 15372
imp 15373 650
imp 15374 89
imp 15375 89
imp 415 15376
imp 15377 89
imp 15378 89
all 15379
imp 15380 89
imp 15381 89
all 15382
imp 15383 89
imp 15384 89
all 15385
imp 15386 89
spec 2415 558 5746
spec 15387 506 15388
spec 272 1 5746
imp 6355 9136
imp 15391 89
imp 15392 89
imp 415 15393
imp 15394 89
imp 15395 89
all 15396
imp 15397 89
imp 15398 89
all 15399
imp 15400 89
imp 15401 271
imp 632 5337
all 15403
all 15404
imp 15405 650
imp 15406 89
imp 15407 89
imp 415 15408
imp 15409 89
imp 15410 89
all 15411
imp 15412 89
imp 15413 89
all 15414
imp 15415 89
imp 15416 271
all 15417
spec 665 724 5746
spec 7285 724 7290
mp 7283 15420 7292
mp 5303 5746 5746
intro 15422
intro 15423
mp 5313 5746 15424
intro 15425
dne 15426
mp 5303 15421 15427
mp 8951 15419 15428
spec 15418 558 15429
spec 15402 1 15430
mp 6894 15431 5746
mp 271 15390 15432
= 142 246
imp 7574 206
= 267 1363
imp 15436 89
all 15437
imp 15438 89
= 7 1326
imp 15440 89
all 15441
imp 15442 89
* 1363 5
+ 15444 1
= 15445 724
imp 15446 89
imp 15443 15447
imp 15448 89
imp 15449 89
all 15450
imp 15451 89
imp 15439 15452
imp 15453 89
imp 15435 15454
imp 15455 89
imp 15456 89
all 15457
= 2875 671
imp 15459 89
imp 966 15460
imp 15461 89
imp 15462 89
all 15463
imp 15464 89
imp 620 15465
imp 15466 89
imp 3086 15467
imp 15468 89
imp 15469 89
all 15470
imp 15471 89
spec 3094 506 5746
spec 15472 671 15473
= 283 669
imp 8533 206
= 7 1355
imp 15477 89
all 15478
imp 15479 89
* 1326 5
+ 15481 1
= 15482 724
imp 15483 89
imp 15480 15484
imp 15485 89
imp 15486 89
all 15487
imp 15488 89
imp 8977 15489
imp 15490 89
imp 15476 15491
imp 15492 89
imp 15493 89
all 15494
spec 15472 1242 15473
= 420 1846
imp 8645 206
= 267 1355
imp 15499 89
all 15500
imp 15501 89
= 7 1318
imp 15503 89
all 15504
imp 15505 89
* 1355 5
+ 15507 1
= 15508 724
imp 15509 89
imp 15506 15510
imp 15511 89
imp 15512 89
all 15513
imp 15514 89
imp 15502 15515
imp 15516 89
imp 15498 15517
imp 15518 89
imp 15519 89
all 15520
spec 15472 1363 15473
= 506 3764
imp 8660 3977
imp 15524 89
imp 15525 89
all 15526
imp 15527 89
imp 15528 11925
imp 15529 89
imp 15530 89
imp 3964 15531
imp 15532 89
imp 15533 89
imp 8644 15534
imp 15535 89
imp 15536 89
all 15537
imp 15538 89
imp 7724 15539
imp 15540 8685
imp 15541 89
imp 15542 89
imp 4122 15543
imp 15544 89
imp 15545 89
all 15546
imp 15547 89
imp 15548 89
all 15549
imp 4211 4003
imp 15551 89
imp 15552 89
all 15553
imp 15554 89
imp 15555 89
all 15556
imp 15557 89
spec 4020 17 5746
spec 15558 1326 15559
= 558 3437
imp 4122 13176
imp 15562 89
imp 15563 89
all 15564
imp 15565 89
imp 15566 89
all 15567
spec 15558 1355 15559
= 724 3877
imp 4122 13345
imp 15571 89
imp 15572 89
all 15573
imp 15574 89
imp 15575 89
all 15576
spec 15558 1318 15559
= 671 3429
= 1242 1
+ 17 283
+ 127 420
= 15582 1
+ 8 669
+ 18 1846
= 15585 1
+ 5 142
+ 15587 4691
+ 15581 15587
= 15589 10594
imp 4211 13309
imp 15591 89
imp 15592 89
all 15593
imp 15594 89
imp 8159 7574
imp 1621 7574
imp 6420 8177
all 15598
all 15599
imp 15600 8390
imp 15601 89
imp 15602 89
imp 415 15603
imp 15604 89
imp 15605 89
all 15606
imp 15607 89
imp 15608 89
all 15609
imp 15610 89
imp 15611 3977
imp 15612 89
imp 15613 89
all 15614
imp 15615 89
imp 15616 13267
imp 15617 89
imp 15618 89
imp 15597 15619
imp 15620 89
imp 15621 89
imp 15596 15622
imp 15623 89
imp 15624 89
all 15625
imp 15626 89
imp 8154 15627
imp 8222 6790
imp 15629 89
imp 15628 15630
imp 15631 89
imp 15632 89
imp 13074 15633
imp 15634 89
imp 15635 89
all 15636
imp 15637 89
imp 8266 8533
imp 1621 8533
imp 6651 8284
all 15641
all 15642
imp 15643 13063
imp 15644 89
imp 15645 89
imp 415 15646
imp 15647 89
imp 15648 89
all 15649
imp 15650 89
imp 15651 89
all 15652
imp 15653 89
imp 15654 3977
imp 15655 89
imp 15656 89
all 15657
imp 15658 89
imp 15659 13435
imp 15660 89
imp 15661 89
imp 15640 15662
imp 15663 89
imp 15664 89
imp 15639 15665
imp 15666 89
imp 15667 89
all 15668
imp 15669 89
imp 8261 15670
imp 8329 7574
imp 15672 89
imp 15671 15673
imp 15674 89
imp 15675 89
imp 13243 15676
imp 15677 89
imp 15678 89
all 15679
imp 15680 89
imp 5299 13502
imp 15682 89
imp 15683 89
all 15684
imp 15685 89
= 671 15283
imp 15686 15687
imp 15681 15688
imp 1670 6853
imp 15690 89
imp 15691 89
imp 415 15692
imp 15693 89
imp 15694 89
all 15695
imp 15696 89
imp 15697 89
all 15698
imp 15699 89
imp 15700 13658
imp 15701 89
imp 15702 89
all 15703
imp 15704 89
+ 1 420
= 5 15706
imp 15705 15707
imp 13638 15708
all 15709
= 5321 0
imp 15711 1309
= 267 6416
imp 15713 89
all 15714
imp 15715 89
= 7 6647
imp 15717 89
all 15718
imp 15719 89
* 6416 283
+ 15721 1
= 15722 1326
imp 15723 89
imp 15720 15724
imp 15725 89
imp 15726 89
all 15727
imp 15728 89
imp 15716 15729
imp 15730 89
imp 15712 15731
imp 15732 89
= 6416 0
imp 15734 206
= 267 6647
imp 15736 89
all 15737
imp 15738 89
= 7 6941
imp 15740 89
all 15741
imp 15742 89
* 6647 5
+ 15744 1
= 15745 1355
imp 15746 89
imp 15743 15747
imp 15748 89
imp 15749 89
all 15750
imp 15751 89
imp 15739 15752
imp 15753 89
imp 15735 15754
imp 15755 89
imp 13568 13852
imp 15757 89
imp 15758 89
all 15759
imp 15760 89
imp 793 13894
imp 15762 89
imp 15763 89
all 15764
imp 15765 89
imp 15766 4992
imp 15761 15767
all 15768
all 15769
imp 15756 15770
imp 8154 15771
= 6647 0
imp 15773 206
= 267 6941
imp 15775 89
all 15776
imp 15777 89
= 7 7091
imp 15779 89
all 15780
imp 15781 89
* 6941 5
+ 15783 1
= 15784 17
imp 15785 89
imp 15782 15786
imp 15787 89
imp 15788 89
all 15789
imp 15790 89
imp 15778 15791
imp 15792 89
imp 15774 15793
imp 15794 89
imp 4122 14072
imp 15796 89
imp 15797 89
all 15798
imp 15799 89
imp 793 14114
imp 15801 89
imp 15802 89
all 15803
imp 15804 89
imp 15805 4992
imp 15800 15806
all 15807
all 15808
imp 15795 15809
imp 8261 15810
all 15811
spec 5030 5321 5746
spec 15812 1363 15813
spec 15772 142 15814
mp 8027 15815 5746
mp 15733 15816 5746
spec 15710 724 15817
spec 15689 5 15818
mp 15638 15819 5746
mp 15595 15820 5746
subst 5308 724 15587 15821 8353
+ 15581 1
= 15589 15823
imp 8159 6790
imp 1621 6790
imp 6219 8177
all 15827
all 15828
imp 15829 10744
imp 15830 89
imp 15831 89
imp 415 15832
imp 15833 89
imp 15834 89
all 15835
imp 15836 89
imp 15837 89
all 15838
imp 15839 89
imp 15840 3977
imp 15841 89
imp 15842 89
all 15843
imp 15844 89
imp 15845 13267
imp 15846 89
imp 15847 89
imp 15826 15848
imp 15849 89
imp 15850 89
imp 15825 15851
imp 15852 89
imp 15853 89
all 15854
imp 15855 89
imp 8154 15856
imp 8222 6559
imp 15858 89
imp 15857 15859
imp 15860 89
imp 15861 89
imp 12990 15862
imp 15863 89
imp 15864 89
all 15865
imp 15866 89
imp 8266 7574
imp 6420 8284
all 15869
all 15870
imp 15871 8390
imp 15872 89
imp 15873 89
imp 415 15874
imp 15875 89
imp 15876 89
all 15877
imp 15878 89
imp 15879 89
all 15880
imp 15881 89
imp 15882 3977
imp 15883 89
imp 15884 89
all 15885
imp 15886 89
imp 15887 13435
imp 15888 89
imp 15889 89
imp 15597 15890
imp 15891 89
imp 15892 89
imp 15868 15893
imp 15894 89
imp 15895 89
all 15896
imp 15897 89
imp 8261 15898
imp 8329 6790
imp 15900 89
imp 15899 15901
imp 15902 89
imp 15903 89
imp 13074 15904
imp 15905 89
imp 15906 89
all 15907
imp 15908 89
imp 4211 13502
imp 15910 89
imp 15911 89
all 15912
imp 15913 89
+ 1 142
= 724 15915
imp 15914 15916
imp 15909 15917
imp 13243 13633
imp 15919 89
imp 15920 89
all 15921
imp 15922 89
imp 5299 13658
imp 15924 89
imp 15925 89
all 15926
imp 15927 89
= 5 15283
imp 15928 15929
imp 15923 15930
all 15931
imp 15711 2368
* 6416 142
+ 15934 1
= 15935 1363
imp 15936 89
imp 15720 15937
imp 15938 89
imp 15939 89
all 15940
imp 15941 89
imp 15716 15942
imp 15943 89
imp 15933 15944
imp 15945 89
= 15745 1326
imp 15947 89
imp 15743 15948
imp 15949 89
imp 15950 89
all 15951
imp 15952 89
imp 15739 15953
imp 15954 89
imp 15735 15955
imp 15956 89
imp 13412 13852
imp 15958 89
imp 15959 89
all 15960
imp 15961 89
imp 15962 15767
all 15963
all 15964
imp 15957 15965
imp 8154 15966
spec 15812 1242 15813
spec 15967 127 15968
mp 8027 15969 5746
mp 15946 15970 5746
spec 15932 558 15971
spec 15918 1 15972
mp 15867 15973 5746
mp 15575 15974 5746
subst 6054 558 4691 15975 9772
refl 15588
law 15977
subst 15824 4691 558 15976 15978
subst 15590 15587 724 15822 15979
+ 5 15174
+ 1 15981
= 1 15589
= 15589 1
+ 1 15174
+ 5 15985
+ 5 128
= 10628 15987
all 15988
spec 34 5 5746
spec 15989 1 15990
spec 32 15174 15991
+ 142 4691
+ 5 15993
+ 283 15587
+ 17 15995
= 15996 25
= 15995 1
+ 1 669
+ 5 1846
= 16000 8
refl 15999
law 16002
subst 16001 669 15174 15286 16003
+ 283 8
+ 5 2638
= 16005 16006
+ 420 8
+ 5 1311
= 16008 16009
all 16010
spec 34 142 5746
spec 16011 1 16012
spec 16007 127 16013
subst 15998 15999 15985 16004 16014
refl 15994
law 16016
subst 15997 15993 15985 16015 16017
+ 17 2638
= 15823 16019
spec 10630 142 10631
spec 16020 4691 16021
subst 15984 15994 15986 16018 16022
subst 15984 15986 15982 15992 16023
subst 15983 15588 15982 16024 15978
+ 13 15174
+ 7496 1
= 16027 31
spec 23 1 5746
spec 22 5 16029
spec 16028 15174 16030
+ 13 669
+ 7496 1846
= 16033 16027
refl 16032
law 16035
subst 16034 669 15174 15286 16036
+ 1 1846
= 15585 16038
= 25 42
spec 15 5 5746
spec 16040 1 16041
refl 15584
law 16043
subst 16039 8 13 16042 16044
subst 15586 16032 16026 16037 16045
subst 15586 16026 15982 16031 16046
subst 15586 15982 15588 16025 16047
subst 15586 15588 3429 15980 16048
= 15706 15585
imp 8159 1309
imp 675 8177
all 16052
all 16053
imp 16054 4200
imp 16055 89
imp 16056 89
imp 415 16057
imp 16058 89
imp 16059 89
all 16060
imp 16061 89
imp 16062 89
all 16063
imp 16064 89
imp 16065 3977
imp 16066 89
imp 16067 89
all 16068
imp 16069 89
imp 16070 13267
imp 16071 89
imp 16072 89
imp 4220 16073
imp 16074 89
imp 16075 89
imp 16051 16076
imp 16077 89
imp 16078 89
all 16079
imp 16080 89
imp 8154 16081
imp 8222 2368
imp 16083 89
imp 16082 16084
imp 16085 89
imp 16086 89
imp 5299 16087
imp 16088 89
imp 16089 89
all 16090
imp 16091 89
= 284 506
= 6356 9655
imp 16094 89
all 16095
imp 16096 89
+ 9660 671
= 17 16098
imp 16099 89
all 16100
imp 16101 89
imp 16102 89
imp 16097 16103
imp 16104 89
imp 16105 89
imp 13191 16106
imp 16107 89
imp 16108 89
imp 415 16109
imp 16110 89
imp 16111 89
all 16112
imp 16113 89
imp 16114 89
all 16115
imp 16116 89
= 9627 11293
imp 16118 89
all 16119
imp 16120 89
+ 11298 1242
= 17 16122
imp 16123 89
all 16124
imp 16125 89
imp 16126 89
imp 16121 16127
imp 16128 89
imp 16129 89
imp 13360 16130
imp 16131 89
imp 16132 89
imp 415 16133
imp 16134 89
imp 16135 89
all 16136
imp 16137 89
imp 16138 89
all 16139
imp 16140 89
= 501 558
= 1846 420
imp 8266 3324
imp 1246 8284
all 16145
all 16146
imp 16147 5288
imp 16148 89
imp 16149 89
imp 415 16150
imp 16151 89
imp 16152 89
all 16153
imp 16154 89
imp 16155 89
all 16156
imp 16157 89
imp 16158 3977
imp 16159 89
imp 16160 89
all 16161
imp 16162 89
imp 16163 13435
imp 16164 89
imp 16165 89
imp 11917 16166
imp 16167 89
imp 16168 89
imp 16144 16169
imp 16170 89
imp 16171 89
all 16172
imp 16173 89
imp 8261 16174
imp 8329 1309
imp 16176 89
imp 16175 16177
imp 16178 89
imp 16179 89
imp 15700 16180
imp 16181 89
imp 16182 89
all 16183
imp 16184 89
imp 5299 13452
imp 16186 89
imp 16187 89
all 16188
imp 16189 89
= 127 25
imp 15914 16191
imp 16190 16192
imp 16185 16193
imp 16143 16194
imp 16142 16195
imp 16141 16196
= 7521 11361
imp 16198 89
all 16199
imp 16200 89
+ 11366 1363
= 17 16202
imp 16203 89
all 16204
imp 16205 89
imp 16206 89
imp 16201 16207
imp 16208 89
imp 16209 89
imp 13518 16210
imp 16211 89
imp 16212 89
imp 415 16213
imp 16214 89
imp 16215 89
all 16216
imp 16217 89
imp 16218 89
all 16219
imp 16220 89
= 732 724
= 3764 506
imp 11082 5168
imp 1667 11100
all 16225
all 16226
imp 16227 6853
imp 16228 89
imp 16229 89
imp 415 16230
imp 16231 89
imp 16232 89
all 16233
imp 16234 89
imp 16235 89
all 16236
imp 16237 89
imp 16238 3977
imp 16239 89
imp 16240 89
all 16241
imp 16242 89
imp 16243 13591
imp 16244 89
imp 16245 89
imp 13075 16246
imp 16247 89
imp 16248 89
imp 16224 16249
imp 16250 89
imp 16251 89
all 16252
imp 16253 89
imp 11077 16254
imp 11145 3324
imp 16256 89
imp 16255 16257
imp 16258 89
imp 16259 89
imp 11460 16260
imp 16261 89
imp 16262 89
all 16263
imp 16264 89
imp 15700 13633
imp 16266 89
imp 16267 89
all 16268
imp 16269 89
imp 15928 11593
imp 16270 16271
imp 16265 16272
imp 16223 16273
imp 16222 16274
imp 16221 16275
all 16276
= 7549 12591
imp 16278 89
all 16279
imp 16280 89
+ 12596 1326
= 17 16282
imp 16283 89
all 16284
imp 16285 89
imp 16286 89
imp 16281 16287
imp 16288 89
imp 16289 89
imp 13675 16290
imp 16291 89
imp 16292 89
imp 415 16293
imp 16294 89
imp 16295 89
all 16296
imp 16297 89
imp 16298 89
all 16299
imp 16300 89
= 696 671
= 3437 558
imp 13156 13810
imp 16304 89
imp 16305 89
all 16306
imp 16307 89
imp 11460 13852
imp 16309 89
imp 16310 89
all 16311
imp 16312 89
imp 15700 13894
imp 16314 89
imp 16315 89
all 16316
imp 16317 89
imp 16318 3580
imp 16313 16319
imp 16308 16320
imp 16303 16321
imp 16302 16322
imp 16301 16323
all 16324
all 16325
= 7991 13920
imp 16327 89
all 16328
imp 16329 89
+ 13925 1355
= 17 16331
imp 16332 89
all 16333
imp 16334 89
imp 16335 89
imp 16330 16336
imp 16337 89
imp 16338 89
imp 13916 16339
imp 16340 89
imp 16341 89
imp 415 16342
imp 16343 89
imp 16344 89
all 16345
imp 16346 89
imp 16347 89
all 16348
imp 16349 89
= 1250 1242
imp 13325 14030
imp 16352 89
imp 16353 89
all 16354
imp 16355 89
imp 13156 14072
imp 16357 89
imp 16358 89
all 16359
imp 16360 89
imp 16361 14120
imp 16356 16362
imp 7861 16363
imp 16351 16364
imp 16350 16365
all 16366
all 16367
all 16368
= 12999 14140
imp 16370 89
all 16371
imp 16372 89
+ 14145 1318
= 17 16374
imp 16375 89
all 16376
imp 16377 89
imp 16378 89
imp 16373 16379
imp 16380 89
imp 16381 89
imp 14137 16382
imp 16383 89
imp 16384 89
imp 415 16385
imp 16386 89
imp 16387 89
all 16388
imp 16389 89
imp 16390 89
all 16391
imp 16392 89
= 1671 1363
= 669 671
imp 11902 14249
imp 16396 89
imp 16397 89
all 16398
imp 16399 89
imp 16400 14340
imp 16395 16401
imp 16394 16402
imp 16393 16403
all 16404
all 16405
all 16406
all 16407
= 184 11084
imp 16409 89
all 16410
imp 16411 89
imp 16412 13760
all 16413
all 16414
s 8161
* 16416 5
s 16417
= 13024 16418
imp 16419 89
all 16420
imp 16421 89
* 1 16418
+ 16423 5321
= 17 16424
imp 16425 89
all 16426
imp 16427 89
imp 16428 89
imp 16422 16429
imp 16430 89
imp 16431 89
imp 16415 16432
imp 16433 89
imp 16434 89
imp 415 16435
imp 16436 89
imp 16437 89
all 16438
imp 16439 89
imp 16440 89
all 16441
imp 16442 89
= 284 1326
imp 16444 14541
imp 16443 16445
all 16446
all 16447
all 16448
all 16449
all 16450
= 184 13744
imp 16452 89
all 16453
imp 16454 89
imp 16455 13980
all 16456
all 16457
s 8268
* 16459 5
s 16460
= 5250 16461
imp 16462 89
all 16463
imp 16464 89
* 1 16461
+ 16466 724
= 17 16467
imp 16468 89
all 16469
imp 16470 89
imp 16471 89
imp 16465 16472
imp 16473 89
imp 16474 89
imp 16458 16475
imp 16476 89
imp 16477 89
imp 415 16478
imp 16479 89
imp 16480 89
all 16481
imp 16482 89
imp 16483 89
all 16484
imp 16485 89
= 59 11084
imp 16487 89
all 16488
imp 16489 89
= 1 8268
imp 2356 16491
imp 16490 16492
all 16493
imp 16494 89
imp 14421 16495
imp 16496 89
+ 11084 1
= 16498 51
imp 16499 89
all 16500
imp 16501 89
imp 16502 1309
v n31
* 5 16504
s 16505
+ 16506 1
= 16507 426
imp 16508 89
all 16509
imp 16510 89
+ 431 16505
= 142 16512
imp 16513 89
all 16514
imp 16515 89
imp 16516 89
imp 16511 16517
imp 16518 89
imp 350 16519
imp 675 16520
all 16521
all 16522
imp 16523 4200
imp 16524 89
imp 16525 89
imp 415 16526
imp 16527 89
imp 16528 89
all 16529
imp 16530 89
imp 16531 89
all 16532
imp 16533 89
imp 16534 3977
imp 16535 89
imp 16536 89
all 16537
imp 16538 89
= 400 11084
imp 16540 89
all 16541
imp 16542 89
* 11084 1
= 16544 5
imp 16545 89
all 16546
imp 16547 89
imp 16548 89
imp 3504 16549
imp 16543 16550
imp 16551 89
imp 16539 16552
imp 16553 89
imp 16554 89
imp 4220 16555
imp 16556 89
imp 16557 89
imp 16503 16558
imp 16559 89
imp 16560 89
all 16561
imp 16562 89
imp 16497 16563
imp 16497 89
imp 16565 2368
imp 16566 89
imp 16564 16567
imp 16568 89
imp 16569 89
imp 5299 16570
imp 16571 89
imp 16572 89
all 16573
imp 16574 89
imp 16502 2368
imp 728 16520
all 16577
all 16578
imp 16579 2606
imp 16580 89
imp 16581 89
imp 415 16582
imp 16583 89
imp 16584 89
all 16585
imp 16586 89
imp 16587 89
all 16588
imp 16589 89
imp 16590 3977
imp 16591 89
imp 16592 89
all 16593
imp 16594 89
imp 16595 16552
imp 16596 89
imp 16597 89
imp 4124 16598
imp 16599 89
imp 16600 89
imp 16576 16601
imp 16602 89
imp 16603 89
all 16604
imp 16605 89
imp 16497 16606
imp 16565 2283
imp 16608 89
imp 16607 16609
imp 16610 89
imp 16611 89
imp 4211 16612
imp 16613 89
imp 16614 89
all 16615
imp 16616 89
imp 16502 2283
imp 763 16520
all 16619
all 16620
imp 16621 782
imp 16622 89
imp 16623 89
imp 415 16624
imp 16625 89
imp 16626 89
all 16627
imp 16628 89
imp 16629 89
all 16630
imp 16631 89
imp 16632 3977
imp 16633 89
imp 16634 89
all 16635
imp 16636 89
imp 16637 16552
imp 16638 89
imp 16639 89
imp 3964 16640
imp 16641 89
imp 16642 89
imp 16618 16643
imp 16644 89
imp 16645 89
all 16646
imp 16647 89
imp 16497 16648
imp 16565 1621
imp 16650 89
imp 16649 16651
imp 16652 89
imp 16653 89
imp 4122 16654
imp 16655 89
imp 16656 89
all 16657
imp 16658 89
imp 16659 3580
imp 16617 16660
imp 16575 16661
imp 670 16662
imp 5275 16663
imp 16486 16664
all 16665
all 16666
all 16667
all 16668
all 16669
all 16670
spec 16671 506 5746
spec 16451 283 16672
spec 16408 142 16673
spec 16369 127 16674
spec 16326 17 16675
spec 16277 5 16676
spec 16197 1 16677
mp 16117 16678 5746
refl 506
law 16680
subst 5761 506 501 5746 16681
= 501 208
imp 15711 3324
* 6416 420
+ 16685 1
= 16686 1355
imp 16687 89
imp 15720 16688
imp 16689 89
imp 16690 89
all 16691
imp 16692 89
imp 15716 16693
imp 16694 89
imp 16684 16695
imp 16696 89
* 5321 501
= 1327 16698
* 6416 732
= 6223 16700
= 15745 1318
imp 16702 89
imp 15743 16703
imp 16704 89
imp 16705 89
all 16706
imp 16707 89
imp 15739 16708
imp 16709 89
imp 15735 16710
imp 16711 89
imp 16712 3317
imp 16701 16713
imp 15739 16714
* 6647 6
= 6424 16716
= 15784 5321
imp 16718 89
imp 15782 16719
imp 16720 89
imp 16721 89
all 16722
imp 16723 89
imp 15778 16724
imp 16725 89
imp 15774 16726
imp 16727 89
imp 16728 4901
imp 16717 16729
imp 15778 16730
all 16731
= 267 7091
imp 16733 89
all 16734
imp 16735 89
* 6941 6
= 183 16737
= 6941 0
imp 16739 206
= 7 7634
imp 16741 89
all 16742
imp 16743 89
* 7091 5
+ 16745 1
= 16746 127
imp 16747 89
imp 16744 16748
imp 16749 89
imp 16750 89
all 16751
imp 16752 89
imp 16736 16753
imp 16754 89
imp 16740 16755
imp 16756 89
imp 16757 4901
imp 16738 16758
imp 16736 16759
all 16760
all 16761
spec 5110 5321 5746
spec 16762 1326 16763
spec 16732 420 16764
spec 16715 283 16765
spec 7285 5321 7290
= 2 51
imp 16768 89
all 16769
imp 16770 89
imp 112 476
spec 190 0 5746
spec 16772 51 16773
spec 112 51 5746
mp 16771 16774 16775
mp 7283 16767 16776
mp 7770 5746 5746
intro 16778
intro 16779
mp 8026 5746 16780
intro 16781
dne 16782
mp 7770 16777 16783
mp 15716 16766 16784
= 6223 1
* 5321 506
* 6416 558
= 16788 7771
refl 16787
law 16790
subst 16789 506 501 5746 16791
= 1318 1
* 506 5321
= 1 16788
* 1 6416
= 7771 16796
spec 66 5321 5746
spec 16797 506 16798
subst 16795 16787 16794 16799 16791
= 184 11359
imp 16801 89
all 16802
imp 16803 89
imp 16804 7650
all 16805
all 16806
s 9653
* 16808 5
s 16809
= 13192 16810
imp 16811 89
all 16812
imp 16813 89
* 1 16810
+ 16815 6416
= 17 16816
imp 16817 89
all 16818
imp 16819 89
imp 16820 89
imp 16814 16821
imp 16822 89
imp 16823 89
imp 16807 16824
imp 16825 89
imp 16826 89
imp 415 16827
imp 16828 89
imp 16829 89
all 16830
imp 16831 89
imp 16832 89
all 16833
imp 16834 89
= 184 12589
imp 16836 89
all 16837
imp 16838 89
imp 16839 7747
all 16840
all 16841
s 11291
* 16843 5
s 16844
= 444 16845
imp 16846 89
all 16847
imp 16848 89
* 1 16845
+ 16850 127
= 17 16851
imp 16852 89
all 16853
imp 16854 89
imp 16855 89
imp 16849 16856
imp 16857 89
imp 16858 89
imp 16842 16859
imp 16860 89
imp 16861 89
imp 415 16862
imp 16863 89
imp 16864 89
all 16865
imp 16866 89
imp 16867 89
all 16868
imp 16869 89
* 558 6416
= 1 16871
imp 16870 16872
imp 16141 16873
imp 13518 12448
imp 16875 89
imp 16876 89
imp 415 16877
imp 16878 89
imp 16879 89
all 16880
imp 16881 89
imp 16882 89
all 16883
imp 16884 89
= 184 13918
imp 16886 89
all 16887
imp 16888 89
imp 16889 8050
all 16890
all 16891
s 11359
* 16893 5
s 16894
= 444 16895
imp 16896 89
all 16897
imp 16898 89
* 1 16895
+ 16900 127
= 17 16901
imp 16902 89
all 16903
imp 16904 89
imp 16905 89
imp 16899 16906
imp 16907 89
imp 16908 89
imp 16892 16909
imp 16910 89
imp 16911 89
imp 415 16912
imp 16913 89
imp 16914 89
all 16915
imp 16916 89
imp 16917 89
all 16918
imp 16919 89
= 1 6724
imp 16920 16921
imp 16885 16922
all 16923
imp 8180 1586
imp 16925 89
imp 16926 89
imp 415 16927
imp 16928 89
imp 16929 89
all 16930
imp 16931 89
imp 16932 89
all 16933
imp 16934 89
imp 5115 8177
all 16936
all 16937
imp 16938 5134
imp 16939 89
imp 16940 89
imp 415 16941
imp 16942 89
imp 16943 89
all 16944
imp 16945 89
imp 16946 89
all 16947
imp 16948 89
= 1 6942
imp 16949 16950
imp 16935 16951
all 16952
all 16953
spec 5152 5321 5746
spec 16954 1318 16955
spec 16924 506 16956
spec 16874 1355 16957
mp 16117 16958 5746
mp 16835 16959 5746
subst 16793 16794 16787 16800 16960
subst 16786 1355 16787 16961 5746
subst 16786 16787 16698 16792 16962
mp 16699 16785 16963
mp 16697 16964 5746
refl 284
law 16966
subst 16683 283 420 16965 16967
subst 15097 501 506 16682 16968
mp 16093 16679 16969
* 5321 284
= 1327 16971
= 3786 1326
+ 1326 1363
= 16974 1355
imp 15734 3324
* 6647 420
+ 16977 1
= 16978 1355
imp 16979 89
imp 15743 16980
imp 16981 89
imp 16982 89
all 16983
imp 16984 89
imp 15739 16985
imp 16986 89
imp 16976 16987
imp 16988 89
imp 15734 1309
* 6647 283
+ 16991 1
= 16992 1326
imp 16993 89
imp 15743 16994
imp 16995 89
imp 16996 89
all 16997
imp 16998 89
imp 15739 16999
imp 17000 89
imp 16990 17001
imp 17002 89
* 6416 208
= 6223 17004
imp 17005 15282
imp 16712 17006
imp 17003 17007
imp 16989 17008
imp 16975 17009
imp 15739 17010
= 3778 1318
imp 15773 5168
* 6941 506
+ 17014 1
= 17015 1318
imp 17016 89
imp 15782 17017
imp 17018 89
imp 17019 89
all 17020
imp 17021 89
imp 15778 17022
imp 17023 89
imp 17013 17024
imp 17025 89
imp 15773 1621
* 6941 17
+ 17028 1
= 17029 1355
imp 17030 89
imp 15782 17031
imp 17032 89
imp 17033 89
all 17034
imp 17035 89
imp 15778 17036
imp 17037 89
imp 17027 17038
imp 17039 89
* 6647 208
= 6424 17041
= 1 15024
imp 17042 17043
imp 16728 17044
imp 17040 17045
imp 17026 17046
imp 17012 17047
imp 15778 17048
all 17049
+ 1318 1355
= 17051 5321
imp 16739 2283
* 7091 127
+ 17054 1
= 17055 5321
imp 17056 89
imp 16744 17057
imp 17058 89
imp 17059 89
all 17060
imp 17061 89
imp 16736 17062
imp 17063 89
imp 17053 17064
imp 17065 89
imp 16739 1621
* 7091 17
+ 17068 1
= 17069 1318
imp 17070 89
imp 16744 17071
imp 17072 89
imp 17073 89
all 17074
imp 17075 89
imp 16736 17076
imp 17077 89
imp 17067 17078
imp 17079 89
= 16746 6416
imp 17081 89
imp 16744 17082
imp 17083 89
imp 17084 89
all 17085
imp 17086 89
imp 16736 17087
imp 17088 89
imp 16740 17089
imp 17090 89
* 6941 208
= 6655 17092
imp 17093 5217
imp 17091 17094
imp 17080 17095
imp 17066 17096
imp 17052 17097
imp 16736 17098
all 17099
all 17100
= 267 7634
imp 17102 89
all 17103
imp 17104 89
= 12230 6416
= 7091 0
imp 17107 2283
= 7 7731
imp 17109 89
all 17110
imp 17111 89
* 7634 127
+ 17113 1
= 17114 6416
imp 17115 89
imp 17112 17116
imp 17117 89
imp 17118 89
all 17119
imp 17120 89
imp 17105 17121
imp 17122 89
imp 17108 17123
imp 17124 89
imp 17107 1621
* 7634 17
+ 17127 1
= 17128 142
imp 17129 89
imp 17112 17130
imp 17131 89
imp 17132 89
all 17133
imp 17134 89
imp 17105 17135
imp 17136 89
imp 17126 17137
imp 17138 89
imp 17107 206
* 7634 5
+ 17141 1
= 17142 6647
imp 17143 89
imp 17112 17144
imp 17145 89
imp 17146 89
all 17147
imp 17148 89
imp 17105 17149
imp 17150 89
imp 17140 17151
imp 17152 89
* 7091 208
= 8116 17154
imp 17155 5217
imp 17153 17156
imp 17139 17157
imp 17125 17158
imp 17106 17159
imp 17105 17160
all 17161
all 17162
all 17163
= 267 7731
imp 17165 89
all 17166
imp 17167 89
= 669 6647
= 7634 0
imp 17170 2283
= 7 8034
imp 17172 89
all 17173
imp 17174 89
* 7731 127
+ 17176 1
= 17177 283
imp 17178 89
imp 17175 17179
imp 17180 89
imp 17181 89
all 17182
imp 17183 89
imp 17168 17184
imp 17185 89
imp 17171 17186
imp 17187 89
imp 17170 1621
* 7731 17
+ 17190 1
= 17191 142
imp 17192 89
imp 17175 17193
imp 17194 89
imp 17195 89
all 17196
imp 17197 89
imp 17168 17198
imp 17199 89
imp 17189 17200
imp 17201 89
imp 17170 206
* 7731 5
+ 17204 1
= 17205 6941
imp 17206 89
imp 17175 17207
imp 17208 89
imp 17209 89
all 17210
imp 17211 89
imp 17168 17212
imp 17213 89
imp 17203 17214
imp 17215 89
* 7634 208
= 9653 17217
imp 17218 5217
imp 17216 17219
imp 17202 17220
imp 17188 17221
imp 17169 17222
imp 17168 17223
all 17224
all 17225
all 17226
all 17227
= 267 8034
imp 17229 89
all 17230
imp 17231 89
= 7731 0
imp 17233 2283
= 7 8161
imp 17235 89
all 17236
imp 17237 89
* 8034 127
+ 17239 1
= 17240 283
imp 17241 89
imp 17238 17242
imp 17243 89
imp 17244 89
all 17245
imp 17246 89
imp 17232 17247
imp 17248 89
imp 17234 17249
imp 17250 89
imp 17233 1621
* 8034 17
+ 17253 1
= 17254 142
imp 17255 89
imp 17238 17256
imp 17257 89
imp 17258 89
all 17259
imp 17260 89
imp 17232 17261
imp 17262 89
imp 17252 17263
imp 17264 89
imp 17233 206
* 8034 5
+ 17267 1
= 17268 420
imp 17269 89
imp 17238 17270
imp 17271 89
imp 17272 89
all 17273
imp 17274 89
imp 17232 17275
imp 17276 89
imp 17266 17277
imp 17278 89
* 7731 208
= 284 17280
imp 17281 5217
imp 17279 17282
imp 17265 17283
imp 17251 17284
imp 670 17285
imp 17232 17286
all 17287
all 17288
all 17289
all 17290
all 17291
spec 5229 5321 5746
spec 17292 1326 17293
spec 17228 1363 17294
spec 17164 1242 17295
spec 17101 142 17296
spec 17050 127 17297
spec 17011 283 17298
mp 15716 17299 16784
mp 16973 17300 5746
mp 15733 17301 5746
mp 15946 17302 5746
mp 16697 17303 5746
subst 3597 283 420 16965 11909
subst 17005 420 283 17305 16963
mp 16972 17304 17306
subst 3597 283 669 17307 11909
mp 670 16970 17308
mp 16092 17309 5746
mp 15595 17310 5746
mp 15575 17311 5746
subst 2889 17 8 17312 8418
= 19 15585
subst 17314 669 283 17308 16044
subst 16050 8 17 17313 17315
subst 15583 15584 3429 16049 17316
imp 8159 8533
imp 6651 8177
all 17319
all 17320
imp 17321 13063
imp 17322 89
imp 17323 89
imp 415 17324
imp 17325 89
imp 17326 89
all 17327
imp 17328 89
imp 17329 89
all 17330
imp 17331 89
imp 17332 3977
imp 17333 89
imp 17334 89
all 17335
imp 17336 89
imp 17337 13267
imp 17338 89
imp 17339 89
imp 15640 17340
imp 17341 89
imp 17342 89
imp 17318 17343
imp 17344 89
imp 17345 89
all 17346
imp 17347 89
imp 8154 17348
imp 8222 7574
imp 17350 89
imp 17349 17351
imp 17352 89
imp 17353 89
imp 13243 17354
imp 17355 89
imp 17356 89
all 17357
imp 17358 89
imp 8266 8645
imp 1621 8645
imp 8112 8284
all 17362
all 17363
imp 17364 13232
imp 17365 89
imp 17366 89
imp 415 17367
imp 17368 89
imp 17369 89
all 17370
imp 17371 89
imp 17372 89
all 17373
imp 17374 89
imp 17375 3977
imp 17376 89
imp 17377 89
all 17378
imp 17379 89
imp 17380 13435
imp 17381 89
imp 17382 89
imp 17361 17383
imp 17384 89
imp 17385 89
imp 17360 17386
imp 17387 89
imp 17388 89
all 17389
imp 17390 89
imp 8261 17391
imp 8329 8533
imp 17393 89
imp 17392 17394
imp 17395 89
imp 17396 89
imp 13412 17397
imp 17398 89
imp 17399 89
all 17400
imp 17401 89
imp 15700 13502
imp 17403 89
imp 17404 89
all 17405
imp 17406 89
= 1242 15706
imp 17407 17408
imp 17402 17409
imp 13568 13633
imp 17411 89
imp 17412 89
all 17413
imp 17414 89
imp 11460 13658
imp 17416 89
imp 17417 89
all 17418
imp 17419 89
+ 1 506
= 5 17421
imp 17420 17422
imp 17415 17423
all 17424
imp 13726 13852
imp 17426 89
imp 17427 89
all 17428
imp 17429 89
imp 17430 15767
all 17431
all 17432
imp 16712 17433
imp 8154 17434
spec 15812 1326 15813
spec 17435 283 17436
mp 8027 17437 5746
mp 16697 17438 5746
spec 17425 671 17439
spec 17410 17 17440
mp 17359 17441 5746
mp 16092 17442 5746
subst 15580 15581 3429 17317 17443
mp 15579 5746 17444
intro 17445
gen 17446
mp 15577 15578 17447
intro 17448
dne 17449
mp 15570 5746 17450
intro 17451
gen 17452
mp 15568 15569 17453
intro 17454
dne 17455
mp 15561 5746 17456
intro 17457
gen 17458
mp 15550 15560 17459
intro 17460
dne 17461
mp 15523 5746 17462
intro 17463
gen 17464
mp 15521 15522 17465
intro 17466
dne 17467
mp 15497 5746 17468
intro 17469
gen 17470
mp 15495 15496 17471
intro 17472
dne 17473
mp 15475 5746 17474
intro 17475
gen 17476
mp 15458 15474 17477
intro 17478
dne 17479
mp 15434 5746 17480
intro 17481
gen 17482
mp 211 15433 17483
intro 17484
dne 17485
mp 12909 5746 17486
intro 17487
gen 17488
mp 15370 15389 17489
intro 17490
dne 17491
intro 17492
intro 17493
intro 17494
intro 17495
intro 17496
intro 17497
gen 17498
gen 17499
gen 17500
gen 17501
gen 17502
gen 17503
gen 17504
intro 17505
gen 17506
mp 14739 15368 17507
intro 17508
gen 17509
mp 5492 14702 17510
intro 17511
= 253 5
imp 17513 89
all 17514
imp 17515 89
= 8 246
imp 17517 89
all 17518
imp 17519 89
spec 229 1 5746
spec 228 18 17521
s 246
= 7 17523
imp 17524 89
all 17525
imp 17526 89
spec 856 1 5746
spec 855 18 17528
s 6
+ 17530 1
s 17523
= 17531 17532
imp 17533 89
all 17534
imp 17535 89
+ 424 1
= 17537 6
imp 17538 89
all 17539
imp 17540 89
imp 17541 201
s 18
spec 856 208 5746
spec 17542 17543 17544
* 6 506
s 17546
+ 17547 1
* 17532 506
= 17548 17549
imp 17550 89
all 17551
imp 17552 89
s 669
s 17554
* 17555 5
= 678 17556
imp 17557 89
all 17558
imp 17559 89
= 17537 17555
imp 17561 89
all 17562
imp 17563 89
imp 17560 17564
+ 12842 1
= 17566 69
imp 17567 89
all 17568
imp 17569 89
s 304
+ 17571 1
= 17572 17
imp 17573 89
all 17574
imp 17575 89
imp 17570 17576
all 17577
s 17543
spec 5162 208 5746
spec 17578 17579 17580
spec 17565 420 17581
* 17555 558
= 7 17583
imp 17584 89
all 17585
imp 17586 89
* 208 420
* 506 6
= 17589 1
* 1 420
+ 17591 420
= 1 17546
= 17546 1
* 267 420
+ 51 5
* 17596 506
= 17597 1
+ 420 17591
= 3326 17421
spec 15 420 5746
spec 17600 17591 17601
* 51 420
+ 17603 17591
* 51 506
+ 17605 507
+ 1 507
= 17606 17607
spec 56 420 5746
refl 17604
law 17610
subst 17608 17603 420 17609 17611
* 17596 1
+ 55 59
= 17613 17614
all 17615
spec 80 51 5746
spec 17616 1 17617
spec 17615 420 17618
subst 17598 17604 17599 17612 17619
subst 17598 17599 17592 17602 17620
* 1 506
= 17546 17622
= 6 1
spec 15 1 5746
spec 14 51 17625
+ 5 51
= 1 17627
= 17627 1
+ 1 0
s 17630
+ 5 0
s 17632
= 17633 208
add0 1
law 17635
refl 17631
law 17637
subst 17634 17630 1 17636 17638
addS 1 0
law 17640
subst 17629 17631 208 17639 17641
refl 4763
law 17643
subst 17628 4763 208 17642 17644
subst 17624 4763 267 17626 17645
refl 17588
law 17647
subst 17623 208 267 17646 17648
subst 17594 17595 17592 17621 17649
subst 17593 17588 17592 17650 17648
* 420 267
* 506 17596
= 17653 1
* 420 51
+ 17655 2785
* 506 51
+ 17657 5202
= 17658 1
+ 420 2785
+ 506 5202
= 17661 3326
= 3370 17622
spec 66 420 5746
spec 17663 1 17664
refl 17660
law 17666
subst 17662 2785 17591 17665 17667
+ 1 5202
= 17658 17669
spec 53 420 5746
refl 17656
law 17672
subst 17670 17655 420 17671 17673
subst 17659 17660 17599 17668 17674
* 506 267
+ 17657 3370
= 17676 17677
* 558 8
* 558 5
+ 17680 5534
= 17679 17681
all 17682
spec 74 420 5746
spec 17683 51 17684
spec 17678 1 17685
subst 17654 17656 17599 17675 17686
subst 17654 17599 17592 17602 17687
= 17589 3370
refl 5215
law 17690
subst 17689 208 267 17646 17691
subst 17590 17652 17592 17688 17692
subst 17590 17592 17588 17651 17693
subst 15097 5215 17588 17694 5746
= 9911 5
imp 17696 89
all 17697
imp 17698 89
* 420 17579
* 17579 420
* 506 17532
= 17702 1
* 17 420
+ 420 420
+ 17704 17705
+ 421 17706
= 1 17549
= 17549 1
+ 51 7496
+ 51 17710
* 17711 420
+ 51 10587
+ 51 17713
* 17714 506
= 17715 1
+ 17704 420
+ 421 17717
+ 420 17718
* 17 506
* 127 506
+ 17721 506
+ 17720 17722
+ 506 17723
= 17724 1
+ 420 17717
+ 421 17726
+ 506 17722
+ 17720 17728
+ 17720 1
= 17729 17730
+ 17721 1
+ 506 17732
+ 17721 3326
= 17733 17734
+ 558 8
+ 5 5505
= 17736 17737
all 17738
spec 34 420 5746
spec 17739 17704 17740
spec 17735 420 17741
refl 17727
law 17743
subst 17731 17726 17706 17742 17744
+ 506 17730
+ 17720 3326
= 17746 17747
spec 17739 421 17740
spec 17748 17717 17749
subst 17725 17727 17707 17745 17750
* 17710 420
+ 17603 17752
* 17713 506
+ 17605 17754
= 17755 1
+ 420 17752
+ 506 17754
= 17758 3326
= 17754 1
+ 421 17704
+ 420 17761
+ 17720 17721
+ 506 17763
= 17764 1
+ 420 17704
+ 421 17766
+ 506 17721
+ 17720 17768
= 17769 17730
spec 17600 17704 17601
refl 17767
law 17772
subst 17770 17766 17717 17771 17773
spec 17748 17704 17749
subst 17765 17767 17718 17774 17775
* 7496 420
+ 17603 17777
* 10587 506
+ 17605 17779
= 17780 1
+ 420 17777
+ 506 17779
= 17783 3326
* 10587 1
+ 70 842
= 17785 17786
* 150 1
+ 842 59
= 17788 17789
all 17790
spec 80 5 5746
spec 17791 17 17792
spec 17787 420 17793
refl 17782
law 17795
subst 17784 17777 17761 17794 17796
+ 1 17779
= 17780 17798
refl 17778
law 17800
subst 17799 17603 420 17609 17801
subst 17781 17782 17762 17797 17802
* 17713 1
+ 55 17785
= 17804 17805
spec 17616 7496 17617
spec 17806 420 17807
subst 17760 17778 17762 17803 17808
subst 17760 17762 17718 17776 17809
refl 17757
law 17811
subst 17759 17752 17718 17810 17812
+ 1 17754
= 17755 17814
refl 17753
law 17816
subst 17815 17603 420 17609 17817
subst 17756 17757 17719 17813 17818
* 17714 1
+ 55 17804
= 17820 17821
spec 17616 17710 17617
spec 17822 420 17823
subst 17716 17753 17719 17819 17824
subst 17716 17719 17707 17751 17825
= 17549 17622
= 17532 1
+ 17710 51
+ 17713 51
= 17830 1
+ 7496 51
+ 51 17832
+ 10587 51
+ 51 17834
= 17835 267
= 17834 1
+ 51 17
+ 5 17838
+ 17 267
+ 51 25
= 17840 17841
spec 15989 51 15990
spec 17842 17 17843
+ 17 51
+ 5 17845
+ 127 51
+ 17 17847
= 17848 25
spec 10613 51 10614
refl 17846
law 17851
subst 17849 17845 17838 17850 17852
+ 10587 1
+ 17 128
= 17854 17855
spec 10630 17 10631
spec 17856 51 17857
subst 17837 17846 17839 17853 17858
subst 17837 17839 17710 17844 17859
refl 17833
law 17861
subst 17836 17832 17710 17860 17862
+ 17713 1
+ 51 17854
= 17864 17865
+ 17596 1
+ 51 8
= 17867 17868
all 17869
spec 23 51 5746
spec 17870 7496 17871
spec 17866 51 17872
subst 17831 17833 17711 17863 17873
s 17710
= 1 17830
+ 17710 0
s 17877
+ 17713 0
s 17879
= 17880 208
add0 17710
law 17882
refl 17878
law 17884
subst 17881 17877 17710 17883 17885
addS 17710 0
law 17887
subst 17831 17878 17875 17886 17888
refl 17829
law 17890
subst 17876 17829 17875 17889 17891
= 17532 208
= 17523 1
s 7496
= 1 17834
+ 7496 0
s 17897
+ 10587 0
s 17899
= 17900 208
add0 7496
law 17902
refl 17898
law 17904
subst 17901 17897 7496 17903 17905
addS 7496 0
law 17907
subst 17837 17898 17895 17906 17908
refl 17832
law 17910
subst 17896 17832 17895 17909 17911
= 17523 208
refl 17543
law 17914
subst 17913 18 7496 10615 17915
subst 17894 17895 17832 17912 17916
subst 17894 17832 17710 17860 17917
refl 17579
law 17919
subst 17893 17543 17710 17918 17920
subst 17828 17875 17829 17892 17921
subst 17828 17829 17711 17874 17922
refl 17701
law 17924
subst 17827 17579 17711 17923 17925
subst 17709 17712 17707 17826 17926
subst 17708 17701 17707 17927 17925
* 420 17711
* 506 17714
= 17930 1
* 420 17710
+ 17655 17932
* 506 17713
+ 17657 17934
= 17935 1
+ 420 17932
+ 506 17934
= 17938 3326
= 17934 1
* 420 7496
+ 17655 17941
* 506 10587
+ 17657 17943
= 17944 1
+ 420 17941
+ 506 17943
= 17947 3326
= 17943 1
* 420 5
* 420 17
+ 17950 17951
+ 5188 5174
= 17953 1
+ 421 17951
+ 17720 5174
= 17956 17730
spec 17663 17 17664
refl 17955
law 17959
subst 17957 17951 17704 17958 17960
+ 1 5174
= 17953 17962
spec 17663 5 17664
refl 17952
law 17965
subst 17963 17950 421 17964 17966
subst 17954 17955 17761 17961 17967
* 506 25
+ 5188 3370
= 17969 17970
spec 17683 5 17684
spec 17971 17 17972
subst 17949 17952 17761 17968 17973
refl 17946
law 17975
subst 17948 17941 17761 17974 17976
+ 1 17943
= 17944 17978
refl 17942
law 17980
subst 17979 17655 420 17671 17981
subst 17945 17946 17762 17977 17982
spec 17678 7496 17685
subst 17940 17942 17762 17983 17984
subst 17940 17762 17718 17776 17985
refl 17937
law 17987
subst 17939 17932 17718 17986 17988
+ 1 17934
= 17935 17990
refl 17933
law 17992
subst 17991 17655 420 17671 17993
subst 17936 17937 17719 17989 17994
spec 17678 17710 17685
subst 17931 17933 17719 17995 17996
subst 17931 17719 17707 17751 17997
= 17702 3370
refl 17700
law 18000
subst 17999 17579 17711 17923 18001
subst 17703 17929 17707 17998 18002
subst 17703 17707 17701 17928 18003
* 558 17555
= 7 18005
imp 18006 89
all 18007
imp 18008 89
s 1846
= 18010 208
refl 17554
law 18012
subst 18011 669 283 5746 18013
+ 284 281
+ 18015 1
= 18016 17702
imp 18017 89
all 18018
imp 18019 89
s 18010
+ 18021 1
= 18022 18015
imp 18023 89
all 18024
imp 18025 89
s 3765
+ 18027 1
+ 501 284
= 18028 18029
imp 18030 89
all 18031
imp 18032 89
+ 18029 1
= 18034 5
imp 18035 89
all 18036
imp 18037 89
= 18028 5
imp 18039 89
all 18040
imp 18041 89
imp 18038 18042
imp 18033 18043
s 3438
+ 18045 1
= 18046 17
imp 18047 89
all 18048
imp 18049 89
= 18046 5
imp 18051 89
all 18052
imp 18053 89
imp 123 18054
imp 18050 18055
all 18056
+ 281 304
spec 140 17555 5746
spec 18057 18058 18059
spec 18044 17700 18060
= 17555 18058
= 18021 1
imp 18063 18042
spec 125 17555 5746
spec 18064 18058 18065
+ 51 15174
+ 51 18067
= 1 18015
= 18015 1
+ 51 142
+ 51 127
+ 18071 18072
+ 51 283
+ 18074 18071
= 18075 1
+ 142 18072
+ 51 18077
+ 283 18071
+ 51 18079
= 18080 267
= 18079 1
+ 51 669
+ 51 1846
= 18084 267
refl 18083
law 18086
subst 18085 669 15174 15286 18087
+ 283 267
+ 51 2638
= 18089 18090
spec 16011 51 16012
spec 18091 127 18092
subst 18082 18083 18067 18088 18093
refl 18078
law 18095
subst 18081 18077 18067 18094 18096
+ 18074 1
= 18098 18090
spec 17870 142 17871
spec 18099 18072 18100
subst 18076 18078 18068 18097 18101
+ 18071 304
+ 18074 281
= 18104 18098
= 281 1
= 143 15915
spec 15 127 5746
spec 18107 51 18108
+ 142 51
= 1 18110
= 18110 1
s 15192
s 14970
= 18114 208
refl 18113
law 18116
subst 18115 15192 127 15199 18117
addS 127 0
law 18119
subst 18112 18113 304 18118 18120
refl 17847
law 18122
subst 18111 17847 304 18121 18123
subst 18106 17847 18072 18109 18124
refl 18103
law 18126
subst 18105 304 18072 18125 18127
+ 1 281
= 18015 18129
= 284 1
spec 15284 51 15285
+ 283 51
= 1 18133
= 18133 1
s 14948
= 18136 208
refl 18114
law 18138
subst 18137 14970 142 14980 18139
addS 142 0
law 18141
subst 18135 18114 281 18140 18142
refl 18110
law 18144
subst 18134 18110 281 18143 18145
subst 18131 18110 18071 18132 18146
refl 18058
law 18148
subst 18130 281 18071 18147 18149
subst 18070 18103 18073 18128 18150
subst 18070 18073 18068 18102 18151
subst 18069 18058 18068 18152 18149
+ 18067 51
+ 51 15152
+ 18155 51
= 18156 1
+ 15174 51
+ 51 18158
+ 15152 51
+ 51 18160
= 18161 267
= 18160 1
+ 127 18071
+ 142 267
+ 51 143
= 18165 18166
all 16007
spec 34 127 5746
spec 18168 51 18169
spec 18167 142 18170
+ 127 18110
+ 142 18133
= 18173 143
refl 18172
law 18175
subst 18174 18110 18071 18132 18176
+ 142 2638
= 15153 18178
+ 1003 1
= 18180 16005
all 18181
spec 23 127 5746
spec 18182 142 18183
spec 18179 51 18184
subst 18163 18172 18164 18177 18185
subst 18163 18164 18067 18171 18186
refl 18159
law 18188
subst 18162 18158 18067 18187 18189
+ 18155 1
+ 51 15153
= 18191 18192
spec 17870 15174 17871
spec 18193 51 18194
subst 18157 18159 18068 18190 18195
s 18067
= 1 18156
+ 18067 0
s 18199
+ 18155 0
s 18201
= 18202 208
add0 18067
law 18204
refl 18200
law 18206
subst 18203 18199 18067 18205 18207
addS 18067 0
law 18209
subst 18157 18200 18197 18208 18210
refl 18154
law 18212
subst 18198 18154 18197 18211 18213
= 18021 208
= 18010 1
s 15174
= 1 18160
+ 15174 0
s 18219
+ 15152 0
s 18221
= 18222 208
add0 15174
law 18224
refl 18220
law 18226
subst 18223 18219 15174 18225 18227
addS 15174 0
law 18229
subst 18163 18220 18217 18228 18230
refl 18158
law 18232
subst 18218 18158 18217 18231 18233
subst 18011 669 15174 15286 18013
subst 18216 18217 18158 18234 18235
subst 18216 18158 18067 18187 18236
refl 17555
law 18238
subst 18215 17554 18067 18237 18239
subst 18063 18197 18154 18214 18240
subst 18063 18154 18068 18196 18241
subst 18063 18068 18058 18153 18242
mp 18062 18066 18243
mp 18026 18061 18244
* 506 304
* 506 183
+ 18246 18247
+ 18248 1
= 18249 17702
imp 18250 89
all 18251
imp 18252 89
= 18016 18248
imp 18254 89
all 18255
imp 18256 89
* 558 304
+ 9809 18258
= 18034 18259
imp 18260 89
all 18261
imp 18262 89
+ 18259 1
= 18264 5
imp 18265 89
all 18266
imp 18267 89
imp 18268 18038
imp 18263 18269
+ 732 501
+ 18271 1
= 18272 17
imp 18273 89
all 18274
imp 18275 89
= 18272 5
imp 18277 89
all 18278
imp 18279 89
imp 123 18280
imp 18276 18281
all 18282
* 420 183
* 420 6
+ 18284 18285
spec 140 18058 5746
spec 18283 18286 18287
spec 18270 17700 18288
= 282 18247
imp 18290 89
all 18291
imp 18292 89
= 695 18246
imp 18294 89
all 18295
imp 18296 89
= 5575 9809
imp 18298 89
all 18299
imp 18300 89
= 695 5
imp 18302 89
all 18303
imp 18304 89
+ 9809 5
= 18034 18306
imp 18307 89
all 18308
imp 18309 89
imp 18305 18310
imp 18301 18311
= 1304 9810
imp 18313 89
all 18314
imp 18315 89
+ 732 17
+ 18317 1
+ 9810 5
= 18318 18319
imp 18320 89
all 18321
imp 18322 89
imp 123 18323
imp 18316 18324
all 18325
= 5942 127
imp 18327 89
all 18328
imp 18329 89
+ 696 17
+ 18331 1
= 18332 150
imp 18333 89
all 18334
imp 18335 89
imp 123 18336
imp 18330 18337
all 18338
all 18339
spec 159 281 5746
spec 18340 18284 18341
spec 18326 304 18342
spec 18312 18285 18343
= 267 558
imp 18345 89
all 18346
imp 18347 89
imp 6130 206
= 7 724
imp 18350 89
all 18351
imp 18352 89
+ 17680 1
= 18354 420
imp 18355 89
imp 18353 18356
imp 18357 89
imp 18358 89
all 18359
imp 18360 89
imp 18348 18361
imp 18362 89
imp 18349 18363
imp 18364 89
* 558 6
= 5575 18366
imp 18367 89
all 18368
imp 18369 89
imp 18365 18370
imp 18348 18371
= 2875 506
imp 18373 89
imp 966 18374
imp 18375 89
imp 18376 89
all 18377
imp 18378 89
imp 620 18379
imp 18380 89
imp 3086 18381
imp 18382 89
= 1304 5050
imp 18384 89
all 18385
imp 18386 89
imp 18383 18387
imp 620 18388
all 18389
spec 5058 142 5746
spec 18390 420 18391
spec 18372 17 18392
mp 5167 18393 5746
mp 5186 18394 5746
mp 18297 18344 18395
= 18354 283
imp 18397 89
imp 18353 18398
imp 18399 89
imp 18400 89
all 18401
imp 18402 89
imp 18348 18403
imp 18404 89
imp 18349 18405
imp 18406 89
= 695 18366
imp 18408 89
all 18409
imp 18410 89
imp 18407 18411
imp 18348 18412
= 2875 420
imp 18414 89
imp 966 18415
imp 18416 89
imp 18417 89
all 18418
imp 18419 89
imp 620 18420
imp 18421 89
imp 3086 18422
imp 18423 89
= 5575 5050
imp 18425 89
all 18426
imp 18427 89
imp 18424 18428
imp 620 18429
all 18430
spec 5058 127 5746
spec 18431 420 18432
spec 18413 5 18433
mp 5167 18434 5746
mp 5200 18435 5746
mp 18293 18396 18436
mp 18257 18289 18437
= 18286 17700
= 18248 1
imp 18440 18268
spec 125 18286 5746
spec 18441 17700 18442
= 1 17702
subst 18444 17700 17707 18003 18001
+ 421 420
+ 17717 18446
+ 17720 506
+ 17722 18448
= 18449 1
+ 421 17705
+ 17704 18451
+ 17721 17730
+ 17720 17732
= 18453 18454
* 142 558
+ 18456 8
+ 18456 1
+ 5 18458
= 18457 18459
all 18460
spec 34 17704 5746
spec 18461 421 18462
spec 18455 17705 18463
+ 420 18446
+ 17704 18465
+ 506 18448
+ 17721 18467
= 18468 17732
spec 17748 420 17749
refl 18466
law 18471
subst 18469 18465 18451 18470 18472
+ 17722 1
= 18474 17734
+ 18456 5
+ 18476 1
= 18477 18457
all 18478
spec 23 17704 5746
spec 18479 420 18480
spec 18475 18446 18481
subst 18450 18466 18452 18473 18482
subst 18450 18452 17707 18464 18483
+ 17717 18285
+ 17722 18247
= 18486 18474
= 18247 1
* 420 17596
* 506 17838
= 18490 1
+ 420 421
spec 17600 421 17601
+ 17655 17950
+ 17657 5188
= 18495 1
+ 420 17950
+ 506 5188
= 18498 3326
refl 18497
law 18500
subst 18499 17950 421 17964 18501
+ 1 5188
= 18495 18503
refl 18494
law 18505
subst 18504 17655 420 17671 18506
subst 18496 18497 18492 18502 18507
spec 17678 5 17685
subst 18491 18494 18492 18508 18509
subst 18491 18492 18446 18493 18510
= 18247 3370
= 183 1
spec 16040 51 16041
= 1 17845
= 17845 1
+ 17 0
s 18517
= 18518 208
add0 5
law 18520
refl 17633
law 18522
subst 18519 17632 5 18521 18523
addS 5 0
law 18525
subst 18516 17633 6 18524 18526
refl 17627
law 18528
subst 18515 17627 6 18527 18529
subst 18513 17627 17596 18514 18530
refl 18285
law 18532
subst 18512 6 17596 18531 18533
subst 18488 18489 18446 18511 18534
refl 18485
law 18536
subst 18487 18285 18446 18535 18537
+ 1 18247
= 18248 18539
= 18246 1
* 420 17838
* 506 18072
= 18543 1
+ 17655 17951
+ 17657 5174
= 18546 1
+ 420 17951
+ 506 5174
= 18549 3326
refl 18548
law 18551
subst 18550 17951 17704 17958 18552
= 18546 17962
refl 18545
law 18555
subst 18554 17655 420 17671 18556
subst 18547 18548 17766 18553 18557
spec 17678 17 17685
subst 18544 18545 17766 18558 18559
subst 18544 17766 17717 17771 18560
= 18246 3370
= 304 1
= 1 17847
= 17847 1
= 18113 208
add0 17
law 18567
refl 18518
law 18569
subst 18566 18517 17 18568 18570
addS 17 0
law 18572
subst 18565 18518 183 18571 18573
refl 17845
law 18575
subst 18564 17845 183 18574 18576
subst 18563 17845 17838 17850 18577
refl 18284
law 18579
subst 18562 183 17838 18578 18580
subst 18541 18542 17717 18561 18581
refl 18286
law 18583
subst 18540 18284 17717 18582 18584
subst 18440 18485 18447 18538 18585
subst 18440 18447 17707 18484 18586
subst 18440 17707 17700 18445 18587
mp 18439 18443 18588
mp 18253 18438 18589
mp 18020 18245 18590
subst 18009 17554 284 18014 18591
subst 17699 17700 17701 18004 18592
subst 17587 284 17588 17695 18593
mp 17553 17582 18594
mp 17536 17545 18595
mp 17527 17529 18596
mp 17520 17522 18597
* 506 246
+ 18599 1
= 18600 420
imp 18601 89
all 18602
imp 18603 89
imp 17516 18604
imp 18604 17516
imp 18606 89
imp 18605 18607
+ 7491 1
= 18609 506
imp 18610 89
imp 18353 18611
imp 18612 89
imp 18613 89
all 18614
imp 18615 89
imp 18348 18616
imp 18617 89
imp 6131 18618
imp 18619 89
= 18354 506
imp 18621 89
all 18622
imp 18623 89
imp 219 18624
imp 18624 219
imp 18626 89
imp 18625 18627
imp 18628 89
imp 18620 18629
imp 18348 18630
= 7 671
imp 18632 89
all 18633
imp 18634 89
* 724 17
+ 18636 1
= 18637 558
imp 18638 89
imp 18635 18639
imp 18640 89
imp 18641 89
all 18642
imp 18643 89
imp 9529 18644
imp 18645 89
imp 6305 18646
imp 18647 89
* 724 5
+ 18649 1
= 18650 558
imp 18651 89
all 18652
imp 18653 89
imp 219 18654
imp 18654 219
imp 18656 89
imp 18655 18657
imp 18658 89
imp 18648 18659
imp 9529 18660
all 18661
= 3069 724
imp 18663 89
imp 3068 18664
imp 18665 89
imp 18666 89
all 18667
imp 18668 89
imp 1021 18669
imp 18670 89
imp 2284 18671
imp 18672 89
= 5001 724
imp 18674 89
all 18675
imp 18676 89
imp 219 18677
imp 18677 219
imp 18679 89
imp 18678 18680
imp 18681 89
imp 18673 18682
imp 1021 18683
all 18684
all 18685
spec 5073 283 5746
spec 18686 420 18687
spec 18662 1 18688
spec 18631 18 18689
mp 5167 18690 5746
mp 5214 18691 5746
mp 18606 5746 5746
intro 18693
intro 18694
mp 18608 18692 18695
intro 18696
dne 18697
+ 5174 5188
+ 18699 1
= 18700 420
imp 18701 89
all 18702
imp 18703 89
= 18600 18699
imp 18705 89
all 18706
imp 18707 89
* 558 669
+ 18709 1
* 558 142
+ 18711 10486
= 18710 18712
imp 18713 89
all 18714
imp 18715 89
+ 18712 1
= 18717 5
imp 18718 89
all 18719
imp 18720 89
= 18710 5
imp 18722 89
all 18723
imp 18724 89
imp 18721 18725
imp 18716 18726
* 724 1846
+ 18728 1
= 18729 17
imp 18730 89
all 18731
imp 18732 89
= 18729 5
imp 18734 89
all 18735
imp 18736 89
imp 123 18737
imp 18733 18738
all 18739
+ 17951 17950
* 420 18
spec 140 18742 5746
spec 18740 18741 18743
spec 18727 283 18744
= 18742 18741
= 18599 1
imp 18747 18725
spec 125 18742 5746
spec 18748 18741 18749
= 1 18699
= 18699 1
+ 17704 421
+ 1 17721
= 17732 18754
spec 15 17704 5746
spec 18755 421 18756
+ 17704 17950
+ 17721 5188
= 18759 17732
refl 18758
law 18761
subst 18760 17950 421 17964 18762
= 18699 18503
refl 18741
law 18765
subst 18764 17951 17704 17958 18766
subst 18752 18758 18753 18763 18767
subst 18752 18753 17761 18757 18768
subst 18751 18741 17761 18769 18766
= 18599 3370
refl 18742
law 18772
subst 18771 18 7496 10615 18773
subst 18747 17941 17761 17974 18774
subst 18747 17761 18741 18770 18775
mp 18746 18750 18776
mp 18708 18745 18777
= 14918 420
imp 18779 89
all 18780
imp 18781 89
= 18700 1846
imp 18783 89
all 18784
imp 18785 89
= 18717 3764
imp 18787 89
all 18788
imp 18789 89
imp 14935 18721
imp 18790 18791
* 724 283
+ 18793 11764
+ 18794 1
= 18795 17
imp 18796 89
all 18797
imp 18798 89
= 18795 5
imp 18800 89
all 18801
imp 18802 89
imp 123 18803
imp 18799 18804
all 18805
spec 140 18741 5746
spec 18806 669 18807
spec 18792 283 18808
all 5191
imp 18810 89
all 5177
imp 18812 89
+ 18711 1
= 18814 420
imp 18815 89
all 18816
imp 18817 89
+ 10486 1
= 18819 5
imp 18820 89
all 18821
imp 18822 89
= 18717 15024
imp 18824 89
all 18825
imp 18826 89
imp 18823 18827
imp 18818 18828
+ 18793 1
= 18830 506
imp 18831 89
all 18832
imp 18833 89
+ 18793 17
+ 18835 1
= 18836 15037
imp 18837 89
all 18838
imp 18839 89
imp 123 18840
imp 18834 18841
all 18842
* 671 420
+ 18844 1
= 18845 127
imp 18846 89
all 18847
imp 18848 89
+ 18844 17
+ 18850 1
= 18851 150
imp 18852 89
all 18853
imp 18854 89
imp 123 18855
imp 18849 18856
all 18857
all 18858
spec 159 17951 5746
spec 18859 142 18860
spec 18843 17950 18861
spec 18829 127 18862
all 18356
imp 18864 89
imp 18365 18865
all 18374
imp 18867 89
imp 18383 18868
all 18869
spec 5036 142 5746
spec 18870 420 18871
spec 18866 17 18872
mp 5186 18873 5746
mp 18813 18863 18874
all 18398
imp 18876 89
imp 18407 18877
all 18415
imp 18879 89
imp 18424 18880
all 18881
spec 5036 127 5746
spec 18882 420 18883
spec 18878 5 18884
mp 5200 18885 5746
mp 18811 18875 18886
mp 18786 18809 18887
spec 15069 283 15070
mp 670 18889 5746
mp 18782 18888 18890
mp 18704 18778 18891
mp 18604 18698 18892
mp 17516 18598 18893
intro 18894
intro 18895
intro 18896
intro 18897
intro 18898
intro 18899
gen 18900
gen 18901
gen 18902
gen 18903
gen 18904
gen 18905
gen 18906
mp 5230 17512 18907
intro 18908
imp 922 89
imp 876 966
spec 279 5 5746
spec 18911 17 18912
= 5155 163
imp 18914 89
all 18915
imp 18916 89
spec 196 70 5746
= 2875 163
imp 18919 89
all 18920
imp 18921 89
= 2235 896
imp 18923 89
all 18924
imp 18925 89
= 3069 5
imp 18927 89
all 18928
imp 18929 89
= 2235 5
imp 18931 89
all 18932
imp 18933 89
imp 18930 18934
imp 18926 18935
= 2467 17
imp 18937 89
all 18938
imp 18939 89
= 2467 5
imp 18941 89
all 18942
imp 18943 89
imp 123 18944
imp 18940 18945
all 18946
spec 140 945 5746
spec 18947 59 18948
spec 18936 70 18949
mp 5159 18950 5746
= 3069 3006
imp 18952 89
all 18953
imp 18954 89
imp 123 18955
imp 1930 18956
= 162 2974
imp 18958 89
all 18959
imp 18960 89
imp 123 18961
imp 1626 18962
all 18963
= 2638 127
imp 18965 89
all 18966
imp 18967 89
* 283 17
+ 18969 1
= 18970 163
imp 18971 89
all 18972
imp 18973 89
imp 123 18974
imp 18968 18975
all 18976
all 18977
spec 172 5 5746
spec 18978 17 18979
spec 18964 1 18980
spec 18957 1 18981
mp 922 18982 5746
spec 107 1 5746
mp 107 18983 18984
mp 18922 18951 18985
mp 18917 18918 18986
intro 18987
mp 18910 18913 18988
intro 18989
gen 18990
gen 18991
gen 18992
mp 5163 18909 18993
intro 18994
s 4651
+ 18996 1
= 18997 5120
imp 18998 89
all 18999
imp 19000 89
+ 5125 4651
= 17 19002
imp 19003 89
all 19004
imp 19005 89
imp 19006 89
imp 19001 19007
imp 19008 89
imp 19009 89
imp 5118 19010
imp 19011 89
imp 19012 89
imp 415 19013
imp 19014 89
imp 19015 89
all 19016
imp 19017 89
imp 19018 89
all 19019
imp 19020 89
= 184 696
imp 19022 89
all 19023
imp 19024 89
imp 19025 2300
all 19026
all 19027
* 9818 5
s 19029
= 282 19030
imp 19031 89
all 19032
imp 19033 89
* 1 19030
+ 19035 142
= 17 19036
imp 19037 89
all 19038
imp 19039 89
imp 19040 89
imp 19034 19041
imp 19042 89
imp 19043 89
imp 19028 19044
imp 19045 89
imp 19046 89
imp 415 19047
imp 19048 89
imp 19049 89
all 19050
imp 19051 89
imp 19052 89
all 19053
imp 19054 89
= 444 19030
imp 19056 89
all 19057
imp 19058 89
+ 19035 127
= 17 19060
imp 19061 89
all 19062
imp 19063 89
imp 19064 89
imp 19059 19065
imp 19066 89
imp 19067 89
imp 19028 19068
imp 19069 89
imp 19070 89
imp 415 19071
imp 19072 89
imp 19073 89
all 19074
imp 19075 89
imp 19076 89
all 19077
imp 19078 89
imp 19079 119
imp 19055 19080
= 184 1250
imp 19082 89
all 19083
imp 19084 89
imp 19085 2568
all 19086
all 19087
* 9910 5
s 19089
= 282 19090
imp 19091 89
all 19092
imp 19093 89
* 1 19090
+ 19095 142
= 17 19096
imp 19097 89
all 19098
imp 19099 89
imp 19100 89
imp 19094 19101
imp 19102 89
imp 19103 89
imp 19088 19104
imp 19105 89
imp 19106 89
imp 415 19107
imp 19108 89
imp 19109 89
all 19110
imp 19111 89
imp 19112 89
all 19113
imp 19114 89
= 444 19090
imp 19116 89
all 19117
imp 19118 89
+ 19095 127
= 17 19120
imp 19121 89
all 19122
imp 19123 89
imp 19124 89
imp 19119 19125
imp 19126 89
imp 19127 89
imp 19088 19128
imp 19129 89
imp 19130 89
imp 415 19131
imp 19132 89
imp 19133 89
all 19134
imp 19135 89
imp 19136 89
all 19137
imp 19138 89
imp 19139 119
imp 19115 19140
all 19141
imp 2806 1586
imp 19143 89
imp 19144 89
imp 415 19145
imp 19146 89
imp 19147 89
all 19148
imp 19149 89
imp 19150 89
all 19151
imp 19152 89
imp 2817 119
imp 19153 19154
all 19155
all 19156
spec 2441 127 5746
spec 19157 183 19158
spec 19142 1 19159
spec 19081 5146 19160
mp 5145 19161 5746
s 17721
+ 19163 1
= 19164 19030
imp 19165 89
all 19166
imp 19167 89
+ 19035 17721
= 17 19169
imp 19170 89
all 19171
imp 19172 89
imp 19173 89
imp 19168 19174
imp 19175 89
imp 19176 89
imp 19028 19177
imp 19178 89
imp 19179 89
imp 415 19180
imp 19181 89
imp 19182 89
all 19183
imp 19184 89
imp 19185 89
all 19186
imp 19187 89
imp 3975 19188
imp 505 2568
all 19190
all 19191
* 127 558
s 19193
+ 19194 1
= 19195 528
imp 19196 89
all 19197
imp 19198 89
+ 533 19193
= 17 19200
imp 19201 89
all 19202
imp 19203 89
imp 19204 89
imp 19199 19205
imp 19206 89
imp 19207 89
imp 19192 19208
imp 19209 89
imp 19210 89
imp 415 19211
imp 19212 89
imp 19213 89
all 19214
imp 19215 89
imp 19216 89
all 19217
imp 19218 89
imp 4553 19219
all 19220
spec 2276 127 5746
spec 19221 17 19222
spec 19189 5 19223
mp 2436 19224 5746
mp 19021 19162 19225
intro 19226
intro 19227
gen 19228
gen 19229
gen 19230
gen 19231
mp 5153 18995 19232
intro 19233
+ 2465 1
= 19235 142
imp 19236 89
all 19237
imp 19238 89
* 283 304
= 282 19240
imp 19241 89
all 19242
imp 19243 89
imp 1309 206
= 7 420
imp 19246 89
all 19247
imp 19248 89
+ 2974 1
= 19250 142
imp 19251 89
imp 19249 19252
imp 19253 89
imp 19254 89
all 19255
imp 19256 89
imp 11424 19257
imp 19258 89
imp 19245 19259
imp 19260 89
imp 19261 262
imp 19244 19262
imp 19239 19263
imp 11424 19264
+ 17951 1
= 19266 283
imp 19267 89
all 19268
imp 19269 89
= 695 18284
imp 19271 89
all 19272
imp 19273 89
imp 3324 206
= 7 506
imp 19276 89
all 19277
imp 19278 89
+ 17950 1
= 19280 283
imp 19281 89
imp 19279 19282
imp 19283 89
imp 19284 89
all 19285
imp 19286 89
imp 11866 19287
imp 19288 89
imp 19275 19289
imp 19290 89
imp 19291 4901
imp 19274 19292
imp 19270 19293
imp 11866 19294
all 19295
= 5189 127
imp 19297 89
all 19298
imp 19299 89
= 444 18247
imp 19301 89
all 19302
imp 19303 89
= 5203 127
imp 19305 89
imp 5173 19306
imp 19307 89
imp 19308 89
all 19309
imp 19310 89
imp 5167 19311
imp 19312 89
imp 5201 19313
imp 19314 89
imp 19315 4901
imp 19304 19316
imp 19300 19317
imp 5167 19318
all 19319
all 19320
spec 5102 127 5746
spec 19321 17 19322
spec 19296 5 19323
spec 19265 1 19324
mp 907 19325 5746
= 2235 304
imp 19327 89
all 19328
imp 19329 89
= 2467 6
imp 19331 89
all 19332
imp 19333 89
= 19235 5
imp 19335 89
all 19336
imp 19337 89
imp 19334 19338
spec 856 163 5746
spec 19339 17 19340
+ 161 51
+ 19342 1
= 19343 304
imp 19344 89
all 19345
imp 19346 89
= 2235 19342
imp 19348 89
all 19349
imp 19350 89
+ 2465 51
= 2467 19352
imp 19353 89
all 19354
imp 19355 89
+ 19352 1
= 19357 5
imp 19358 89
all 19359
imp 19360 89
imp 19361 18944
imp 19356 19362
* 420 142
s 19364
+ 19365 1
= 19366 17
imp 19367 89
all 19368
imp 19369 89
= 19366 5
imp 19371 89
all 19372
imp 19373 89
imp 123 19374
imp 19370 19375
all 19376
+ 163 51
spec 140 5154 5746
spec 19377 19378 19379
spec 19363 183 19380
= 5154 19378
= 2234 1
imp 19383 18944
spec 125 5154 5746
spec 19384 19378 19385
+ 51 5146
= 1 19342
= 19342 1
+ 5146 51
+ 3223 1
+ 1 3223
= 19391 19392
spec 15 5146 5746
spec 19393 51 19394
= 19342 4763
= 2327 4556
spec 66 127 5746
spec 19397 5 19398
refl 19378
law 19400
subst 19396 163 5146 19399 19401
subst 19389 19390 19387 19395 19402
subst 19388 19378 19387 19403 19401
s 5146
+ 3223 51
= 1 19406
= 19406 1
+ 5146 0
s 19409
+ 3223 0
s 19411
= 19412 208
add0 5146
law 19414
refl 19410
law 19416
subst 19413 19409 5146 19415 19417
addS 5146 0
law 19419
subst 19408 19410 19405 19418 19420
refl 19390
law 19422
subst 19407 19390 19405 19421 19423
= 2234 208
refl 5154
law 19426
subst 19425 163 5146 19399 19427
subst 19383 19405 19390 19424 19428
subst 19383 19390 19387 19395 19429
subst 19383 19387 19378 19404 19430
mp 19382 19386 19431
mp 19351 19381 19432
+ 161 142
+ 19434 1
= 19435 304
imp 19436 89
all 19437
imp 19438 89
= 19343 19434
imp 19440 89
all 19441
imp 19442 89
+ 2465 283
= 19357 19444
imp 19445 89
all 19446
imp 19447 89
+ 19444 1
= 19449 5
imp 19450 89
all 19451
imp 19452 89
imp 19453 19361
imp 19448 19454
+ 19364 51
+ 19456 1
= 19457 17
imp 19458 89
all 19459
imp 19460 89
= 19457 5
imp 19462 89
all 19463
imp 19464 89
imp 123 19465
imp 19461 19466
all 19467
+ 163 127
spec 140 19378 5746
spec 19468 19469 19470
spec 19455 183 19471
= 162 161
imp 19473 89
all 19474
imp 19475 89
= 19235 2465
imp 19477 89
all 19478
imp 19479 89
+ 2465 5
= 19357 19481
imp 19482 89
all 19483
imp 19484 89
imp 271 19485
imp 19480 19486
+ 19364 1
= 19488 19364
imp 19489 89
all 19490
imp 19491 89
+ 19364 17
+ 19493 1
+ 19364 5
= 19494 19495
imp 19496 89
all 19497
imp 19498 89
imp 123 19499
imp 19492 19500
all 19501
* 506 283
+ 19503 1
= 19504 127
imp 19505 89
all 19506
imp 19507 89
+ 19503 17
+ 19509 1
= 19510 150
imp 19511 89
all 19512
imp 19513 89
imp 123 19514
imp 19508 19515
all 19516
all 19517
spec 159 163 5746
spec 19518 163 19519
spec 19502 51 19520
spec 19487 127 19521
spec 107 163 5746
mp 19476 19522 19523
mp 907 19524 5746
mp 19443 19472 19525
= 19469 183
= 19434 1
imp 19528 19453
spec 125 19469 5746
spec 19529 183 19530
= 1 304
refl 183
law 19533
subst 19532 183 5104 5746 19534
+ 5146 127
= 1 5079
= 5079 1
* 127 17596
* 142 17838
= 19540 1
+ 127 5146
spec 18107 5146 18108
* 127 51
+ 19544 163
* 142 51
+ 19546 161
= 19547 1
+ 127 163
+ 142 161
= 19550 143
refl 19549
law 19552
subst 19551 163 5146 19399 19553
+ 1 161
= 19547 19555
spec 53 127 5746
refl 19545
law 19558
subst 19556 19544 127 19557 19559
subst 19548 19549 19542 19554 19560
* 142 267
+ 19546 2327
= 19562 19563
* 283 8
+ 2974 2585
= 19565 19566
all 19567
spec 74 127 5746
spec 19568 51 19569
spec 19564 5 19570
subst 19541 19545 19542 19561 19571
subst 19541 19542 19536 19543 19572
= 5079 2327
refl 5104
law 19575
subst 19574 6 17596 18531 19576
subst 19538 19539 19536 19573 19577
subst 19537 5104 19536 19578 19576
= 19434 15915
refl 19469
law 19581
subst 19580 163 5146 19399 19582
subst 19528 19536 5104 19579 19583
subst 19528 5104 183 19535 19584
mp 19527 19531 19585
mp 19439 19526 19586
mp 19347 19433 19587
mp 19330 19341 19588
mp 5078 19326 19589
= 282 5
imp 19591 89
all 19592
imp 19593 89
spec 107 183 5746
subst 19594 183 5104 5746 19595
mp 5083 19590 19596
mp 5095 19597 5746
intro 19598
intro 19599
intro 19600
gen 19601
gen 19602
gen 19603
gen 19604
mp 5111 19234 19605
intro 19606
spec 228 5 17521
= 444 5
imp 19609 89
all 19610
imp 19611 89
imp 19612 89
imp 19613 868
spec 1523 5 5746
spec 19614 1 19615
= 444 127
imp 19617 89
all 19618
imp 19619 89
spec 196 17 5746
+ 5079 1
= 19622 127
imp 19623 89
all 19624
imp 19625 89
+ 19240 1
= 19627 5
imp 19628 89
all 19629
imp 19630 89
imp 19631 19594
imp 19244 19632
= 695 17
imp 19634 89
all 19635
imp 19636 89
imp 123 18305
imp 19637 19638
all 19639
spec 140 183 5746
spec 19640 5104 19641
spec 19633 17 19642
mp 5083 19643 5746
imp 201 19626
imp 19626 201
imp 19646 89
imp 19645 19647
= 18970 142
imp 19649 89
imp 19249 19650
imp 19651 89
imp 19652 89
all 19653
imp 19654 89
imp 11424 19655
imp 19656 89
imp 2803 19657
imp 19658 89
all 19252
imp 19660 89
imp 219 19661
imp 19661 219
imp 19663 89
imp 19662 19664
imp 19665 89
imp 19659 19666
imp 11424 19667
imp 19279 19268
imp 19669 89
imp 19670 89
all 19671
imp 19672 89
imp 11866 19673
imp 19674 89
imp 4674 19675
imp 19676 89
all 19282
imp 19678 89
imp 219 19679
imp 19679 219
imp 19681 89
imp 19680 19682
imp 19683 89
imp 19677 19684
imp 11866 19685
all 19686
= 3069 420
imp 19688 89
imp 3068 19689
imp 19690 89
imp 19691 89
all 19692
imp 19693 89
imp 1021 19694
imp 19695 89
imp 2284 19696
imp 19697 89
= 5001 420
imp 19699 89
all 19700
imp 19701 89
imp 219 19702
imp 19702 219
imp 19704 89
imp 19703 19705
imp 19706 89
imp 19698 19707
imp 1021 19708
all 19709
all 19710
spec 5073 17 5746
spec 19711 127 19712
spec 19687 1 19713
spec 19668 6 19714
mp 907 19715 5746
mp 5095 19716 5746
mp 19645 5746 5746
intro 19718
intro 19719
mp 19648 19717 19720
intro 19721
dne 19722
mp 201 19723 5746
mp 19626 19644 19724
mp 19620 19621 19725
intro 19726
mp 1521 19616 19727
mp 219 19608 19728
imp 123 5078
imp 5078 123
imp 19731 89
imp 19730 19732
spec 19668 5 19714
mp 907 19734 5746
mp 5095 19735 5746
mp 19731 5746 5746
intro 19737
intro 19738
mp 19733 19736 19739
intro 19740
dne 19741
mp 5078 19742 5746
mp 123 19729 19743
intro 19744
intro 19745
intro 19746
intro 19747
gen 19748
gen 19749
gen 19750
gen 19751
mp 5103 19607 19752
intro 19753
all 3071
imp 19755 89
= 5001 896
imp 19757 89
all 19758
imp 19759 89
= 162 3100
imp 19761 89
all 19762
imp 19763 89
+ 3100 1
= 19765 5
imp 19766 89
all 19767
imp 19768 89
= 162 5
imp 19770 89
all 19771
imp 19772 89
imp 19769 19773
imp 19764 19774
= 19235 17
imp 19776 89
all 19777
imp 19778 89
imp 123 19338
imp 19779 19780
all 19781
spec 140 70 5746
spec 19782 69 19783
spec 19775 127 19784
= 128 127
imp 19786 89
all 19787
imp 19788 89
= 162 3006
imp 19790 89
all 19791
imp 19792 89
imp 123 19793
imp 15232 19794
= 18970 2974
imp 19796 89
all 19797
imp 19798 89
imp 123 19799
imp 15019 19800
all 19801
= 1311 127
imp 19803 89
all 19804
imp 19805 89
= 19266 163
imp 19807 89
all 19808
imp 19809 89
imp 123 19810
imp 19806 19811
all 19812
all 19813
spec 172 17 5746
spec 19814 17 19815
spec 19802 1 19816
spec 19795 5 19817
spec 107 17 5746
mp 19789 19818 19819
mp 219 19820 5746
mp 19760 19785 19821
imp 3114 89
all 19823
imp 19824 89
imp 907 19825
imp 19826 89
imp 5084 19827
imp 19828 89
all 3112
imp 19830 89
imp 19829 19831
spec 18882 17 18883
spec 19832 5 19833
mp 3080 19834 5746
mp 19756 19822 19835
intro 19836
mp 5064 5746 19837
= 282 142
imp 19839 89
all 19840
imp 19841 89
spec 196 127 5746
= 282 163
imp 19844 89
all 19845
imp 19846 89
= 695 161
imp 19848 89
all 19849
imp 19850 89
imp 19773 18305
imp 19851 19852
= 5575 17
imp 19854 89
all 19855
imp 19856 89
imp 123 8374
imp 19857 19858
all 19859
spec 140 304 5746
spec 19860 70 19861
spec 19853 127 19862
* 127 183
+ 19864 1
= 19865 163
imp 19866 89
all 19867
imp 19868 89
= 282 19864
imp 19870 89
all 19871
imp 19872 89
* 142 304
= 695 19874
imp 19875 89
all 19876
imp 19877 89
+ 19874 1
= 19879 5
imp 19880 89
all 19881
imp 19882 89
imp 19883 18305
imp 19878 19884
spec 19860 5050 19861
spec 19885 70 19886
* 142 6
= 695 19888
imp 19889 89
all 19890
imp 19891 89
imp 19829 19892
imp 907 19893
spec 18431 17 18432
spec 19894 5 19895
mp 1021 19896 5746
mp 3080 19897 5746
mp 19873 19887 19898
= 19879 3006
imp 19900 89
all 19901
imp 19902 89
imp 19612 19903
imp 15232 19904
spec 19802 6 19816
spec 19905 1 19906
mp 19789 19907 19819
imp 219 89
spec 279 1 5746
spec 278 5 19910
mp 19909 19911 5746
mp 201 19908 19912
mp 19869 19899 19913
mp 19847 19863 19914
mp 5063 19915 5746
mp 19842 19843 19916
intro 19917
dne 19918
intro 19919
mp 5065 19838 19920
intro 19921
intro 19922
intro 19923
gen 19924
gen 19925
gen 19926
gen 19927
mp 5074 19754 19928
intro 19929
mp 3087 5746 5746
intro 19931
intro 19932
mp 3089 5746 19933
intro 19934
dne 19935
mp 620 19936 5746
+ 5 896
s 19938
+ 19939 1
= 19940 19864
imp 19941 89
all 19942
imp 19943 89
= 282 19939
imp 19945 89
all 19946
imp 19947 89
+ 17 3100
s 19949
= 695 19950
imp 19951 89
all 19952
imp 19953 89
+ 19950 1
= 19955 5
imp 19956 89
all 19957
imp 19958 89
imp 19959 18305
imp 19954 19960
+ 1 69
s 19962
spec 19860 19963 19861
spec 19961 5050 19964
= 304 19963
imp 18106 18305
spec 125 304 5746
spec 19967 19963 19968
= 281 208
= 986 1
* 5 17
+ 1 19972
= 1 19938
= 19938 8
= 842 605
spec 66 17 5746
spec 19976 5 19977
refl 19962
law 19979
subst 19975 69 19972 19978 19980
subst 19974 19962 19973 19981 19980
+ 19972 1
+ 3228 1
+ 1 3228
= 19984 19985
spec 15 19972 5746
spec 19986 1 19987
= 986 13
refl 2875
law 19990
subst 19989 69 19972 19978 19991
subst 19971 19983 19973 19988 19992
subst 19971 19973 19962 19982 19993
= 1 986
subst 19995 2875 127 5746 19991
subst 10575 2875 19962 19994 19996
refl 304
law 19998
subst 19970 127 19962 19997 19999
mp 19966 19969 20000
mp 19948 19965 20001
+ 127 896
+ 20003 1
= 20004 19864
imp 20005 89
all 20006
imp 20007 89
= 19940 20003
imp 20009 89
all 20010
imp 20011 89
+ 142 3100
= 19955 20013
imp 20014 89
all 20015
imp 20016 89
+ 20013 1
= 20018 5
imp 20019 89
all 20020
imp 20021 89
imp 20022 19959
imp 20017 20023
+ 127 3426
s 20025
+ 20026 1
= 20027 17
imp 20028 89
all 20029
imp 20030 89
= 20027 5
imp 20032 89
all 20033
imp 20034 89
imp 123 20035
imp 20031 20036
all 20037
+ 17 69
spec 140 19963 5746
spec 20038 20039 20040
spec 20024 5050 20041
= 3069 896
imp 20043 89
all 20044
imp 20045 89
= 19955 5732
imp 20047 89
all 20048
imp 20049 89
imp 19769 20050
imp 3157 20051
+ 17523 1
= 20053 1003
imp 20054 89
all 20055
imp 20056 89
imp 123 20057
imp 3099 20058
all 20059
spec 5048 1 5746
spec 5047 17 20061
spec 20060 69 20062
spec 20052 69 20063
mp 966 20064 5746
spec 107 69 5746
mp 20046 20065 20066
mp 20012 20042 20067
= 20039 5050
= 20003 1
imp 20070 20022
spec 125 20039 5746
spec 20071 5050 20072
+ 19972 17
= 1 19864
= 19864 1
* 17 17596
* 127 17838
= 20078 1
+ 17 19972
spec 10613 19972 10614
* 17 51
+ 20082 69
+ 19544 896
= 20084 1
= 20003 128
refl 20039
law 20087
subst 20086 69 19972 19978 20088
+ 1 896
= 20084 20090
spec 53 17 5746
refl 20083
law 20093
subst 20091 20082 17 20092 20094
subst 20085 20039 20080 20089 20095
* 127 267
+ 19544 842
= 20097 20098
* 142 8
+ 3006 2327
= 20100 20101
all 20102
spec 74 17 5746
spec 20103 51 20104
spec 20099 5 20105
subst 20079 20083 20080 20096 20106
subst 20079 20080 20074 20081 20107
= 19864 842
refl 5050
law 20110
subst 20109 6 17596 18531 20111
subst 20076 20077 20074 20108 20112
subst 20075 5050 20074 20113 20111
subst 20070 20080 20074 20081 20089
subst 20070 20074 5050 20114 20115
mp 20069 20073 20116
mp 20008 20068 20117
mp 19944 20002 20118
intro 20119
mp 2876 5746 5746
intro 20121
intro 20122
mp 2878 5746 20123
intro 20124
dne 20125
mp 2876 20120 20126
intro 20127
mp 966 5746 5746
intro 20129
intro 20130
mp 2878 5746 20131
intro 20132
dne 20133
mp 966 20128 20134
intro 20135
mp 2879 20136 5746
mp 19873 5746 20137
intro 20138
gen 20139
mp 2881 19937 20140
intro 20141
dne 20142
intro 20143
intro 20144
gen 20145
gen 20146
gen 20147
mp 5059 19930 20148
intro 20149
+ 281 17
+ 20151 1
= 20152 150
imp 20153 89
all 20154
imp 20155 89
= 5039 20151
imp 20157 89
all 20158
imp 20159 89
s 1240
+ 20161 1
+ 284 127
= 20162 20163
imp 20164 89
all 20165
imp 20166 89
+ 20163 1
= 20168 5
imp 20169 89
all 20170
imp 20171 89
= 20162 5
imp 20173 89
all 20174
imp 20175 89
imp 20172 20176
imp 20167 20177
+ 2469 1
= 20179 17
imp 20180 89
all 20181
imp 20182 89
= 20179 5
imp 20184 89
all 20185
imp 20186 89
imp 123 20187
imp 20183 20188
all 20189
+ 304 5
s 150
spec 140 20192 5746
spec 20190 20191 20193
spec 20178 25 20194
= 20192 20191
= 5038 1
imp 20197 20176
spec 125 20192 5746
spec 20198 20191 20199
= 1 20151
s 143
= 282 20202
spec 11 127 5746
spec 20203 5 20204
refl 20191
law 20206
subst 20201 20191 20192 20205 20207
mp 20196 20200 20208
mp 20160 20195 20209
= 20168 5732
imp 20211 89
all 20212
imp 20213 89
imp 136 20214
imp 1620 20215
+ 501 17
+ 20217 1
= 20218 1003
imp 20219 89
all 20220
imp 20221 89
imp 123 20222
imp 7855 20223
all 20224
= 1304 127
imp 20226 89
all 20227
imp 20228 89
= 18318 150
imp 20230 89
all 20231
imp 20232 89
imp 123 20233
imp 20229 20234
all 20235
all 20236
spec 159 304 5746
spec 20237 17 20238
spec 20225 5 20239
spec 20216 1 20240
mp 1925 20241 5746
mp 123 20242 5746
mp 20156 20210 20243
intro 20244
intro 20245
gen 20246
gen 20247
gen 20248
gen 20249
mp 5049 20150 20250
intro 20251
imp 2902 89
all 20253
imp 1621 3744
= 2909 283
imp 20256 89
all 20257
imp 20258 89
imp 20259 89
imp 277 20260
imp 20261 89
imp 620 20262
imp 20263 89
imp 20255 20264
imp 20265 89
imp 20266 89
all 20267
imp 20268 89
spec 2924 17 5746
spec 20269 5 20270
spec 3071 1 5746
= 19765 283
imp 20273 89
imp 3109 20274
imp 20275 89
imp 20276 89
all 20277
imp 20278 89
imp 907 20279
imp 20280 89
imp 2644 20281
imp 20282 89
imp 2368 3744
+ 2327 5
= 20285 283
imp 20286 89
all 20287
imp 20288 89
imp 20289 89
imp 3068 20290
imp 20291 89
imp 907 20292
imp 20293 89
imp 20284 20294
imp 20295 89
imp 20296 3070
imp 20283 20297
= 18970 420
imp 20299 89
imp 19249 20300
imp 20301 89
imp 20302 89
all 20303
imp 20304 89
imp 11424 20305
imp 20306 89
imp 2803 20307
imp 20308 89
imp 1309 4212
+ 2585 5
= 20311 420
imp 20312 89
all 20313
imp 20314 89
imp 20315 89
imp 3109 20316
imp 20317 89
imp 11424 20318
imp 20319 89
imp 20310 20320
imp 20321 89
imp 20322 3111
imp 20309 20323
all 20324
= 3069 506
imp 20326 89
imp 3068 20327
imp 20328 89
imp 20329 89
all 20330
imp 20331 89
imp 1021 20332
imp 20333 89
imp 2284 20334
imp 20335 89
imp 2283 3597
= 2891 506
imp 20338 89
all 20339
imp 20340 89
imp 20341 89
imp 966 20342
imp 20343 89
imp 1021 20344
imp 20345 89
imp 20337 20346
imp 20347 89
imp 20348 18414
imp 20336 20349
all 20350
all 20351
spec 3138 127 5746
spec 20352 17 20353
spec 20325 5 20354
spec 20298 1 20355
mp 3080 20356 5746
mp 2902 20357 5746
mp 2876 20272 20358
intro 20359
mp 19756 5746 20360
intro 20361
gen 20362
mp 20254 20271 20363
intro 20364
dne 20365
intro 20366
gen 20367
gen 20368
gen 20369
mp 5037 20252 20370
intro 20371
imp 3324 3744
+ 2785 5
= 20374 283
imp 20375 89
all 20376
imp 20377 89
imp 20378 89
imp 19249 20379
imp 20380 89
imp 11866 20381
imp 20382 89
imp 20373 20383
imp 20384 89
imp 20385 89
all 20386
imp 1621 4212
= 2909 420
imp 20389 89
all 20390
imp 20391 89
imp 20392 89
imp 277 20393
imp 20394 89
imp 620 20395
imp 20396 89
imp 20388 20397
imp 20398 89
imp 20399 89
all 20400
imp 20401 89
spec 2924 127 5746
spec 20402 142 20403
= 17 10576
* 1363 671
= 184 20406
imp 20407 89
all 20408
imp 20409 89
imp 20410 691
all 20411
all 20412
* 671 558
s 20414
* 20415 5
s 20416
= 444 20417
imp 20418 89
all 20419
imp 20420 89
* 1 20417
+ 20422 127
= 17 20423
imp 20424 89
all 20425
imp 20426 89
imp 20427 89
imp 20421 20428
imp 20429 89
imp 20430 89
imp 20413 20431
imp 20432 89
imp 20433 89
imp 415 20434
imp 20435 89
imp 20436 89
all 20437
imp 20438 89
imp 20439 89
all 20440
imp 20441 89
imp 5803 3977
imp 20443 89
imp 20444 89
all 20445
imp 20446 89
imp 3504 5821
imp 5814 20448
imp 20449 89
imp 20447 20450
imp 20451 89
imp 20452 89
imp 3964 20453
imp 20454 89
imp 20455 89
imp 5773 20456
imp 20457 89
imp 20458 89
all 20459
imp 20460 89
imp 5767 20461
imp 20462 5839
imp 20463 89
imp 20464 89
imp 20442 20465
imp 20466 89
imp 20467 89
all 20468
imp 20469 89
imp 20470 89
all 20471
* 1326 1242
= 184 20473
imp 20474 89
all 20475
imp 20476 89
imp 20477 691
all 20478
all 20479
* 1242 724
s 20481
* 20482 5
s 20483
= 444 20484
imp 20485 89
all 20486
imp 20487 89
* 1 20484
+ 20489 127
= 17 20490
imp 20491 89
all 20492
imp 20493 89
imp 20494 89
imp 20488 20495
imp 20496 89
imp 20497 89
imp 20480 20498
imp 20499 89
imp 20500 89
imp 415 20501
imp 20502 89
imp 20503 89
all 20504
imp 20505 89
imp 20506 89
all 20507
imp 20508 89
imp 20509 4003
imp 20510 89
imp 20511 89
all 20512
imp 20513 89
imp 20514 89
all 20515
imp 20516 89
spec 4020 2465 5746
spec 20517 283 20518
+ 17 142
= 127 20520
imp 5772 1309
imp 675 5789
all 20523
all 20524
imp 20525 4200
imp 20526 89
imp 20527 89
imp 415 20528
imp 20529 89
imp 20530 89
all 20531
imp 20532 89
imp 20533 89
all 20534
imp 20535 89
imp 20536 3977
imp 20537 89
imp 20538 89
all 20539
imp 20540 89
imp 20541 20450
imp 20542 89
imp 20543 89
imp 4220 20544
imp 20545 89
imp 20546 89
imp 20522 20547
imp 20548 89
imp 20549 89
all 20550
imp 20551 89
imp 5767 20552
imp 5837 2368
imp 20554 89
imp 20553 20555
imp 20556 89
imp 20557 89
imp 4211 20558
imp 20559 89
imp 20560 89
all 20561
imp 20562 89
imp 20509 14831
imp 20564 89
imp 20565 89
all 20566
imp 20567 89
imp 5299 14873
imp 20569 89
imp 20570 89
all 20571
imp 20572 89
imp 20573 15929
imp 20568 20574
* 1355 1363
= 184 20576
imp 20577 89
all 20578
imp 20579 89
imp 20580 691
all 20581
all 20582
s 20406
* 20584 5
s 20585
= 444 20586
imp 20587 89
all 20588
imp 20589 89
* 1 20586
+ 20591 127
= 17 20592
imp 20593 89
all 20594
imp 20595 89
imp 20596 89
imp 20590 20597
imp 20598 89
imp 20599 89
imp 20583 20600
imp 20601 89
imp 20602 89
imp 415 20603
imp 20604 89
imp 20605 89
all 20606
imp 20607 89
imp 20608 89
all 20609
imp 20610 89
imp 20611 5429
imp 20612 89
imp 20613 89
all 20614
imp 20615 89
imp 15700 5471
imp 20617 89
imp 20618 89
all 20619
imp 20620 89
imp 20621 15707
imp 20616 20622
all 20623
* 1318 558
= 184 20625
imp 20626 89
all 20627
imp 20628 89
imp 20629 691
all 20630
all 20631
* 1326 420
s 20633
* 20634 5
s 20635
= 444 20636
imp 20637 89
all 20638
imp 20639 89
* 1 20636
+ 20641 127
= 17 20642
imp 20643 89
all 20644
imp 20645 89
imp 20646 89
imp 20640 20647
imp 20648 89
imp 20649 89
imp 20632 20650
imp 20651 89
imp 20652 89
imp 415 20653
imp 20654 89
imp 20655 89
all 20656
imp 20657 89
imp 20658 89
all 20659
imp 20660 89
imp 6491 2368
imp 728 6508
all 20663
all 20664
imp 20665 2606
imp 20666 89
imp 20667 89
imp 415 20668
imp 20669 89
imp 20670 89
all 20671
imp 20672 89
imp 20673 89
all 20674
imp 20675 89
imp 20676 3977
imp 20677 89
imp 20678 89
all 20679
imp 20680 89
imp 3504 6537
imp 6531 20682
imp 20683 89
imp 20681 20684
imp 20685 89
imp 20686 89
imp 4124 20687
imp 20688 89
imp 20689 89
imp 20662 20690
imp 20691 89
imp 20692 89
all 20693
imp 20694 89
imp 6486 20695
imp 6553 2283
imp 20697 89
imp 20696 20698
imp 20699 89
imp 20700 89
imp 20661 20701
imp 20702 89
imp 20703 89
all 20704
imp 20705 89
imp 6522 3977
imp 20707 89
imp 20708 89
all 20709
imp 20710 89
imp 20711 20684
imp 20712 89
imp 20713 89
imp 3964 20714
imp 20715 89
imp 20716 89
imp 6492 20717
imp 20718 89
imp 20719 89
all 20720
imp 20721 89
imp 6486 20722
imp 20723 6555
imp 20724 89
imp 20725 89
imp 793 20726
imp 20727 89
imp 20728 89
all 20729
imp 20730 89
imp 20731 4992
imp 20706 20732
all 20733
all 20734
spec 4998 420 5746
mp 3323 20736 5746
spec 20735 142 20737
spec 20624 1 20738
spec 20575 17 20739
mp 20470 20740 5746
mp 20563 20741 5746
+ 20406 506
= 184 20743
imp 20744 89
all 20745
imp 20746 89
imp 20747 691
all 20748
all 20749
+ 20414 283
s 20751
* 20752 5
s 20753
= 444 20754
imp 20755 89
all 20756
imp 20757 89
* 1 20754
+ 20759 127
= 17 20760
imp 20761 89
all 20762
imp 20763 89
imp 20764 89
imp 20758 20765
imp 20766 89
imp 20767 89
imp 20750 20768
imp 20769 89
imp 20770 89
imp 415 20771
imp 20772 89
imp 20773 89
all 20774
imp 20775 89
imp 20776 89
all 20777
imp 20778 89
imp 5772 3324
imp 1246 5789
all 20781
all 20782
imp 20783 5288
imp 20784 89
imp 20785 89
imp 415 20786
imp 20787 89
imp 20788 89
all 20789
imp 20790 89
imp 20791 89
all 20792
imp 20793 89
imp 20794 3977
imp 20795 89
imp 20796 89
all 20797
imp 20798 89
imp 20799 20450
imp 20800 89
imp 20801 89
imp 11917 20802
imp 20803 89
imp 20804 89
imp 20780 20805
imp 20806 89
imp 20807 89
all 20808
imp 20809 89
imp 5767 20810
imp 5837 1309
imp 20812 89
imp 20811 20813
imp 20814 89
imp 20815 89
imp 20779 20816
imp 20817 89
imp 20818 89
all 20819
imp 20820 89
+ 20473 558
= 184 20822
imp 20823 89
all 20824
imp 20825 89
imp 20826 691
all 20827
all 20828
+ 20481 420
s 20830
* 20831 5
s 20832
= 444 20833
imp 20834 89
all 20835
imp 20836 89
* 1 20833
+ 20838 127
= 17 20839
imp 20840 89
all 20841
imp 20842 89
imp 20843 89
imp 20837 20844
imp 20845 89
imp 20846 89
imp 20829 20847
imp 20848 89
imp 20849 89
imp 415 20850
imp 20851 89
imp 20852 89
all 20853
imp 20854 89
imp 20855 89
all 20856
imp 20857 89
imp 6065 5168
imp 1667 6083
all 20860
all 20861
imp 20862 6853
imp 20863 89
imp 20864 89
imp 415 20865
imp 20866 89
imp 20867 89
all 20868
imp 20869 89
imp 20870 89
all 20871
imp 20872 89
imp 20873 3977
imp 20874 89
imp 20875 89
all 20876
imp 20877 89
imp 20878 14774
imp 20879 89
imp 20880 89
imp 13075 20881
imp 20882 89
imp 20883 89
imp 20859 20884
imp 20885 89
imp 20886 89
all 20887
imp 20888 89
imp 6060 20889
imp 6124 3324
imp 20891 89
imp 20890 20892
imp 20893 89
imp 20894 89
imp 20858 20895
imp 20896 89
imp 20897 89
all 20898
imp 20899 89
imp 20509 14873
imp 20901 89
imp 20902 89
all 20903
imp 20904 89
imp 20905 10575
imp 20900 20906
+ 20576 724
= 184 20908
imp 20909 89
all 20910
imp 20911 89
imp 20912 691
all 20913
all 20914
s 20743
* 20916 5
s 20917
= 444 20918
imp 20919 89
all 20920
imp 20921 89
* 1 20918
+ 20923 127
= 17 20924
imp 20925 89
all 20926
imp 20927 89
imp 20928 89
imp 20922 20929
imp 20930 89
imp 20931 89
imp 20915 20932
imp 20933 89
imp 20934 89
imp 415 20935
imp 20936 89
imp 20937 89
all 20938
imp 20939 89
imp 20940 89
all 20941
imp 20942 89
imp 20943 5429
imp 20944 89
imp 20945 89
all 20946
imp 20947 89
imp 20611 5471
imp 20949 89
imp 20950 89
all 20951
imp 20952 89
imp 20953 119
imp 20948 20954
all 20955
* 1318 1326
+ 20957 558
= 184 20958
imp 20959 89
all 20960
imp 20961 89
imp 20962 691
all 20963
all 20964
+ 20473 420
s 20966
* 20967 5
s 20968
= 444 20969
imp 20970 89
all 20971
imp 20972 89
* 1 20969
+ 20974 127
= 17 20975
imp 20976 89
all 20977
imp 20978 89
imp 20979 89
imp 20973 20980
imp 20981 89
imp 20982 89
imp 20965 20983
imp 20984 89
imp 20985 89
imp 415 20986
imp 20987 89
imp 20988 89
all 20989
imp 20990 89
imp 20991 89
all 20992
imp 20993 89
imp 20994 20701
imp 20995 89
imp 20996 89
all 20997
imp 20998 89
= 184 20957
imp 21000 89
all 21001
imp 21002 89
imp 21003 691
all 21004
all 21005
s 20473
* 21007 5
s 21008
= 444 21009
imp 21010 89
all 21011
imp 21012 89
* 1 21009
+ 21014 127
= 17 21015
imp 21016 89
all 21017
imp 21018 89
imp 21019 89
imp 21013 21020
imp 21021 89
imp 21022 89
imp 21006 21023
imp 21024 89
imp 21025 89
imp 415 21026
imp 21027 89
imp 21028 89
all 21029
imp 21030 89
imp 21031 89
all 21032
imp 21033 89
imp 21034 20726
imp 21035 89
imp 21036 89
all 21037
imp 21038 89
imp 21039 119
imp 20999 21040
all 21041
all 21042
imp 5173 21043
* 5321 724
+ 21045 558
= 184 21046
imp 21047 89
all 21048
imp 21049 89
imp 21050 691
all 21051
all 21052
* 1355 506
+ 21054 420
s 21055
* 21056 5
s 21057
= 444 21058
imp 21059 89
all 21060
imp 21061 89
* 1 21058
+ 21063 127
= 17 21064
imp 21065 89
all 21066
imp 21067 89
imp 21068 89
imp 21062 21069
imp 21070 89
imp 21071 89
imp 21053 21072
imp 21073 89
imp 21074 89
imp 415 21075
imp 21076 89
imp 21077 89
all 21078
imp 21079 89
imp 21080 89
all 21081
imp 21082 89
imp 6722 2368
imp 728 6739
all 21085
all 21086
imp 21087 2606
imp 21088 89
imp 21089 89
imp 415 21090
imp 21091 89
imp 21092 89
all 21093
imp 21094 89
imp 21095 89
all 21096
imp 21097 89
imp 21098 3977
imp 21099 89
imp 21100 89
all 21101
imp 21102 89
imp 3504 6768
imp 6762 21104
imp 21105 89
imp 21103 21106
imp 21107 89
imp 21108 89
imp 4124 21109
imp 21110 89
imp 21111 89
imp 21084 21112
imp 21113 89
imp 21114 89
all 21115
imp 21116 89
imp 6717 21117
imp 6784 2283
imp 21119 89
imp 21118 21120
imp 21121 89
imp 21122 89
imp 21083 21123
imp 21124 89
imp 21125 89
all 21126
imp 21127 89
= 184 21045
imp 21129 89
all 21130
imp 21131 89
imp 21132 691
all 21133
all 21134
s 21054
* 21136 5
s 21137
= 444 21138
imp 21139 89
all 21140
imp 21141 89
* 1 21138
+ 21143 127
= 17 21144
imp 21145 89
all 21146
imp 21147 89
imp 21148 89
imp 21142 21149
imp 21150 89
imp 21151 89
imp 21135 21152
imp 21153 89
imp 21154 89
imp 415 21155
imp 21156 89
imp 21157 89
all 21158
imp 21159 89
imp 21160 89
all 21161
imp 21162 89
imp 6753 3977
imp 21164 89
imp 21165 89
all 21166
imp 21167 89
imp 21168 21106
imp 21169 89
imp 21170 89
imp 3964 21171
imp 21172 89
imp 21173 89
imp 6723 21174
imp 21175 89
imp 21176 89
all 21177
imp 21178 89
imp 6717 21179
imp 21180 6786
imp 21181 89
imp 21182 89
imp 21163 21183
imp 21184 89
imp 21185 89
all 21186
imp 21187 89
imp 21188 119
imp 21128 21189
all 21190
all 21191
imp 18353 21192
all 21193
spec 4538 420 5746
spec 21194 142 21195
spec 21044 5 21196
+ 3370 17
= 21198 420
imp 21199 89
all 21200
imp 21201 89
imp 21202 89
imp 557 21203
= 5 283
imp 5168 21205
imp 21204 89
imp 5167 21207
imp 21208 89
imp 21206 21209
mp 21208 5746 5746
intro 21211
intro 21212
mp 21210 5746 21213
intro 21214
dne 21215
mp 5167 21216 7300
mp 557 5746 5746
intro 21218
intro 21219
mp 21204 21217 21220
intro 21221
dne 21222
mp 557 21197 21223
spec 20956 127 21224
spec 20907 1 21225
imp 1202 20895
imp 21227 89
imp 21228 89
all 21229
imp 21230 89
= 1 19509
imp 21210 89
imp 5168 1309
= 19504 420
imp 21235 89
imp 5173 21236
imp 21237 89
imp 21238 89
all 21239
imp 21240 89
imp 5167 21241
imp 21242 89
imp 21234 21243
imp 21244 89
imp 6130 3324
* 558 420
+ 21247 1
= 21248 506
imp 21249 89
imp 18353 21250
imp 21251 89
imp 21252 89
all 21253
imp 21254 89
imp 18348 21255
imp 21256 89
imp 21246 21257
imp 21258 89
imp 6130 3597
+ 5534 5
= 21261 506
imp 21262 89
all 21263
imp 21264 89
imp 21265 89
imp 5173 21266
imp 21267 89
imp 18348 21268
imp 21269 89
imp 21260 21270
imp 21271 89
imp 21272 21235
imp 21259 21273
imp 6304 3317
+ 5816 5
= 21276 558
imp 21277 89
all 21278
imp 21279 89
imp 21280 89
imp 18353 21281
imp 21282 89
imp 9529 21283
imp 21284 89
imp 21275 21285
imp 21286 89
imp 21287 18621
imp 18648 21288
all 21289
imp 2283 5761
= 2891 724
imp 21292 89
all 21293
imp 21294 89
imp 21295 89
imp 966 21296
imp 21297 89
imp 1021 21298
imp 21299 89
imp 21291 21300
imp 21301 89
= 2875 558
imp 21302 21303
imp 18673 21304
all 21305
all 21306
spec 3138 283 5746
spec 21307 420 21308
spec 21290 142 21309
spec 21274 5 21310
mp 21245 21311 5746
mp 21233 21312 5746
refl 19495
law 21314
subst 21232 19495 283 21313 21315
subst 21231 283 19495 21316 5746
mp 20821 21226 21317
mp 20470 21318 5746
subst 10575 1 20520 20742 21319
mp 20521 5746 21320
intro 21321
gen 21322
mp 20472 20519 21323
intro 21324
dne 21325
mp 20405 5746 21326
intro 21327
gen 21328
mp 20387 20404 21329
intro 21330
dne 21331
intro 21332
intro 21333
gen 21334
gen 21335
intro 21336
intro 21337
gen 21338
gen 21339
gen 21340
mp 5031 20372 21341
intro 21342
* 724 696
= 184 21344
imp 21345 89
all 21346
imp 21347 89
imp 21348 691
all 21349
all 21350
* 506 501
s 21352
* 21353 5
s 21354
= 444 21355
imp 21356 89
all 21357
imp 21358 89
* 1 21355
+ 21360 127
= 17 21361
imp 21362 89
all 21363
imp 21364 89
imp 21365 89
imp 21359 21366
imp 21367 89
imp 21368 89
imp 21351 21369
imp 21370 89
imp 21371 89
imp 415 21372
imp 21373 89
imp 21374 89
all 21375
imp 21376 89
imp 21377 89
all 21378
imp 21379 89
imp 21380 4322
imp 21381 89
imp 21382 89
all 21383
imp 21384 89
imp 19025 691
all 21386
all 21387
imp 21388 19068
imp 21389 89
imp 21390 89
imp 415 21391
imp 21392 89
imp 21393 89
all 21394
imp 21395 89
imp 21396 89
all 21397
imp 21398 89
imp 21399 4986
imp 21400 89
imp 21401 89
all 21402
imp 21403 89
+ 1 183
= 5 21405
imp 21404 21406
imp 21385 21407
all 21408
all 21409
imp 4996 21410
all 21411
* 558 0
= 184 21413
imp 21414 89
all 21415
imp 21416 89
imp 21417 691
all 21418
all 21419
* 420 0
s 21421
* 21422 5
s 21423
= 444 21424
imp 21425 89
all 21426
imp 21427 89
* 1 21424
+ 21429 127
= 17 21430
imp 21431 89
all 21432
imp 21433 89
imp 21434 89
imp 21428 21435
imp 21436 89
imp 21437 89
imp 21420 21438
imp 21439 89
imp 21440 89
imp 415 21441
imp 21442 89
imp 21443 89
all 21444
imp 21445 89
imp 21446 89
all 21447
imp 21448 89
imp 21449 4149
imp 21450 89
imp 21451 89
all 21452
imp 21453 89
imp 1535 4176
imp 21455 89
imp 21456 89
all 21457
imp 21458 89
= 5 17630
imp 21459 21460
imp 21454 21461
all 21462
all 21463
ind 4996
= 1 17632
refl 17630
law 21467
subst 21466 17630 1 17636 21468
imp 1535 4149
imp 21470 89
imp 21471 89
all 21472
imp 21473 89
imp 1535 4260
imp 21475 89
imp 21476 89
all 21477
imp 21478 89
imp 1535 4986
imp 21480 89
imp 21481 89
all 21482
imp 21483 89
imp 21484 3115
imp 21479 21485
imp 1535 4466
imp 21487 89
imp 21488 89
all 21489
imp 21490 89
imp 1535 4526
imp 21492 89
imp 21493 89
all 21494
imp 21495 89
imp 21496 119
imp 21491 21497
all 21498
imp 21459 119
imp 21474 21500
all 21501
all 21502
spec 4186 0 5746
spec 21503 17 21504
spec 21499 5 21505
spec 21486 1 21506
imp 1202 4260
imp 21508 89
imp 21509 89
all 21510
imp 21511 89
* 17 0
mul0 17
law 21514
subst 21512 21513 0 21515 5746
mp 21474 21507 21516
mp 21459 21517 5746
subst 3115 1 17630 21469 21518
intro 21519
intro 21520
gen 21521
gen 21522
mp 21464 21465 21523
imp 4531 89
all 21525
* 1242 671
= 184 21527
imp 21528 89
all 21529
imp 21530 89
imp 21531 691
all 21532
all 21533
s 4908
* 21535 5
s 21536
= 444 21537
imp 21538 89
all 21539
imp 21540 89
* 1 21537
+ 21542 127
= 17 21543
imp 21544 89
all 21545
imp 21546 89
imp 21547 89
imp 21541 21548
imp 21549 89
imp 21550 89
imp 21534 21551
imp 21552 89
imp 21553 89
imp 415 21554
imp 21555 89
imp 21556 89
all 21557
imp 21558 89
imp 21559 89
all 21560
imp 21561 89
imp 21562 4003
imp 21563 89
imp 21564 89
all 21565
imp 21566 89
imp 21567 89
all 21568
imp 21569 89
spec 4020 896 5746
spec 21570 127 21571
+ 5 304
= 17 21573
imp 5650 3977
imp 21575 89
imp 21576 89
all 21577
imp 21578 89
imp 3504 5539
imp 5533 21580
imp 21581 89
imp 21579 21582
imp 21583 89
imp 21584 89
imp 3964 21585
imp 21586 89
imp 21587 89
imp 5636 21588
imp 21589 89
imp 21590 89
all 21591
imp 21592 89
imp 3323 21593
imp 21594 5672
imp 21595 89
imp 21596 89
imp 4211 21597
imp 21598 89
imp 21599 89
all 21600
imp 21601 89
imp 21602 89
all 21603
imp 5299 4003
imp 21605 89
imp 21606 89
all 21607
imp 21608 89
imp 21609 89
all 21610
imp 21611 89
spec 4020 127 5746
spec 21612 142 21613
+ 17 281
= 127 21615
= 501 0
imp 21617 1621
= 64 732
imp 21619 89
imp 5524 21620
imp 21621 89
imp 21622 89
all 21623
imp 21624 89
imp 21617 89
imp 21626 5539
imp 5533 21627
imp 21628 89
imp 21625 21629
imp 21630 89
imp 21631 89
imp 21618 21632
imp 21633 89
imp 21634 89
imp 5510 21635
imp 21636 89
imp 21637 89
all 21638
imp 21639 89
imp 3323 21640
imp 21641 5557
imp 21642 89
imp 21643 89
all 21644
= 732 0
imp 21646 1621
= 64 696
imp 21648 89
imp 604 21649
imp 21650 89
imp 21651 89
all 21652
imp 21653 89
imp 21646 89
imp 21655 2386
imp 2380 21656
imp 21657 89
imp 21654 21658
imp 21659 89
imp 21660 89
imp 21647 21661
imp 21662 89
imp 21663 89
imp 2367 21664
imp 21665 89
imp 21666 89
all 21667
imp 21668 89
imp 2362 21669
imp 21670 2404
imp 21671 89
imp 21672 89
all 21673
imp 21674 89
spec 2410 281 5746
spec 21675 283 21676
+ 127 284
= 142 21678
+ 25 51
+ 13 51
+ 142 501
= 21681 21682
+ 5 283
imp 5856 3977
imp 21685 89
imp 21686 89
all 21687
imp 21688 89
imp 21689 20450
imp 21690 89
imp 21691 89
imp 4124 21692
imp 21693 89
imp 21694 89
imp 5842 21695
imp 21696 89
imp 21697 89
all 21698
imp 21699 89
imp 5767 21700
imp 21701 5878
imp 21702 89
imp 21703 89
imp 5299 21704
imp 21705 89
imp 21706 89
all 21707
imp 21708 89
* 1363 1242
= 184 21710
imp 21711 89
all 21712
imp 21713 89
imp 21714 691
all 21715
all 21716
s 4405
* 21718 5
s 21719
= 444 21720
imp 21721 89
all 21722
imp 21723 89
* 1 21720
+ 21725 127
= 17 21726
imp 21727 89
all 21728
imp 21729 89
imp 21730 89
imp 21724 21731
imp 21732 89
imp 21733 89
imp 21717 21734
imp 21735 89
imp 21736 89
imp 415 21737
imp 21738 89
imp 21739 89
all 21740
imp 21741 89
imp 21742 89
all 21743
imp 21744 89
imp 21745 20558
imp 21746 89
imp 21747 89
all 21748
imp 21749 89
* 1326 1363
= 184 21751
imp 21752 89
all 21753
imp 21754 89
imp 21755 691
all 21756
all 21757
s 21527
* 21759 5
s 21760
= 444 21761
imp 21762 89
all 21763
imp 21764 89
* 1 21761
+ 21766 127
= 17 21767
imp 21768 89
all 21769
imp 21770 89
imp 21771 89
imp 21765 21772
imp 21773 89
imp 21774 89
imp 21758 21775
imp 21776 89
imp 21777 89
imp 415 21778
imp 21779 89
imp 21780 89
all 21781
imp 21782 89
imp 21783 89
all 21784
imp 21785 89
imp 6065 3324
imp 1246 6083
all 21788
all 21789
imp 21790 5288
imp 21791 89
imp 21792 89
imp 415 21793
imp 21794 89
imp 21795 89
all 21796
imp 21797 89
imp 21798 89
all 21799
imp 21800 89
imp 21801 3977
imp 21802 89
imp 21803 89
all 21804
imp 21805 89
imp 21806 14774
imp 21807 89
imp 21808 89
imp 11917 21809
imp 21810 89
imp 21811 89
imp 21787 21812
imp 21813 89
imp 21814 89
all 21815
imp 21816 89
imp 6060 21817
imp 6124 1309
imp 21819 89
imp 21818 21820
imp 21821 89
imp 21822 89
imp 21786 21823
imp 21824 89
imp 21825 89
all 21826
imp 21827 89
imp 15700 14873
imp 21829 89
imp 21830 89
all 21831
imp 21832 89
= 127 15706
imp 21833 21834
imp 21828 21835
* 1355 1326
= 184 21837
imp 21838 89
all 21839
imp 21840 89
imp 21841 691
all 21842
all 21843
s 21710
* 21845 5
s 21846
= 444 21847
imp 21848 89
all 21849
imp 21850 89
* 1 21847
+ 21852 127
= 17 21853
imp 21854 89
all 21855
imp 21856 89
imp 21857 89
imp 21851 21858
imp 21859 89
imp 21860 89
imp 21844 21861
imp 21862 89
imp 21863 89
imp 415 21864
imp 21865 89
imp 21866 89
all 21867
imp 21868 89
imp 21869 89
all 21870
imp 21871 89
imp 21872 5429
imp 21873 89
imp 21874 89
all 21875
imp 21876 89
imp 11460 5471
imp 21878 89
imp 21879 89
all 21880
imp 21881 89
imp 21882 17422
imp 21877 21883
all 21884
spec 21885 17 5746
spec 21836 5 21886
mp 21750 21887 5746
mp 21709 21888 5746
subst 2889 17 21684 21889 8418
+ 17 420
+ 21891 5
+ 21892 51
+ 1 501
= 21893 21894
= 444 2083
imp 21896 89
all 21897
imp 21898 89
+ 2088 127
= 17 21900
imp 21901 89
all 21902
imp 21903 89
imp 21904 89
imp 21899 21905
imp 21906 89
imp 21907 89
imp 2080 21908
imp 21909 89
imp 21910 89
imp 415 21911
imp 21912 89
imp 21913 89
all 21914
imp 21915 89
imp 21916 89
all 21917
imp 21918 89
imp 21919 20816
imp 21920 89
imp 21921 89
all 21922
imp 21923 89
imp 15700 14789
imp 21925 89
imp 21926 89
all 21927
imp 21928 89
= 444 1749
imp 21930 89
all 21931
imp 21932 89
+ 1754 127
= 17 21934
imp 21935 89
all 21936
imp 21937 89
imp 21938 89
imp 21933 21939
imp 21940 89
imp 21941 89
imp 1746 21942
imp 21943 89
imp 21944 89
imp 415 21945
imp 21946 89
imp 21947 89
all 21948
imp 21949 89
imp 21950 89
all 21951
imp 21952 89
imp 21953 20895
imp 21954 89
imp 21955 89
all 21956
imp 21957 89
imp 5772 1621
imp 557 5789
all 21960
all 21961
imp 21962 593
imp 21963 89
imp 21964 89
imp 415 21965
imp 21966 89
imp 21967 89
all 21968
imp 21969 89
imp 21970 89
all 21971
imp 21972 89
imp 21973 21649
imp 21974 89
imp 21975 89
all 21976
imp 21977 89
imp 21655 5821
imp 5814 21979
imp 21980 89
imp 21978 21981
imp 21982 89
imp 21983 89
imp 21647 21984
imp 21985 89
imp 21986 89
imp 21959 21987
imp 21988 89
imp 21989 89
all 21990
imp 21991 89
imp 5767 21992
imp 5837 206
imp 21994 89
imp 21993 21995
imp 21996 89
= 142 25
imp 21997 21998
imp 21958 21999
imp 21929 22000
imp 11460 15346
imp 22002 89
imp 22003 89
all 22004
imp 22005 89
= 444 1820
imp 22007 89
all 22008
imp 22009 89
+ 1825 127
= 17 22011
imp 22012 89
all 22013
imp 22014 89
imp 22015 89
imp 22010 22016
imp 22017 89
imp 22018 89
imp 1817 22019
imp 22020 89
imp 22021 89
imp 415 22022
imp 22023 89
imp 22024 89
all 22025
imp 22026 89
imp 22027 89
all 22028
imp 22029 89
imp 22030 5429
imp 22031 89
imp 22032 89
all 22033
imp 22034 89
= 696 0
imp 22036 1621
= 64 1250
imp 22038 89
imp 6145 22039
imp 22040 89
imp 22041 89
all 22042
imp 22043 89
imp 22036 89
imp 22045 6108
imp 5303 22046
imp 22047 89
imp 22044 22048
imp 22049 89
imp 22050 89
imp 22037 22051
imp 22052 89
imp 22053 89
imp 6129 22054
imp 22055 89
imp 22056 89
all 22057
imp 22058 89
imp 6060 22059
imp 22060 6170
imp 22061 89
= 5 128
imp 22062 22063
imp 22035 22064
imp 22006 22065
all 22066
imp 6491 1309
imp 675 6508
all 22069
all 22070
imp 22071 4200
imp 22072 89
imp 22073 89
imp 415 22074
imp 22075 89
imp 22076 89
all 22077
imp 22078 89
imp 22079 89
all 22080
imp 22081 89
imp 22082 3977
imp 22083 89
imp 22084 89
all 22085
imp 22086 89
imp 22087 20684
imp 22088 89
imp 22089 89
imp 4220 22090
imp 22091 89
imp 22092 89
imp 22068 22093
imp 22094 89
imp 22095 89
all 22096
imp 22097 89
imp 6486 22098
imp 6553 2368
imp 22100 89
imp 22099 22101
imp 22102 89
imp 22103 89
imp 13156 22104
imp 22105 89
imp 22106 89
all 22107
imp 22108 89
= 444 9836
imp 22110 89
all 22111
imp 22112 89
+ 9841 127
= 17 22114
imp 22115 89
all 22116
imp 22117 89
imp 22118 89
imp 22113 22119
imp 22120 89
imp 22121 89
imp 9833 22122
imp 22123 89
imp 22124 89
imp 415 22125
imp 22126 89
imp 22127 89
all 22128
imp 22129 89
imp 22130 89
all 22131
imp 22132 89
imp 22133 20701
imp 22134 89
imp 22135 89
all 22136
imp 22137 89
= 1250 0
imp 22139 1621
= 64 1671
imp 22141 89
imp 6319 22142
imp 22143 89
imp 22144 89
all 22145
imp 22146 89
imp 22139 89
imp 22148 5366
imp 5360 22149
imp 22150 89
imp 22147 22151
imp 22152 89
imp 22153 89
imp 22140 22154
imp 22155 89
imp 22156 89
imp 6303 22157
imp 22158 89
imp 22159 89
all 22160
imp 22161 89
imp 5314 22162
imp 22163 6344
imp 22164 89
imp 22165 4355
imp 22138 22166
imp 22109 22167
all 22168
all 22169
imp 13325 4260
imp 22171 89
imp 22172 89
all 22173
imp 22174 89
= 444 9932
imp 22176 89
all 22177
imp 22178 89
+ 9937 127
= 17 22180
imp 22181 89
all 22182
imp 22183 89
imp 22184 89
imp 22179 22185
imp 22186 89
imp 22187 89
imp 9929 22188
imp 22189 89
imp 22190 89
imp 415 22191
imp 22192 89
imp 22193 89
all 22194
imp 22195 89
imp 22196 89
all 22197
imp 22198 89
imp 22199 4322
imp 22200 89
imp 22201 89
all 22202
imp 22203 89
= 1671 0
imp 22205 1621
= 64 1636
imp 22207 89
imp 2582 22208
imp 22209 89
imp 22210 89
all 22211
imp 22212 89
imp 22205 89
imp 22214 2590
imp 2552 22215
imp 22216 89
imp 22213 22217
imp 22218 89
imp 22219 89
imp 22206 22220
imp 22221 89
imp 22222 89
imp 3712 22223
imp 22224 89
imp 22225 89
all 22226
imp 22227 89
imp 3750 22228
imp 22229 3754
imp 22230 89
imp 22231 4355
imp 22204 22232
imp 22175 22233
all 22234
all 22235
all 22236
spec 4362 283 5746
spec 22237 420 22238
spec 22170 5 22239
spec 22067 127 22240
spec 22001 1 22241
mp 21709 22242 5746
mp 21924 22243 5746
mp 21643 22244 5746
subst 3744 127 8 22245 9067
= 21893 1
+ 1 21684
+ 51 22248
+ 8 284
+ 18 501
= 1 22251
= 22251 1
+ 13 18074
+ 51 420
+ 7496 22255
= 22256 1
+ 51 21684
+ 1 22258
+ 5 267
= 22260 17868
spec 34 1 5746
spec 33 51 22262
spec 22261 21684 22263
+ 5 18074
+ 1 22265
+ 17 22255
+ 5 22267
= 22268 8
spec 17842 283 17843
refl 22266
law 22271
subst 22269 22265 22258 22270 22272
spec 16028 18074 16030
subst 22257 22266 22259 22273 22274
subst 22257 22259 22249 22264 22275
+ 13 284
+ 7496 501
= 22278 16027
= 1311 15706
spec 15 283 5746
spec 22280 51 22281
+ 420 51
= 1 22283
= 22283 1
s 14958
= 22286 208
add0 283
law 22288
refl 18136
law 22290
subst 22287 14948 283 22289 22291
addS 283 0
law 22293
subst 22285 18136 284 22292 22294
refl 18133
law 22296
subst 22284 18133 284 22295 22297
subst 15097 18133 18074 22282 22298
refl 22277
law 22300
subst 22279 284 18074 22299 22301
= 22251 21894
refl 22250
law 22304
subst 22303 8 13 16042 22305
subst 22253 22277 22254 22302 22306
subst 22253 22254 22249 22276 22307
subst 22252 22250 22249 22308 22305
+ 22248 51
+ 5 21891
+ 22311 51
= 22312 1
+ 21684 51
+ 1 22314
+ 21891 51
+ 5 22316
= 22317 8
= 22316 1
+ 5 18133
+ 17 22283
= 22321 25
refl 22320
law 22323
subst 22322 18133 18074 22282 22324
+ 21891 1
+ 17 1311
= 22326 22327
spec 10630 283 10631
spec 22328 51 22329
subst 22319 22320 22265 22325 22330
subst 22319 22265 22258 22270 22331
refl 22315
law 22333
subst 22318 22314 22258 22332 22334
+ 22311 1
+ 5 22326
= 22336 22337
spec 22 21684 16029
spec 22338 51 22339
subst 22313 22315 22259 22335 22340
subst 22313 22259 22249 22264 22341
= 21893 4763
+ 21684 1
= 21892 1
+ 5 15283
spec 32 283 15991
+ 17 15024
= 22348 25
spec 22280 1 22281
refl 16006
law 22351
subst 22349 2638 15283 22350 22352
spec 22328 1 22329
subst 22345 16006 22346 22353 22354
subst 22345 22346 22248 22347 22355
+ 22344 51
refl 22357
law 22358
subst 22343 22344 22248 22356 22359
subst 22247 22310 22249 22342 22360
subst 22247 22249 22250 22309 22361
subst 21895 8 127 22246 22362
subst 21683 21684 17 21890 22363
* 1363 1636
= 184 22365
imp 22366 89
all 22367
imp 22368 89
imp 22369 691
all 22370
all 22371
s 4773
* 22373 5
s 22374
= 444 22375
imp 22376 89
all 22377
imp 22378 89
* 1 22375
+ 22380 127
= 17 22381
imp 22382 89
all 22383
imp 22384 89
imp 22385 89
imp 22379 22386
imp 22387 89
imp 22388 89
imp 22372 22389
imp 22390 89
imp 22391 89
imp 415 22392
imp 22393 89
imp 22394 89
all 22395
imp 22396 89
imp 22397 89
all 22398
imp 22399 89
imp 5772 5168
imp 1667 5789
all 22402
all 22403
imp 22404 6853
imp 22405 89
imp 22406 89
imp 415 22407
imp 22408 89
imp 22409 89
all 22410
imp 22411 89
imp 22412 89
all 22413
imp 22414 89
imp 22415 3977
imp 22416 89
imp 22417 89
all 22418
imp 22419 89
imp 22420 20450
imp 22421 89
imp 22422 89
imp 13075 22423
imp 22424 89
imp 22425 89
imp 22401 22426
imp 22427 89
imp 22428 89
all 22429
imp 22430 89
imp 5767 22431
imp 5837 3324
imp 22433 89
imp 22432 22434
imp 22435 89
imp 22436 89
imp 22400 22437
imp 22438 89
imp 22439 89
all 22440
imp 22441 89
* 1326 1364
= 184 22443
imp 22444 89
all 22445
imp 22446 89
imp 22447 691
all 22448
all 22449
* 1242 1671
s 22451
* 22452 5
s 22453
= 444 22454
imp 22455 89
all 22456
imp 22457 89
* 1 22454
+ 22459 127
= 17 22460
imp 22461 89
all 22462
imp 22463 89
imp 22464 89
imp 22458 22465
imp 22466 89
imp 22467 89
imp 22450 22468
imp 22469 89
imp 22470 89
imp 415 22471
imp 22472 89
imp 22473 89
all 22474
imp 22475 89
imp 22476 89
all 22477
imp 22478 89
imp 6065 6130
imp 1632 6083
all 22481
all 22482
imp 22483 6883
imp 22484 89
imp 22485 89
imp 415 22486
imp 22487 89
imp 22488 89
all 22489
imp 22490 89
imp 22491 89
all 22492
imp 22493 89
imp 22494 3977
imp 22495 89
imp 22496 89
all 22497
imp 22498 89
imp 22499 14774
imp 22500 89
imp 22501 89
imp 13245 22502
imp 22503 89
imp 22504 89
imp 22480 22505
imp 22506 89
imp 22507 89
all 22508
imp 22509 89
imp 6060 22510
imp 6124 5168
imp 22512 89
imp 22511 22513
imp 22514 89
imp 22515 89
imp 22479 22516
imp 22517 89
imp 22518 89
all 22519
imp 22520 89
+ 128 51
= 283 22522
imp 21997 22523
imp 21828 22524
imp 22521 22525
* 1355 1327
= 184 22527
imp 22528 89
all 22529
imp 22530 89
imp 22531 691
all 22532
all 22533
s 22365
* 22535 5
s 22536
= 444 22537
imp 22538 89
all 22539
imp 22540 89
* 1 22537
+ 22542 127
= 17 22543
imp 22544 89
all 22545
imp 22546 89
imp 22547 89
imp 22541 22548
imp 22549 89
imp 22550 89
imp 22534 22551
imp 22552 89
imp 22553 89
imp 415 22554
imp 22555 89
imp 22556 89
all 22557
imp 22558 89
imp 22559 89
all 22560
imp 22561 89
imp 5319 6304
imp 1621 6304
imp 1359 5337
all 22565
all 22566
imp 22567 9136
imp 22568 89
imp 22569 89
imp 415 22570
imp 22571 89
imp 22572 89
all 22573
imp 22574 89
imp 22575 89
all 22576
imp 22577 89
imp 22578 3977
imp 22579 89
imp 22580 89
all 22581
imp 22582 89
imp 22583 5369
imp 22584 89
imp 22585 89
imp 22564 22586
imp 22587 89
imp 22588 89
imp 22563 22589
imp 22590 89
imp 22591 89
all 22592
imp 22593 89
imp 5314 22594
imp 5382 6130
imp 22596 89
imp 22595 22597
imp 22598 89
imp 22599 89
imp 22562 22600
imp 22601 89
imp 22602 89
all 22603
imp 22604 89
= 420 4886
imp 22062 22606
imp 21877 22607
imp 22605 22608
all 22609
* 1318 6223
= 184 22611
imp 22612 89
all 22613
imp 22614 89
imp 22615 691
all 22616
all 22617
s 22443
* 22619 5
s 22620
= 444 22621
imp 22622 89
all 22623
imp 22624 89
* 1 22621
+ 22626 127
= 17 22627
imp 22628 89
all 22629
imp 22630 89
imp 22631 89
imp 22625 22632
imp 22633 89
imp 22634 89
imp 22618 22635
imp 22636 89
imp 22637 89
imp 415 22638
imp 22639 89
imp 22640 89
all 22641
imp 22642 89
imp 22643 89
all 22644
imp 22645 89
imp 22646 22104
imp 22647 89
imp 22648 89
all 22649
imp 22650 89
* 1318 1355
= 184 22652
imp 22653 89
all 22654
imp 22655 89
imp 22656 691
all 22657
all 22658
s 21751
* 22660 5
s 22661
= 444 22662
imp 22663 89
all 22664
imp 22665 89
* 1 22662
+ 22667 127
= 17 22668
imp 22669 89
all 22670
imp 22671 89
imp 22672 89
imp 22666 22673
imp 22674 89
imp 22675 89
imp 22659 22676
imp 22677 89
imp 22678 89
imp 415 22679
imp 22680 89
imp 22681 89
all 22682
imp 22683 89
imp 22684 89
all 22685
imp 22686 89
imp 22687 20701
imp 22688 89
imp 22689 89
all 22690
imp 22691 89
imp 22165 4887
imp 22692 22693
imp 22651 22694
all 22695
all 22696
* 5321 1250
= 184 22698
imp 22699 89
all 22700
imp 22701 89
imp 22702 691
all 22703
all 22704
* 1355 732
s 22706
* 22707 5
s 22708
= 444 22709
imp 22710 89
all 22711
imp 22712 89
* 1 22709
+ 22714 127
= 17 22715
imp 22716 89
all 22717
imp 22718 89
imp 22719 89
imp 22713 22720
imp 22721 89
imp 22722 89
imp 22705 22723
imp 22724 89
imp 22725 89
imp 415 22726
imp 22727 89
imp 22728 89
all 22729
imp 22730 89
imp 22731 89
all 22732
imp 22733 89
imp 6722 1309
imp 7062 4200
imp 22736 89
imp 22737 89
imp 415 22738
imp 22739 89
imp 22740 89
all 22741
imp 22742 89
imp 22743 89
all 22744
imp 22745 89
imp 22746 3977
imp 22747 89
imp 22748 89
all 22749
imp 22750 89
imp 22751 21106
imp 22752 89
imp 22753 89
imp 4220 22754
imp 22755 89
imp 22756 89
imp 22735 22757
imp 22758 89
imp 22759 89
all 22760
imp 22761 89
imp 6717 22762
imp 6784 2368
imp 22764 89
imp 22763 22765
imp 22766 89
imp 22767 89
imp 22734 22768
imp 22769 89
imp 22770 89
all 22771
imp 22772 89
imp 21163 21123
imp 22774 89
imp 22775 89
all 22776
imp 22777 89
imp 6574 4860
imp 22779 89
imp 22780 89
all 22781
imp 22782 89
imp 4866 6537
imp 6531 22784
imp 22785 89
imp 22783 22786
imp 22787 89
imp 22788 89
imp 4858 22789
imp 22790 89
imp 22791 89
imp 6558 22792
imp 22793 89
imp 22794 89
all 22795
imp 22796 89
imp 6486 22797
imp 22798 6599
imp 22799 89
imp 22800 4887
imp 22778 22801
imp 22773 22802
all 22803
all 22804
all 22805
imp 5767 22806
spec 4895 420 5746
spec 22807 283 22808
mp 3323 22809 5746
spec 22697 142 22810
spec 22610 17 22811
spec 22526 1 22812
mp 22442 22813 5746
mp 21750 22814 5746
mp 21643 22815 5746
subst 14974 21680 21678 22364 22816
mp 21679 5746 22817
intro 22818
gen 22819
mp 21645 21677 22820
intro 22821
dne 22822
mp 21616 5746 22823
intro 22824
gen 22825
mp 21604 21614 22826
intro 22827
dne 22828
mp 21574 5746 22829
intro 22830
gen 22831
mp 21526 21572 22832
intro 22833
dne 22834
intro 22835
intro 22836
gen 22837
gen 22838
intro 22839
gen 22840
mp 21412 21524 22841
intro 22842
gen 22843
mp 4999 21343 22844
intro 22845
= 283 208
imp 22847 89
all 22848
spec 272 142 5746
spec 7285 142 7290
mp 7283 22851 7292
mp 2552 5746 5746
intro 22853
intro 22854
mp 4217 5746 22855
intro 22856
dne 22857
mp 2552 22852 22858
mp 11424 22850 22859
+ 18 51
= 127 22861
+ 21710 506
= 184 22863
imp 22864 89
all 22865
imp 22866 89
imp 22867 691
all 22868
all 22869
+ 4405 283
s 22871
* 22872 5
s 22873
= 444 22874
imp 22875 89
all 22876
imp 22877 89
* 1 22874
+ 22879 127
= 17 22880
imp 22881 89
all 22882
imp 22883 89
imp 22884 89
imp 22878 22885
imp 22886 89
imp 22887 89
imp 22870 22888
imp 22889 89
imp 22890 89
imp 415 22891
imp 22892 89
imp 22893 89
all 22894
imp 22895 89
imp 22896 89
all 22897
imp 22898 89
imp 22899 20465
imp 22900 89
imp 22901 89
all 22902
imp 22903 89
imp 22904 89
all 22905
+ 21751 558
= 184 22907
imp 22908 89
all 22909
imp 22910 89
imp 22911 691
all 22912
all 22913
+ 21527 420
s 22915
* 22916 5
s 22917
= 444 22918
imp 22919 89
all 22920
imp 22921 89
* 1 22918
+ 22923 127
= 17 22924
imp 22925 89
all 22926
imp 22927 89
imp 22928 89
imp 22922 22929
imp 22930 89
imp 22931 89
imp 22914 22932
imp 22933 89
imp 22934 89
imp 415 22935
imp 22936 89
imp 22937 89
all 22938
imp 22939 89
imp 22940 89
all 22941
imp 22942 89
imp 22943 4003
imp 22944 89
imp 22945 89
all 22946
imp 22947 89
imp 22948 89
all 22949
imp 22950 89
+ 3426 1
spec 4020 22952 5746
spec 22951 283 22953
+ 246 51
= 142 22955
= 4781 0
imp 22957 1621
= 64 21344
imp 22959 89
imp 21973 22960
imp 22961 89
imp 22962 89
all 22963
imp 22964 89
imp 22957 89
imp 22966 5821
imp 5814 22967
imp 22968 89
imp 22965 22969
imp 22970 89
imp 22971 89
imp 22958 22972
imp 22973 89
imp 22974 89
imp 21959 22975
imp 22976 89
imp 22977 89
all 22978
imp 22979 89
imp 5767 22980
imp 22981 21995
imp 22982 89
imp 22983 89
all 22984
= 21344 0
imp 22986 1621
= 64 4773
imp 22988 89
imp 604 22989
imp 22990 89
imp 22991 89
all 22992
imp 22993 89
imp 22986 89
imp 22995 2386
imp 2380 22996
imp 22997 89
imp 22994 22998
imp 22999 89
imp 23000 89
imp 22987 23001
imp 23002 89
imp 23003 89
imp 2367 23004
imp 23005 89
imp 23006 89
all 23007
imp 23008 89
imp 2362 23009
imp 23010 2404
imp 23011 89
imp 23012 89
all 23013
imp 23014 89
* 420 284
spec 2410 23016 5746
spec 23015 420 23017
+ 669 51
= 283 23019
= 420 1
+ 1846 51
= 13 23022
imp 21786 20895
imp 23024 89
imp 23025 89
all 23026
imp 23027 89
imp 22943 14831
imp 23029 89
imp 23030 89
all 23031
imp 23032 89
+ 21837 724
= 184 23034
imp 23035 89
all 23036
imp 23037 89
imp 23038 691
all 23039
all 23040
s 22863
* 23042 5
s 23043
= 444 23044
imp 23045 89
all 23046
imp 23047 89
* 1 23044
+ 23049 127
= 17 23050
imp 23051 89
all 23052
imp 23053 89
imp 23054 89
imp 23048 23055
imp 23056 89
imp 23057 89
imp 23041 23058
imp 23059 89
imp 23060 89
imp 415 23061
imp 23062 89
imp 23063 89
all 23064
imp 23065 89
imp 23066 89
all 23067
imp 23068 89
imp 23069 5387
imp 23070 89
imp 23071 89
all 23072
imp 23073 89
imp 21872 5471
imp 23075 89
imp 23076 89
all 23077
imp 23078 89
imp 23079 3115
imp 23074 23080
+ 22652 671
= 184 23082
imp 23083 89
all 23084
imp 23085 89
imp 23086 691
all 23087
all 23088
s 22907
* 23090 5
s 23091
= 444 23092
imp 23093 89
all 23094
imp 23095 89
* 1 23092
+ 23097 127
= 17 23098
imp 23099 89
all 23100
imp 23101 89
imp 23102 89
imp 23096 23103
imp 23104 89
imp 23105 89
imp 23089 23106
imp 23107 89
imp 23108 89
imp 415 23109
imp 23110 89
imp 23111 89
all 23112
imp 23113 89
imp 23114 89
all 23115
imp 23116 89
imp 23117 20701
imp 23118 89
imp 23119 89
all 23120
imp 23121 89
imp 22687 20726
imp 23123 89
imp 23124 89
all 23125
imp 23126 89
imp 23127 119
imp 23122 23128
all 23129
= 444 558
imp 23131 89
all 23132
imp 23133 89
* 5321 1318
+ 23135 558
= 184 23136
imp 23137 89
all 23138
imp 23139 89
imp 23140 691
all 23141
all 23142
+ 21837 420
s 23144
* 23145 5
s 23146
= 444 23147
imp 23148 89
all 23149
imp 23150 89
* 1 23147
+ 23152 127
= 17 23153
imp 23154 89
all 23155
imp 23156 89
imp 23157 89
imp 23151 23158
imp 23159 89
imp 23160 89
imp 23143 23161
imp 23162 89
imp 23163 89
imp 415 23164
imp 23165 89
imp 23166 89
all 23167
imp 23168 89
imp 23169 89
all 23170
imp 23171 89
imp 23172 21123
imp 23173 89
imp 23174 89
all 23175
imp 23176 89
= 184 23135
imp 23178 89
all 23179
imp 23180 89
imp 23181 691
all 23182
all 23183
s 21837
* 23185 5
s 23186
= 444 23187
imp 23188 89
all 23189
imp 23190 89
* 1 23187
+ 23192 127
= 17 23193
imp 23194 89
all 23195
imp 23196 89
imp 23197 89
imp 23191 23198
imp 23199 89
imp 23200 89
imp 23184 23201
imp 23202 89
imp 23203 89
imp 415 23204
imp 23205 89
imp 23206 89
all 23207
imp 23208 89
imp 23209 89
all 23210
imp 23211 89
imp 23212 21183
imp 23213 89
imp 23214 89
all 23215
imp 23216 89
imp 23217 119
imp 23177 23218
all 23219
all 23220
imp 18353 23221
* 6416 724
+ 23223 558
= 184 23224
imp 23225 89
all 23226
imp 23227 89
imp 23228 691
all 23229
all 23230
* 1318 506
+ 23232 420
s 23233
* 23234 5
s 23235
= 444 23236
imp 23237 89
all 23238
imp 23239 89
* 1 23236
+ 23241 127
= 17 23242
imp 23243 89
all 23244
imp 23245 89
imp 23246 89
imp 23240 23247
imp 23248 89
imp 23249 89
imp 23231 23250
imp 23251 89
imp 23252 89
imp 415 23253
imp 23254 89
imp 23255 89
all 23256
imp 23257 89
imp 23258 89
all 23259
imp 23260 89
imp 7827 3977
imp 23262 89
imp 23263 89
all 23264
imp 23265 89
imp 3504 6986
imp 6980 23267
imp 23268 89
imp 23266 23269
imp 23270 89
imp 23271 89
imp 4124 23272
imp 23273 89
imp 23274 89
imp 7813 23275
imp 23276 89
imp 23277 89
all 23278
imp 23279 89
imp 6934 23280
imp 23281 7849
imp 23282 89
imp 23283 89
imp 23261 23284
imp 23285 89
imp 23286 89
all 23287
imp 23288 89
= 184 23223
imp 23290 89
all 23291
imp 23292 89
imp 23293 691
all 23294
all 23295
s 23232
* 23297 5
s 23298
= 444 23299
imp 23300 89
all 23301
imp 23302 89
* 1 23299
+ 23304 127
= 17 23305
imp 23306 89
all 23307
imp 23308 89
imp 23309 89
imp 23303 23310
imp 23311 89
imp 23312 89
imp 23296 23313
imp 23314 89
imp 23315 89
imp 415 23316
imp 23317 89
imp 23318 89
all 23319
imp 23320 89
imp 23321 89
all 23322
imp 23323 89
imp 6971 3977
imp 23325 89
imp 23326 89
all 23327
imp 23328 89
imp 23329 23269
imp 23330 89
imp 23331 89
imp 3964 23332
imp 23333 89
imp 23334 89
imp 6940 23335
imp 23336 89
imp 23337 89
all 23338
imp 23339 89
imp 6934 23340
imp 23341 7004
imp 23342 89
imp 23343 89
imp 23324 23344
imp 23345 89
imp 23346 89
all 23347
imp 23348 89
imp 23349 119
imp 23289 23350
all 23351
all 23352
imp 18635 23353
all 23354
spec 4538 506 5746
spec 23355 420 23356
spec 23222 17 23357
subst 5761 506 183 5746 16681
subst 19594 183 506 23359 19595
mp 23134 23358 23360
spec 23130 5 23361
spec 23081 142 23362
mp 23033 23363 5746
mp 23028 23364 5746
subst 262 5 142 23365 7810
= 2638 23022
imp 21646 1309
imp 20536 21649
imp 23369 89
imp 23370 89
all 23371
imp 23372 89
imp 23373 21981
imp 23374 89
imp 23375 89
imp 23368 23376
imp 23377 89
imp 23378 89
imp 20522 23379
imp 23380 89
imp 23381 89
all 23382
imp 23383 89
imp 22986 2283
imp 14851 22989
imp 23386 89
imp 23387 89
all 23388
imp 23389 89
imp 22995 6108
imp 5303 23391
imp 23392 89
imp 23390 23393
imp 23394 89
imp 23395 89
imp 23385 23396
imp 23397 89
imp 23398 89
imp 14837 23399
imp 23400 89
imp 23401 89
all 23402
imp 23403 89
imp 22059 4764
imp 23404 23405
= 4773 0
imp 23407 2283
= 64 22451
imp 23409 89
imp 5449 23410
imp 23411 89
imp 23412 89
all 23413
imp 23414 89
imp 23407 89
imp 23416 5366
imp 5360 23417
imp 23418 89
imp 23415 23419
imp 23420 89
imp 23421 89
imp 23408 23422
imp 23423 89
imp 23424 89
imp 5435 23425
imp 23426 89
imp 23427 89
all 23428
imp 23429 89
imp 22162 4764
imp 23430 23431
all 23432
* 1242 127
= 23434 0
imp 23435 2283
* 1363 142
= 64 23437
imp 23438 89
imp 6522 23439
imp 23440 89
imp 23441 89
all 23442
imp 23443 89
imp 23435 89
imp 23445 6537
imp 6531 23446
imp 23447 89
imp 23444 23448
imp 23449 89
imp 23450 89
imp 23436 23451
imp 23452 89
imp 23453 89
imp 6492 23454
imp 23455 89
imp 23456 89
all 23457
imp 23458 89
imp 6574 2371
imp 23460 89
imp 23461 89
all 23462
imp 23463 89
imp 23464 6540
imp 23465 89
imp 23466 89
imp 2369 23467
imp 23468 89
imp 23469 89
imp 6558 23470
imp 23471 89
imp 23472 89
all 23473
imp 23474 89
imp 23475 4764
imp 23459 23476
all 23477
all 23478
imp 207 23479
imp 5814 23480
spec 4771 506 5746
spec 23481 501 23482
mp 5533 5746 5746
intro 23484
intro 23485
mp 5766 5746 23486
intro 23487
dne 23488
mp 5533 23483 23489
= 0 501
= 267 732
imp 23492 89
all 23493
imp 23494 89
spec 8954 501 8955
spec 476 420 5746
mp 23495 23496 23497
= 1 732
refl 501
law 23500
subst 23499 501 0 5746 23501
mp 23491 23498 23502
intro 23503
mp 21626 23490 23504
spec 23433 1 23505
spec 23406 127 23506
mp 22981 5746 5746
intro 23508
intro 23509
mp 22982 5746 23510
intro 23511
dne 23512
mp 5767 23513 5746
mp 22980 23507 23514
imp 5767 23384
imp 23516 20555
mp 23516 5746 5746
intro 23518
intro 23519
mp 23517 5746 23520
intro 23521
dne 23522
mp 5767 23523 5746
mp 23384 23515 23524
subst 4901 1 17847 23525 7228
+ 283 18110
= 23527 1
= 1 23022
= 23022 1
= 23022 4763
refl 23019
law 23532
subst 23531 669 15174 15286 23533
subst 23530 18158 18067 18187 23534
subst 23529 23019 18067 23535 23533
= 23527 2638
+ 142 17847
refl 23538
law 23539
subst 23537 17847 18072 18109 23540
subst 23528 18077 18067 18094 23541
subst 23528 18067 23019 23536 23542
subst 23367 17847 1 23526 23543
subst 23023 142 5 23366 23544
+ 4414 127
s 23546
= 23547 0
imp 23548 1621
+ 4908 142
s 23550
= 64 23551
imp 23552 89
imp 21973 23553
imp 23554 89
imp 23555 89
all 23556
imp 23557 89
imp 23548 89
imp 23559 5821
imp 5814 23560
imp 23561 89
imp 23558 23562
imp 23563 89
imp 23564 89
imp 23549 23565
imp 23566 89
imp 23567 89
imp 21959 23568
imp 23569 89
imp 23570 89
all 23571
imp 23572 89
imp 5767 23573
imp 23574 21995
imp 23575 89
= 184 23090
imp 23577 89
all 23578
imp 23579 89
imp 23580 691
all 23581
all 23582
s 22916
* 23584 5
s 23585
= 444 23586
imp 23587 89
all 23588
imp 23589 89
* 1 23586
+ 23591 127
= 17 23592
imp 23593 89
all 23594
imp 23595 89
imp 23596 89
imp 23590 23597
imp 23598 89
imp 23599 89
imp 23583 23600
imp 23601 89
imp 23602 89
imp 415 23603
imp 23604 89
imp 23605 89
all 23606
imp 23607 89
imp 23608 89
all 23609
imp 23610 89
imp 23611 22516
imp 23612 89
imp 23613 89
all 23614
imp 23615 89
s 23034
= 184 23617
imp 23618 89
all 23619
imp 23620 89
imp 23621 691
all 23622
all 23623
s 23042
* 23625 5
s 23626
= 444 23627
imp 23628 89
all 23629
imp 23630 89
* 1 23627
+ 23632 127
= 17 23633
imp 23634 89
all 23635
imp 23636 89
imp 23637 89
imp 23631 23638
imp 23639 89
imp 23640 89
imp 23624 23641
imp 23642 89
imp 23643 89
imp 415 23644
imp 23645 89
imp 23646 89
all 23647
imp 23648 89
imp 23649 89
all 23650
imp 23651 89
imp 23652 22600
imp 23653 89
imp 23654 89
all 23655
imp 23656 89
= 23551 0
imp 23658 1621
= 64 22872
imp 23660 89
imp 6145 23661
imp 23662 89
imp 23663 89
all 23664
imp 23665 89
imp 23658 89
imp 23667 6108
imp 5303 23668
imp 23669 89
imp 23666 23670
imp 23671 89
imp 23672 89
imp 23659 23673
imp 23674 89
imp 23675 89
imp 6129 23676
imp 23677 89
imp 23678 89
all 23679
imp 23680 89
imp 6060 23681
imp 23682 6170
imp 23683 89
= 420 25
imp 23684 23685
imp 23657 23686
imp 23074 23687
imp 6491 3324
imp 1246 6508
all 23690
all 23691
imp 23692 5288
imp 23693 89
imp 23694 89
imp 415 23695
imp 23696 89
imp 23697 89
all 23698
imp 23699 89
imp 23700 89
all 23701
imp 23702 89
imp 23703 3977
imp 23704 89
imp 23705 89
all 23706
imp 23707 89
imp 23708 20684
imp 23709 89
imp 23710 89
imp 11917 23711
imp 23712 89
imp 23713 89
imp 23689 23714
imp 23715 89
imp 23716 89
all 23717
imp 23718 89
imp 6486 23719
imp 6553 1309
imp 23721 89
imp 23720 23722
imp 23723 89
imp 23724 89
imp 23117 23725
imp 23726 89
imp 23727 89
all 23728
imp 23729 89
s 23082
= 184 23731
imp 23732 89
all 23733
imp 23734 89
imp 23735 691
all 23736
all 23737
s 23090
* 23739 5
s 23740
= 444 23741
imp 23742 89
all 23743
imp 23744 89
* 1 23741
+ 23746 127
= 17 23747
imp 23748 89
all 23749
imp 23750 89
imp 23751 89
imp 23745 23752
imp 23753 89
imp 23754 89
imp 23738 23755
imp 23756 89
imp 23757 89
imp 415 23758
imp 23759 89
imp 23760 89
all 23761
imp 23762 89
imp 23763 89
all 23764
imp 23765 89
imp 23766 20701
imp 23767 89
imp 23768 89
all 23769
imp 23770 89
= 22872 0
imp 23772 1621
= 64 22916
imp 23774 89
imp 6319 23775
imp 23776 89
imp 23777 89
all 23778
imp 23779 89
imp 23772 89
imp 23781 5366
imp 5360 23782
imp 23783 89
imp 23780 23784
imp 23785 89
imp 23786 89
imp 23773 23787
imp 23788 89
imp 23789 89
imp 6303 23790
imp 23791 89
imp 23792 89
all 23793
imp 23794 89
imp 5314 23795
imp 23796 6344
imp 23797 89
imp 23798 22063
imp 23771 23799
imp 23730 23800
all 23801
+ 23135 1242
= 184 23803
imp 23804 89
all 23805
imp 23806 89
imp 23807 691
all 23808
all 23809
* 23617 5
s 23811
= 444 23812
imp 23813 89
all 23814
imp 23815 89
* 1 23812
+ 23817 127
= 17 23818
imp 23819 89
all 23820
imp 23821 89
imp 23822 89
imp 23816 23823
imp 23824 89
imp 23825 89
imp 23810 23826
imp 23827 89
imp 23828 89
imp 415 23829
imp 23830 89
imp 23831 89
all 23832
imp 23833 89
imp 23834 89
all 23835
imp 23836 89
imp 23837 22768
imp 23838 89
imp 23839 89
all 23840
imp 23841 89
s 23803
= 184 23843
imp 23844 89
all 23845
imp 23846 89
imp 23847 691
all 23848
all 23849
s 23617
* 23851 5
s 23852
= 444 23853
imp 23854 89
all 23855
imp 23856 89
* 1 23853
+ 23858 127
= 17 23859
imp 23860 89
all 23861
imp 23862 89
imp 23863 89
imp 23857 23864
imp 23865 89
imp 23866 89
imp 23850 23867
imp 23868 89
imp 23869 89
imp 415 23870
imp 23871 89
imp 23872 89
all 23873
imp 23874 89
imp 23875 89
all 23876
imp 23877 89
imp 23878 21123
imp 23879 89
imp 23880 89
all 23881
imp 23882 89
= 22916 0
imp 23884 1621
= 64 23042
imp 23886 89
imp 6574 23887
imp 23888 89
imp 23889 89
all 23890
imp 23891 89
imp 23884 89
imp 23893 6537
imp 6531 23894
imp 23895 89
imp 23892 23896
imp 23897 89
imp 23898 89
imp 23885 23899
imp 23900 89
imp 23901 89
imp 6558 23902
imp 23903 89
imp 23904 89
all 23905
imp 23906 89
imp 6486 23907
imp 23908 6599
imp 23909 89
imp 23910 4355
imp 23883 23911
imp 23842 23912
all 23913
all 23914
* 6416 5321
+ 23916 1363
= 184 23917
imp 23918 89
all 23919
imp 23920 89
imp 23921 691
all 23922
all 23923
* 23731 5
s 23925
= 444 23926
imp 23927 89
all 23928
imp 23929 89
* 1 23926
+ 23931 127
= 17 23932
imp 23933 89
all 23934
imp 23935 89
imp 23936 89
imp 23930 23937
imp 23938 89
imp 23939 89
imp 23924 23940
imp 23941 89
imp 23942 89
imp 415 23943
imp 23944 89
imp 23945 89
all 23946
imp 23947 89
imp 23948 89
all 23949
imp 23950 89
imp 23951 4260
imp 23952 89
imp 23953 89
all 23954
imp 23955 89
s 23917
= 184 23957
imp 23958 89
all 23959
imp 23960 89
imp 23961 691
all 23962
all 23963
s 23731
* 23965 5
s 23966
= 444 23967
imp 23968 89
all 23969
imp 23970 89
* 1 23967
+ 23972 127
= 17 23973
imp 23974 89
all 23975
imp 23976 89
imp 23977 89
imp 23971 23978
imp 23979 89
imp 23980 89
imp 23964 23981
imp 23982 89
imp 23983 89
imp 415 23984
imp 23985 89
imp 23986 89
all 23987
imp 23988 89
imp 23989 89
all 23990
imp 23991 89
imp 23992 4322
imp 23993 89
imp 23994 89
all 23995
imp 23996 89
= 23042 0
imp 23998 1621
= 64 23090
imp 24000 89
imp 2582 24001
imp 24002 89
imp 24003 89
all 24004
imp 24005 89
imp 23998 89
imp 24007 2590
imp 2552 24008
imp 24009 89
imp 24006 24010
imp 24011 89
imp 24012 89
imp 23999 24013
imp 24014 89
imp 24015 89
imp 3712 24016
imp 24017 89
imp 24018 89
all 24019
imp 24020 89
imp 3750 24021
imp 24022 3754
imp 24023 89
imp 24024 4355
imp 23997 24025
imp 23956 24026
all 24027
all 24028
all 24029
+ 4916 17
spec 4362 24031 5746
spec 24030 506 24032
spec 23915 5 24033
spec 23802 283 24034
spec 23688 1 24035
mp 23033 24036 5746
imp 1202 22600
imp 24038 89
imp 24039 89
all 24040
imp 24041 89
s 24031
= 1 23547
+ 17622 127
s 24045
* 1 732
= 24046 24047
* 304 506
+ 24049 127
s 24050
= 24051 1
+ 17 17717
+ 51 24053
* 183 501
* 304 732
= 1 24056
= 24056 1
* 17838 22255
+ 51 506
* 18072 24060
= 24061 1
+ 17 17704
+ 22255 24063
+ 127 17721
+ 24060 24065
= 24066 1
+ 420 24063
+ 51 24068
+ 506 24065
+ 51 24070
= 24071 267
= 24070 1
+ 17 17766
+ 127 17768
= 24075 128
refl 24074
law 24077
subst 24076 17766 17717 17771 24078
+ 506 128
+ 127 3326
= 24080 24081
spec 17739 17 17740
spec 24082 17704 24083
subst 24073 24074 24053 24079 24084
refl 24069
law 24086
subst 24072 24068 24053 24085 24087
+ 24060 1
+ 51 3326
= 24089 24090
spec 17870 420 17871
spec 24091 24063 24092
subst 24067 24069 24054 24088 24093
* 51 22255
* 17 22255
+ 24095 24096
* 51 24060
* 127 24060
+ 24098 24099
= 24100 1
+ 22255 24096
+ 24060 24099
= 24103 24089
= 24099 1
+ 20082 17704
+ 19544 17721
= 24107 18754
refl 24106
law 24109
subst 24108 20082 17 20092 24110
spec 20099 420 20105
subst 24105 24106 24063 24111 24112
refl 24102
law 24114
subst 24104 24096 24063 24113 24115
+ 1 24099
= 24100 24117
= 24098 1
* 51 51
+ 24120 17603
+ 24120 17605
= 24122 1
+ 51 17603
+ 51 17605
= 24125 267
refl 24124
law 24127
subst 24126 17603 420 17609 24128
+ 1 17605
= 24122 24130
spec 56 51 5746
refl 24121
law 24133
subst 24131 24120 51 24132 24134
subst 24123 24124 22255 24129 24135
* 51 267
+ 24120 55
= 24137 24138
* 51 8
+ 401 55
= 24140 24141
all 24142
spec 74 51 5746
spec 24143 51 24144
spec 24139 420 24145
subst 24119 24121 22255 24136 24146
refl 24097
law 24148
subst 24118 24095 22255 24147 24149
subst 24101 24102 24064 24116 24150
* 18072 1
+ 55 842
= 24152 24153
spec 17616 17 17617
spec 24154 22255 24155
subst 24062 24097 24064 24151 24156
subst 24062 24064 24054 24094 24157
* 17838 501
* 18072 732
= 24160 24152
= 732 1
spec 17600 51 17601
+ 506 51
= 1 24164
= 24164 1
s 14996
= 24167 208
add0 420
law 24169
refl 22286
law 24171
subst 24168 14958 420 24170 24172
addS 420 0
law 24174
subst 24166 22286 501 24173 24175
refl 22283
law 24177
subst 24165 22283 501 24176 24178
subst 24162 22283 22255 24163 24179
refl 24159
law 24181
subst 24161 501 22255 24180 24182
= 24056 24047
refl 24055
law 24185
subst 24184 183 17838 18578 24186
subst 24058 24159 24059 24183 24187
subst 24058 24059 24054 24158 24188
subst 24057 24055 24054 24189 24186
+ 24053 51
+ 127 17722
+ 24192 51
= 24193 1
+ 51 17717
+ 17 24195
+ 127 267
+ 51 128
= 24197 24198
+ 142 8
+ 5 143
= 24200 24201
all 24202
spec 34 17 5746
spec 24203 51 24204
spec 24199 17717 24205
+ 17717 51
+ 17 24207
+ 17722 51
+ 127 24209
= 24210 128
= 24209 1
+ 17704 22255
+ 17721 267
+ 51 17732
= 24214 24215
spec 18461 51 18462
spec 24216 420 24217
+ 17704 22283
+ 17721 24164
= 24220 17732
refl 24219
law 24222
subst 24221 22283 22255 24163 24223
spec 18475 51 18481
subst 24212 24219 24213 24224 24225
subst 24212 24213 24195 24218 24226
refl 24208
law 24228
subst 24211 24207 24195 24227 24229
+ 24192 1
+ 127 18474
= 24231 24232
+ 5732 1
= 24234 24200
all 24235
spec 23 17 5746
spec 24236 17717 24237
spec 24233 51 24238
subst 24194 24208 24196 24230 24239
subst 24194 24196 24054 24206 24240
s 24053
= 1 24193
+ 24053 0
s 24244
+ 24192 0
s 24246
= 24247 208
add0 24053
law 24249
refl 24245
law 24251
subst 24248 24244 24053 24250 24252
addS 24053 0
law 24254
subst 24194 24245 24242 24253 24255
refl 24191
law 24257
subst 24243 24191 24242 24256 24258
= 24051 208
+ 1040 17
= 24050 1
+ 17717 17
+ 17722 127
= 24264 1
+ 17704 21891
+ 17721 128
+ 127 17732
= 24267 24268
spec 18461 17 18462
spec 24269 420 24270
+ 17704 15239
+ 17721 1627
= 24273 17732
spec 17600 17 17601
refl 24272
law 24276
subst 24274 15239 21891 24275 24277
spec 18475 17 18481
subst 24265 24272 24266 24278 24279
subst 24265 24266 24053 24271 24280
= 24050 4691
= 24049 1
* 17838 420
* 18072 506
= 24285 1
+ 17603 17704
+ 17605 17721
= 24288 18754
refl 24287
law 24290
subst 24289 17603 420 17609 24291
spec 24154 420 24155
subst 24286 24287 17766 24292 24293
subst 24286 17766 17717 17771 24294
= 24049 17622
refl 1040
law 24297
subst 24296 183 17838 18578 24298
subst 24283 24284 17717 24295 24299
refl 24261
law 24301
subst 24282 1040 17717 24300 24302
subst 24262 24263 24053 24281 24303
s 24261
refl 24305
law 24306
subst 24260 24261 24053 24304 24307
subst 24052 24242 24191 24259 24308
subst 24052 24191 24054 24241 24309
subst 24052 24054 24055 24190 24310
subst 24048 183 506 23359 24311
refl 24043
law 24313
subst 24044 24043 21352 24312 24314
subst 24042 21352 24043 24315 5746
mp 23616 24037 24316
subst 14872 21352 24043 24315 5746
mp 23576 24317 24318
subst 23021 8 23019 23545 24319
mp 23020 5746 24320
intro 24321
gen 24322
mp 22985 23018 24323
intro 24324
dne 24325
mp 22956 5746 24326
intro 24327
gen 24328
mp 22906 22954 24329
intro 24330
dne 24331
mp 22862 5746 24332
intro 24333
gen 24334
mp 22849 22860 24335
intro 24336
dne 24337
intro 24338
intro 24339
intro 24340
gen 24341
gen 24342
gen 24343
intro 24344
gen 24345
gen 24346
mp 4896 22846 24347
intro 24348
imp 4707 574
all 24350
all 24351
= 5575 4712
imp 24353 89
all 24354
imp 24355 89
+ 4717 420
= 17 24357
imp 24358 89
all 24359
imp 24360 89
imp 24361 89
imp 24356 24362
imp 24363 89
imp 24364 89
imp 24352 24365
imp 24366 89
imp 24367 89
imp 415 24368
imp 24369 89
imp 24370 89
all 24371
imp 24372 89
imp 24373 89
all 24374
imp 24375 89
imp 4707 2300
all 24377
all 24378
= 1304 4712
imp 24380 89
all 24381
imp 24382 89
+ 4717 506
= 17 24384
imp 24385 89
all 24386
imp 24387 89
imp 24388 89
imp 24383 24389
imp 24390 89
imp 24391 89
imp 24379 24392
imp 24393 89
imp 24394 89
imp 415 24395
imp 24396 89
imp 24397 89
all 24398
imp 24399 89
imp 24400 89
all 24401
imp 24402 89
imp 2772 3507
imp 24404 89
imp 24405 89
all 24406
imp 24407 89
imp 3475 2829
imp 2783 24409
imp 24410 89
imp 24408 24411
imp 24412 89
imp 24413 89
imp 3505 24414
imp 24415 89
imp 24416 89
imp 2741 24417
imp 24418 89
imp 24419 89
all 24420
imp 24421 89
= 17 4763
imp 2852 24423
imp 24422 24424
imp 24403 24425
imp 4707 2568
all 24427
all 24428
= 5942 4712
imp 24430 89
all 24431
imp 24432 89
+ 4717 558
= 17 24434
imp 24435 89
all 24436
imp 24437 89
imp 24438 89
imp 24433 24439
imp 24440 89
imp 24441 89
imp 24429 24442
imp 24443 89
imp 24444 89
imp 415 24445
imp 24446 89
imp 24447 89
all 24448
imp 24449 89
imp 24450 89
all 24451
imp 24452 89
= 3467 0
imp 24454 2283
= 64 4916
imp 24456 89
imp 3402 24457
imp 24458 89
imp 24459 89
all 24460
imp 24461 89
imp 24454 89
imp 24463 3412
imp 3312 24464
imp 24465 89
imp 24462 24466
imp 24467 89
imp 24468 89
imp 24455 24469
imp 24470 89
imp 24471 89
imp 3387 24472
imp 24473 89
imp 24474 89
all 24475
imp 24476 89
imp 4690 4764
imp 24477 24478
imp 24453 24479
all 24480
imp 4707 2758
all 24482
all 24483
= 695 4712
imp 24485 89
all 24486
imp 24487 89
+ 4717 283
= 17 24489
imp 24490 89
all 24491
imp 24492 89
imp 24493 89
imp 24488 24494
imp 24495 89
imp 24496 89
imp 24484 24497
imp 24498 89
imp 24499 89
imp 415 24500
imp 24501 89
imp 24502 89
all 24503
imp 24504 89
imp 24505 89
all 24506
imp 24507 89
* 127 420
= 24509 0
imp 24510 2283
* 142 506
= 64 24512
imp 24513 89
imp 5650 24514
imp 24515 89
imp 24516 89
all 24517
imp 24518 89
imp 24510 89
imp 24520 5539
imp 5533 24521
imp 24522 89
imp 24519 24523
imp 24524 89
imp 24525 89
imp 24511 24526
imp 24527 89
imp 24528 89
imp 5636 24529
imp 24530 89
imp 24531 89
all 24532
imp 24533 89
imp 5524 5805
imp 24535 89
imp 24536 89
all 24537
imp 24538 89
imp 5815 5539
imp 5533 24540
imp 24541 89
imp 24539 24542
imp 24543 89
imp 24544 89
imp 5187 24545
imp 24546 89
imp 24547 89
imp 5510 24548
imp 24549 89
imp 24550 89
all 24551
imp 24552 89
imp 24553 4764
imp 24534 24554
imp 24508 24555
all 24556
all 24557
imp 3391 4637
imp 24559 89
imp 24560 89
imp 415 24561
imp 24562 89
imp 24563 89
all 24564
imp 24565 89
imp 24566 89
all 24567
imp 24568 89
= 17721 0
imp 24570 2283
= 64 18456
imp 24572 89
imp 5803 24573
imp 24574 89
imp 24575 89
all 24576
imp 24577 89
imp 24570 89
imp 24579 5821
imp 5814 24580
imp 24581 89
imp 24578 24582
imp 24583 89
imp 24584 89
imp 24571 24585
imp 24586 89
imp 24587 89
imp 5773 24588
imp 24589 89
imp 24590 89
all 24591
imp 24592 89
imp 21973 6147
imp 24594 89
imp 24595 89
all 24596
imp 24597 89
imp 6153 5821
imp 5814 24599
imp 24600 89
imp 24598 24601
imp 24602 89
imp 24603 89
imp 6131 24604
imp 24605 89
imp 24606 89
imp 21959 24607
imp 24608 89
imp 24609 89
all 24610
imp 24611 89
imp 24612 4692
imp 24593 24613
imp 24569 24614
all 24615
all 24616
all 24617
imp 2381 24618
imp 2552 24619
imp 5639 4637
imp 24621 89
imp 24622 89
imp 415 24623
imp 24624 89
imp 24625 89
all 24626
imp 24627 89
imp 24628 89
all 24629
imp 24630 89
imp 14851 4653
imp 24632 89
imp 24633 89
all 24634
imp 24635 89
imp 4659 6108
imp 5303 24637
imp 24638 89
imp 24636 24639
imp 24640 89
imp 24641 89
imp 4650 24642
imp 24643 89
imp 24644 89
imp 14837 24645
imp 24646 89
imp 24647 89
all 24648
imp 24649 89
imp 6145 3529
imp 24651 89
imp 24652 89
all 24653
imp 24654 89
imp 24655 6111
imp 24656 89
imp 24657 89
imp 4674 24658
imp 24659 89
imp 24660 89
imp 6129 24661
imp 24662 89
imp 24663 89
all 24664
imp 24665 89
imp 24666 4692
imp 24650 24667
imp 24631 24668
all 24669
all 24670
all 24671
imp 3504 24672
imp 2783 24673
all 24674
spec 4702 127 5746
spec 24675 17 24676
spec 24620 51 24677
mp 2325 24678 5746
mp 2326 24679 5746
spec 24558 127 24680
spec 24481 5 24681
spec 24426 1 24682
spec 4737 127 5746
mp 24376 24683 24684
mp 4762 24685 5746
mp 4056 24686 5746
intro 24687
intro 24688
gen 24689
gen 24690
intro 24691
intro 24692
gen 24693
gen 24694
mp 4772 24349 24695
intro 24696
imp 4707 440
all 24698
all 24699
imp 24700 4726
imp 24701 89
imp 24702 89
imp 415 24703
imp 24704 89
imp 24705 89
all 24706
imp 24707 89
imp 24708 89
all 24709
imp 24710 89
spec 56 1 5746
* 127 142
s 24713
+ 24714 1
= 24715 4712
imp 24716 89
all 24717
imp 24718 89
+ 4717 24713
= 17 24720
imp 24721 89
all 24722
imp 24723 89
imp 24724 89
imp 24719 24725
imp 24726 89
imp 24727 89
imp 24700 24728
imp 24729 89
imp 24730 89
imp 415 24731
imp 24732 89
imp 24733 89
all 24734
imp 24735 89
imp 24736 89
all 24737
imp 24738 89
imp 468 24739
spec 2276 1 5746
spec 2275 0 24741
spec 24740 51 24742
spec 2232 1 5746
mp 2232 24743 24744
subst 24711 55 1 24712 24745
gen 24746
mp 4738 24697 24747
intro 24748
= 17 15587
imp 5509 2368
= 4651 0
imp 24752 2368
imp 728 5246
all 24754
all 24755
imp 24756 2606
imp 24757 89
imp 24758 89
imp 415 24759
imp 24760 89
imp 24761 89
all 24762
imp 24763 89
imp 24764 89
all 24765
imp 24766 89
* 283 506
= 64 24768
imp 24769 89
imp 24767 24770
imp 24771 89
imp 24772 89
all 24773
imp 24774 89
imp 24752 89
imp 24776 5539
imp 5533 24777
imp 24778 89
imp 24775 24779
imp 24780 89
imp 24781 89
imp 24753 24782
imp 24783 89
imp 24784 89
imp 24751 24785
imp 24786 89
imp 24787 89
all 24788
imp 24789 89
= 24768 0
imp 24791 1621
* 420 558
= 64 24793
imp 24794 89
imp 21973 24795
imp 24796 89
imp 24797 89
all 24798
imp 24799 89
imp 24791 89
imp 24801 5821
imp 5814 24802
imp 24803 89
imp 24800 24804
imp 24805 89
imp 24806 89
imp 24792 24807
imp 24808 89
imp 24809 89
imp 21959 24810
imp 24811 89
imp 24812 89
all 24813
imp 24814 89
= 1 15581
imp 24815 24816
= 15587 0
imp 3330 24818
imp 4649 24818
= 184 12822
imp 24821 89
all 24822
imp 24823 89
imp 24824 3348
all 24825
all 24826
+ 283 558
s 24828
* 24829 5
s 24830
= 444 24831
imp 24832 89
all 24833
imp 24834 89
* 1 24831
+ 24836 127
= 17 24837
imp 24838 89
all 24839
imp 24840 89
imp 24841 89
imp 24835 24842
imp 24843 89
imp 24844 89
imp 24827 24845
imp 24846 89
imp 24847 89
imp 415 24848
imp 24849 89
imp 24850 89
all 24851
imp 24852 89
imp 24853 89
all 24854
imp 24855 89
imp 24856 4653
imp 24857 89
imp 24858 89
all 24859
imp 24860 89
imp 24861 4662
imp 24862 89
imp 24863 89
imp 24820 24864
imp 24865 89
imp 24866 89
imp 24819 24867
imp 24868 89
= 15581 0
imp 5509 24870
imp 24752 24870
= 184 11979
imp 24873 89
all 24874
imp 24875 89
imp 24876 5246
all 24877
all 24878
+ 420 724
s 24880
* 24881 5
s 24882
= 444 24883
imp 24884 89
all 24885
imp 24886 89
* 1 24883
+ 24888 127
= 17 24889
imp 24890 89
all 24891
imp 24892 89
imp 24893 89
imp 24887 24894
imp 24895 89
imp 24896 89
imp 24879 24897
imp 24898 89
imp 24899 89
imp 415 24900
imp 24901 89
imp 24902 89
all 24903
imp 24904 89
imp 24905 89
all 24906
imp 24907 89
imp 24908 24770
imp 24909 89
imp 24910 89
all 24911
imp 24912 89
imp 24913 24779
imp 24914 89
imp 24915 89
imp 24872 24916
imp 24917 89
imp 24918 89
imp 24871 24919
imp 24920 89
= 24793 0
imp 24922 1621
* 506 724
= 64 24924
imp 24925 89
imp 6145 24926
imp 24927 89
imp 24928 89
all 24929
imp 24930 89
imp 24922 89
imp 24932 6108
imp 5303 24933
imp 24934 89
imp 24931 24935
imp 24936 89
imp 24937 89
imp 24923 24938
imp 24939 89
imp 24940 89
imp 6129 24941
imp 24942 89
imp 24943 89
all 24944
imp 24945 89
= 1 15582
imp 24946 24947
all 24948
imp 24921 24949
= 24924 0
imp 24951 1621
= 64 9804
imp 24953 89
imp 6319 24954
imp 24955 89
imp 24956 89
all 24957
imp 24958 89
imp 24951 89
imp 24960 5366
imp 5360 24961
imp 24962 89
imp 24959 24963
imp 24964 89
imp 24965 89
imp 24952 24966
imp 24967 89
imp 24968 89
imp 6303 24969
imp 24970 89
imp 24971 89
all 24972
imp 24973 89
imp 24974 262
all 24975
imp 24812 24976
all 24977
imp 6145 2316
imp 24979 89
imp 24980 89
all 24981
imp 24982 89
imp 2326 6108
imp 5303 24984
imp 24985 89
imp 24983 24986
imp 24987 89
imp 24988 89
imp 2284 24989
imp 24990 89
imp 24991 89
imp 6129 24992
imp 24993 89
imp 6574 2819
imp 24995 89
imp 24996 89
all 24997
imp 24998 89
imp 2784 6537
imp 6531 25000
imp 25001 89
imp 24999 25002
imp 25003 89
imp 25004 89
imp 2803 25005
imp 25006 89
imp 25007 89
imp 6558 25008
imp 25009 89
imp 25010 89
all 25011
imp 25012 89
imp 25013 262
all 25014
imp 24994 25015
all 25016
all 25017
spec 2858 420 5746
spec 25018 2247 25019
spec 24978 15587 25020
spec 24950 1 25021
= 5575 734
imp 25023 89
all 25024
imp 25025 89
+ 739 420
= 17 25027
imp 25028 89
all 25029
imp 25030 89
imp 25031 89
imp 25026 25032
imp 25033 89
imp 25034 89
imp 2761 25035
imp 25036 89
imp 25037 89
imp 415 25038
imp 25039 89
imp 25040 89
all 25041
imp 25042 89
imp 25043 89
all 25044
imp 25045 89
= 2659 506
imp 25047 89
imp 5650 25048
imp 25049 89
imp 25050 89
all 25051
imp 25052 89
= 5534 17
imp 25054 89
all 25055
imp 25056 89
imp 25057 89
imp 5815 25058
imp 5533 25059
imp 25060 89
imp 25053 25061
imp 25062 89
imp 25063 89
imp 5169 25064
imp 25065 89
imp 25066 89
imp 5636 25067
imp 25068 89
= 17591 0
imp 25070 24870
= 2659 507
imp 25072 89
imp 24908 25073
imp 25074 89
imp 25075 89
all 25076
imp 25077 89
imp 25070 89
imp 25079 25058
imp 5533 25080
imp 25081 89
imp 25078 25082
imp 25083 89
imp 25084 89
imp 25071 25085
imp 25086 89
imp 25087 89
imp 24871 25088
imp 25089 89
imp 4824 25090
imp 25069 25091
imp 5815 25092
imp 5533 25093
imp 6130 2368
= 605 558
imp 25096 89
imp 5856 25097
imp 25098 89
imp 25099 89
all 25100
imp 25101 89
= 5816 127
imp 25103 89
all 25104
imp 25105 89
imp 25106 89
imp 6153 25107
imp 5814 25108
imp 25109 89
imp 25102 25110
imp 25111 89
imp 25112 89
imp 25095 25113
imp 25114 89
imp 25115 89
imp 5842 25116
imp 25117 89
imp 5772 4554
= 17622 0
imp 25120 4554
imp 4563 5789
all 25122
all 25123
imp 25124 4584
imp 25125 89
imp 25126 89
imp 415 25127
imp 25128 89
imp 25129 89
all 25130
imp 25131 89
imp 25132 89
all 25133
imp 25134 89
= 605 559
imp 25136 89
imp 25135 25137
imp 25138 89
imp 25139 89
all 25140
imp 25141 89
imp 25120 89
imp 25143 25107
imp 5814 25144
imp 25145 89
imp 25142 25146
imp 25147 89
imp 25148 89
imp 25121 25149
imp 25150 89
imp 25151 89
imp 25119 25152
imp 25153 89
imp 7276 25154
imp 25118 25155
imp 6153 25156
imp 5814 25157
all 25158
imp 6304 1309
= 605 724
imp 25161 89
imp 6097 25162
imp 25163 89
imp 25164 89
all 25165
imp 25166 89
= 6103 127
imp 25168 89
all 25169
imp 25170 89
imp 25171 89
imp 6327 25172
imp 5303 25173
imp 25174 89
imp 25167 25175
imp 25176 89
imp 25177 89
imp 25160 25178
imp 25179 89
imp 25180 89
imp 6066 25181
imp 25182 89
imp 632 5789
all 25184
all 25185
imp 25186 650
imp 25187 89
imp 25188 89
imp 415 25189
imp 25190 89
imp 25191 89
all 25192
imp 25193 89
imp 25194 89
all 25195
imp 25196 89
= 5732 0
imp 6065 25198
* 1 558
= 25200 0
imp 25201 25198
= 184 12824
imp 25203 89
all 25204
imp 25205 89
imp 25206 6083
all 25207
all 25208
+ 558 283
s 25210
* 25211 5
s 25212
= 444 25213
imp 25214 89
all 25215
imp 25216 89
* 1 25213
+ 25218 127
= 17 25219
imp 25220 89
all 25221
imp 25222 89
imp 25223 89
imp 25217 25224
imp 25225 89
imp 25226 89
imp 25209 25227
imp 25228 89
imp 25229 89
imp 415 25230
imp 25231 89
imp 25232 89
all 25233
imp 25234 89
imp 25235 89
all 25236
imp 25237 89
= 605 2285
imp 25239 89
imp 25238 25240
imp 25241 89
imp 25242 89
all 25243
imp 25244 89
imp 25201 89
imp 25246 25172
imp 5303 25247
imp 25248 89
imp 25245 25249
imp 25250 89
imp 25251 89
imp 25202 25252
imp 25253 89
imp 25254 89
imp 25199 25255
imp 25256 89
imp 25197 25257
imp 25183 25258
imp 6327 25259
imp 5303 25260
all 25261
all 25262
imp 6559 2368
= 605 671
imp 25265 89
imp 5407 25266
imp 25267 89
imp 25268 89
all 25269
imp 25270 89
= 5361 127
imp 25272 89
all 25273
imp 25274 89
imp 25275 89
imp 6582 25276
imp 5360 25277
imp 25278 89
imp 25271 25279
imp 25280 89
imp 25281 89
imp 25264 25282
imp 25283 89
imp 25284 89
imp 5393 25285
imp 25286 89
imp 5319 4554
* 1 724
= 25289 0
imp 25290 4554
imp 4563 5337
all 25292
all 25293
imp 25294 4584
imp 25295 89
imp 25296 89
imp 415 25297
imp 25298 89
imp 25299 89
all 25300
imp 25301 89
imp 25302 89
all 25303
imp 25304 89
= 605 2553
imp 25306 89
imp 25305 25307
imp 25308 89
imp 25309 89
all 25310
imp 25311 89
imp 25290 89
imp 25313 25276
imp 5360 25314
imp 25315 89
imp 25312 25316
imp 25317 89
imp 25318 89
imp 25291 25319
imp 25320 89
imp 25321 89
imp 25288 25322
imp 25323 89
imp 15384 25324
imp 25287 25325
imp 6582 25326
imp 5360 25327
all 25328
all 25329
all 25330
imp 20676 2774
imp 25332 89
imp 25333 89
all 25334
imp 25335 89
= 6532 127
imp 25337 89
all 25338
imp 25339 89
imp 25340 89
imp 2784 25341
imp 6531 25342
imp 25343 89
imp 25336 25344
imp 25345 89
imp 25346 89
imp 2742 25347
imp 25348 89
imp 25349 89
imp 20662 25350
imp 25351 89
imp 6491 4554
imp 4563 6508
all 25354
all 25355
imp 25356 4584
imp 25357 89
imp 25358 89
imp 415 25359
imp 25360 89
imp 25361 89
all 25362
imp 25363 89
imp 25364 89
all 25365
imp 25366 89
imp 25367 4597
imp 25368 89
imp 25369 89
all 25370
imp 25371 89
imp 4603 25341
imp 6531 25373
imp 25374 89
imp 25372 25375
imp 25376 89
imp 25377 89
imp 4558 25378
imp 25379 89
imp 25380 89
imp 25353 25381
imp 25382 89
imp 15416 25383
imp 25352 25384
imp 2784 25385
imp 6531 25386
all 25387
all 25388
all 25389
all 25390
spec 4623 420 5746
spec 25391 283 25392
spec 25331 5 25393
spec 25263 1 25394
spec 25159 142 25395
spec 25094 127 25396
mp 3312 25397 5746
mp 3325 25398 5746
mp 4687 25399 5746
mp 25046 25400 5746
mp 24869 25022 25401
spec 24817 17 25402
mp 24790 25403 5746
mp 24750 5746 25404
intro 25405
gen 25406
mp 4689 5746 25407
intro 25408
dne 25409
intro 25410
intro 25411
intro 25412
gen 25413
gen 25414
gen 25415
intro 25416
intro 25417
gen 25418
gen 25419
gen 25420
mp 4703 24749 25421
intro 25422
= 148 0
imp 3330 25424
= 2203 0
imp 25426 25424
+ 671 558
= 184 25428
imp 25429 89
all 25430
imp 25431 89
imp 25432 3348
all 25433
all 25434
s 2457
* 25436 5
s 25437
= 444 25438
imp 25439 89
all 25440
imp 25441 89
* 1 25438
+ 25443 127
= 17 25444
imp 25445 89
all 25446
imp 25447 89
imp 25448 89
imp 25442 25449
imp 25450 89
imp 25451 89
imp 25435 25452
imp 25453 89
imp 25454 89
imp 415 25455
imp 25456 89
imp 25457 89
all 25458
imp 25459 89
imp 25460 89
all 25461
imp 25462 89
= 4556 17704
imp 25464 89
imp 25463 25465
imp 25466 89
imp 25467 89
all 25468
imp 25469 89
imp 25426 89
= 3370 142
imp 25472 89
all 25473
imp 25474 89
imp 25475 89
imp 25471 25476
imp 3312 25477
imp 25478 89
imp 25470 25479
imp 25480 89
imp 25481 89
imp 25427 25482
imp 25483 89
imp 25484 89
imp 25425 25485
imp 25486 89
= 400 51
imp 25488 89
all 25489
imp 25490 89
spec 196 51 5746
= 5505 5
imp 25493 89
all 25494
imp 25495 89
imp 25496 4900
imp 5533 25497
imp 123 4900
imp 2355 25499
all 25500
spec 140 399 5746
spec 25501 420 25502
spec 25498 51 25503
mp 3312 25504 5746
mp 3330 25505 5746
mp 25491 25492 25506
intro 25507
dne 25508
intro 25509
mp 25425 5746 25510
= 0 2203
= 267 17704
imp 25513 89
all 25514
imp 25515 89
spec 8954 2203 8955
= 267 163
imp 25518 89
all 25519
imp 25520 89
imp 271 25521
imp 1021 25522
spec 627 5 5746
spec 25523 283 25524
imp 3402 271
mp 3312 7293 5746
mp 5167 7279 25527
spec 7278 17 25528
spec 25526 5 25529
mp 19153 25530 5746
mp 620 25525 25531
imp 11862 89
= 2 420
imp 25534 89
all 25535
imp 25536 89
imp 8953 271
imp 112 25538
spec 225 0 5746
spec 25539 283 25540
spec 112 283 5746
mp 25537 25541 25542
refl 0
law 25544
subst 206 0 283 5746 25545
mp 3324 5746 25546
intro 25547
mp 25533 25543 25548
mp 11866 25532 25549
mp 25516 25517 25550
= 1 17704
refl 2203
law 25553
subst 25552 2203 0 5746 25554
mp 25512 25551 25555
intro 25556
mp 25426 25557 5746
intro 25558
dne 25559
intro 25560
mp 25427 5746 25561
= 24715 4570
imp 25563 89
all 25564
imp 25565 89
+ 4575 24713
= 17 25567
imp 25568 89
all 25569
imp 25570 89
imp 25571 89
imp 25566 25572
imp 25573 89
imp 25574 89
imp 4566 25575
imp 25576 89
imp 25577 89
imp 415 25578
imp 25579 89
imp 25580 89
all 25581
imp 25582 89
imp 25583 89
all 25584
imp 25585 89
* 64 127
= 25587 2203
imp 25588 89
imp 25586 25589
imp 25590 89
spec 25468 64 5746
s 3100
+ 25593 1
= 25594 25438
imp 25595 89
all 25596
imp 25597 89
+ 25443 3100
= 17 25599
imp 25600 89
all 25601
imp 25602 89
imp 25603 89
imp 25598 25604
imp 25605 89
imp 25606 89
imp 25435 25607
imp 25608 89
imp 25609 89
imp 415 25610
imp 25611 89
imp 25612 89
all 25613
imp 25614 89
imp 25615 89
all 25616
imp 25617 89
imp 3402 25618
+ 1242 420
= 184 25620
imp 25621 89
all 25622
imp 25623 89
imp 25624 5246
all 25625
all 25626
+ 724 142
s 25628
* 25629 5
s 25630
= 2467 25631
imp 25632 89
all 25633
imp 25634 89
* 1 25631
+ 25636 2465
= 17 25637
imp 25638 89
all 25639
imp 25640 89
imp 25641 89
imp 25635 25642
imp 25643 89
imp 25644 89
imp 25627 25645
imp 25646 89
imp 25647 89
imp 415 25648
imp 25649 89
imp 25650 89
all 25651
imp 25652 89
imp 25653 89
all 25654
imp 25655 89
imp 7276 25656
all 25657
+ 1363 420
= 184 25659
imp 25660 89
all 25661
imp 25662 89
imp 25663 5789
all 25664
all 25665
+ 671 142
s 25667
* 25668 5
s 25669
= 2467 25670
imp 25671 89
all 25672
imp 25673 89
* 1 25670
+ 25675 2465
= 17 25676
imp 25677 89
all 25678
imp 25679 89
imp 25680 89
imp 25674 25681
imp 25682 89
imp 25683 89
imp 25666 25684
imp 25685 89
imp 25686 89
imp 415 25687
imp 25688 89
imp 25689 89
all 25690
imp 25691 89
imp 25692 89
all 25693
imp 25694 89
imp 25197 25695
all 25696
all 25697
imp 4824 25698
imp 2461 6083
all 25700
all 25701
imp 25702 2485
imp 25703 89
imp 25704 89
imp 415 25705
imp 25706 89
imp 25707 89
all 25708
imp 25709 89
imp 25710 89
all 25711
imp 25712 89
imp 15384 25713
all 25714
all 25715
imp 7276 25716
all 25717
spec 2502 420 5746
spec 25718 142 25719
spec 25699 1 25720
mp 2772 25721 5746
spec 25658 17 25722
spec 25619 5 25723
mp 19153 25724 5746
mp 25586 5746 25725
* 19972 142
= 25727 1
* 5 605
* 5 142
* 17 25730
= 25731 70
refl 25729
law 25733
subst 25732 605 283 5746 25734
* 1 5146
= 1 25731
= 25731 1
* 19972 1
* 5 70
= 25739 25740
spec 86 1 5746
spec 85 5 25742
spec 25741 127 25743
* 59 127
* 69 142
= 25746 4556
= 70 2659
spec 66 5 5746
spec 25748 1 25749
refl 25745
law 25751
subst 25747 59 64 25750 25752
= 1 25746
* 163 1
* 127 59
= 25755 25756
all 25757
spec 86 5 5746
spec 25758 1 25759
spec 84 127 25760
subst 25754 25745 25729 25761 25752
subst 25738 25745 25587 25753 25762
subst 25738 25587 25736 25744 25763
subst 25737 25729 25736 25764 25734
subst 25728 25736 25729 25765 25744
subst 25728 25729 2203 25735 25766
mp 25588 25726 25767
intro 25768
mp 25591 25592 25769
intro 25770
mp 25470 5746 25771
= 4556 420
imp 25773 89
imp 4824 25774
imp 25775 89
imp 25776 89
all 25777
imp 25778 89
imp 3325 25476
imp 3312 25780
imp 25781 89
imp 25779 25782
imp 25783 89
imp 25784 89
imp 6067 25785
imp 25786 89
imp 25787 89
imp 4810 25788
imp 25789 89
imp 5509 3324
imp 5168 3324
imp 1246 5246
all 25793
all 25794
imp 25795 5288
imp 25796 89
imp 25797 89
imp 415 25798
imp 25799 89
imp 25800 89
all 25801
imp 25802 89
imp 25803 89
all 25804
imp 25805 89
imp 25806 5805
imp 25807 89
imp 25808 89
all 25809
imp 25810 89
imp 25811 24542
imp 25812 89
imp 25813 89
imp 25792 25814
imp 25815 89
imp 25816 89
imp 25791 25817
imp 25818 89
imp 25819 24541
imp 24609 24600
all 25821
imp 24994 24985
all 25823
all 25824
spec 2699 420 5746
spec 25825 283 25826
spec 25822 142 25827
spec 25820 127 25828
mp 25790 25829 5746
mp 3312 25830 5746
mp 3325 25831 5746
intro 25832
intro 25833
mp 25478 25772 25834
intro 25835
mp 25481 25562 25836
intro 25837
mp 25484 25511 25838
intro 25839
intro 25840
mp 2773 5746 5746
intro 25842
intro 25843
mp 2775 5746 25844
intro 25845
dne 25846
mp 2773 25841 25847
intro 25848
mp 2772 5746 5746
intro 25850
intro 25851
mp 2775 5746 25852
intro 25853
dne 25854
mp 2772 25849 25855
intro 25856
mp 2776 25857 5746
mp 25487 5746 25858
intro 25859
gen 25860
mp 2778 5746 25861
intro 25862
dne 25863
intro 25864
mp 2792 5746 5746
intro 25866
intro 25867
mp 2794 5746 25868
intro 25869
dne 25870
mp 2792 25865 25871
intro 25872
mp 2779 5746 5746
intro 25874
intro 25875
mp 2794 5746 25876
intro 25877
dne 25878
mp 2779 25873 25879
intro 25880
mp 2795 5746 5746
intro 25882
intro 25883
mp 2797 5746 25884
intro 25885
dne 25886
mp 2795 25881 25887
intro 25888
mp 2742 5746 5746
intro 25890
intro 25891
mp 2797 5746 25892
intro 25893
dne 25894
mp 2742 25889 25895
intro 25896
mp 2798 5746 5746
intro 25898
intro 25899
mp 2800 5746 25900
intro 25901
dne 25902
mp 2798 25897 25903
intro 25904
mp 2741 5746 5746
intro 25906
intro 25907
mp 2800 5746 25908
intro 25909
dne 25910
mp 2741 25905 25911
intro 25912
mp 2801 25913 5746
intro 25914
intro 25915
intro 25916
intro 25917
gen 25918
gen 25919
gen 25920
gen 25921
gen 25922
gen 25923
mp 4624 25423 25924
intro 25925
= 17531 127
imp 25927 89
all 25928
imp 25929 89
+ 4405 696
= 184 25931
imp 25932 89
all 25933
imp 25934 89
imp 25935 691
all 25936
all 25937
+ 4414 501
s 25939
* 25940 5
s 25941
= 444 25942
imp 25943 89
all 25944
imp 25945 89
* 1 25942
+ 25947 127
= 17 25948
imp 25949 89
all 25950
imp 25951 89
imp 25952 89
imp 25946 25953
imp 25954 89
imp 25955 89
imp 25938 25956
imp 25957 89
imp 25958 89
imp 415 25959
imp 25960 89
imp 25961 89
all 25962
imp 25963 89
imp 25964 89
all 25965
imp 25966 89
imp 25967 4466
imp 25968 89
imp 25969 89
all 25970
imp 25971 89
imp 25972 4532
all 25973
all 25974
imp 25930 25975
imp 4536 25976
all 25977
+ 4908 0
= 184 25979
imp 25980 89
all 25981
imp 25982 89
imp 25983 691
all 25984
all 25985
+ 4916 0
s 25987
* 25988 5
s 25989
= 444 25990
imp 25991 89
all 25992
imp 25993 89
* 1 25990
+ 25995 127
= 17 25996
imp 25997 89
all 25998
imp 25999 89
imp 26000 89
imp 25994 26001
imp 26002 89
imp 26003 89
imp 25986 26004
imp 26005 89
imp 26006 89
imp 415 26007
imp 26008 89
imp 26009 89
all 26010
imp 26011 89
imp 26012 89
all 26013
imp 26014 89
imp 26015 4322
imp 26016 89
imp 26017 89
all 26018
imp 26019 89
imp 4944 4986
imp 26021 89
imp 26022 89
all 26023
imp 26024 89
imp 26025 119
imp 26020 26026
all 26027
all 26028
imp 620 26029
ind 4536
imp 4506 4846
imp 26032 89
imp 26033 89
all 26034
imp 26035 89
imp 4531 3115
imp 26036 26037
imp 24767 3977
imp 26039 89
imp 26040 89
all 26041
imp 26042 89
imp 26043 21582
imp 26044 89
imp 26045 89
imp 4124 26046
imp 26047 89
imp 26048 89
imp 24751 26049
imp 26050 89
imp 26051 89
all 26052
imp 26053 89
imp 3323 26054
imp 5555 2283
imp 26056 89
imp 26055 26057
imp 26058 89
imp 26059 89
imp 21562 26060
imp 26061 89
imp 26062 89
all 26063
imp 26064 89
imp 21562 21597
imp 26066 89
imp 26067 89
all 26068
imp 26069 89
imp 26070 119
imp 26065 26071
all 26072
imp 21745 4149
imp 26074 89
imp 26075 89
all 26076
imp 26077 89
imp 21745 4176
imp 26079 89
imp 26080 89
all 26081
imp 26082 89
imp 26083 119
imp 26078 26084
all 26085
all 26086
spec 4186 896 5746
spec 26087 127 26088
spec 26073 5 26089
spec 26038 1 26090
imp 1202 4846
imp 26092 89
imp 26093 89
all 26094
imp 26095 89
+ 896 0
+ 3100 0
= 26098 1
= 1 3100
spec 19397 17 19398
refl 896
law 26102
subst 26100 896 3228 26101 26103
+ 3228 0
add0 3228
law 26106
= 26098 17630
refl 26097
law 26109
subst 26108 896 3228 26101 26110
subst 26099 26105 3228 26107 26111
subst 26099 3228 896 26104 26112
subst 26096 26097 896 26113 5746
mp 4949 26091 26114
mp 26025 26115 5746
intro 26116
intro 26117
gen 26118
gen 26119
intro 26120
mp 26030 26031 26121
+ 21527 724
= 184 26123
imp 26124 89
all 26125
imp 26126 89
imp 26127 691
all 26128
all 26129
+ 4908 506
s 26131
* 26132 5
s 26133
= 444 26134
imp 26135 89
all 26136
imp 26137 89
* 1 26134
+ 26139 127
= 17 26140
imp 26141 89
all 26142
imp 26143 89
imp 26144 89
imp 26138 26145
imp 26146 89
imp 26147 89
imp 26130 26148
imp 26149 89
imp 26150 89
imp 415 26151
imp 26152 89
imp 26153 89
all 26154
imp 26155 89
imp 26156 89
all 26157
imp 26158 89
imp 26159 21597
imp 26160 89
imp 26161 89
all 26162
imp 26163 89
imp 26164 89
all 26165
+ 21710 671
= 184 26167
imp 26168 89
all 26169
imp 26170 89
imp 26171 691
all 26172
all 26173
s 4406
* 26175 5
s 26176
= 444 26177
imp 26178 89
all 26179
imp 26180 89
* 1 26177
+ 26182 127
= 17 26183
imp 26184 89
all 26185
imp 26186 89
imp 26187 89
imp 26181 26188
imp 26189 89
imp 26190 89
imp 26174 26191
imp 26192 89
imp 26193 89
imp 415 26194
imp 26195 89
imp 26196 89
all 26197
imp 26198 89
imp 26199 89
all 26200
imp 26201 89
imp 26202 4003
imp 26203 89
imp 26204 89
all 26205
imp 26206 89
imp 26207 89
all 26208
imp 26209 89
spec 4020 3101 5746
spec 26210 142 26211
+ 4916 284
= 26213 0
imp 26214 1621
= 64 25939
imp 26216 89
imp 5524 26217
imp 26218 89
imp 26219 89
all 26220
imp 26221 89
imp 26214 89
imp 26223 5539
imp 5533 26224
imp 26225 89
imp 26222 26226
imp 26227 89
imp 26228 89
imp 26215 26229
imp 26230 89
imp 26231 89
imp 5510 26232
imp 26233 89
imp 26234 89
all 26235
imp 26236 89
imp 3323 26237
imp 26238 5557
imp 26239 89
imp 26240 89
all 26241
= 25939 0
imp 26243 1621
+ 4908 732
= 64 26245
imp 26246 89
imp 604 26247
imp 26248 89
imp 26249 89
all 26250
imp 26251 89
imp 26243 89
imp 26253 2386
imp 2380 26254
imp 26255 89
imp 26252 26256
imp 26257 89
imp 26258 89
imp 26244 26259
imp 26260 89
imp 26261 89
imp 2367 26262
imp 26263 89
imp 26264 89
all 26265
imp 26266 89
imp 2362 26267
imp 26268 2404
imp 26269 89
imp 26270 89
all 26271
imp 26272 89
+ 3426 304
spec 2410 26274 5746
spec 26273 283 26275
= 127 17
= 13 127
imp 26202 21704
imp 26279 89
imp 26280 89
all 26281
imp 26282 89
+ 21751 1242
= 184 26284
imp 26285 89
all 26286
imp 26287 89
imp 26288 691
all 26289
all 26290
s 26123
* 26292 5
s 26293
= 444 26294
imp 26295 89
all 26296
imp 26297 89
* 1 26294
+ 26299 127
= 17 26300
imp 26301 89
all 26302
imp 26303 89
imp 26304 89
imp 26298 26305
imp 26306 89
imp 26307 89
imp 26291 26308
imp 26309 89
imp 26310 89
imp 415 26311
imp 26312 89
imp 26313 89
all 26314
imp 26315 89
imp 26316 89
all 26317
imp 26318 89
imp 26319 14789
imp 26320 89
imp 26321 89
all 26322
imp 26323 89
imp 21786 14873
imp 26325 89
imp 26326 89
all 26327
imp 26328 89
imp 26329 3115
imp 26324 26330
+ 21837 1363
= 184 26332
imp 26333 89
all 26334
imp 26335 89
imp 26336 691
all 26337
all 26338
s 26167
* 26340 5
s 26341
= 444 26342
imp 26343 89
all 26344
imp 26345 89
* 1 26342
+ 26347 127
= 17 26348
imp 26349 89
all 26350
imp 26351 89
imp 26352 89
imp 26346 26353
imp 26354 89
imp 26355 89
imp 26339 26356
imp 26357 89
imp 26358 89
imp 415 26359
imp 26360 89
imp 26361 89
all 26362
imp 26363 89
imp 26364 89
all 26365
imp 26366 89
imp 26367 5429
imp 26368 89
imp 26369 89
all 26370
imp 26371 89
imp 23079 119
imp 26372 26373
all 26374
= 695 506
imp 26376 89
all 26377
imp 26378 89
= 695 284
imp 26380 89
all 26381
imp 26382 89
= 5575 501
imp 26384 89
all 26385
imp 26386 89
imp 8374 8374
imp 26387 26388
= 1304 17
imp 26390 89
all 26391
imp 26392 89
imp 123 15101
imp 26393 26394
all 26395
spec 140 281 5746
spec 26396 281 26397
spec 26389 420 26398
spec 107 281 5746
mp 26383 26399 26400
= 1804 506
imp 26402 89
all 26403
imp 26404 89
= 695 1803
imp 26406 89
all 26407
imp 26408 89
= 5575 9818
imp 26410 89
all 26411
imp 26412 89
= 9819 5
imp 26414 89
all 26415
imp 26416 89
imp 26417 8374
imp 26413 26418
spec 26396 526 26397
spec 26419 420 26420
spec 117 281 5746
mp 26409 26421 26422
mp 26405 26423 5746
mp 26379 26401 26424
mp 26379 5746 26425
spec 26375 5 26426
spec 26331 17 26427
mp 26283 26428 5746
mp 21750 26429 5746
subst 262 5 17 26430 7810
imp 21973 26247
imp 26432 89
imp 26433 89
all 26434
imp 26435 89
imp 26253 5821
imp 5814 26437
imp 26438 89
imp 26436 26439
imp 26440 89
imp 26441 89
imp 26244 26442
imp 26443 89
imp 26444 89
imp 21959 26445
imp 26446 89
imp 26447 89
all 26448
imp 26449 89
imp 5767 26450
imp 26451 21995
imp 26452 89
imp 26453 206
= 267 284
imp 26455 89
all 26456
imp 26457 89
+ 4908 17
= 26459 0
imp 26460 1621
+ 4405 127
= 64 26462
imp 26463 89
imp 6145 26464
imp 26465 89
imp 26466 89
all 26467
imp 26468 89
imp 26460 89
imp 26470 6108
imp 5303 26471
imp 26472 89
imp 26469 26473
imp 26474 89
imp 26475 89
imp 26461 26476
imp 26477 89
imp 26478 89
imp 6129 26479
imp 26480 89
imp 26481 89
all 26482
imp 26483 89
imp 6060 26484
imp 26485 6170
imp 26486 89
imp 26487 206
all 26488
imp 5173 26489
imp 271 26490
* 671 127
+ 26492 17
= 26493 0
imp 26494 1621
* 1242 142
+ 26496 127
= 64 26497
imp 26498 89
imp 6319 26499
imp 26500 89
imp 26501 89
all 26502
imp 26503 89
imp 26494 89
imp 26505 5366
imp 5360 26506
imp 26507 89
imp 26504 26508
imp 26509 89
imp 26510 89
imp 26495 26511
imp 26512 89
imp 26513 89
imp 6303 26514
imp 26515 89
imp 26516 89
all 26517
imp 26518 89
imp 5314 26519
imp 26520 6344
imp 26521 89
imp 26522 206
all 26523
imp 18353 26524
imp 271 26525
all 26526
spec 4403 420 5746
spec 26527 283 26528
spec 26491 281 26529
spec 476 142 5746
mp 26458 26530 26531
mp 26405 26532 5746
spec 26454 1 26533
mp 26240 26534 5746
subst 4901 1 0 26535 7228
subst 19786 0 1 26536 18568
subst 26278 17 5 26431 26537
+ 4916 283
s 26539
= 26540 0
imp 26541 1621
= 64 4416
imp 26543 89
imp 5524 26544
imp 26545 89
imp 26546 89
all 26547
imp 26548 89
imp 26541 89
imp 26550 5539
imp 5533 26551
imp 26552 89
imp 26549 26553
imp 26554 89
imp 26555 89
imp 26542 26556
imp 26557 89
imp 26558 89
imp 5510 26559
imp 26560 89
imp 26561 89
all 26562
imp 26563 89
imp 3323 26564
imp 26565 5557
imp 26566 89
= 184 26340
imp 26568 89
all 26569
imp 26570 89
imp 26571 691
all 26572
all 26573
s 26175
* 26575 5
s 26576
= 444 26577
imp 26578 89
all 26579
imp 26580 89
* 1 26577
+ 26582 127
= 17 26583
imp 26584 89
all 26585
imp 26586 89
imp 26587 89
imp 26581 26588
imp 26589 89
imp 26590 89
imp 26574 26591
imp 26592 89
imp 26593 89
imp 415 26594
imp 26595 89
imp 26596 89
all 26597
imp 26598 89
imp 26599 89
all 26600
imp 26601 89
imp 26602 20816
imp 26603 89
imp 26604 89
all 26605
imp 26606 89
s 26284
= 184 26608
imp 26609 89
all 26610
imp 26611 89
imp 26612 691
all 26613
all 26614
s 26292
* 26616 5
s 26617
= 444 26618
imp 26619 89
all 26620
imp 26621 89
* 1 26618
+ 26623 127
= 17 26624
imp 26625 89
all 26626
imp 26627 89
imp 26628 89
imp 26622 26629
imp 26630 89
imp 26631 89
imp 26615 26632
imp 26633 89
imp 26634 89
imp 415 26635
imp 26636 89
imp 26637 89
all 26638
imp 26639 89
imp 26640 89
all 26641
imp 26642 89
imp 26643 20895
imp 26644 89
imp 26645 89
all 26646
imp 26647 89
= 4416 0
imp 26649 1621
= 64 26132
imp 26651 89
imp 21973 26652
imp 26653 89
imp 26654 89
all 26655
imp 26656 89
imp 26649 89
imp 26658 5821
imp 5814 26659
imp 26660 89
imp 26657 26661
imp 26662 89
imp 26663 89
imp 26650 26664
imp 26665 89
imp 26666 89
imp 21959 26667
imp 26668 89
imp 26669 89
all 26670
imp 26671 89
imp 5767 26672
imp 26673 21995
imp 26674 89
imp 26675 21998
imp 26648 26676
imp 26324 26677
imp 26367 15346
imp 26679 89
imp 26680 89
all 26681
imp 26682 89
s 26332
= 184 26684
imp 26685 89
all 26686
imp 26687 89
imp 26688 691
all 26689
all 26690
s 26340
* 26692 5
s 26693
= 444 26694
imp 26695 89
all 26696
imp 26697 89
* 1 26694
+ 26699 127
= 17 26700
imp 26701 89
all 26702
imp 26703 89
imp 26704 89
imp 26698 26705
imp 26706 89
imp 26707 89
imp 26691 26708
imp 26709 89
imp 26710 89
imp 415 26711
imp 26712 89
imp 26713 89
all 26714
imp 26715 89
imp 26716 89
all 26717
imp 26718 89
imp 26719 5429
imp 26720 89
imp 26721 89
all 26722
imp 26723 89
= 26132 0
imp 26725 1621
= 64 26175
imp 26727 89
imp 6145 26728
imp 26729 89
imp 26730 89
all 26731
imp 26732 89
imp 26725 89
imp 26734 6108
imp 5303 26735
imp 26736 89
imp 26733 26737
imp 26738 89
imp 26739 89
imp 26726 26740
imp 26741 89
imp 26742 89
imp 6129 26743
imp 26744 89
imp 26745 89
all 26746
imp 26747 89
imp 6060 26748
imp 26749 6170
imp 26750 89
imp 26751 22063
imp 26724 26752
imp 26683 26753
all 26754
+ 22652 1326
= 184 26756
imp 26757 89
all 26758
imp 26759 89
imp 26760 691
all 26761
all 26762
* 26608 5
s 26764
= 444 26765
imp 26766 89
all 26767
imp 26768 89
* 1 26765
+ 26770 127
= 17 26771
imp 26772 89
all 26773
imp 26774 89
imp 26775 89
imp 26769 26776
imp 26777 89
imp 26778 89
imp 26763 26779
imp 26780 89
imp 26781 89
imp 415 26782
imp 26783 89
imp 26784 89
all 26785
imp 26786 89
imp 26787 89
all 26788
imp 26789 89
imp 26790 22104
imp 26791 89
imp 26792 89
all 26793
imp 26794 89
s 26756
= 184 26796
imp 26797 89
all 26798
imp 26799 89
imp 26800 691
all 26801
all 26802
s 26608
* 26804 5
s 26805
= 444 26806
imp 26807 89
all 26808
imp 26809 89
* 1 26806
+ 26811 127
= 17 26812
imp 26813 89
all 26814
imp 26815 89
imp 26816 89
imp 26810 26817
imp 26818 89
imp 26819 89
imp 26803 26820
imp 26821 89
imp 26822 89
imp 415 26823
imp 26824 89
imp 26825 89
all 26826
imp 26827 89
imp 26828 89
all 26829
imp 26830 89
imp 26831 20701
imp 26832 89
imp 26833 89
all 26834
imp 26835 89
= 26175 0
imp 26837 1621
= 64 26292
imp 26839 89
imp 6319 26840
imp 26841 89
imp 26842 89
all 26843
imp 26844 89
imp 26837 89
imp 26846 5366
imp 5360 26847
imp 26848 89
imp 26845 26849
imp 26850 89
imp 26851 89
imp 26838 26852
imp 26853 89
imp 26854 89
imp 6303 26855
imp 26856 89
imp 26857 89
all 26858
imp 26859 89
imp 5314 26860
imp 26861 6344
imp 26862 89
imp 26863 4355
imp 26836 26864
imp 26795 26865
all 26866
all 26867
+ 23135 1355
= 184 26869
imp 26870 89
all 26871
imp 26872 89
imp 26873 691
all 26874
all 26875
* 26684 5
s 26877
= 444 26878
imp 26879 89
all 26880
imp 26881 89
* 1 26878
+ 26883 127
= 17 26884
imp 26885 89
all 26886
imp 26887 89
imp 26888 89
imp 26882 26889
imp 26890 89
imp 26891 89
imp 26876 26892
imp 26893 89
imp 26894 89
imp 415 26895
imp 26896 89
imp 26897 89
all 26898
imp 26899 89
imp 26900 89
all 26901
imp 26902 89
imp 26903 4260
imp 26904 89
imp 26905 89
all 26906
imp 26907 89
s 26869
= 184 26909
imp 26910 89
all 26911
imp 26912 89
imp 26913 691
all 26914
all 26915
s 26684
* 26917 5
s 26918
= 444 26919
imp 26920 89
all 26921
imp 26922 89
* 1 26919
+ 26924 127
= 17 26925
imp 26926 89
all 26927
imp 26928 89
imp 26929 89
imp 26923 26930
imp 26931 89
imp 26932 89
imp 26916 26933
imp 26934 89
imp 26935 89
imp 415 26936
imp 26937 89
imp 26938 89
all 26939
imp 26940 89
imp 26941 89
all 26942
imp 26943 89
imp 26944 4322
imp 26945 89
imp 26946 89
all 26947
imp 26948 89
= 26292 0
imp 26950 1621
= 64 26340
imp 26952 89
imp 2582 26953
imp 26954 89
imp 26955 89
all 26956
imp 26957 89
imp 26950 89
imp 26959 2590
imp 2552 26960
imp 26961 89
imp 26958 26962
imp 26963 89
imp 26964 89
imp 26951 26965
imp 26966 89
imp 26967 89
imp 3712 26968
imp 26969 89
imp 26970 89
all 26971
imp 26972 89
imp 3750 26973
imp 26974 3754
imp 26975 89
imp 26976 4355
imp 26949 26977
imp 26908 26978
all 26979
all 26980
all 26981
+ 3467 142
spec 4362 26983 5746
spec 26982 420 26984
spec 26868 5 26985
spec 26755 127 26986
spec 26678 1 26987
mp 26283 26988 5746
+ 3467 281
s 26983
= 26213 1
* 283 420
+ 142 26993
+ 51 26994
= 1 26540
= 26540 1
+ 26994 51
* 420 506
+ 283 26999
+ 27000 51
= 27001 1
+ 51 26993
+ 142 27003
spec 18091 26993 18092
+ 26993 51
+ 142 27006
+ 26999 51
+ 283 27008
= 27009 2638
+ 26999 1
+ 1 26999
= 27011 27012
spec 15 26993 5746
spec 27013 51 27014
refl 27007
law 27016
subst 27010 27006 27003 27015 27017
+ 27000 1
+ 283 27011
= 27019 27020
+ 15024 1
= 27022 16008
all 27023
spec 23 142 5746
spec 27024 26993 27025
spec 27021 51 27026
subst 27002 27007 27004 27018 27027
subst 27002 27004 26995 27005 27028
s 26994
= 1 27001
+ 26994 0
s 27032
+ 27000 0
s 27034
= 27035 208
add0 26994
law 27037
refl 27033
law 27039
subst 27036 27032 26994 27038 27040
addS 26994 0
law 27042
subst 27002 27033 27030 27041 27043
refl 26998
law 27045
subst 27031 26998 27030 27044 27046
= 26540 208
= 26539 1
+ 26993 142
spec 27013 142 27014
= 26539 15283
spec 17663 283 17664
refl 26983
law 27054
subst 27052 3467 26993 27053 27055
subst 27049 27050 26994 27051 27056
refl 26991
law 27058
subst 27048 26983 26994 27057 27059
subst 26997 27030 26998 27047 27060
subst 26997 26998 26995 27029 27061
subst 26996 26991 26995 27062 27059
+ 26993 18071
+ 26999 18074
= 27065 1
+ 51 27050
+ 26999 283
+ 51 27068
= 27069 267
refl 27067
law 27071
subst 27070 27050 26994 27051 27072
+ 26999 267
+ 51 27011
= 27074 27075
* 506 558
+ 27077 8
+ 27077 1
+ 5 27079
= 27078 27080
all 27081
spec 34 26993 5746
spec 27082 51 27083
spec 27076 142 27084
subst 27066 27067 26995 27073 27085
+ 26993 281
+ 26999 284
= 27088 27011
refl 27087
law 27090
subst 27089 281 18071 18147 27091
+ 1 284
= 26213 27093
refl 26990
law 27095
subst 27094 3467 26993 27053 27096
subst 26992 27087 27064 27092 27097
subst 26992 27064 26995 27086 27098
subst 26992 26995 26991 27063 27099
subst 21231 26990 26991 27100 5746
mp 26607 26989 27101
subst 20464 26990 26991 27100 5746
mp 26567 27102 27103
subst 10575 8 17 26538 27104
mp 26277 5746 27105
intro 27106
gen 27107
mp 26242 26276 27108
intro 27109
dne 27110
mp 37 5746 27111
intro 27112
gen 27113
mp 26166 26212 27114
intro 27115
dne 27116
intro 27117
intro 27118
gen 27119
gen 27120
intro 27121
intro 27122
gen 27123
mp 25978 26122 27124
gen 27125
gen 27126
mp 4539 25926 27127
intro 27128
= 842 986
imp 27130 89
all 27131
imp 27132 89
imp 27133 89
= 59 3101
imp 27135 89
all 27136
imp 27137 89
imp 27138 89
= 4372 0
imp 27140 1621
= 64 26983
imp 27142 89
imp 604 27143
imp 27144 89
imp 27145 89
all 27146
imp 27147 89
imp 27140 89
imp 27149 2386
imp 2380 27150
imp 27151 89
imp 27148 27152
imp 27153 89
imp 27154 89
imp 27141 27155
imp 27156 89
imp 27157 89
imp 2367 27158
imp 27159 89
imp 27160 89
all 27161
imp 27162 89
imp 2362 27163
imp 27164 2404
imp 27165 89
imp 27166 206
all 27167
imp 27139 27168
spec 4368 2875 5746
spec 27169 17 27170
spec 196 1 5746
imp 1087 201
imp 3157 27173
imp 123 19612
imp 1891 27175
all 27176
spec 140 208 5746
spec 27177 17 27178
spec 27174 1 27179
mp 966 27180 5746
imp 207 1087
imp 2331 27182
spec 3669 17 5746
spec 27183 1 27184
= 842 896
imp 27186 89
all 27187
imp 27188 89
= 2327 3100
imp 27190 89
all 27191
imp 27192 89
+ 3100 5
= 2327 27194
imp 27195 89
all 27196
imp 27197 89
imp 27198 2331
imp 27193 27199
= 2585 18
imp 27201 89
all 27202
imp 27203 89
imp 27204 2589
imp 2670 27205
all 27206
spec 2955 17 5746
spec 27207 69 27208
spec 27200 1 27209
= 69 69
spec 27187 5 5746
refl 69
law 27213
mp 27211 27212 27214
intro 27215
mp 27189 27210 27216
mp 27133 27217 5746
mp 2385 27185 27218
spec 8954 1 8955
mp 271 27220 5746
subst 4901 1 0 5746 7228
mp 8952 27221 27222
intro 27223
mp 207 27219 27224
mp 136 27181 27225
mp 195 27172 27226
intro 27227
mp 27134 27171 27228
intro 27229
intro 27230
gen 27231
gen 27232
gen 27233
mp 4404 27129 27234
intro 27235
mp 2403 5746 5746
intro 27237
intro 27238
mp 2405 5746 27239
intro 27240
dne 27241
mp 2402 27242 5746
mp 206 5746 27243
intro 27244
imp 4100 206
= 70 127
imp 27247 89
all 27248
imp 27249 89
imp 27250 89
imp 3731 206
all 27252
imp 2386 27253
spec 3922 5 5746
spec 27254 17 27255
mp 27251 27256 5746
spec 27246 1 27257
mp 2401 5746 5746
intro 27259
intro 27260
mp 2405 5746 27261
intro 27262
dne 27263
mp 2362 27264 5746
mp 2400 27258 27265
mp 206 5746 27266
intro 27267
mp 2402 27245 27268
intro 27269
dne 27270
intro 27271
gen 27272
intro 27273
gen 27274
gen 27275
mp 4369 27236 27276
intro 27277
= 17 150
imp 21919 4846
imp 27280 89
imp 27281 89
all 27282
= 127 148
= 1 1240
spec 15284 17 15285
refl 148
law 27287
subst 27285 148 20520 27286 27288
imp 3330 3324
imp 2283 3324
imp 7261 2316
imp 27292 89
imp 27293 89
all 27294
imp 27295 89
imp 2326 3412
imp 3312 27297
imp 27298 89
imp 27296 27299
imp 27300 89
imp 27301 89
imp 27291 27302
imp 27303 89
imp 27304 89
imp 27290 27305
imp 27306 89
imp 27307 89
all 27308
imp 27309 89
imp 3603 27310
imp 3605 1309
imp 27312 89
imp 27311 27313
imp 27314 89
imp 21646 2368
imp 3362 21649
imp 27317 89
imp 27318 89
all 27319
imp 27320 89
imp 21655 3412
imp 3312 27322
imp 27323 89
imp 27321 27324
imp 27325 89
imp 27326 89
imp 27316 27327
imp 27328 89
imp 27329 89
imp 3331 27330
imp 27331 89
imp 27332 89
all 27333
imp 27334 89
imp 3603 27335
imp 27336 3607
imp 27337 89
* 732 17
= 27339 0
imp 27340 1309
* 696 127
= 64 27342
imp 27343 89
imp 4824 27344
imp 27345 89
imp 27346 89
all 27347
imp 27348 89
imp 27340 89
imp 27350 3412
imp 3312 27351
imp 27352 89
imp 27349 27353
imp 27354 89
imp 27355 89
imp 27341 27356
imp 27357 89
imp 27358 89
imp 4810 27359
imp 27360 89
imp 27361 89
all 27362
imp 27363 89
imp 3603 27364
imp 27365 4843
imp 27366 89
= 27342 0
imp 27368 3324
* 1250 142
= 64 27370
imp 27371 89
imp 25806 27372
imp 27373 89
imp 27374 89
all 27375
imp 27376 89
imp 27368 89
imp 27378 5539
imp 5533 27379
imp 27380 89
imp 27377 27381
imp 27382 89
imp 27383 89
imp 27369 27384
imp 27385 89
imp 27386 89
imp 25791 27387
imp 27388 89
imp 27389 89
all 27390
imp 27391 89
imp 3323 27392
imp 5555 1309
imp 27394 89
imp 27393 27395
imp 27396 89
imp 5509 1309
imp 22036 1309
imp 675 5246
all 27400
all 27401
imp 27402 4200
imp 27403 89
imp 27404 89
imp 415 27405
imp 27406 89
imp 27407 89
all 27408
imp 27409 89
imp 27410 89
all 27411
imp 27412 89
imp 27413 22039
imp 27414 89
imp 27415 89
all 27416
imp 27417 89
imp 22045 5539
imp 5533 27419
imp 27420 89
imp 27418 27421
imp 27422 89
imp 27423 89
imp 27399 27424
imp 27425 89
imp 27426 89
imp 27398 27427
imp 27428 89
imp 27429 89
all 27430
imp 27431 89
imp 3323 27432
imp 5555 2368
imp 27434 89
imp 27433 27435
imp 27436 89
imp 5524 2371
imp 27438 89
imp 27439 89
all 27440
imp 27441 89
imp 27442 5658
imp 27443 89
imp 27444 89
imp 2369 27445
imp 27446 89
imp 27447 89
imp 5510 27448
imp 27449 89
imp 27450 89
all 27451
imp 27452 89
imp 3323 27453
imp 27454 5557
imp 27455 89
imp 27456 13182
imp 27437 27457
imp 27397 27458
= 27370 0
imp 27460 5168
* 1671 283
= 64 27462
imp 27463 89
imp 22415 27464
imp 27465 89
imp 27466 89
all 27467
imp 27468 89
imp 27460 89
imp 27470 5821
imp 5814 27471
imp 27472 89
imp 27469 27473
imp 27474 89
imp 27475 89
imp 27461 27476
imp 27477 89
imp 27478 89
imp 22401 27479
imp 27480 89
imp 27481 89
all 27482
imp 27483 89
imp 5767 27484
imp 27485 22434
imp 27486 89
imp 22139 2283
imp 5803 22142
imp 27489 89
imp 27490 89
all 27491
imp 27492 89
imp 22148 5821
imp 5814 27494
imp 27495 89
imp 27493 27496
imp 27497 89
imp 27498 89
imp 27488 27499
imp 27500 89
imp 27501 89
imp 5773 27502
imp 27503 89
imp 27504 89
all 27505
imp 27506 89
imp 5767 27507
imp 27508 5839
imp 27509 89
imp 21973 2819
imp 27511 89
imp 27512 89
all 27513
imp 27514 89
imp 27515 5864
imp 27516 89
imp 27517 89
imp 2803 27518
imp 27519 89
imp 27520 89
imp 21959 27521
imp 27522 89
imp 27523 89
all 27524
imp 27525 89
imp 5767 27526
imp 27527 21995
imp 27528 89
imp 27529 11684
imp 27510 27530
imp 27487 27531
all 27532
= 27462 0
imp 27534 2368
* 1636 420
= 64 27536
imp 27537 89
imp 14809 27538
imp 27539 89
imp 27540 89
all 27541
imp 27542 89
imp 27534 89
imp 27544 6108
imp 5303 27545
imp 27546 89
imp 27543 27547
imp 27548 89
imp 27549 89
imp 27535 27550
imp 27551 89
imp 27552 89
imp 14795 27553
imp 27554 89
imp 27555 89
all 27556
imp 27557 89
imp 6060 27558
imp 27559 14828
imp 27560 89
imp 22205 2283
imp 14851 22208
imp 27563 89
imp 27564 89
all 27565
imp 27566 89
imp 22214 6108
imp 5303 27568
imp 27569 89
imp 27567 27570
imp 27571 89
imp 27572 89
imp 27562 27573
imp 27574 89
imp 27575 89
imp 14837 27576
imp 27577 89
imp 27578 89
all 27579
imp 27580 89
imp 6060 27581
imp 27582 14870
imp 27583 89
imp 6060 24666
imp 27585 6170
imp 27586 89
imp 27587 3580
imp 27584 27588
imp 27561 27589
all 27590
all 27591
* 1636 142
= 27593 0
imp 27594 2368
* 1364 283
= 64 27596
imp 27597 89
imp 5407 27598
imp 27599 89
imp 27600 89
all 27601
imp 27602 89
imp 27594 89
imp 27604 5366
imp 5360 27605
imp 27606 89
imp 27603 27607
imp 27608 89
imp 27609 89
imp 27595 27610
imp 27611 89
imp 27612 89
imp 5393 27613
imp 27614 89
imp 27615 89
all 27616
imp 27617 89
imp 5314 27618
imp 27619 5426
imp 27620 89
= 1636 0
imp 27622 2283
= 64 1364
imp 27624 89
imp 5449 27625
imp 27626 89
imp 27627 89
all 27628
imp 27629 89
imp 27622 89
imp 27631 5366
imp 5360 27632
imp 27633 89
imp 27630 27634
imp 27635 89
imp 27636 89
imp 27623 27637
imp 27638 89
imp 27639 89
imp 5435 27640
imp 27641 89
imp 27642 89
all 27643
imp 27644 89
imp 5314 27645
imp 27646 5468
imp 27647 89
imp 6319 2819
imp 27649 89
imp 27650 89
all 27651
imp 27652 89
imp 2784 5366
imp 5360 27654
imp 27655 89
imp 27653 27656
imp 27657 89
imp 27658 89
imp 2803 27659
imp 27660 89
imp 27661 89
imp 6303 27662
imp 27663 89
imp 27664 89
all 27665
imp 27666 89
imp 5314 27667
imp 27668 6344
imp 27669 89
imp 27670 3580
imp 27648 27671
imp 27621 27672
all 27673
all 27674
all 27675
imp 207 27676
imp 21655 27677
imp 20676 3507
imp 27679 89
imp 27680 89
all 27681
imp 27682 89
imp 3475 6537
imp 6531 27684
imp 27685 89
imp 27683 27686
imp 27687 89
imp 27688 89
imp 3505 27689
imp 27690 89
imp 27691 89
imp 20662 27692
imp 27693 89
imp 27694 89
all 27695
imp 27696 89
imp 6486 27697
imp 27698 20698
imp 27699 89
imp 6522 3529
imp 27701 89
imp 27702 89
all 27703
imp 27704 89
imp 3325 6537
imp 6531 27706
imp 27707 89
imp 27705 27708
imp 27709 89
imp 27710 89
imp 3527 27711
imp 27712 89
imp 27713 89
imp 6492 27714
imp 27715 89
imp 27716 89
all 27717
imp 27718 89
imp 6486 27719
imp 27720 6555
imp 27721 89
imp 6486 25013
imp 27723 6599
imp 27724 89
imp 27725 3580
imp 27722 27726
imp 27700 27727
all 27728
all 27729
all 27730
imp 207 27731
imp 3504 27732
all 27733
spec 3629 283 5746
spec 27734 501 27735
spec 27678 5 27736
mp 21626 27737 23504
= 0 5
spec 8954 5 8955
imp 15700 271
spec 1886 420 5746
spec 27741 5 27742
mp 1980 27743 5746
mp 620 27740 27744
subst 262 5 0 5746 7810
mp 27739 27745 27746
intro 27747
mp 3504 27738 27748
spec 27592 127 27749
spec 27533 17 27750
spec 27459 142 27751
imp 25806 3977
imp 27753 89
imp 27754 89
all 27755
imp 27756 89
imp 27757 21582
imp 27758 89
imp 27759 89
imp 11917 27760
imp 27761 89
imp 27762 89
imp 25791 27763
imp 27764 89
imp 27765 89
all 27766
imp 27767 89
imp 3323 27768
imp 27769 27395
imp 27770 89
s 27370
+ 27772 1
= 27773 2083
imp 27774 89
all 27775
imp 27776 89
+ 2088 27370
= 17 27778
imp 27779 89
all 27780
imp 27781 89
imp 27782 89
imp 27777 27783
imp 27784 89
imp 27785 89
imp 2080 27786
imp 27787 89
imp 27788 89
imp 415 27789
imp 27790 89
imp 27791 89
all 27792
imp 27793 89
imp 27794 89
all 27795
imp 27796 89
imp 21953 119
imp 1774 27798
imp 22030 119
imp 9885 27800
all 27801
spec 1601 501 5746
spec 27802 1 27803
spec 27799 767 27804
mp 21919 27805 5746
* 1671 127
s 27807
+ 27808 1
= 27809 1749
imp 27810 89
all 27811
imp 27812 89
+ 1754 27807
= 17 27814
imp 27815 89
all 27816
imp 27817 89
imp 27818 89
imp 27813 27819
imp 27820 89
imp 27821 89
imp 1746 27822
imp 27823 89
imp 27824 89
imp 415 27825
imp 27826 89
imp 27827 89
all 27828
imp 27829 89
imp 27830 89
all 27831
imp 27832 89
imp 15700 27833
spec 1234 420 5746
spec 27834 5 27835
mp 1980 27836 5746
mp 27797 27806 27837
subst 27771 1 767 27838 5746
mp 27367 27752 27839
mp 27338 27840 5746
mp 27315 27841 5746
subst 10575 20520 148 27289 27842
intro 27843
mp 4845 5746 5746
intro 27845
intro 27846
mp 27280 5746 27847
intro 27848
dne 27849
mp 4845 27844 27850
intro 27851
mp 21919 5746 5746
intro 27853
intro 27854
mp 27280 5746 27855
intro 27856
dne 27857
mp 21919 27852 27858
intro 27859
mp 27281 27860 5746
mp 27284 5746 27861
intro 27862
gen 27863
mp 27283 5746 27864
intro 27865
dne 27866
intro 27867
mp 4259 5746 5746
intro 27869
intro 27870
mp 4261 5746 27871
intro 27872
dne 27873
mp 4259 27868 27874
intro 27875
mp 4211 5746 5746
intro 27877
intro 27878
mp 4261 5746 27879
intro 27880
dne 27881
mp 4211 27876 27882
intro 27883
mp 4262 27884 5746
mp 27279 5746 27885
intro 27886
gen 27887
mp 4264 5746 27888
intro 27889
dne 27890
intro 27891
intro 27892
intro 27893
gen 27894
gen 27895
gen 27896
gen 27897
gen 27898
mp 4363 27278 27899
intro 27900
imp 4211 4322
imp 27902 89
imp 27903 89
all 27904
imp 3563 2316
imp 27906 89
imp 27907 89
all 27908
imp 27909 89
imp 27910 27299
imp 27911 89
imp 27912 89
imp 2284 27913
imp 27914 89
imp 27915 89
imp 3549 27916
imp 27917 89
imp 27918 89
all 27919
imp 27920 89
imp 3603 27921
imp 27922 3617
imp 27923 89
imp 27924 10575
imp 27315 27925
imp 27456 119
imp 5674 27927
all 27928
spec 4110 1 5746
spec 4109 142 27930
spec 27929 127 27931
spec 27926 17 27932
imp 7261 3977
imp 27934 89
imp 27935 89
all 27936
imp 27937 89
imp 27938 4451
imp 27939 89
imp 27940 89
imp 11917 27941
imp 27942 89
imp 27943 89
imp 27290 27944
imp 27945 89
imp 27946 89
all 27947
imp 27948 89
imp 3603 27949
imp 27950 27313
imp 27951 89
imp 5299 3115
imp 1277 27953
imp 15700 119
imp 1698 27955
all 27956
spec 1601 283 5746
spec 27957 5 27958
spec 27954 1 27959
mp 1301 27960 5746
mp 4211 27961 5746
subst 27952 5 1 27962 5746
mp 4259 27933 27963
mp 4321 27964 5746
intro 27965
mp 4321 5746 5746
intro 27967
intro 27968
mp 27902 5746 27969
intro 27970
dne 27971
mp 4321 27966 27972
intro 27973
mp 27902 5746 27879
intro 27975
dne 27976
mp 4211 27974 27977
intro 27978
mp 27903 27979 5746
mp 26277 5746 27980
intro 27981
gen 27982
mp 27905 5746 27983
intro 27984
dne 27985
intro 27986
mp 4148 5746 5746
intro 27988
intro 27989
mp 4150 5746 27990
intro 27991
dne 27992
mp 4148 27987 27993
intro 27994
mp 4122 5746 5746
intro 27996
intro 27997
mp 4150 5746 27998
intro 27999
dne 28000
mp 4122 27995 28001
intro 28002
mp 4151 28003 5746
mp 37 5746 28004
intro 28005
gen 28006
mp 4153 5746 28007
intro 28008
dne 28009
intro 28010
intro 28011
gen 28012
gen 28013
gen 28014
gen 28015
mp 4187 27901 28016
intro 28017
mp 4102 5746 5746
intro 28019
intro 28020
mp 4104 5746 28021
intro 28022
dne 28023
mp 3998 28024 5746
subst 4901 1 0 28025 7228
mp 3999 5746 5746
intro 28027
intro 28028
mp 4083 5746 28029
intro 28030
dne 28031
mp 3998 28032 5746
subst 3115 0 1 28026 28033
mp 119 5746 28034
intro 28035
imp 2617 3529
imp 28037 89
imp 28038 89
all 28039
imp 28040 89
imp 3325 2590
imp 2552 28042
imp 28043 89
imp 28041 28044
imp 28045 89
imp 28046 89
imp 3332 28047
imp 28048 89
imp 28049 89
imp 4123 28050
imp 28051 89
imp 28052 89
all 28053
imp 28054 89
imp 2582 3529
imp 28056 89
imp 28057 89
all 28058
imp 28059 89
imp 28060 28044
imp 28061 89
imp 28062 89
imp 4674 28063
imp 28064 89
imp 28065 89
imp 3712 28066
imp 28067 89
imp 28068 89
all 28069
imp 28070 89
imp 28071 3115
imp 28055 28072
imp 4964 5805
imp 28074 89
imp 28075 89
all 28076
imp 28077 89
imp 5815 2829
imp 2783 28079
imp 28080 89
imp 28078 28081
imp 28082 89
imp 28083 89
imp 5169 28084
imp 28085 89
imp 28086 89
imp 4950 28087
imp 28088 89
imp 28089 89
all 28090
imp 28091 89
imp 2817 5805
imp 28093 89
imp 28094 89
all 28095
imp 28096 89
imp 28097 28081
imp 28098 89
imp 28099 89
imp 5187 28100
imp 28101 89
imp 28102 89
imp 2802 28103
imp 28104 89
imp 28105 89
all 28106
imp 28107 89
imp 28108 119
imp 28092 28109
all 28110
imp 3402 2371
imp 28112 89
imp 28113 89
all 28114
imp 28115 89
imp 2381 3412
imp 3312 28117
imp 28118 89
imp 28116 28119
imp 28120 89
imp 28121 89
imp 2644 28122
imp 28123 89
imp 28124 89
imp 3387 28125
imp 28126 89
imp 28127 89
all 28128
imp 28129 89
imp 3563 2371
imp 28131 89
imp 28132 89
all 28133
imp 28134 89
imp 28135 28119
imp 28136 89
imp 28137 89
imp 2369 28138
imp 28139 89
imp 28140 89
imp 3549 28141
imp 28142 89
imp 28143 89
all 28144
imp 28145 89
imp 28146 119
imp 28130 28147
all 28148
all 28149
spec 4061 17 5746
spec 28150 127 28151
spec 28111 5 28152
spec 28073 1 28153
mp 4082 5746 5746
intro 28155
intro 28156
mp 4083 5746 28157
intro 28158
dne 28159
mp 3300 28160 5746
mp 4081 28154 28161
mp 4101 5746 5746
intro 28163
intro 28164
mp 4104 5746 28165
intro 28166
dne 28167
mp 3300 28168 5746
mp 4100 28162 28169
mp 119 5746 28170
intro 28171
mp 3998 28036 28172
intro 28173
dne 28174
intro 28175
intro 28176
gen 28177
gen 28178
gen 28179
gen 28180
mp 4111 28018 28181
intro 28182
imp 4964 2819
imp 28184 89
imp 28185 89
all 28186
imp 28187 89
imp 28188 2832
imp 28189 89
imp 28190 89
imp 3388 28191
imp 28192 89
imp 28193 89
imp 4950 28194
imp 28195 89
imp 28196 89
all 28197
= 2659 283
imp 28199 89
imp 2772 28200
imp 28201 89
imp 28202 89
all 28203
imp 28204 89
= 2785 17
imp 28206 89
all 28207
imp 28208 89
imp 28209 89
imp 2784 28210
imp 2783 28211
imp 28212 89
imp 28205 28213
imp 28214 89
imp 28215 89
imp 2742 28216
imp 28217 89
imp 28218 89
imp 2741 28219
imp 28220 89
= 605 420
imp 28222 89
imp 4824 28223
imp 28224 89
imp 28225 89
all 28226
imp 28227 89
= 3370 127
imp 28229 89
all 28230
imp 28231 89
imp 28232 89
imp 3325 28233
imp 3312 28234
imp 28235 89
imp 28228 28236
imp 28237 89
imp 28238 89
imp 6067 28239
imp 28240 89
imp 28241 89
imp 4810 28242
imp 28243 89
imp 3362 3529
imp 28245 89
imp 28246 89
all 28247
imp 28248 89
imp 28249 3537
imp 28250 89
imp 28251 89
imp 3332 28252
imp 28253 89
imp 28254 89
imp 3331 28255
imp 28256 89
= 142 127
imp 28257 28258
imp 28244 28259
= 4556 506
imp 28261 89
imp 25806 28262
imp 28263 89
imp 28264 89
all 28265
imp 28266 89
= 5534 142
imp 28268 89
all 28269
imp 28270 89
imp 28271 89
imp 5815 28272
imp 5533 28273
imp 28274 89
imp 28267 28275
imp 28276 89
imp 28277 89
imp 25792 28278
imp 28279 89
imp 28280 89
imp 25791 28281
imp 28282 89
= 283 5
imp 24550 28284
imp 28283 28285
all 28286
imp 6130 5168
imp 22415 25097
imp 28289 89
imp 28290 89
all 28291
imp 28292 89
imp 28293 25110
imp 28294 89
imp 28295 89
imp 28288 28296
imp 28297 89
imp 28298 89
imp 22401 28299
imp 28300 89
= 420 5
imp 24609 28302
imp 28301 28303
all 28304
all 28305
imp 6304 2368
imp 14809 25162
imp 28308 89
imp 28309 89
all 28310
imp 28311 89
imp 28312 25175
imp 28313 89
imp 28314 89
imp 28307 28315
imp 28316 89
imp 28317 89
imp 14795 28318
imp 28319 89
imp 6145 6321
imp 28321 89
imp 28322 89
all 28323
imp 28324 89
imp 6327 6108
imp 5303 28326
imp 28327 89
imp 28325 28328
imp 28329 89
imp 28330 89
imp 6305 28331
imp 28332 89
imp 28333 89
imp 6129 28334
imp 28335 89
imp 28336 2841
imp 28320 28337
all 28338
all 28339
all 28340
imp 5407 2774
imp 28342 89
imp 28343 89
all 28344
imp 28345 89
imp 2784 25276
imp 5360 28347
imp 28348 89
imp 28346 28349
imp 28350 89
imp 28351 89
imp 2742 28352
imp 28353 89
imp 28354 89
imp 5393 28355
imp 28356 89
imp 27664 2841
imp 28357 28358
all 28359
all 28360
all 28361
all 28362
spec 2848 283 5746
spec 28363 142 28364
spec 28341 127 28365
spec 28306 5 28366
spec 28287 17 28367
spec 28260 1 28368
mp 28221 28369 5746
mp 28196 28370 5746
mp 26277 5746 28371
intro 28372
gen 28373
mp 28198 5746 28374
intro 28375
dne 28376
mp 37 5746 28377
intro 28378
gen 28379
mp 4039 5746 28380
intro 28381
dne 28382
intro 28383
intro 28384
gen 28385
gen 28386
gen 28387
gen 28388
mp 4062 28183 28389
intro 28390
imp 1562 89
all 28392
spec 1238 5 5746
imp 4181 89
all 28395
imp 28396 89
imp 3300 2346
imp 28398 4103
imp 28399 89
imp 28400 89
all 28401
spec 2409 5 7374
imp 4211 4986
imp 28404 89
imp 28405 89
all 28406
imp 28407 89
imp 28408 89
all 28409
imp 28410 89
spec 28409 1 5746
imp 766 2519
imp 28413 89
imp 28414 89
imp 415 28415
imp 28416 89
imp 28417 89
all 28418
imp 28419 89
imp 28420 89
all 28421
imp 28422 89
imp 28423 28401
imp 28424 89
spec 4179 5 5746
mp 28423 5746 5746
mp 28400 28427 5746
intro 28428
mp 28425 28426 28429
intro 28430
mp 4181 28412 28431
intro 28432
mp 28411 5746 28433
intro 28434
gen 28435
mp 28402 28403 28436
intro 28437
dne 28438
mp 28397 5746 28439
intro 28440
gen 28441
mp 28393 28394 28442
intro 28443
dne 28444
gen 28445
gen 28446
mp 4021 28391 28447
intro 28448
imp 1438 2283
imp 3975 3933
imp 28451 89
imp 28452 89
all 28453
imp 28454 89
imp 3939 2332
imp 2325 28456
imp 28457 89
imp 28455 28458
imp 28459 89
imp 28460 89
imp 28450 28461
imp 28462 89
imp 28463 89
imp 3963 28464
imp 28465 89
imp 28466 89
all 28467
imp 28468 89
imp 3300 28469
imp 28470 4000
imp 28471 89
imp 2582 3933
imp 28473 89
imp 28474 89
all 28475
imp 28476 89
imp 3939 2590
imp 2552 28478
imp 28479 89
imp 28477 28480
imp 28481 89
imp 28482 89
imp 3931 28483
imp 28484 89
imp 28485 89
imp 3712 28486
imp 28487 89
imp 28488 89
all 28489
imp 28490 89
imp 3750 28491
imp 28492 3754
imp 28493 89
imp 28494 206
spec 3961 17 5746
spec 28495 5 28496
imp 1535 119
imp 1489 28498
all 28499
spec 1601 0 5746
spec 28500 1 28501
spec 28499 51 28502
mp 1535 28503 5746
mp 841 28504 5746
subst 4148 1 51 28505 5746
mp 28472 28497 28506
intro 28507
mp 4002 5746 5746
intro 28509
intro 28510
mp 4004 5746 28511
intro 28512
dne 28513
mp 4002 28508 28514
intro 28515
mp 1535 5746 5746
intro 28517
intro 28518
mp 4004 5746 28519
intro 28520
dne 28521
mp 1535 28516 28522
intro 28523
mp 4005 28524 5746
mp 1621 5746 28525
intro 28526
gen 28527
mp 4007 5746 28528
intro 28529
dne 28530
intro 28531
gen 28532
gen 28533
mp 4011 28449 28534
intro 28535
mp 3958 5746 27239
intro 28537
dne 28538
mp 2402 28539 5746
mp 206 5746 28540
intro 28541
imp 2314 3933
imp 28543 89
imp 28544 89
all 28545
imp 28546 89
imp 28547 28458
imp 28548 89
imp 28549 89
imp 3931 28550
imp 28551 89
imp 28552 89
imp 2282 28553
imp 28554 89
imp 28555 89
all 28556
imp 28557 89
imp 28558 206
spec 3955 5 5746
spec 28559 1 28560
mp 3957 5746 5746
intro 28562
intro 28563
mp 3958 5746 28564
intro 28565
dne 28566
mp 2362 28567 5746
mp 3953 28561 28568
mp 206 5746 28569
intro 28570
mp 2402 28542 28571
intro 28572
dne 28573
intro 28574
gen 28575
gen 28576
mp 3962 28536 28577
intro 28578
= 8 51
imp 28580 89
all 28581
imp 28582 89
imp 28583 89
imp 3254 89
spec 3922 1 5746
spec 3921 51 28586
spec 125 1 5746
spec 124 51 28588
spec 3681 1 5746
mp 3254 28590 5746
mp 469 28589 28591
mp 28583 5746 28592
intro 28593
mp 28585 28587 28594
mp 3955 5746 28595
intro 28596
spec 3929 1 5746
spec 3928 51 28598
mp 28583 28599 5746
mp 3955 5746 28600
intro 28601
mp 28584 28597 28602
intro 28603
dne 28604
gen 28605
mp 3956 28579 28606
intro 28607
imp 4037 2643
imp 2840 2802
all 28610
imp 27918 3549
all 28612
all 28613
spec 2735 127 5746
spec 28614 17 28615
spec 28611 5 28616
spec 28609 1 28617
mp 2343 28618 5746
mp 2281 28619 5746
mp 1621 5746 28620
intro 28621
gen 28622
mp 2345 5746 28623
intro 28624
dne 28625
intro 28626
gen 28627
intro 28628
gen 28629
gen 28630
mp 3930 28608 28631
intro 28632
imp 2281 667
imp 2283 667
imp 419 2300
all 28636
all 28637
imp 28638 457
imp 28639 89
imp 28640 89
imp 415 28641
imp 28642 89
imp 28643 89
all 28644
imp 28645 89
imp 28646 89
all 28647
imp 28648 89
= 605 127
imp 28650 89
imp 28649 28651
imp 28652 89
imp 28653 89
all 28654
imp 28655 89
imp 3032 89
imp 2326 28657
imp 2325 28658
imp 28659 89
imp 28656 28660
imp 28661 89
imp 28662 89
imp 28635 28663
imp 28664 89
imp 28665 89
imp 28634 28666
imp 28667 89
imp 2642 667
imp 2368 667
imp 419 2568
all 28671
all 28672
imp 28673 457
imp 28674 89
imp 28675 89
imp 415 28676
imp 28677 89
imp 28678 89
all 28679
imp 28680 89
imp 28681 89
all 28682
imp 28683 89
imp 28684 2371
imp 28685 89
imp 28686 89
all 28687
imp 28688 89
imp 28689 4029
imp 28690 89
imp 28691 89
imp 28670 28692
imp 28693 89
imp 28694 89
imp 28669 28695
imp 28696 89
imp 28697 2283
imp 2682 28698
= 142 5
imp 4687 28700
imp 28244 28701
all 28702
all 28703
= 605 506
imp 28705 89
imp 24767 28706
imp 28707 89
imp 28708 89
all 28709
imp 28710 89
= 5534 127
imp 28712 89
all 28713
imp 28714 89
imp 28715 89
imp 5815 28716
imp 5533 28717
imp 28718 89
imp 28711 28719
imp 28720 89
imp 28721 89
imp 11482 28722
imp 28723 89
imp 28724 89
imp 24751 28725
imp 28726 89
imp 24550 2841
imp 28727 28728
all 28729
all 28730
all 28731
imp 5856 2774
imp 28733 89
imp 28734 89
all 28735
imp 28736 89
imp 2784 25107
imp 5814 28738
imp 28739 89
imp 28737 28740
imp 28741 89
imp 28742 89
imp 2742 28743
imp 28744 89
imp 28745 89
imp 5842 28746
imp 28747 89
imp 27523 2841
imp 28748 28749
all 28750
all 28751
all 28752
all 28753
spec 2848 127 5746
spec 28754 17 28755
spec 28732 5 28756
spec 28704 1 28757
spec 2844 0 28758
spec 28699 17 28759
mp 2343 28760 5746
intro 25545
mp 28634 5746 28762
mp 28635 5746 28762
imp 419 574
all 28765
all 28766
imp 28767 830
imp 28768 89
imp 28769 89
imp 415 28770
imp 28771 89
imp 28772 89
all 28773
imp 28774 89
imp 28775 89
all 28776
imp 28777 89
* 51 17
= 28779 17
imp 28780 89
imp 28778 28781
imp 28782 89
spec 28654 51 5746
spec 2232 127 5746
mp 28778 5746 28785
spec 56 17 5746
mp 28780 28786 28787
intro 28788
mp 28783 28784 28789
intro 28790
mp 28656 5746 28791
intro 5746
intro 28793
mp 28659 28792 28794
intro 28795
mp 28662 28764 28796
intro 28797
mp 28665 28763 28798
intro 28799
mp 28668 28761 28800
mp 1621 5746 28801
intro 28802
gen 28803
mp 2345 5746 28804
intro 28805
dne 28806
intro 28807
gen 28808
intro 28809
gen 28810
gen 28811
mp 3923 28633 28812
intro 28813
* 3100 17
= 28815 1
* 69 127
* 896 142
= 28818 1
* 19972 127
= 15152 1846
+ 3438 1
= 28822 420
imp 28823 89
all 28824
imp 28825 89
imp 28826 1309
= 1311 3437
imp 28828 89
all 28829
imp 28830 89
= 1316 3869
= 184 17051
imp 28833 89
all 28834
imp 28835 89
imp 28836 691
all 28837
all 28838
s 16974
* 28840 5
s 28841
= 695 28842
imp 28843 89
all 28844
imp 28845 89
* 1 28842
+ 28847 283
= 17 28848
imp 28849 89
all 28850
imp 28851 89
imp 28852 89
imp 28846 28853
imp 28854 89
imp 28855 89
imp 28839 28856
imp 28857 89
imp 28858 89
imp 415 28859
imp 28860 89
imp 28861 89
all 28862
imp 28863 89
imp 28864 89
all 28865
imp 28866 89
imp 28867 1400
imp 28868 89
imp 28869 89
imp 28832 28870
imp 28871 89
imp 28872 89
all 28873
imp 28874 89
imp 28875 89
all 28876
imp 28877 89
imp 28878 89
all 28879
imp 28880 89
imp 28881 89
all 28882
imp 28883 89
imp 28831 28884
imp 28885 89
imp 28827 28886
imp 28887 89
= 15162 3764
+ 1242 671
= 184 28890
imp 28891 89
all 28892
imp 28893 89
imp 28894 691
all 28895
all 28896
s 3429
* 28898 5
s 28899
= 282 28900
imp 28901 89
all 28902
imp 28903 89
* 1 28900
+ 28905 142
= 17 28906
imp 28907 89
all 28908
imp 28909 89
imp 28910 89
imp 28904 28911
imp 28912 89
imp 28913 89
imp 28897 28914
imp 28915 89
imp 28916 89
imp 415 28917
imp 28918 89
imp 28919 89
all 28920
imp 28921 89
imp 28922 89
all 28923
imp 28924 89
* 70 142
= 28926 5
imp 5299 28927
imp 723 28928
imp 28925 28929
imp 28889 28930
imp 28888 28931
+ 3878 1
= 28933 506
imp 28934 89
all 28935
imp 28936 89
imp 28937 3324
= 3326 3877
imp 28939 89
all 28940
imp 28941 89
= 5976 28890
+ 5321 1318
= 184 28944
imp 28945 89
all 28946
imp 28947 89
imp 28948 691
all 28949
all 28950
s 3778
* 28952 5
s 28953
= 695 28954
imp 28955 89
all 28956
imp 28957 89
* 1 28954
+ 28959 283
= 17 28960
imp 28961 89
all 28962
imp 28963 89
imp 28964 89
imp 28958 28965
imp 28966 89
imp 28967 89
imp 28951 28968
imp 28969 89
imp 28970 89
imp 415 28971
imp 28972 89
imp 28973 89
all 28974
imp 28975 89
imp 28976 89
all 28977
imp 28978 89
imp 6025 6256
imp 28980 89
imp 28981 89
imp 28979 28982
imp 28983 89
imp 28984 89
imp 28943 28985
imp 28986 89
imp 28987 89
all 28988
imp 28989 89
imp 28990 89
all 28991
imp 28992 89
imp 28993 89
all 28994
imp 28995 89
imp 28996 89
all 28997
imp 28998 89
imp 28942 28999
imp 29000 89
imp 28938 29001
imp 29002 89
+ 420 506
= 29004 3437
= 184 3786
imp 29006 89
all 29007
imp 29008 89
imp 29009 691
all 29010
all 29011
s 3869
* 29013 5
s 29014
= 695 29015
imp 29016 89
all 29017
imp 29018 89
* 1 29015
+ 29020 283
= 17 29021
imp 29022 89
all 29023
imp 29024 89
imp 29025 89
imp 29019 29026
imp 29027 89
imp 29028 89
imp 29012 29029
imp 29030 89
imp 29031 89
imp 415 29032
imp 29033 89
imp 29034 89
all 29035
imp 29036 89
imp 29037 89
all 29038
imp 29039 89
imp 15700 1700
imp 1980 29041
imp 29040 29042
imp 29005 29043
imp 29003 29044
all 29045
+ 28898 1
= 29047 558
imp 29048 89
all 29049
imp 29050 89
imp 29051 5168
= 5505 3429
imp 29053 89
all 29054
imp 29055 89
= 6214 3786
+ 6416 5321
= 184 29058
imp 29059 89
all 29060
imp 29061 89
imp 29062 691
all 29063
all 29064
s 17051
* 29066 5
s 29067
= 695 29068
imp 29069 89
all 29070
imp 29071 89
* 1 29068
+ 29073 283
= 17 29074
imp 29075 89
all 29076
imp 29077 89
imp 29078 89
imp 29072 29079
imp 29080 89
imp 29081 89
imp 29065 29082
imp 29083 89
imp 29084 89
imp 415 29085
imp 29086 89
imp 29087 89
all 29088
imp 29089 89
imp 29090 89
all 29091
imp 29092 89
* 59 671
= 29094 17
imp 29095 89
imp 793 29096
imp 29097 89
imp 29098 89
imp 6250 29099
imp 29100 89
imp 29101 89
imp 29093 29102
imp 29103 89
imp 29104 89
imp 29057 29105
imp 29106 89
imp 29107 89
all 29108
imp 29109 89
imp 29110 89
all 29111
imp 29112 89
imp 29113 89
all 29114
imp 29115 89
imp 29116 89
all 29117
imp 29118 89
imp 29056 29119
imp 29120 89
imp 29052 29121
imp 29122 89
+ 506 558
= 29124 3877
= 184 16974
imp 29126 89
all 29127
imp 29128 89
imp 29129 691
all 29130
all 29131
s 28890
* 29133 5
s 29134
= 695 29135
imp 29136 89
all 29137
imp 29138 89
* 1 29135
+ 29140 283
= 17 29141
imp 29142 89
all 29143
imp 29144 89
imp 29145 89
imp 29139 29146
imp 29147 89
imp 29148 89
imp 29132 29149
imp 29150 89
imp 29151 89
imp 415 29152
imp 29153 89
imp 29154 89
all 29155
imp 29156 89
imp 29157 89
all 29158
imp 29159 89
imp 11460 5607
imp 1698 29161
imp 29160 29162
imp 29125 29163
imp 29123 29164
all 29165
all 29166
+ 29013 1
= 29168 724
imp 29169 89
all 29170
imp 29171 89
imp 29172 6130
= 5768 3869
imp 29174 89
all 29175
imp 29176 89
= 6390 16974
+ 6647 6416
= 184 29179
imp 29180 89
all 29181
imp 29182 89
imp 29183 691
all 29184
all 29185
s 28944
* 29187 5
s 29188
= 695 29189
imp 29190 89
all 29191
imp 29192 89
* 1 29189
+ 29194 283
= 17 29195
imp 29196 89
all 29197
imp 29198 89
imp 29199 89
imp 29193 29200
imp 29201 89
imp 29202 89
imp 29186 29203
imp 29204 89
imp 29205 89
imp 415 29206
imp 29207 89
imp 29208 89
all 29209
imp 29210 89
imp 29211 89
all 29212
imp 29213 89
* 59 1242
= 29215 17
imp 29216 89
imp 793 29217
imp 29218 89
imp 29219 89
imp 6451 29220
imp 29221 89
imp 29222 89
imp 29214 29223
imp 29224 89
imp 29225 89
imp 29178 29226
imp 29227 89
imp 29228 89
all 29229
imp 29230 89
imp 29231 89
all 29232
imp 29233 89
imp 29234 89
all 29235
imp 29236 89
imp 29237 89
all 29238
imp 29239 89
imp 29177 29240
imp 29241 89
imp 29173 29242
imp 29243 89
imp 793 3840
imp 3838 29245
imp 3814 29246
imp 3777 29247
imp 29244 29248
all 29249
all 29250
all 29251
+ 29133 1
= 29253 671
imp 29254 89
all 29255
imp 29256 89
imp 29257 1309
= 6061 28890
imp 29259 89
all 29260
imp 29261 89
= 6645 3778
+ 6941 6647
= 184 29264
imp 29265 89
all 29266
imp 29267 89
imp 29268 691
all 29269
all 29270
s 29058
* 29272 5
s 29273
= 695 29274
imp 29275 89
all 29276
imp 29277 89
* 1 29274
+ 29279 283
= 17 29280
imp 29281 89
all 29282
imp 29283 89
imp 29284 89
imp 29278 29285
imp 29286 89
imp 29287 89
imp 29271 29288
imp 29289 89
imp 29290 89
imp 415 29291
imp 29292 89
imp 29293 89
all 29294
imp 29295 89
imp 29296 89
all 29297
imp 29298 89
imp 6682 1397
imp 29300 89
imp 29301 89
imp 29299 29302
imp 29303 89
imp 29304 89
imp 29263 29305
imp 29306 89
imp 29307 89
all 29308
imp 29309 89
imp 29310 89
all 29311
imp 29312 89
imp 29313 89
all 29314
imp 29315 89
imp 29316 89
all 29317
imp 29318 89
imp 29262 29319
imp 29320 89
imp 29258 29321
imp 29322 89
imp 1391 1603
imp 28867 29324
imp 28832 29325
imp 29323 29326
all 29327
all 29328
all 29329
all 29330
+ 3787 1
= 29332 420
imp 29333 89
all 29334
imp 29335 89
imp 29336 1309
= 1311 3786
imp 29338 89
all 29339
imp 29340 89
= 1316 17051
+ 7091 6941
= 184 29343
imp 29344 89
all 29345
imp 29346 89
imp 29347 691
all 29348
all 29349
s 29179
* 29351 5
s 29352
= 695 29353
imp 29354 89
all 29355
imp 29356 89
* 1 29353
+ 29358 283
= 17 29359
imp 29360 89
all 29361
imp 29362 89
imp 29363 89
imp 29357 29364
imp 29365 89
imp 29366 89
imp 29350 29367
imp 29368 89
imp 29369 89
imp 415 29370
imp 29371 89
imp 29372 89
all 29373
imp 29374 89
imp 29375 89
all 29376
imp 29377 89
imp 29378 1400
imp 29379 89
imp 29380 89
imp 29342 29381
imp 29382 89
imp 29383 89
all 29384
imp 29385 89
imp 29386 89
all 29387
imp 29388 89
imp 29389 89
all 29390
imp 29391 89
imp 29392 89
all 29393
imp 29394 89
imp 29341 29395
imp 29396 89
imp 29337 29397
imp 29398 89
= 1240 28890
imp 28979 1604
imp 29400 29401
imp 29399 29402
all 29403
all 29404
all 29405
all 29406
all 29407
spec 1613 1846 5746
spec 29408 142 29409
spec 29331 127 29410
spec 29252 283 29411
spec 29167 1 29412
spec 29046 5 29413
spec 28932 17 29414
mp 3868 29415 5746
= 1 3764
spec 22280 142 22281
refl 1846
law 29419
subst 29417 1846 15152 29418 29420
mp 28821 29416 29421
mp 3905 29422 5746
mp 759 29423 5746
mp 723 29424 5746
* 5 3228
* 3228 142
= 1 29427
* 3228 1
* 17 842
= 29429 29430
spec 25758 17 25759
spec 29431 127 29432
refl 28820
law 29434
subst 29428 28820 29426 29433 29435
= 28818 4556
refl 28817
law 29438
subst 29437 69 19972 19978 29439
subst 28819 28820 29426 29433 29440
subst 28819 29426 28820 29436 29441
subst 28819 28820 1 29425 29442
= 1 28818
subst 29444 28817 29426 29441 29439
* 3228 5
* 24713 17
= 29447 1
* 17 5146
* 127 3223
= 29450 1
* 127 70
= 2539 29452
* 3006 1
* 142 59
= 29454 29455
all 29456
spec 86 17 5746
spec 29457 5 29458
spec 29453 127 29459
subst 29444 28817 29449 29460 29439
subst 29451 28817 28820 29440 29461
subst 29451 28820 29426 29433 29462
* 17 163
* 127 161
= 29465 842
refl 29464
law 29467
subst 29466 163 5146 19399 29468
* 24713 1
* 127 2327
= 29470 29471
spec 29457 127 29458
spec 29472 5 29473
subst 29448 29464 29449 29469 29474
subst 29448 29449 29426 29463 29475
= 28815 2659
refl 3906
law 29478
subst 29477 896 3228 26101 29479
subst 28816 29446 29426 29476 29480
subst 28816 29426 28817 29445 29481
subst 28816 28817 1 29443 29482
intro 29483
intro 29484
intro 29485
intro 29486
gen 29487
gen 29488
gen 29489
gen 29490
gen 29491
gen 29492
mp 3917 28814 29493
intro 29494
imp 2817 2371
imp 29496 89
imp 29497 89
all 29498
imp 29499 89
imp 2381 2829
imp 2783 29501
imp 29502 89
imp 29500 29503
imp 29504 89
imp 29505 89
imp 2369 29506
imp 29507 89
imp 29508 89
imp 2802 29509
imp 29510 89
imp 29511 89
all 29512
imp 29513 89
imp 29514 2889
imp 5503 29515
imp 2593 748
imp 29517 89
imp 29518 89
imp 415 29519
imp 29520 89
imp 29521 89
all 29522
imp 29523 89
imp 29524 89
all 29525
imp 29526 89
imp 27921 3744
imp 29527 29528
all 29529
imp 5553 262
imp 19153 29531
all 29532
all 29533
imp 2552 29534
spec 3737 127 5746
spec 29535 17 29536
mp 2325 5746 5746
intro 29538
intro 29539
mp 3749 5746 29540
intro 29541
dne 29542
mp 2325 29537 29543
spec 29530 5 29544
spec 29516 1 29545
mp 2436 29546 5746
imp 4218 29514
imp 29548 4883
imp 29549 89
imp 29550 29514
imp 4218 29551
imp 604 2819
imp 29553 89
imp 29554 89
all 29555
imp 29556 89
imp 2784 2386
imp 2380 29558
imp 29559 89
imp 29557 29560
imp 29561 89
imp 29562 89
imp 2803 29563
imp 29564 89
imp 29565 89
imp 2367 29566
imp 29567 89
imp 29568 89
all 29569
imp 29570 89
imp 2362 29571
imp 29572 2404
imp 29573 89
imp 29574 29571
imp 2362 29575
all 29576
spec 3742 5 5746
spec 29577 127 29578
spec 29552 1 29579
mp 3750 29580 5746
mp 3756 29581 5746
mp 3731 29547 29582
intro 29583
intro 29584
gen 29585
gen 29586
intro 29587
gen 29588
gen 29589
mp 3763 29495 29590
intro 29591
intro 27265
intro 29593
gen 29594
gen 29595
gen 29596
mp 3743 29592 29597
intro 29598
= 52 17
imp 29600 89
imp 3975 29601
imp 29602 89
imp 29603 89
all 29604
imp 29605 89
= 2327 51
imp 29607 89
all 29608
imp 29609 89
imp 29610 89
imp 3504 29611
imp 2325 29612
imp 29613 89
imp 29606 29614
imp 29615 89
imp 29616 89
imp 3964 29617
imp 29618 89
imp 29619 89
imp 3963 29620
imp 29621 89
imp 2283 2368
imp 2617 2316
imp 29624 89
imp 29625 89
all 29626
imp 29627 89
imp 29628 3720
imp 29629 89
imp 29630 89
imp 29623 29631
imp 29632 89
imp 29633 89
imp 4123 29634
imp 29635 89
imp 3579 3744
all 29637
imp 29636 29638
imp 5693 262
all 29640
imp 29511 29641
all 29642
imp 27526 262
all 29644
imp 27918 29645
all 29646
all 29647
spec 2858 127 5746
spec 29648 5 29649
spec 29643 17 29650
spec 29639 51 29651
imp 206 2368
imp 2617 3685
imp 29654 89
imp 29655 89
all 29656
imp 29657 89
= 2585 51
imp 29659 89
all 29660
imp 29661 89
imp 29662 89
imp 207 29663
imp 2552 29664
imp 29665 89
imp 29658 29666
imp 29667 89
imp 29668 89
imp 29653 29669
imp 29670 89
imp 29671 89
imp 4123 29672
imp 29673 89
imp 3975 29674
imp 2552 29675
imp 2817 3685
imp 29677 89
imp 29678 89
all 29679
imp 29680 89
= 2785 51
imp 29682 89
all 29683
imp 29684 89
imp 29685 89
imp 207 29686
imp 2783 29687
imp 29688 89
imp 29681 29689
imp 29690 89
imp 29691 89
imp 3683 29692
imp 29693 89
imp 29694 89
imp 2802 29695
imp 29696 89
imp 4553 29697
imp 2783 29698
all 29699
spec 3710 127 5746
spec 29700 17 29701
spec 29676 5 29702
mp 2325 29703 5746
mp 2436 29704 5746
mp 29622 29652 29705
spec 29515 1 29706
mp 3731 29707 5746
intro 29708
intro 29709
gen 29710
gen 29711
intro 29712
gen 29713
gen 29714
mp 3738 29599 29715
intro 29716
imp 1087 4900
imp 2325 29718
spec 25501 17 25502
spec 29719 51 29720
mp 2380 29721 5746
mp 2366 29722 5746
mp 25491 25492 29723
intro 29724
dne 29725
intro 29726
mp 2367 5746 29727
imp 604 271
imp 2456 271
all 29730
spec 665 17 5746
spec 7285 17 7290
mp 7283 29733 7292
mp 2380 29734 5746
mp 1021 29732 29735
spec 29731 5 29736
spec 29729 1 29737
mp 661 29738 5746
mp 271 27220 29739
mp 8952 29740 27222
intro 29741
mp 206 29742 5746
intro 29743
dne 29744
intro 29745
mp 3683 5746 29746
imp 53 89
imp 661 29748
imp 29749 89
spec 3688 1 5746
mp 661 5746 5746
spec 53 1 5746
mp 53 29752 29753
intro 29754
mp 29750 29751 29755
intro 29756
mp 3690 5746 29757
= 17 51
= 51 17
= 51 1
imp 29761 89
imp 4900 29762
spec 204 51 5746
spec 29763 17 29764
mp 2380 29765 5746
subst 2889 17 51 5746 8418
mp 29760 29766 29767
intro 29768
spec 3681 17 5746
mp 3694 29770 5746
mp 29759 29769 29771
intro 29772
intro 29773
intro 29774
mp 3697 29758 29775
intro 29776
mp 3700 29747 29777
intro 29778
mp 3703 29728 29779
intro 29780
intro 29781
intro 29782
gen 29783
gen 29784
gen 29785
mp 3711 29717 29786
intro 29787
spec 3679 1 5746
spec 3678 51 29789
mp 3254 29790 5746
spec 97 1 5746
mp 97 29791 29792
intro 29793
gen 29794
mp 3682 29788 29795
intro 29796
imp 868 3115
imp 136 29798
spec 229 5 5746
spec 29799 1 29800
imp 207 136
imp 2385 29802
spec 3669 5 5746
spec 29803 1 29804
mp 2420 29805 5746
mp 207 29806 5746
mp 123 29801 29807
spec 3669 1 5746
spec 3668 5 29809
mp 872 29810 5746
mp 3504 29811 5746
mp 219 29808 29812
mp 119 5746 29813
intro 29814
subst 119 0 5 27746 5746
intro 29816
= 48 17
imp 29818 89
all 29819
imp 29820 89
spec 3675 5 5746
subst 959 1 0 5746 5746
mp 29821 29822 29823
mp 1621 29817 29824
subst 4901 1 5 29825 7228
mp 119 5746 29826
intro 29827
mp 207 29815 29828
intro 29829
dne 29830
mp 119 5746 29831
intro 29832
subst 3115 0 1 27222 5746
intro 29834
spec 3675 1 5746
subst 872 5 0 5746 5746
mp 3674 29836 29837
mp 206 29835 29838
mp 119 5746 29839
intro 29840
mp 3504 29833 29841
intro 29842
dne 29843
intro 29844
intro 29845
gen 29846
gen 29847
mp 3680 29797 29848
intro 29849
spec 49 1 5746
* 0 5
= 1 29852
refl 48
law 29854
subst 29853 48 5 5746 29855
subst 3115 48 0 29851 29856
mp 1621 5746 29857
intro 29858
gen 29859
mp 3673 5746 29860
intro 29861
dne 29862
intro 29863
gen 29864
mp 3676 29850 29865
intro 29866
all 5003
imp 29868 89
= 128 163
imp 29870 89
all 29871
imp 29872 89
= 143 161
imp 29874 89
all 29875
imp 29876 89
imp 19773 1087
imp 29877 29878
= 2638 17
imp 29880 89
all 29881
imp 29882 89
imp 123 10545
imp 29883 29884
all 29885
spec 140 17 5746
spec 29886 70 29887
spec 29879 5 29888
= 143 3006
imp 29890 89
all 29891
imp 29892 89
imp 271 29893
spec 863 17 5746
spec 29894 1 29895
spec 25539 1 25540
spec 112 1 5746
mp 112 29897 29898
subst 206 0 1 5746 25545
mp 206 5746 29900
intro 29901
mp 8953 29899 29902
mp 271 29896 29903
mp 29873 29889 29904
= 163 1
imp 29906 19773
spec 125 70 5746
spec 29907 5 29908
mp 2417 29909 5746
mp 29869 29905 29910
intro 29911
= 163 842
refl 70
law 29914
subst 29913 1 0 5746 29915
subst 29906 21513 0 21515 29916
= 1 163
subst 29918 70 5 5746 29915
subst 3115 70 0 29917 29919
mp 1621 5746 29920
intro 29921
mp 207 29912 29922
mp 132 5746 29923
intro 29924
gen 29925
mp 2419 5746 29926
intro 29927
dne 29928
intro 29929
intro 29930
gen 29931
gen 29932
mp 3670 29867 29933
intro 29934
imp 1925 89
imp 18305 89
imp 5697 89
all 29938
imp 29939 89
imp 29937 29940
spec 1523 127 5746
spec 29941 17 29942
mp 29936 29943 5746
* 281 17
* 5 304
= 29945 29946
* 17 281
= 9806 29948
* 127 284
= 9807 29950
* 732 283
* 142 501
= 29952 29953
= 69 208
imp 29955 89
all 29956
spec 213 59 5746
= 0 59
spec 8954 59 8955
spec 25523 1 25524
mp 620 29961 27744
imp 4122 271
spec 1886 127 5746
spec 29963 1 29964
mp 793 29965 5746
mp 271 29962 29966
mp 624 29960 29967
= 1 69
refl 59
law 29970
subst 29969 59 0 5746 29971
mp 29959 29968 29972
intro 29973
mp 100 29958 29974
* 696 420
* 283 732
= 29976 29977
* 29976 208
* 29977 208
= 29979 29980
* 1250 506
* 29982 208
* 420 696
* 29984 208
= 29983 29985
= 29982 29984
imp 29986 29987
* 1671 558
* 29989 208
= 29990 236
= 29989 5
imp 29991 29992
all 29993
spec 244 29976 5746
spec 29994 29977 29995
spec 29988 1 29996
* 29982 1
* 29984 1
= 29998 29999
* 29982 896
= 30001 1
* 69 420
* 696 30003
* 29977 69
* 896 506
* 1250 30006
= 30007 1
= 27370 1
* 27339 5
* 30010 283
* 27342 17
* 30012 420
= 30013 1
* 5 3218
* 17 24768
* 5 30016
+ 30015 30017
* 29984 896
= 1 30019
= 30019 1
+ 283 24768
* 30022 19972
+ 420 24793
* 30024 3228
= 30025 1
* 283 19972
* 24768 19972
+ 30027 30028
* 420 3228
* 24793 3228
+ 30030 30031
= 30032 1
+ 30015 30028
* 17 24509
+ 30035 30031
+ 30035 1
= 30036 30037
= 30031 1
* 5 17720
* 283 30040
* 17 19193
* 420 30042
= 30043 1
* 283 17720
* 5 30045
* 420 19193
* 17 30047
= 30048 70
= 30047 1
* 3218 506
* 24509 1
* 127 2785
= 30052 30053
spec 29457 283 29458
spec 30054 506 30055
* 18969 506
* 420 127
* 30058 558
= 30059 25200
= 2785 17591
spec 66 283 5746
spec 30061 17 30062
refl 30057
law 30064
subst 30060 18969 3218 30063 30065
= 1 30059
* 30058 1
* 420 842
= 30068 30069
* 5202 1
* 506 59
= 30071 30072
all 30073
spec 86 283 5746
spec 30074 17 30075
spec 30070 506 30076
subst 30067 30057 30045 30077 30065
subst 30050 30057 30051 30066 30078
subst 30050 30051 30016 30056 30079
refl 30046
law 30081
subst 30049 30045 30016 30080 30082
* 2203 17720
* 17704 1
* 17 2785
= 30085 30086
spec 25758 283 25759
spec 30087 17720 30088
* 2974 17720
* 17951 19193
* 1 19193
= 30091 30092
spec 30061 5 30062
refl 30090
law 30095
subst 30093 2974 2203 30094 30096
= 1 30091
* 17951 1
* 420 70
= 30099 30100
spec 30074 5 30075
spec 30101 17720 30102
subst 30098 30090 30041 30103 30096
subst 30044 30090 30084 30097 30104
subst 30044 30084 30046 30089 30105
subst 30044 30046 30017 30083 30106
* 506 19972
* 283 30108
* 558 3228
* 420 30110
= 30111 2785
= 30110 1
* 5 5188
* 17 10486
= 30115 70
= 5534 25200
spec 66 506 5746
spec 30117 17 30118
refl 30114
law 30120
subst 30116 5188 17720 30119 30121
* 507 17
* 17 558
* 30124 1
* 17 5534
= 30125 30126
spec 25758 506 25759
spec 30127 17 30128
* 5202 17
* 7491 127
= 30131 605
spec 30117 5 30118
refl 30130
law 30134
subst 30132 5202 507 30133 30135
= 1 30131
* 7491 1
* 558 70
= 30138 30139
* 18649 1
* 724 59
= 30141 30142
all 30143
spec 86 506 5746
spec 30144 5 30145
spec 30140 17 30146
subst 30137 30130 30108 30147 30135
subst 30113 30130 30123 30136 30148
subst 30113 30123 30114 30129 30149
subst 30113 30114 30040 30122 30150
refl 30109
law 30152
subst 30112 30108 30040 30151 30153
* 24793 1
* 420 5534
= 30155 30156
spec 30074 506 30075
spec 30157 19972 30158
subst 30039 30109 30041 30154 30159
subst 30039 30041 30017 30107 30160
refl 30034
law 30162
subst 30038 30028 30017 30161 30163
+ 1 30031
= 30032 30165
= 30030 1
* 5 18969
* 17 30058
= 30169 70
refl 30168
law 30171
subst 30170 18969 3218 30063 30172
* 2203 17
spec 30087 17 30088
* 2974 17
* 17951 127
= 30177 605
refl 30176
law 30179
subst 30178 2974 2203 30094 30180
= 1 30177
spec 30101 17 30102
subst 30182 30176 30027 30183 30180
subst 30167 30176 30174 30181 30184
subst 30167 30174 30168 30175 30185
subst 30167 30168 30015 30173 30186
refl 30029
law 30188
subst 30166 30027 30015 30187 30189
subst 30033 30034 30018 30164 30190
* 30024 1
+ 2785 30155
= 30192 30193
* 15037 1
+ 3370 59
= 30195 30196
all 30197
spec 80 283 5746
spec 30198 24768 30199
spec 30194 19972 30200
subst 30026 30029 30018 30191 30201
* 30022 69
* 30024 896
= 30204 30192
refl 30203
law 30206
subst 30205 69 19972 19978 30207
* 1 896
= 30019 30209
= 29984 1
* 283 24060
+ 51 558
* 420 30213
= 30214 1
* 283 51
+ 30216 24768
+ 17655 24793
+ 1 24793
= 30218 30219
spec 53 283 5746
refl 30217
law 30222
subst 30220 30216 283 30221 30223
= 17652 17656
* 506 8
+ 5202 3370
= 30226 30227
all 30228
spec 74 283 5746
spec 30229 51 30230
spec 30225 506 30231
subst 30215 30217 30022 30224 30232
= 29984 2785
= 696 1
+ 1 558
= 5505 30236
spec 15 506 5746
spec 30237 51 30238
+ 558 51
= 1 30240
= 30240 1
+ 558 0
s 30243
= 30244 208
add0 506
law 30246
refl 24167
law 30248
subst 30245 14996 506 30247 30249
addS 506 0
law 30251
subst 30242 24167 732 30250 30252
refl 24164
law 30254
subst 30241 24164 732 30253 30255
subst 30235 24164 24060 30239 30256
refl 29977
law 30258
subst 30234 732 24060 30257 30259
subst 30211 30212 30022 30233 30260
refl 30005
law 30262
subst 30210 29977 30022 30261 30263
subst 30021 30203 30023 30208 30264
subst 30021 30023 30018 30202 30265
subst 30020 30005 30018 30266 30263
+ 19972 30040
* 30268 283
+ 3228 30042
* 30270 420
= 30271 1
* 19972 283
* 30040 283
+ 30273 30274
* 3228 420
* 30042 420
+ 30276 30277
= 30278 1
+ 30015 30274
+ 30035 30277
= 30281 30037
= 30277 1
* 17720 283
* 5 30284
* 19193 420
* 17 30286
= 30287 70
= 30286 1
* 17 19503
* 127 21247
= 30291 842
spec 30117 283 30118
refl 30290
law 30294
subst 30292 19503 24768 30293 30295
* 19193 1
* 127 5534
= 30297 30298
spec 29457 506 29458
spec 30299 283 30300
subst 30289 30290 30016 30296 30301
refl 30285
law 30303
subst 30288 30284 30016 30302 30304
* 30042 1
* 17 30297
= 30306 30307
spec 25758 17720 25759
spec 30308 283 30309
subst 30283 30285 30017 30305 30310
refl 30280
law 30312
subst 30282 30274 30017 30311 30313
+ 1 30277
= 30278 30315
spec 29431 283 29432
refl 30275
law 30318
subst 30316 30273 30015 30317 30319
subst 30279 30280 30018 30314 30320
* 30270 1
+ 29429 30306
= 30322 30323
+ 24713 5
* 30325 1
+ 29470 59
= 30326 30327
all 30328
spec 80 19972 5746
spec 30329 30040 30330
spec 30324 283 30331
subst 30272 30275 30018 30321 30332
= 30013 17591
= 30012 1
+ 17 17720
* 30336 5
+ 127 19193
* 30338 17
= 30339 1
* 17720 5
+ 69 30341
* 19193 17
+ 896 30343
= 30344 1
+ 19972 30341
+ 3228 30343
= 30347 19984
= 30343 1
* 17 507
* 127 30124
= 30351 1
* 19972 506
spec 29431 506 29432
* 69 506
* 896 558
= 30356 25200
refl 30355
law 30358
subst 30357 69 19972 19978 30359
= 1 30356
spec 29453 506 29459
subst 30361 30355 30350 30362 30359
subst 30352 30355 30353 30360 30363
subst 30352 30353 30040 30354 30364
* 17 5202
* 127 7491
= 30367 842
refl 30366
law 30369
subst 30368 5202 507 30133 30370
spec 30299 5 30300
subst 30349 30366 30350 30371 30372
subst 30349 30350 30040 30365 30373
refl 30346
law 30375
subst 30348 30341 30040 30374 30376
+ 1 30343
= 30344 30378
refl 30342
law 30380
subst 30379 69 19972 19978 30381
subst 30345 30346 30268 30377 30382
* 30338 1
+ 842 30297
= 30384 30385
* 5732 1
+ 2327 59
= 30387 30388
all 30389
spec 80 17 5746
spec 30390 17720 30391
spec 30386 5 30392
subst 30340 30342 30268 30383 30393
= 30012 2659
= 27342 1
* 24060 17
* 30213 127
= 30398 1
+ 28779 5188
* 51 127
+ 30401 10486
= 30402 1
+ 17 5188
+ 127 10486
= 30405 128
refl 30404
law 30407
subst 30406 5188 17720 30119 30408
+ 1 10486
= 30402 30410
refl 30400
law 30412
subst 30411 28779 17 28787 30413
subst 30403 30404 30336 30409 30414
* 30213 1
+ 55 5534
= 30416 30417
spec 17616 506 17617
spec 30418 17 30419
subst 30399 30400 30336 30415 30420
= 27342 605
refl 27339
law 30423
subst 30422 732 24060 30257 30424
subst 30396 30397 30336 30421 30425
refl 30010
law 30427
subst 30395 27339 30336 30426 30428
subst 30335 30337 30268 30394 30429
refl 30011
law 30431
subst 30334 30010 30268 30430 30432
subst 30014 30269 30018 30333 30433
subst 30014 30018 30005 30267 30434
= 1 30013
s 27462
+ 30437 1
= 30438 1749
imp 30439 89
all 30440
imp 30441 89
+ 1754 27462
= 17 30443
imp 30444 89
all 30445
imp 30446 89
imp 30447 89
imp 30442 30448
imp 30449 89
imp 30450 89
imp 1746 30451
imp 30452 89
imp 30453 89
imp 415 30454
imp 30455 89
imp 30456 89
all 30457
imp 30458 89
imp 30459 89
all 30460
imp 30461 89
s 27536
+ 30463 1
= 30464 1820
imp 30465 89
all 30466
imp 30467 89
+ 1825 27536
= 17 30469
imp 30470 89
all 30471
imp 30472 89
imp 30473 89
imp 30468 30474
imp 30475 89
imp 30476 89
imp 1817 30477
imp 30478 89
imp 30479 89
imp 415 30480
imp 30481 89
imp 30482 89
all 30483
imp 30484 89
imp 30485 89
all 30486
imp 30487 89
+ 732 142
= 30489 696
= 10110 696
imp 30491 89
all 30492
imp 30493 89
imp 30494 3324
= 5942 1250
imp 30496 89
all 30497
imp 30498 89
+ 1636 127
= 30500 1364
= 282 10031
imp 30502 89
all 30503
imp 30504 89
+ 10036 142
= 17 30506
imp 30507 89
all 30508
imp 30509 89
imp 30510 89
imp 30505 30511
imp 30512 89
imp 30513 89
imp 10028 30514
imp 30515 89
imp 30516 89
imp 415 30517
imp 30518 89
imp 30519 89
all 30520
imp 30521 89
imp 30522 89
all 30523
imp 30524 89
imp 30525 6256
imp 30526 89
imp 30527 89
imp 10155 30528
imp 30529 89
imp 30530 89
imp 30501 30531
imp 30532 89
imp 30533 89
all 30534
imp 30535 89
imp 30536 89
all 30537
imp 30538 89
imp 30539 89
all 30540
imp 30541 89
imp 30542 89
all 30543
imp 30544 89
imp 30499 30545
imp 30546 89
imp 30495 30547
imp 30548 89
+ 1747 1
= 30550 1250
imp 30551 89
all 30552
imp 30553 89
imp 30554 5168
= 5250 1671
imp 30556 89
all 30557
imp 30558 89
+ 1364 127
= 30560 1327
= 184 9653
imp 30562 89
all 30563
imp 30564 89
imp 30565 691
all 30566
all 30567
s 6655
* 30569 5
s 30570
= 695 30571
imp 30572 89
all 30573
imp 30574 89
* 1 30571
+ 30576 283
= 17 30577
imp 30578 89
all 30579
imp 30580 89
imp 30581 89
imp 30575 30582
imp 30583 89
imp 30584 89
imp 30568 30585
imp 30586 89
imp 30587 89
imp 415 30588
imp 30589 89
imp 30590 89
all 30591
imp 30592 89
imp 30593 89
all 30594
imp 30595 89
= 282 10130
imp 30597 89
all 30598
imp 30599 89
+ 10135 142
= 17 30601
imp 30602 89
all 30603
imp 30604 89
imp 30605 89
imp 30600 30606
imp 30607 89
imp 30608 89
imp 10127 30609
imp 30610 89
imp 30611 89
imp 415 30612
imp 30613 89
imp 30614 89
all 30615
imp 30616 89
imp 30617 89
all 30618
imp 30619 89
imp 30620 29099
imp 30621 89
imp 30622 89
imp 30596 30623
imp 30624 89
imp 30625 89
imp 30561 30626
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
imp 30637 89
all 30638
imp 30639 89
imp 30559 30640
imp 30641 89
imp 30555 30642
imp 30643 89
+ 696 283
= 30645 1250
* 1364 506
s 30647
+ 30648 1
= 30649 9836
imp 30650 89
all 30651
imp 30652 89
+ 9841 30647
= 17 30654
imp 30655 89
all 30656
imp 30657 89
imp 30658 89
imp 30653 30659
imp 30660 89
imp 30661 89
imp 9833 30662
imp 30663 89
imp 30664 89
imp 415 30665
imp 30666 89
imp 30667 89
all 30668
imp 30669 89
imp 30670 89
all 30671
imp 30672 89
* 27342 1
* 30674 420
= 30675 27370
imp 4211 30676
imp 30488 30677
imp 30673 30678
imp 30646 30679
imp 30644 30680
+ 1818 1
= 30682 1671
imp 30683 89
all 30684
imp 30685 89
imp 30686 6130
= 6356 1636
imp 30688 89
all 30689
imp 30690 89
+ 1327 127
= 30692 6223
= 184 11291
imp 30694 89
all 30695
imp 30696 89
imp 30697 691
all 30698
all 30699
s 8116
* 30701 5
s 30702
= 695 30703
imp 30704 89
all 30705
imp 30706 89
* 1 30703
+ 30708 283
= 17 30709
imp 30710 89
all 30711
imp 30712 89
imp 30713 89
imp 30707 30714
imp 30715 89
imp 30716 89
imp 30700 30717
imp 30718 89
imp 30719 89
imp 415 30720
imp 30721 89
imp 30722 89
all 30723
imp 30724 89
imp 30725 89
all 30726
imp 30727 89
= 282 30571
imp 30729 89
all 30730
imp 30731 89
+ 30576 142
= 17 30733
imp 30734 89
all 30735
imp 30736 89
imp 30737 89
imp 30732 30738
imp 30739 89
imp 30740 89
imp 30568 30741
imp 30742 89
imp 30743 89
imp 415 30744
imp 30745 89
imp 30746 89
all 30747
imp 30748 89
imp 30749 89
all 30750
imp 30751 89
imp 30752 29220
imp 30753 89
imp 30754 89
imp 30728 30755
imp 30756 89
imp 30757 89
imp 30693 30758
imp 30759 89
imp 30760 89
all 30761
imp 30762 89
imp 30763 89
all 30764
imp 30765 89
imp 30766 89
all 30767
imp 30768 89
imp 30769 89
all 30770
imp 30771 89
imp 30691 30772
imp 30773 89
imp 30687 30774
imp 30775 89
+ 1250 420
= 30777 1671
* 1327 558
s 30779
+ 30780 1
= 30781 9932
imp 30782 89
all 30783
imp 30784 89
+ 9937 30779
= 17 30786
imp 30787 89
all 30788
imp 30789 89
imp 30790 89
imp 30785 30791
imp 30792 89
imp 30793 89
imp 9929 30794
imp 30795 89
imp 30796 89
imp 415 30797
imp 30798 89
imp 30799 89
all 30800
imp 30801 89
imp 30802 89
all 30803
imp 30804 89
= 3839 27462
imp 5299 30806
imp 9981 30807
imp 30805 30808
imp 30778 30809
imp 30776 30810
all 30811
+ 9834 1
= 30813 1636
imp 30814 89
all 30815
imp 30816 89
imp 30817 6304
= 9627 1364
imp 30819 89
all 30820
imp 30821 89
+ 6223 127
= 30823 6424
imp 16804 691
all 30825
all 30826
= 695 16810
imp 30828 89
all 30829
imp 30830 89
+ 16815 283
= 17 30832
imp 30833 89
all 30834
imp 30835 89
imp 30836 89
imp 30831 30837
imp 30838 89
imp 30839 89
imp 30827 30840
imp 30841 89
imp 30842 89
imp 415 30843
imp 30844 89
imp 30845 89
all 30846
imp 30847 89
imp 30848 89
all 30849
imp 30850 89
= 282 30703
imp 30852 89
all 30853
imp 30854 89
+ 30708 142
= 17 30856
imp 30857 89
all 30858
imp 30859 89
imp 30860 89
imp 30855 30861
imp 30862 89
imp 30863 89
imp 30700 30864
imp 30865 89
imp 30866 89
imp 415 30867
imp 30868 89
imp 30869 89
all 30870
imp 30871 89
imp 30872 89
all 30873
imp 30874 89
imp 30875 9598
imp 30876 89
imp 30877 89
imp 30851 30878
imp 30879 89
imp 30880 89
imp 30824 30881
imp 30882 89
imp 30883 89
all 30884
imp 30885 89
imp 30886 89
all 30887
imp 30888 89
imp 30889 89
all 30890
imp 30891 89
imp 30892 89
all 30893
imp 30894 89
imp 30822 30895
imp 30896 89
imp 30818 30897
imp 30898 89
+ 1671 506
= 30900 1636
imp 15700 1393
imp 10080 30902
imp 10056 30903
imp 30901 30904
imp 30899 30905
all 30906
all 30907
+ 9930 1
= 30909 1364
imp 30910 89
all 30911
imp 30912 89
imp 30913 6559
= 7521 1327
imp 30915 89
all 30916
imp 30917 89
+ 6424 127
= 30919 6655
imp 16839 691
all 30921
all 30922
= 695 16845
imp 30924 89
all 30925
imp 30926 89
+ 16850 283
= 17 30928
imp 30929 89
all 30930
imp 30931 89
imp 30932 89
imp 30927 30933
imp 30934 89
imp 30935 89
imp 30923 30936
imp 30937 89
imp 30938 89
imp 415 30939
imp 30940 89
imp 30941 89
all 30942
imp 30943 89
imp 30944 89
all 30945
imp 30946 89
= 282 16810
imp 30948 89
all 30949
imp 30950 89
+ 16815 142
= 17 30952
imp 30953 89
all 30954
imp 30955 89
imp 30956 89
imp 30951 30957
imp 30958 89
imp 30959 89
imp 30827 30960
imp 30961 89
imp 30962 89
imp 415 30963
imp 30964 89
imp 30965 89
all 30966
imp 30967 89
imp 30968 89
all 30969
imp 30970 89
imp 30971 10198
imp 30972 89
imp 30973 89
imp 30947 30974
imp 30975 89
imp 30976 89
imp 30920 30977
imp 30978 89
imp 30979 89
all 30980
imp 30981 89
imp 30982 89
all 30983
imp 30984 89
imp 30985 89
all 30986
imp 30987 89
imp 30988 89
all 30989
imp 30990 89
imp 30918 30991
imp 30992 89
imp 30914 30993
imp 30994 89
imp 793 6252
imp 30525 30996
imp 10155 30997
imp 30501 30998
imp 30995 30999
all 31000
all 31001
all 31002
+ 10029 1
= 31004 1327
imp 31005 89
all 31006
imp 31007 89
imp 31008 1309
= 7549 6223
imp 31010 89
all 31011
imp 31012 89
+ 6655 127
= 31014 8116
imp 16889 691
all 31016
all 31017
= 695 16895
imp 31019 89
all 31020
imp 31021 89
+ 16900 283
= 17 31023
imp 31024 89
all 31025
imp 31026 89
imp 31027 89
imp 31022 31028
imp 31029 89
imp 31030 89
imp 31018 31031
imp 31032 89
imp 31033 89
imp 415 31034
imp 31035 89
imp 31036 89
all 31037
imp 31038 89
imp 31039 89
all 31040
imp 31041 89
= 282 16845
imp 31043 89
all 31044
imp 31045 89
+ 16850 142
= 17 31047
imp 31048 89
all 31049
imp 31050 89
imp 31051 89
imp 31046 31052
imp 31053 89
imp 31054 89
imp 30923 31055
imp 31056 89
imp 31057 89
imp 415 31058
imp 31059 89
imp 31060 89
all 31061
imp 31062 89
imp 31063 89
all 31064
imp 31065 89
imp 31066 1397
imp 31067 89
imp 31068 89
imp 31042 31069
imp 31070 89
imp 31071 89
imp 31015 31072
imp 31073 89
imp 31074 89
all 31075
imp 31076 89
imp 31077 89
all 31078
imp 31079 89
imp 31080 89
all 31081
imp 31082 89
imp 31083 89
all 31084
imp 31085 89
imp 31013 31086
imp 31087 89
imp 31009 31088
imp 31089 89
imp 30620 1603
imp 30596 31091
imp 30561 31092
imp 31090 31093
all 31094
all 31095
all 31096
all 31097
+ 10128 1
= 31099 420
imp 31100 89
all 31101
imp 31102 89
imp 31103 1309
= 1311 6424
imp 31105 89
all 31106
imp 31107 89
= 1316 9653
= 184 14138
imp 31110 89
all 31111
imp 31112 89
imp 31113 691
all 31114
all 31115
s 12589
* 31117 5
s 31118
= 695 31119
imp 31120 89
all 31121
imp 31122 89
* 1 31119
+ 31124 283
= 17 31125
imp 31126 89
all 31127
imp 31128 89
imp 31129 89
imp 31123 31130
imp 31131 89
imp 31132 89
imp 31116 31133
imp 31134 89
imp 31135 89
imp 415 31136
imp 31137 89
imp 31138 89
all 31139
imp 31140 89
imp 31141 89
all 31142
imp 31143 89
imp 31144 1400
imp 31145 89
imp 31146 89
imp 31109 31147
imp 31148 89
imp 31149 89
all 31150
imp 31151 89
imp 31152 89
all 31153
imp 31154 89
imp 31155 89
all 31156
imp 31157 89
imp 31158 89
all 31159
imp 31160 89
imp 31108 31161
imp 31162 89
imp 31104 31163
imp 31164 89
= 1240 6223
imp 30728 1604
imp 31166 31167
imp 31165 31168
all 31169
all 31170
all 31171
all 31172
all 31173
spec 1613 696 5746
spec 31174 732 31175
spec 31098 283 31176
spec 31003 142 31177
spec 30908 27342 31178
spec 30812 27339 31179
spec 30681 5 31180
mp 30549 31181 5746
= 30645 1
+ 506 142
s 31184
= 25211 208
refl 31185
law 31187
subst 31186 31184 558 5746 31188
+ 142 506
+ 51 31190
= 1 25211
= 25211 1
+ 31190 51
+ 24828 51
= 31195 1
+ 142 24060
spec 18091 506 18092
+ 142 24164
+ 283 30240
= 31200 2638
refl 31199
law 31202
subst 31201 24164 24060 30239 31203
+ 24828 1
+ 283 5505
= 31205 31206
spec 27024 506 27025
spec 31207 51 31208
subst 31196 31199 31197 31204 31209
subst 31196 31197 31191 31198 31210
s 31190
= 1 31195
+ 31190 0
s 31214
+ 24828 0
s 31216
= 31217 208
add0 31190
law 31219
refl 31215
law 31221
subst 31218 31214 31190 31220 31222
addS 31190 0
law 31224
subst 31196 31215 31212 31223 31225
refl 31194
law 31227
subst 31213 31194 31212 31226 31228
spec 30237 142 30238
subst 31186 31184 31190 31230 31188
subst 31193 31212 31194 31229 31231
subst 31193 31194 31191 31211 31232
subst 31192 31185 31191 31233 31188
+ 24060 142
+ 30213 283
= 31236 1
+ 51 31184
+ 51 25210
= 31239 267
refl 31238
law 31241
subst 31240 31184 31190 31230 31242
+ 30213 1
+ 51 5505
= 31244 31245
spec 17870 506 17871
spec 31246 142 31247
subst 31237 31238 31191 31243 31248
= 30645 15283
refl 30489
law 31251
subst 31250 732 24060 30257 31252
subst 31183 31235 31191 31249 31253
subst 31183 31191 31185 31234 31254
subst 31183 31185 696 31189 31255
mp 30490 31182 31256
= 5575 1638
imp 31258 89
all 31259
imp 31260 89
+ 1643 420
= 17 31262
imp 31263 89
all 31264
imp 31265 89
imp 31266 89
imp 31261 31267
imp 31268 89
imp 31269 89
imp 1635 31270
imp 31271 89
imp 31272 89
imp 415 31273
imp 31274 89
imp 31275 89
all 31276
imp 31277 89
imp 31278 89
all 31279
imp 31280 89
* 1364 127
s 31282
+ 31283 1
= 31284 9836
imp 31285 89
all 31286
imp 31287 89
+ 9841 31282
= 17 31289
imp 31290 89
all 31291
imp 31292 89
imp 31293 89
imp 31288 31294
imp 31295 89
imp 31296 89
imp 9833 31297
imp 31298 89
imp 31299 89
imp 415 31300
imp 31301 89
imp 31302 89
all 31303
imp 31304 89
imp 31305 89
all 31306
imp 31307 89
imp 13156 31308
spec 1234 558 5746
spec 31309 127 31310
mp 31281 31311 5746
mp 30488 31257 31312
* 1636 127
s 31314
+ 31315 1
= 31316 1820
imp 31317 89
all 31318
imp 31319 89
+ 1825 31314
= 17 31321
imp 31322 89
all 31323
imp 31324 89
imp 31325 89
imp 31320 31326
imp 31327 89
imp 31328 89
imp 1817 31329
imp 31330 89
imp 31331 89
imp 415 31332
imp 31333 89
imp 31334 89
all 31335
imp 31336 89
imp 31337 89
all 31338
imp 31339 89
imp 11460 31340
spec 1234 506 5746
spec 31341 17 31342
mp 1956 31343 5746
mp 30462 31313 31344
mp 759 31345 5746
subst 30436 30011 27342 31346 30432
subst 30009 30011 30005 30435 31347
* 1250 1
= 30007 31349
= 31184 558
= 5250 558
imp 31352 89
all 31353
imp 31354 89
imp 31355 5168
= 5505 724
imp 31357 89
all 31358
imp 31359 89
= 6214 1363
imp 7961 29102
imp 31362 89
imp 31363 89
imp 31361 31364
imp 31365 89
imp 31366 89
all 31367
imp 31368 89
imp 31369 89
all 31370
imp 31371 89
imp 31372 89
all 31373
imp 31374 89
imp 31375 89
all 31376
imp 31377 89
imp 31360 31378
imp 31379 89
imp 31356 31380
imp 31381 89
= 6356 724
imp 31383 89
all 31384
imp 31385 89
imp 31386 6130
= 5768 671
imp 31388 89
all 31389
imp 31390 89
= 6390 1326
imp 9565 29223
imp 31393 89
imp 31394 89
imp 31392 31395
imp 31396 89
imp 31397 89
all 31398
imp 31399 89
imp 31400 89
all 31401
imp 31402 89
imp 31403 89
all 31404
imp 31405 89
imp 31406 89
all 31407
imp 31408 89
imp 31391 31409
imp 31410 89
imp 31387 31411
imp 31412 89
= 25210 724
= 1304 1366
imp 31415 89
all 31416
imp 31417 89
+ 1371 506
= 17 31419
imp 31420 89
all 31421
imp 31422 89
imp 31423 89
imp 31418 31424
imp 31425 89
imp 31426 89
imp 1362 31427
imp 31428 89
imp 31429 89
imp 415 31430
imp 31431 89
imp 31432 89
all 31433
imp 31434 89
imp 31435 89
all 31436
imp 31437 89
* 842 506
= 31439 142
imp 4211 31440
imp 31281 31441
imp 31438 31442
imp 31414 31443
imp 31413 31444
= 9627 671
imp 31446 89
all 31447
imp 31448 89
imp 31449 6304
= 6061 1242
imp 31451 89
all 31452
imp 31453 89
= 6645 1355
imp 6682 9598
imp 31456 89
imp 31457 89
imp 9645 31458
imp 31459 89
imp 31460 89
imp 31455 31461
imp 31462 89
imp 31463 89
all 31464
imp 31465 89
imp 31466 89
all 31467
imp 31468 89
imp 31469 89
all 31470
imp 31471 89
imp 31472 89
all 31473
imp 31474 89
imp 31454 31475
imp 31476 89
imp 31450 31477
imp 31478 89
+ 724 420
= 31480 671
= 1392 283
imp 5299 31482
imp 1391 31483
imp 11891 31484
imp 31481 31485
imp 31479 31486
all 31487
imp 15700 6252
imp 6025 31489
imp 6415 31490
imp 12997 31491
imp 11273 31492
all 31493
all 31494
imp 11281 6790
imp 11318 12109
imp 31497 89
imp 31498 89
imp 11283 31499
imp 31500 89
imp 31501 89
all 31502
imp 31503 89
imp 31504 89
all 31505
imp 31506 89
imp 31507 89
all 31508
imp 31509 89
imp 31510 89
all 31511
imp 31512 89
imp 11277 31513
imp 31514 89
imp 31496 31515
imp 31516 89
imp 793 29095
imp 6250 31518
imp 7961 31519
imp 31361 31520
imp 31517 31521
all 31522
all 31523
all 31524
= 7991 1326
imp 31526 89
all 31527
imp 31528 89
imp 31529 1309
= 6718 1355
imp 31531 89
all 31532
imp 31533 89
imp 12291 1397
imp 31535 89
imp 31536 89
imp 11386 31537
imp 31538 89
imp 31539 89
imp 17106 31540
imp 31541 89
imp 31542 89
all 31543
imp 31544 89
imp 31545 89
all 31546
imp 31547 89
imp 31548 89
all 31549
imp 31550 89
imp 31551 89
all 31552
imp 31553 89
imp 31534 31554
imp 31555 89
imp 31530 31556
imp 31557 89
imp 6451 1603
imp 9565 31559
imp 31392 31560
imp 31558 31561
all 31562
all 31563
all 31564
all 31565
= 12999 420
imp 31567 89
all 31568
imp 31569 89
imp 31570 1309
= 1311 1318
imp 31572 89
all 31573
imp 31574 89
= 1316 6647
= 695 12591
imp 31577 89
all 31578
imp 31579 89
+ 12596 283
= 17 31581
imp 31582 89
all 31583
imp 31584 89
imp 31585 89
imp 31580 31586
imp 31587 89
imp 31588 89
imp 12588 31589
imp 31590 89
imp 31591 89
imp 415 31592
imp 31593 89
imp 31594 89
all 31595
imp 31596 89
imp 31597 89
all 31598
imp 31599 89
imp 31600 1400
imp 31601 89
imp 31602 89
imp 31576 31603
imp 31604 89
imp 31605 89
all 31606
imp 31607 89
imp 31608 89
all 31609
imp 31610 89
imp 31611 89
all 31612
imp 31613 89
imp 31614 89
all 31615
imp 31616 89
imp 31575 31617
imp 31618 89
imp 31571 31619
imp 31620 89
= 1240 1355
imp 9645 1604
imp 31622 31623
imp 31621 31624
all 31625
all 31626
all 31627
all 31628
all 31629
spec 1613 558 5746
spec 31630 506 31631
spec 31566 420 31632
spec 31525 142 31633
spec 31495 127 31634
spec 31488 17 31635
spec 31445 5 31636
mp 31382 31637 5746
mp 31351 31638 5746
mp 31281 31639 5746
mp 1956 31640 5746
mp 759 31641 5746
refl 30004
law 31643
subst 31350 30003 127 31642 31644
subst 30008 27342 30005 31348 31645
* 5 17704
* 17 24793
* 5 31648
+ 31647 31649
= 1 30007
* 30213 31647
+ 51 724
* 17 17721
* 31653 31654
= 31655 1
* 51 31647
* 558 31647
+ 31657 31658
* 51 31654
* 724 31654
+ 31660 31661
= 31662 1
+ 31647 31658
+ 31654 31661
+ 31654 1
= 31665 31666
= 31661 1
* 558 17704
* 5 31669
* 724 17721
* 17 31671
= 31672 70
= 31671 1
* 17 21247
* 724 506
* 127 31676
= 31677 842
= 5816 25289
spec 66 558 5746
spec 31679 420 31680
refl 31675
law 31682
subst 31678 21247 24793 31681 31683
* 30124 420
* 127 724
* 31686 1
* 127 5816
= 31687 31688
spec 29457 558 29458
spec 31689 420 31690
* 7491 420
* 9803 506
= 31693 17622
spec 31679 17 31680
refl 31692
law 31696
subst 31694 7491 30124 31695 31697
= 1 31693
* 9803 1
* 724 842
= 31700 31701
* 671 5
* 31703 1
* 671 59
= 31704 31705
all 31706
spec 86 558 5746
spec 31707 17 31708
spec 31702 420 31709
subst 31699 31692 31669 31710 31697
subst 31674 31692 31685 31698 31711
subst 31674 31685 31675 31691 31712
subst 31674 31675 31648 31684 31713
refl 31670
law 31715
subst 31673 31669 31648 31714 31716
* 559 17704
* 17 724
* 31719 1
* 17 5816
= 31720 31721
spec 25758 558 25759
spec 31722 17704 31723
* 17680 17704
* 18636 17721
* 1 17721
= 31726 31727
spec 31679 5 31680
refl 31725
law 31730
subst 31728 17680 559 31729 31731
= 1 31726
* 18636 1
* 724 70
= 31734 31735
spec 31707 5 31708
spec 31736 17704 31737
subst 31733 31725 31658 31738 31731
subst 31668 31725 31718 31732 31739
subst 31668 31718 31670 31724 31740
subst 31668 31670 31649 31717 31741
refl 31664
law 31743
subst 31667 31658 31649 31742 31744
+ 1 31661
= 31662 31746
spec 56 31647 5746
refl 31659
law 31749
subst 31747 31657 31647 31748 31750
subst 31663 31664 31650 31745 31751
* 31653 1
+ 55 5816
= 31753 31754
spec 17616 558 17617
spec 31755 31647 31756
subst 31656 31659 31650 31752 31757
* 30213 30003
* 31653 30006
= 31760 31753
= 30006 1
* 19972 420
spec 29431 420 29432
= 30006 17622
refl 30003
law 31766
subst 31765 69 19972 19978 31767
subst 31762 31763 31647 31764 31768
refl 31759
law 31770
subst 31761 30003 31647 31769 31771
* 1 30006
= 30007 31773
= 1250 1
spec 10595 51 10596
+ 724 51
= 1 31777
= 31777 1
+ 724 0
s 31780
= 31781 208
add0 558
law 31783
refl 30244
law 31785
subst 31782 30243 558 31784 31786
addS 558 0
law 31788
subst 31779 30244 696 31787 31789
refl 30240
law 31791
subst 31778 30240 696 31790 31792
subst 31775 30240 30213 31776 31793
subst 31774 696 30213 31794 31644
subst 30008 31759 31652 31772 31795
subst 30008 31652 31650 31758 31796
subst 31651 30004 31650 31797 31644
* 30024 19972
+ 506 24924
* 31800 3228
= 31801 1
* 420 19972
* 24793 19972
+ 31803 31804
* 506 3228
* 24924 3228
+ 31806 31807
= 31808 1
+ 31647 31804
+ 31654 31807
= 31811 31666
= 31807 1
* 5 30124
* 420 31814
* 17 31686
* 506 31816
= 31817 1
* 420 30124
* 5 31819
* 506 31686
* 17 31821
= 31822 70
= 31821 1
* 17704 558
* 17721 1
* 127 3370
= 31826 31827
spec 29457 420 29458
spec 31828 558 31829
* 17951 558
* 5174 724
= 31832 25289
refl 31831
law 31834
subst 31833 17951 17704 17958 31835
= 1 31832
* 5174 1
* 506 842
= 31838 31839
* 17680 1
* 558 59
= 31841 31842
all 31843
spec 86 420 5746
spec 31844 17 31845
spec 31840 558 31846
subst 31837 31831 31819 31847 31835
subst 31824 31831 31825 31836 31848
subst 31824 31825 31648 31830 31849
refl 31820
law 31851
subst 31823 31819 31648 31850 31852
* 421 30124
* 17720 1
* 17 3370
= 31855 31856
spec 25758 420 25759
spec 31857 30124 31858
* 17950 30124
* 5188 31686
* 1 31686
= 31861 31862
refl 31860
law 31864
subst 31863 17950 421 17964 31865
= 1 31861
* 5188 1
* 506 70
= 31868 31869
spec 31844 5 31845
spec 31870 30124 31871
subst 31867 31860 31815 31872 31865
subst 31818 31860 31854 31866 31873
subst 31818 31854 31820 31859 31874
subst 31818 31820 31649 31853 31875
* 558 19972
* 420 31877
* 724 3228
* 506 31879
= 31880 3370
= 31879 1
* 5 7491
* 17 9803
= 31884 70
refl 31883
law 31886
subst 31885 7491 30124 31695 31887
* 559 17
spec 31722 17 31723
* 17680 17
* 18636 127
= 31892 605
refl 31891
law 31894
subst 31893 17680 559 31729 31895
= 1 31892
spec 31736 17 31737
subst 31897 31891 31877 31898 31895
subst 31882 31891 31889 31896 31899
subst 31882 31889 31883 31890 31900
subst 31882 31883 31814 31888 31901
refl 31878
law 31903
subst 31881 31877 31814 31902 31904
* 24924 1
* 506 5816
= 31906 31907
spec 31844 558 31845
spec 31908 19972 31909
subst 31813 31878 31815 31905 31910
subst 31813 31815 31649 31876 31911
refl 31810
law 31913
subst 31812 31804 31649 31912 31914
+ 1 31807
= 31808 31916
= 31806 1
* 5 17951
* 17 5174
= 31920 70
refl 31919
law 31922
subst 31921 17951 17704 17958 31923
* 421 17
spec 31857 17 31858
* 17950 17
* 5188 127
= 31928 605
refl 31927
law 31930
subst 31929 17950 421 17964 31931
= 1 31928
spec 31870 17 31871
subst 31933 31927 31803 31934 31931
subst 31918 31927 31925 31932 31935
subst 31918 31925 31919 31926 31936
subst 31918 31919 31647 31924 31937
refl 31805
law 31939
subst 31917 31803 31647 31938 31940
subst 31809 31810 31650 31915 31941
* 31800 1
+ 3370 31906
= 31943 31944
* 10578 1
+ 5534 59
= 31946 31947
all 31948
spec 80 420 5746
spec 31949 24793 31950
spec 31945 19972 31951
subst 31802 31805 31650 31942 31952
* 30024 69
* 31800 896
= 31955 31943
refl 31954
law 31957
subst 31956 69 19972 19978 31958
= 30001 30209
= 29982 1
* 30213 420
* 31653 506
= 31963 1
+ 17603 21247
+ 17605 31676
= 31966 1
+ 420 21247
+ 506 31676
= 31969 3326
refl 31968
law 31971
subst 31970 21247 24793 31681 31972
+ 1 31676
= 31966 31974
refl 31965
law 31976
subst 31975 17603 420 17609 31977
subst 31967 31968 30024 31973 31978
spec 31755 420 31756
subst 31964 31965 30024 31979 31980
= 29982 17622
refl 29976
law 31983
subst 31982 696 30213 31794 31984
subst 31961 31962 30024 31981 31985
* 29976 69
refl 31987
law 31988
subst 31960 29976 30024 31986 31989
subst 30002 31954 31799 31959 31990
subst 30002 31799 31650 31953 31991
subst 30002 31650 30004 31798 31992
subst 30002 30004 30005 31646 31993
subst 30000 69 208 5746 31994
mp 29981 29997 31995
mp 29978 5746 31996
intro 31997
gen 31998
mp 29957 29975 31999
intro 32000
dne 32001
mp 29954 5746 32002
intro 32003
gen 32004
mp 10324 10325 32005
intro 32006
dne 32007
mp 29951 5746 32008
intro 32009
gen 32010
mp 10321 10322 32011
intro 32012
dne 32013
mp 29949 5746 32014
intro 32015
gen 32016
mp 10321 10322 32017
intro 32018
dne 32019
mp 29947 5746 32020
intro 32021
gen 32022
mp 1929 29944 32023
intro 32024
dne 32025
mp 3660 5746 32026
intro 32027
= 292 29946
imp 1620 206
imp 1698 1778
imp 32031 89
imp 32032 89
imp 1663 32033
imp 32034 89
imp 32035 89
imp 1628 32036
imp 32037 89
imp 32038 89
all 32039
imp 32040 89
imp 32041 89
all 32042
imp 32043 89
imp 32044 89
all 32045
imp 32046 89
imp 32047 89
all 32048
imp 32049 89
imp 1626 32050
imp 32051 89
imp 32030 32052
imp 32053 89
imp 32054 206
imp 1620 32055
imp 19857 206
= 25 420
imp 32058 89
all 32059
imp 32060 89
= 1240 724
imp 6001 1895
imp 32063 89
imp 32064 89
imp 32062 32065
imp 32066 89
imp 32067 89
all 32068
imp 32069 89
imp 32070 89
all 32071
imp 32072 89
imp 32073 89
all 32074
imp 32075 89
imp 32076 89
all 32077
imp 32078 89
imp 32061 32079
imp 32080 89
imp 32057 32081
imp 32082 89
imp 32083 206
imp 19857 32084
all 32085
spec 1920 127 5746
spec 32086 17 32087
spec 32056 5 32088
mp 1925 32089 5746
mp 2004 32090 5746
subst 262 5 0 32091 7810
* 281 0
* 1 304
= 32093 32094
imp 1808 206
imp 1845 1781
imp 32097 89
imp 32098 89
imp 1810 32099
imp 32100 89
imp 32101 89
all 32102
imp 32103 89
imp 32104 89
all 32105
imp 32106 89
imp 32107 89
all 32108
imp 32109 89
imp 32110 89
all 32111
imp 32112 89
imp 288 32113
imp 32114 89
imp 32096 32115
imp 32116 89
imp 32117 206
imp 1808 32118
= 9819 17
imp 32120 89
all 32121
imp 32122 89
imp 32123 206
= 25 501
imp 32125 89
all 32126
imp 32127 89
= 1240 1250
imp 9861 1895
imp 32130 89
imp 32131 89
imp 32129 32132
imp 32133 89
imp 32134 89
all 32135
imp 32136 89
imp 32137 89
all 32138
imp 32139 89
imp 32140 89
all 32141
imp 32142 89
imp 32143 89
all 32144
imp 32145 89
imp 32128 32146
imp 32147 89
imp 32124 32148
imp 32149 89
imp 32150 206
imp 32123 32151
all 32152
spec 1920 304 5746
spec 32153 183 32154
spec 32119 1 32155
= 1804 6
imp 32157 89
all 32158
imp 32159 89
imp 18305 32160
spec 190 304 5746
spec 32161 17 32162
mp 1925 32163 5746
mp 2137 32156 32164
mp 3657 32165 5746
subst 4901 1 0 32166 7228
= 32093 1
* 0 183
* 0 304
= 1 32170
= 32170 1
* 0 17838
spec 49 17838 5746
= 32170 48
refl 32169
law 32176
subst 32175 183 17838 18578 32177
subst 32172 32173 0 32174 32178
subst 32171 32169 0 32179 32177
* 18072 0
mul0 18072
law 32182
* 1 0
= 32093 32184
* 304 0
refl 32186
law 32187
subst 32185 304 18072 18125 32188
subst 32168 32181 0 32183 32189
subst 32168 0 32169 32180 32190
subst 32095 0 1 32167 32191
subst 32029 0 5 32092 32192
mp 3660 5746 32193
intro 32194
mp 29936 32028 32195
intro 32196
dne 32197
intro 32198
intro 32199
gen 32200
gen 32201
gen 32202
gen 32203
mp 3666 29935 32204
intro 32205
imp 4122 89
all 32207
spec 1238 127 5746
imp 11420 89
spec 25539 142 25540
mp 15228 32211 15266
= 0 17
spec 8954 17 8955
spec 27741 17 27742
mp 1277 32215 5746
mp 1021 32214 32216
subst 2889 17 0 5746 8418
mp 32213 32217 32218
intro 32219
= 82 0
* 69 0
= 32222 1
* 64 0
mul0 64
law 32225
= 32222 32184
refl 794
law 32228
subst 32227 59 64 25750 32229
subst 32223 32224 0 32226 32230
subst 32221 0 142 11468 32231
* 69 283
= 1 32233
imp 7888 3324
imp 6415 28982
imp 32236 89
imp 32237 89
imp 7894 32238
imp 32239 89
imp 32240 89
all 32241
imp 32242 89
imp 32243 89
all 32244
imp 32245 89
imp 32246 89
all 32247
imp 32248 89
imp 32249 89
all 32250
imp 32251 89
imp 7893 32252
imp 32253 89
imp 32235 32254
imp 32255 89
= 2468 506
= 5575 1673
imp 32258 89
all 32259
imp 32260 89
+ 1678 420
= 17 32262
imp 32263 89
all 32264
imp 32265 89
imp 32266 89
imp 32261 32267
imp 32268 89
imp 32269 89
imp 1670 32270
imp 32271 89
imp 32272 89
imp 415 32273
imp 32274 89
imp 32275 89
all 32276
imp 32277 89
imp 32278 89
all 32279
imp 32280 89
* 70 283
= 32282 127
imp 4122 32283
imp 1277 32284
imp 32281 32285
imp 32257 32286
imp 32256 32287
= 4567 558
= 1304 1638
imp 32290 89
all 32291
imp 32292 89
+ 1643 506
= 17 32294
imp 32295 89
all 32296
imp 32297 89
imp 32298 89
imp 32293 32299
imp 32300 89
imp 32301 89
imp 1635 32302
imp 32303 89
imp 32304 89
imp 415 32305
imp 32306 89
imp 32307 89
all 32308
imp 32309 89
imp 32310 89
all 32311
imp 32312 89
= 5606 142
imp 4211 32314
imp 1698 32315
imp 32313 32316
imp 32289 32317
imp 31382 32318
all 32319
= 2457 724
imp 5299 3840
imp 3838 32322
imp 6001 32323
imp 32321 32324
imp 31413 32325
all 32326
all 32327
imp 793 1393
imp 1391 32329
imp 1354 32330
imp 1317 32331
imp 31479 32332
all 32333
all 32334
all 32335
imp 11243 1309
imp 9592 1397
imp 32338 89
imp 32339 89
imp 9740 32340
imp 32341 89
imp 32342 89
imp 11249 32343
imp 32344 89
imp 32345 89
all 32346
imp 32347 89
imp 32348 89
all 32349
imp 32350 89
imp 32351 89
all 32352
imp 32353 89
imp 32354 89
all 32355
imp 32356 89
imp 11248 32357
imp 32358 89
imp 32337 32359
imp 32360 89
imp 6025 1603
imp 6415 32362
imp 7894 32363
imp 32361 32364
all 32365
all 32366
all 32367
all 32368
= 7549 420
imp 32370 89
all 32371
imp 32372 89
imp 32373 1309
= 1311 1326
imp 32375 89
all 32376
imp 32377 89
= 1316 5321
imp 11318 1400
imp 32380 89
imp 32381 89
imp 32379 32382
imp 32383 89
imp 32384 89
all 32385
imp 32386 89
imp 32387 89
all 32388
imp 32389 89
imp 32390 89
all 32391
imp 32392 89
imp 32393 89
all 32394
imp 32395 89
imp 32378 32396
imp 32397 89
imp 32374 32398
imp 32399 89
= 1240 1363
imp 7961 1604
imp 32401 32402
imp 32400 32403
all 32404
all 32405
all 32406
all 32407
all 32408
spec 1613 420 5746
spec 32409 283 32410
spec 32369 142 32411
spec 32336 127 32412
spec 32328 17 32413
spec 32320 5 32414
spec 32288 1 32415
mp 1421 32416 5746
mp 1241 32417 5746
mp 1277 32418 5746
mp 1301 32419 5746
mp 793 32420 5746
refl 1302
law 32422
subst 32234 1302 17 32421 32423
subst 14893 1302 0 32232 32424
mp 2283 32220 32425
intro 32426
subst 206 0 142 5746 25545
mp 1309 32427 32428
intro 32429
mp 32210 32212 32430
mp 11424 5746 32431
intro 32432
gen 32433
mp 10324 10325 32434
intro 32435
dne 32436
mp 907 5746 32437
intro 32438
gen 32439
mp 32208 32209 32440
intro 32441
dne 32442
mp 1021 5746 32443
intro 32444
gen 32445
mp 32208 32209 32446
intro 32447
dne 32448
mp 620 5746 32449
intro 32450
gen 32451
mp 921 5746 32452
intro 32453
dne 32454
intro 32455
intro 32456
gen 32457
gen 32458
gen 32459
mp 3635 32206 32460
intro 32461
= 13 0
mp 3611 5746 5746
intro 32464
intro 32465
mp 3613 5746 32466
intro 32467
dne 32468
mp 3605 32469 5746
subst 262 5 0 32470 7810
= 2 0
mp 3616 5746 5746
intro 32473
intro 32474
mp 3618 5746 32475
intro 32476
dne 32477
mp 3605 32478 5746
subst 4901 1 0 32479 7228
subst 32472 0 1 32480 15298
subst 32463 0 5 32471 32481
refl 8
law 32483
subst 5217 8 0 32482 32484
mp 3606 5746 5746
intro 32486
intro 32487
mp 3608 5746 32488
intro 32489
dne 32490
mp 3605 32491 5746
subst 14893 0 8 32485 32492
mp 3580 5746 32493
intro 32494
imp 24454 1309
imp 27413 24457
imp 32497 89
imp 32498 89
all 32499
imp 32500 89
imp 24463 5539
imp 5533 32502
imp 32503 89
imp 32501 32504
imp 32505 89
imp 32506 89
imp 32496 32507
imp 32508 89
imp 32509 89
imp 27398 32510
imp 32511 89
imp 32512 89
all 32513
imp 32514 89
imp 24767 5805
imp 32516 89
imp 32517 89
all 32518
imp 32519 89
imp 32520 24542
imp 32521 89
imp 32522 89
imp 11482 32523
imp 32524 89
imp 32525 89
imp 24751 32526
imp 32527 89
imp 32528 89
all 32529
imp 32530 89
imp 5693 16191
imp 32531 32532
imp 32515 32533
= 4916 0
imp 32535 3324
= 64 4414
imp 32537 89
imp 20794 32538
imp 32539 89
imp 32540 89
all 32541
imp 32542 89
imp 32535 89
imp 32544 5821
imp 5814 32545
imp 32546 89
imp 32543 32547
imp 32548 89
imp 32549 89
imp 32536 32550
imp 32551 89
imp 32552 89
imp 20780 32553
imp 32554 89
imp 32555 89
all 32556
imp 32557 89
imp 6130 2283
imp 5803 6147
imp 32560 89
imp 32561 89
all 32562
imp 32563 89
imp 32564 24601
imp 32565 89
imp 32566 89
imp 32559 32567
imp 32568 89
imp 32569 89
imp 5773 32570
imp 32571 89
imp 32572 89
all 32573
imp 32574 89
imp 21973 5805
imp 32576 89
imp 32577 89
all 32578
imp 32579 89
imp 32580 5824
imp 32581 89
imp 32582 89
imp 5187 32583
imp 32584 89
imp 32585 89
imp 21959 32586
imp 32587 89
imp 32588 89
all 32589
imp 32590 89
imp 32591 11593
imp 32575 32592
imp 32558 32593
all 32594
= 4414 0
imp 32596 2368
= 64 4908
imp 32598 89
imp 14809 32599
imp 32600 89
imp 32601 89
all 32602
imp 32603 89
imp 32596 89
imp 32605 6108
imp 5303 32606
imp 32607 89
imp 32604 32608
imp 32609 89
imp 32610 89
imp 32597 32611
imp 32612 89
imp 32613 89
imp 14795 32614
imp 32615 89
imp 32616 89
all 32617
imp 32618 89
imp 6304 2283
imp 14851 6321
imp 32621 89
imp 32622 89
all 32623
imp 32624 89
imp 32625 28328
imp 32626 89
imp 32627 89
imp 32620 32628
imp 32629 89
imp 32630 89
imp 14837 32631
imp 32632 89
imp 32633 89
all 32634
imp 32635 89
imp 6167 3580
imp 32636 32637
imp 32619 32638
all 32639
all 32640
imp 11765 2368
= 64 10424
imp 32643 89
imp 5407 32644
imp 32645 89
imp 32646 89
all 32647
imp 32648 89
imp 11766 5366
imp 5360 32650
imp 32651 89
imp 32649 32652
imp 32653 89
imp 32654 89
imp 32642 32655
imp 32656 89
imp 32657 89
imp 5393 32658
imp 32659 89
imp 32660 89
all 32661
imp 32662 89
imp 6559 2283
imp 5449 6576
imp 32665 89
imp 32666 89
all 32667
imp 32668 89
imp 6582 5366
imp 5360 32670
imp 32671 89
imp 32669 32672
imp 32673 89
imp 32674 89
imp 32664 32675
imp 32676 89
imp 32677 89
imp 5435 32678
imp 32679 89
imp 32680 89
all 32681
imp 32682 89
imp 27667 3580
imp 32683 32684
imp 32663 32685
all 32686
all 32687
all 32688
imp 207 32689
imp 3325 32690
imp 3323 32691
imp 25013 3580
imp 27719 32693
imp 27697 32694
all 32695
all 32696
all 32697
imp 207 32698
imp 3504 32699
imp 5767 32700
all 32701
spec 3591 283 5746
spec 32702 142 32703
spec 32692 127 32704
mp 3603 32705 5746
mp 2784 32706 5746
mp 2381 32707 5746
spec 32641 17 32708
spec 32595 5 32709
spec 32534 1 32710
mp 3604 5746 5746
intro 32712
intro 32713
mp 3608 5746 32714
intro 32715
dne 32716
mp 3603 32717 5746
mp 3526 32711 32718
mp 3610 5746 5746
intro 32720
intro 32721
mp 3613 5746 32722
intro 32723
dne 32724
mp 3603 32725 5746
mp 3548 32719 32726
mp 3615 5746 5746
intro 32728
intro 32729
mp 3618 5746 32730
intro 32731
dne 32732
mp 3603 32733 5746
mp 3579 32727 32734
mp 3580 5746 32735
intro 32736
mp 3605 32495 32737
intro 32738
dne 32739
intro 32740
intro 32741
intro 32742
gen 32743
gen 32744
gen 32745
intro 32746
intro 32747
gen 32748
gen 32749
gen 32750
mp 3630 32462 32751
intro 32752
imp 5650 3529
imp 32754 89
imp 32755 89
all 32756
imp 32757 89
imp 32758 5682
imp 32759 89
imp 32760 89
imp 3527 32761
imp 32762 89
imp 32763 89
imp 5636 32764
imp 32765 89
imp 32766 89
all 32767
imp 32596 1621
imp 6145 32599
imp 32770 89
imp 32771 89
all 32772
imp 32773 89
imp 32774 32608
imp 32775 89
imp 32776 89
imp 32769 32777
imp 32778 89
imp 32779 89
imp 6129 32780
imp 32781 89
imp 32782 89
all 32783
imp 32784 89
= 1 669
imp 32785 32786
imp 5509 3424
imp 24454 3424
imp 3433 5246
all 32790
all 32791
imp 32792 3454
imp 32793 89
imp 32794 89
imp 415 32795
imp 32796 89
imp 32797 89
all 32798
imp 32799 89
imp 32800 89
all 32801
imp 32802 89
= 3466 4916
imp 32804 89
imp 32803 32805
imp 32806 89
imp 32807 89
all 32808
imp 32809 89
= 5534 69
imp 32811 89
all 32812
imp 32813 89
imp 32814 89
imp 24463 32815
imp 5533 32816
imp 32817 89
imp 32810 32818
imp 32819 89
imp 32820 89
imp 32789 32821
imp 32822 89
imp 32823 89
imp 32788 32824
imp 32825 89
imp 5772 15078
imp 32535 15078
imp 3873 5789
all 32829
all 32830
imp 32831 3894
imp 32832 89
imp 32833 89
imp 415 32834
imp 32835 89
imp 32836 89
all 32837
imp 32838 89
imp 32839 89
all 32840
imp 32841 89
imp 32842 32538
imp 32843 89
imp 32844 89
all 32845
imp 32846 89
imp 32847 32547
imp 32848 89
imp 32849 89
imp 32828 32850
imp 32851 89
imp 32852 89
imp 32827 32853
imp 32854 89
= 4908 0
imp 32856 1621
= 64 4405
imp 32858 89
imp 6319 32859
imp 32860 89
imp 32861 89
all 32862
imp 32863 89
imp 32856 89
imp 32865 5366
imp 5360 32866
imp 32867 89
imp 32864 32868
imp 32869 89
imp 32870 89
imp 32857 32871
imp 32872 89
imp 32873 89
imp 6303 32874
imp 32875 89
imp 32876 89
all 32877
imp 32878 89
imp 32879 15282
all 32880
imp 32855 32881
= 4405 0
imp 32883 1621
= 64 21527
imp 32885 89
imp 6574 32886
imp 32887 89
imp 32888 89
all 32889
imp 32890 89
imp 32883 89
imp 32892 6537
imp 6531 32893
imp 32894 89
imp 32891 32895
imp 32896 89
imp 32897 89
imp 32884 32898
imp 32899 89
imp 32900 89
imp 6558 32901
imp 32902 89
imp 32903 89
all 32904
imp 32905 89
imp 32906 262
all 32907
imp 32782 32908
all 32909
imp 6319 2316
imp 32911 89
imp 32912 89
all 32913
imp 32914 89
imp 2326 5366
imp 5360 32916
imp 32917 89
imp 32915 32918
imp 32919 89
imp 32920 89
imp 2284 32921
imp 32922 89
imp 32923 89
imp 6303 32924
imp 32925 89
imp 10344 262
all 32927
imp 32926 32928
all 32929
all 32930
spec 2858 506 5746
spec 32931 3467 32932
spec 32910 246 32933
spec 32882 59 32934
imp 24767 25048
imp 32936 89
imp 32937 89
all 32938
imp 32939 89
imp 32940 25061
imp 32941 89
imp 32942 89
imp 11482 32943
imp 32944 89
imp 32945 89
imp 24751 32946
imp 32947 89
imp 20536 25097
imp 32949 89
imp 32950 89
all 32951
imp 32952 89
imp 32953 25110
imp 32954 89
imp 32955 89
imp 14564 32956
imp 32957 89
imp 32958 89
imp 20522 32959
imp 32960 89
imp 5856 5805
imp 32962 89
imp 32963 89
all 32964
imp 32965 89
imp 32966 5824
imp 32967 89
imp 32968 89
imp 11482 32969
imp 32970 89
imp 32971 89
imp 5842 32972
imp 32973 89
* 1 163
= 32975 4414
imp 32976 89
imp 32842 32977
imp 32978 89
imp 32979 89
all 32980
imp 32981 89
= 5816 163
imp 32983 89
all 32984
imp 32985 89
imp 32986 89
imp 32544 32987
imp 5814 32988
imp 32989 89
imp 32982 32990
imp 32991 89
imp 32992 89
imp 32828 32993
imp 32994 89
imp 32995 89
imp 32827 32996
imp 32997 89
imp 32974 32998
imp 32961 32999
imp 5815 33000
imp 6153 33001
imp 6060 33002
imp 6304 3324
= 2659 724
imp 33005 89
imp 21801 33006
imp 33007 89
imp 33008 89
all 33009
imp 33010 89
= 6103 17
imp 33012 89
all 33013
imp 33014 89
imp 33015 89
imp 6327 33016
imp 5303 33017
imp 33018 89
imp 33011 33019
imp 33020 89
imp 33021 89
imp 33004 33022
imp 33023 89
imp 33024 89
imp 21787 33025
imp 33026 89
imp 6097 6147
imp 33028 89
imp 33029 89
all 33030
imp 33031 89
imp 33032 6156
imp 33033 89
imp 33034 89
imp 14564 33035
imp 33036 89
imp 33037 89
imp 6066 33038
imp 33039 89
= 1846 0
imp 6065 33041
imp 32596 33041
imp 28894 6083
all 33044
all 33045
= 444 28900
imp 33047 89
all 33048
imp 33049 89
+ 28905 127
= 17 33051
imp 33052 89
all 33053
imp 33054 89
imp 33055 89
imp 33050 33056
imp 33057 89
imp 33058 89
imp 33046 33059
imp 33060 89
imp 33061 89
imp 415 33062
imp 33063 89
imp 33064 89
all 33065
imp 33066 89
imp 33067 89
all 33068
imp 33069 89
= 3466 4908
imp 33071 89
imp 33070 33072
imp 33073 89
imp 33074 89
all 33075
imp 33076 89
= 6103 69
imp 33078 89
all 33079
imp 33080 89
imp 33081 89
imp 32605 33082
imp 5303 33083
imp 33084 89
imp 33077 33085
imp 33086 89
imp 33087 89
imp 33043 33088
imp 33089 89
imp 33090 89
imp 33042 33091
imp 33092 89
imp 33040 33093
imp 33027 33094
imp 6153 33095
imp 6327 33096
imp 5314 33097
all 33098
imp 5319 5168
imp 6559 5168
imp 1667 5337
all 33102
all 33103
imp 33104 6853
imp 33105 89
imp 33106 89
imp 415 33107
imp 33108 89
imp 33109 89
all 33110
imp 33111 89
imp 33112 89
all 33113
imp 33114 89
= 2659 671
imp 33116 89
imp 33115 33117
imp 33118 89
imp 33119 89
all 33120
imp 33121 89
= 5361 17
imp 33123 89
all 33124
imp 33125 89
imp 33126 89
imp 6582 33127
imp 5360 33128
imp 33129 89
imp 33122 33130
imp 33131 89
imp 33132 89
imp 33101 33133
imp 33134 89
imp 33135 89
imp 33100 33136
imp 33137 89
imp 5449 6321
imp 33139 89
imp 33140 89
all 33141
imp 33142 89
imp 33143 6330
imp 33144 89
imp 33145 89
imp 32620 33146
imp 33147 89
imp 33148 89
imp 5435 33149
imp 33150 89
= 15239 0
imp 5319 33152
imp 32856 33152
+ 1363 558
= 184 33155
imp 33156 89
all 33157
imp 33158 89
imp 33159 5337
all 33160
all 33161
+ 671 420
s 33163
* 33164 5
s 33165
= 444 33166
imp 33167 89
all 33168
imp 33169 89
* 1 33166
+ 33171 127
= 17 33172
imp 33173 89
all 33174
imp 33175 89
imp 33176 89
imp 33170 33177
imp 33178 89
imp 33179 89
imp 33162 33180
imp 33181 89
imp 33182 89
imp 415 33183
imp 33184 89
imp 33185 89
all 33186
imp 33187 89
imp 33188 89
all 33189
imp 33190 89
= 3466 4405
imp 33192 89
imp 33191 33193
imp 33194 89
imp 33195 89
all 33196
imp 33197 89
= 5361 69
imp 33199 89
all 33200
imp 33201 89
imp 33202 89
imp 32865 33203
imp 5360 33204
imp 33205 89
imp 33198 33206
imp 33207 89
imp 33208 89
imp 33154 33209
imp 33210 89
imp 33211 89
imp 33153 33212
imp 33213 89
imp 33151 33214
imp 33138 33215
imp 6327 33216
imp 6582 33217
imp 6486 33218
all 33219
all 33220
imp 6790 2368
= 2659 1242
imp 33223 89
imp 20676 33224
imp 33225 89
imp 33226 89
all 33227
imp 33228 89
= 6532 17
imp 33230 89
all 33231
imp 33232 89
imp 33233 89
imp 6813 33234
imp 6531 33235
imp 33236 89
imp 33229 33237
imp 33238 89
imp 33239 89
imp 33222 33240
imp 33241 89
imp 33242 89
imp 20662 33243
imp 33244 89
imp 6522 6576
imp 33246 89
imp 33247 89
all 33248
imp 33249 89
imp 33250 6585
imp 33251 89
imp 33252 89
imp 32664 33253
imp 33254 89
imp 33255 89
imp 6492 33256
imp 33257 89
imp 6491 3424
imp 32883 3424
imp 3433 6508
all 33261
all 33262
imp 33263 3454
imp 33264 89
imp 33265 89
imp 415 33266
imp 33267 89
imp 33268 89
all 33269
imp 33270 89
imp 33271 89
all 33272
imp 33273 89
= 3466 21527
imp 33275 89
imp 33274 33276
imp 33277 89
imp 33278 89
all 33279
imp 33280 89
= 6532 69
imp 33282 89
all 33283
imp 33284 89
imp 33285 89
imp 32892 33286
imp 6531 33287
imp 33288 89
imp 33281 33289
imp 33290 89
imp 33291 89
imp 33260 33292
imp 33293 89
imp 33294 89
imp 33259 33295
imp 33296 89
imp 33258 33297
imp 33245 33298
imp 6582 33299
imp 6813 33300
imp 6717 33301
all 33302
all 33303
all 33304
= 2659 1363
imp 33306 89
imp 21098 33307
imp 33308 89
imp 33309 89
all 33310
imp 33311 89
= 6763 17
imp 33313 89
all 33314
imp 33315 89
imp 33316 89
imp 7583 33317
imp 6762 33318
imp 33319 89
imp 33312 33320
imp 33321 89
imp 33322 89
imp 8448 33323
imp 33324 89
imp 33325 89
imp 21084 33326
imp 33327 89
imp 6753 2819
imp 33329 89
imp 33330 89
all 33331
imp 33332 89
imp 33333 10333
imp 33334 89
imp 33335 89
imp 3388 33336
imp 33337 89
imp 33338 89
imp 6723 33339
imp 33340 89
imp 6722 3424
= 26496 0
imp 33343 3424
imp 3433 6739
all 33345
all 33346
imp 33347 3454
imp 33348 89
imp 33349 89
imp 415 33350
imp 33351 89
imp 33352 89
all 33353
imp 33354 89
imp 33355 89
all 33356
imp 33357 89
* 1363 283
= 3466 33359
imp 33360 89
imp 33358 33361
imp 33362 89
imp 33363 89
all 33364
imp 33365 89
imp 33343 89
= 6763 69
imp 33368 89
all 33369
imp 33370 89
imp 33371 89
imp 33367 33372
imp 6762 33373
imp 33374 89
imp 33366 33375
imp 33376 89
imp 33377 89
imp 33344 33378
imp 33379 89
imp 33380 89
imp 33342 33381
imp 33382 89
imp 33341 33383
imp 33328 33384
imp 2784 33385
imp 7583 33386
imp 6934 33387
all 33388
all 33389
all 33390
all 33391
imp 7827 3364
imp 33393 89
imp 33394 89
all 33395
imp 33396 89
= 6981 17
imp 33398 89
all 33399
imp 33400 89
imp 33401 89
imp 3325 33402
imp 6980 33403
imp 33404 89
imp 33397 33405
imp 33406 89
imp 33407 89
imp 3332 33408
imp 33409 89
imp 33410 89
imp 7813 33411
imp 33412 89
imp 6971 2819
imp 33414 89
imp 33415 89
all 33416
imp 33417 89
imp 33418 7835
imp 33419 89
imp 33420 89
imp 3388 33421
imp 33422 89
imp 33423 89
imp 6940 33424
imp 33425 89
imp 6939 3424
imp 3433 6957
all 33428
all 33429
imp 33430 3454
imp 33431 89
imp 33432 89
imp 415 33433
imp 33434 89
imp 33435 89
all 33436
imp 33437 89
imp 33438 89
all 33439
imp 33440 89
imp 33441 3469
imp 33442 89
imp 33443 89
all 33444
imp 33445 89
= 6981 69
imp 33447 89
all 33448
imp 33449 89
imp 33450 89
imp 3475 33451
imp 6980 33452
imp 33453 89
imp 33446 33454
imp 33455 89
imp 33456 89
imp 3428 33457
imp 33458 89
imp 33459 89
imp 33427 33460
imp 33461 89
imp 33426 33462
imp 33413 33463
imp 2784 33464
imp 3325 33465
imp 7084 33466
all 33467
all 33468
all 33469
all 33470
all 33471
spec 3502 506 5746
spec 33472 420 33473
spec 33392 283 33474
spec 33305 127 33475
spec 33221 17 33476
spec 33099 5 33477
spec 33003 1 33478
mp 5767 33479 5746
mp 5815 33480 5746
mp 3325 33481 5746
mp 32948 33482 5746
mp 32766 33483 5746
mp 32826 32935 33484
spec 32787 142 33485
mp 32558 33486 5746
mp 15434 5746 33487
intro 33488
gen 33489
mp 32768 5746 33490
intro 33491
dne 33492
mp 12909 5746 33493
intro 33494
gen 33495
mp 3547 5746 33496
intro 33497
dne 33498
intro 33499
intro 33500
intro 33501
gen 33502
gen 33503
gen 33504
intro 33505
intro 33506
intro 33507
gen 33508
gen 33509
gen 33510
mp 3592 32753 33511
intro 33512
imp 5509 15078
imp 24454 15078
imp 3873 5246
all 33516
all 33517
imp 33518 3894
imp 33519 89
imp 33520 89
imp 415 33521
imp 33522 89
imp 33523 89
all 33524
imp 33525 89
imp 33526 89
all 33527
imp 33528 89
= 30209 4916
imp 33530 89
imp 33529 33531
imp 33532 89
imp 33533 89
all 33534
imp 33535 89
= 5534 896
imp 33537 89
all 33538
imp 33539 89
imp 33540 89
imp 24463 33541
imp 5533 33542
imp 33543 89
imp 33536 33544
imp 33545 89
imp 33546 89
imp 33515 33547
imp 33548 89
imp 33549 89
imp 33514 33550
imp 33551 89
imp 24767 3364
imp 33553 89
imp 33554 89
all 33555
imp 33556 89
imp 3325 25058
imp 5533 33558
imp 33559 89
imp 33557 33560
imp 33561 89
imp 33562 89
imp 3332 33563
imp 33564 89
imp 33565 89
imp 24751 33566
imp 33567 89
imp 5772 33041
imp 32535 33041
imp 28894 5789
all 33571
all 33572
imp 33573 33059
imp 33574 89
imp 33575 89
imp 415 33576
imp 33577 89
imp 33578 89
all 33579
imp 33580 89
imp 33581 89
all 33582
imp 33583 89
* 1 3100
= 33585 4414
imp 33586 89
imp 33584 33587
imp 33588 89
imp 33589 89
all 33590
imp 33591 89
= 5816 3100
imp 33593 89
all 33594
imp 33595 89
imp 33596 89
imp 32544 33597
imp 5814 33598
imp 33599 89
imp 33592 33600
imp 33601 89
imp 33602 89
imp 33570 33603
imp 33604 89
imp 33605 89
imp 33569 33606
imp 33607 89
= 6061 5
imp 33609 89
all 33610
imp 33611 89
imp 33612 4900
imp 5303 33613
spec 25501 558 25502
spec 33614 51 33615
mp 5814 5746 5746
intro 33617
intro 33618
mp 6059 5746 33619
intro 33620
dne 33621
mp 5814 33616 33622
mp 5772 33623 5746
mp 25491 25492 33624
intro 33625
dne 33626
intro 33627
mp 33569 5746 33628
= 0 4916
= 267 4414
imp 33631 89
all 33632
imp 33633 89
spec 8954 4916 8955
= 267 18649
imp 33636 89
all 33637
imp 33638 89
imp 271 33639
imp 9529 33640
spec 627 506 5746
spec 33641 420 33642
= 0 506
imp 33644 89
= 2 558
imp 33646 89
all 33647
imp 33648 89
spec 25539 506 25540
spec 112 506 5746
mp 33649 33650 33651
subst 206 0 506 5746 25545
mp 6130 5746 33653
intro 33654
mp 33645 33652 33655
mp 18348 33643 33656
= 0 420
imp 33658 89
= 2 506
imp 33660 89
all 33661
imp 33662 89
spec 25539 420 25540
spec 112 420 5746
mp 33663 33664 33665
subst 206 0 420 5746 25545
mp 5168 5746 33667
intro 33668
mp 33659 33666 33669
mp 5167 33657 33670
mp 33634 33635 33671
= 1 4414
refl 4916
law 33674
subst 33673 4916 0 5746 33675
mp 33630 33672 33676
intro 33677
mp 32535 33678 5746
intro 33679
dne 33680
intro 33681
mp 33570 5746 33682
= 25594 3880
imp 33684 89
all 33685
imp 33686 89
+ 3885 3100
= 17 33688
imp 33689 89
all 33690
imp 33691 89
imp 33692 89
imp 33687 33693
imp 33694 89
imp 33695 89
imp 33518 33696
imp 33697 89
imp 33698 89
imp 415 33699
imp 33700 89
imp 33701 89
all 33702
imp 33703 89
imp 33704 89
all 33705
imp 33706 89
* 59 896
= 33708 4916
imp 33709 89
imp 33707 33710
imp 33711 89
spec 33590 59 5746
= 2467 28900
imp 33714 89
all 33715
imp 33716 89
+ 28905 2465
= 17 33718
imp 33719 89
all 33720
imp 33721 89
imp 33722 89
imp 33717 33723
imp 33724 89
imp 33725 89
imp 33573 33726
imp 33727 89
imp 33728 89
imp 415 33729
imp 33730 89
imp 33731 89
all 33732
imp 33733 89
imp 33734 89
all 33735
imp 33736 89
imp 20536 33737
imp 25663 6083
all 33739
all 33740
s 30058
+ 33742 1
= 33743 25670
imp 33744 89
all 33745
imp 33746 89
+ 25675 30058
= 17 33748
imp 33749 89
all 33750
imp 33751 89
imp 33752 89
imp 33747 33753
imp 33754 89
imp 33755 89
imp 33741 33756
imp 33757 89
imp 33758 89
imp 415 33759
imp 33760 89
imp 33761 89
all 33762
imp 33763 89
imp 33764 89
all 33765
imp 33766 89
imp 15384 33767
all 33768
imp 27402 1290
imp 33770 89
imp 33771 89
imp 415 33772
imp 33773 89
imp 33774 89
all 33775
imp 33776 89
imp 33777 89
all 33778
imp 33779 89
+ 1326 420
= 184 33781
imp 33782 89
all 33783
imp 33784 89
imp 33785 5337
all 33786
all 33787
+ 1242 142
s 33789
* 33790 5
s 33791
= 2467 33792
imp 33793 89
all 33794
imp 33795 89
* 1 33792
+ 33797 2465
= 17 33798
imp 33799 89
all 33800
imp 33801 89
imp 33802 89
imp 33796 33803
imp 33804 89
imp 33805 89
imp 33788 33806
imp 33807 89
imp 33808 89
imp 415 33809
imp 33810 89
imp 33811 89
all 33812
imp 33813 89
imp 33814 89
all 33815
imp 33816 89
imp 15416 33817
all 33818
all 33819
imp 20794 33820
imp 632 6508
all 33822
all 33823
imp 33824 650
imp 33825 89
imp 33826 89
imp 415 33827
imp 33828 89
imp 33829 89
all 33830
imp 33831 89
imp 33832 89
all 33833
imp 33834 89
imp 2461 6508
all 33836
all 33837
imp 33838 2485
imp 33839 89
imp 33840 89
imp 415 33841
imp 33842 89
imp 33843 89
all 33844
imp 33845 89
imp 33846 89
all 33847
imp 33848 89
imp 33835 33849
all 33850
all 33851
imp 15384 33852
all 33853
spec 2502 558 5746
spec 33854 283 33855
spec 33821 5 33856
mp 33780 33857 5746
spec 33769 142 33858
spec 33738 1 33859
mp 24767 33860 5746
mp 33707 5746 33861
* 69 3100
= 33863 1
* 5146 2659
* 3223 5146
= 33866 1
* 506 2659
* 558 5146
= 33869 5534
refl 33868
law 33871
subst 33870 2659 420 5746 33872
= 33866 25736
refl 33865
law 33875
subst 33874 5146 506 5746 33876
subst 33867 33868 4916 33873 33877
* 1 29426
= 1 33866
* 1 3228
* 5 33881
* 5 24713
* 17 33883
= 33884 1
* 64 3228
spec 25741 3228 25743
* 59 3228
* 69 24713
* 1 24713
= 33889 33890
refl 33888
law 33892
subst 33891 59 64 25750 33893
= 1 33889
spec 84 3228 25760
subst 33895 33888 33882 33896 33893
subst 33885 33888 33886 33894 33897
subst 33885 33886 33879 33887 33898
* 127 2659
* 5 33900
* 142 5146
* 17 33902
= 33903 70
= 33902 1
* 5 3100
= 33906 59
refl 30209
law 33908
subst 33907 896 3228 26101 33909
* 605 17
* 25730 1
* 5 2327
= 33912 33913
spec 85 127 25742
spec 33914 17 33915
* 842 17
* 3006 127
= 33918 605
spec 19397 1 19398
refl 33917
law 33921
subst 33919 842 605 33920 33922
= 1 33918
* 2974 1
* 283 59
= 33925 33926
all 33927
spec 86 127 5746
spec 33928 1 33929
spec 29456 17 33930
subst 33924 33917 33900 33931 33922
subst 33905 33917 33911 33923 33932
subst 33905 33911 30209 33916 33933
subst 33905 30209 33881 33910 33934
refl 33901
law 33936
subst 33904 33900 33881 33935 33937
* 3223 1
* 17 2327
= 33939 33940
spec 25758 127 25759
spec 33941 2659 33942
subst 33867 33901 33882 33938 33943
subst 33867 33882 33879 33899 33944
subst 33880 33865 33879 33945 33876
* 64 896
* 19972 3100
= 33948 25739
refl 33947
law 33950
subst 33949 896 3228 26101 33951
= 33863 33585
refl 33708
law 33954
subst 33953 59 64 25750 33955
subst 33864 33947 33886 33952 33956
subst 33864 33886 33879 33887 33957
subst 33864 33879 33865 33946 33958
subst 33864 33865 4916 33878 33959
mp 33709 33862 33960
intro 33961
mp 33712 33713 33962
intro 33963
mp 33592 5746 33964
= 5816 142
imp 33966 89
all 33967
imp 33968 89
imp 33969 89
= 6103 283
imp 33971 89
all 33972
imp 33973 89
imp 33974 89
= 6103 2974
imp 33976 89
all 33977
imp 33978 89
imp 33979 89
imp 6108 33980
imp 33975 33981
imp 5314 33982
imp 5366 33203
imp 33127 33984
imp 6486 33985
all 33986
spec 3307 558 5746
spec 33987 127 33988
spec 33983 17 33989
mp 6060 33990 5746
= 4556 558
imp 33992 89
imp 20794 33993
imp 33994 89
imp 33995 89
all 33996
imp 33997 89
imp 6153 33970
imp 5814 33999
imp 34000 89
imp 33998 34001
imp 34002 89
imp 34003 89
imp 21246 34004
imp 34005 89
imp 34006 89
imp 20780 34007
imp 34008 89
imp 6304 5168
imp 20873 6321
imp 34011 89
imp 34012 89
all 34013
imp 34014 89
imp 34015 28328
imp 34016 89
imp 34017 89
imp 34010 34018
imp 34019 89
imp 34020 89
imp 20859 34021
imp 34022 89
imp 34023 28327
imp 6319 6576
imp 34025 89
imp 34026 89
all 34027
imp 34028 89
imp 34029 32672
imp 34030 89
imp 34031 89
imp 6560 34032
imp 34033 89
imp 34034 89
imp 6303 34035
imp 34036 89
imp 34037 32671
all 34038
imp 7365 7356
all 34040
all 34041
spec 2699 558 5746
spec 34042 506 34043
spec 34039 283 34044
spec 34024 127 34045
mp 34009 34046 5746
mp 5814 34047 33622
mp 6153 34048 5746
mp 33970 33991 34049
imp 20536 28706
imp 34051 89
imp 34052 89
all 34053
imp 34054 89
imp 5815 25107
imp 5814 34056
imp 34057 89
imp 34055 34058
imp 34059 89
imp 34060 89
imp 21234 34061
imp 34062 89
imp 34063 89
imp 20522 34064
imp 34065 89
imp 21801 6147
imp 34067 89
imp 34068 89
all 34069
imp 34070 89
imp 34071 6156
imp 34072 89
imp 34073 89
imp 21246 34074
imp 34075 89
imp 34076 89
imp 21787 34077
imp 34078 89
imp 34079 6155
imp 6338 6329
all 34081
spec 34042 420 34043
spec 34082 142 34083
spec 34080 17 34084
mp 34066 34085 5746
mp 5814 34086 33622
mp 5815 34087 5746
mp 25107 34050 34088
intro 34089
intro 34090
mp 33599 33965 34091
intro 34092
mp 33602 33683 34093
intro 34094
mp 33605 33629 34095
intro 34096
intro 34097
mp 3363 5746 5746
intro 34099
intro 34100
mp 33553 5746 34101
intro 34102
dne 34103
mp 3363 34098 34104
intro 34105
mp 24767 5746 5746
intro 34107
intro 34108
mp 33553 5746 34109
intro 34110
dne 34111
mp 24767 34106 34112
intro 34113
mp 33554 34114 5746
mp 33608 5746 34115
intro 34116
gen 34117
mp 33556 5746 34118
intro 34119
dne 34120
intro 34121
mp 33559 5746 5746
intro 34123
intro 34124
mp 33561 5746 34125
intro 34126
dne 34127
mp 33559 34122 34128
intro 34129
mp 33557 5746 5746
intro 34131
intro 34132
mp 33561 5746 34133
intro 34134
dne 34135
mp 33557 34130 34136
intro 34137
mp 33562 5746 5746
intro 34139
intro 34140
mp 33564 5746 34141
intro 34142
dne 34143
mp 33562 34138 34144
intro 34145
mp 3332 5746 5746
intro 34147
intro 34148
mp 33564 5746 34149
intro 34150
dne 34151
mp 3332 34146 34152
intro 34153
mp 33565 5746 5746
intro 34155
intro 34156
mp 33567 5746 34157
intro 34158
dne 34159
mp 33565 34154 34160
intro 34161
mp 24751 5746 5746
intro 34163
intro 34164
mp 33567 5746 34165
intro 34166
dne 34167
mp 24751 34162 34168
intro 34169
mp 33568 34170 5746
intro 34171
mp 3365 5746 34101
intro 34173
dne 34174
mp 3363 34172 34175
intro 34176
mp 3362 5746 5746
intro 34178
intro 34179
mp 3365 5746 34180
intro 34181
dne 34182
mp 3362 34177 34183
intro 34184
mp 3366 34185 5746
mp 33552 5746 34186
intro 34187
gen 34188
mp 3368 5746 34189
intro 34190
dne 34191
intro 34192
mp 3377 5746 5746
intro 34194
intro 34195
mp 3379 5746 34196
intro 34197
dne 34198
mp 3377 34193 34199
intro 34200
mp 3369 5746 5746
intro 34202
intro 34203
mp 3379 5746 34204
intro 34205
dne 34206
mp 3369 34201 34207
intro 34208
mp 3380 5746 5746
intro 34210
intro 34211
mp 3382 5746 34212
intro 34213
dne 34214
mp 3380 34209 34215
intro 34216
mp 3382 5746 34149
intro 34218
dne 34219
mp 3332 34217 34220
intro 34221
mp 3383 5746 5746
intro 34223
intro 34224
mp 3385 5746 34225
intro 34226
dne 34227
mp 3383 34222 34228
intro 34229
mp 3331 5746 5746
intro 34231
intro 34232
mp 3385 5746 34233
intro 34234
dne 34235
mp 3331 34230 34236
intro 34237
mp 3386 34238 5746
intro 34239
intro 34240
intro 34241
intro 34242
intro 34243
gen 34244
gen 34245
gen 34246
gen 34247
gen 34248
gen 34249
gen 34250
mp 3503 33513 34251
intro 34252
imp 850 2385
imp 2385 850
imp 34255 89
imp 34254 34256
imp 1025 3267
all 34258
imp 915 469
imp 872 34260
all 34261
= 59 161
imp 34263 89
all 34264
imp 34265 89
imp 34266 872
imp 872 34266
imp 34268 89
imp 34267 34269
imp 34270 89
imp 34262 34271
all 34272
spec 3293 5 5746
spec 34273 1 34274
spec 3291 17 34275
mp 3747 5746 5746
intro 34277
intro 34278
mp 3749 5746 34279
intro 34280
dne 34281
spec 3746 1 34282
mp 1025 34283 5746
mp 2356 34284 5746
subst 1025 1 127 34285 5746
mp 3032 5746 34286
intro 34287
dne 34288
intro 34289
intro 34290
gen 34291
mp 34259 34276 34292
mp 34254 5746 5746
intro 34294
intro 34295
mp 34257 34293 34296
intro 34297
dne 34298
mp 850 34299 5746
mp 2385 5746 34300
intro 34301
intro 34302
intro 34303
intro 34304
gen 34305
gen 34306
gen 34307
mp 3308 34253 34308
intro 34309
imp 3232 872
imp 872 3232
imp 34312 89
imp 34311 34313
= 59 24713
imp 34315 89
all 34316
imp 34317 89
imp 34318 959
imp 959 34318
imp 34320 89
imp 34319 34321
imp 34322 89
imp 34262 34323
imp 34266 1025
imp 1025 34266
imp 34326 89
imp 34325 34327
imp 34328 89
imp 3269 34329
all 34330
spec 3281 5 5746
spec 34331 17 34332
spec 34324 1 34333
mp 3285 34334 5746
mp 34311 5746 5746
intro 34336
intro 34337
mp 34314 34335 34338
intro 34339
dne 34340
subst 2420 69 19972 19978 5746
mp 3232 34341 34342
intro 34343
mp 3286 5746 34344
= 1 896
subst 34346 69 19972 19978 27214
= 70 163
imp 34348 89
all 34349
imp 34350 89
imp 27250 34351
spec 853 1 5746
spec 852 5 34353
spec 34352 17 34354
mp 872 34355 5746
subst 2420 19972 69 34347 34356
intro 34357
mp 3287 34345 34358
intro 34359
intro 34360
gen 34361
gen 34362
gen 34363
mp 3294 34310 34364
intro 34365
= 59 163
imp 34367 89
all 34368
imp 34369 89
imp 959 3254
imp 872 34371
all 34372
imp 34373 89
imp 3250 34374
imp 34375 89
imp 34376 89
imp 97 34377
imp 34378 89
= 55 127
imp 34380 89
all 34381
imp 34382 89
imp 1025 3254
imp 959 34384
all 34385
imp 34386 89
imp 34383 34387
imp 34388 89
imp 34389 89
imp 3250 34390
imp 34391 89
= 59 3100
imp 34393 89
all 34394
imp 34395 89
= 59 19546
imp 34397 89
all 34398
imp 34399 89
imp 34396 34400
imp 34266 34401
imp 34392 34402
= 55 142
imp 34404 89
all 34405
imp 34406 89
imp 915 3254
imp 1025 34408
all 34409
imp 34410 89
imp 34407 34411
imp 34412 89
imp 34413 89
imp 34383 34414
imp 34415 89
= 59 20082
imp 34417 89
all 34418
imp 34419 89
imp 3227 34420
imp 3232 34421
imp 34416 34422
all 34423
imp 3208 1025
imp 915 34425
all 34426
imp 34427 89
imp 3200 34428
imp 34429 89
imp 34430 89
imp 3204 34431
imp 34432 89
imp 3222 3232
imp 3227 34434
imp 34433 34435
all 34436
all 34437
spec 3239 1 5746
spec 3238 5 34439
spec 34438 51 34440
spec 34424 17 34441
spec 34403 1 34442
spec 3265 1 5746
spec 3264 5 34444
mp 3269 34445 5746
mp 34379 34443 34446
= 2659 70
spec 34368 17 5746
spec 19976 1 19977
subst 29918 70 2659 34450 29915
mp 34448 34449 34451
intro 34452
mp 34370 34447 34453
mp 3273 34454 5746
subst 2420 20082 17 20092 34455
intro 34456
mp 3274 5746 34457
= 70 142
imp 34459 89
all 34460
imp 34461 89
= 70 3006
imp 34463 89
all 34464
imp 34465 89
imp 34462 34466
spec 852 17 34353
spec 34467 5 34468
mp 959 34469 5746
intro 34470
mp 3275 34458 34471
intro 34472
intro 34473
gen 34474
gen 34475
gen 34476
mp 3282 34366 34477
intro 34478
spec 97 5 5746
mp 3250 5746 34480
mp 97 5746 29792
spec 3242 1 5746
spec 3241 51 34483
spec 34258 1 5746
mp 959 34485 5746
mp 872 34486 5746
mp 469 34484 34487
intro 34488
intro 34489
gen 34490
mp 3257 34482 34491
intro 34492
mp 3260 34481 34493
intro 34494
intro 34495
gen 34496
gen 34497
mp 3266 34479 34498
intro 34499
spec 92 5 5746
subst 2385 5 1 5746 34501
intro 34502
gen 34503
gen 34504
mp 3243 34500 34505
intro 34506
= 59 24509
imp 34508 89
all 34509
imp 34510 89
= 59 2247
imp 34512 89
all 34513
imp 34514 89
= 59 24512
imp 34516 89
all 34517
imp 34518 89
= 59 4651
imp 34520 89
all 34521
imp 34522 89
imp 34523 872
imp 34519 34524
all 34525
imp 34526 89
imp 34515 34527
imp 34528 89
imp 34529 89
imp 34511 34530
imp 34531 89
imp 34532 89
all 34533
* 283 558
= 59 34535
imp 34536 89
all 34537
imp 34538 89
imp 34539 2926
all 34540
imp 34541 89
imp 872 34542
imp 34543 89
imp 34544 89
imp 34519 34545
imp 34546 89
imp 34547 89
all 34548
imp 34549 89
spec 3191 25730 5746
spec 34550 5146 34551
= 70 24713
imp 34553 89
all 34554
imp 34555 89
= 842 2247
imp 34557 89
all 34558
imp 34559 89
= 842 24509
imp 34561 89
all 34562
imp 34563 89
mp 34529 5746 5746
intro 34565
intro 34566
mp 34531 5746 34567
intro 34568
dne 34569
mp 34526 5746 5746
intro 34571
intro 34572
mp 34528 34570 34573
intro 34574
dne 34575
spec 34525 17 34576
= 3218 3218
spec 34562 283 5746
refl 3218
law 34580
mp 34578 34579 34581
intro 34582
mp 34564 34577 34583
= 3223 3223
spec 34558 142 5746
refl 3223
law 34587
mp 34585 34586 34588
intro 34589
mp 34560 34584 34590
* 142 283
= 842 34592
imp 34593 89
all 34594
imp 34595 89
= 70 34592
imp 34597 89
all 34598
imp 34599 89
imp 2385 2331
imp 3032 34601
imp 2420 2589
imp 2670 34603
all 34604
spec 2424 17 5746
spec 34605 5 34606
spec 34602 24713 34607
= 842 4651
imp 34609 89
all 34610
imp 34611 89
= 842 24512
imp 34613 89
all 34614
imp 34615 89
= 59 24768
imp 34617 89
all 34618
imp 34619 89
imp 34620 959
imp 34539 34621
= 70 4651
imp 34623 89
all 34624
imp 34625 89
all 34622
imp 34627 89
imp 34626 34628
= 70 24512
imp 34630 89
all 34631
imp 34632 89
imp 34629 89
imp 34634 89
imp 34633 34635
mp 34634 5746 5746
intro 34637
intro 34638
mp 34636 5746 34639
intro 34640
dne 34641
mp 34627 5746 5746
intro 34643
intro 34644
mp 34629 34642 34645
intro 34646
dne 34647
spec 34622 17 34648
mp 34616 34649 5746
mp 34612 34650 5746
mp 846 34608 34651
= 59 26993
imp 34653 89
all 34654
imp 34655 89
* 18969 1
= 34657 2974
imp 34658 89
all 34659
imp 34660 89
imp 2420 34661
= 30099 17950
imp 34663 89
all 34664
imp 34665 89
imp 2420 34666
all 34667
spec 3195 127 5746
spec 34668 1 34669
spec 34662 142 34670
imp 3596 3208
imp 3316 34672
= 2585 420
imp 34674 89
all 34675
imp 34676 89
all 34673
imp 34678 89
imp 34677 34679
= 2585 506
imp 34681 89
all 34682
imp 34683 89
imp 34680 89
imp 34685 89
imp 34684 34686
mp 34685 5746 5746
intro 34688
intro 34689
mp 34687 5746 34690
intro 34691
dne 34692
mp 34678 5746 5746
intro 34694
intro 34695
mp 34680 34693 34696
intro 34697
dne 34698
spec 34673 1 34699
= 29454 24512
imp 34701 89
all 34702
imp 34703 89
imp 34661 2420
imp 2784 34705
imp 34666 2420
imp 3325 34707
all 34708
spec 2547 127 5746
spec 34709 1 34710
spec 34706 420 34711
mp 2381 34712 5746
= 1 3006
refl 842
law 34715
subst 34714 842 5 5746 34716
mp 34633 5746 5746
intro 34718
intro 34719
mp 34636 5746 34720
intro 34721
dne 34722
subst 34539 5 842 34717 34723
mp 34704 34713 34724
mp 3596 34700 34725
= 29454 4651
imp 34727 89
all 34728
imp 34729 89
spec 34706 283 34711
mp 2381 34731 5746
mp 34626 5746 5746
intro 34733
intro 34734
mp 34629 34642 34735
intro 34736
dne 34737
subst 34620 5 842 34717 34738
mp 34730 34732 34739
mp 3208 34726 34740
mp 915 34671 34741
subst 34656 842 5 5746 34742
mp 34600 34652 34743
mp 34596 5746 34744
intro 34745
gen 34746
mp 2384 34591 34747
intro 34748
dne 34749
mp 34556 5746 34750
intro 34751
gen 34752
mp 34534 34552 34753
intro 34754
dne 34755
mp 3232 5746 34756
intro 34757
= 1 3228
= 605 0
spec 49 17 5746
subst 34760 0 5 27746 34761
refl 19972
law 34763
subst 34759 19972 0 34762 34764
spec 102 1 5746
subst 2420 0 19972 34765 34766
mp 3232 5746 34767
intro 34768
mp 3504 34758 34769
intro 34770
dne 34771
intro 34772
intro 34773
intro 34774
gen 34775
gen 34776
gen 34777
gen 34778
gen 34779
mp 3240 34507 34780
intro 34781
* 3100 1
= 34783 161
imp 34784 89
all 34785
imp 34786 89
spec 34785 1 5746
* 3100 5
= 34789 1
* 142 163
= 34791 2327
refl 29452
law 34793
subst 34792 70 5 5746 34794
= 1 34791
= 34791 1
subst 34792 70 2659 34450 34794
subst 34797 33900 33881 33935 34798
subst 34796 29452 33881 34799 34794
* 24713 5
= 34801 1
* 17 605
* 127 25730
= 34804 1
* 2659 127
* 5146 1
* 5 842
= 34807 34808
spec 85 17 25742
spec 34809 127 34810
* 70 127
* 163 142
= 34813 4556
refl 34812
law 34815
subst 34814 70 2659 34450 34816
= 1 34813
spec 29457 1 29458
spec 25757 127 34819
subst 34818 34812 34803 34820 34816
subst 34805 34812 34806 34817 34821
subst 34805 34806 33881 34811 34822
* 127 3006
= 34824 842
refl 29430
law 34826
subst 34825 842 605 33920 34827
spec 29472 1 29473
subst 34802 29430 34803 34828 34829
subst 34802 34803 33881 34823 34830
= 34789 64
refl 2539
law 34833
subst 34832 896 3228 26101 34834
subst 34790 29429 33881 34831 34835
subst 34790 33881 29452 34800 34836
subst 34790 29452 163 34795 34837
mp 2540 34788 34838
intro 34839
mp 34787 5746 34840
intro 34841
gen 34842
mp 2419 5746 34843
intro 34844
dne 34845
intro 34846
gen 34847
gen 34848
gen 34849
mp 3196 34782 34850
intro 34851
= 25 17
imp 34853 89
all 34854
imp 34855 89
imp 915 2926
all 34857
imp 34858 89
imp 872 34859
imp 34860 89
imp 34861 89
imp 1025 34862
imp 34863 89
imp 34864 89
all 34865
imp 34866 89
imp 19789 34867
imp 7321 3186
all 34869
spec 3189 5 5746
spec 34870 5 34871
spec 34868 1 34872
spec 107 5 5746
mp 34856 34873 34874
gen 34875
gen 34876
mp 3192 34852 34877
intro 34878
= 25 304
imp 34880 89
all 34881
imp 34882 89
imp 34883 3186
all 34884
all 34885
imp 3189 34886
all 34887
= 25 0
imp 34889 89
all 34890
imp 34891 89
imp 34892 3186
all 34893
all 34894
ind 3189
imp 959 2865
all 34897
imp 34898 89
imp 92 34899
imp 34900 89
imp 34901 89
imp 872 34902
imp 34903 89
spec 3184 1 5746
= 70 17
imp 34906 89
all 34907
imp 34908 89
imp 959 959
imp 872 34910
all 34911
imp 34912 89
imp 34909 34913
imp 34914 89
imp 34915 89
imp 2420 34916
imp 34917 89
spec 2863 5 5746
mp 34892 34919 5746
subst 262 5 0 34920 7810
spec 2873 1 5746
subst 34918 0 5 34921 34922
mp 34904 34905 34923
intro 34924
intro 34925
gen 34926
gen 34927
mp 34895 34896 34928
imp 2283 4901
= 2891 17
imp 34931 89
all 34932
imp 34933 89
imp 34934 89
imp 966 34935
imp 34936 89
imp 1021 34937
imp 34938 89
imp 34930 34939
imp 34940 89
imp 34941 89
all 34942
spec 2924 1 5746
spec 2923 5 34944
imp 3177 89
all 34946
imp 34947 89
imp 3058 89
all 34949
= 25 283
imp 34951 89
all 34952
imp 34953 89
imp 34954 3186
imp 32061 3186
all 34956
spec 34957 1 5746
spec 34955 17 34958
= 7 281
imp 34960 89
all 34961
imp 34962 89
spec 855 127 17528
= 128 281
imp 34965 89
all 34966
imp 34967 89
spec 27174 304 27179
mp 34938 5746 5746
intro 34970
intro 34971
mp 34940 5746 34972
intro 34973
dne 34974
imp 32213 89
= 2 127
imp 34977 89
all 34978
imp 34979 89
spec 25539 17 25540
spec 112 17 5746
mp 34980 34981 34982
subst 206 0 17 5746 25545
mp 2283 5746 34984
intro 34985
mp 34976 34983 34986
mp 1021 34975 34987
mp 34936 34988 20131
intro 34989
dne 34990
mp 966 34969 34991
mp 34968 34992 5746
mp 34963 34964 34993
mp 911 34959 34994
imp 3208 3042
all 34996
imp 34997 89
imp 1025 34998
imp 34999 89
imp 35000 89
imp 915 35001
imp 35002 89
imp 35003 89
all 35004
imp 35005 89
spec 35004 1 5746
= 17 127
imp 1309 35008
+ 2585 127
= 35010 142
imp 35011 89
all 35012
imp 35013 89
imp 35014 89
imp 3099 35015
imp 35016 89
imp 11424 35017
imp 35018 89
imp 35009 35019
imp 35020 89
imp 3208 872
imp 1025 35022
all 35023
imp 35024 89
imp 915 35025
imp 35026 89
imp 35027 89
imp 959 35028
imp 35029 89
imp 35030 35003
imp 35021 35031
= 5 142
imp 3324 35033
+ 2785 17
= 35035 283
imp 35036 89
all 35037
imp 35038 89
imp 35039 89
imp 632 35040
imp 35041 89
imp 11866 35042
imp 35043 89
imp 35034 35044
imp 35045 89
imp 3596 872
imp 959 35047
all 35048
imp 35049 89
imp 3208 35050
imp 35051 89
imp 35052 89
imp 872 35053
imp 35054 89
imp 3596 35022
all 35056
imp 35057 89
imp 915 35058
imp 35059 89
imp 35060 89
imp 3208 35061
imp 35062 89
imp 35055 35063
imp 35046 35064
all 35065
imp 5168 3152
= 21198 127
imp 35068 89
all 35069
imp 35070 89
imp 35071 89
imp 557 35072
imp 35073 89
imp 5167 35074
imp 35075 89
imp 35067 35076
imp 35077 89
imp 3316 872
imp 959 35079
all 35080
imp 35081 89
imp 3596 35082
imp 35083 89
imp 35084 89
imp 872 35085
imp 35086 89
imp 3316 2935
all 35088
imp 35089 89
imp 959 35090
imp 35091 89
imp 35092 89
imp 3596 35093
imp 35094 89
imp 35087 35095
imp 35078 35096
all 35097
all 35098
spec 3182 127 5746
spec 35099 17 35100
spec 35066 5 35101
spec 35032 1 35102
mp 3169 35103 5746
mp 3058 35104 5746
mp 3177 35007 35105
intro 35106
mp 35006 5746 35107
intro 35108
gen 35109
mp 34950 34995 35110
intro 35111
dne 35112
mp 34948 5746 35113
intro 35114
gen 35115
mp 34943 34945 35116
intro 35117
dne 35118
mp 3186 5746 35119
intro 35120
subst 34918 0 5 27746 34922
mp 34904 34905 35122
intro 35123
mp 3186 5746 35124
intro 35125
mp 3504 35121 35126
intro 35127
dne 35128
intro 35129
gen 35130
gen 35131
intro 35132
gen 35133
mp 34888 34929 35134
mp 3190 34879 35135
intro 35136
imp 915 35022
all 35138
imp 35139 89
imp 915 35140
imp 35141 89
imp 35142 89
imp 1025 35143
imp 35144 89
imp 35145 35003
imp 3208 2926
all 35147
imp 35148 89
imp 872 35149
imp 35150 89
imp 35151 89
imp 915 35152
imp 35153 89
imp 959 35022
all 35155
imp 35156 89
imp 915 35157
imp 35158 89
imp 35159 89
imp 872 35160
imp 35161 89
imp 35154 35162
all 35163
spec 2946 17 5746
spec 35164 127 35165
spec 35146 1 35166
+ 142 2585
= 2984 35168
imp 35169 89
all 35170
imp 35171 89
imp 35172 89
all 35173
imp 35174 89
+ 142 17950
+ 283 2785
= 35176 35177
imp 35178 89
all 35179
imp 35180 89
imp 35181 89
all 35182
imp 35183 89
imp 35030 35145
imp 35184 35185
+ 283 5202
+ 127 3370
= 35187 35188
imp 35189 89
all 35190
imp 35191 89
imp 35192 89
all 35193
imp 35194 89
imp 915 35047
all 35196
imp 35197 89
imp 3208 35198
imp 35199 89
imp 35200 89
imp 1025 35201
imp 35202 89
imp 35203 35055
imp 35195 35204
all 35205
+ 142 17680
+ 127 5534
= 35207 35208
imp 35209 89
all 35210
imp 35211 89
imp 35212 89
all 35213
imp 35214 89
imp 1025 35079
all 35216
imp 35217 89
imp 3596 35218
imp 35219 89
imp 35220 89
imp 959 35221
imp 35222 89
imp 35223 35087
imp 35215 35224
all 35225
all 35226
spec 3063 127 5746
spec 35227 5 35228
spec 35206 17 35229
spec 35186 1 35230
imp 1309 2889
= 20311 142
imp 35233 89
all 35234
imp 35235 89
imp 35236 89
imp 3109 35237
imp 35238 89
imp 11424 35239
imp 35240 89
imp 35232 35241
imp 35242 89
+ 17 17950
= 35244 35177
imp 35245 89
all 35246
imp 35247 89
imp 35248 89
all 35249
imp 35250 89
imp 35243 35251
+ 420 842
= 2962 35253
imp 35254 89
all 35255
imp 35256 89
imp 35257 89
all 35258
imp 35259 89
imp 20266 35260
all 35261
spec 3150 17 5746
spec 35262 127 35263
spec 35252 5 35264
mp 3169 35265 5746
mp 35175 35231 35266
mp 3058 35267 5746
mp 3050 35167 35268
intro 35269
intro 35270
gen 35271
gen 35272
gen 35273
gen 35274
mp 3183 35137 35275
intro 35276
imp 3068 5061
imp 35278 89
imp 35279 89
all 35280
imp 35281 89
imp 1021 35282
imp 35283 89
imp 5000 35284
imp 35285 89
imp 35286 89
all 35287
= 2875 283
imp 35289 89
imp 966 35290
imp 35291 89
imp 35292 89
all 35293
imp 35294 89
imp 620 35295
imp 35296 89
imp 3086 35297
imp 35298 89
imp 35299 89
all 35300
imp 35301 89
spec 3094 17 5746
spec 35302 5 35303
+ 283 2327
= 3007 35305
imp 35306 89
all 35307
imp 35308 89
imp 35309 89
all 35310
imp 35311 89
spec 35310 1 5746
+ 5 70
+ 127 21513
= 35314 35315
spec 3142 0 5746
= 2962 1
+ 163 17
= 35319 1
* 127 0
+ 142 35321
= 1 35322
= 35322 1
= 35322 143
refl 35315
law 35326
subst 35325 21513 0 21515 35327
subst 35324 15192 127 15199 35328
subst 35323 35315 127 35329 35327
= 5 127
imp 2283 35331
+ 842 17
= 35333 142
imp 35334 89
all 35335
imp 35336 89
imp 35337 89
imp 1171 35338
imp 35339 89
imp 1021 35340
imp 35341 89
imp 35332 35342
imp 35343 89
= 162 283
imp 35345 89
imp 3109 35346
imp 35347 89
imp 35348 89
all 35349
imp 35350 89
imp 907 35351
imp 35352 89
imp 2369 35353
imp 35354 89
imp 20296 5060
imp 35355 35356
spec 20325 1 20354
spec 35357 5 35358
mp 35286 35359 5746
mp 35344 35360 5746
subst 35320 127 35315 35330 35361
+ 2659 5
= 1 35319
= 35319 42
refl 2909
law 35366
subst 35365 70 2659 34450 35367
subst 35364 2909 35363 35368 35367
+ 5 2659
spec 16040 2659 16041
= 2962 25
refl 35314
law 35373
subst 35372 70 2659 34450 35374
subst 35318 35370 35363 35371 35375
subst 35318 35363 2909 35369 35376
subst 35318 2909 35315 35362 35377
mp 35316 35317 35378
intro 35379
mp 3144 35313 35380
intro 35381
mp 35312 5746 35382
intro 35383
gen 35384
mp 35288 35304 35385
intro 35386
dne 35387
intro 35388
gen 35389
gen 35390
gen 35391
mp 3151 35277 35392
intro 35393
imp 20296 3073
imp 20283 35395
imp 907 35396
imp 20322 3114
imp 20309 35398
imp 11424 35399
all 35400
imp 20348 18417
imp 20336 35402
imp 1021 35403
all 35404
all 35405
spec 3132 127 5746
spec 35406 17 35407
spec 35401 5 35408
spec 35397 1 35409
mp 1021 35410 34987
mp 3080 35411 5746
mp 2902 35412 5746
mp 2878 35413 20123
intro 35414
dne 35415
mp 2876 5746 35416
intro 35417
mp 2890 5746 5746
intro 35419
intro 35420
mp 2901 5746 35421
intro 35422
dne 35423
mp 2283 35424 5746
spec 3 1 5746
= 896 1
spec 49 5 5746
= 896 2659
subst 35429 17 0 5746 27214
subst 35427 29852 0 35428 35430
subst 19989 69 0 35431 19991
subst 19971 2 1 35426 35432
subst 19971 1 127 35425 35433
mp 2876 5746 35434
intro 35435
mp 2326 35418 35436
intro 35437
dne 35438
intro 35439
intro 35440
gen 35441
gen 35442
gen 35443
gen 35444
mp 3139 35394 35445
intro 35446
mp 3077 5746 5746
intro 35448
intro 35449
mp 3079 5746 35450
intro 35451
dne 35452
mp 1021 35453 5746
= 986 142
imp 35455 89
imp 3157 35456
imp 35457 89
= 3158 283
imp 35459 89
all 35460
imp 35461 89
imp 35462 89
imp 3157 35463
imp 35464 89
imp 3099 35460
imp 35466 89
= 22952 420
imp 35468 89
imp 19249 35469
imp 35470 89
imp 3152 89
imp 14893 35472
= 27194 283
imp 35474 89
imp 1039 35475
imp 35476 89
= 444 420
imp 35478 89
all 35479
imp 35480 89
+ 3426 17
= 35482 420
imp 35483 89
imp 35481 35484
imp 35485 89
= 19250 420
imp 35487 89
imp 19249 35488
imp 35489 89
imp 28700 3116
imp 35491 89
imp 35490 35492
imp 35486 35493
= 282 506
imp 35495 89
all 35496
imp 35497 89
+ 3467 127
= 35499 506
imp 35500 89
imp 35498 35501
imp 35502 89
= 19280 506
imp 35504 89
imp 19279 35505
imp 35506 89
imp 14893 89
imp 28284 35508
imp 35509 89
imp 35507 35510
imp 35503 35511
all 35512
= 24031 558
imp 35514 89
imp 23134 35515
imp 35516 89
= 5203 558
imp 35518 89
imp 5173 35519
imp 35520 89
imp 28302 3116
imp 35522 89
imp 35521 35523
imp 35517 35524
all 35525
all 35526
= 444 724
imp 35528 89
all 35529
imp 35530 89
+ 10486 17
= 35532 724
imp 35533 89
imp 35531 35534
imp 35535 89
= 18354 724
imp 35537 89
imp 18353 35538
imp 35539 89
imp 35540 3118
imp 35536 35541
all 35542
all 35543
all 35544
= 3101 671
imp 35546 89
imp 3099 35547
imp 35548 89
= 3110 671
imp 35550 89
imp 3109 35551
imp 35552 89
imp 35553 3118
imp 35549 35554
all 35555
all 35556
all 35557
all 35558
spec 3125 283 5746
spec 35559 142 35560
spec 35545 127 35561
spec 35527 5 35562
spec 35513 1 35563
spec 35494 17 35564
mp 35477 35565 5746
mp 35467 35566 5746
mp 3152 5746 5746
intro 35568
intro 35569
mp 35473 35567 35570
intro 35571
dne 35572
subst 35471 5 17 35573 5746
intro 35574
mp 3099 5746 5746
mp 35459 35576 5746
intro 35577
mp 35467 35575 35578
mp 3105 5746 35579
intro 35580
gen 35581
mp 35461 5746 35582
intro 35583
dne 35584
intro 35585
mp 35462 5746 5746
intro 35587
intro 35588
mp 35464 5746 35589
intro 35590
dne 35591
mp 35462 35586 35592
intro 35593
mp 3157 5746 5746
intro 35595
intro 35596
mp 35464 5746 35597
intro 35598
dne 35599
mp 3157 35594 35600
intro 35601
imp 2368 35033
imp 907 35465
imp 35604 89
imp 35603 35605
mp 35604 5746 5746
intro 35607
intro 35608
mp 35606 5746 35609
intro 35610
dne 35611
mp 907 35612 5746
mp 35465 35602 35613
intro 35614
mp 3070 5746 5746
intro 35616
intro 35617
mp 3072 5746 35618
intro 35619
dne 35620
mp 3070 35615 35621
intro 35622
mp 3068 5746 5746
intro 35624
intro 35625
mp 3072 5746 35626
intro 35627
dne 35628
mp 3068 35623 35629
intro 35630
mp 3073 35631 5746
mp 35458 5746 35632
intro 35633
gen 35634
mp 3075 35454 35635
intro 35636
dne 35637
intro 35638
intro 35639
intro 35640
gen 35641
gen 35642
gen 35643
gen 35644
mp 3133 35447 35645
intro 35646
= 267 304
imp 35648 89
all 35649
imp 35650 89
= 267 281
imp 35652 89
all 35653
imp 35654 89
imp 19594 271
imp 35655 35656
spec 7288 183 7289
spec 35657 142 35658
spec 16772 17 16773
mp 34980 35660 34982
mp 35651 35659 35661
intro 35576
intro 35663
mp 3104 5746 35664
intro 35665
dne 35666
mp 3099 35662 35667
mp 11424 22850 35668
= 142 17
imp 2841 89
imp 35670 35671
imp 35672 89
= 282 6
imp 35674 89
all 35675
imp 35676 89
* 208 142
+ 35678 127
= 35679 420
imp 35680 89
imp 35677 35681
imp 35682 89
* 208 17
+ 35684 5
= 35685 420
imp 35686 89
imp 188 35687
imp 35688 89
= 128 283
imp 35690 89
all 35691
imp 35692 89
= 8 420
imp 35694 89
all 35695
imp 35696 89
imp 35697 14974
imp 8367 35698
spec 229 142 5746
spec 35699 17 35700
= 444 183
imp 35702 89
all 35703
imp 35704 89
* 6 127
+ 35706 17
= 35707 506
+ 58 142
= 35709 506
imp 35710 911
imp 35708 35711
imp 35705 35712
+ 676 127
= 35714 558
+ 1563 283
= 35716 558
imp 35717 219
imp 35715 35718
imp 2066 35719
all 35720
+ 3658 142
= 35722 724
= 310 724
imp 35724 219
imp 35723 35725
imp 1732 35726
all 35727
all 35728
= 290 671
= 293 671
imp 35731 219
imp 35730 35732
imp 288 35733
all 35734
all 35735
all 35736
= 290 1242
= 293 1242
imp 35739 219
imp 35738 35740
imp 288 35741
all 35742
all 35743
all 35744
all 35745
spec 302 420 5746
spec 35746 1 35747
spec 35737 5 35748
spec 35729 127 35749
spec 35721 17 35750
spec 35713 142 35751
mp 188 35752 5746
mp 35686 35753 5746
mp 35680 35754 5746
mp 18968 35701 35755
= 695 183
imp 35757 89
all 35758
imp 35759 89
* 6 283
+ 35761 142
= 35762 506
+ 58 17
= 35764 506
imp 35765 35697
imp 35763 35766
imp 35760 35767
= 5575 304
imp 35769 89
all 35770
imp 35771 89
+ 676 283
= 35773 558
+ 1563 127
= 35775 558
imp 35776 219
imp 35774 35777
imp 35772 35778
all 35779
= 1304 281
imp 35781 89
all 35782
imp 35783 89
+ 3658 420
= 35785 724
imp 35786 35725
imp 35784 35787
all 35788
all 35789
spec 35737 127 35748
spec 35790 5 35791
spec 35780 142 35792
spec 35768 17 35793
mp 35677 35794 5746
mp 35680 35795 5746
mp 35686 35796 5746
mp 35693 35756 35797
mp 35670 5746 35798
+ 35678 5
= 35679 35800
= 15915 42
imp 35802 35670
= 15283 13
imp 35804 28284
all 35805
spec 46 127 5746
spec 35806 5 35807
spec 35803 35678 35808
= 35762 1
= 506 1
= 35707 35764
subst 4212 142 17 35798 11467
refl 35685
law 35814
subst 35812 17 142 35813 35815
= 1 35707
subst 35817 35685 420 5746 35815
subst 35811 35685 35800 35816 35818
subst 35810 420 35800 35819 5746
mp 35801 35809 35820
mp 2841 35799 35821
intro 35822
intro 35823
mp 35686 5746 5746
intro 35825
intro 35826
mp 35688 5746 35827
intro 35828
dne 35829
mp 35686 35824 35830
intro 35831
mp 188 5746 5746
intro 35833
intro 35834
mp 35688 5746 35835
intro 35836
dne 35837
mp 188 35832 35838
intro 35839
+ 605 17
= 35841 506
imp 35842 89
imp 19612 35843
imp 35844 89
subst 35845 283 208 5746 5746
mp 35689 35840 35846
intro 35847
mp 35680 5746 5746
intro 35849
intro 35850
mp 35682 5746 35851
intro 35852
dne 35853
mp 35680 35848 35854
intro 35855
mp 35677 5746 5746
intro 35857
intro 35858
mp 35682 5746 35859
intro 35860
dne 35861
mp 35677 35856 35862
intro 35863
* 1 283
+ 35865 142
= 35866 506
imp 35867 89
imp 18305 35868
imp 35869 89
subst 35870 283 208 5746 5746
mp 35683 35864 35871
mp 35673 5746 35872
intro 35873
gen 35874
mp 22849 35669 35875
intro 35876
dne 35877
intro 35878
intro 35879
gen 35880
gen 35881
gen 35882
gen 35883
gen 35884
gen 35885
mp 3126 35647 35886
intro 35887
= 2875 142
imp 35889 89
imp 966 35890
imp 35891 89
imp 35892 89
all 35893
imp 35894 89
imp 35895 89
all 35896
imp 35897 89
imp 271 35898
spec 2887 5 5746
spec 35899 1 35900
mp 271 35901 29903
imp 35288 89
imp 19829 89
all 35904
imp 35905 89
spec 35904 5 5746
imp 3073 20283
imp 3114 20309
all 35909
imp 18417 20336
all 35911
all 35912
spec 3084 127 5746
spec 35913 17 35914
spec 35910 5 35915
spec 35908 1 35916
mp 2879 35917 5746
mp 3080 35907 35918
intro 35919
mp 35906 5746 35920
intro 35921
gen 35922
mp 2881 5746 35923
intro 35924
dne 35925
mp 35903 5746 35926
intro 35927
gen 35928
mp 2884 35902 35929
intro 35930
dne 35931
mp 3093 5746 35932
intro 35933
imp 206 667
* 5 0
+ 35936 1
= 35937 17
imp 35938 89
imp 277 35939
imp 35940 89
imp 35941 89
all 35942
imp 35943 89
imp 271 35944
imp 35945 89
imp 35935 35946
imp 35947 89
spec 3091 0 5746
mp 35935 5746 28762
dne 27224
intro 35951
mp 35945 35950 35952
intro 35953
mp 35948 35949 35954
intro 35955
mp 3093 5746 35956
intro 35957
mp 207 35934 35958
intro 35959
dne 35960
gen 35961
gen 35962
mp 3095 35888 35963
intro 35964
= 267 183
imp 35966 89
all 35967
imp 35968 89
imp 201 271
imp 35969 35970
spec 7288 208 7289
spec 35971 17 35972
spec 16772 1 16773
mp 112 35974 29898
mp 476 35973 35975
mp 966 35976 20134
mp 1021 32214 35977
mp 32213 35978 32218
intro 35979
dne 35980
intro 35981
mp 2284 5746 35982
spec 3074 1 5746
mp 2879 35984 5746
intro 35985
intro 35986
mp 3077 35983 35987
intro 35988
intro 35989
gen 35990
gen 35991
gen 35992
gen 35993
mp 3085 35965 35994
intro 35995
+ 127 69
+ 0 70
= 35997 35998
imp 35999 89
all 36000
imp 36001 89
imp 36002 89
all 36003
imp 36004 89
spec 2972 1 5746
spec 2971 5 36006
+ 142 69
= 36008 35998
imp 36009 89
all 36010
imp 36011 89
imp 36012 89
all 36013
imp 36014 89
+ 142 70
= 35997 36016
imp 36017 89
all 36018
imp 36019 89
imp 36020 89
all 36021
imp 36022 89
+ 142 163
+ 283 842
= 36024 36025
imp 36026 89
all 36027
imp 36028 89
imp 36029 89
all 36030
imp 36031 89
+ 283 163
+ 17 842
= 36033 36034
imp 36035 89
all 36036
imp 36037 89
imp 36038 89
all 36039
imp 36040 89
= 36024 36034
imp 36042 89
all 36043
imp 36044 89
imp 36045 89
all 36046
imp 36047 89
imp 36041 36048
imp 36032 36049
+ 283 3006
= 36051 3017
imp 36052 89
all 36053
imp 36054 89
imp 36055 89
all 36056
imp 36057 89
= 36051 3008
imp 36059 89
all 36060
imp 36061 89
imp 36062 89
all 36063
imp 36064 89
imp 3015 36065
imp 36058 36066
all 36067
spec 3004 1 5746
spec 3003 5 36069
spec 36068 17 36070
spec 36050 0 36071
+ 127 70
= 36008 36073
imp 36074 89
all 36075
imp 36076 89
imp 36077 89
all 36078
imp 36079 89
= 2962 36025
imp 36081 89
all 36082
imp 36083 89
imp 36084 89
all 36085
imp 36086 89
imp 36041 36087
spec 3027 1 5746
spec 3026 17 36089
spec 36088 5 36090
= 70 283
imp 36092 89
all 36093
imp 36094 89
+ 283 17950
+ 17 2785
= 36096 36097
imp 36098 89
all 36099
imp 36100 89
imp 36101 89
all 36102
imp 36103 89
imp 36104 36041
imp 36095 36105
= 842 420
imp 36107 89
all 36108
imp 36109 89
+ 127 5202
+ 17 3370
= 36111 36112
imp 36113 89
all 36114
imp 36115 89
imp 36116 89
all 36117
imp 36118 89
imp 36119 3015
imp 36110 36120
all 36121
spec 3037 1 5746
spec 3036 127 36123
spec 36122 17 36124
spec 36106 5 36125
mp 3047 5746 5746
intro 36127
intro 36128
mp 3049 5746 36129
intro 36130
dne 36131
mp 1025 5746 5746
intro 36133
intro 36134
mp 3046 36132 36135
intro 36136
dne 36137
mp 1025 36126 36138
mp 2983 36139 5746
mp 36080 36091 36140
mp 36023 36072 36141
spec 3040 1 5746
spec 3039 17 36143
mp 959 5746 5746
intro 36145
intro 36146
mp 3049 5746 36147
intro 36148
dne 36149
mp 959 36144 36150
mp 36015 36142 36151
mp 36005 36007 36152
mp 872 5746 36153
mp 1025 5746 36138
imp 3208 959
imp 915 36156
all 36157
imp 36158 89
imp 36095 36159
imp 36160 89
imp 36161 89
imp 34462 36162
mp 36161 5746 5746
intro 36164
intro 36165
mp 36163 5746 36166
intro 36167
dne 36168
mp 36158 5746 5746
intro 36170
intro 36171
mp 36160 36169 36172
intro 36173
dne 36174
spec 36157 1 36175
+ 283 69
= 36177 35998
imp 36178 89
all 36179
imp 36180 89
imp 36181 89
all 36182
imp 36183 89
spec 2971 127 36006
= 36177 36016
imp 36186 89
all 36187
imp 36188 89
imp 36189 89
all 36190
imp 36191 89
+ 420 163
= 36193 36025
imp 36194 89
all 36195
imp 36196 89
imp 36197 89
all 36198
imp 36199 89
= 36193 36034
imp 36201 89
all 36202
imp 36203 89
imp 36204 89
all 36205
imp 36206 89
imp 36041 36207
imp 36200 36208
+ 506 3006
= 36210 3017
imp 36211 89
all 36212
imp 36213 89
imp 36214 89
all 36215
imp 36216 89
= 36210 3008
imp 36218 89
all 36219
imp 36220 89
imp 36221 89
all 36222
imp 36223 89
imp 3015 36224
imp 36217 36225
all 36226
spec 3003 127 36069
spec 36227 17 36228
spec 36209 0 36229
+ 283 70
= 36008 36231
imp 36232 89
all 36233
imp 36234 89
imp 36235 89
all 36236
imp 36237 89
spec 36088 127 36090
= 70 420
imp 36240 89
all 36241
imp 36242 89
= 35187 36112
imp 36244 89
all 36245
imp 36246 89
imp 36247 89
all 36248
imp 36249 89
imp 36250 36041
imp 36243 36251
= 842 506
imp 36253 89
all 36254
imp 36255 89
+ 127 17680
+ 17 5534
= 36257 36258
imp 36259 89
all 36260
imp 36261 89
imp 36262 89
all 36263
imp 36264 89
imp 36265 3015
imp 36256 36266
all 36267
spec 3036 142 36123
spec 36268 17 36269
spec 36252 127 36270
mp 915 36271 5746
+ 142 2785
= 36096 36273
imp 36274 89
all 36275
imp 36276 89
imp 36277 89
all 36278
imp 36279 89
+ 420 5202
= 36281 36112
imp 36282 89
all 36283
imp 36284 89
imp 36285 89
all 36286
imp 36287 89
+ 17 5202
+ 420 3370
= 36289 36290
imp 36291 89
all 36292
imp 36293 89
imp 36294 89
all 36295
imp 36296 89
imp 36288 36297
+ 17 17680
= 36299 35208
imp 36300 89
all 36301
imp 36302 89
imp 36303 89
all 36304
imp 36305 89
imp 36265 36306
all 36307
spec 3027 142 5746
spec 36308 127 36309
spec 36298 17 36310
mp 36280 36311 5746
mp 35184 36272 36312
mp 36238 36239 36313
mp 36192 36230 36314
mp 959 36144 5746
mp 36015 36315 36316
mp 36184 36185 36317
mp 1025 36176 36318
mp 915 36319 5746
intro 36320
intro 36321
gen 36322
mp 3052 36155 36323
intro 36324
mp 3055 36154 36325
intro 36326
intro 36327
intro 36328
gen 36329
gen 36330
gen 36331
gen 36332
mp 3064 35996 36333
intro 36334
+ 0 2327
= 3007 36336
imp 36337 89
all 36338
imp 36339 89
imp 36340 89
all 36341
imp 36342 89
+ 17 35321
= 36344 2963
imp 36345 89
all 36346
imp 36347 89
spec 36341 0 5746
+ 5 21513
= 36350 35998
spec 36346 1 5746
= 36344 1
+ 0 163
= 1 36354
= 36354 1
+ 0 2659
spec 3 2659 5746
= 36354 2
refl 35998
law 36360
subst 36359 70 2659 34450 36361
subst 36356 36357 2659 36358 36362
subst 36355 35998 2659 36363 36361
subst 29906 2659 35998 36364 34450
subst 3115 70 35998 36365 29919
= 36344 25
refl 36350
law 36368
subst 36367 21513 0 21515 36369
subst 36353 17632 5 18521 36370
subst 36353 5 35998 36366 36371
mp 36351 36352 36372
intro 36373
mp 36348 36349 36374
intro 36375
mp 36343 5746 36376
intro 36377
gen 36378
mp 2419 5746 36379
intro 36380
dne 36381
intro 36382
gen 36383
gen 36384
mp 3041 36335 36385
intro 36386
+ 127 2785
= 35176 36388
imp 36389 89
all 36390
imp 36391 89
imp 36392 89
all 36393
imp 36394 89
+ 142 3370
= 35187 36396
imp 36397 89
all 36398
imp 36399 89
imp 36400 89
all 36401
imp 36402 89
+ 420 17680
+ 283 5534
= 36404 36405
imp 36406 89
all 36407
imp 36408 89
imp 36409 89
all 36410
imp 36411 89
* 506 896
+ 283 36413
= 36414 36396
imp 36415 89
all 36416
imp 36417 89
spec 36410 69 5746
* 420 69
+ 142 36420
+ 127 30100
= 36421 36422
spec 36416 70 5746
= 36414 1
* 17951 5
+ 142 36426
* 5174 17
+ 283 36428
= 36429 1
+ 283 17951
= 36431 1
= 35176 1
+ 127 30099
* 5174 5
+ 142 36435
= 36436 1
* 1 17704
+ 36438 127
* 506 163
+ 142 36440
= 1 36441
= 36441 1
+ 127 36438
spec 18107 36438 18108
= 36441 143
= 36440 1
* 420 2659
* 506 5146
= 36449 1
* 1 17951
* 5 5174
= 36452 59
refl 36451
law 36454
subst 36453 17951 17704 17958 36455
* 17591 17
* 507 1
* 5 3370
= 36458 36459
spec 85 420 25742
spec 36460 17 36461
* 2785 17
* 5202 127
= 36464 605
refl 36463
law 36466
subst 36465 2785 17591 17665 36467
= 1 36464
spec 31844 1 31845
spec 30073 17 36470
subst 36469 36463 36448 36471 36467
subst 36450 36463 36457 36468 36472
subst 36450 36457 36451 36462 36473
subst 36450 36451 36438 36456 36474
= 36440 3370
refl 30100
law 36477
subst 36476 70 2659 34450 36478
subst 36447 36448 36438 36475 36479
refl 36422
law 36481
subst 36446 30100 36438 36480 36482
subst 36443 36444 36439 36445 36483
subst 36442 36422 36439 36484 36482
= 36436 143
= 36435 1
* 17721 5
= 36488 1
* 17 17591
* 127 507
= 36491 1
* 2659 420
spec 34809 420 34810
* 70 420
* 163 506
= 36496 17622
refl 36495
law 36498
subst 36497 70 2659 34450 36499
= 1 36496
spec 25757 420 34819
subst 36501 36495 36490 36502 36499
subst 36492 36495 36493 36500 36503
subst 36492 36493 36438 36494 36504
* 127 5202
= 36506 842
refl 30086
law 36508
subst 36507 2785 17591 17665 36509
spec 31828 1 31829
subst 36489 30086 36490 36510 36511
subst 36489 36490 36438 36505 36512
= 36435 64
refl 30099
law 36515
subst 36514 17951 17704 17958 36516
subst 36487 30085 36438 36513 36517
refl 36434
law 36519
subst 36486 30099 36438 36518 36520
subst 36437 36444 36439 36445 36521
subst 36437 36439 36422 36485 36522
+ 142 64
= 35176 36524
= 1 5174
refl 17951
law 36527
subst 36526 17951 283 5746 36528
refl 2976
law 36530
subst 36525 283 17951 36529 36531
subst 36433 36434 36422 36523 36532
subst 36432 2976 36422 36533 5746
+ 283 2659
= 36429 36535
refl 36427
law 36537
subst 36536 17951 283 5746 36538
subst 36430 2975 36422 36534 36539
+ 31647 142
= 1 36429
+ 142 31647
spec 15284 31647 15285
= 36429 2638
= 36428 1
* 17704 5
* 17721 17
= 36548 1
* 17 421
* 127 17720
= 36551 1
= 1 30006
spec 29453 420 29459
subst 36553 30003 36550 36554 31767
subst 36552 30003 31763 31768 36555
subst 36552 31763 31647 31764 36556
* 17 17950
* 127 5188
= 36559 842
refl 36558
law 36561
subst 36560 17950 421 17964 36562
spec 31828 5 31829
subst 36549 36558 36550 36563 36564
subst 36549 36550 31647 36557 36565
= 36428 2659
refl 36426
law 36568
subst 36567 17951 17704 17958 36569
subst 36546 36547 31647 36566 36570
subst 36545 36426 31647 36571 36538
subst 36430 36543 36541 36544 36572
subst 36542 36427 36541 36573 36538
= 36414 2638
= 36413 1
= 36413 3370
refl 36420
law 36578
subst 36577 69 19972 19978 36579
subst 36576 31803 31647 31938 36580
refl 36421
law 36582
subst 36575 36420 31647 36581 36583
subst 36425 36543 36541 36544 36584
subst 36425 36541 36427 36574 36585
subst 36425 36427 36422 36540 36586
mp 36423 36424 36587
intro 36588
mp 36418 36419 36589
intro 36590
mp 36412 5746 36591
intro 36592
gen 36593
mp 2979 5746 36594
intro 36595
dne 36596
mp 36403 5746 36597
intro 36598
gen 36599
mp 2982 5746 36600
intro 36601
dne 36602
mp 36395 5746 36603
intro 36604
gen 36605
mp 3031 5746 36606
intro 36607
dne 36608
intro 36609
intro 36610
gen 36611
gen 36612
gen 36613
gen 36614
mp 3038 36387 36615
intro 36616
spec 35182 1 5746
= 3008 3007
spec 35170 5 5746
+ 142 18969
= 1 36621
refl 3007
law 36623
subst 36622 3007 3008 5746 36624
mp 36619 36620 36625
intro 36626
mp 35172 36618 36627
intro 36628
mp 35184 5746 36629
intro 36630
gen 36631
mp 3011 5746 36632
intro 36633
dne 36634
mp 35175 5746 36635
intro 36636
gen 36637
mp 3014 5746 36638
intro 36639
dne 36640
intro 36641
gen 36642
gen 36643
gen 36644
mp 3028 36617 36645
intro 36646
= 36096 36388
imp 36648 89
all 36649
imp 36650 89
imp 36651 89
all 36652
imp 36653 89
= 36281 36396
imp 36655 89
all 36656
imp 36657 89
imp 36658 89
all 36659
imp 36660 89
+ 506 17680
= 36662 36405
imp 36663 89
all 36664
imp 36665 89
imp 36666 89
all 36667
imp 36668 89
+ 558 18649
+ 420 5816
= 36670 36671
imp 36672 89
all 36673
imp 36674 89
imp 36675 89
all 36676
imp 36677 89
* 558 148
+ 506 36679
= 36680 36405
imp 36681 89
all 36682
imp 36683 89
spec 36676 150 5746
* 506 150
+ 420 36686
+ 142 17969
= 36687 36688
spec 36682 25 5746
= 36680 1
+ 420 5174
+ 36692 5202
+ 506 18711
+ 36694 7491
= 36695 1
+ 283 5188
+ 36697 5202
+ 420 10486
+ 36699 7491
= 36700 1
+ 35187 5188
+ 420 7491
+ 36703 10486
= 36704 1
+ 36396 5188
+ 283 17680
+ 36707 10486
= 36708 1
+ 17720 142
+ 17622 36710
* 558 150
+ 283 36712
= 1 36713
= 36713 1
+ 17622 17720
+ 142 36716
+ 559 19193
+ 283 36718
= 36719 1
+ 142 17720
+ 17622 36721
+ 283 19193
+ 559 36723
+ 559 1
= 36724 36725
spec 15284 17720 15285
refl 36722
law 36728
subst 36726 36721 36710 36727 36729
+ 283 36725
+ 559 2638
= 36731 36732
spec 16011 17622 16012
spec 36733 17720 36734
subst 36720 36722 36711 36730 36735
= 36713 2638
= 36712 1
* 506 42
* 558 10576
= 36740 1
+ 3370 5188
+ 17680 10486
= 36743 1
+ 17622 5188
+ 559 10486
= 36746 36725
refl 36745
law 36748
subst 36747 5188 17720 30119 36749
= 36743 30410
spec 30117 1 30118
refl 36742
law 36753
subst 36751 3370 17622 36752 36754
subst 36744 36745 36716 36750 36755
* 724 8
+ 18649 5816
= 36757 36758
all 36759
spec 74 506 5746
spec 36760 1 36761
spec 17682 17 36762
subst 36741 36742 36716 36756 36763
= 36712 5534
spec 10613 1 10614
refl 17969
law 36767
subst 36765 25 42 36766 36768
subst 36738 36739 36716 36764 36769
refl 36688
law 36771
subst 36737 17969 36716 36770 36772
subst 36715 36717 36711 36736 36773
subst 36714 36688 36711 36774 36772
+ 17622 142
+ 36776 17720
+ 559 283
+ 36778 19193
= 36779 1
+ 36778 1
= 36781 36732
+ 31719 5
+ 36783 1
+ 31719 8
= 36784 36785
all 36786
spec 23 17622 5746
spec 36787 142 36788
spec 36782 17720 36789
subst 36780 36722 36711 36730 36790
+ 36776 5188
+ 36778 10486
= 36793 36781
refl 36792
law 36795
subst 36794 5188 17720 30119 36796
= 36708 30410
= 36707 1
+ 142 17622
spec 15284 17622 15285
= 36707 2638
refl 36396
law 36803
subst 36802 3370 17622 36752 36804
subst 36799 36800 36776 36801 36805
refl 36706
law 36807
subst 36798 36396 36776 36806 36808
subst 36709 36792 36777 36797 36809
subst 36709 36777 36711 36791 36810
subst 36709 36711 36688 36775 36811
= 36704 30410
refl 36702
law 36814
subst 36813 35187 36396 5746 36815
subst 36705 36706 36688 36812 36816
+ 17720 283
+ 507 36818
= 1 36704
+ 507 283
+ 36821 17720
+ 30124 420
+ 36823 19193
= 36824 1
+ 283 17720
+ 507 36826
+ 420 19193
+ 30124 36828
+ 30124 1
= 36829 36830
spec 22280 17720 22281
refl 36827
law 36833
subst 36831 36826 36818 36832 36834
+ 36823 1
+ 30124 1311
= 36836 36837
+ 31686 5
+ 36839 1
+ 31686 8
= 36840 36841
all 36842
spec 23 507 5746
spec 36843 283 36844
spec 36838 17720 36845
subst 36825 36827 36819 36835 36846
+ 36821 5188
+ 36823 10486
= 36849 36836
refl 36848
law 36851
subst 36850 5188 17720 30119 36852
= 36703 1
+ 283 507
spec 22280 507 22281
= 36703 1311
refl 35187
law 36858
subst 36857 5202 507 30133 36859
subst 36854 36855 36821 36856 36860
subst 36813 35187 36821 36861 36815
subst 36705 36848 36822 36853 36862
subst 36705 36822 36819 36847 36863
subst 36820 36702 36819 36864 36815
+ 36818 507
+ 19193 420
+ 36867 30124
= 36868 1
+ 17720 36821
+ 19193 36830
+ 19193 1
+ 30124 36872
= 36871 36873
* 142 724
+ 36875 8
+ 36875 1
+ 5 36877
= 36876 36878
all 36879
spec 34 17720 5746
spec 36880 507 36881
spec 36874 283 36882
+ 17720 36855
+ 420 30124
+ 19193 36885
= 36886 36872
refl 36884
law 36888
subst 36887 36855 36821 36856 36889
+ 36867 1
+ 19193 1311
= 36891 36892
+ 36875 5
+ 36894 1
= 36895 36876
all 36896
spec 23 17720 5746
spec 36897 283 36898
spec 36893 507 36899
subst 36869 36884 36870 36890 36900
subst 36869 36870 36819 36883 36901
+ 36818 5202
+ 36867 7491
= 36904 36891
refl 36903
law 36906
subst 36905 5202 507 30133 36907
+ 1 7491
= 36700 36909
= 36699 1
= 36699 1311
refl 36697
law 36913
subst 36912 5188 17720 30119 36914
subst 36911 36826 36818 36832 36915
refl 36698
law 36917
subst 36910 36697 36818 36916 36918
subst 36701 36903 36866 36908 36919
subst 36701 36866 36819 36902 36920
subst 36701 36819 36702 36865 36921
subst 36701 36702 36688 36817 36922
= 36695 36909
refl 36693
law 36925
subst 36924 36692 36697 5746 36926
subst 36696 36698 36688 36923 36927
+ 17721 420
+ 507 36929
= 1 36695
+ 36929 507
+ 18456 506
+ 36933 30124
= 36934 1
+ 507 420
+ 17721 36936
+ 18456 36830
+ 30124 18458
= 36938 36939
* 283 724
+ 36941 8
+ 36941 1
+ 5 36943
= 36942 36944
all 36945
spec 34 17721 5746
spec 36946 507 36947
spec 36940 420 36948
+ 420 507
+ 17721 36950
+ 506 30124
+ 18456 36952
= 36953 18458
spec 17600 507 17601
refl 36951
law 36956
subst 36954 36950 36936 36955 36957
+ 36933 1
+ 18456 3326
= 36959 36960
+ 36941 5
+ 36962 1
= 36963 36942
all 36964
spec 23 17721 5746
spec 36965 420 36966
spec 36961 507 36967
subst 36935 36951 36937 36958 36968
subst 36935 36937 36930 36949 36969
+ 36929 5202
+ 36933 7491
= 36972 36959
refl 36971
law 36974
subst 36973 5202 507 30133 36975
= 36694 1
+ 420 17721
spec 17600 17721 17601
= 36694 3326
spec 30117 127 30118
refl 36692
law 36982
subst 36980 5174 17721 36981 36983
subst 36977 36978 36929 36979 36984
subst 36924 36692 36929 36985 36926
subst 36696 36971 36932 36976 36986
subst 36696 36932 36930 36970 36987
subst 36931 36693 36930 36988 36926
+ 507 17721
+ 420 36990
+ 30124 18456
+ 506 36992
= 36993 1
+ 507 36978
+ 506 18456
+ 30124 36996
= 36997 36830
refl 36995
law 36999
subst 36998 36978 36929 36979 37000
+ 506 36830
+ 30124 3326
= 37002 37003
spec 17739 507 17740
spec 37004 17721 37005
subst 36994 36995 36930 37001 37006
= 36680 3326
= 36679 1
* 506 10576
* 558 20520
= 37011 1
+ 5202 5174
+ 7491 18711
= 37014 1
+ 507 5174
+ 30124 18711
= 37017 36830
refl 37016
law 37019
subst 37018 5174 17721 36981 37020
+ 1 18711
= 37014 37022
refl 37013
law 37024
subst 37023 5202 507 30133 37025
subst 37015 37016 36990 37021 37026
* 558 25
+ 7491 5534
= 37028 37029
spec 36760 5 36761
spec 37030 127 37031
subst 37012 37013 36990 37027 37032
= 36679 5534
spec 18107 5 18108
refl 36686
law 37036
subst 37034 150 10576 37035 37037
subst 37009 37010 36990 37033 37038
refl 36687
law 37040
subst 37008 36686 36990 37039 37041
subst 36691 36991 36930 37007 37042
subst 36691 36930 36693 36989 37043
subst 36691 36693 36688 36928 37044
mp 36689 36690 37045
intro 37046
mp 36684 36685 37047
intro 37048
mp 36678 5746 37049
intro 37050
gen 37051
mp 36399 5746 37052
intro 37053
dne 37054
mp 36669 5746 37055
intro 37056
gen 37057
mp 36402 5746 37058
intro 37059
dne 37060
mp 36661 5746 37061
intro 37062
gen 37063
mp 2979 5746 37064
intro 37065
dne 37066
mp 36654 5746 37067
intro 37068
gen 37069
mp 2982 5746 37070
intro 37071
dne 37072
intro 37073
intro 37074
gen 37075
gen 37076
gen 37077
gen 37078
mp 3005 36647 37079
intro 37080
+ 127 161
= 2327 37082
imp 37083 89
all 37084
imp 37085 89
= 2327 161
imp 37087 89
all 37088
imp 37089 89
= 2585 5732
imp 37091 89
all 37092
imp 37093 89
= 2585 142
imp 37095 89
all 37096
imp 37097 89
imp 37094 37098
imp 2589 37099
= 2785 18
imp 37101 89
all 37102
imp 37103 89
imp 37104 28209
imp 2828 37105
all 37106
spec 2960 127 5746
spec 37107 17 37108
spec 37100 163 37109
= 163 163
spec 37088 5 5746
refl 163
law 37113
mp 37111 37112 37114
intro 37115
mp 37090 37110 37116
= 842 2962
spec 37084 1 5746
= 3006 1
= 1 37082
refl 2962
law 37122
subst 37121 2962 2963 5746 37123
+ 0 3006
= 1 37125
= 37125 1
+ 0 605
spec 3 605 5746
= 37125 2
refl 2963
law 37131
subst 37130 842 605 33920 37132
subst 37127 37128 605 37129 37133
subst 37126 2963 605 37134 37132
subst 37120 605 2963 37135 33920
subst 37120 2963 2962 37124 37136
mp 37118 37119 37137
intro 37138
mp 37086 37117 37139
mp 3032 5746 37140
intro 37141
gen 37142
mp 2966 5746 37143
intro 37144
dne 37145
mp 846 5746 37146
intro 37147
gen 37148
mp 2969 5746 37149
intro 37150
dne 37151
intro 37152
gen 37153
gen 37154
mp 2973 37081 37155
intro 37156
= 842 7496
imp 37158 89
all 37159
imp 37160 89
= 2327 17
imp 37162 89
all 37163
imp 37164 89
= 2327 18
imp 37166 89
all 37167
imp 37168 89
imp 37169 2331
imp 37165 37170
spec 27207 1 27208
spec 37171 5 37172
mp 2385 37173 5746
subst 2331 8 13 16042 5746
mp 37161 37174 37175
intro 37176
intro 37177
gen 37178
gen 37179
gen 37180
mp 2961 37157 37181
intro 37182
= 2327 246
imp 37184 89
all 37185
= 2585 127
imp 37187 89
all 37188
imp 37189 89
= 5717 142
imp 37191 89
all 37192
imp 37193 89
spec 102 142 5746
subst 2828 0 17 32218 37195
intro 37196
= 128 0
imp 37198 89
all 37199
imp 37200 89
spec 2863 17 5746
+ 15174 1
+ 0 142
= 37203 37204
imp 37205 89
all 37206
imp 37207 89
= 24234 10503
imp 37209 89
all 37210
imp 37211 89
imp 37212 15150
= 18180 18
imp 37214 89
all 37215
imp 37216 89
imp 37217 29883
all 37218
spec 181 17 5746
spec 37219 0 37220
spec 37213 127 37221
= 5717 37204
imp 37223 89
all 37224
imp 37225 89
= 37203 669
imp 37227 89
all 37228
imp 37229 89
= 15153 1846
imp 37231 89
all 37232
imp 37233 89
= 14918 5
imp 37235 89
all 37236
imp 37237 89
= 15153 5
imp 37239 89
all 37240
imp 37241 89
imp 37238 37242
imp 37234 37243
= 15167 17
imp 37245 89
all 37246
imp 37247 89
imp 123 15171
imp 37248 37249
all 37250
spec 140 10587 5746
spec 37251 246 37252
spec 37244 1440 37253
= 10587 246
= 15174 1
imp 37256 37242
spec 125 10587 5746
spec 37257 246 37258
spec 18107 17 18108
refl 246
law 37261
subst 32786 246 10587 37260 37262
mp 37255 37259 37263
mp 37230 37254 37264
= 143 37204
imp 37266 89
all 37267
imp 37268 89
= 14918 283
imp 37270 89
all 37271
imp 37272 89
imp 10545 37238
imp 37273 37274
= 14931 17
imp 37276 89
all 37277
imp 37278 89
imp 123 14935
imp 37279 37280
all 37281
spec 140 246 5746
spec 37282 127 37283
spec 37275 1440 37284
mp 37194 37285 5746
= 127 1440
spec 12910 1440 12911
= 1 37204
spec 3 127 5746
refl 1440
law 37291
subst 37289 1440 127 37290 37292
mp 37287 37288 37293
mp 37269 37286 37294
mp 37226 37265 37295
mp 37208 37222 37296
mp 37201 37202 37297
mp 2283 37197 37298
intro 37299
= 5717 2974
imp 37301 89
all 37302
imp 37303 89
= 14918 17951
imp 37305 89
all 37306
imp 37307 89
= 19266 5
imp 37309 89
all 37310
imp 37311 89
imp 37312 37238
imp 37308 37313
spec 37282 2327 37283
spec 37314 127 37315
= 246 2327
= 669 1
imp 37318 37238
spec 125 246 5746
spec 37319 2327 37320
= 1 2974
refl 2327
law 37323
subst 37322 2327 246 5746 37324
mp 37317 37321 37325
mp 37304 37316 37326
all 19650
imp 37328 89
= 19250 18969
imp 37330 89
all 37331
imp 37332 89
= 19266 30058
imp 37334 89
all 37335
imp 37336 89
+ 30058 1
= 37338 5
imp 37339 89
all 37340
imp 37341 89
imp 37342 37312
imp 37337 37343
= 5175 17
imp 37345 89
all 37346
imp 37347 89
= 5175 5
imp 37349 89
all 37350
imp 37351 89
imp 123 37352
imp 37348 37353
all 37354
spec 140 2327 5746
spec 37355 3006 37356
spec 37344 127 37357
= 19266 17950
imp 37359 89
all 37360
imp 37361 89
imp 123 37362
imp 15023 37363
= 5189 5202
imp 37365 89
all 37366
imp 37367 89
imp 123 37368
imp 15034 37369
all 37370
= 18609 163
imp 37372 89
all 37373
imp 37374 89
imp 123 37375
imp 15048 37376
all 37377
all 37378
spec 172 142 5746
spec 37379 142 37380
spec 37371 1 37381
spec 37364 5 37382
mp 15019 37383 15062
imp 876 868
spec 221 5 5746
spec 37385 1 37386
mp 215 37387 5746
mp 219 37384 37388
mp 37333 37358 37389
= 3006 127
= 18969 1
imp 37392 37342
spec 125 3006 5746
spec 37393 127 37394
mp 37391 37395 5746
mp 37329 37390 37396
mp 19661 37327 37397
mp 37194 37300 37398
mp 37190 5746 37399
intro 37400
= 2785 142
imp 37402 89
all 37403
imp 37404 89
spec 37403 1 5746
= 35168 669
+ 1 17950
= 37408 15915
= 17950 142
imp 37409 37410
= 18503 13
= 5188 5
imp 37412 37413
all 37414
spec 46 2585 5746
spec 37415 127 37416
spec 37411 142 37417
= 36096 1
+ 18969 2585
+ 30058 17950
= 37421 1
* 283 25
* 420 150
= 37424 1
= 37424 2785
refl 37423
law 37427
subst 37426 25 5 5746 37428
subst 37425 2974 669 5746 37429
= 1 37424
* 420 128
+ 30058 2785
= 37432 37433
spec 30229 17 30230
spec 37434 1 37435
subst 37431 37423 37420 37436 37428
subst 37422 37423 669 37430 37437
= 36096 37408
= 1 30058
refl 18969
law 37441
subst 37440 18969 142 5746 37442
refl 35168
law 37444
subst 37439 142 18969 37443 37445
subst 37419 37420 669 37438 37446
mp 37407 37418 37447
mp 37187 37406 37448
intro 37449
mp 37405 5746 37450
intro 37451
gen 37452
mp 122 5746 37453
intro 37454
dne 37455
mp 37190 5746 37456
intro 37457
mp 215 37401 37458
intro 37459
dne 37460
mp 37190 5746 37461
intro 37462
gen 37463
mp 37186 5746 37464
intro 37465
dne 37466
mp 37165 5746 37467
intro 37468
gen 37469
mp 845 5746 37470
intro 37471
dne 37472
intro 37473
intro 37474
gen 37475
gen 37476
gen 37477
mp 2956 37183 37478
intro 37479
mp 2931 5746 5746
intro 37481
intro 37482
mp 2933 5746 37483
intro 37484
dne 37485
mp 872 5746 5746
intro 37487
intro 37488
mp 2930 37486 37489
intro 37490
dne 37491
mp 872 5746 37492
mp 2933 5746 36147
intro 37494
dne 37495
mp 959 5746 37496
imp 1025 959
imp 915 37498
all 37499
imp 37500 89
imp 27250 37501
imp 37502 89
imp 37503 89
imp 34462 37504
mp 37503 5746 5746
intro 37506
intro 37507
mp 37505 5746 37508
intro 37509
dne 37510
mp 37500 5746 5746
intro 37512
intro 37513
mp 37502 37511 37514
intro 37515
dne 37516
spec 37499 1 37517
mp 1025 37518 5746
mp 959 37519 5746
intro 37520
intro 37521
gen 37522
mp 2937 37497 37523
intro 37524
mp 2940 37493 37525
intro 37526
intro 37527
gen 37528
gen 37529
gen 37530
mp 2947 37480 37531
intro 37532
imp 20254 89
imp 20296 89
all 37535
imp 37536 89
spec 37535 1 5746
imp 3073 20296
imp 3114 20322
all 37540
imp 18417 20348
all 37542
all 37543
spec 2906 127 5746
spec 37544 17 37545
spec 37541 5 37546
spec 37539 1 37547
mp 2879 37548 5746
mp 2902 37538 37549
intro 37550
mp 37537 5746 37551
intro 37552
gen 37553
mp 2881 5746 37554
intro 37555
dne 37556
mp 37534 5746 37557
intro 37558
gen 37559
mp 2884 35902 37560
intro 37561
dne 37562
mp 2923 5746 37563
intro 37564
= 5 5
imp 206 37566
+ 59 17
= 37568 17
imp 37569 89
all 37570
imp 37571 89
imp 37572 89
imp 201 37573
imp 37574 89
imp 271 37575
imp 37576 89
imp 37567 37577
imp 37578 89
spec 2921 5 5746
intro 7810
mp 37567 5746 37581
mp 37576 37582 35952
intro 37583
mp 37579 37580 37584
intro 37585
mp 2923 5746 37586
intro 37587
mp 207 37565 37588
intro 37589
dne 37590
gen 37591
gen 37592
mp 2925 37533 37593
intro 37594
mp 2890 5746 35982
mp 966 5746 20134
spec 2893 5 5746
mp 2876 37598 20126
intro 37599
mp 2895 37597 37600
intro 37601
intro 37602
mp 2899 37596 37603
intro 37604
intro 37605
gen 37606
gen 37607
gen 37608
gen 37609
mp 2907 37595 37610
intro 37611
mp 271 15390 5746
imp 35282 89
all 37614
imp 37615 89
imp 35295 89
all 37617
imp 37618 89
subst 262 5 208 5746 7810
= 7 183
imp 37621 89
all 37622
imp 37623 89
+ 1563 5
= 37625 142
imp 37626 89
all 37627
imp 37628 89
imp 37629 89
imp 37624 37630
imp 37631 89
imp 37632 89
all 37633
spec 488 1 5746
spec 487 17 37635
+ 3658 1
= 37637 283
imp 37638 89
imp 34963 37639
imp 37640 89
imp 37641 89
all 37642
imp 37643 89
imp 37644 89
all 37645
imp 37646 89
= 7 284
imp 37648 89
all 37649
imp 37650 89
+ 289 1
= 37652 420
imp 37653 89
imp 37651 37654
imp 37655 89
imp 37656 89
all 37657
imp 37658 89
imp 37659 89
all 37660
imp 37661 89
spec 37660 1 5746
imp 308 37627
imp 37664 89
spec 37642 5 5746
mp 308 5746 5746
mp 37626 37667 5746
intro 37668
mp 37665 37666 37669
intro 37670
mp 37644 37663 37671
intro 37672
mp 37662 5746 37673
intro 37674
gen 37675
mp 37628 5746 37676
intro 37677
dne 37678
intro 37679
mp 37629 5746 5746
intro 37681
intro 37682
mp 37631 5746 37683
intro 37684
dne 37685
mp 37629 37680 37686
intro 37687
mp 37624 5746 5746
intro 37689
intro 37690
mp 37631 5746 37691
intro 37692
dne 37693
mp 37624 37688 37694
intro 37695
mp 37632 37696 5746
mp 37647 5746 37697
intro 37698
gen 37699
mp 37634 37636 37700
intro 37701
dne 37702
subst 37619 208 5 37620 37703
mp 37616 5746 37704
intro 37705
gen 37706
mp 211 37613 37707
intro 37708
dne 37709
intro 37710
gen 37711
gen 37712
mp 2888 37612 37713
intro 37714
mp 102 5746 34766
spec 92 1 5746
mp 92 5746 37717
gen 28794
mp 2867 37718 37719
intro 37720
mp 2870 37716 37721
intro 37722
gen 37723
mp 2874 37715 37724
intro 37725
spec 228 0 17521
mp 2862 37727 5746
mp 112 37728 29898
intro 37729
gen 37730
mp 2864 37726 37731
intro 37732
imp 3402 3364
imp 37734 89
imp 37735 89
all 37736
imp 37737 89
imp 37738 3378
imp 37739 89
imp 37740 89
imp 3527 37741
imp 37742 89
imp 37743 89
imp 3387 37744
imp 37745 89
imp 4824 3529
imp 37747 89
imp 37748 89
all 37749
imp 37750 89
imp 37751 3537
imp 37752 89
imp 37753 89
imp 6067 37754
imp 37755 89
imp 37756 89
imp 4810 37757
imp 37758 89
= 17 142
imp 37759 37760
imp 37746 37761
imp 24609 28700
imp 32961 37763
all 37764
all 37765
spec 28341 5 28365
spec 37766 1 37767
spec 28730 127 37768
spec 37762 17 37769
mp 2840 37770 5746
mp 2801 37771 5746
mp 35331 5746 37772
intro 37773
gen 37774
mp 2851 5746 37775
intro 37776
dne 37777
intro 37778
gen 37779
intro 37780
gen 37781
gen 37782
gen 37783
gen 37784
mp 2859 37733 37785
intro 37786
imp 2740 89
imp 29940 10575
imp 10545 37789
spec 229 127 5746
spec 37790 5 37791
imp 2772 3208
all 37793
imp 37794 2623
imp 2623 37794
imp 37796 89
imp 37795 37797
imp 2817 2818
all 37799
imp 3402 3528
all 37801
imp 4824 3596
all 37803
imp 37804 18968
imp 18968 37804
imp 37806 89
imp 37805 37807
imp 37808 89
imp 3412 37809
imp 37802 37810
imp 3325 37811
imp 3312 37812
imp 5524 5804
all 37814
imp 25806 3316
all 37816
imp 37817 12902
imp 12902 37817
imp 37819 89
imp 37818 37820
imp 37821 89
imp 5539 37822
imp 37815 37823
imp 5815 37824
imp 5533 37825
all 37826
imp 21973 2315
all 37828
imp 22415 1025
all 37830
imp 37831 14941
imp 14941 37831
imp 37833 89
imp 37832 37834
imp 37835 89
imp 5821 37836
imp 37829 37837
imp 2326 37838
imp 5814 37839
all 37840
all 37841
imp 6145 2315
all 37843
imp 14809 1025
all 37845
imp 37846 2623
imp 2623 37846
imp 37848 89
imp 37847 37849
imp 37850 89
imp 6108 37851
imp 37844 37852
imp 2326 37853
imp 5303 37854
all 37855
all 37856
all 37857
spec 2636 283 5746
spec 37858 127 37859
spec 37842 142 37860
spec 37827 5 37861
spec 37813 1 37862
imp 6868 89
imp 37864 19279
spec 279 283 5746
spec 37865 51 37866
mp 37788 37867 5746
mp 2783 37863 37868
mp 2784 37869 5746
imp 3545 37802
imp 24550 37815
all 37872
imp 21973 2316
imp 37874 89
imp 37875 89
all 37876
imp 37877 89
imp 2326 5821
imp 5814 37879
imp 37880 89
imp 37878 37881
imp 37882 89
imp 37883 89
imp 2284 37884
imp 37885 89
imp 37886 89
imp 21959 37887
imp 37888 89
imp 37889 37829
all 37890
all 37891
spec 2694 283 5746
spec 37892 142 37893
spec 37873 5 37894
spec 37871 1 37895
mp 2840 37896 5746
mp 37800 37870 37897
imp 3545 3536
imp 24550 24541
all 37900
imp 37889 37880
all 37902
all 37903
spec 2699 283 5746
spec 37904 142 37905
spec 37901 5 37906
spec 37899 1 37907
mp 2840 37908 5746
mp 2783 37909 37868
mp 2784 37910 5746
mp 2829 37898 37911
mp 37795 5746 5746
intro 37913
intro 37914
mp 37798 37912 37915
intro 37916
dne 37917
imp 37759 37804
imp 5524 3316
all 37920
imp 24550 37921
all 37922
imp 21973 1025
all 37924
imp 37889 37925
all 37926
all 37927
spec 2706 283 5746
spec 37928 142 37929
spec 37923 127 37930
spec 37919 17 37931
mp 2801 37932 5746
mp 37794 37918 37933
mp 2623 37792 37934
imp 2817 3208
all 37936
imp 37937 7321
imp 7321 37937
imp 37939 89
imp 37938 37940
imp 2772 2773
all 37942
imp 4824 3528
all 37944
imp 3402 3596
all 37946
imp 37947 35693
imp 35693 37947
imp 37949 89
imp 37948 37950
imp 37951 89
imp 3412 37952
imp 37945 37953
imp 3325 37954
imp 3312 37955
imp 24767 3316
all 37957
imp 37958 2623
imp 2623 37958
imp 37960 89
imp 37959 37961
imp 37962 89
imp 5539 37963
imp 37815 37964
imp 5815 37965
imp 5533 37966
all 37967
imp 20536 1025
all 37969
imp 37970 29883
imp 29883 37970
imp 37972 89
imp 37971 37973
imp 37974 89
imp 5821 37975
imp 37829 37976
imp 2326 37977
imp 5814 37978
all 37979
all 37980
spec 37858 5 37859
spec 37981 142 37982
spec 37968 127 37983
spec 37956 17 37984
mp 2783 37985 37868
mp 2784 37986 5746
imp 37759 37945
spec 37873 127 37894
spec 37988 17 37989
mp 2801 37990 5746
mp 37943 37987 37991
imp 37759 3536
spec 37901 127 37906
spec 37993 17 37994
mp 2801 37995 5746
mp 2783 37996 37868
mp 2784 37997 5746
mp 2790 37992 37998
mp 37938 5746 5746
intro 38000
intro 38001
mp 37941 37999 38002
intro 38003
dne 38004
imp 3545 37947
spec 37923 5 37930
spec 38006 1 38007
mp 2840 38008 5746
mp 37937 38005 38009
mp 7321 37935 38010
mp 2841 5746 38011
intro 38012
imp 2817 2710
imp 38014 89
imp 38015 89
all 38016
imp 38017 89
imp 2716 2829
imp 2783 38019
imp 38020 89
imp 38018 38021
imp 38022 89
imp 38023 89
imp 2708 38024
imp 38025 89
imp 38026 89
imp 2802 38027
imp 38028 89
imp 667 2283
imp 3402 2710
imp 38031 89
imp 38032 89
all 38033
imp 38034 89
imp 2716 3412
imp 3312 38036
imp 38037 89
imp 38035 38038
imp 38039 89
imp 38040 89
imp 38030 38041
imp 38042 89
imp 38043 89
imp 3387 38044
imp 38045 89
imp 38046 2283
imp 5524 2710
imp 38048 89
imp 38049 89
all 38050
imp 38051 89
imp 2716 5539
imp 5533 38053
imp 38054 89
imp 38052 38055
imp 38056 89
imp 38057 89
imp 2708 38058
imp 38059 89
imp 38060 89
imp 5510 38061
imp 38062 89
imp 38063 1621
all 38064
spec 2730 283 5746
spec 38065 5 38066
spec 38047 1 38067
imp 206 2283
= 2659 5
imp 38070 89
imp 3402 38071
imp 38072 89
imp 38073 89
all 38074
imp 38075 89
imp 207 3375
imp 3312 38077
imp 38078 89
imp 38076 38079
imp 38080 89
imp 38081 89
imp 38069 38082
imp 38083 89
imp 38084 89
imp 3387 38085
imp 38086 89
subst 38087 142 0 5746 5746
mp 38029 38068 38088
subst 262 5 0 38089 7810
imp 667 2368
imp 34760 89
imp 2772 38092
imp 38093 89
imp 38094 89
all 38095
imp 38096 89
imp 2716 2790
imp 2783 38098
imp 38099 89
imp 38097 38100
imp 38101 89
imp 38102 89
imp 38091 38103
imp 38104 89
imp 38105 89
imp 2741 38106
imp 38107 89
imp 667 1309
imp 4824 2710
imp 38110 89
imp 38111 89
all 38112
imp 38113 89
imp 38114 38038
imp 38115 89
imp 38116 89
imp 38109 38117
imp 38118 89
imp 38119 89
imp 4810 38120
imp 38121 89
imp 38122 1309
spec 38065 127 38066
spec 38123 17 38124
imp 206 1309
= 4556 5
imp 38127 89
imp 4824 38128
imp 38129 89
imp 38130 89
all 38131
imp 38132 89
imp 207 25476
imp 3312 38134
imp 38135 89
imp 38133 38136
imp 38137 89
imp 38138 89
imp 38126 38139
imp 38140 89
imp 38141 89
imp 4810 38142
imp 38143 89
subst 38144 142 0 5746 5746
mp 38108 38125 38145
subst 10575 0 5 38090 38146
mp 2841 5746 38147
intro 38148
mp 2784 38013 38149
intro 38150
dne 38151
mp 2841 5746 38152
intro 38153
imp 3545 3387
imp 24550 5510
all 38156
imp 37889 21959
all 38158
all 38159
spec 2735 283 5746
spec 38160 142 38161
spec 38157 5 38162
spec 38155 1 38163
mp 2840 38164 5746
mp 2740 38165 5746
subst 262 5 0 38166 7810
imp 37759 4810
spec 38157 127 38162
spec 38168 17 38169
mp 2801 38170 5746
mp 2740 38171 5746
subst 10575 0 5 38167 38172
mp 2841 5746 38173
intro 38174
mp 37788 38154 38175
intro 38176
dne 38177
intro 38178
intro 38179
gen 38180
gen 38181
gen 38182
gen 38183
gen 38184
gen 38185
mp 2849 37787 38186
intro 38187
mp 2281 5746 5746
intro 38189
mp 2334 5746 5746
intro 38191
intro 38192
mp 2336 5746 38193
intro 38194
dne 38195
mp 2334 38190 38196
intro 38197
mp 2321 5746 5746
intro 38199
intro 38200
mp 2336 5746 38201
intro 38202
dne 38203
mp 2321 38198 38204
intro 38205
mp 2337 5746 5746
intro 38207
intro 38208
mp 2339 5746 38209
intro 38210
dne 38211
mp 2337 38206 38212
intro 38213
mp 2284 5746 5746
intro 38215
intro 38216
mp 2339 5746 38217
intro 38218
dne 38219
mp 2284 38214 38220
intro 38221
mp 2340 5746 5746
intro 38223
intro 38224
mp 2342 5746 38225
intro 38226
dne 38227
mp 2340 38222 38228
intro 38229
mp 2282 5746 5746
intro 38231
intro 38232
mp 2342 5746 38233
intro 38234
dne 38235
mp 2282 38230 38236
intro 38237
mp 2343 38238 5746
intro 38239
intro 38240
gen 38241
gen 38242
gen 38243
gen 38244
mp 2736 38188 38245
intro 38246
mp 667 5746 25545
intro 38248
mp 2718 5746 5746
intro 38250
intro 38251
mp 2720 5746 38252
intro 38253
dne 38254
mp 2718 38249 38255
intro 38256
mp 2715 5746 5746
intro 38258
intro 38259
mp 2720 5746 38260
intro 38261
dne 38262
mp 2715 38257 38263
intro 38264
mp 2721 5746 5746
intro 38266
intro 38267
mp 2723 5746 38268
intro 38269
dne 38270
mp 2721 38265 38271
intro 38272
mp 2708 5746 5746
intro 38274
intro 38275
mp 2723 5746 38276
intro 38277
dne 38278
mp 2708 38273 38279
intro 38280
mp 2724 5746 5746
intro 38282
intro 38283
mp 2726 5746 38284
intro 38285
dne 38286
mp 2724 38281 38287
intro 38288
mp 2367 5746 5746
intro 38290
intro 38291
mp 2726 5746 38292
intro 38293
dne 38294
mp 2367 38289 38295
intro 38296
mp 2727 38297 5746
intro 38298
gen 38299
gen 38300
gen 38301
mp 2731 38247 38302
intro 38303
spec 1023 5 5746
imp 2658 2660
imp 2801 38306
imp 4824 3364
imp 38308 89
imp 38309 89
all 38310
imp 38311 89
imp 38312 3378
imp 38313 89
imp 38314 89
imp 6067 38315
imp 38316 89
imp 38317 89
imp 4810 38318
imp 38319 89
imp 2772 2818
imp 38320 38321
all 38322
imp 3563 3528
imp 25069 38324
all 38325
all 38326
imp 5803 2661
imp 38328 89
imp 38329 89
all 38330
imp 38331 89
= 5816 17
imp 38333 89
all 38334
imp 38335 89
imp 38336 89
imp 2381 38337
imp 5814 38338
imp 38339 89
imp 38332 38340
imp 38341 89
imp 38342 89
imp 2644 38343
imp 38344 89
imp 38345 89
imp 5773 38346
imp 38347 89
imp 5524 2315
imp 38348 38349
all 38350
all 38351
all 38352
spec 2688 142 5746
spec 38353 127 38354
spec 38327 17 38355
spec 38323 5 38356
spec 38307 1 38357
mp 2682 38358 5746
mp 2314 38359 5746
mp 2315 38305 38360
intro 38361
intro 38362
gen 38363
intro 38364
gen 38365
gen 38366
gen 38367
gen 38368
mp 2707 38304 38369
intro 38370
mp 2326 29538 5746
intro 38372
mp 2334 38373 38196
intro 38374
mp 2321 38375 38204
intro 38376
mp 2337 38377 38212
intro 38378
mp 2284 38379 38220
intro 38380
mp 2340 38381 38228
intro 38382
mp 2282 38383 38236
intro 38384
mp 2343 38385 5746
intro 38386
intro 38387
intro 38388
gen 38389
gen 38390
gen 38391
gen 38392
mp 2700 38371 38393
intro 38394
intro 38360
gen 38396
intro 38397
gen 38398
gen 38399
gen 38400
gen 38401
mp 2695 38395 38402
intro 38403
= 19972 142
imp 2647 2519
imp 38406 89
imp 38407 89
imp 415 38408
imp 38409 89
imp 38410 89
all 38411
imp 38412 89
imp 38413 89
all 38414
imp 38415 89
imp 2761 748
imp 38417 89
imp 38418 89
imp 415 38419
imp 38420 89
imp 38421 89
all 38422
imp 38423 89
imp 38424 89
all 38425
imp 38426 89
imp 2772 119
imp 38427 38428
imp 4813 1290
imp 38430 89
imp 38431 89
imp 415 38432
imp 38433 89
imp 38434 89
all 38435
imp 38436 89
imp 38437 89
all 38438
imp 38439 89
imp 4824 119
imp 38440 38441
all 38442
imp 5513 1586
imp 38444 89
imp 38445 89
imp 415 38446
imp 38447 89
imp 38448 89
all 38449
imp 38450 89
imp 38451 89
all 38452
imp 38453 89
imp 5524 119
imp 38454 38455
all 38456
all 38457
spec 2441 283 5746
spec 38458 127 38459
spec 38443 1 38460
spec 38429 5 38461
mp 2658 38462 5746
mp 38416 38463 5746
subst 2773 1 5 38464 5746
intro 38465
mp 2660 5746 5746
intro 38467
intro 38468
mp 2662 5746 38469
intro 38470
dne 38471
mp 2660 38466 38472
intro 38473
mp 2658 5746 5746
intro 38475
intro 38476
mp 2662 5746 38477
intro 38478
dne 38479
mp 2658 38474 38480
intro 38481
mp 2663 38482 5746
mp 38405 5746 38483
intro 38484
gen 38485
mp 2665 5746 38486
intro 38487
dne 38488
intro 38489
mp 2673 5746 5746
intro 38491
intro 38492
mp 2675 5746 38493
intro 38494
dne 38495
mp 2673 38490 38496
intro 38497
mp 2666 5746 5746
intro 38499
intro 38500
mp 2675 5746 38501
intro 38502
dne 38503
mp 2666 38498 38504
intro 38505
mp 2676 5746 5746
intro 38507
intro 38508
mp 2678 5746 38509
intro 38510
dne 38511
mp 2676 38506 38512
intro 38513
mp 2644 5746 5746
intro 38515
intro 38516
mp 2678 5746 38517
intro 38518
dne 38519
mp 2644 38514 38520
intro 38521
mp 2679 5746 5746
intro 38523
intro 38524
mp 2681 5746 38525
intro 38526
dne 38527
mp 2679 38522 38528
intro 38529
mp 2643 5746 5746
intro 38531
intro 38532
mp 2681 5746 38533
intro 38534
dne 38535
mp 2643 38530 38536
intro 38537
mp 2682 38538 5746
intro 38539
intro 38540
gen 38541
gen 38542
gen 38543
gen 38544
gen 38545
mp 2689 38404 38546
intro 38547
imp 2582 89
all 38549
imp 632 2758
all 38551
all 38552
imp 38553 650
imp 38554 89
imp 38555 89
imp 415 38556
imp 38557 89
imp 38558 89
all 38559
imp 38560 89
imp 38561 89
all 38562
imp 38563 89
imp 38564 89
all 38565
imp 38566 89
spec 2415 142 5746
spec 38567 5 38568
imp 4234 89
all 38570
imp 632 3348
all 38572
all 38573
imp 38574 650
imp 38575 89
imp 38576 89
imp 415 38577
imp 38578 89
imp 38579 89
all 38580
imp 38581 89
imp 38582 89
all 38583
imp 38584 89
imp 38585 89
all 38586
imp 38587 89
spec 2415 283 5746
spec 38588 142 38589
= 31855 283
imp 38591 89
all 38592
imp 38593 89
= 31855 3228
imp 38595 89
all 38596
imp 38597 89
= 30297 163
imp 38599 89
all 38600
imp 38601 89
imp 38602 5538
imp 2326 38603
* 161 1
= 38605 3006
imp 38606 89
all 38607
imp 38608 89
imp 38609 2420
imp 2381 38610
all 38611
spec 2547 5 5746
spec 38612 420 38613
spec 38604 17 38614
subst 34759 19972 142 5746 34764
subst 14974 19972 0 34762 38616
mp 1309 5746 38617
intro 38618
mp 3504 38615 38619
= 30297 5
imp 38621 89
all 38622
imp 38623 89
subst 38624 142 19972 38616 5746
mp 38598 38620 38625
mp 28232 5746 38626
intro 38627
= 31855 5
imp 38629 89
all 38630
imp 38631 89
= 30297 17
imp 38633 89
all 38634
imp 38635 89
imp 2420 38624
imp 38636 38637
* 36875 1
= 38639 17
imp 38640 89
all 38641
imp 38642 89
= 38639 5
imp 38644 89
all 38645
imp 38646 89
imp 2420 38647
imp 38643 38648
all 38649
spec 2424 421 5746
spec 38650 1 38651
spec 38638 142 38652
imp 19025 2758
all 38654
all 38655
s 36875
+ 38657 1
= 38658 19030
imp 38659 89
all 38660
imp 38661 89
+ 19035 36875
= 17 38663
imp 38664 89
all 38665
imp 38666 89
imp 38667 89
imp 38662 38668
imp 38669 89
imp 38670 89
imp 38656 38671
imp 38672 89
imp 38673 89
imp 415 38674
imp 38675 89
imp 38676 89
all 38677
imp 38678 89
imp 38679 89
all 38680
imp 38681 89
= 282 420
imp 38683 89
all 38684
imp 38685 89
imp 19085 3348
all 38687
all 38688
* 283 671
s 38690
+ 38691 1
= 38692 19090
imp 38693 89
all 38694
imp 38695 89
+ 19095 38690
= 17 38697
imp 38698 89
all 38699
imp 38700 89
imp 38701 89
imp 38696 38702
imp 38703 89
imp 38704 89
imp 38689 38705
imp 38706 89
imp 38707 89
imp 415 38708
imp 38709 89
imp 38710 89
all 38711
imp 38712 89
imp 38713 89
all 38714
imp 38715 89
imp 7261 38624
imp 38716 38717
imp 26379 38718
= 5575 558
imp 38720 89
all 38721
imp 38722 89
imp 4269 5246
all 38724
all 38725
= 282 4275
imp 38727 89
all 38728
imp 38729 89
+ 4280 142
= 17 38731
imp 38732 89
all 38733
imp 38734 89
imp 38735 89
imp 38730 38736
imp 38737 89
imp 38738 89
imp 38726 38739
imp 38740 89
imp 38741 89
imp 415 38742
imp 38743 89
imp 38744 89
all 38745
imp 38746 89
imp 38747 89
all 38748
imp 38749 89
imp 6864 2420
imp 38750 38751
imp 38723 38752
all 38753
imp 2077 5789
all 38755
all 38756
imp 38757 2097
imp 38758 89
imp 38759 89
imp 415 38760
imp 38761 89
imp 38762 89
all 38763
imp 38764 89
imp 38765 89
all 38766
imp 38767 89
imp 21973 2420
imp 38768 38769
imp 20229 38770
all 38771
all 38772
imp 14840 2519
imp 38774 89
imp 38775 89
imp 415 38776
imp 38777 89
imp 38778 89
all 38779
imp 38780 89
imp 38781 89
all 38782
imp 38783 89
imp 6145 2420
imp 38784 38785
imp 147 38786
all 38787
all 38788
all 38789
spec 2537 420 5746
spec 38790 304 38791
spec 38773 283 38792
spec 38754 421 38793
spec 38719 1 38794
= 1311 142
imp 38796 89
all 38797
imp 38798 89
imp 38799 89
spec 37865 127 37866
mp 38800 38801 5746
mp 38686 38795 38802
imp 4953 2519
imp 38804 89
imp 38805 89
imp 415 38806
imp 38807 89
imp 38808 89
all 38809
imp 38810 89
imp 38811 89
all 38812
imp 38813 89
* 127 671
s 38815
+ 38816 1
= 38817 19090
imp 38818 89
all 38819
imp 38820 89
+ 19095 38815
= 17 38822
imp 38823 89
all 38824
imp 38825 89
imp 38826 89
imp 38821 38827
imp 38828 89
imp 38829 89
imp 38689 38830
imp 38831 89
imp 38832 89
imp 415 38833
imp 38834 89
imp 38835 89
all 38836
imp 38837 89
imp 38838 89
all 38839
imp 38840 89
imp 3362 38841
imp 505 5246
all 38843
all 38844
* 127 1242
s 38846
+ 38847 1
= 38848 528
imp 38849 89
all 38850
imp 38851 89
+ 533 38846
= 17 38853
imp 38854 89
all 38855
imp 38856 89
imp 38857 89
imp 38852 38858
imp 38859 89
imp 38860 89
imp 38845 38861
imp 38862 89
imp 38863 89
imp 415 38864
imp 38865 89
imp 38866 89
all 38867
imp 38868 89
imp 38869 89
all 38870
imp 38871 89
imp 7276 38872
all 38873
spec 2276 420 5746
spec 38874 127 38875
spec 38842 5 38876
mp 38814 38877 5746
mp 38682 38803 38878
mp 4234 38879 5746
mp 38632 38653 38880
imp 7261 3208
spec 38882 1 5746
mp 4234 38883 5746
mp 915 38881 38884
mp 38594 38628 38885
intro 38886
imp 3362 2773
spec 38888 5 5746
mp 38814 38889 5746
mp 38405 38887 38890
mp 89 5746 38891
intro 38892
gen 38893
mp 38571 38590 38894
intro 38895
dne 38896
mp 89 5746 38897
intro 38898
gen 38899
mp 38550 38569 38900
intro 38901
dne 38902
intro 38903
dne 38904
intro 38905
mp 2624 5746 38906
imp 4964 89
all 38908
spec 38588 17 38589
imp 2420 2331
imp 37165 38911
all 38912
spec 2424 5 5746
spec 38913 1 38914
spec 2422 142 38915
imp 4223 1290
imp 38917 89
imp 38918 89
imp 415 38919
imp 38920 89
imp 38921 89
all 38922
imp 38923 89
imp 38924 89
all 38925
imp 38926 89
= 3326 283
imp 38928 89
all 38929
imp 38930 89
imp 5917 1266
imp 38932 89
imp 38933 89
imp 415 38934
imp 38935 89
imp 38936 89
all 38937
imp 38938 89
imp 38939 89
all 38940
imp 38941 89
imp 3362 2385
imp 38942 38943
imp 38931 38944
= 5505 420
imp 38946 89
all 38947
imp 38948 89
imp 5249 1687
imp 38950 89
imp 38951 89
imp 415 38952
imp 38953 89
imp 38954 89
all 38955
imp 38956 89
imp 38957 89
all 38958
imp 38959 89
imp 27413 2420
imp 38960 38961
imp 38949 38962
all 38963
= 5768 127
imp 38965 89
all 38966
imp 38967 89
imp 6180 3827
imp 38969 89
imp 38970 89
imp 415 38971
imp 38972 89
imp 38973 89
all 38974
imp 38975 89
imp 38976 89
all 38977
imp 38978 89
imp 38979 38769
imp 38968 38980
all 38981
all 38982
spec 38790 283 38791
spec 38983 127 38984
spec 38964 5 38985
spec 38945 1 38986
mp 38799 38987 5746
mp 38927 38988 5746
mp 4964 38989 5746
mp 2420 38916 38990
spec 913 17 5746
spec 38888 1 5746
mp 4964 38993 5746
mp 2660 38992 38994
intro 38995
mp 915 38991 38996
mp 36095 5746 38997
intro 38998
gen 38999
mp 38909 38910 39000
intro 39001
dne 39002
intro 39003
gen 39004
intro 39005
mp 2625 38907 39006
intro 39007
intro 39008
intro 39009
intro 39010
intro 39011
gen 39012
gen 39013
gen 39014
gen 39015
gen 39016
mp 2637 38548 39017
intro 39018
spec 844 1 5746
spec 213 127 5746
mp 2381 39021 5746
= 163 17
* 163 208
= 39024 235
* 161 208
* 127 208
= 39026 39027
= 161 127
imp 39028 39029
* 2465 208
= 39031 236
= 2465 5
imp 39032 39033
all 39034
spec 244 163 5746
spec 39035 17 39036
spec 39030 1 39037
= 38605 842
* 161 283
= 39040 1
* 3426 17
= 39042 1
= 2585 35865
spec 66 142 5746
spec 39044 17 39045
subst 39043 161 3223 39046 5746
= 1 39042
* 34592 17
= 39049 1
* 142 3218
= 39051 1
* 5146 142
spec 33941 142 33942
= 39040 35865
refl 34813
law 39056
subst 39055 163 5146 19399 39057
= 1 39040
* 142 70
= 38605 39060
spec 33928 5 33929
spec 39061 142 39062
subst 39059 34813 34804 39063 39057
subst 39052 34813 39053 39058 39064
subst 39052 39053 33883 39054 39065
* 142 18969
= 39067 2327
spec 39044 5 39045
refl 34824
law 39070
subst 39068 3006 25730 39069 39071
* 34592 1
* 142 2585
= 39073 39074
spec 33928 142 33929
spec 39075 5 39076
subst 39050 34824 34804 39072 39077
subst 39050 34804 33883 39066 39078
= 39042 2659
spec 39044 127 39045
refl 34789
law 39082
subst 39080 3100 24713 39081 39083
subst 39043 34801 33883 39079 39084
subst 39048 34789 33883 39085 39083
subst 39041 39053 33883 39054 39058
subst 39041 33883 34789 39086 39087
subst 39041 34789 3223 39047 39088
subst 39039 142 208 5746 39089
mp 39025 39038 39090
mp 39023 5746 39091
intro 39092
gen 39093
mp 7249 39022 39094
intro 39095
dne 39096
mp 2417 39020 39097
intro 39098
mp 846 5746 39099
intro 39100
gen 39101
mp 2542 5746 39102
intro 39103
dne 39104
intro 39105
intro 39106
gen 39107
gen 39108
gen 39109
mp 2548 39019 39110
intro 39111
spec 38588 1 38589
imp 2761 1454
imp 39114 89
imp 39115 89
imp 415 39116
imp 39117 89
imp 39118 89
all 39119
imp 39120 89
imp 39121 89
all 39122
imp 39123 89
= 33743 734
imp 39125 89
all 39126
imp 39127 89
+ 739 30058
= 17 39129
imp 39130 89
all 39131
imp 39132 89
imp 39133 89
imp 39128 39134
imp 39135 89
imp 39136 89
imp 2761 39137
imp 39138 89
imp 39139 89
imp 415 39140
imp 39141 89
imp 39142 89
all 39143
imp 39144 89
imp 39145 89
all 39146
imp 39147 89
* 506 142
s 39149
+ 39150 1
= 39151 698
imp 39152 89
all 39153
imp 39154 89
+ 703 39149
= 17 39156
imp 39157 89
all 39158
imp 39159 89
imp 39160 89
imp 39155 39161
imp 39162 89
imp 39163 89
imp 4813 39164
imp 39165 89
imp 39166 89
imp 415 39167
imp 39168 89
imp 39169 89
all 39170
imp 39171 89
imp 39172 89
all 39173
imp 39174 89
imp 4824 37120
imp 39175 39176
imp 25795 1969
imp 39178 89
imp 39179 89
imp 415 39180
imp 39181 89
imp 39182 89
all 39183
imp 39184 89
imp 39185 89
all 39186
imp 39187 89
imp 25806 119
imp 39188 39189
all 39190
imp 21962 1586
imp 39192 89
imp 39193 89
imp 415 39194
imp 39195 89
imp 39196 89
all 39197
imp 39198 89
imp 39199 89
all 39200
imp 39201 89
imp 21973 119
imp 39202 39203
all 39204
all 39205
spec 2441 420 5746
spec 39206 142 39207
spec 39191 842 39208
spec 39177 17 39209
imp 1039 3348
all 39211
all 39212
= 39151 12842
imp 39214 89
all 39215
imp 39216 89
+ 12847 39149
= 17 39218
imp 39219 89
all 39220
imp 39221 89
imp 39222 89
imp 39217 39223
imp 39224 89
imp 39225 89
imp 39213 39226
imp 39227 89
imp 39228 89
imp 415 39229
imp 39230 89
imp 39231 89
all 39232
imp 39233 89
imp 39234 89
all 39235
imp 39236 89
+ 1242 506
= 184 39238
imp 39239 89
all 39240
imp 39241 89
imp 39242 3348
all 39243
all 39244
s 5174
+ 39246 1
+ 724 283
s 39248
* 39249 5
s 39250
= 39247 39251
imp 39252 89
all 39253
imp 39254 89
* 1 39251
+ 39256 5174
= 17 39257
imp 39258 89
all 39259
imp 39260 89
imp 39261 89
imp 39255 39262
imp 39263 89
imp 39264 89
imp 39245 39265
imp 39266 89
imp 39267 89
imp 415 39268
imp 39269 89
imp 39270 89
all 39271
imp 39272 89
imp 39273 89
all 39274
imp 39275 89
imp 3563 39276
imp 25663 5246
all 39278
all 39279
s 10486
+ 39281 1
= 39282 25670
imp 39283 89
all 39284
imp 39285 89
+ 25675 10486
= 17 39287
imp 39288 89
all 39289
imp 39290 89
imp 39291 89
imp 39286 39292
imp 39293 89
imp 39294 89
imp 39280 39295
imp 39296 89
imp 39297 89
imp 415 39298
imp 39299 89
imp 39300 89
all 39301
imp 39302 89
imp 39303 89
all 39304
imp 39305 89
imp 7276 39306
all 39307
imp 33785 5789
all 39309
all 39310
imp 39311 33806
imp 39312 89
imp 39313 89
imp 415 39314
imp 39315 89
imp 39316 89
all 39317
imp 39318 89
imp 39319 89
all 39320
imp 39321 89
imp 25197 39322
all 39323
all 39324
imp 7261 39325
spec 25718 283 25719
spec 39326 127 39327
mp 5599 39328 5746
spec 39308 5 39329
spec 39277 1 39330
mp 38564 39331 5746
subst 39237 1003 142 5746 39332
mp 39148 39210 39333
mp 39124 39334 5746
= 842 842
= 2327 3006
imp 39337 89
spec 39338 1 5746
mp 39336 39339 34716
intro 39340
subst 2589 842 17 39335 39341
mp 3032 5746 39342
intro 39343
gen 39344
mp 38566 39113 39345
intro 39346
dne 39347
mp 846 5746 39348
intro 39349
gen 39350
mp 146 5746 39351
intro 39352
dne 39353
intro 39354
intro 39355
intro 39356
gen 39357
gen 39358
gen 39359
gen 39360
gen 39361
mp 2538 39112 39362
intro 39363
imp 505 2300
all 39365
all 39366
imp 39367 542
imp 39368 89
imp 39369 89
imp 415 39370
imp 39371 89
imp 39372 89
all 39373
imp 39374 89
imp 39375 89
all 39376
imp 39377 89
+ 558 501
= 184 39379
imp 39380 89
all 39381
imp 39382 89
imp 39383 2300
all 39384
all 39385
+ 420 281
s 39387
* 39388 5
s 39389
= 2467 39390
imp 39391 89
all 39392
imp 39393 89
* 1 39390
+ 39395 2465
= 17 39396
imp 39397 89
all 39398
imp 39399 89
imp 39400 89
imp 39394 39401
imp 39402 89
imp 39403 89
imp 39386 39404
imp 39405 89
imp 39406 89
imp 415 39407
imp 39408 89
imp 39409 89
all 39410
imp 39411 89
imp 39412 89
all 39413
imp 39414 89
imp 39378 39415
all 39416
imp 2498 39417
all 39418
imp 28767 457
imp 39420 89
imp 39421 89
imp 415 39422
imp 39423 89
imp 39424 89
all 39425
imp 39426 89
imp 39427 89
all 39428
imp 39429 89
= 184 14996
imp 39431 89
all 39432
imp 39433 89
imp 39434 574
all 39435
all 39436
* 18136 5
s 39438
= 25594 39439
imp 39440 89
all 39441
imp 39442 89
* 1 39439
+ 39444 3100
= 17 39445
imp 39446 89
all 39447
imp 39448 89
imp 39449 89
imp 39443 39450
imp 39451 89
imp 39452 89
imp 39437 39453
imp 39454 89
imp 39455 89
imp 415 39456
imp 39457 89
imp 39458 89
all 39459
imp 39460 89
imp 39461 89
all 39462
imp 39463 89
imp 39430 39464
all 39465
ind 2498
= 184 30243
imp 39468 89
all 39469
imp 39470 89
imp 39471 2300
all 39472
all 39473
* 22286 5
s 39475
= 444 39476
imp 39477 89
all 39478
imp 39479 89
* 1 39476
+ 39481 127
= 17 39482
imp 39483 89
all 39484
imp 39485 89
imp 39486 89
imp 39480 39487
imp 39488 89
imp 39489 89
imp 39474 39490
imp 39491 89
imp 39492 89
imp 415 39493
imp 39494 89
imp 39495 89
all 39496
imp 39497 89
imp 39498 89
all 39499
imp 39500 89
imp 28649 469
spec 471 127 5746
spec 39502 1 39503
mp 39430 39504 5746
subst 4901 1 51 39505 7228
spec 53 5 5746
subst 34906 51 1 39506 39507
subst 29969 59 5 39508 29971
imp 1039 2300
all 39510
all 39511
= 695 12842
imp 39513 89
all 39514
imp 39515 89
+ 12847 283
= 17 39517
imp 39518 89
all 39519
imp 39520 89
imp 39521 89
imp 39516 39522
imp 39523 89
imp 39524 89
imp 39512 39525
imp 39526 89
imp 39527 89
imp 415 39528
imp 39529 89
imp 39530 89
all 39531
imp 39532 89
imp 39533 89
all 39534
imp 39535 89
= 1 15192
refl 18517
law 39538
subst 39537 18517 17 18568 39539
subst 39536 17 18517 39540 5746
subst 39501 5 59 39509 39541
intro 39542
gen 39543
mp 39466 39467 39544
= 5 35865
imp 39546 89
imp 2582 39547
imp 39548 89
imp 39549 89
all 39550
imp 5115 2568
all 39552
all 39553
imp 39554 5134
imp 39555 89
imp 39556 89
imp 415 39557
imp 39558 89
imp 39559 89
all 39560
imp 39561 89
imp 39562 89
all 39563
imp 39564 89
= 5 17591
imp 39566 89
imp 4964 39567
imp 39568 89
imp 39569 89
all 39570
imp 39571 89
imp 39565 39572
imp 505 2758
all 39574
all 39575
imp 39576 542
imp 39577 89
imp 39578 89
imp 415 39579
imp 39580 89
imp 39581 89
all 39582
imp 39583 89
imp 39584 89
all 39585
imp 39586 89
= 5 17622
imp 39588 89
imp 3563 39589
imp 39590 89
imp 39591 89
all 39592
imp 39593 89
imp 39587 39594
all 39595
spec 615 142 5746
spec 39596 5 39597
spec 39573 1 39598
mp 39378 39599 5746
+ 724 732
= 184 39601
imp 39602 89
all 39603
imp 39604 89
imp 39605 2568
all 39606
all 39607
+ 506 284
s 39609
* 39610 5
s 39611
= 19366 39612
imp 39613 89
all 39614
imp 39615 89
* 1 39612
+ 39617 19364
= 17 39618
imp 39619 89
all 39620
imp 39621 89
imp 39622 89
imp 39616 39623
imp 39624 89
imp 39625 89
imp 39608 39626
imp 39627 89
imp 39628 89
imp 415 39629
imp 39630 89
imp 39631 89
all 39632
imp 39633 89
imp 39634 89
all 39635
imp 39636 89
+ 671 696
= 184 39638
imp 39639 89
all 39640
imp 39641 89
imp 39642 2758
all 39643
all 39644
s 39379
* 39646 5
s 39647
= 444 39648
imp 39649 89
all 39650
imp 39651 89
* 1 39648
+ 39653 127
= 17 39654
imp 39655 89
all 39656
imp 39657 89
imp 39658 89
imp 39652 39659
imp 39660 89
imp 39661 89
imp 39645 39662
imp 39663 89
imp 39664 89
imp 415 39665
imp 39666 89
imp 39667 89
all 39668
imp 39669 89
imp 39670 89
all 39671
imp 39672 89
* 842 283
* 3006 420
= 39675 1
* 127 35865
* 142 421
= 39678 2327
subst 262 5 35865 5746 7810
refl 39677
law 39681
subst 39679 35865 5 39680 39682
* 1 2247
= 1 39678
= 39678 1
* 605 283
spec 33914 283 33915
= 39675 17591
refl 39674
law 39690
subst 39689 842 605 33920 39691
= 1 39675
spec 29456 283 33930
subst 39693 39674 39677 39694 39691
subst 39686 39674 39687 39692 39695
subst 39686 39687 39684 39688 39696
subst 39685 39677 39684 39697 39682
subst 39676 39687 39684 39688 39692
subst 39676 39684 39677 39698 39699
subst 39676 39677 163 39683 39700
imp 1039 2758
all 39702
all 39703
* 39149 724
s 39705
+ 39706 1
= 39707 12842
imp 39708 89
all 39709
imp 39710 89
+ 12847 39705
= 17 39712
imp 39713 89
all 39714
imp 39715 89
imp 39716 89
imp 39711 39717
imp 39718 89
imp 39719 89
imp 39704 39720
imp 39721 89
imp 39722 89
imp 415 39723
imp 39724 89
imp 39725 89
all 39726
imp 39727 89
imp 39728 89
all 39729
imp 39730 89
+ 142 183
= 20161 1
+ 51 20520
+ 283 304
= 1 39735
= 39735 1
+ 142 17838
+ 283 18072
= 39739 1
+ 51 148
+ 51 1240
= 39742 267
refl 39741
law 39744
subst 39743 148 20520 27286 39745
spec 18091 17 18092
subst 39740 39741 39734 39746 39747
= 39735 2638
refl 39732
law 39750
subst 39749 183 17838 18578 39751
subst 39737 39738 39734 39748 39752
subst 39736 39732 39734 39753 39751
+ 20520 51
+ 127 283
+ 39756 51
= 39757 1
+ 17 18071
spec 24199 142 24205
+ 17 18110
+ 127 18133
= 39762 128
refl 39761
law 39764
subst 39763 18110 18071 18132 39765
+ 39756 1
+ 127 2638
= 39767 39768
spec 24236 142 24237
spec 39769 51 39770
subst 39758 39761 39759 39766 39771
subst 39758 39759 39734 39760 39772
s 20520
= 1 39757
+ 20520 0
s 39776
+ 39756 0
s 39778
= 39779 208
add0 20520
law 39781
refl 39777
law 39783
subst 39780 39776 20520 39782 39784
addS 20520 0
law 39786
subst 39758 39777 39774 39785 39787
refl 39755
law 39789
subst 39775 39755 39774 39788 39790
= 20161 208
refl 5038
law 39793
subst 39792 148 20520 27286 39794
subst 39733 39774 39755 39791 39795
subst 39733 39755 39734 39773 39796
subst 39733 39734 39732 39754 39797
imp 4563 2568
all 39799
all 39800
= 33743 4570
imp 39802 89
all 39803
imp 39804 89
+ 4575 30058
= 17 39806
imp 39807 89
all 39808
imp 39809 89
imp 39810 89
imp 39805 39811
imp 39812 89
imp 39813 89
imp 39801 39814
imp 39815 89
imp 39816 89
imp 415 39817
imp 39818 89
imp 39819 89
all 39820
imp 39821 89
imp 39822 89
all 39823
imp 39824 89
imp 25432 2758
all 39826
all 39827
imp 39828 25452
imp 39829 89
imp 39830 89
imp 415 39831
imp 39832 89
imp 39833 89
all 39834
imp 39835 89
imp 39836 89
all 39837
imp 39838 89
s 25428
= 184 39840
imp 39841 89
all 39842
imp 39843 89
imp 39844 2758
all 39845
all 39846
s 31686
+ 39848 1
s 25436
* 39850 5
s 39851
= 39849 39852
imp 39853 89
all 39854
imp 39855 89
* 1 39852
+ 39857 31686
= 17 39858
imp 39859 89
all 39860
imp 39861 89
imp 39862 89
imp 39856 39863
imp 39864 89
imp 39865 89
imp 39847 39866
imp 39867 89
imp 39868 89
imp 415 39869
imp 39870 89
imp 39871 89
all 39872
imp 39873 89
imp 39874 89
all 39875
imp 39876 89
imp 39839 39877
imp 505 3348
all 39879
all 39880
= 38817 528
imp 39882 89
all 39883
imp 39884 89
+ 533 38815
= 17 39886
imp 39887 89
all 39888
imp 39889 89
imp 39890 89
imp 39885 39891
imp 39892 89
imp 39893 89
imp 39881 39894
imp 39895 89
imp 39896 89
imp 415 39897
imp 39898 89
imp 39899 89
all 39900
imp 39901 89
imp 39902 89
all 39903
imp 39904 89
imp 38585 39905
all 39906
spec 2276 283 5746
spec 39907 148 39908
spec 39878 842 39909
= 39247 25438
imp 39911 89
all 39912
imp 39913 89
+ 25443 5174
= 17 39915
imp 39916 89
all 39917
imp 39918 89
imp 39919 89
imp 39914 39920
imp 39921 89
imp 39922 89
imp 39828 39923
imp 39924 89
imp 39925 89
imp 415 39926
imp 39927 89
imp 39928 89
all 39929
imp 39930 89
imp 39931 89
all 39932
imp 39933 89
imp 4964 39934
spec 39935 1 5746
mp 2582 39936 5746
mp 39825 39910 39937
subst 39731 5038 39732 39798 39938
subst 39673 39674 163 39701 39939
intro 39940
mp 39546 5746 5746
intro 39942
intro 39943
mp 39548 5746 39944
intro 39945
dne 39946
mp 39546 39941 39947
intro 39948
mp 2582 5746 5746
intro 39950
intro 39951
mp 39548 5746 39952
intro 39953
dne 39954
mp 2582 39949 39955
intro 39956
mp 39549 39957 5746
mp 39637 5746 39958
intro 39959
gen 39960
mp 39551 39600 39961
intro 39962
dne 39963
intro 39964
gen 39965
intro 39966
gen 39967
mp 39419 39545 39968
intro 39969
gen 39970
gen 39971
gen 39972
mp 2503 39364 39973
intro 39974
= 282 5120
imp 39976 89
all 39977
imp 39978 89
+ 5125 142
= 17 39980
imp 39981 89
all 39982
imp 39983 89
imp 39984 89
imp 39979 39985
imp 39986 89
imp 39987 89
imp 5118 39988
imp 39989 89
imp 39990 89
imp 415 39991
imp 39992 89
imp 39993 89
all 39994
imp 39995 89
imp 39996 89
all 39997
imp 39998 89
imp 5145 119
imp 39999 40000
all 40001
all 40002
imp 2440 40003
all 40004
imp 419 522
all 40006
all 40007
imp 40008 1478
imp 40009 89
imp 40010 89
imp 415 40011
imp 40012 89
imp 40013 89
all 40014
imp 40015 89
imp 40016 89
all 40017
imp 40018 89
imp 40008 457
imp 40020 89
imp 40021 89
imp 415 40022
imp 40023 89
imp 40024 89
all 40025
imp 40026 89
imp 40027 89
all 40028
imp 40029 89
imp 40030 119
imp 40019 40031
all 40032
all 40033
ind 2440
imp 39430 469
spec 471 17 5746
spec 40036 1 40037
mp 40030 40038 5746
subst 4901 1 51 40039 7228
spec 40036 5 40037
mp 40019 40041 5746
subst 3115 51 1 40040 40042
intro 40043
intro 40044
gen 40045
gen 40046
mp 40034 40035 40047
= 17 4556
imp 40049 89
imp 3975 40050
imp 40051 89
imp 40052 89
all 40053
imp 2617 39547
imp 40055 89
imp 40056 89
all 40057
imp 40058 89
imp 19079 40059
imp 19192 542
imp 40061 89
imp 40062 89
imp 415 40063
imp 40064 89
imp 40065 89
all 40066
imp 40067 89
imp 40068 89
all 40069
imp 40070 89
imp 2817 39567
imp 40072 89
imp 40073 89
all 40074
imp 40075 89
imp 40071 40076
all 40077
spec 615 127 5746
spec 40078 17 40079
spec 40060 5 40080
mp 39999 40081 5746
= 17 35865
imp 40083 89
imp 2617 40084
imp 40085 89
imp 40086 89
all 40087
imp 4234 39567
imp 40089 89
imp 40090 89
all 40091
imp 40092 89
imp 19139 40093
spec 39596 127 39597
spec 40094 5 40095
mp 19055 40096 5746
= 17704 1
mp 40083 5746 5746
intro 40099
intro 40100
mp 40085 5746 40101
intro 40102
dne 40103
subst 2889 17 35865 40104 8418
= 17704 17591
imp 4223 712
imp 40107 89
imp 40108 89
imp 415 40109
imp 40110 89
imp 40111 89
all 40112
imp 40113 89
imp 40114 89
all 40115
imp 40116 89
imp 4234 3115
imp 40117 40118
imp 5917 1969
imp 40120 89
imp 40121 89
imp 415 40122
imp 40123 89
imp 40124 89
all 40125
imp 40126 89
imp 40127 89
all 40128
imp 40129 89
imp 7261 119
imp 40130 40131
all 40132
spec 40133 5 5746
spec 40119 1 40134
= 127 2203
imp 40136 89
imp 29527 40137
mp 29527 5746 5746
intro 40139
intro 40140
mp 40138 5746 40141
intro 40142
dne 40143
mp 29527 40135 40144
mp 2617 5746 5746
intro 40146
intro 40147
mp 40085 5746 40148
intro 40149
dne 40150
mp 2617 40145 40151
subst 40106 5 1 40152 25554
subst 40098 35865 17 40105 40153
mp 40136 5746 5746
intro 40155
intro 40156
mp 40138 5746 40157
intro 40158
dne 40159
subst 10575 2203 17 40154 40160
mp 26277 5746 40161
intro 40162
gen 40163
mp 40088 40097 40164
intro 40165
dne 40166
mp 37 5746 40167
intro 40168
gen 40169
mp 40054 40082 40170
intro 40171
dne 40172
intro 40173
intro 40174
gen 40175
gen 40176
intro 40177
gen 40178
mp 40005 40048 40179
gen 40180
mp 2442 39975 40181
intro 40182
= 29455 17
spec 37188 59 5746
* 283 69
= 40186 1
* 18969 5
= 40188 1
= 40188 64
refl 29454
law 40191
subst 40190 3006 127 5746 40192
subst 40189 842 17 5746 40193
= 1 40188
* 283 70
= 34657 40196
* 17950 1
* 420 59
= 40198 40199
all 40200
spec 86 142 5746
spec 40201 5 40202
spec 40197 1 40203
subst 40195 29454 29455 40204 40192
subst 40187 29454 17 40194 40205
mp 40184 40185 40206
intro 40207
mp 37190 5746 40208
intro 40209
gen 40210
mp 845 5746 40211
intro 40212
dne 40213
mp 37165 5746 40214
intro 40215
gen 40216
mp 845 5746 40217
intro 40218
dne 40219
intro 40220
intro 40221
gen 40222
gen 40223
gen 40224
mp 2425 40183 40225
intro 40226
imp 553 89
all 40228
imp 40229 89
imp 2414 40230
all 40231
imp 468 89
all 40233
imp 40234 89
ind 2414
spec 40233 51 5746
mp 2232 40237 24744
intro 40238
mp 40235 40236 40239
imp 5145 89
all 40241
imp 40242 89
spec 40241 2659 5746
s 24509
+ 40245 1
= 40246 5120
imp 40247 89
all 40248
imp 40249 89
+ 5125 24509
= 17 40251
imp 40252 89
all 40253
imp 40254 89
imp 40255 89
imp 40250 40256
imp 40257 89
imp 40258 89
imp 5118 40259
imp 40260 89
imp 40261 89
imp 415 40262
imp 40263 89
imp 40264 89
all 40265
imp 40266 89
imp 40267 89
all 40268
imp 40269 89
imp 604 40270
= 19164 528
imp 40272 89
all 40273
imp 40274 89
+ 533 17721
= 17 40276
imp 40277 89
all 40278
imp 40279 89
imp 40280 89
imp 40275 40281
imp 40282 89
imp 40283 89
imp 39367 40284
imp 40285 89
imp 40286 89
imp 415 40287
imp 40288 89
imp 40289 89
all 40290
imp 40291 89
imp 40292 89
all 40293
imp 40294 89
imp 2456 40295
all 40296
spec 2276 17 5746
spec 40297 5 40298
spec 40271 1 40299
mp 661 40300 5746
mp 2273 40244 40301
intro 40302
mp 40243 5746 40303
intro 40304
gen 40305
mp 2413 5746 40306
intro 40307
dne 40308
intro 40309
gen 40310
mp 40232 40240 40311
gen 40312
mp 2416 40227 40313
intro 40314
imp 4907 89
imp 3927 667
imp 40030 2316
imp 40318 89
imp 40319 89
all 40320
imp 40321 89
imp 2326 3918
imp 2355 40323
imp 40324 89
imp 40322 40325
imp 40326 89
imp 40327 89
imp 28635 40328
imp 40329 89
imp 40330 89
imp 40317 40331
imp 40332 89
imp 40333 89
all 40334
imp 40335 89
imp 4907 40336
imp 40316 667
imp 40338 89
imp 40337 40339
imp 40340 89
spec 2407 0 5746
mp 4907 5746 5746
intro 40343
dne 40344
intro 40345
mp 40337 5746 40346
mp 40338 40347 28762
intro 40348
mp 40341 40342 40349
intro 40350
mp 2409 5746 40351
intro 40352
imp 2400 89
all 40354
spec 2350 1 5746
spec 2349 5 40356
imp 4105 89
all 40358
imp 40359 89
spec 40358 1 5746
mp 2401 5746 28793
mp 2362 5746 5746
intro 40363
dne 40364
intro 40365
mp 2403 40362 40366
intro 40367
mp 2406 40361 40368
intro 40369
mp 40360 5746 40370
intro 40371
gen 40372
mp 40355 40357 40373
intro 40374
dne 40375
mp 2409 5746 40376
intro 40377
mp 40316 40353 40378
intro 40379
dne 40380
gen 40381
gen 40382
mp 2411 40315 40383
intro 40384
imp 3731 89
all 40386
imp 40387 89
spec 2350 5 5746
spec 40388 1 40389
imp 4056 89
all 40391
imp 40392 89
imp 2852 89
all 40394
imp 40395 89
spec 40394 5 5746
spec 4038 1 5746
mp 2343 40398 5746
intro 40399
mp 4040 40397 40400
intro 40401
mp 40396 5746 40402
intro 40403
gen 40404
mp 2345 5746 40405
intro 40406
dne 40407
mp 40393 5746 40408
intro 40409
gen 40410
mp 2348 40390 40411
intro 40412
dne 40413
gen 40414
gen 40415
mp 2351 40385 40416
intro 40417
imp 277 40388
all 40419
all 40420
= 7 6
imp 40422 89
all 40423
imp 40424 89
imp 37624 40388
imp 2817 2316
imp 40427 89
imp 40428 89
all 40429
imp 40430 89
imp 2326 2829
imp 2783 40432
imp 40433 89
imp 40431 40434
imp 40435 89
imp 40436 89
imp 2284 40437
imp 40438 89
imp 40439 89
imp 2802 40440
imp 40441 89
imp 40442 89
all 40443
imp 40444 89
imp 40445 89
all 40446
imp 40447 89
imp 277 40448
all 40449
spec 40450 208 5746
spec 40426 1 40451
spec 107 208 5746
mp 40425 40452 40453
gen 40454
intro 40455
all 40426
imp 40420 40457
all 40458
imp 1437 2349
all 40460
ind 40420
imp 112 201
imp 419 40463
spec 27177 0 27178
spec 40464 1 40465
mp 1437 40466 5746
mp 112 40467 29898
mp 195 27172 40468
intro 40469
dne 40470
intro 40471
gen 40472
mp 40461 40462 40473
imp 2366 89
imp 1621 667
imp 28649 3977
imp 40477 89
imp 40478 89
all 40479
imp 40480 89
imp 40481 3985
imp 40482 89
imp 40483 89
imp 40476 40484
imp 40485 89
imp 40486 89
imp 28634 40487
imp 40488 89
imp 40489 89
all 40490
imp 40491 89
spec 40386 0 5746
imp 2366 667
= 64 5
imp 40495 89
imp 39430 40496
imp 40497 89
imp 40498 89
all 40499
imp 40500 89
imp 207 2386
imp 2380 40502
imp 40503 89
imp 40501 40504
imp 40505 89
imp 40506 89
imp 35935 40507
imp 40508 89
imp 40509 89
imp 40494 40510
imp 40511 89
spec 40490 1 5746
mp 40494 5746 28762
imp 40008 830
imp 40515 89
imp 40516 89
imp 415 40517
imp 40518 89
imp 40519 89
all 40520
imp 40521 89
imp 40522 89
all 40523
imp 40524 89
imp 56 89
imp 40525 40526
imp 40527 89
spec 40499 51 5746
spec 2232 17 5746
mp 40525 5746 40530
mp 56 40531 24712
intro 40532
mp 40528 40529 40533
intro 40534
mp 40501 5746 40535
mp 40503 40536 28794
intro 40537
mp 40506 35950 40538
intro 40539
mp 40509 40514 40540
intro 40541
mp 40512 40513 40542
intro 40543
mp 40492 40493 40544
intro 40545
mp 40388 5746 40546
intro 40547
imp 29514 89
all 40549
imp 40550 89
imp 27921 89
all 40552
imp 40553 89
imp 966 40554
spec 40555 1 5746
+ 402 1
= 40557 17
imp 40558 89
all 40559
imp 40560 89
= 7 402
imp 40562 89
all 40563
imp 40564 89
s 28779
= 184 40566
imp 40567 89
all 40568
imp 40569 89
+ 40566 1
= 40571 5
imp 40572 89
all 40573
imp 40574 89
imp 40575 201
imp 40570 40576
s 55
spec 27177 40578 27178
spec 40577 5 40579
= 208 40578
imp 17624 201
spec 125 208 5746
spec 40582 40578 40583
= 1 402
= 402 1
= 402 208
refl 40578
law 40588
subst 40587 55 1 24712 40589
subst 40586 208 4763 17645 40590
subst 40586 4763 267 17626 40591
subst 40585 40578 267 40592 40589
subst 17624 267 40578 40593 17646
mp 40581 40584 40594
mp 40565 40580 40595
= 3110 17
imp 40597 89
all 40598
imp 40599 89
= 40557 3006
imp 40601 89
all 40602
imp 40603 89
= 40571 18969
imp 40605 89
all 40606
imp 40607 89
= 18970 5
imp 40609 89
all 40610
imp 40611 89
imp 40612 40575
imp 40608 40613
s 30401
+ 40615 1
= 40616 17
imp 40617 89
all 40618
imp 40619 89
= 40616 5
imp 40621 89
all 40622
imp 40623 89
imp 123 40624
imp 40620 40625
all 40626
spec 140 40578 5746
spec 40627 842 40628
spec 40614 5 40629
= 40571 2974
imp 40631 89
all 40632
imp 40633 89
imp 123 40634
imp 620 40635
imp 2552 40636
= 40571 17950
imp 40638 89
all 40639
imp 40640 89
imp 123 40641
imp 620 40642
imp 2783 40643
all 40644
= 40571 163
imp 40646 89
all 40647
imp 40648 89
imp 123 40649
imp 620 40650
imp 2380 40651
all 40652
all 40653
spec 2245 51 5746
spec 40654 127 40655
spec 40645 1 40656
spec 40637 1 40657
imp 2281 89
imp 10545 89
imp 40660 3109
spec 279 127 5746
spec 40661 51 40662
mp 40659 40663 5746
mp 2325 40658 40664
= 2327 0
mul0 127
law 40667
subst 40666 0 1 27222 40668
subst 3115 842 0 40669 34717
mp 1621 5746 40670
intro 40671
mp 206 40672 29900
intro 40673
mp 8953 29899 40674
mp 271 40665 40675
mp 107 40676 18984
mp 40604 40630 40677
imp 37120 40612
spec 125 842 5746
spec 40679 5 40680
mp 2382 40681 5746
mp 40600 40678 40682
mp 40561 40596 40683
mp 277 40556 40684
imp 3579 89
all 40686
imp 40687 89
imp 5693 89
all 40689
imp 40690 89
imp 32591 89
all 40692
imp 40693 89
= 304 0
imp 5509 40695
imp 3324 40695
imp 19085 5246
all 40698
all 40699
imp 40700 19128
imp 40701 89
imp 40702 89
imp 415 40703
imp 40704 89
imp 40705 89
all 40706
imp 40707 89
imp 40708 89
all 40709
imp 40710 89
imp 40711 3529
imp 40712 89
imp 40713 89
all 40714
imp 40715 89
imp 40716 5682
imp 40717 89
imp 40718 89
imp 40697 40719
imp 40720 89
imp 40721 89
imp 40696 40722
imp 40723 89
imp 40724 89
all 40725
imp 40726 89
spec 40692 183 5746
= 183 0
imp 3330 40729
imp 1309 40729
imp 19025 3348
all 40732
all 40733
imp 40734 19068
imp 40735 89
imp 40736 89
imp 415 40737
imp 40738 89
imp 40739 89
all 40740
imp 40741 89
imp 40742 89
all 40743
imp 40744 89
imp 40745 28200
imp 40746 89
imp 40747 89
all 40748
imp 40749 89
imp 2784 3375
imp 3312 40751
imp 40752 89
imp 40750 40753
imp 40754 89
imp 40755 89
imp 40731 40756
imp 40757 89
imp 40758 89
imp 40730 40759
imp 40760 89
spec 40725 5 5746
mp 3330 5746 5746
intro 40763
dne 40764
intro 40765
mp 40730 5746 40766
mp 1309 5746 5746
intro 40768
dne 40769
intro 40770
mp 40731 5746 40771
imp 5115 2758
all 40773
all 40774
= 39849 5120
imp 40776 89
all 40777
imp 40778 89
+ 5125 31686
= 17 40780
imp 40781 89
all 40782
imp 40783 89
imp 40784 89
imp 40779 40785
imp 40786 89
imp 40787 89
imp 40775 40788
imp 40789 89
imp 40790 89
imp 415 40791
imp 40792 89
imp 40793 89
all 40794
imp 40795 89
imp 40796 89
all 40797
imp 40798 89
* 17591 5
= 40800 142
imp 40801 89
imp 40799 40802
imp 40803 89
spec 40748 17591 5746
= 38817 19030
imp 40806 89
all 40807
imp 40808 89
+ 19035 38815
= 17 40810
imp 40811 89
all 40812
imp 40813 89
imp 40814 89
imp 40809 40815
imp 40816 89
imp 40817 89
imp 40734 40818
imp 40819 89
imp 40820 89
imp 415 40821
imp 40822 89
imp 40823 89
all 40824
imp 40825 89
imp 40826 89
all 40827
imp 40828 89
imp 3402 40829
spec 38874 17 38875
spec 40830 1 40831
mp 2817 40832 5746
mp 40799 5746 40833
= 30123 1
* 420 64
= 30108 1
= 30108 3370
refl 40836
law 40839
subst 40838 64 127 5746 40840
subst 40837 30058 142 5746 40841
* 1 421
= 1 30108
* 1 17950
= 30114 59
refl 40845
law 40847
subst 40846 17950 421 17964 40848
spec 36460 5 36461
* 2785 5
= 30130 2659
refl 40851
law 40853
subst 40852 2785 17591 17665 40854
= 1 30130
spec 30073 5 36470
subst 40856 40851 40836 40857 40854
subst 40837 40851 40800 40855 40858
subst 40837 40800 40845 40850 40859
subst 40837 40845 40843 40849 40860
subst 40844 40836 40843 40861 40840
subst 40835 40845 40843 40849 40850
subst 40835 40843 40836 40862 40863
subst 40835 40836 142 40842 40864
mp 40801 40834 40865
intro 40866
mp 40804 40805 40867
intro 40868
mp 40750 5746 40869
= 3370 0
mul0 420
law 40872
subst 40871 0 127 9068 40873
= 1 39149
refl 30058
law 40876
subst 40875 30058 142 5746 40877
subst 14974 30058 0 40874 40878
mp 1309 5746 40879
intro 40880
mp 2381 7294 40881
intro 40882
intro 40883
mp 40752 40870 40884
intro 40885
mp 40755 40772 40886
intro 40887
mp 40758 40767 40888
intro 40889
mp 40761 40762 40890
intro 40891
mp 40727 40728 40892
intro 40893
intro 40894
mp 2315 5746 5746
intro 40896
intro 40897
mp 40427 5746 40898
intro 40899
dne 40900
mp 2315 40895 40901
intro 40902
mp 2817 5746 5746
intro 40904
intro 40905
mp 40427 5746 40906
intro 40907
dne 40908
mp 2817 40903 40909
intro 40910
mp 40428 40911 5746
mp 40694 5746 40912
intro 40913
gen 40914
mp 40430 5746 40915
intro 40916
dne 40917
intro 40918
mp 40433 5746 5746
intro 40920
intro 40921
mp 40435 5746 40922
intro 40923
dne 40924
mp 40433 40919 40925
intro 40926
mp 40431 5746 5746
intro 40928
intro 40929
mp 40435 5746 40930
intro 40931
dne 40932
mp 40431 40927 40933
intro 40934
mp 40436 5746 5746
intro 40936
intro 40937
mp 40438 5746 40938
intro 40939
dne 40940
mp 40436 40935 40941
intro 40942
mp 40438 5746 38217
intro 40944
dne 40945
mp 2284 40943 40946
intro 40947
mp 40439 5746 5746
intro 40949
intro 40950
mp 40441 5746 40951
intro 40952
dne 40953
mp 40439 40948 40954
intro 40955
mp 2802 5746 5746
intro 40957
intro 40958
mp 40441 5746 40959
intro 40960
dne 40961
mp 2802 40956 40962
intro 40963
mp 40442 40964 5746
mp 40691 5746 40965
intro 40966
gen 40967
mp 40444 5746 40968
intro 40969
dne 40970
mp 40688 5746 40971
intro 40972
gen 40973
mp 40447 40685 40974
intro 40975
dne 40976
mp 40551 5746 40977
intro 40978
gen 40979
mp 2384 5746 40980
intro 40981
dne 40982
mp 40388 5746 40983
intro 40984
mp 2386 40548 40985
intro 40986
dne 40987
mp 40388 5746 40988
intro 40989
mp 206 5746 5746
intro 40991
dne 40992
intro 40993
intro 40994
mp 40503 40536 40995
intro 40996
mp 40506 35950 40997
intro 40998
mp 40509 40514 40999
intro 41000
mp 40512 40513 41001
intro 41002
mp 40492 40493 41003
intro 41004
mp 40388 5746 41005
intro 41006
mp 207 40990 41007
intro 41008
dne 41009
mp 40388 5746 41010
intro 41011
intro 29727
mp 40503 40536 41013
intro 41014
mp 40506 35950 41015
intro 41016
mp 40509 40514 41017
intro 41018
mp 40512 40513 41019
intro 41020
mp 40492 40493 41021
intro 41022
mp 40388 5746 41023
intro 41024
mp 40475 41012 41025
intro 41026
dne 41027
intro 41028
imp 3068 40554
spec 41030 1 5746
imp 136 201
imp 1171 41032
spec 27177 5 27178
spec 41033 17 41034
mp 277 41035 5746
= 444 6
imp 41037 89
all 41038
imp 41039 89
imp 41040 136
spec 856 5 5746
spec 41041 17 41042
mp 308 41043 5746
mp 922 41036 41044
mp 966 41031 41045
intro 41046
gen 41047
mp 40450 41029 41048
intro 41049
gen 41050
intro 41051
gen 41052
mp 40459 40474 41053
mp 40421 40456 41054
gen 41055
mp 2351 40418 41056
intro 41057
s 24768
+ 41059 1
= 41060 19030
imp 41061 89
all 41062
imp 41063 89
+ 19035 24768
= 17 41065
imp 41066 89
all 41067
imp 41068 89
imp 41069 89
imp 41064 41070
imp 41071 89
imp 41072 89
imp 19028 41073
imp 41074 89
imp 41075 89
imp 415 41076
imp 41077 89
imp 41078 89
all 41079
imp 41080 89
imp 41081 89
all 41082
imp 41083 89
= 7 924
imp 41085 89
all 41086
imp 41087 89
* 1 924
+ 41089 5
= 420 41090
imp 41091 89
all 41092
imp 41093 89
imp 41094 89
imp 41088 41095
imp 41096 89
imp 41097 350
imp 19025 41098
all 41099
all 41100
imp 41101 89
imp 41072 41102
imp 41103 89
imp 41104 89
all 41105
imp 41106 89
imp 41107 89
all 41108
imp 1054 350
imp 19085 41110
all 41111
all 41112
imp 41113 89
imp 19127 41114
imp 41115 89
imp 41116 89
all 41117
imp 41118 89
imp 41119 89
all 41120
imp 41121 89
= 724 1124
imp 41123 89
all 41124
imp 41125 89
imp 41126 89
imp 1122 41127
imp 41128 89
imp 41129 350
imp 632 41130
all 41131
all 41132
imp 41133 89
imp 649 41134
imp 41135 89
imp 41136 89
all 41137
imp 41138 89
imp 41139 89
all 41140
imp 41141 89
all 41142
all 41143
spec 1147 5 5746
spec 41144 1 41145
spec 1145 304 41146
spec 41122 3223 41147
s 24793
+ 41149 1
= 41150 19090
imp 41151 89
all 41152
imp 41153 89
+ 19095 24793
= 17 41155
imp 41156 89
all 41157
imp 41158 89
imp 41159 89
imp 41154 41160
imp 41161 89
imp 41162 89
imp 19088 41163
imp 41164 89
imp 41165 89
imp 415 41166
imp 41167 89
imp 41168 89
all 41169
imp 41170 89
imp 41171 89
all 41172
imp 41173 89
imp 4269 2758
all 41175
all 41176
s 24924
+ 41178 1
= 41179 4275
imp 41180 89
all 41181
imp 41182 89
+ 4280 24924
= 17 41184
imp 41185 89
all 41186
imp 41187 89
imp 41188 89
imp 41183 41189
imp 41190 89
imp 41191 89
imp 41177 41192
imp 41193 89
imp 41194 89
imp 415 41195
imp 41196 89
imp 41197 89
all 41198
imp 41199 89
imp 41200 89
all 41201
imp 41202 89
= 127 408
imp 41204 89
all 41205
imp 41206 89
imp 41207 89
imp 406 41208
imp 41209 89
= 283 343
imp 41211 89
all 41212
imp 41213 89
imp 41214 89
imp 341 41215
imp 41216 89
= 283 2560
imp 41218 89
all 41219
imp 41220 89
imp 41221 89
imp 2559 41222
imp 41223 89
imp 41217 41224
imp 19085 41225
all 41226
all 41227
= 127 41155
imp 41229 89
all 41230
imp 41231 89
imp 41232 89
imp 41154 41233
imp 41234 89
imp 41235 89
imp 41228 41236
imp 41237 89
imp 41238 89
imp 41210 41239
imp 41240 89
imp 41241 89
all 41242
imp 41243 89
spec 41201 5 5746
spec 41242 1 5746
= 400 40615
imp 41247 89
all 41248
imp 41249 89
* 1 40615
+ 41251 51
= 142 41252
imp 41253 89
all 41254
imp 41255 89
imp 41256 89
imp 41250 41257
imp 41258 89
= 267 501
imp 41260 89
all 41261
imp 41262 89
* 51 142
s 41264
= 7 41265
imp 41266 89
all 41267
imp 41268 89
* 1 41265
+ 41270 5
= 283 41271
imp 41272 89
all 41273
imp 41274 89
imp 41275 89
imp 41269 41276
imp 41277 89
= 7 40566
imp 41279 89
all 41280
imp 41281 89
* 1 40566
+ 41283 5
= 127 41284
imp 41285 89
all 41286
imp 41287 89
imp 41288 89
imp 41282 41289
imp 41290 89
imp 41278 41291
imp 23495 41292
spec 41100 0 5746
spec 41293 51 41294
spec 476 283 5746
mp 41263 41295 41296
mp 41259 41297 5746
mp 415 5746 41298
= 5 506
imp 41300 89
* 424 283
s 41302
= 2287 41303
imp 41304 89
all 41305
imp 41306 89
* 1 41303
+ 41308 2285
= 420 41309
imp 41310 89
all 41311
imp 41312 89
imp 41313 89
imp 41307 41314
imp 41315 89
= 17537 696
imp 41317 89
all 41318
imp 41319 89
= 17572 1250
imp 41321 89
all 41322
imp 41323 89
* 17571 420
s 41325
= 7 41326
imp 41327 89
all 41328
imp 41329 89
* 1 41326
+ 41331 5
= 506 41332
imp 41333 89
all 41334
imp 41335 89
imp 41336 89
imp 41330 41337
imp 41338 89
* 17571 142
s 41340
= 7 41341
imp 41342 89
all 41343
imp 41344 89
* 1 41341
+ 41346 5
= 283 41347
imp 41348 89
all 41349
imp 41350 89
imp 41351 89
imp 41345 41352
imp 41353 89
imp 41339 41354
imp 41324 41355
imp 1131 41097
imp 4269 41357
all 41358
spec 41359 6 5746
spec 41356 25200 41360
= 17572 6
imp 41362 89
all 41363
imp 41364 89
imp 19612 41365
spec 190 6 5746
spec 41366 506 41367
mp 763 41368 5746
mp 41320 41361 41369
* 304 420
s 41371
= 7 41372
imp 41373 89
all 41374
imp 41375 89
* 1 41372
+ 41377 5
= 506 41378
imp 41379 89
all 41380
imp 41381 89
imp 41382 89
imp 41376 41383
imp 41384 89
= 2555 41326
imp 41386 89
all 41387
imp 41388 89
+ 41331 2553
= 506 41390
imp 41391 89
all 41392
imp 41393 89
imp 41394 89
imp 41389 41395
imp 41396 89
imp 41385 41397
imp 35531 41398
* 424 506
s 41400
= 2745 41401
imp 41402 89
all 41403
imp 41404 89
* 1 41401
+ 41406 2743
= 558 41407
imp 41408 89
all 41409
imp 41410 89
imp 41411 89
imp 41405 41412
imp 41413 89
imp 1131 41414
imp 675 41415
all 41416
spec 41417 5 5746
spec 41399 1 41418
mp 763 41419 5746
all 41359
imp 2077 1164
all 41422
all 41423
imp 391 41385
imp 10119 41425
imp 41424 41426
* 183 724
s 41428
= 7 41429
imp 41430 89
all 41431
imp 41432 89
* 1 41429
+ 41434 5
= 671 41435
imp 41436 89
all 41437
imp 41438 89
imp 41439 89
imp 41433 41440
imp 41441 89
imp 41442 1131
imp 1743 41443
all 41444
all 41445
imp 41097 1131
imp 4269 41447
imp 41446 41448
all 41449
* 183 671
s 41451
= 7 41452
imp 41453 89
all 41454
imp 41455 89
* 1 41452
+ 41457 5
= 1242 41458
imp 41459 89
all 41460
imp 41461 89
imp 41462 89
imp 41456 41463
imp 41464 89
imp 41465 1163
imp 1039 41466
all 41467
all 41468
imp 1054 1163
imp 1171 41470
imp 41469 41471
all 41472
all 41473
* 183 1242
s 41475
= 7 41476
imp 41477 89
all 41478
imp 41479 89
* 1 41476
+ 41481 5
= 1363 41482
imp 41483 89
all 41484
imp 41485 89
imp 41486 89
imp 41480 41487
imp 41488 89
= 671 1047
imp 41490 89
all 41491
imp 41492 89
imp 41493 89
imp 1045 41494
imp 41495 89
imp 41489 41496
imp 1039 41497
all 41498
all 41499
= 558 1095
imp 41501 89
all 41502
imp 41503 89
imp 41504 89
imp 1093 41505
imp 41506 89
imp 41507 41442
imp 1171 41508
imp 41500 41509
all 41510
all 41511
all 41512
* 183 1363
s 41514
= 7 41515
imp 41516 89
all 41517
imp 41518 89
* 1 41515
+ 41520 5
= 1326 41521
imp 41522 89
all 41523
imp 41524 89
imp 41525 89
imp 41519 41526
imp 41527 89
imp 41528 1054
imp 1039 41529
all 41530
all 41531
imp 1178 41465
imp 1171 41533
imp 41532 41534
all 41535
all 41536
all 41537
all 41538
= 1355 1156
imp 41540 89
all 41541
imp 41542 89
imp 41543 89
imp 1154 41544
imp 41545 89
imp 41546 1054
imp 1039 41547
all 41548
all 41549
= 1363 1047
imp 41551 89
all 41552
imp 41553 89
imp 41554 89
imp 1045 41555
imp 41556 89
imp 1178 41557
imp 1171 41558
imp 41550 41559
all 41560
all 41561
all 41562
all 41563
all 41564
spec 1187 283 5746
spec 41565 142 41566
spec 41539 127 41567
spec 41513 17 41568
spec 41474 732 41569
spec 41450 5 41570
spec 41427 1 41571
mp 41421 41572 5746
mp 19025 41573 5746
mp 350 41574 5746
mp 41097 41420 41575
mp 41316 41370 41576
intro 41577
imp 3116 19612
imp 136 41579
spec 225 5 5746
spec 41580 506 41581
spec 41041 506 41042
mp 19025 41583 5746
mp 9029 41582 41584
mp 41301 41585 5746
mp 763 41578 41586
mp 2299 5746 41587
intro 41588
* 17 671
s 41590
+ 41591 1
* 17530 142
s 41593
= 41592 41594
imp 41595 89
all 41596
imp 41597 89
* 1 41594
+ 41599 41590
= 283 41600
imp 41601 89
all 41602
imp 41603 89
imp 41604 89
imp 41598 41605
imp 41606 89
subst 262 5 506 5746 7810
* 2081 142
s 41609
= 2555 41610
imp 41611 89
all 41612
imp 41613 89
* 1 41610
+ 41615 2553
= 283 41616
imp 41617 89
all 41618
imp 41619 89
imp 41620 89
imp 41614 41621
imp 41622 89
s 27342
= 7 41624
imp 41625 89
all 41626
imp 41627 89
* 1 41624
+ 41629 5
= 142 41630
imp 41631 89
all 41632
imp 41633 89
imp 41634 89
imp 41628 41635
imp 41636 89
= 1304 41624
imp 41638 89
all 41639
imp 41640 89
+ 41629 506
= 142 41642
imp 41643 89
all 41644
imp 41645 89
imp 41646 89
imp 41641 41647
imp 41648 89
= 5942 27772
imp 41650 89
all 41651
imp 41652 89
* 1 27772
+ 41654 558
= 283 41655
imp 41656 89
all 41657
imp 41658 89
imp 41659 89
imp 41653 41660
imp 41661 89
= 7 27772
imp 41663 89
all 41664
imp 41665 89
+ 41654 5
= 283 41667
imp 41668 89
all 41669
imp 41670 89
imp 41671 89
imp 41666 41672
imp 41673 89
imp 41674 35811
imp 41662 41675
= 184 30437
imp 41677 89
all 41678
imp 41679 89
* 1 30437
+ 41681 17
= 420 41682
imp 41683 89
all 41684
imp 41685 89
imp 41686 89
imp 41680 41687
imp 41688 89
= 7 30437
imp 41690 89
all 41691
imp 41692 89
+ 41681 5
= 420 41694
imp 41695 89
all 41696
imp 41697 89
imp 41698 89
imp 41693 41699
imp 41700 89
imp 41701 119
imp 41689 41702
all 41703
= 184 41372
imp 41705 89
all 41706
imp 41707 89
+ 41377 17
= 506 41709
imp 41710 89
all 41711
imp 41712 89
imp 41713 89
imp 41708 41714
imp 41715 89
imp 41385 119
imp 41716 41717
all 41718
all 41719
= 558 372
imp 41721 89
all 41722
imp 41723 89
imp 41724 89
imp 370 41725
imp 41726 89
= 558 384
imp 41728 89
all 41729
imp 41730 89
imp 41731 89
imp 383 41732
imp 41733 89
imp 41734 119
imp 41727 41735
all 41736
all 41737
all 41738
spec 397 127 5746
spec 41739 17 41740
spec 41720 506 41741
spec 41704 420 41742
spec 41676 1 41743
* 696 283
s 41745
= 1304 41746
imp 41747 89
all 41748
imp 41749 89
* 1 41746
+ 41751 506
= 420 41752
imp 41753 89
all 41754
imp 41755 89
imp 41756 89
imp 41750 41757
imp 41758 89
= 5942 696
imp 41760 89
all 41761
imp 41762 89
= 5250 1250
imp 41764 89
all 41765
imp 41766 89
* 1250 420
s 41768
= 7 41769
imp 41770 89
all 41771
imp 41772 89
* 1 41769
+ 41774 5
= 506 41775
imp 41776 89
all 41777
imp 41778 89
imp 41779 89
imp 41773 41780
imp 41781 89
imp 41782 41674
imp 41767 41783
spec 41359 506 5746
spec 41784 420 41785
spec 107 732 5746
mp 41763 41786 41787
mp 41759 41788 5746
mp 41649 41744 41789
= 184 968
imp 41791 89
all 41792
imp 41793 89
* 1 968
+ 41795 17
= 283 41796
imp 41797 89
all 41798
imp 41799 89
imp 41800 89
imp 41794 41801
imp 41802 89
subst 41803 5 506 5746 5746
mp 41637 41790 41804
subst 41623 420 1 41805 5746
subst 41607 506 5 41608 41806
mp 2299 5746 41807
intro 41808
mp 41301 41589 41809
intro 41810
dne 41811
intro 41812
intro 41813
gen 41814
gen 41815
mp 19028 5746 41816
mp 41072 41817 5746
intro 41818
mp 41075 41299 41819
intro 41820
mp 41078 41246 41821
intro 41822
mp 41244 41245 41823
intro 41824
intro 41825
mp 41101 5746 5746
intro 41827
intro 41828
mp 41103 5746 41829
intro 41830
dne 41831
mp 41101 41826 41832
intro 41833
mp 41072 5746 5746
intro 41835
intro 41836
mp 41103 5746 41837
intro 41838
dne 41839
mp 41072 41834 41840
intro 41841
mp 41104 41842 5746
mp 41203 5746 41843
intro 41844
gen 41845
mp 41106 5746 41846
intro 41847
dne 41848
mp 41174 5746 41849
intro 41850
gen 41851
mp 41109 41148 41852
intro 41853
dne 41854
intro 41855
mp 649 5746 5746
intro 41857
intro 41858
mp 651 5746 41859
intro 41860
dne 41861
mp 649 41856 41862
intro 41863
mp 635 5746 5746
intro 41865
intro 41866
mp 651 5746 41867
intro 41868
dne 41869
mp 635 41864 41870
intro 41871
mp 652 5746 5746
intro 41873
intro 41874
mp 654 5746 41875
intro 41876
dne 41877
mp 652 41872 41878
intro 41879
mp 415 5746 5746
intro 41881
intro 41882
mp 654 5746 41883
intro 41884
dne 41885
mp 415 41880 41886
intro 41887
mp 655 41888 5746
mp 41084 5746 41889
intro 41890
gen 41891
mp 657 5746 41892
intro 41893
dne 41894
mp 19021 5746 41895
intro 41896
gen 41897
mp 660 5746 41898
intro 41899
dne 41900
intro 41901
gen 41902
gen 41903
gen 41904
mp 2277 41058 41905
intro 41906
+ 29945 1
= 41908 163
imp 41909 89
all 41910
imp 41911 89
= 2235 29945
imp 41913 89
all 41914
imp 41915 89
= 2467 9806
imp 41917 89
all 41918
imp 41919 89
+ 9806 1
= 41921 5
imp 41922 89
all 41923
imp 41924 89
imp 41925 18944
imp 41920 41926
spec 19377 3658 19379
spec 41927 70 41928
= 19343 29945
imp 41930 89
all 41931
imp 41932 89
spec 19363 3658 19380
mp 19351 41934 19432
+ 161 17
+ 41936 1
= 41937 29945
imp 41938 89
all 41939
imp 41940 89
= 19343 41936
imp 41942 89
all 41943
imp 41944 89
+ 2465 127
= 19357 41946
imp 41947 89
all 41948
imp 41949 89
+ 41946 1
= 41951 5
imp 41952 89
all 41953
imp 41954 89
imp 41955 19361
imp 41950 41956
+ 163 5
spec 19468 41958 19470
spec 41957 3658 41959
spec 19487 5 19521
mp 19476 41961 19523
mp 620 41962 5746
mp 41945 41960 41963
= 41958 3658
= 41936 1
imp 41966 41955
spec 125 41958 5746
spec 41967 3658 41968
+ 5 5146
= 1 29945
= 29945 1
* 18072 5
* 18071 17
= 41974 1
+ 401 163
+ 28779 161
= 41977 1
+ 5 163
+ 17 161
= 41980 25
refl 41979
law 41982
subst 41981 163 5146 19399 41983
= 41977 19555
spec 56 5 5746
refl 41976
law 41987
subst 41985 401 5 41986 41988
subst 41978 41979 41970 41984 41989
* 18071 1
+ 55 2327
= 41991 41992
spec 17616 127 17617
spec 41993 5 41994
subst 41975 41976 41970 41990 41995
= 29945 2659
refl 3658
law 41998
subst 41997 304 18072 18125 41999
subst 41972 41973 41970 41996 42000
subst 41971 3658 41970 42001 41999
+ 5146 5
spec 19393 5 19394
= 41936 42
refl 41958
law 42006
subst 42005 163 5146 19399 42007
subst 41966 42003 41970 42004 42008
subst 41966 41970 3658 42002 42009
mp 41965 41969 42010
mp 41941 41964 42011
mp 41933 41935 42012
mp 41916 41929 42013
= 41921 3006
imp 42015 89
all 42016
imp 42017 89
imp 136 42018
imp 1620 42019
* 501 17
+ 42021 1
= 42022 2974
imp 42023 89
all 42024
imp 42025 89
imp 123 42026
imp 7855 42027
all 42028
+ 27339 1
= 42030 163
imp 42031 89
all 42032
imp 42033 89
imp 123 42034
imp 20229 42035
all 42036
all 42037
spec 172 304 5746
spec 42038 17 42039
spec 42029 5 42040
spec 42020 1 42041
mp 1925 42042 5746
mp 123 42043 5746
mp 41912 42014 42044
intro 42045
intro 42046
intro 42047
gen 42048
gen 42049
gen 42050
gen 42051
mp 2246 41907 42052
intro 42053
= 51 408
imp 42055 89
all 42056
imp 42057 89
imp 42058 89
imp 406 42059
imp 42060 89
= 51 343
imp 42062 89
all 42063
imp 42064 89
imp 42065 89
imp 341 42066
imp 42067 89
s 25730
+ 42069 1
= 42070 426
imp 42071 89
all 42072
imp 42073 89
+ 431 25730
= 51 42075
imp 42076 89
all 42077
imp 42078 89
imp 42079 89
imp 42074 42080
imp 42081 89
imp 42068 42082
imp 419 42083
all 42084
all 42085
imp 42061 89
imp 42086 42087
imp 42088 89
imp 42089 89
imp 42061 42090
imp 42091 89
imp 42092 89
all 42093
imp 42094 89
spec 2230 51 5746
s 24120
= 400 42097
imp 42098 89
all 42099
imp 42100 89
* 1 42097
+ 42102 51
= 51 42103
imp 42104 89
all 42105
imp 42106 89
imp 42107 89
imp 42101 42108
imp 42109 89
* 183 51
s 42111
= 7 42112
imp 42113 89
all 42114
imp 42115 89
* 1 42112
+ 42117 5
= 51 42118
imp 42119 89
all 42120
imp 42121 89
imp 42122 89
imp 42116 42123
imp 42124 89
+ 19405 1
* 424 51
s 42127
= 42126 42128
imp 42129 89
all 42130
imp 42131 89
* 1 42128
+ 42133 5146
= 51 42134
imp 42135 89
all 42136
imp 42137 89
imp 42138 89
imp 42132 42139
imp 42140 89
imp 42125 42141
imp 419 42142
all 42143
all 42144
imp 42110 89
imp 42145 42146
imp 42147 89
imp 42148 89
imp 42110 42149
imp 42150 89
spec 42093 51 5746
+ 399 0
= 42153 42097
spec 42099 0 5746
= 42153 1
+ 51 51
= 1 42097
= 42097 1
= 1 42157
= 42157 1
+ 51 0
s 42162
= 42163 208
add0 51
law 42165
refl 42163
law 42167
subst 42164 42162 51 42166 42168
addS 51 0
law 42170
subst 42161 42163 399 42169 42171
refl 42157
law 42173
subst 42160 42157 399 42172 42174
= 42097 208
refl 42097
law 42177
subst 42176 24120 51 24132 42178
subst 42159 399 42157 42175 42179
subst 42158 42097 42157 42180 42178
+ 42157 0
add0 42157
law 42183
= 42153 17630
refl 42153
law 42186
subst 42185 399 42157 42175 42187
subst 42156 42182 42157 42184 42188
subst 42156 42157 42097 42181 42189
mp 42154 42155 42190
intro 42191
mp 42101 5746 42192
* 0 42097
+ 42194 51
= 51 42195
spec 42105 0 5746
= 1 42195
= 42195 1
+ 0 51
spec 3 51 5746
= 42195 4763
= 42194 1
* 0 42157
spec 49 42157 5746
= 42194 48
refl 42194
law 42207
subst 42206 42097 42157 42180 42208
subst 42203 42204 0 42205 42209
refl 42195
law 42211
subst 42202 42194 0 42210 42212
subst 42199 42200 51 42201 42213
subst 42198 42195 51 42214 42212
mp 42196 42197 42215
intro 42216
mp 42107 42193 42217
intro 42218
mp 42110 5746 42219
= 184 17
imp 42221 89
all 42222
imp 42223 89
spec 196 5 5746
= 2 17
imp 42226 89
all 42227
imp 42228 89
= 444 0
imp 42230 89
all 42231
imp 42232 89
imp 112 19612
imp 42233 42234
imp 123 19594
imp 7316 42236
all 42237
spec 140 6 5746
spec 42238 0 42239
spec 42235 5 42240
mp 419 42241 5746
spec 112 5 5746
mp 42229 42242 42243
mp 42224 42225 42244
intro 42245
dne 42246
intro 42247
intro 42248
gen 42249
gen 42250
mp 42145 5746 42251
mp 42110 42252 42219
intro 42253
mp 42148 42220 42254
intro 42255
mp 42151 42152 42256
intro 42257
mp 42095 42096 42258
intro 42259
gen 42260
mp 2233 42054 42261
intro 42262
imp 17576 206
= 1240 501
= 695 2083
imp 42266 89
all 42267
imp 42268 89
+ 2088 283
= 17 42270
imp 42271 89
all 42272
imp 42273 89
imp 42274 89
imp 42269 42275
imp 42276 89
imp 42277 89
imp 2080 42278
imp 42279 89
imp 42280 89
imp 415 42281
imp 42282 89
imp 42283 89
all 42284
imp 42285 89
imp 42286 89
all 42287
imp 42288 89
imp 42289 1895
imp 42290 89
imp 42291 89
imp 42265 42292
imp 42293 89
imp 42294 89
all 42295
imp 42296 89
imp 42297 89
all 42298
imp 42299 89
imp 42300 89
all 42301
imp 42302 89
imp 42303 89
all 42304
imp 42305 89
imp 34883 42306
imp 42307 89
imp 42264 42308
imp 42309 89
imp 42310 89
all 42311
imp 42312 89
all 42313
imp 2201 42314
all 42315
imp 620 206
= 1240 0
= 695 402
imp 42319 89
all 42320
imp 42321 89
+ 407 283
= 17 42323
imp 42324 89
all 42325
imp 42326 89
imp 42327 89
imp 42322 42328
imp 42329 89
imp 42330 89
imp 829 42331
imp 42332 89
imp 42333 89
imp 415 42334
imp 42335 89
imp 42336 89
all 42337
imp 42338 89
imp 42339 89
all 42340
imp 42341 89
imp 42342 1895
imp 42343 89
imp 42344 89
imp 42318 42345
imp 42346 89
imp 42347 89
all 42348
imp 42349 89
imp 42350 89
all 42351
imp 42352 89
imp 42353 89
all 42354
imp 42355 89
imp 42356 89
all 42357
imp 42358 89
imp 34892 42359
imp 42360 89
imp 42317 42361
imp 42362 89
imp 42363 89
all 42364
imp 42365 89
all 42366
ind 2201
imp 271 667
imp 42342 802
imp 42370 89
imp 42371 89
imp 15078 42372
imp 42373 89
imp 42374 89
all 42375
imp 42376 89
imp 42377 89
all 42378
imp 42379 89
imp 42380 89
all 42381
imp 42382 89
imp 42383 89
all 42384
imp 42385 89
imp 2862 42386
imp 42387 89
imp 42369 42388
imp 42389 89
spec 42364 0 5746
imp 271 42390
spec 825 0 5746
spec 42392 1 42393
mp 271 42394 29903
mp 42390 42391 42395
intro 42396
mp 42366 5746 42397
intro 42398
imp 271 1438
imp 42342 2040
imp 42401 89
imp 42402 89
imp 15078 42403
imp 42404 89
imp 42405 89
all 42406
imp 42407 89
imp 42408 89
all 42409
imp 42410 89
imp 42411 89
all 42412
imp 42413 89
imp 42414 89
all 42415
imp 42416 89
imp 2862 42417
imp 42418 89
imp 42400 42419
imp 42420 89
spec 42364 51 5746
spec 1519 0 5746
subst 42421 0 1 27222 42423
mp 42421 42422 42424
intro 42425
mp 42366 5746 42426
intro 42427
mp 207 42399 42428
intro 42429
dne 42430
gen 42431
mp 42367 42368 42432
spec 213 1 5746
mp 207 42434 5746
= 2133 127
imp 42436 89
all 42437
imp 42438 89
imp 42439 206
= 1931 732
imp 2167 2008
imp 42442 89
imp 42443 89
imp 42441 42444
imp 42445 89
imp 42446 89
all 42447
imp 42448 89
imp 42449 89
all 42450
imp 42451 89
imp 42452 89
all 42453
imp 42454 89
imp 42455 89
all 42456
imp 42457 89
imp 34968 42458
imp 42459 89
imp 42440 42460
imp 42461 89
imp 42462 89
all 42463
imp 42464 89
imp 19637 206
= 1240 558
imp 1663 1895
imp 42468 89
imp 42469 89
imp 42467 42470
imp 42471 89
imp 42472 89
all 42473
imp 42474 89
imp 42475 89
all 42476
imp 42477 89
imp 42478 89
all 42479
imp 42480 89
imp 42481 89
all 42482
imp 42483 89
imp 34954 42484
imp 42485 89
imp 42466 42486
imp 42487 89
imp 42488 89
all 42489
imp 42490 89
spec 42491 1 5746
= 1804 142
imp 42493 89
all 42494
imp 42495 89
imp 42496 206
= 143 284
imp 42498 89
all 42499
imp 42500 89
= 1627 696
imp 1845 32033
imp 42503 89
imp 42504 89
imp 42502 42505
imp 42506 89
imp 42507 89
all 42508
imp 42509 89
imp 42510 89
all 42511
imp 42512 89
imp 42513 89
all 42514
imp 42515 89
imp 42516 89
all 42517
imp 42518 89
imp 42501 42519
imp 42520 89
imp 42497 42521
imp 42522 89
imp 42523 89
all 42524
imp 42525 89
= 695 304
imp 42527 89
all 42528
imp 42529 89
imp 42530 206
= 2072 558
imp 1663 2111
imp 42533 89
imp 42534 89
imp 42532 42535
imp 42536 89
imp 42537 89
all 42538
imp 42539 89
imp 42540 89
all 42541
imp 42542 89
imp 42543 89
all 42544
imp 42545 89
imp 42546 89
all 42547
imp 42548 89
imp 3099 42549
imp 42550 89
imp 42531 42551
imp 42552 89
imp 42553 89
all 42554
imp 32083 89
all 42556
imp 42557 89
spec 42558 6 5746
= 9819 283
imp 42560 89
all 42561
imp 42562 89
imp 42563 206
= 2638 501
imp 42565 89
all 42566
imp 42567 89
= 3776 1250
imp 3838 1778
imp 42570 89
imp 42571 89
imp 9861 42572
imp 42573 89
imp 42574 89
imp 42569 42575
imp 42576 89
imp 42577 89
all 42578
imp 42579 89
imp 42580 89
all 42581
imp 42582 89
imp 42583 89
all 42584
imp 42585 89
imp 42586 89
all 42587
imp 42588 89
imp 42568 42589
imp 42590 89
imp 42564 42591
imp 42592 89
imp 42593 89
all 42594
imp 42595 89
imp 42496 231
imp 1698 1852
imp 42598 89
imp 42599 89
imp 1845 42600
imp 42601 89
imp 42602 89
imp 42502 42603
imp 42604 89
imp 42605 89
all 42606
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
imp 42501 42617
imp 42618 89
imp 42597 42619
imp 42620 89
spec 42594 8 5746
= 18 0
imp 26417 42623
= 8 501
imp 42625 89
all 42626
imp 42627 89
= 669 1250
* 59 3764
= 42630 17
imp 42631 89
imp 793 42632
imp 42633 89
imp 42634 89
imp 759 42635
imp 42636 89
imp 42637 89
imp 9861 42638
imp 42639 89
imp 42640 89
imp 42629 42641
imp 42642 89
imp 42643 89
all 42644
imp 42645 89
imp 42646 89
all 42647
imp 42648 89
imp 42649 89
all 42650
imp 42651 89
imp 42652 89
all 42653
imp 42654 89
imp 42628 42655
imp 42656 89
imp 42624 42657
imp 42658 89
subst 3744 127 183 5746 9067
= 695 127
imp 42661 89
all 42662
imp 42663 89
imp 42664 1621
= 1931 558
imp 1663 1983
imp 42667 89
imp 42668 89
imp 42666 42669
imp 42670 89
imp 42671 89
all 42672
imp 42673 89
imp 42674 89
all 42675
imp 42676 89
imp 42677 89
all 42678
imp 42679 89
imp 42680 89
all 42681
imp 42682 89
imp 35693 42683
imp 42684 89
imp 42665 42685
imp 42686 89
= 5575 142
imp 42688 89
all 42689
imp 42690 89
imp 42691 2283
= 143 420
imp 42693 89
all 42694
imp 42695 89
= 1627 724
imp 1698 5611
imp 42698 89
imp 42699 89
imp 6001 42700
imp 42701 89
imp 42702 89
imp 42697 42703
imp 42704 89
imp 42705 89
all 42706
imp 42707 89
imp 42708 89
all 42709
imp 42710 89
imp 42711 89
all 42712
imp 42713 89
imp 42714 89
all 42715
imp 42716 89
imp 42696 42717
imp 42718 89
imp 42692 42719
imp 42720 89
= 5575 281
imp 42722 89
all 42723
imp 42724 89
imp 42725 206
= 1738 724
imp 6001 1781
imp 42728 89
imp 42729 89
imp 42727 42730
imp 42731 89
imp 42732 89
all 42733
imp 42734 89
imp 42735 89
all 42736
imp 42737 89
imp 42738 89
all 42739
imp 42740 89
imp 42741 89
all 42742
imp 42743 89
imp 38686 42744
imp 42745 89
imp 42726 42746
imp 42747 89
= 9819 281
imp 42749 89
all 42750
imp 42751 89
imp 42752 34889
= 282 501
imp 42754 89
all 42755
imp 42756 89
= 1738 1250
* 59 2468
= 42759 17
imp 42760 89
imp 793 42761
imp 42762 89
imp 42763 89
imp 1774 42764
imp 42765 89
imp 42766 89
imp 9861 42767
imp 42768 89
imp 42769 89
imp 42758 42770
imp 42771 89
imp 42772 89
all 42773
imp 42774 89
imp 42775 89
all 42776
imp 42777 89
imp 42778 89
all 42779
imp 42780 89
imp 42781 89
all 42782
imp 42783 89
imp 42757 42784
imp 42785 89
imp 42753 42786
imp 42787 89
imp 42748 42788
imp 42721 42789
= 1304 283
imp 42791 89
all 42792
imp 42793 89
imp 42794 1621
= 2638 506
imp 42796 89
all 42797
imp 42798 89
= 3776 671
imp 3838 1704
imp 42801 89
imp 42802 89
imp 1354 42803
imp 42804 89
imp 42805 89
imp 42800 42806
imp 42807 89
imp 42808 89
all 42809
imp 42810 89
imp 42811 89
all 42812
imp 42813 89
imp 42814 89
all 42815
imp 42816 89
imp 42817 89
all 42818
imp 42819 89
imp 42799 42820
imp 42821 89
imp 42795 42822
imp 42823 89
= 1304 284
imp 42825 89
all 42826
imp 42827 89
imp 42828 206
= 9825 671
imp 9885 1778
imp 42831 89
imp 42832 89
imp 1354 42833
imp 42834 89
imp 42835 89
imp 42830 42836
imp 42837 89
imp 42838 89
all 42839
imp 42840 89
imp 42841 89
all 42842
imp 42843 89
imp 42844 89
all 42845
imp 42846 89
imp 42847 89
all 42848
imp 42849 89
imp 26379 42850
imp 42851 89
imp 42829 42852
imp 42853 89
= 9911 284
imp 42855 89
all 42856
imp 42857 89
imp 42858 231
= 695 732
imp 42860 89
all 42861
imp 42862 89
= 9825 1671
imp 9885 1852
imp 42865 89
imp 42866 89
imp 9957 42867
imp 42868 89
imp 42869 89
imp 42864 42870
imp 42871 89
imp 42872 89
all 42873
imp 42874 89
imp 42875 89
all 42876
imp 42877 89
imp 42878 89
all 42879
imp 42880 89
imp 42881 89
all 42882
imp 42883 89
imp 42863 42884
imp 42885 89
imp 42859 42886
imp 42887 89
imp 42854 42888
imp 42824 42889
all 42890
imp 18330 1621
= 128 558
imp 42893 89
all 42894
imp 42895 89
= 1931 1242
imp 6415 1983
imp 42898 89
imp 42899 89
imp 42897 42900
imp 42901 89
imp 42902 89
all 42903
imp 42904 89
imp 42905 89
all 42906
imp 42907 89
imp 42908 89
all 42909
imp 42910 89
imp 42911 89
all 42912
imp 42913 89
imp 42896 42914
imp 42915 89
imp 42892 42916
imp 42917 89
= 5942 304
imp 42919 89
all 42920
imp 42921 89
imp 42922 206
= 2072 1242
imp 6415 2111
imp 42925 89
imp 42926 89
imp 42924 42927
imp 42928 89
imp 42929 89
all 42930
imp 42931 89
imp 42932 89
all 42933
imp 42934 89
imp 42935 89
all 42936
imp 42937 89
imp 42938 89
all 42939
imp 42940 89
imp 23134 42941
imp 42942 89
imp 42923 42943
imp 42944 89
= 10010 304
imp 42946 89
all 42947
imp 42948 89
imp 42949 231
= 444 696
imp 42951 89
all 42952
imp 42953 89
= 2072 1636
imp 10056 2170
imp 42956 89
imp 42957 89
imp 42955 42958
imp 42959 89
imp 42960 89
all 42961
imp 42962 89
imp 42963 89
all 42964
imp 42965 89
imp 42966 89
all 42967
imp 42968 89
imp 42969 89
all 42970
imp 42971 89
imp 42954 42972
imp 42973 89
imp 42950 42974
imp 42975 89
imp 42945 42976
imp 42918 42977
all 42978
all 42979
spec 2196 142 5746
spec 42980 17 42981
spec 42891 5 42982
spec 42790 1 42983
mp 42687 42984 5746
mp 42553 42985 5746
subst 42659 183 127 42660 42986
mp 42621 42622 42987
intro 42988
mp 42596 5746 42989
intro 42990
gen 42991
mp 42555 42559 42992
intro 42993
dne 42994
mp 42526 5746 42995
intro 42996
gen 42997
mp 7345 42492 42998
intro 42999
dne 43000
mp 42465 5746 43001
intro 43002
gen 43003
mp 211 42435 43004
intro 43005
dne 43006
mp 42313 5746 43007
intro 43008
= 17537 5
imp 43010 89
all 43011
imp 43012 89
imp 43013 1438
= 8 183
imp 43015 89
all 43016
imp 43017 89
= 669 284
= 695 4275
imp 43020 89
all 43021
imp 43022 89
+ 4280 283
= 17 43024
imp 43025 89
all 43026
imp 43027 89
imp 43028 89
imp 43023 43029
imp 43030 89
imp 43031 89
imp 4272 43032
imp 43033 89
imp 43034 89
imp 415 43035
imp 43036 89
imp 43037 89
all 43038
imp 43039 89
imp 43040 89
all 43041
imp 43042 89
imp 43043 2040
imp 43044 89
imp 43045 89
imp 43019 43046
imp 43047 89
imp 43048 89
all 43049
imp 43050 89
imp 43051 89
all 43052
imp 43053 89
imp 43054 89
all 43055
imp 43056 89
imp 43057 89
all 43058
imp 43059 89
imp 43018 43060
imp 43061 89
imp 43014 43062
imp 43063 89
spec 42311 51 5746
= 17572 5
imp 43066 89
all 43067
imp 43068 89
imp 43069 1438
= 8 304
imp 43071 89
all 43072
imp 43073 89
= 669 501
imp 42289 2040
imp 43076 89
imp 43077 89
imp 43075 43078
imp 43079 89
imp 43080 89
all 43081
imp 43082 89
imp 43083 89
all 43084
imp 43085 89
imp 43086 89
all 43087
imp 43088 89
imp 43089 89
all 43090
imp 43091 89
imp 43074 43092
imp 43093 89
imp 43070 43094
imp 43095 89
spec 1519 6 5746
subst 43096 0 1 27222 43097
mp 43064 43065 43098
intro 43099
mp 42313 5746 43100
intro 43101
mp 207 43009 43102
intro 43103
dne 43104
gen 43105
intro 43106
gen 43107
mp 42316 42433 43108
mp 2202 42263 43109
intro 43110
imp 26277 89
imp 35008 89
imp 35508 19594
imp 1087 43114
spec 225 17 5746
spec 43115 127 43116
mp 1930 43117 29944
subst 2889 17 127 5746 8418
mp 26277 5746 43119
intro 43120
mp 43113 43118 43121
imp 1808 42623
imp 1774 42635
imp 43124 89
imp 43125 89
imp 1845 43126
imp 43127 89
imp 43128 89
imp 1810 43129
imp 43130 89
imp 43131 89
all 43132
imp 43133 89
imp 43134 89
all 43135
imp 43136 89
imp 43137 89
all 43138
imp 43139 89
imp 43140 89
all 43141
imp 43142 89
imp 288 43143
imp 43144 89
imp 43123 43145
imp 43146 89
imp 1732 1621
imp 1774 1704
imp 43149 89
imp 43150 89
imp 1663 43151
imp 43152 89
imp 43153 89
imp 1739 43154
imp 43155 89
imp 43156 89
all 43157
imp 43158 89
imp 43159 89
all 43160
imp 43161 89
imp 43162 89
all 43163
imp 43164 89
imp 43165 89
all 43166
imp 43167 89
imp 1737 43168
imp 43169 89
imp 43148 43170
imp 43171 89
imp 1620 2283
imp 1663 42700
imp 43174 89
imp 43175 89
imp 1628 43176
imp 43177 89
imp 43178 89
all 43179
imp 43180 89
imp 43181 89
all 43182
imp 43183 89
imp 43184 89
all 43185
imp 43186 89
imp 43187 89
all 43188
imp 43189 89
imp 1626 43190
imp 43191 89
imp 43173 43192
imp 43193 89
+ 281 5
= 43195 283
= 5575 284
imp 43197 89
all 43198
imp 43199 89
imp 43200 206
= 9825 724
imp 6001 42833
imp 43203 89
imp 43204 89
imp 43202 43205
imp 43206 89
imp 43207 89
all 43208
imp 43209 89
imp 43210 89
all 43211
imp 43212 89
imp 43213 89
all 43214
imp 43215 89
imp 43216 89
all 43217
imp 43218 89
imp 5884 43219
imp 43220 89
imp 43201 43221
imp 43222 89
imp 9823 37198
* 59 31184
= 43225 17
imp 43226 89
imp 793 43227
imp 43228 89
imp 43229 89
imp 9885 43230
imp 43231 89
imp 43232 89
imp 9861 43233
imp 43234 89
imp 43235 89
imp 9826 43236
imp 43237 89
imp 43238 89
all 43239
imp 43240 89
imp 43241 89
all 43242
imp 43243 89
imp 43244 89
all 43245
imp 43246 89
imp 43247 89
all 43248
imp 43249 89
imp 8359 43250
imp 43251 89
imp 43224 43252
imp 43253 89
imp 43223 43254
imp 7882 43255
imp 43196 43256
+ 284 17
= 43258 420
imp 1308 1621
imp 1391 1704
imp 43261 89
imp 43262 89
imp 1354 43263
imp 43264 89
imp 43265 89
imp 1317 43266
imp 43267 89
imp 43268 89
all 43269
imp 43270 89
imp 43271 89
all 43272
imp 43273 89
imp 43274 89
all 43275
imp 43276 89
imp 43277 89
all 43278
imp 43279 89
imp 1315 43280
imp 43281 89
imp 43260 43282
imp 43283 89
= 1304 501
imp 43285 89
all 43286
imp 43287 89
imp 43288 206
= 9921 671
imp 1354 9984
imp 43291 89
imp 43292 89
imp 43290 43293
imp 43294 89
imp 43295 89
all 43296
imp 43297 89
imp 43298 89
all 43299
imp 43300 89
imp 43301 89
all 43302
imp 43303 89
imp 43304 89
all 43305
imp 43306 89
imp 5970 43307
imp 43308 89
imp 43289 43309
imp 43310 89
imp 9915 231
imp 9981 1852
imp 43313 89
imp 43314 89
imp 9957 43315
imp 43316 89
imp 43317 89
imp 9922 43318
imp 43319 89
imp 43320 89
all 43321
imp 43322 89
imp 43323 89
all 43324
imp 43325 89
imp 43326 89
all 43327
imp 43328 89
imp 43329 89
all 43330
imp 43331 89
imp 9920 43332
imp 43333 89
imp 43312 43334
imp 43335 89
imp 43311 43336
imp 43284 43337
imp 43259 43338
all 43339
= 20217 506
= 5942 732
imp 43342 89
all 43343
imp 43344 89
imp 43345 206
= 10020 1242
imp 6415 10083
imp 43348 89
imp 43349 89
imp 43347 43350
imp 43351 89
imp 43352 89
all 43353
imp 43354 89
imp 43355 89
all 43356
imp 43357 89
imp 43358 89
all 43359
imp 43360 89
imp 43361 89
all 43362
imp 43363 89
imp 6208 43364
imp 43365 89
imp 43346 43366
imp 43367 89
imp 10014 231
imp 10080 1852
imp 43370 89
imp 43371 89
imp 10056 43372
imp 43373 89
imp 43374 89
imp 10021 43375
imp 43376 89
imp 43377 89
all 43378
imp 43379 89
imp 43380 89
all 43381
imp 43382 89
imp 43383 89
all 43384
imp 43385 89
imp 43386 89
all 43387
imp 43388 89
imp 10019 43389
imp 43390 89
imp 43369 43391
imp 43392 89
imp 43368 43393
imp 7918 43394
imp 43341 43395
all 43396
all 43397
= 1615 558
= 5250 142
imp 43400 89
all 43401
imp 43402 89
imp 43403 1621
= 143 724
imp 43405 89
all 43406
imp 43407 89
= 1627 1363
imp 7961 1707
imp 43410 89
imp 43411 89
imp 43409 43412
imp 43413 89
imp 43414 89
all 43415
imp 43416 89
imp 43417 89
all 43418
imp 43419 89
imp 43420 89
all 43421
imp 43422 89
imp 43423 89
all 43424
imp 43425 89
imp 43408 43426
imp 43427 89
imp 43404 43428
imp 43429 89
= 5250 281
imp 43431 89
all 43432
imp 43433 89
imp 43434 206
= 282 724
imp 43436 89
all 43437
imp 43438 89
= 1738 1363
imp 7961 1781
imp 43441 89
imp 43442 89
imp 43440 43443
imp 43444 89
imp 43445 89
all 43446
imp 43447 89
imp 43448 89
all 43449
imp 43450 89
imp 43451 89
all 43452
imp 43453 89
imp 43454 89
all 43455
imp 43456 89
imp 43439 43457
imp 43458 89
imp 43435 43459
imp 43460 89
= 10110 281
imp 43462 89
all 43463
imp 43464 89
imp 43465 231
= 282 1250
imp 43467 89
all 43468
imp 43469 89
= 1738 1364
imp 10155 1855
imp 43472 89
imp 43473 89
imp 43471 43474
imp 43475 89
imp 43476 89
all 43477
imp 43478 89
imp 43479 89
all 43480
imp 43481 89
imp 43482 89
all 43483
imp 43484 89
imp 43485 89
all 43486
imp 43487 89
imp 43470 43488
imp 43489 89
imp 43466 43490
imp 43491 89
imp 43461 43492
imp 43430 43493
imp 43399 43494
all 43495
all 43496
all 43497
spec 1883 142 5746
spec 43498 127 43499
spec 43398 1 43500
spec 43340 17 43501
spec 43257 5 43502
mp 2068 43503 5746
mp 43194 43504 5746
mp 43172 43505 5746
mp 43147 5746 43506
intro 43507
gen 43508
mp 2070 43122 43509
intro 43510
dne 43511
mp 2191 5746 43512
intro 43513
= 13 51
imp 19620 1438
= 1931 420
imp 1980 1495
imp 43518 89
imp 43519 89
imp 1277 43520
imp 43521 89
imp 43522 89
imp 43517 43523
imp 43524 89
imp 43525 89
all 43526
imp 43527 89
imp 43528 89
all 43529
imp 43530 89
imp 43531 89
all 43532
imp 43533 89
imp 43534 89
all 43535
imp 43536 89
imp 19789 43537
imp 43538 89
imp 43516 43539
imp 43540 89
imp 19620 1621
imp 1277 1983
imp 43543 89
imp 43544 89
imp 43517 43545
imp 43546 89
imp 43547 89
all 43548
imp 43549 89
imp 43550 89
all 43551
imp 43552 89
imp 43553 89
all 43554
imp 43555 89
imp 43556 89
all 43557
imp 43558 89
imp 19789 43559
imp 43560 89
imp 43542 43561
imp 43562 89
imp 19842 2283
= 1627 506
imp 1956 42700
imp 43566 89
imp 43567 89
imp 43565 43568
imp 43569 89
imp 43570 89
all 43571
imp 43572 89
imp 43573 89
all 43574
imp 43575 89
imp 43576 89
all 43577
imp 43578 89
imp 43579 89
all 43580
imp 43581 89
imp 15232 43582
imp 43583 89
imp 43564 43584
imp 43585 89
imp 19842 206
imp 1956 32033
imp 43588 89
imp 43589 89
imp 43565 43590
imp 43591 89
imp 43592 89
all 43593
imp 43594 89
imp 43595 89
all 43596
imp 43597 89
imp 43598 89
all 43599
imp 43600 89
imp 43601 89
all 43602
imp 43603 89
imp 15232 43604
imp 43605 89
imp 43587 43606
imp 43607 89
imp 43608 3115
imp 43586 43609
= 695 283
imp 43611 89
all 43612
imp 43613 89
imp 43614 1621
= 3776 558
imp 1663 42803
imp 43617 89
imp 43618 89
imp 43616 43619
imp 43620 89
imp 43621 89
all 43622
imp 43623 89
imp 43624 89
all 43625
imp 43626 89
imp 43627 89
all 43628
imp 43629 89
imp 43630 89
all 43631
imp 43632 89
imp 15019 43633
imp 43634 89
imp 43615 43635
imp 43636 89
imp 43614 206
imp 1663 42572
imp 43639 89
imp 43640 89
imp 43616 43641
imp 43642 89
imp 43643 89
all 43644
imp 43645 89
imp 43646 89
all 43647
imp 43648 89
imp 43649 89
all 43650
imp 43651 89
imp 43652 89
all 43653
imp 43654 89
imp 15019 43655
imp 43656 89
imp 43638 43657
imp 43658 89
imp 43659 119
imp 43637 43660
all 43661
= 5575 127
imp 43663 89
all 43664
imp 43665 89
imp 43666 1621
= 128 420
imp 43668 89
all 43669
imp 43670 89
= 1931 724
imp 6001 1983
imp 43673 89
imp 43674 89
imp 43672 43675
imp 43676 89
imp 43677 89
all 43678
imp 43679 89
imp 43680 89
all 43681
imp 43682 89
imp 43683 89
all 43684
imp 43685 89
imp 43686 89
all 43687
imp 43688 89
imp 43671 43689
imp 43690 89
imp 43667 43691
imp 43692 89
imp 43666 206
imp 6001 2008
imp 43695 89
imp 43696 89
imp 43672 43697
imp 43698 89
imp 43699 89
all 43700
imp 43701 89
imp 43702 89
all 43703
imp 43704 89
imp 43705 89
all 43706
imp 43707 89
imp 43708 89
all 43709
imp 43710 89
imp 43671 43711
imp 43712 89
imp 43694 43713
imp 43714 89
imp 43715 119
imp 43693 43716
all 43717
all 43718
spec 2034 17 5746
spec 43719 17 43720
spec 43662 5 43721
spec 43610 51 43722
imp 3068 2283
= 1627 142
imp 1465 42700
imp 43726 89
imp 43727 89
imp 43725 43728
imp 43729 89
imp 43730 89
all 43731
imp 43732 89
imp 43733 89
all 43734
imp 43735 89
imp 43736 89
all 43737
imp 43738 89
imp 43739 89
all 43740
imp 43741 89
imp 1087 43742
imp 43743 89
imp 43724 43744
imp 43745 89
subst 43746 127 17 5746 5746
mp 43563 43723 43747
spec 2061 17 5746
mp 43541 43748 43749
subst 262 5 51 43750 7810
= 267 51
imp 1802 206
imp 1732 43753
spec 32086 183 32087
spec 43754 1 43755
subst 3744 127 17 5746 9067
subst 34963 17 127 43757 19595
mp 2066 43756 43758
mp 2132 43759 5746
subst 4901 1 0 43760 7228
subst 43752 0 1 43761 42166
subst 43515 51 5 43751 43762
subst 5217 8 51 43763 32484
imp 34963 1438
= 1738 142
imp 1774 1495
imp 43767 89
imp 43768 89
imp 1465 43769
imp 43770 89
imp 43771 89
imp 43766 43772
imp 43773 89
imp 43774 89
all 43775
imp 43776 89
imp 43777 89
all 43778
imp 43779 89
imp 43780 89
all 43781
imp 43782 89
imp 43783 89
all 43784
imp 43785 89
imp 19594 43786
imp 43787 89
imp 43765 43788
imp 43789 89
= 304 208
subst 43791 17 127 43757 19534
spec 2061 183 5746
subst 43790 183 304 43792 43793
subst 32117 51 8 43764 43794
mp 2191 5746 43795
intro 43796
mp 43112 43514 43797
intro 43798
dne 43799
mp 2191 5746 43800
intro 43801
= 128 304
imp 43803 89
all 43804
imp 43805 89
imp 1087 18305
imp 1620 43807
spec 19860 17 19861
spec 43808 183 43809
mp 1925 43810 5746
spec 117 17 5746
mp 43806 43811 43812
mp 2066 43756 43813
mp 2132 43814 5746
subst 4901 1 0 43815 7228
subst 32472 0 1 43816 15298
subst 32463 0 5 32092 43817
subst 5217 8 0 43818 32484
= 1804 5
imp 43820 89
all 43821
imp 43822 89
imp 43823 667
= 8 284
imp 43825 89
all 43826
imp 43827 89
= 669 696
imp 1845 802
imp 43830 89
imp 43831 89
imp 43829 43832
imp 43833 89
imp 43834 89
all 43835
imp 43836 89
imp 43837 89
all 43838
imp 43839 89
imp 43840 89
all 43841
imp 43842 89
imp 43843 89
all 43844
imp 43845 89
imp 43828 43846
imp 43847 89
imp 43824 43848
imp 43849 89
imp 43823 43850
spec 825 304 5746
spec 43851 183 43852
mp 2137 43853 32164
subst 32117 0 8 43819 43854
mp 2191 5746 43855
intro 43856
mp 29936 43802 43857
intro 43858
dne 43859
intro 43860
intro 43861
gen 43862
gen 43863
gen 43864
gen 43865
mp 2197 43111 43866
intro 43867
spec 1238 1 5746
imp 42224 1438
= 1240 283
imp 1301 1495
imp 43872 89
imp 43873 89
imp 723 43874
imp 43875 89
imp 43876 89
imp 43871 43877
imp 43878 89
imp 43879 89
all 43880
imp 43881 89
imp 43882 89
all 43883
imp 43884 89
imp 43885 89
all 43886
imp 43887 89
imp 43888 89
all 43889
imp 43890 89
imp 34856 43891
imp 43892 89
imp 43870 43893
imp 43894 89
* 52 51
= 43896 1
= 17632 5
= 18517 17
= 1490 5
imp 43900 43541
imp 1535 43901
imp 1597 43902
imp 1597 43903
imp 43899 43904
= 15192 127
imp 766 4637
imp 43907 89
imp 43908 89
imp 415 43909
imp 43910 89
imp 43911 89
all 43912
imp 43913 89
imp 43914 89
all 43915
imp 43916 89
imp 19842 1438
imp 1698 1495
imp 43919 89
imp 43920 89
imp 1956 43921
imp 43922 89
imp 43923 89
imp 43565 43924
imp 43925 89
imp 43926 89
all 43927
imp 43928 89
imp 43929 89
all 43930
imp 43931 89
imp 43932 89
all 43933
imp 43934 89
imp 43935 89
all 43936
imp 43937 89
imp 15232 43938
imp 43939 89
imp 43918 43940
imp 43941 89
imp 1491 43942
imp 1535 43943
imp 28423 43944
imp 43917 43945
imp 43906 43946
all 43947
= 14970 142
imp 43614 1438
imp 3838 1495
imp 43951 89
imp 43952 89
imp 1663 43953
imp 43954 89
imp 43955 89
imp 43616 43956
imp 43957 89
imp 43958 89
all 43959
imp 43960 89
imp 43961 89
all 43962
imp 43963 89
imp 43964 89
all 43965
imp 43966 89
imp 43967 89
all 43968
imp 43969 89
imp 15019 43970
imp 43971 89
imp 43950 43972
imp 43973 89
imp 1491 43974
imp 1535 43975
imp 759 43976
imp 1465 43977
imp 43949 43978
all 43979
all 43980
= 5575 420
imp 43982 89
all 43983
imp 43984 89
imp 43985 1438
= 1316 724
imp 1391 1495
imp 43988 89
imp 43989 89
imp 6001 43990
imp 43991 89
imp 43992 89
imp 43987 43993
imp 43994 89
imp 43995 89
all 43996
imp 43997 89
imp 43998 89
all 43999
imp 44000 89
imp 44001 89
all 44002
imp 44003 89
imp 44004 89
all 44005
imp 44006 89
imp 15023 44007
imp 44008 89
imp 43986 44009
imp 44010 89
imp 1491 44011
imp 793 44012
imp 1301 44013
imp 723 44014
imp 43871 44015
all 44016
all 44017
all 44018
= 1304 506
imp 44020 89
all 44021
imp 44022 89
imp 44023 1309
= 5976 671
imp 1354 6028
imp 44026 89
imp 44027 89
imp 44025 44028
imp 44029 89
imp 44030 89
all 44031
imp 44032 89
imp 44033 89
all 44034
imp 44035 89
imp 44036 89
all 44037
imp 44038 89
imp 44039 89
all 44040
imp 44041 89
imp 15034 44042
imp 44043 89
imp 44024 44044
imp 44045 89
imp 1303 44046
imp 793 44047
imp 1980 44048
imp 1277 44049
imp 43517 44050
all 44051
all 44052
all 44053
all 44054
= 5942 420
imp 44056 89
all 44057
imp 44058 89
imp 44059 1309
= 1311 558
imp 44061 89
all 44062
imp 44063 89
= 1316 1242
imp 6415 1400
imp 44066 89
imp 44067 89
imp 44065 44068
imp 44069 89
imp 44070 89
all 44071
imp 44072 89
imp 44073 89
all 44074
imp 44075 89
imp 44076 89
all 44077
imp 44078 89
imp 44079 89
all 44080
imp 44081 89
imp 44064 44082
imp 44083 89
imp 44060 44084
imp 44085 89
imp 1303 44086
imp 793 44087
imp 1301 44088
imp 1956 44089
imp 7322 44090
all 44091
all 44092
all 44093
all 44094
all 44095
spec 1432 5 5746
spec 44096 5 44097
spec 44055 51 44098
spec 44019 0 44099
spec 43981 1 44100
spec 43948 1 44101
spec 43905 51 44102
mp 43898 44103 18521
mp 1202 44104 5746
mp 1202 44105 5746
mp 841 44106 5746
* 5 51
* 44108 51
= 44109 1
= 44109 52
refl 43896
law 44112
subst 44111 52 1 29753 44113
subst 44110 52 1 29753 44114
mp 43897 44107 44115
mp 43895 5746 44116
intro 44117
gen 44118
mp 1237 43869 44119
intro 44120
dne 44121
gen 44122
mp 2062 43868 44123
intro 44124
= 283 142
= 420 283
* 283 208
= 5215 44128
* 506 208
= 44130 5215
= 506 420
imp 44131 44132
* 558 208
= 44134 236
= 558 5
imp 44135 44136
all 44137
spec 244 420 5746
spec 44138 283 44139
spec 44133 1 44140
= 3370 2785
* 896 420
= 44143 1
* 420 896
= 1 44145
= 44145 1
= 44145 2785
refl 40186
law 44149
subst 44148 69 19972 19978 44150
subst 44147 30027 30015 30187 44151
subst 44146 40186 30015 44152 44150
= 44143 17591
refl 32233
law 44155
subst 44154 69 19972 19978 44156
subst 44144 30273 30015 30317 44157
subst 44144 30015 40186 44153 44158
= 1 44143
imp 31355 3324
imp 7961 6259
imp 44162 89
imp 44163 89
imp 31361 44164
imp 44165 89
imp 44166 89
all 44167
imp 44168 89
imp 44169 89
all 44170
imp 44171 89
imp 44172 89
all 44173
imp 44174 89
imp 44175 89
all 44176
imp 44177 89
imp 31360 44178
imp 44179 89
imp 44161 44180
imp 44181 89
imp 31386 5168
imp 6451 29099
imp 44184 89
imp 44185 89
imp 9565 44186
imp 44187 89
imp 44188 89
imp 31392 44189
imp 44190 89
imp 44191 89
all 44192
imp 44193 89
imp 44194 89
all 44195
imp 44196 89
imp 44197 89
all 44198
imp 44199 89
imp 44200 89
all 44201
imp 44202 89
imp 31391 44203
imp 44204 89
imp 44183 44205
imp 44206 89
* 842 420
= 44208 142
imp 4211 44209
imp 31281 44210
imp 31438 44211
imp 31414 44212
imp 44207 44213
imp 31449 6130
imp 6682 29220
imp 44216 89
imp 44217 89
imp 9645 44218
imp 44219 89
imp 44220 89
imp 31455 44221
imp 44222 89
imp 44223 89
all 44224
imp 44225 89
imp 44226 89
all 44227
imp 44228 89
imp 44229 89
all 44230
imp 44231 89
imp 44232 89
all 44233
imp 44234 89
imp 31454 44235
imp 44236 89
imp 44215 44237
imp 44238 89
= 3839 283
imp 5299 44240
imp 1391 44241
imp 11891 44242
imp 31481 44243
imp 44239 44244
all 44245
imp 11243 6304
imp 9740 9601
imp 44248 89
imp 44249 89
imp 11249 44250
imp 44251 89
imp 44252 89
all 44253
imp 44254 89
imp 44255 89
all 44256
imp 44257 89
imp 44258 89
all 44259
imp 44260 89
imp 44261 89
all 44262
imp 44263 89
imp 11248 44264
imp 44265 89
imp 44247 44266
imp 44267 89
imp 6025 30902
imp 6415 44269
imp 12997 44270
imp 44268 44271
all 44272
all 44273
imp 11281 6559
imp 9680 10198
imp 44276 89
imp 44277 89
imp 11318 44278
imp 44279 89
imp 44280 89
imp 11283 44281
imp 44282 89
imp 44283 89
all 44284
imp 44285 89
imp 44286 89
all 44287
imp 44288 89
imp 44289 89
all 44290
imp 44291 89
imp 44292 89
all 44293
imp 44294 89
imp 11277 44295
imp 44296 89
imp 44275 44297
imp 44298 89
imp 6250 30996
imp 7961 44300
imp 31361 44301
imp 44299 44302
all 44303
all 44304
all 44305
spec 31566 283 31632
spec 44306 142 44307
spec 44274 127 44308
spec 44246 17 44309
spec 44214 5 44310
mp 44182 44311 5746
mp 31351 44312 5746
mp 31281 44313 5746
mp 1956 44314 5746
mp 759 44315 5746
subst 44160 32233 127 44316 44156
subst 10575 32233 40186 44159 44317
subst 31762 127 40186 44318 31642
subst 36553 30003 31647 31769 31767
subst 36576 31647 30003 44320 36581
subst 36576 30003 40186 44319 44321
subst 44142 69 208 5746 44322
mp 44129 44141 44323
mp 44127 5746 44324
intro 44325
gen 44326
mp 29957 29975 44327
intro 44328
dne 44329
mp 44126 5746 44330
intro 44331
gen 44332
mp 10324 10325 44333
intro 44334
dne 44335
mp 28258 5746 44336
intro 44337
gen 44338
mp 10321 10322 44339
intro 44340
dne 44341
mp 26277 5746 44342
intro 44343
gen 44344
mp 10321 10322 44345
intro 44346
dne 44347
mp 37 5746 44348
intro 44349
gen 44350
mp 1929 29944 44351
intro 44352
dne 44353
mp 119 5746 44354
intro 44355
spec 32056 1 32088
mp 1925 44357 5746
mp 2029 44358 5746
subst 4901 1 0 44359 7228
subst 3115 0 1 44360 32091
mp 119 5746 44361
intro 44362
mp 29936 44356 44363
intro 44364
dne 44365
intro 44366
intro 44367
gen 44368
gen 44369
gen 44370
gen 44371
mp 2035 44125 44372
intro 44373
mp 1892 5746 5746
intro 44375
intro 44376
mp 1915 5746 44377
intro 44378
dne 44379
mp 1891 44380 5746
intro 44381
intro 44382
gen 44383
gen 44384
gen 44385
mp 1921 44374 44386
intro 44387
imp 1548 271
all 44389
imp 1886 44390
all 44391
imp 1535 271
all 44393
ind 1886
spec 1536 1 5746
mp 1535 44396 5746
subst 4901 1 51 44397 7228
spec 476 0 5746
subst 271 51 1 44398 44399
intro 44400
gen 44401
mp 44394 44395 44402
imp 5115 691
all 44404
all 44405
imp 44406 5134
imp 44407 89
imp 44408 89
imp 415 44409
imp 44410 89
imp 44411 89
all 44412
imp 44413 89
imp 44414 89
all 44415
imp 44416 89
= 5 309
imp 44418 89
imp 793 44419
imp 44420 89
imp 44421 89
all 44422
imp 44423 89
imp 44417 44424
spec 1572 5 5746
spec 44425 1 44426
mp 1548 44427 5746
subst 262 5 1563 5746 7810
= 267 289
imp 44430 89
all 44431
imp 44432 89
imp 271 44433
imp 35655 44434
spec 627 183 5746
spec 44435 1 44436
spec 476 17 5746
mp 35651 44437 44438
imp 793 271
spec 44440 1 5746
mp 1562 44441 5746
mp 271 44439 44442
subst 271 1563 5 44429 44443
intro 44444
mp 1564 5746 5746
intro 44446
intro 44447
mp 1566 5746 44448
intro 44449
dne 44450
mp 1564 44445 44451
intro 44452
mp 1562 5746 5746
intro 44454
intro 44455
mp 1566 5746 44456
intro 44457
dne 44458
mp 1562 44453 44459
intro 44460
mp 1567 44461 5746
mp 620 5746 44462
intro 44463
gen 44464
mp 1569 44428 44465
intro 44466
dne 44467
intro 44468
gen 44469
intro 44470
gen 44471
mp 44392 44403 44472
mp 1887 44388 44473
intro 44474
imp 9823 42623
imp 9885 42635
imp 44477 89
imp 44478 89
imp 9861 44479
imp 44480 89
imp 44481 89
imp 9826 44482
imp 44483 89
imp 44484 89
all 44485
imp 44486 89
imp 44487 89
all 44488
imp 44489 89
imp 44490 89
all 44491
imp 44492 89
imp 44493 89
all 44494
imp 44495 89
imp 8359 44496
imp 44497 89
imp 44476 44498
imp 44499 89
imp 9915 3424
* 59 3437
= 44502 17
imp 44503 89
imp 793 44504
imp 44505 89
imp 44506 89
imp 9981 44507
imp 44508 89
imp 44509 89
imp 9957 44510
imp 44511 89
imp 44512 89
imp 9922 44513
imp 44514 89
imp 44515 89
all 44516
imp 44517 89
imp 44518 89
all 44519
imp 44520 89
imp 44521 89
all 44522
imp 44523 89
imp 44524 89
all 44525
imp 44526 89
imp 9920 44527
imp 44528 89
imp 44501 44529
imp 44530 89
imp 10014 15078
* 59 3877
= 44533 17
imp 44534 89
imp 793 44535
imp 44536 89
imp 44537 89
imp 10080 44538
imp 44539 89
imp 44540 89
imp 10056 44541
imp 44542 89
imp 44543 89
imp 10021 44544
imp 44545 89
imp 44546 89
all 44547
imp 44548 89
imp 44549 89
all 44550
imp 44551 89
imp 44552 89
all 44553
imp 44554 89
imp 44555 89
all 44556
imp 44557 89
imp 10019 44558
imp 44559 89
imp 44532 44560
imp 44561 89
* 284 1
* 767 44563
* 44564 669
= 44565 27339
+ 41624 1
= 44567 4275
imp 44568 89
all 44569
imp 44570 89
+ 4280 27342
= 17 44572
imp 44573 89
all 44574
imp 44575 89
imp 44576 89
imp 44571 44577
imp 44578 89
imp 44579 89
imp 4272 44580
imp 44581 89
imp 44582 89
imp 415 44583
imp 44584 89
imp 44585 89
all 44586
imp 44587 89
imp 44588 89
all 44589
imp 44590 89
= 18029 732
= 18271 696
* 27339 1
* 44594 1846
= 44595 27342
imp 30494 33041
* 59 3429
= 44598 17
imp 44599 89
imp 793 44600
imp 44601 89
imp 44602 89
imp 30525 44603
imp 44604 89
imp 44605 89
imp 10155 44606
imp 44607 89
imp 44608 89
imp 30501 44609
imp 44610 89
imp 44611 89
all 44612
imp 44613 89
imp 44614 89
all 44615
imp 44616 89
imp 44617 89
all 44618
imp 44619 89
imp 44620 89
all 44621
imp 44622 89
imp 30499 44623
imp 44624 89
imp 44597 44625
imp 44626 89
imp 44596 44627
imp 21919 44628
imp 30462 44629
imp 30488 44630
imp 44593 44631
+ 696 732
= 44633 1250
= 42630 27370
= 3764 0
imp 30554 44636
* 59 3869
= 44638 17
imp 44639 89
imp 793 44640
imp 44641 89
imp 44642 89
imp 30620 44643
imp 44644 89
imp 44645 89
imp 30596 44646
imp 44647 89
imp 44648 89
imp 30561 44649
imp 44650 89
imp 44651 89
all 44652
imp 44653 89
imp 44654 89
all 44655
imp 44656 89
imp 44657 89
all 44658
imp 44659 89
imp 44660 89
all 44661
imp 44662 89
imp 30559 44663
imp 44664 89
imp 44637 44665
imp 44666 89
imp 44635 44667
imp 21953 44668
imp 9885 44669
imp 30673 44670
imp 44634 44671
all 44672
+ 1250 696
= 44674 1671
= 3437 0
imp 30686 44676
* 59 28890
= 44678 17
imp 44679 89
imp 793 44680
imp 44681 89
imp 44682 89
imp 30752 44683
imp 44684 89
imp 44685 89
imp 30728 44686
imp 44687 89
imp 44688 89
imp 30693 44689
imp 44690 89
imp 44691 89
all 44692
imp 44693 89
imp 44694 89
all 44695
imp 44696 89
imp 44697 89
all 44698
imp 44699 89
imp 44700 89
all 44701
imp 44702 89
imp 30691 44703
imp 44704 89
imp 44677 44705
imp 44706 89
imp 44503 44707
imp 22030 44708
imp 9981 44709
imp 9957 44710
imp 44675 44711
all 44712
all 44713
= 3877 0
imp 30817 44715
* 59 3786
= 44717 17
imp 44718 89
imp 793 44719
imp 44720 89
imp 44721 89
imp 30875 44722
imp 44723 89
imp 44724 89
imp 30851 44725
imp 44726 89
imp 44727 89
imp 30824 44728
imp 44729 89
imp 44730 89
all 44731
imp 44732 89
imp 44733 89
all 44734
imp 44735 89
imp 44736 89
all 44737
imp 44738 89
imp 44739 89
all 44740
imp 44741 89
imp 30822 44742
imp 44743 89
imp 44716 44744
imp 44745 89
imp 44534 44746
imp 793 44747
imp 10080 44748
imp 10056 44749
imp 10021 44750
all 44751
all 44752
all 44753
imp 30913 1309
imp 30971 1397
imp 44756 89
imp 44757 89
imp 30947 44758
imp 44759 89
imp 44760 89
imp 30920 44761
imp 44762 89
imp 44763 89
all 44764
imp 44765 89
imp 44766 89
all 44767
imp 44768 89
imp 44769 89
all 44770
imp 44771 89
imp 44772 89
all 44773
imp 44774 89
imp 30918 44775
imp 44776 89
imp 44755 44777
imp 44778 89
imp 1303 44779
imp 793 44780
imp 30525 44781
imp 10155 44782
imp 30501 44783
all 44784
all 44785
all 44786
all 44787
= 1240 1327
= 31004 420
imp 44790 89
all 44791
imp 44792 89
imp 44793 1309
= 1311 6223
imp 44795 89
all 44796
imp 44797 89
= 1316 8116
imp 31042 1400
imp 44800 89
imp 44801 89
imp 44799 44802
imp 44803 89
imp 44804 89
all 44805
imp 44806 89
imp 44807 89
all 44808
imp 44809 89
imp 44810 89
all 44811
imp 44812 89
imp 44813 89
all 44814
imp 44815 89
imp 44798 44816
imp 44817 89
imp 44794 44818
imp 44819 89
imp 1303 44820
imp 793 44821
imp 1301 44822
imp 30596 44823
imp 44789 44824
all 44825
all 44826
all 44827
all 44828
all 44829
spec 1432 732 5746
spec 44830 501 44831
spec 44788 669 44832
spec 44754 284 44833
spec 44714 27339 44834
spec 44673 767 44835
spec 44632 44563 44836
= 18271 1
+ 501 283
s 44839
+ 732 420
s 44841
= 44842 208
refl 44840
law 44844
subst 44843 44839 506 5746 44845
+ 51 15162
+ 51 44847
= 1 44842
= 44842 1
+ 44847 51
+ 51 29004
+ 44852 51
= 44853 1
+ 15162 51
+ 51 44855
+ 29004 51
+ 51 44857
= 44858 267
= 44857 1
+ 283 22255
+ 420 267
+ 51 1311
= 44862 44863
+ 506 8
+ 5 3326
= 44865 44866
all 44867
spec 34 283 5746
spec 44868 51 44869
spec 44864 420 44870
+ 283 22283
+ 420 24164
= 44873 1311
refl 44872
law 44875
subst 44874 22283 22255 24163 44876
+ 29004 1
+ 420 3326
= 44878 44879
+ 15037 1
= 44881 44865
all 44882
spec 23 283 5746
spec 44883 420 44884
spec 44880 51 44885
subst 44860 44872 44861 44877 44886
subst 44860 44861 44847 44871 44887
refl 44856
law 44889
subst 44859 44855 44847 44888 44890
+ 44852 1
+ 51 44878
= 44892 44893
spec 17870 15162 17871
spec 44894 51 44895
subst 44854 44856 44848 44891 44896
s 44847
= 1 44853
+ 44847 0
s 44900
+ 44852 0
s 44902
= 44903 208
add0 44847
law 44905
refl 44901
law 44907
subst 44904 44900 44847 44906 44908
addS 44847 0
law 44910
subst 44854 44901 44898 44909 44911
refl 44851
law 44913
subst 44899 44851 44898 44912 44914
= 44841 1
+ 22255 283
+ 24060 420
= 44918 1
+ 51 3764
+ 51 3437
= 44921 267
spec 17600 283 17601
refl 44920
law 44924
subst 44922 3764 15162 44923 44925
spec 24091 283 24092
subst 44919 44920 44847 44926 44927
= 44841 15706
refl 44839
law 44930
subst 44929 501 22255 24180 44931
subst 44916 44917 44847 44928 44932
subst 44843 44839 44847 44933 44845
subst 44850 44898 44851 44915 44934
subst 44850 44851 44848 44897 44935
subst 44849 44840 44848 44936 44845
+ 22255 18074
+ 24060 22255
= 44939 1
+ 420 18074
+ 51 44941
+ 506 22255
+ 51 44943
= 44944 267
= 44943 1
+ 506 267
= 44947 24090
spec 17739 51 17740
spec 44948 283 44949
subst 44946 44920 44847 44926 44950
refl 44942
law 44952
subst 44945 44941 44847 44951 44953
spec 24091 18074 24092
subst 44940 44942 44848 44954 44955
+ 22255 284
+ 24060 501
= 44958 24089
refl 44957
law 44960
subst 44959 284 18074 22299 44961
= 18271 21894
refl 18029
law 44964
subst 44963 501 22255 24180 44965
subst 44838 44957 44938 44962 44966
subst 44838 44938 44848 44956 44967
subst 44838 44848 44840 44937 44968
subst 44838 44840 732 44846 44969
mp 44592 44837 44970
mp 30462 44971 31344
mp 27797 44972 27837
* 1250 127
s 44974
+ 44975 1
= 44976 2083
imp 44977 89
all 44978
imp 44979 89
+ 2088 44974
= 17 44981
imp 44982 89
all 44983
imp 44984 89
imp 44985 89
imp 44980 44986
imp 44987 89
imp 44988 89
imp 2080 44989
imp 44990 89
imp 44991 89
imp 415 44992
imp 44993 89
imp 44994 89
all 44995
imp 44996 89
imp 44997 89
all 44998
imp 44999 89
imp 5299 45000
spec 1234 283 5746
spec 45001 1 45002
mp 4211 45003 5746
mp 44591 44973 45004
* 27339 767
* 45006 1846
= 45007 1
* 5 44563
* 45009 142
* 501 45010
* 767 1
* 45012 127
* 284 45013
+ 45011 45014
* 17 767
* 45016 283
* 732 45017
* 30010 142
* 501 45019
+ 45018 45020
= 45021 1
* 284 17
+ 42021 45023
* 732 127
* 501 127
+ 45025 45026
* 208 127
= 45027 45028
= 1 44841
subst 45030 44839 506 5746 44931
subst 5761 506 44839 45031 16681
= 45027 1
+ 3218 17704
+ 17 45034
+ 17 45035
* 44840 17
* 44842 127
= 1 45038
= 45038 1
* 44848 17
+ 51 44852
* 45042 127
= 45043 1
* 44847 17
+ 28779 45045
* 44852 127
+ 30401 45047
= 45048 1
+ 17 45045
+ 127 45047
= 45051 128
= 45047 1
* 15162 17
+ 28779 45054
* 29004 127
+ 30401 45056
= 45057 1
+ 17 45054
+ 127 45056
= 45060 128
= 45056 1
+ 18969 17951
+ 30058 5174
= 45064 1
+ 3218 17951
+ 24509 5174
+ 24509 1
= 45067 45068
refl 45066
law 45070
subst 45069 17951 17704 17958 45071
= 45064 17962
refl 45063
law 45074
subst 45073 18969 3218 30063 45075
subst 45065 45066 45034 45072 45076
* 29004 1
+ 2785 3370
= 45078 45079
spec 30198 420 30199
spec 45080 17 45081
subst 45062 45063 45034 45077 45082
refl 45059
law 45084
subst 45061 45054 45034 45083 45085
+ 1 45056
= 45057 45087
refl 45055
law 45089
subst 45088 28779 17 28787 45090
subst 45058 45059 45035 45086 45091
* 44852 1
+ 55 45078
= 45093 45094
spec 17616 15162 17617
spec 45095 17 45096
subst 45053 45055 45035 45092 45097
refl 45050
law 45099
subst 45052 45045 45035 45098 45100
+ 1 45047
= 45048 45102
refl 45046
law 45104
subst 45103 28779 17 28787 45105
subst 45049 45050 45036 45101 45106
* 45042 1
+ 55 45093
= 45108 45109
spec 17616 44847 17617
spec 45110 17 45111
subst 45044 45046 45036 45107 45112
= 45038 605
refl 45037
law 45115
subst 45114 44840 44848 44936 45116
subst 45040 45041 45036 45113 45117
subst 45039 45037 45036 45118 45116
+ 17 3218
+ 24063 45120
+ 127 24509
+ 24065 45122
= 45123 1
+ 17704 45120
+ 17 45125
+ 17721 45122
+ 127 45127
= 45128 128
= 45127 1
+ 17704 3218
+ 17 45131
+ 17721 24509
+ 127 45133
= 45134 128
spec 18755 3218 18756
refl 45132
law 45137
subst 45135 45131 45034 45136 45138
spec 24269 3218 24270
subst 45130 45132 45035 45139 45140
refl 45126
law 45142
subst 45129 45125 45035 45141 45143
+ 24065 1
= 45145 24268
spec 24236 17704 24237
spec 45146 45120 45147
subst 45124 45126 45036 45144 45148
+ 24063 45023
+ 24065 45026
= 45151 45145
= 45026 1
* 18074 17
* 22255 127
= 45155 1
+ 28779 18969
+ 30401 30058
= 45158 1
+ 17 18969
+ 127 30058
= 45161 128
refl 45160
law 45163
subst 45162 18969 3218 30063 45164
+ 1 30058
= 45158 45166
refl 45157
law 45168
subst 45167 28779 17 28787 45169
subst 45159 45160 45120 45165 45170
* 22255 1
+ 55 2785
= 45172 45173
spec 17616 283 17617
spec 45174 17 45175
subst 45156 45157 45120 45171 45176
= 45026 605
refl 45023
law 45179
subst 45178 284 18074 22299 45180
subst 45153 45154 45120 45177 45181
refl 45150
law 45183
subst 45152 45023 45120 45182 45184
+ 1 45026
= 45027 45186
= 45025 1
* 22255 17
* 24060 127
= 45190 1
+ 28779 17951
+ 30401 5174
= 45193 1
+ 17 17951
+ 127 5174
= 45196 128
refl 45195
law 45198
subst 45197 17951 17704 17958 45199
= 45193 17962
refl 45192
law 45202
subst 45201 28779 17 28787 45203
subst 45194 45195 24063 45200 45204
* 24060 1
+ 55 3370
= 45206 45207
spec 17616 420 17617
spec 45208 17 45209
subst 45191 45192 24063 45205 45210
= 45025 605
refl 42021
law 45213
subst 45212 501 22255 24180 45214
subst 45188 45189 24063 45211 45215
refl 45024
law 45217
subst 45187 42021 24063 45216 45218
subst 45033 45150 45121 45185 45219
subst 45033 45121 45036 45149 45220
subst 45033 45036 45037 45119 45221
subst 45029 44839 506 45032 45222
* 732 1
+ 45224 45020
= 45225 45027
= 1 45017
+ 420 284
= 45228 506
imp 7888 1309
imp 6415 6028
imp 45231 89
imp 45232 89
imp 7894 45233
imp 45234 89
imp 45235 89
all 45236
imp 45237 89
imp 45238 89
all 45239
imp 45240 89
imp 45241 89
all 45242
imp 45243 89
imp 45244 89
all 45245
imp 45246 89
imp 7893 45247
imp 45248 89
imp 45230 45249
imp 45250 89
+ 506 501
= 45252 558
imp 21919 32283
imp 1956 45254
imp 31281 45255
imp 45253 45256
imp 44182 45257
+ 558 732
= 45259 724
imp 21953 32314
imp 3838 45261
imp 31438 45262
imp 45260 45263
imp 44207 45264
all 45265
+ 724 696
= 45267 671
imp 22030 3840
imp 1391 45269
imp 1354 45270
imp 45268 45271
imp 44239 45272
all 45273
all 45274
imp 6025 32329
imp 6415 45276
imp 7894 45277
imp 44268 45278
all 45279
all 45280
all 45281
imp 11281 1309
imp 9680 1397
imp 45284 89
imp 45285 89
imp 11318 45286
imp 45287 89
imp 45288 89
imp 11283 45289
imp 45290 89
imp 45291 89
all 45292
imp 45293 89
imp 45294 89
all 45295
imp 45296 89
imp 45297 89
all 45298
imp 45299 89
imp 45300 89
all 45301
imp 45302 89
imp 11277 45303
imp 45304 89
imp 45283 45305
imp 45306 89
imp 6250 1603
imp 7961 45308
imp 31361 45309
imp 45307 45310
all 45311
all 45312
all 45313
all 45314
= 7991 420
imp 45316 89
all 45317
imp 45318 89
imp 45319 1309
= 1311 1355
imp 45321 89
all 45322
imp 45323 89
= 1316 6416
imp 11386 1400
imp 45326 89
imp 45327 89
imp 45325 45328
imp 45329 89
imp 45330 89
all 45331
imp 45332 89
imp 45333 89
all 45334
imp 45335 89
imp 45336 89
all 45337
imp 45338 89
imp 45339 89
all 45340
imp 45341 89
imp 45324 45342
imp 45343 89
imp 45320 45344
imp 45345 89
= 1240 1326
imp 9565 1604
imp 45347 45348
imp 45346 45349
all 45350
all 45351
all 45352
all 45353
all 45354
spec 1613 506 5746
spec 45355 420 45356
spec 45315 142 45357
spec 45282 284 45358
spec 45275 17 45359
spec 45266 5 45360
spec 45258 44563 45361
mp 45251 45362 5746
= 45252 1
subst 45030 44839 44847 44933 44931
= 45252 3326
refl 45228
law 45367
subst 45366 284 18074 22299 45368
subst 45364 44941 44847 44951 45369
subst 45364 44847 44839 45365 45370
subst 45364 44839 506 5746 45371
mp 45229 45363 45372
mp 1956 45373 5746
mp 1980 45374 5746
mp 44591 45375 45004
refl 45010
law 45377
subst 45227 45010 17 45376 45378
* 501 1
+ 45025 45380
= 45381 45027
= 1 45019
= 44839 506
imp 43345 2368
imp 10080 3844
imp 45386 89
imp 45387 89
imp 6415 45388
imp 45389 89
imp 45390 89
imp 43347 45391
imp 45392 89
imp 45393 89
all 45394
imp 45395 89
imp 45396 89
all 45397
imp 45398 89
imp 45399 89
all 45400
imp 45401 89
imp 45402 89
all 45403
imp 45404 89
imp 6208 45405
imp 45406 89
imp 45385 45407
imp 45408 89
= 5250 696
imp 45410 89
all 45411
imp 45412 89
imp 45413 1309
= 30500 1363
imp 30525 1397
imp 45416 89
imp 45417 89
imp 7961 45418
imp 45419 89
imp 45420 89
imp 45415 45421
imp 45422 89
imp 45423 89
all 45424
imp 45425 89
imp 45426 89
all 45427
imp 45428 89
imp 45429 89
all 45430
imp 45431 89
imp 45432 89
all 45433
imp 45434 89
imp 6384 45435
imp 45436 89
imp 45414 45437
imp 45438 89
= 44841 558
* 44594 142
= 45441 127
imp 5299 45442
imp 30462 45443
imp 31281 45444
imp 45440 45445
imp 45439 45446
= 6356 1250
imp 45448 89
all 45449
imp 45450 89
imp 45451 3324
= 5250 671
imp 45453 89
all 45454
imp 45455 89
= 30560 1326
imp 30620 6256
imp 45458 89
imp 45459 89
imp 9565 45460
imp 45461 89
imp 45462 89
imp 45457 45463
imp 45464 89
imp 45465 89
all 45466
imp 45467 89
imp 45468 89
all 45469
imp 45470 89
imp 45471 89
all 45472
imp 45473 89
imp 45474 89
all 45475
imp 45476 89
imp 45456 45477
imp 45478 89
imp 45452 45479
imp 45480 89
+ 696 506
= 45482 724
= 1699 142
imp 15700 45484
imp 9885 45485
imp 31438 45486
imp 45483 45487
imp 45481 45488
all 45489
= 9627 1671
imp 45491 89
all 45492
imp 45493 89
imp 45494 5168
= 30692 1355
imp 30752 29099
imp 45497 89
imp 45498 89
imp 9645 45499
imp 45500 89
imp 45501 89
imp 45496 45502
imp 45503 89
imp 45504 89
all 45505
imp 45506 89
imp 45507 89
all 45508
imp 45509 89
imp 45510 89
all 45511
imp 45512 89
imp 45513 89
all 45514
imp 45515 89
imp 9534 45516
imp 45517 89
imp 45495 45518
imp 45519 89
+ 1250 558
= 45521 671
imp 9981 29161
imp 1354 45523
imp 45522 45524
imp 45520 45525
all 45526
all 45527
= 7521 1636
imp 45529 89
all 45530
imp 45531 89
imp 45532 6130
= 30823 1318
imp 30875 29220
imp 45535 89
imp 45536 89
imp 9740 45537
imp 45538 89
imp 45539 89
imp 45534 45540
imp 45541 89
imp 45542 89
all 45543
imp 45544 89
imp 45545 89
all 45546
imp 45547 89
imp 45548 89
all 45549
imp 45550 89
imp 45551 89
all 45552
imp 45553 89
imp 9631 45554
imp 45555 89
imp 45533 45556
imp 45557 89
imp 10080 29245
imp 6415 45559
imp 43347 45560
imp 45558 45561
all 45562
all 45563
all 45564
= 7549 1364
imp 45566 89
all 45567
imp 45568 89
imp 45569 1309
= 7521 1326
imp 45571 89
all 45572
imp 45573 89
= 30919 5321
imp 11318 44758
imp 45576 89
imp 45577 89
imp 45575 45578
imp 45579 89
imp 45580 89
all 45581
imp 45582 89
imp 45583 89
all 45584
imp 45585 89
imp 45586 89
all 45587
imp 45588 89
imp 45589 89
all 45590
imp 45591 89
imp 45574 45592
imp 45593 89
imp 45570 45594
imp 45595 89
imp 30525 1603
imp 7961 45597
imp 45415 45598
imp 45596 45599
all 45600
all 45601
all 45602
all 45603
spec 45355 501 45356
spec 45604 127 45605
spec 45565 283 45606
spec 45528 17 45607
spec 45490 767 45608
spec 45447 1 45609
mp 45409 45610 5746
mp 45384 45611 5746
mp 1956 45612 5746
mp 27797 45613 27837
mp 4211 45614 5746
refl 45013
law 45616
subst 45383 45013 17 45615 45617
subst 45382 17 45013 45618 45218
subst 45226 17 45010 45379 45619
subst 45022 45024 27339 45223 45620
* 5 2247
* 1 45622
* 127 26993
* 5 45624
* 1 45625
* 5 24509
* 1 45627
* 1 25730
* 5 34592
* 1 45630
* 142 26993
* 5 45632
* 1 45633
* 5 4651
* 1 45635
+ 45634 45636
+ 45631 45637
+ 45629 45638
+ 45628 45639
+ 45626 45640
+ 45623 45641
+ 25736 45642
= 1 45021
+ 45626 45628
+ 45623 45645
+ 25736 45646
+ 45639 45647
* 17 26993
* 5 45649
* 283 26999
* 17 45651
* 5 45652
+ 45653 30017
+ 45650 45654
+ 30015 45655
* 5 3223
* 17 4651
* 5 45658
* 142 26999
* 17 45660
* 5 45661
* 17 24512
* 5 45663
+ 45662 45664
+ 45659 45665
+ 45657 45666
+ 45656 45667
= 45668 1
+ 45628 45638
+ 45626 45670
+ 45623 45671
+ 25736 45672
+ 45629 45673
+ 45664 45655
+ 45662 45675
+ 45659 45676
+ 45657 45677
+ 30015 45678
= 45679 1
+ 45629 45672
+ 25736 45681
+ 30015 45677
+ 45657 45683
+ 45657 1
= 45684 45685
= 45683 1
+ 45629 45671
+ 45623 45688
+ 30015 45676
+ 45659 45690
+ 45659 1
= 45691 45692
= 45690 1
+ 45629 45670
+ 45626 45695
+ 30015 45675
+ 45662 45697
+ 45662 1
= 45698 45699
+ 45664 1
+ 30015 45701
+ 30015 1
+ 45664 45703
= 45702 45704
+ 30035 8
+ 5 30037
= 45706 45707
all 45708
spec 34 45629 5746
spec 45709 45628 45710
spec 45705 45638 45711
refl 45696
law 45713
subst 45700 45695 45640 45712 45714
+ 30015 45699
+ 45662 45703
= 45716 45717
spec 45709 45626 45710
spec 45718 45670 45719
subst 45694 45696 45641 45715 45720
refl 45689
law 45722
subst 45693 45688 45641 45721 45723
+ 30015 45692
+ 45659 45703
= 45725 45726
spec 45709 45623 45710
spec 45727 45671 45728
subst 45687 45689 45642 45724 45729
refl 45682
law 45731
subst 45686 45681 45642 45730 45732
+ 30015 45685
+ 45657 45703
= 45734 45735
spec 45709 25736 45710
spec 45736 45672 45737
subst 45680 45682 45643 45733 45738
+ 45638 45647
+ 45629 45740
+ 45655 45667
+ 30015 45742
= 45743 45703
= 45742 1
+ 45628 45637
+ 45626 45746
+ 45623 45747
+ 25736 45748
+ 45631 45749
+ 45664 45654
+ 45662 45751
+ 45659 45752
+ 45657 45753
+ 45650 45754
= 45755 1
+ 45631 45748
+ 25736 45757
+ 45650 45753
+ 45657 45759
= 45760 45685
= 45759 1
+ 45631 45747
+ 45623 45763
+ 45650 45752
+ 45659 45765
= 45766 45692
= 45765 1
+ 45631 45746
+ 45626 45769
+ 45650 45751
+ 45662 45771
= 45772 45699
+ 45650 45701
+ 45650 1
+ 45664 45775
= 45774 45776
* 127 26999
* 17 45778
+ 45779 8
+ 45779 1
+ 5 45781
= 45780 45782
all 45783
spec 34 45631 5746
spec 45784 45628 45785
spec 45777 45637 45786
refl 45770
law 45788
subst 45773 45769 45670 45787 45789
+ 45650 45699
+ 45662 45775
= 45791 45792
spec 45784 45626 45785
spec 45793 45746 45794
subst 45768 45770 45671 45790 45795
refl 45764
law 45797
subst 45767 45763 45671 45796 45798
+ 45650 45692
+ 45659 45775
= 45800 45801
spec 45784 45623 45785
spec 45802 45747 45803
subst 45762 45764 45672 45799 45804
refl 45758
law 45806
subst 45761 45757 45672 45805 45807
+ 45650 45685
+ 45657 45775
= 45809 45810
spec 45784 25736 45785
spec 45811 45748 45812
subst 45756 45758 45673 45808 45813
+ 45637 45647
+ 45631 45815
+ 45654 45667
+ 45650 45817
= 45818 45775
= 45817 1
+ 45628 45636
+ 45626 45821
+ 45623 45822
+ 25736 45823
+ 45634 45824
+ 45664 30017
+ 45662 45826
+ 45659 45827
+ 45657 45828
+ 45653 45829
= 45830 1
+ 45634 45823
+ 25736 45832
+ 45653 45828
+ 45657 45834
= 45835 45685
= 45834 1
+ 45634 45822
+ 45623 45838
+ 45653 45827
+ 45659 45840
= 45841 45692
= 45840 1
+ 45634 45821
+ 45626 45844
+ 45653 45826
+ 45662 45846
= 45847 45699
+ 45653 45701
+ 45653 1
+ 45664 45850
= 45849 45851
* 420 27077
* 127 45853
* 17 45854
+ 45855 8
+ 45855 1
+ 5 45857
= 45856 45858
all 45859
spec 34 45634 5746
spec 45860 45628 45861
spec 45852 45636 45862
refl 45845
law 45864
subst 45848 45844 45746 45863 45865
+ 45653 45699
+ 45662 45850
= 45867 45868
spec 45860 45626 45861
spec 45869 45821 45870
subst 45843 45845 45747 45866 45871
refl 45839
law 45873
subst 45842 45838 45747 45872 45874
+ 45653 45692
+ 45659 45850
= 45876 45877
spec 45860 45623 45861
spec 45878 45822 45879
subst 45837 45839 45748 45875 45880
refl 45833
law 45882
subst 45836 45832 45748 45881 45883
+ 45653 45685
+ 45657 45850
= 45885 45886
spec 45860 25736 45861
spec 45887 45823 45888
subst 45831 45833 45749 45884 45889
+ 45636 45647
+ 45634 45891
+ 30017 45667
+ 45653 45893
= 45894 45850
= 45893 1
+ 45636 45646
+ 25736 45897
+ 30017 45666
+ 45657 45899
= 45900 45685
= 45899 1
+ 45636 45645
+ 45623 45903
+ 30017 45665
+ 45659 45905
= 45906 45692
= 45905 1
+ 45636 45628
+ 45626 45909
+ 30017 45664
+ 45662 45911
= 45912 45699
+ 30017 1
+ 1 30017
= 45914 45915
spec 15 45636 5746
spec 45916 45628 45917
refl 45910
law 45919
subst 45913 45909 45821 45918 45920
+ 30017 45699
+ 45662 45914
= 45922 45923
* 127 24793
* 17 45925
+ 45926 8
+ 45926 1
+ 5 45928
= 45927 45929
all 45930
spec 34 45636 5746
spec 45931 45626 45932
spec 45924 45628 45933
subst 45908 45910 45822 45921 45934
refl 45904
law 45936
subst 45907 45903 45822 45935 45937
+ 30017 45692
+ 45659 45914
= 45939 45940
spec 45931 45623 45932
spec 45941 45645 45942
subst 45902 45904 45823 45938 45943
refl 45898
law 45945
subst 45901 45897 45823 45944 45946
+ 30017 45685
+ 45657 45914
= 45948 45949
spec 45931 25736 45932
spec 45950 45646 45951
subst 45896 45898 45824 45947 45952
refl 45892
law 45954
subst 45895 45891 45824 45953 45955
+ 45654 1
+ 45653 45914
= 45957 45958
+ 45855 5
+ 45960 1
= 45961 45856
all 45962
spec 23 45634 5746
spec 45963 45636 45964
spec 45959 45647 45965
subst 45820 45892 45825 45956 45966
subst 45820 45825 45749 45890 45967
refl 45816
law 45969
subst 45819 45815 45749 45968 45970
+ 45655 1
+ 45650 45957
= 45972 45973
+ 45779 5
+ 45975 1
= 45976 45780
all 45977
spec 23 45631 5746
spec 45978 45637 45979
spec 45974 45647 45980
subst 45745 45816 45750 45971 45981
subst 45745 45750 45673 45814 45982
refl 45741
law 45984
subst 45744 45740 45673 45983 45985
+ 45656 1
+ 30015 45972
= 45987 45988
+ 30035 5
+ 45990 1
= 45991 45706
all 45992
spec 23 45629 5746
spec 45993 45638 45994
spec 45989 45647 45995
subst 45669 45741 45674 45986 45996
subst 45669 45674 45643 45739 45997
+ 45639 45014
+ 45656 45020
= 46000 45987
= 45020 1
+ 25736 45628
* 18074 46003
+ 45657 45664
* 22255 46005
= 46006 1
+ 45623 45626
+ 46003 46008
+ 45659 45662
+ 46005 46010
= 46011 1
+ 45628 46008
+ 25736 46013
+ 45664 46010
+ 45657 46015
= 46016 45685
= 46015 1
+ 45628 45626
+ 45623 46019
+ 45664 45662
+ 45659 46021
= 46022 45692
+ 1 45664
= 45701 46024
spec 15 45628 5746
spec 46025 45626 46026
refl 46020
law 46028
subst 46023 46019 45645 46027 46029
+ 45664 45692
+ 45659 45701
= 46031 46032
* 127 34535
* 17 46034
+ 46035 8
+ 46035 1
+ 5 46037
= 46036 46038
all 46039
spec 34 45628 5746
spec 46040 45623 46041
spec 46033 45626 46042
subst 46018 46020 45646 46030 46043
refl 46014
law 46045
subst 46017 46013 45646 46044 46046
+ 46005 1
+ 45657 45701
= 46048 46049
* 17 2247
+ 46051 5
+ 46052 1
+ 46051 8
= 46053 46054
all 46055
spec 23 25736 5746
spec 46056 45628 46057
spec 46050 46008 46058
subst 46012 46014 45647 46047 46059
* 51 46003
* 283 46003
+ 46061 46062
* 51 46005
* 420 46005
+ 46064 46065
= 46066 1
+ 46003 46062
+ 46005 46065
= 46069 46048
= 46065 1
* 283 25736
* 283 45628
+ 46072 46073
* 420 45657
* 420 45664
+ 46075 46076
= 46077 1
+ 45623 46073
+ 45659 46076
= 46080 45692
= 46076 1
* 283 45627
* 1 46083
* 420 45663
* 5 46085
= 46086 59
= 46085 1
* 283 24509
* 5 46089
* 420 24512
* 17 46091
= 46092 70
= 46091 1
* 2247 420
* 4651 1
* 142 2785
= 46096 46097
spec 33928 283 33929
spec 46098 420 46099
* 2465 420
* 19364 506
= 46102 17622
spec 30061 127 30062
refl 46101
law 46105
subst 46103 2465 2247 46104 46106
= 1 46102
* 19364 1
* 420 2327
= 46109 46110
spec 30074 127 30075
spec 46111 420 46112
subst 46108 46101 46089 46113 46106
subst 46094 46101 46095 46107 46114
subst 46094 46095 45624 46100 46115
refl 46090
law 46117
subst 46093 46089 45624 46116 46118
* 2203 24509
spec 30087 24509 30088
* 2974 24509
* 17951 24512
* 1 24512
= 46123 46124
refl 46122
law 46126
subst 46125 2974 2203 30094 46127
= 1 46123
spec 30101 24509 30102
subst 46129 46122 46083 46130 46127
subst 46088 46122 46120 46128 46131
subst 46088 46120 46090 46121 46132
subst 46088 46090 45625 46119 46133
refl 46084
law 46135
subst 46087 46083 45625 46134 46136
* 35865 45627
* 421 1
* 5 2785
= 46139 46140
spec 85 283 25742
spec 46141 45627 46142
* 2585 45627
* 17950 45663
* 1 45663
= 46145 46146
spec 30061 1 30062
refl 46144
law 46149
subst 46147 2585 35865 46148 46150
= 1 46145
spec 30074 1 30075
spec 40200 45627 46153
subst 46152 46144 46073 46154 46150
subst 46082 46144 46138 46151 46155
subst 46082 46138 46084 46143 46156
subst 46082 46084 45626 46137 46157
refl 46079
law 46159
subst 46081 46073 45626 46158 46160
+ 1 46076
= 46077 46162
= 46075 1
* 283 5146
* 1 46165
* 420 3223
* 5 46167
= 46168 59
= 46167 1
* 5 2465
* 17 19364
= 46172 70
refl 46171
law 46174
subst 46173 2465 2247 46104 46175
* 2203 127
spec 30087 127 30088
* 2974 127
* 17951 142
= 46180 4556
refl 46179
law 46182
subst 46181 2974 2203 30094 46183
= 1 46180
spec 30101 127 30102
subst 46185 46179 46165 46186 46183
subst 46170 46179 46177 46184 46187
subst 46170 46177 46171 46178 46188
subst 46170 46171 45622 46176 46189
refl 46166
law 46191
subst 46169 46165 45622 46190 46192
* 35865 5146
spec 46141 5146 46142
* 2585 5146
* 17950 3223
* 1 3223
= 46197 46198
refl 46196
law 46200
subst 46199 2585 35865 46148 46201
= 1 46197
spec 40200 5146 46153
subst 46203 46196 46072 46204 46201
subst 46164 46196 46194 46202 46205
subst 46164 46194 46166 46195 46206
subst 46164 46166 45623 46193 46207
refl 46074
law 46209
subst 46163 46072 45623 46208 46210
subst 46078 46079 46008 46161 46211
* 420 45685
+ 46075 2785
= 46213 46214
spec 30229 25736 30230
spec 46215 45628 46216
subst 46071 46074 46008 46212 46217
refl 46068
law 46219
subst 46070 46062 46008 46218 46220
+ 1 46065
= 46066 46222
= 46064 1
* 51 25736
* 51 45628
+ 46225 46226
* 51 45657
* 51 45664
+ 46228 46229
= 46230 1
+ 25736 46226
+ 45657 46229
= 46233 45685
spec 56 45628 5746
refl 46232
law 46236
subst 46234 46226 45628 46235 46237
+ 1 46229
= 46230 46239
spec 56 25736 5746
refl 46227
law 46242
subst 46240 46225 25736 46241 46243
subst 46231 46232 46003 46238 46244
* 51 45685
+ 46228 55
= 46246 46247
spec 24143 25736 24144
spec 46248 45628 46249
subst 46224 46227 46003 46245 46250
refl 46063
law 46252
subst 46223 46061 46003 46251 46253
subst 46067 46068 46009 46221 46254
spec 45174 46003 45175
subst 46007 46063 46009 46255 46256
subst 46007 46009 45647 46060 46257
* 18074 45013
* 22255 45019
= 46260 45172
= 45019 1
+ 64 40843
* 46263 127
* 30268 142
= 46265 1
* 40843 127
+ 25587 46267
* 30040 142
+ 25727 46269
= 46270 1
+ 25736 46267
+ 45657 46269
= 46273 45685
= 46269 1
* 421 127
* 1 46276
* 17720 142
* 5 46278
= 46279 59
= 46278 1
* 5 30058
* 17 39149
= 46283 70
spec 17663 127 17664
refl 46282
law 46286
subst 46284 30058 24509 46285 46287
spec 31857 127 31858
subst 46281 46282 45627 46288 46289
refl 46277
law 46291
subst 46280 46276 45627 46290 46292
* 30040 1
* 5 31855
= 46294 46295
spec 85 421 25742
spec 46296 127 46297
subst 46275 46277 45628 46293 46298
refl 46272
law 46300
subst 46274 46267 45628 46299 46301
+ 1 46269
= 46270 46303
refl 46268
law 46305
subst 46304 25587 25736 25744 46306
subst 46271 46272 46003 46302 46307
* 30268 1
+ 25739 46294
= 46309 46310
+ 3228 5
* 46312 1
+ 29429 59
= 46313 46314
all 46315
spec 80 64 5746
spec 46316 40843 46317
spec 46311 127 46318
subst 46266 46268 46003 46308 46319
= 45019 4556
= 30010 1
+ 5 421
* 46323 1
= 30337 1
+ 59 46139
= 30342 1
+ 64 46139
= 30346 19983
= 30341 1
* 5 17591
= 30350 1
* 64 420
spec 25741 420 25743
= 30355 17622
refl 5606
law 46336
subst 46335 59 64 25750 46337
= 1 30355
spec 84 420 25760
subst 46339 5606 46331 46340 46337
subst 46332 5606 46333 46338 46341
subst 46332 46333 40843 46334 46342
= 30366 70
refl 46140
law 46345
subst 46344 2785 17591 17665 46346
spec 31857 1 31858
subst 46330 46140 46331 46347 46348
subst 46330 46331 40843 46343 46349
refl 46328
law 46351
subst 46329 46139 40843 46350 46352
+ 1 30341
= 30342 46354
refl 46326
law 46356
subst 46355 59 64 25750 46357
subst 46327 46328 46263 46353 46358
* 30336 1
+ 70 31855
= 46360 46361
spec 17791 421 17792
spec 46362 1 46363
subst 46325 46326 46263 46359 46364
= 30010 64
= 27339 1
* 22255 5
= 30397 1
+ 401 17950
= 30400 1
+ 5 17950
= 30404 25
refl 46372
law 46374
subst 46373 17950 421 17964 46375
= 30400 18503
refl 46370
law 46378
subst 46377 401 5 41986 46379
subst 46371 46372 46323 46376 46380
spec 45208 5 45209
subst 46369 46370 46323 46381 46382
= 27339 2659
refl 767
law 46385
subst 46384 501 22255 24180 46386
subst 46367 46368 46323 46383 46387
refl 45012
law 46389
subst 46366 767 46323 46388 46390
subst 46322 46324 46263 46365 46391
subst 46321 45012 46263 46392 45617
subst 46262 46264 46003 46320 46393
refl 46259
law 46395
subst 46261 45013 46003 46394 46396
* 1 45019
= 45020 46398
refl 45014
law 46400
subst 46399 284 18074 22299 46401
subst 46002 46259 46004 46397 46402
subst 46002 46004 45647 46258 46403
refl 45999
law 46405
subst 46001 45014 45647 46404 46406
+ 1 45020
= 45021 46408
= 45018 1
+ 45629 45631
* 22255 46411
+ 30015 45650
* 24060 46413
= 46414 1
+ 46411 45637
+ 46413 1
+ 30015 45775
= 46417 46418
spec 45993 45631 45994
spec 46419 45637 46420
* 51 46411
* 420 46411
+ 46422 46423
* 51 46413
* 506 46413
+ 46425 46426
= 46427 1
+ 46411 46423
+ 46413 46426
= 46430 46417
= 46426 1
+ 45636 45634
spec 45916 45634 45917
* 420 45629
* 420 45631
+ 46435 46436
* 506 30015
* 506 45650
+ 46438 46439
= 46440 1
+ 45636 46436
+ 30017 46439
= 46443 45914
= 46439 1
* 420 45630
* 1 46446
* 506 45649
* 5 46448
= 46449 59
= 46448 1
* 420 34592
* 5 46452
* 506 26993
* 17 46454
= 46455 70
= 46454 1
* 142 3467
* 283 4916
= 46459 2585
refl 46458
law 46461
subst 46460 3467 26993 27053 46462
* 4651 283
* 24768 1
* 283 3370
= 46465 46466
spec 40201 420 40202
spec 46467 283 46468
* 19364 283
* 19503 420
= 46471 17591
spec 17663 142 17664
refl 46470
law 46474
subst 46472 19364 4651 46473 46475
= 1 46471
* 19503 1
* 506 2585
= 46478 46479
spec 31844 142 31845
spec 46480 283 46481
subst 46477 46470 46452 46482 46475
subst 46457 46470 46464 46476 46483
subst 46457 46464 46458 46469 46484
subst 46457 46458 45632 46463 46485
refl 46453
law 46487
subst 46456 46452 45632 46486 46488
* 421 34592
spec 31857 34592 31858
* 17950 34592
* 5188 26993
* 1 26993
= 46493 46494
refl 46492
law 46496
subst 46495 17950 421 17964 46497
= 1 46493
spec 31870 34592 31871
subst 46499 46492 46446 46500 46497
subst 46451 46492 46490 46498 46501
subst 46451 46490 46453 46491 46502
subst 46451 46453 45633 46489 46503
refl 46447
law 46505
subst 46450 46446 45633 46504 46506
* 17591 45630
spec 36460 45630 36461
* 2785 45630
* 5202 45649
* 1 45649
= 46511 46512
refl 46510
law 46514
subst 46513 2785 17591 17665 46515
= 1 46511
spec 30073 45630 36470
subst 46517 46510 46436 46518 46515
subst 46445 46510 46508 46516 46519
subst 46445 46508 46447 46509 46520
subst 46445 46447 45634 46507 46521
refl 46442
law 46523
subst 46444 46436 45634 46522 46524
+ 1 46439
= 46440 46526
= 46438 1
* 420 25730
* 1 46529
* 506 3218
* 5 46531
= 46532 59
= 46531 1
* 5 19364
= 30290 70
refl 46535
law 46537
subst 46536 19364 4651 46473 46538
* 421 142
spec 31857 142 31858
* 17950 142
* 5188 283
= 46543 35865
refl 46542
law 46545
subst 46544 17950 421 17964 46546
= 1 46543
spec 31870 142 31871
subst 46548 46542 46529 46549 46546
subst 46534 46542 46540 46547 46550
subst 46534 46540 46535 46541 46551
subst 46534 46535 45635 46539 46552
refl 46530
law 46554
subst 46533 46529 45635 46553 46555
* 17591 25730
spec 36460 25730 36461
* 2785 25730
* 5202 3218
* 1 3218
= 46560 46561
refl 46559
law 46563
subst 46562 2785 17591 17665 46564
= 1 46560
spec 30073 25730 36470
subst 46566 46559 46435 46567 46564
subst 46528 46559 46557 46565 46568
subst 46528 46557 46530 46558 46569
subst 46528 46530 45636 46556 46570
refl 46437
law 46572
subst 46527 46435 45636 46571 46573
subst 46441 46442 46433 46525 46574
* 506 45703
+ 46438 3370
= 46576 46577
spec 17683 45629 17684
spec 46578 45631 46579
subst 46432 46437 46433 46575 46580
subst 46432 46433 45637 46434 46581
refl 46429
law 46583
subst 46431 46423 45637 46582 46584
+ 1 46426
= 46427 46586
= 46425 1
* 51 45629
* 51 45631
+ 46589 46590
* 51 30015
* 51 45650
+ 46592 46593
= 46594 1
+ 45629 46590
+ 30015 46593
= 46597 45703
spec 56 45631 5746
refl 46596
law 46600
subst 46598 46590 45631 46599 46601
+ 1 46593
= 46594 46603
spec 56 45629 5746
refl 46591
law 46606
subst 46604 46589 45629 46605 46607
subst 46595 46596 46411 46602 46608
* 51 45703
+ 46592 55
= 46610 46611
spec 24143 45629 24144
spec 46612 45631 46613
subst 46588 46591 46411 46609 46614
refl 46424
law 46616
subst 46587 46422 46411 46615 46617
subst 46428 46429 46416 46585 46618
spec 45208 46411 45209
subst 46415 46424 46416 46619 46620
subst 46415 46416 45639 46421 46621
* 22255 45010
* 24060 45017
= 46624 45206
= 45017 1
* 1 2203
+ 64 46627
* 46628 142
+ 19972 31647
* 46630 283
= 46631 1
* 64 142
* 46627 142
+ 46633 46634
* 31647 283
+ 30273 46636
= 46637 1
+ 45629 46634
+ 30015 46636
= 46640 45703
= 46636 1
* 2203 142
* 1 46643
* 17704 283
* 5 46645
= 46646 59
= 46645 1
* 5 3426
* 17 3467
= 46650 70
spec 30061 142 30062
refl 46649
law 46653
subst 46651 3426 34592 46652 46654
spec 30087 142 30088
subst 46648 46649 45630 46655 46656
refl 46644
law 46658
subst 46647 46643 45630 46657 46659
* 31647 1
* 5 30085
= 46661 46662
spec 85 2203 25742
spec 46663 142 46664
subst 46642 46644 45631 46660 46665
refl 46639
law 46667
subst 46641 46634 45631 46666 46668
+ 1 46636
= 46637 46670
spec 25741 142 25743
refl 46635
law 46673
subst 46671 46633 45629 46672 46674
subst 46638 46639 46411 46669 46675
* 46630 1
+ 25739 46661
= 46677 46678
spec 46316 46627 46317
spec 46679 142 46680
subst 46632 46635 46411 46676 46681
= 45017 35865
= 45016 1
+ 1 35865
* 5 46685
* 17 46323
= 46687 1
* 5 35865
+ 59 46689
+ 69 36550
= 46691 1
+ 64 46689
+ 19972 36550
= 46694 19983
= 36550 1
* 64 283
spec 25741 283 25743
= 30003 17591
refl 1699
law 46700
subst 46699 59 64 25750 46701
= 1 30003
spec 84 283 25760
subst 46703 1699 46689 46704 46701
subst 46696 1699 46697 46702 46705
subst 46696 46697 46627 46698 46706
refl 46693
law 46708
subst 46695 46689 46627 46707 46709
+ 1 36550
= 46691 46711
refl 46690
law 46713
subst 46712 59 64 25750 46714
subst 46692 46693 46628 46710 46715
* 127 8
+ 163 842
= 46717 46718
all 46719
spec 74 5 5746
spec 46720 1 46721
spec 72 35865 46722
subst 46688 46690 46628 46716 46723
= 45016 70
= 767 1
* 18074 1
= 46368 1
+ 55 2585
= 46370 1
+ 1 2585
= 46372 8
refl 46731
law 46733
subst 46732 2585 35865 46148 46734
= 46370 37408
refl 46729
law 46737
subst 46736 55 1 24712 46738
subst 46730 46731 46685 46735 46739
spec 45174 1 45175
subst 46728 46729 46685 46740 46741
= 767 64
refl 44563
law 46744
subst 46743 284 18074 22299 46745
subst 46726 46727 46685 46742 46746
refl 45009
law 46748
subst 46725 44563 46685 46747 46749
subst 46684 46686 46628 46724 46750
subst 46683 45009 46628 46751 45378
subst 46626 46629 46411 46682 46752
refl 46623
law 46754
subst 46625 45010 46411 46753 46755
* 1 45017
= 45018 46757
refl 45011
law 46759
subst 46758 501 22255 24180 46760
subst 46410 46623 46412 46756 46761
subst 46410 46412 45639 46622 46762
refl 45015
law 46764
subst 46409 45011 45639 46763 46765
subst 45022 45999 45648 46407 46766
subst 45022 45648 45643 45998 46767
subst 45644 45015 45643 46768 46765
* 5 26993
* 1 46770
+ 46771 40843
+ 46627 46772
+ 64 46773
* 46774 15174
* 17 26999
* 5 46776
+ 46777 30040
+ 31647 46778
+ 19972 46779
* 46780 15152
= 46781 1
+ 25736 45629
+ 46783 45672
+ 45657 30015
+ 46785 45677
= 46786 1
+ 46785 1
= 46788 45735
spec 46056 45629 46057
spec 46789 45672 46790
subst 46787 45682 45643 45733 46791
* 64 15174
* 46773 15174
+ 46793 46794
* 19972 15152
* 46779 15152
+ 46796 46797
= 46798 1
+ 46783 46794
+ 46785 46797
= 46801 46788
= 46797 1
+ 45623 45631
+ 46804 45747
+ 45659 45650
+ 46806 45752
= 46807 1
+ 46806 1
= 46809 45801
* 127 24768
* 17 46811
+ 46812 5
+ 46813 1
+ 46812 8
= 46814 46815
all 46816
spec 23 45623 5746
spec 46817 45631 46818
spec 46810 45747 46819
subst 46808 45764 45672 45799 46820
* 46627 15174
* 46772 15174
+ 46822 46823
* 31647 15152
* 46778 15152
+ 46825 46826
= 46827 1
+ 46804 46823
+ 46806 46826
= 46830 46809
= 46826 1
+ 45626 45634
+ 46833 45821
+ 45662 45653
+ 46835 45826
= 46836 1
+ 46835 1
= 46838 45868
* 283 27077
* 127 46840
* 17 46841
+ 46842 5
+ 46843 1
+ 46842 8
= 46844 46845
all 46846
spec 23 45626 5746
spec 46847 45634 46848
spec 46839 45821 46849
subst 46837 45845 45747 45866 46850
* 46771 15174
* 40843 15174
+ 46852 46853
* 46777 15152
* 30040 15152
+ 46855 46856
= 46857 1
+ 46833 46853
+ 46835 46856
= 46860 46838
= 46856 1
* 40843 142
+ 46267 46863
+ 46269 30274
= 46865 1
+ 45628 46863
+ 45664 30274
= 46868 45701
= 30274 1
* 1 46540
= 30285 59
= 30284 1
subst 46873 46535 45635 46539 46541
refl 46871
law 46875
subst 46872 46540 45635 46874 46876
spec 46296 142 46297
subst 46870 46871 45636 46877 46878
refl 46867
law 46880
subst 46869 46863 45636 46879 46881
+ 1 30274
= 46865 46883
refl 46864
law 46885
subst 46884 46267 45628 46299 46886
subst 46866 46867 45821 46882 46887
* 30040 143
+ 46269 46294
= 46889 46890
* 30042 8
* 30042 5
+ 46893 30306
= 46892 46894
all 46895
spec 74 40843 5746
spec 46896 127 46897
spec 46891 142 46898
subst 46862 46864 45821 46888 46899
refl 46859
law 46901
subst 46861 46853 45821 46900 46902
+ 1 46856
= 46857 46904
= 46855 1
* 46771 127
* 46771 142
+ 46907 46908
* 46777 142
* 46777 283
+ 46910 46911
= 46912 1
+ 45626 46908
+ 45662 46911
= 46915 45699
= 46911 1
* 46770 142
* 1 46918
* 46776 283
* 5 46920
= 46921 59
= 46920 1
* 26993 142
* 5 46924
* 26999 283
* 17 46926
= 46927 70
= 46926 1
* 283 4651
* 420 24768
= 46931 1
* 34592 420
* 26993 1
* 283 2785
= 46934 46935
spec 40201 283 40202
spec 46936 420 46937
* 3426 420
* 3467 506
= 46940 17622
refl 46939
law 46942
subst 46941 3426 34592 46652 46943
= 1 46940
* 3467 1
* 420 2585
= 46946 46947
spec 30074 142 30075
spec 46948 420 46949
subst 46945 46939 46930 46950 46943
subst 46932 46939 46933 46944 46951
subst 46932 46933 45632 46938 46952
* 283 19364
* 420 19503
= 46955 2785
refl 46954
law 46957
subst 46956 19364 4651 46473 46958
* 26999 1
* 420 3370
= 46960 46961
spec 30074 420 30075
spec 46962 142 46963
subst 46929 46954 46930 46959 46964
subst 46929 46930 45632 46953 46965
refl 46925
law 46967
subst 46928 46924 45632 46966 46968
* 46776 1
* 17 46960
= 46970 46971
spec 25758 26993 25759
spec 46972 142 46973
subst 46923 46925 45633 46969 46974
refl 46919
law 46976
subst 46922 46918 45633 46975 46977
* 46777 1
* 5 46970
= 46979 46980
spec 85 46770 25742
spec 46981 142 46982
subst 46917 46919 45634 46978 46983
refl 46914
law 46985
subst 46916 46908 45634 46984 46986
+ 1 46911
= 46912 46988
= 46910 1
* 46770 127
* 1 46991
* 46776 142
* 5 46993
= 46994 59
= 46993 1
* 26993 127
* 5 46997
* 26999 142
* 17 46999
= 47000 70
= 46999 1
* 283 30058
* 420 39149
= 47004 2785
refl 47003
law 47006
subst 47005 30058 24509 46285 47007
spec 46962 127 46963
subst 47002 47003 46089 47008 47009
subst 47002 46089 45624 46116 47010
refl 46998
law 47012
subst 47001 46997 45624 47011 47013
spec 46972 127 46973
subst 46996 46998 45625 47014 47015
refl 46992
law 47017
subst 46995 46991 45625 47016 47018
spec 46981 127 46982
subst 46990 46992 45626 47019 47020
refl 46909
law 47022
subst 46989 46907 45626 47021 47023
subst 46913 46914 46833 46987 47024
* 46777 143
+ 46910 46979
= 47026 47027
* 127 27077
* 17 47029
* 47030 8
* 47030 5
* 47030 1
+ 47032 47033
= 47031 47034
all 47035
spec 74 46771 5746
spec 47036 127 47037
spec 47028 142 47038
subst 46906 46909 46833 47025 47039
refl 46854
law 47041
subst 46905 46852 46833 47040 47042
subst 46858 46859 46834 46903 47043
* 46778 1
+ 46979 46294
= 47045 47046
+ 47030 5
* 47048 1
+ 47033 59
= 47049 47050
all 47051
spec 80 46771 5746
spec 47052 40843 47053
spec 47047 15174 47054
subst 46832 46854 46834 47044 47055
subst 46832 46834 45747 46851 47056
refl 46829
law 47058
subst 46831 46823 45747 47057 47059
+ 1 46826
= 46827 47061
= 46825 1
* 46627 127
+ 47064 46634
* 31647 142
+ 47066 46636
= 47067 1
+ 45623 46634
+ 45659 46636
= 47070 45692
refl 47069
law 47072
subst 47071 46634 45631 46666 47073
= 47067 46670
= 47066 1
* 1 46177
* 17704 142
* 5 47078
= 47079 59
= 47078 1
subst 47081 46171 45622 46176 46178
refl 47077
law 47083
subst 47080 46177 45622 47082 47084
spec 46663 127 46664
subst 47076 47077 45623 47085 47086
refl 47065
law 47088
subst 47075 47064 45623 47087 47089
subst 47068 47069 46804 47074 47090
* 31647 143
+ 47066 46661
= 47092 47093
* 31654 8
* 31654 5
* 31654 1
+ 47096 47097
= 47095 47098
all 47099
spec 74 46627 5746
spec 47100 127 47101
spec 47094 142 47102
subst 47063 47065 46804 47091 47103
refl 46824
law 47105
subst 47062 46822 46804 47104 47106
subst 46828 46829 46805 47060 47107
* 46779 1
+ 46661 47045
= 47109 47110
+ 31654 5
* 47112 1
+ 47097 59
= 47113 47114
all 47115
spec 80 46627 5746
spec 47116 46772 47117
spec 47111 15174 47118
subst 46803 46824 46805 47108 47119
subst 46803 46805 45672 46821 47120
refl 46800
law 47122
subst 46802 46794 45672 47121 47123
+ 1 46797
= 46798 47125
= 46796 1
+ 25587 46633
+ 25727 30273
= 47129 1
+ 25736 46633
+ 45657 30273
= 47132 45685
refl 47131
law 47134
subst 47133 46633 45629 46672 47135
+ 1 30273
= 47129 47137
refl 47128
law 47139
subst 47138 25587 25736 25744 47140
subst 47130 47131 46783 47136 47141
* 19972 143
+ 25727 25739
= 47143 47144
* 3228 8
+ 29446 29429
= 47146 47147
all 47148
spec 74 64 5746
spec 47149 127 47150
spec 47145 142 47151
subst 47127 47128 46783 47142 47152
refl 46795
law 47154
subst 47126 46793 46783 47153 47155
subst 46799 46800 46784 47124 47156
* 46780 1
+ 25739 47109
= 47158 47159
spec 46316 46773 46317
spec 47160 15174 47161
subst 46782 46795 46784 47157 47162
subst 46782 46784 45643 46792 47163
* 46774 669
* 46780 1846
= 47166 47158
refl 47165
law 47168
subst 47167 669 15174 15286 47169
* 1 1846
= 45007 47171
= 45006 1
* 46323 46685
* 30336 46323
= 47175 1
+ 46628 46772
+ 46630 1
+ 31647 1
+ 19972 47179
= 47178 47180
+ 46312 1
+ 3228 8
= 47182 47183
all 47184
spec 23 64 5746
spec 47185 46627 47186
spec 47181 46772 47187
* 421 46685
+ 46686 47189
* 17720 46323
+ 46687 47191
= 47192 1
+ 46628 47189
+ 46630 47191
= 47195 47178
= 47191 1
+ 40843 46771
+ 30040 1
+ 1 30040
= 47199 47200
spec 15 40843 5746
spec 47201 46771 47202
* 421 35865
+ 46139 47204
* 17720 421
+ 30341 47206
= 47207 1
+ 40843 47204
+ 30040 47206
= 47210 47199
= 47206 1
* 5 46494
* 5 26999
* 17 47214
= 47215 1
* 64 26993
spec 25741 26993 25743
* 59 26993
* 69 26999
* 1 26999
= 47220 47221
refl 47219
law 47223
subst 47222 59 64 25750 47224
= 1 47220
spec 84 26993 25760
subst 47226 47219 47213 47227 47224
subst 47216 47219 47217 47225 47228
subst 47216 47217 46771 47218 47229
* 420 35865
* 5 47231
* 506 421
* 17 47233
= 47234 70
= 47233 1
* 1 3467
* 5 4916
= 47238 59
refl 47237
law 47240
subst 47239 3467 26993 27053 47241
* 17591 283
spec 36460 283 36461
* 2785 283
* 5202 420
= 47246 17591
refl 47245
law 47248
subst 47247 2785 17591 17665 47249
= 1 47246
spec 30073 283 36470
subst 47251 47245 47231 47252 47249
subst 47236 47245 47243 47250 47253
subst 47236 47243 47237 47244 47254
subst 47236 47237 46494 47242 47255
refl 47232
law 47257
subst 47235 47231 46494 47256 47258
spec 31857 35865 31858
subst 47212 47232 47213 47259 47260
subst 47212 47213 46771 47230 47261
refl 47209
law 47263
subst 47211 47204 46771 47262 47264
+ 1 47206
= 47207 47266
refl 47205
law 47268
subst 47267 46139 40843 46350 47269
subst 47208 47209 47198 47265 47270
* 17720 8
+ 30341 31855
= 47272 47273
* 19193 8
* 19193 5
+ 47276 30297
= 47275 47277
all 47278
spec 74 421 5746
spec 47279 1 47280
spec 47274 35865 47281
subst 47197 47205 47198 47271 47282
subst 47197 47198 46772 47203 47283
refl 47194
law 47285
subst 47196 47189 46772 47284 47286
+ 1 47191
= 47192 47288
refl 47190
law 47290
subst 47289 46686 46628 46724 47291
subst 47193 47194 47177 47287 47292
spec 46362 46685 46363
subst 47176 47190 47177 47293 47294
subst 47176 47177 46774 47188 47295
* 46323 44563
* 30336 767
= 47298 46360
refl 47297
law 47300
subst 47299 44563 46685 46747 47301
* 1 767
= 45006 47303
refl 44564
law 47305
subst 47304 767 46323 46388 47306
subst 47173 47297 47174 47302 47307
subst 47173 47174 46774 47296 47308
refl 44565
law 47310
subst 47172 44564 46774 47309 47311
subst 45008 47165 46775 47170 47312
subst 45008 46775 45643 47164 47313
subst 45008 45643 45015 46769 47314
subst 45008 45015 27339 45621 47315
mp 44566 45005 47316
mp 44562 5746 47317
intro 47318
gen 47319
mp 10321 10322 47320
intro 47321
dne 47322
mp 44531 5746 47323
intro 47324
gen 47325
mp 10321 10322 47326
intro 47327
dne 47328
mp 44500 5746 47329
intro 47330
gen 47331
mp 10321 10322 47332
intro 47333
dne 47334
intro 47335
intro 47336
intro 47337
gen 47338
gen 47339
gen 47340
gen 47341
gen 47342
mp 1884 44475 47343
intro 47344
mp 1418 5746 5746
intro 47346
intro 47347
mp 1420 5746 47348
intro 47349
dne 47350
spec 1313 127 5746
mp 1241 47352 5746
intro 47353
mp 1315 47351 47354
= 32233 127
= 44143 142
* 3100 506
= 47358 283
* 3426 558
= 47360 420
* 3467 724
= 47362 1
= 5250 1329
imp 47364 89
all 47365
imp 47366 89
+ 1334 724
= 17 47368
imp 47369 89
all 47370
imp 47371 89
imp 47372 89
imp 47367 47373
imp 47374 89
imp 47375 89
imp 1325 47376
imp 47377 89
imp 47378 89
imp 415 47379
imp 47380 89
imp 47381 89
all 47382
imp 47383 89
imp 47384 89
all 47385
imp 47386 89
= 6356 6225
imp 47388 89
all 47389
imp 47390 89
+ 6230 671
= 17 47392
imp 47393 89
all 47394
imp 47395 89
imp 47396 89
imp 47391 47397
imp 47398 89
imp 47399 89
imp 6222 47400
imp 47401 89
imp 47402 89
imp 415 47403
imp 47404 89
imp 47405 89
all 47406
imp 47407 89
imp 47408 89
all 47409
imp 47410 89
imp 11902 35811
imp 47411 47412
imp 12990 119
imp 6451 47414
all 47415
spec 1601 671 5746
spec 47416 420 47417
spec 47413 17 47418
mp 47387 47419 5746
mp 1354 47420 5746
refl 420
law 47422
subst 3317 420 17 47421 47423
* 35865 724
= 47425 127
= 5942 1366
imp 47427 89
all 47428
imp 47429 89
+ 1371 558
= 17 47431
imp 47432 89
all 47433
imp 47434 89
imp 47435 89
imp 47430 47436
imp 47437 89
imp 47438 89
imp 1362 47439
imp 47440 89
imp 47441 89
imp 415 47442
imp 47443 89
imp 47444 89
all 47445
imp 47446 89
imp 47447 89
all 47448
imp 47449 89
imp 13325 23021
imp 47387 47451
imp 11902 119
imp 6250 47453
all 47454
spec 1601 724 5746
spec 47455 283 47456
spec 47452 5 47457
mp 47450 47458 5746
mp 1391 47459 5746
subst 3597 283 5 47460 11909
* 70 724
= 47462 127
imp 11460 14974
imp 12154 47464
imp 13156 119
imp 1391 47466
all 47467
spec 1601 506 5746
spec 47468 142 47469
spec 47465 1 47470
mp 11449 47471 5746
= 282 12842
imp 47473 89
all 47474
imp 47475 89
+ 12847 142
= 17 47477
imp 47478 89
all 47479
imp 47480 89
imp 47481 89
imp 47476 47482
imp 47483 89
imp 47484 89
imp 12841 47485
imp 47486 89
imp 47487 89
imp 415 47488
imp 47489 89
imp 47490 89
all 47491
imp 47492 89
imp 47493 89
all 47494
imp 47495 89
= 1316 4559
= 15915 30236
= 142 558
imp 47498 47499
spec 35806 506 35807
spec 47500 724 47501
= 25667 1
= 1 25428
refl 4559
law 47505
subst 47504 4559 671 5746 47506
subst 47503 671 4559 47507 5746
mp 47497 47502 47508
subst 47496 127 506 47509 5746
mp 15700 47472 47510
subst 4212 142 1 47511 11467
subst 47463 1 142 47512 5746
subst 47426 5 283 47461 47513
subst 47363 17 420 47424 47514
intro 47515
mp 1393 5746 5746
intro 47517
intro 47518
mp 1395 5746 47519
intro 47520
dne 47521
mp 1393 47516 47522
intro 47523
mp 793 5746 5746
intro 47525
intro 47526
mp 1395 5746 47527
intro 47528
dne 47529
mp 793 47524 47530
intro 47531
mp 1396 5746 5746
intro 47533
intro 47534
mp 1398 5746 47535
intro 47536
dne 47537
mp 1396 47532 47538
intro 47539
mp 1391 5746 5746
intro 47541
intro 47542
mp 1398 5746 47543
intro 47544
dne 47545
mp 1391 47540 47546
intro 47547
mp 1399 5746 5746
intro 47549
intro 47550
mp 1401 5746 47551
intro 47552
dne 47553
mp 1399 47548 47554
intro 47555
mp 1354 5746 5746
intro 47557
intro 47558
mp 1401 5746 47559
intro 47560
dne 47561
mp 1354 47556 47562
intro 47563
mp 1402 5746 5746
intro 47565
intro 47566
mp 1404 5746 47567
intro 47568
dne 47569
mp 1402 47564 47570
intro 47571
mp 1317 5746 5746
intro 47573
intro 47574
mp 1404 5746 47575
intro 47576
dne 47577
mp 1317 47572 47578
intro 47579
mp 1405 47580 5746
mp 47361 5746 47581
intro 47582
gen 47583
mp 1407 5746 47584
intro 47585
dne 47586
mp 47359 5746 47587
intro 47588
gen 47589
mp 1410 5746 47590
intro 47591
dne 47592
mp 47357 5746 47593
intro 47594
gen 47595
mp 1413 5746 47596
intro 47597
dne 47598
mp 47356 5746 47599
intro 47600
gen 47601
mp 1416 47355 47602
intro 47603
dne 47604
intro 47605
intro 47606
intro 47607
intro 47608
intro 47609
gen 47610
gen 47611
gen 47612
gen 47613
gen 47614
gen 47615
gen 47616
mp 1614 47345 47617
intro 47618
imp 44406 39988
imp 47620 89
imp 47621 89
imp 415 47622
imp 47623 89
imp 47624 89
all 47625
imp 47626 89
imp 47627 89
all 47628
imp 47629 89
imp 44417 119
imp 47630 47631
all 47632
all 47633
imp 1601 47634
all 47635
all 28500
ind 1601
spec 1536 5 5746
mp 1489 47639 5746
subst 3115 51 1 44398 47640
intro 47641
intro 47642
gen 47643
gen 47644
mp 47637 47638 47645
= 17 309
imp 47647 89
imp 793 47648
imp 47649 89
imp 47650 89
all 47651
= 5 292
imp 47653 89
imp 4122 47654
imp 47655 89
imp 47656 89
all 47657
imp 47658 89
imp 21399 47659
spec 1572 17 5746
spec 47660 5 47661
mp 47630 47662 5746
= 17 292
imp 47664 89
imp 4122 47665
imp 47666 89
imp 47667 89
all 47668
imp 21388 19044
imp 47670 89
imp 47671 89
imp 415 47672
imp 47673 89
imp 47674 89
all 47675
imp 47676 89
imp 47677 89
all 47678
imp 47679 89
imp 19085 691
all 47681
all 47682
imp 47683 19128
imp 47684 89
imp 47685 89
imp 415 47686
imp 47687 89
imp 47688 89
all 47689
imp 47690 89
imp 47691 89
all 47692
imp 47693 89
= 5 44563
imp 47695 89
imp 4211 47696
imp 47697 89
imp 47698 89
all 47699
imp 47700 89
imp 47694 47701
spec 1572 127 5746
spec 47702 5 47703
mp 47680 47704 5746
= 45023 1
mp 47664 5746 5746
intro 47707
intro 47708
mp 47666 5746 47709
intro 47710
dne 47711
subst 2889 17 292 47712 8418
= 45023 44563
imp 4211 3115
imp 723 47715
imp 5299 119
imp 1980 47717
all 47718
spec 47719 5 5746
spec 47716 1 47720
= 127 289
imp 47722 89
imp 759 47723
mp 759 5746 5746
intro 47725
intro 47726
mp 47724 5746 47727
intro 47728
dne 47729
mp 759 47721 47730
mp 47666 5746 27998
intro 47732
dne 47733
mp 4122 47731 47734
refl 289
law 47736
subst 47714 5 1 47735 47737
subst 47706 292 17 47713 47738
mp 47722 5746 5746
intro 47740
intro 47741
mp 47724 5746 47742
intro 47743
dne 47744
subst 10575 289 17 47739 47745
mp 26277 5746 47746
intro 47747
gen 47748
mp 47669 47705 47749
intro 47750
dne 47751
mp 37 5746 47752
intro 47753
gen 47754
mp 47652 47663 47755
intro 47756
dne 47757
intro 47758
intro 47759
gen 47760
gen 47761
intro 47762
gen 47763
mp 47636 47646 47764
mp 1602 47619 47765
intro 47766
imp 47652 89
= 127 292
imp 47769 89
imp 4122 47770
imp 47771 89
imp 47772 89
all 47773
imp 47774 89
s 45023
= 7 47776
imp 47777 89
all 47778
imp 47779 89
* 1 47776
+ 47781 5
= 127 47782
imp 47783 89
all 47784
imp 47785 89
imp 47786 89
imp 47780 47787
imp 47788 89
imp 47789 89
all 47790
imp 41217 89
all 47792
imp 47793 89
all 47794
spec 499 5 5746
spec 47795 1 47796
spec 497 127 47797
= 142 44563
imp 47799 89
imp 4211 47800
imp 47801 89
imp 47802 89
all 47803
imp 47804 89
spec 47803 1 5746
= 142 408
imp 47807 89
all 47808
imp 47809 89
imp 47810 89
imp 406 47811
imp 47812 89
= 420 343
imp 47814 89
all 47815
imp 47816 89
imp 47817 89
imp 341 47818
imp 47819 89
= 420 683
imp 47821 89
all 47822
imp 47823 89
imp 47824 89
imp 682 47825
imp 47826 89
imp 47820 47827
imp 763 47828
all 47829
all 47830
= 184 768
imp 47832 89
all 47833
imp 47834 89
+ 773 17
= 142 47836
imp 47837 89
all 47838
imp 47839 89
imp 47840 89
imp 47835 47841
imp 47842 89
imp 47843 89
imp 47831 47844
imp 47845 89
imp 47846 89
imp 47813 47847
imp 47848 89
imp 47849 89
all 47850
imp 47851 89
spec 4120 17 5746
= 400 40566
imp 47854 89
all 47855
imp 47856 89
+ 41283 51
= 127 47858
imp 47859 89
all 47860
imp 47861 89
imp 47862 89
imp 47857 47863
imp 47864 89
* 424 142
s 47866
= 678 47867
imp 47868 89
all 47869
imp 47870 89
* 1 47867
+ 47872 676
= 283 47873
imp 47874 89
all 47875
imp 47876 89
imp 47877 89
imp 47871 47878
imp 47879 89
imp 1178 47880
imp 557 47881
all 47882
all 47883
imp 47884 47790
imp 47885 89
imp 47886 89
imp 47865 47887
imp 47888 89
spec 47850 5 5746
mp 47865 5746 5746
= 7 927
imp 47892 89
all 47893
imp 47894 89
* 1 927
+ 47896 5
= 420 47897
imp 47898 89
all 47899
imp 47900 89
imp 47901 89
imp 47895 47902
imp 47903 89
* 17571 283
s 47905
= 17566 47906
imp 47907 89
all 47908
imp 47909 89
* 1 47906
+ 47911 3658
= 420 47912
imp 47913 89
all 47914
imp 47915 89
imp 47916 89
imp 47910 47917
imp 47918 89
imp 47904 47919
imp 42954 47920
* 424 420
s 47922
= 678 47923
imp 47924 89
all 47925
imp 47926 89
* 1 47923
+ 47928 676
= 506 47929
imp 47930 89
all 47931
imp 47932 89
imp 47933 89
imp 47927 47934
imp 47935 89
imp 1054 47936
imp 19085 47937
all 47938
spec 47939 5 5746
spec 47921 1 47940
= 3326 732
imp 47942 89
all 47943
imp 47944 89
imp 25496 19612
imp 23134 47946
spec 42238 420 42239
spec 47947 501 47948
mp 557 47949 5746
spec 117 420 5746
mp 47945 47950 47951
mp 5115 47941 47952
mp 1178 47953 5746
intro 47954
intro 47955
gen 47956
gen 47957
mp 47884 5746 47958
mp 47789 47959 5746
intro 47960
mp 47886 47891 47961
intro 47962
mp 47889 47890 47963
intro 47964
mp 47852 47853 47965
intro 47966
mp 4122 5746 47967
+ 579 1
* 1803 17
s 47970
= 47969 47971
imp 47972 89
all 47973
imp 47974 89
* 1 47971
+ 47976 578
= 127 47977
imp 47978 89
all 47979
imp 47980 89
imp 47981 89
imp 47975 47982
imp 47983 89
= 282 47971
imp 47985 89
all 47986
imp 47987 89
+ 47976 142
= 127 47989
imp 47990 89
all 47991
imp 47992 89
imp 47993 89
imp 47988 47994
imp 47995 89
* 9818 127
s 47997
= 695 47998
imp 47999 89
all 48000
imp 48001 89
* 1 47998
+ 48003 283
= 142 48004
imp 48005 89
all 48006
imp 48007 89
imp 48008 89
imp 48002 48009
imp 48010 89
= 7 47998
imp 48012 89
all 48013
imp 48014 89
+ 48003 5
= 142 48016
imp 48017 89
all 48018
imp 48019 89
imp 48020 89
imp 48015 48021
imp 48022 89
imp 48023 10575
imp 48011 48024
* 9910 142
s 48026
= 184 48027
imp 48028 89
all 48029
imp 48030 89
* 1 48027
+ 48032 17
= 283 48033
imp 48034 89
all 48035
imp 48036 89
imp 48037 89
imp 48031 48038
imp 48039 89
= 7 48027
imp 48041 89
all 48042
imp 48043 89
+ 48032 5
= 283 48045
imp 48046 89
all 48047
imp 48048 89
imp 48049 89
imp 48044 48050
imp 48051 89
imp 48052 119
imp 48040 48053
all 48054
= 184 927
imp 48056 89
all 48057
imp 48058 89
+ 47896 17
= 420 48060
imp 48061 89
all 48062
imp 48063 89
imp 48064 89
imp 48059 48065
imp 48066 89
imp 47904 119
imp 48067 48068
all 48069
all 48070
= 506 372
imp 48072 89
all 48073
imp 48074 89
imp 48075 89
imp 370 48076
imp 48077 89
= 506 384
imp 48079 89
all 48080
imp 48081 89
imp 48082 89
imp 383 48083
imp 48084 89
imp 48085 119
imp 48078 48086
all 48087
all 48088
all 48089
spec 397 17 5746
spec 48090 5 48091
spec 48071 281 48092
spec 48055 127 48093
spec 48025 292 48094
mp 47996 48095 5746
s 45026
= 7 48097
imp 48098 89
all 48099
imp 48100 89
* 1 48097
+ 48102 5
= 142 48103
imp 48104 89
all 48105
imp 48106 89
imp 48107 89
imp 48101 48108
imp 48109 89
+ 768 1
= 48111 47998
imp 48112 89
all 48113
imp 48114 89
+ 48003 767
= 142 48116
imp 48117 89
all 48118
imp 48119 89
imp 48120 89
imp 48115 48121
imp 48122 89
imp 48110 48123
imp 26387 48124
imp 5115 47881
all 48126
spec 48127 142 5746
spec 48125 1 48128
mp 26383 48129 26400
mp 47789 48130 5746
mp 47984 48096 48131
mp 47769 47968 48132
intro 48133
mp 47772 47806 48134
intro 48135
mp 47805 5746 48136
intro 48137
gen 48138
mp 47791 47798 48139
intro 48140
dne 48141
intro 48142
mp 541 5746 5746
intro 48144
intro 48145
mp 1538 5746 48146
intro 48147
dne 48148
mp 541 48143 48149
intro 48150
mp 1205 5746 5746
intro 48152
intro 48153
mp 1538 5746 48154
intro 48155
dne 48156
mp 1205 48151 48157
intro 48158
mp 1539 5746 5746
intro 48160
intro 48161
mp 1541 5746 48162
intro 48163
dne 48164
mp 1539 48159 48165
intro 48166
mp 1541 5746 41883
intro 48168
dne 48169
mp 415 48167 48170
intro 48171
mp 1542 48172 5746
mp 47775 5746 48173
intro 48174
gen 48175
mp 1544 5746 48176
intro 48177
dne 48178
mp 47768 5746 48179
intro 48180
gen 48181
mp 1547 5746 48182
intro 48183
dne 48184
intro 48185
gen 48186
gen 48187
mp 1573 47767 48188
intro 48189
= 5 51
= 282 40566
imp 48192 89
all 48193
imp 48194 89
+ 41283 142
= 127 48196
imp 48197 89
all 48198
imp 48199 89
imp 48200 89
imp 48195 48201
imp 48202 89
imp 41291 14893
imp 48203 48204
= 184 40615
imp 48206 89
all 48207
imp 48208 89
+ 41251 17
= 142 48210
imp 48211 89
all 48212
imp 48213 89
imp 48214 89
imp 48209 48215
imp 48216 89
= 7 40615
imp 48218 89
all 48219
imp 48220 89
+ 41251 5
= 142 48222
imp 48223 89
all 48224
imp 48225 89
imp 48226 89
imp 48221 48227
imp 48228 89
imp 48229 119
imp 48217 48230
all 48231
= 420 372
imp 48233 89
all 48234
imp 48235 89
imp 48236 89
imp 370 48237
imp 48238 89
= 420 384
imp 48240 89
all 48241
imp 48242 89
imp 48243 89
imp 383 48244
imp 48245 89
imp 48246 119
imp 48239 48247
all 48248
all 48249
all 48250
spec 397 5 5746
spec 48251 1 48252
spec 395 0 48253
spec 48232 17 48254
spec 48205 51 48255
mp 456 48256 5746
mp 415 48257 5746
intro 48258
mp 456 5746 5746
intro 48260
intro 48261
mp 1525 5746 48262
intro 48263
dne 48264
mp 456 48259 48265
intro 48266
mp 829 5746 5746
intro 48268
intro 48269
mp 1525 5746 48270
intro 48271
dne 48272
mp 829 48267 48273
intro 48274
mp 1526 5746 5746
intro 48276
intro 48277
mp 1528 5746 48278
intro 48279
dne 48280
mp 1526 48275 48281
intro 48282
mp 1528 5746 41883
intro 48284
dne 48285
mp 415 48283 48286
intro 48287
mp 1529 48288 5746
mp 29759 5746 48289
intro 48290
gen 48291
mp 1531 5746 48292
intro 48293
dne 48294
mp 48191 5746 48295
intro 48296
gen 48297
mp 1534 5746 48298
intro 48299
dne 48300
intro 48301
gen 48302
mp 1537 48190 48303
intro 48304
mp 201 5746 19912
intro 48306
dne 48307
intro 48308
gen 48309
gen 48310
mp 1524 48305 48311
intro 48312
imp 419 1438
= 1440 283
imp 723 1498
imp 48316 89
imp 48317 89
imp 48315 48318
imp 48319 89
imp 48320 89
all 48321
imp 48322 89
imp 48323 89
all 48324
imp 48325 89
imp 48326 89
all 48327
imp 48328 89
imp 48329 89
all 48330
imp 48331 89
imp 42229 48332
imp 48333 89
imp 48314 48334
imp 48335 89
* 55 51
= 48337 1
= 10503 5
+ 0 17
= 48340 17
= 48337 5
imp 42233 1438
= 1440 420
imp 1277 1498
imp 48345 89
imp 48346 89
imp 48344 48347
imp 48348 89
imp 48349 89
all 48350
imp 48351 89
imp 48352 89
all 48353
imp 48354 89
imp 48355 89
all 48356
imp 48357 89
imp 48358 89
all 48359
imp 48360 89
imp 34980 48361
imp 48362 89
imp 48343 48363
imp 48364 89
imp 48342 48365
imp 1562 48366
imp 841 48367
imp 1597 48368
imp 48341 48369
= 1440 127
= 282 0
imp 48372 89
all 48373
imp 48374 89
imp 48375 1438
= 1440 506
imp 1956 1498
imp 48378 89
imp 48379 89
imp 48377 48380
imp 48381 89
imp 48382 89
all 48383
imp 48384 89
imp 48385 89
all 48386
imp 48387 89
imp 48388 89
all 48389
imp 48390 89
imp 48391 89
all 48392
imp 48393 89
imp 15015 48394
imp 48395 89
imp 48376 48396
imp 48397 89
imp 1491 48398
imp 793 48399
imp 1489 48400
imp 43917 48401
imp 48371 48402
all 48403
= 37204 142
= 695 0
imp 48406 89
all 48407
imp 48408 89
imp 48409 1438
= 1440 558
imp 1663 1498
imp 48412 89
imp 48413 89
imp 48411 48414
imp 48415 89
imp 48416 89
all 48417
imp 48418 89
imp 48419 89
all 48420
imp 48421 89
imp 48422 89
all 48423
imp 48424 89
imp 48425 89
all 48426
imp 48427 89
imp 15228 48428
imp 48429 89
imp 48410 48430
imp 48431 89
imp 1491 48432
imp 4122 48433
imp 1489 48434
imp 1465 48435
imp 48405 48436
all 48437
all 48438
= 5575 0
imp 48440 89
all 48441
imp 48442 89
imp 48443 1438
= 1440 724
imp 6001 1498
imp 48446 89
imp 48447 89
imp 48445 48448
imp 48449 89
imp 48450 89
all 48451
imp 48452 89
imp 48453 89
all 48454
imp 48455 89
imp 48456 89
all 48457
imp 48458 89
imp 48459 89
all 48460
imp 48461 89
imp 25537 48462
imp 48463 89
imp 48444 48464
imp 48465 89
imp 1491 48466
imp 793 48467
imp 1489 48468
imp 723 48469
imp 48315 48470
all 48471
all 48472
all 48473
= 1304 0
imp 48475 89
all 48476
imp 48477 89
imp 48478 1309
= 1440 671
imp 1489 1397
imp 48481 89
imp 48482 89
imp 1354 48483
imp 48484 89
imp 48485 89
imp 48480 48486
imp 48487 89
imp 48488 89
all 48489
imp 48490 89
imp 48491 89
all 48492
imp 48493 89
imp 48494 89
all 48495
imp 48496 89
imp 48497 89
all 48498
imp 48499 89
imp 33663 48500
imp 48501 89
imp 48479 48502
imp 48503 89
imp 1303 48504
imp 793 48505
imp 1489 48506
imp 1277 48507
imp 48344 48508
all 48509
all 48510
all 48511
all 48512
spec 44096 0 44097
spec 48513 51 48514
spec 48474 5 48515
spec 48439 1 48516
spec 48404 51 48517
spec 48370 1 48518
spec 3 5 5746
mp 48339 48519 48520
mp 1202 48521 5746
mp 841 48522 5746
mp 1202 48523 5746
* 401 51
= 48525 1
= 48525 52
refl 48337
law 48528
subst 48527 55 1 24712 48529
subst 48526 52 1 29753 48530
mp 48338 48524 48531
mp 48336 5746 48532
intro 48533
gen 48534
mp 1237 43869 48535
intro 48536
dne 48537
gen 48538
mp 1520 48313 48539
intro 48540
spec 196 420 5746
= 5942 5
imp 48543 89
all 48544
imp 48545 89
imp 6868 48546
imp 7888 48547
= 5250 17
imp 48549 89
all 48550
imp 48551 89
= 5250 5
imp 48553 89
all 48554
imp 48555 89
imp 123 48556
imp 48552 48557
all 48558
spec 140 501 5746
spec 48559 283 48560
spec 48548 420 48561
mp 1308 48562 5746
mp 1315 48563 47354
mp 44023 48542 48564
intro 48565
dne 48566
intro 48567
mp 1310 5746 48568
imp 5299 3841
imp 48570 89
imp 48571 89
imp 3838 48572
imp 48573 89
imp 48574 89
imp 6001 48575
imp 48576 89
imp 48577 89
imp 32321 48578
imp 48579 89
imp 48580 89
all 48581
imp 48582 89
imp 48583 89
all 48584
imp 48585 89
imp 48586 89
all 48587
imp 48588 89
spec 1415 127 5746
imp 32314 89
imp 4211 48591
imp 48592 89
imp 48593 89
imp 1698 48594
imp 48595 89
imp 48596 89
imp 32313 48597
imp 48598 89
imp 48599 89
imp 32289 48600
imp 48601 89
imp 48602 89
all 48603
imp 48604 89
imp 48605 89
all 48606
imp 48607 89
spec 48587 17 5746
imp 32283 89
imp 4122 48610
imp 48611 89
imp 48612 89
imp 1277 48613
imp 48614 89
imp 48615 89
imp 32281 48616
imp 48617 89
imp 48618 89
imp 32257 48619
imp 48620 89
imp 48621 89
all 48622
imp 48623 89
spec 48606 5 5746
spec 48622 1 5746
mp 1241 5746 5746
mp 1277 5746 5746
mp 1301 5746 5746
mp 1303 47525 5746
intro 48630
mp 1777 48629 48631
intro 48632
mp 1894 48628 48633
intro 48634
mp 1897 48627 48635
intro 48636
mp 1900 48626 48637
intro 48638
mp 48624 48625 48639
intro 48640
mp 48608 48609 48641
intro 48642
mp 48589 48590 48643
intro 48644
intro 48645
mp 1418 48569 48646
intro 48647
intro 48648
intro 48649
intro 48650
intro 48651
intro 48652
gen 48653
gen 48654
gen 48655
gen 48656
gen 48657
gen 48658
gen 48659
mp 1433 48541 48660
intro 48661
imp 1548 89
all 48663
imp 48664 89
imp 1238 48665
all 48666
imp 1535 89
all 48668
imp 48669 89
ind 1238
spec 48668 51 5746
mp 841 48672 5746
intro 48673
mp 48670 48671 48674
imp 44417 89
all 48676
imp 48677 89
spec 48676 58 5746
s 9806
+ 48680 1
= 48681 5120
imp 48682 89
all 48683
imp 48684 89
+ 5125 9806
= 17 48686
imp 48687 89
all 48688
imp 48689 89
imp 48690 89
imp 48685 48691
imp 48692 89
imp 48693 89
imp 44406 48694
imp 48695 89
imp 48696 89
imp 415 48697
imp 48698 89
imp 48699 89
all 48700
imp 48701 89
imp 48702 89
all 48703
imp 48704 89
imp 1562 48705
spec 1234 5 5746
spec 48706 1 48707
mp 1202 48708 5746
mp 1232 48679 48709
intro 48710
mp 48678 5746 48711
intro 48712
gen 48713
mp 1237 5746 48714
intro 48715
dne 48716
intro 48717
gen 48718
mp 48667 48675 48719
mp 1239 48662 48720
intro 48721
* 284 142
s 48723
+ 48724 1
= 48725 5120
imp 48726 89
all 48727
imp 48728 89
+ 5125 48723
= 17 48730
imp 48731 89
all 48732
imp 48733 89
imp 48734 89
imp 48729 48735
imp 48736 89
imp 48737 89
imp 44406 48738
imp 48739 89
imp 48740 89
imp 415 48741
imp 48742 89
imp 48743 89
all 48744
imp 48745 89
imp 48746 89
all 48747
imp 48748 89
* 501 283
s 48750
+ 48751 1
= 48752 19030
imp 48753 89
all 48754
imp 48755 89
+ 19035 48750
= 17 48757
imp 48758 89
all 48759
imp 48760 89
imp 48761 89
imp 48756 48762
imp 48763 89
imp 48764 89
imp 21388 48765
imp 48766 89
imp 48767 89
imp 415 48768
imp 48769 89
imp 48770 89
all 48771
imp 48772 89
imp 48773 89
all 48774
imp 48775 89
imp 48764 41102
imp 48777 89
imp 48778 89
all 48779
imp 48780 89
imp 48781 89
all 48782
* 304 17
spec 41122 48784 41147
* 732 420
s 48786
+ 48787 1
= 48788 19090
imp 48789 89
all 48790
imp 48791 89
+ 19095 48786
= 17 48793
imp 48794 89
all 48795
imp 48796 89
imp 48797 89
imp 48792 48798
imp 48799 89
imp 48800 89
imp 47683 48801
imp 48802 89
imp 48803 89
imp 415 48804
imp 48805 89
imp 48806 89
all 48807
imp 48808 89
imp 48809 89
all 48810
imp 48811 89
* 696 506
s 48813
+ 48814 1
= 48815 4275
imp 48816 89
all 48817
imp 48818 89
+ 4280 48813
= 17 48820
imp 48821 89
all 48822
imp 48823 89
imp 48824 89
imp 48819 48825
imp 48826 89
imp 48827 89
imp 4272 48828
imp 48829 89
imp 48830 89
imp 415 48831
imp 48832 89
imp 48833 89
all 48834
imp 48835 89
imp 48836 89
all 48837
imp 48838 89
= 283 683
imp 48840 89
all 48841
imp 48842 89
imp 48843 89
imp 682 48844
imp 48845 89
imp 41217 48846
imp 19085 48847
all 48848
all 48849
= 127 48793
imp 48851 89
all 48852
imp 48853 89
imp 48854 89
imp 48792 48855
imp 48856 89
imp 48857 89
imp 48850 48858
imp 48859 89
imp 48860 89
imp 41210 48861
imp 48862 89
imp 48863 89
all 48864
imp 48865 89
spec 48837 5 5746
spec 48864 1 5746
= 678 41303
imp 48869 89
all 48870
imp 48871 89
+ 41308 676
= 420 48873
imp 48874 89
all 48875
imp 48876 89
imp 48877 89
imp 48872 48878
imp 48879 89
spec 41356 58 41360
mp 41320 48881 41369
= 17566 41326
imp 48883 89
all 48884
imp 48885 89
+ 41331 3658
= 506 48887
imp 48888 89
all 48889
imp 48890 89
imp 48891 89
imp 48886 48892
imp 48893 89
imp 41385 48894
imp 35531 48895
= 678 41401
imp 48897 89
all 48898
imp 48899 89
+ 41406 676
= 558 48901
imp 48902 89
all 48903
imp 48904 89
imp 48905 89
imp 48900 48906
imp 48907 89
imp 1131 48908
imp 675 48909
all 48910
spec 48911 5 5746
spec 48896 1 48912
mp 763 48913 5746
mp 41097 48914 41575
mp 48880 48882 48915
intro 48916
mp 763 48917 41586
mp 690 5746 48918
intro 48919
* 6 17
s 48921
+ 48922 1
= 48923 41594
imp 48924 89
all 48925
imp 48926 89
+ 41599 48921
= 283 48928
imp 48929 89
all 48930
imp 48931 89
imp 48932 89
imp 48927 48933
imp 48934 89
+ 1252 1
= 48936 41610
imp 48937 89
all 48938
imp 48939 89
+ 41615 1251
= 283 48941
imp 48942 89
all 48943
imp 48944 89
imp 48945 89
imp 48940 48946
imp 48947 89
subst 48948 420 1 41805 5746
subst 48935 506 5 41608 48949
mp 690 5746 48950
intro 48951
mp 41301 48920 48952
intro 48953
dne 48954
intro 48955
intro 48956
gen 48957
gen 48958
mp 21388 5746 48959
mp 48764 48960 5746
intro 48961
mp 48767 41299 48962
intro 48963
mp 48770 48868 48964
intro 48965
mp 48866 48867 48966
intro 48967
intro 48968
mp 48777 5746 41829
intro 48970
dne 48971
mp 41101 48969 48972
intro 48973
mp 48764 5746 5746
intro 48975
intro 48976
mp 48777 5746 48977
intro 48978
dne 48979
mp 48764 48974 48980
intro 48981
mp 48778 48982 5746
mp 48839 5746 48983
intro 48984
gen 48985
mp 48780 5746 48986
intro 48987
dne 48988
mp 48812 5746 48989
intro 48990
gen 48991
mp 48783 48785 48992
intro 48993
dne 48994
intro 48995
mp 1192 5746 41859
intro 48997
dne 48998
mp 649 48996 48999
intro 49000
mp 1191 5746 5746
intro 49002
intro 49003
mp 1192 5746 49004
intro 49005
dne 49006
mp 1191 49001 49007
intro 49008
mp 1193 5746 5746
intro 49010
intro 49011
mp 1195 5746 49012
intro 49013
dne 49014
mp 1193 49009 49015
intro 49016
mp 1195 5746 41883
intro 49018
dne 49019
mp 415 49017 49020
intro 49021
mp 1196 49022 5746
mp 48776 5746 49023
intro 49024
gen 49025
mp 1198 5746 49026
intro 49027
dne 49028
mp 48749 5746 49029
intro 49030
gen 49031
mp 1201 5746 49032
intro 49033
dne 49034
intro 49035
gen 49036
gen 49037
mp 1235 48722 49038
intro 49039
s 24049
= 7 49041
imp 49042 89
all 49043
imp 49044 89
* 1 49041
+ 49046 5
= 558 49047
imp 49048 89
all 49049
imp 49050 89
imp 49051 89
imp 49045 49052
imp 49053 89
imp 49054 89
all 49055
imp 1163 89
all 49057
imp 49058 89
= 671 343
imp 49060 89
all 49061
imp 49062 89
imp 49063 89
imp 341 49064
imp 49065 89
imp 49066 89
all 49067
imp 49068 89
all 49069
spec 499 420 5746
spec 49070 283 49071
spec 49059 5 49072
= 184 49041
imp 49074 89
all 49075
imp 49076 89
+ 49046 17
= 558 49078
imp 49079 89
all 49080
imp 49081 89
imp 49082 89
imp 49077 49083
imp 49084 89
* 281 558
s 49086
= 7 49087
imp 49088 89
all 49089
imp 49090 89
* 1 49087
+ 49092 5
= 724 49093
imp 49094 89
all 49095
imp 49096 89
imp 49097 89
imp 49091 49098
imp 49099 89
* 281 420
s 49101
= 184 49102
imp 49103 89
all 49104
imp 49105 89
* 1 49102
+ 49107 17
= 506 49108
imp 49109 89
all 49110
imp 49111 89
imp 49112 89
imp 49106 49113
imp 49114 89
= 7 49102
imp 49116 89
all 49117
imp 49118 89
+ 49107 5
= 506 49120
imp 49121 89
all 49122
imp 49123 89
imp 49124 89
imp 49119 49125
imp 49126 89
imp 49127 119
imp 49115 49128
* 284 506
s 49130
= 184 49131
imp 49132 89
all 49133
imp 49134 89
* 1 49131
+ 49136 17
= 558 49137
imp 49138 89
all 49139
imp 49140 89
imp 49141 89
imp 49135 49142
imp 49143 89
= 7 49131
imp 49145 89
all 49146
imp 49147 89
+ 49136 5
= 558 49149
imp 49150 89
all 49151
imp 49152 89
imp 49153 89
imp 49148 49154
imp 49155 89
imp 49156 119
imp 49144 49157
all 49158
* 304 558
s 49160
= 184 49161
imp 49162 89
all 49163
imp 49164 89
* 1 49161
+ 49166 17
= 724 49167
imp 49168 89
all 49169
imp 49170 89
imp 49171 89
imp 49165 49172
imp 49173 89
= 7 49161
imp 49175 89
all 49176
imp 49177 89
+ 49166 5
= 724 49179
imp 49180 89
all 49181
imp 49182 89
imp 49183 89
imp 49178 49184
imp 49185 89
imp 49186 119
imp 49174 49187
all 49188
all 49189
= 671 372
imp 49191 89
all 49192
imp 49193 89
imp 49194 89
imp 370 49195
imp 49196 89
= 671 384
imp 49198 89
all 49199
imp 49200 89
imp 49201 89
imp 383 49202
imp 49203 89
imp 49204 119
imp 49197 49205
all 49206
all 49207
all 49208
spec 397 283 5746
spec 49209 142 49210
spec 49190 17 49211
spec 49159 1 49212
spec 49129 5 49213
imp 49100 49127
imp 1737 49215
imp 632 41443
all 49217
spec 49218 17 5746
spec 49216 1 49219
mp 2071 49220 5746
mp 49054 49221 5746
mp 47904 49214 49222
mp 48067 49223 5746
subst 49100 1 5 49224 5746
mp 49085 5746 49225
intro 49226
gen 49227
mp 49056 49073 49228
intro 49229
dne 49230
intro 49231
intro 49232
intro 49233
gen 49234
gen 49235
gen 49236
gen 49237
gen 49238
gen 49239
gen 49240
mp 1188 49040 49241
intro 49242
imp 911 872
imp 271 49244
all 49245
= 5735 5
imp 49247 89
all 49248
imp 49249 89
imp 49250 89
imp 49246 49251
imp 49252 89
imp 49253 89
imp 271 49254
imp 49255 89
imp 49256 89
all 49257
+ 1931 1
= 49259 5
imp 49260 89
all 49261
imp 49262 89
imp 49263 89
imp 875 49264
imp 49265 89
imp 49266 89
imp 271 49267
imp 49268 89
imp 49269 89
all 49270
imp 49271 89
spec 885 128 5746
spec 49272 5 49273
imp 1163 350
imp 557 49275
all 49276
all 49277
imp 49278 89
imp 1585 49279
imp 49280 89
imp 49281 89
all 49282
imp 49283 89
imp 49284 89
all 49285
imp 49286 89
imp 1131 1102
imp 632 49288
all 49289
all 49290
imp 49291 89
all 49292
imp 29940 872
imp 271 49294
all 49295
imp 1163 1102
imp 557 49297
all 49298
all 49299
imp 49300 89
all 49301
imp 49302 89
imp 8367 49303
imp 49296 49304
imp 271 49305
imp 41442 1102
imp 1039 49307
all 49308
all 49309
imp 49310 89
all 49311
imp 49312 89
imp 6868 49313
imp 875 49314
imp 271 49315
all 49316
= 1242 1047
imp 49318 89
all 49319
imp 49320 89
imp 49321 89
imp 1045 49322
imp 49323 89
imp 49324 1102
imp 1039 49325
all 49326
all 49327
imp 49328 89
all 49329
imp 49330 89
imp 25496 49331
imp 875 49332
imp 271 49333
all 49334
all 49335
spec 1115 142 5746
spec 49336 127 49337
spec 49317 17 49338
spec 49306 1 49339
mp 271 49340 5746
mp 49246 49341 5746
= 2638 5727
imp 49343 89
all 49344
imp 49345 89
= 1311 1931
imp 49347 89
all 49348
imp 49349 89
imp 49263 8367
imp 49350 49351
spec 14944 5732 14945
spec 49352 1 49353
= 5732 5732
spec 49344 5 5746
refl 5732
law 49357
mp 49355 49356 49358
intro 49359
mp 49346 49354 49360
mp 49250 49361 5746
mp 10545 49342 49362
imp 41442 350
imp 763 49364
all 49365
all 49366
imp 49367 89
imp 4636 49368
imp 49369 89
imp 49370 89
all 49371
imp 49372 89
imp 49373 89
all 49374
imp 49375 89
= 282 48680
imp 49377 89
all 49378
imp 49379 89
* 1 48680
+ 49381 142
= 5 49382
imp 49383 89
all 49384
imp 49385 89
imp 49386 89
imp 49380 49387
imp 49388 89
= 142 41090
imp 49390 89
all 49391
imp 49392 89
imp 49393 89
imp 41088 49394
imp 49395 89
= 127 41090
imp 49397 89
all 49398
imp 49399 89
imp 49400 89
imp 41088 49401
imp 49402 89
imp 49396 49403
imp 557 49404
all 49405
all 49406
imp 49407 89
imp 49389 49408
imp 49409 89
imp 49410 89
all 49411
imp 29940 959
imp 271 49413
all 49414
imp 35697 1025
imp 271 49416
all 49417
s 9807
= 184 49419
imp 49420 89
all 49421
imp 49422 89
* 1 49419
+ 49424 17
= 5 49425
imp 49426 89
all 49427
imp 49428 89
imp 49429 89
imp 49423 49430
imp 49431 89
= 283 1047
imp 49433 89
all 49434
imp 49435 89
imp 49436 89
imp 1045 49437
imp 49438 89
imp 49439 1061
imp 763 49440
all 49441
all 49442
imp 49443 89
imp 49432 49444
imp 49445 89
imp 49446 89
all 49447
imp 49448 89
imp 868 49449
imp 49418 49450
imp 1021 49451
imp 868 915
imp 271 49453
all 49454
= 5 48060
imp 49456 89
all 49457
imp 49458 89
imp 49459 89
imp 48059 49460
imp 49461 89
= 420 1124
imp 49463 89
all 49464
imp 49465 89
imp 49466 89
imp 1122 49467
imp 49468 89
= 127 1124
imp 49470 89
all 49471
imp 49472 89
imp 49473 89
imp 1122 49474
imp 49475 89
imp 49469 49476
imp 1039 49477
all 49478
all 49479
imp 49480 89
imp 49462 49481
imp 49482 89
imp 49483 89
all 49484
imp 49485 89
imp 911 49486
imp 49455 49487
imp 907 49488
all 49489
spec 1077 1 5746
spec 1076 5 49491
spec 49490 127 49492
spec 49452 17 49493
mp 620 49494 5746
mp 49415 49495 5746
= 49259 17
imp 49497 89
all 49498
imp 49499 89
= 128 1931
imp 49501 89
all 49502
imp 49503 89
= 143 31184
imp 49505 89
all 49506
imp 49507 89
+ 31184 1
= 49509 5
imp 49510 89
all 49511
imp 49512 89
imp 49513 1087
imp 49508 49514
spec 29886 5727 29887
spec 49515 5 49516
= 15581 5727
spec 49502 283 5746
spec 10613 283 10614
mp 49518 49519 49520
intro 49521
mp 49504 49517 49522
mp 49500 49523 5746
mp 132 49496 49524
imp 41465 350
imp 728 49526
all 49527
all 49528
imp 49529 89
imp 25034 49530
imp 49531 89
imp 49532 89
all 49533
imp 49534 89
imp 49535 89
all 49536
imp 49537 89
spec 49536 1 5746
imp 1163 49403
imp 557 49540
all 49541
all 49542
imp 49543 89
imp 49389 49544
imp 49545 89
spec 49371 17 5746
mp 49389 5746 5746
= 283 41378
imp 49549 89
all 49550
imp 49551 89
imp 49552 89
imp 41376 49553
imp 49554 89
= 142 41378
imp 49556 89
all 49557
imp 49558 89
imp 49559 89
imp 41376 49560
imp 49561 89
imp 49555 49562
imp 23134 49563
= 283 1124
imp 49565 89
all 49566
imp 49567 89
imp 49568 89
imp 1122 49569
imp 49570 89
imp 49469 49571
imp 728 49572
all 49573
spec 49574 5 5746
spec 49564 1 49575
mp 557 49576 5746
* 304 724
s 49578
= 7 49579
imp 49580 89
all 49581
imp 49582 89
* 1 49579
+ 49584 5
= 671 49585
imp 49586 89
all 49587
imp 49588 89
imp 49589 89
imp 49583 49590
imp 49591 89
imp 49592 49555
imp 23134 49593
imp 41465 49469
imp 728 49595
all 49596
spec 49597 5 5746
spec 49594 1 49598
mp 557 49599 5746
mp 1163 49600 5746
mp 49396 49577 49601
intro 49602
intro 49603
gen 49604
gen 49605
mp 49543 49548 49606
intro 49607
mp 49546 49547 49608
intro 49609
mp 49373 49539 49610
intro 49611
intro 49612
mp 49407 5746 5746
intro 49614
intro 49615
mp 49409 5746 49616
intro 49617
dne 49618
mp 49407 49613 49619
intro 49620
intro 49548
intro 49622
mp 49409 5746 49623
intro 49624
dne 49625
mp 49389 49621 49626
intro 49627
mp 49410 49628 5746
mp 49538 5746 49629
intro 49630
gen 49631
mp 49412 49525 49632
intro 49633
dne 49634
mp 49376 5746 49635
intro 49636
gen 49637
mp 49293 49363 49638
intro 49639
dne 49640
intro 49641
mp 49250 5746 5746
intro 49643
intro 49644
mp 49252 5746 49645
intro 49646
dne 49647
mp 49250 49642 49648
intro 49649
mp 49246 5746 5746
intro 49651
intro 49652
mp 49252 5746 49653
intro 49654
dne 49655
mp 49246 49650 49656
intro 49657
mp 49253 5746 5746
intro 49659
intro 49660
mp 49255 5746 49661
intro 49662
dne 49663
mp 49253 49658 49664
intro 49665
mp 271 5746 5746
intro 49667
intro 49668
mp 49255 5746 49669
intro 49670
dne 49671
mp 271 49666 49672
intro 49673
mp 49256 49674 5746
mp 49287 5746 49675
intro 49676
gen 49677
mp 49258 49274 49678
intro 49679
dne 49680
gen 49681
gen 49682
gen 49683
gen 49684
mp 1148 49243 49685
intro 49686
imp 1131 49403
imp 3157 49688
all 49689
all 49690
imp 49691 89
all 49692
imp 49693 89
imp 868 49694
all 49695
spec 49695 5 5746
mp 34856 49697 34874
intro 49698
= 184 281
imp 49700 89
all 49701
imp 49702 89
imp 49703 49688
all 49704
all 49705
imp 49706 89
all 49707
imp 49708 89
imp 966 49709
imp 49695 49710
all 49711
imp 419 1103
all 49713
all 49714
imp 49715 89
all 49716
imp 49717 89
imp 42229 49718
ind 49695
= 0 343
imp 49721 89
all 49722
imp 49723 89
imp 49724 89
imp 341 49725
imp 49726 89
imp 41097 49727
imp 419 49728
all 49729
all 49730
spec 49716 0 5746
mp 49731 49732 42251
intro 49733
intro 49734
mp 49719 49720 49735
mp 868 5746 5746
= 184 284
imp 49738 89
all 49739
imp 49740 89
imp 1163 1061
imp 49741 49742
all 49743
all 49744
imp 49745 89
all 49746
imp 49747 89
imp 41385 89
all 49749
imp 1131 89
all 49751
imp 49752 89
= 724 343
imp 49754 89
all 49755
imp 49756 89
imp 49757 89
imp 341 49758
imp 49759 89
imp 49760 89
all 49761
imp 49762 89
all 49763
spec 499 283 5746
spec 49764 142 49765
spec 49753 5 49766
imp 41442 49476
imp 505 49768
all 49769
all 49770
imp 49771 89
all 49772
imp 49773 89
* 281 283
s 49775
= 184 49776
imp 49777 89
all 49778
imp 49779 89
* 1 49776
+ 49781 17
= 5 49782
imp 49783 89
all 49784
imp 49785 89
imp 49786 89
imp 49780 49787
imp 49788 89
imp 49571 49476
imp 632 49790
all 49791
all 49792
imp 49793 89
imp 49789 49794
imp 49795 89
imp 49796 89
all 49797
imp 29940 3208
imp 271 49799
all 49800
* 284 420
s 49802
= 184 49803
imp 49804 89
all 49805
imp 49806 89
* 1 49803
+ 49808 17
= 5 49809
imp 49810 89
all 49811
imp 49812 89
imp 49813 89
imp 49807 49814
imp 49815 89
= 420 1156
imp 49817 89
all 49818
imp 49819 89
imp 49820 89
imp 1154 49821
imp 49822 89
= 127 1156
imp 49824 89
all 49825
imp 49826 89
imp 49827 89
imp 1154 49828
imp 49829 89
imp 49823 49830
imp 557 49831
all 49832
all 49833
imp 49834 89
imp 49816 49835
imp 49836 89
imp 49837 89
all 49838
imp 49839 89
imp 29940 49840
imp 49801 49841
imp 11424 49842
imp 868 3596
imp 271 49844
all 49845
= 5 49078
imp 49847 89
all 49848
imp 49849 89
imp 49850 89
imp 49077 49851
imp 49852 89
= 506 41435
imp 49854 89
all 49855
imp 49856 89
imp 49857 89
imp 41433 49858
imp 49859 89
= 127 41435
imp 49861 89
all 49862
imp 49863 89
imp 49864 89
imp 41433 49865
imp 49866 89
imp 49860 49867
imp 1039 49868
all 49869
all 49870
imp 49871 89
imp 49853 49872
imp 49873 89
imp 49874 89
all 49875
imp 49876 89
imp 35697 49877
imp 49846 49878
imp 11866 49879
all 49880
= 558 1047
imp 49882 89
all 49883
imp 49884 89
imp 49885 89
imp 1045 49886
imp 49887 89
imp 49888 1061
imp 1039 49889
all 49890
all 49891
imp 49892 89
imp 1035 49893
imp 49894 89
imp 49895 89
all 49896
imp 49897 89
imp 868 49898
imp 1028 49899
imp 1021 49900
all 49901
all 49902
spec 1077 5 5746
spec 49903 127 49904
spec 49881 17 49905
spec 49843 1 49906
mp 907 49907 5746
imp 7927 3208
imp 271 49909
spec 49910 1 5746
mp 271 49911 5746
imp 10545 123
imp 34954 49913
spec 140 1 5746
spec 139 127 49915
spec 49914 283 49916
mp 911 49917 5746
mp 42696 49918 5746
mp 35697 49912 49919
intro 49920
intro 49921
gen 49922
mp 918 49908 49923
= 3326 142
imp 49925 89
all 49926
imp 49927 89
imp 25496 123
imp 9029 49929
spec 139 420 49915
spec 49930 127 49931
* 281 506
s 49933
= 7 49934
imp 49935 89
all 49936
imp 49937 89
* 1 49934
+ 49939 5
= 558 49940
imp 49941 89
all 49942
imp 49943 89
imp 49944 89
imp 49938 49945
imp 49946 89
imp 6347 89
all 49948
imp 49949 89
imp 49947 49950
imp 6602 89
all 49952
imp 49953 89
imp 1163 49954
all 49955
imp 6833 89
all 49957
imp 49958 89
imp 49066 49959
all 49960
all 49961
spec 1082 420 5746
spec 49962 283 49963
spec 49956 17 49964
spec 49951 1 49965
mp 41385 49966 5746
mp 7927 49932 49967
mp 49928 49968 5746
mp 911 49924 49969
imp 41465 49830
imp 5115 49971
all 49972
all 49973
imp 49974 89
all 49975
imp 49976 89
spec 49975 1 5746
imp 21205 89
= 444 506
imp 49980 89
all 49981
imp 49982 89
= 420 49179
imp 49984 89
all 49985
imp 49986 89
imp 49987 89
imp 49178 49988
imp 49989 89
= 142 49179
imp 49991 89
all 49992
imp 49993 89
imp 49994 89
imp 49178 49995
imp 49996 89
imp 49990 49997
imp 49983 49998
= 283 41435
imp 50000 89
all 50001
imp 50002 89
imp 50003 89
imp 41433 50004
imp 50005 89
imp 49860 50006
imp 763 50007
all 50008
spec 50009 5 5746
spec 49999 1 50010
mp 632 50011 5746
* 304 671
s 50013
= 7 50014
imp 50015 89
all 50016
imp 50017 89
* 1 50014
+ 50019 5
= 1242 50020
imp 50021 89
all 50022
imp 50023 89
imp 50024 89
imp 50018 50025
imp 50026 89
imp 50027 49990
imp 49983 50028
imp 41489 49860
imp 763 50030
all 50031
spec 50032 5 5746
spec 50029 1 50033
mp 632 50034 5746
mp 41442 50035 5746
mp 49571 50012 50036
intro 50037
spec 41580 283 41581
spec 41041 283 41042
mp 505 50040 5746
mp 32061 50039 50041
mp 49979 50042 5746
mp 632 50038 50043
mp 49476 5746 50044
intro 50045
* 6 558
s 50047
= 184 50048
imp 50049 89
all 50050
imp 50051 89
* 1 50048
+ 50053 17
= 142 50054
imp 50055 89
all 50056
imp 50057 89
imp 50058 89
imp 50052 50059
imp 50060 89
subst 262 5 283 5746 7810
* 501 724
s 50063
= 7 50064
imp 50065 89
all 50066
imp 50067 89
* 1 50064
+ 50069 5
= 671 50070
imp 50071 89
all 50072
imp 50073 89
imp 50074 89
imp 50068 50075
imp 50076 89
* 732 558
s 50078
= 7 50079
imp 50080 89
all 50081
imp 50082 89
* 1 50079
+ 50084 5
= 142 50085
imp 50086 89
all 50087
imp 50088 89
imp 50089 89
imp 50083 50090
imp 50091 89
= 282 50064
imp 50093 89
all 50094
imp 50095 89
+ 50069 142
= 671 50097
imp 50098 89
all 50099
imp 50100 89
imp 50101 89
imp 50096 50102
imp 50103 89
* 732 671
s 50105
= 695 50106
imp 50107 89
all 50108
imp 50109 89
* 1 50106
+ 50111 283
= 1242 50112
imp 50113 89
all 50114
imp 50115 89
imp 50116 89
imp 50110 50117
imp 50118 89
= 7 50106
imp 50120 89
all 50121
imp 50122 89
+ 50111 5
= 1242 50124
imp 50125 89
all 50126
imp 50127 89
imp 50128 89
imp 50123 50129
imp 50130 89
imp 50131 10575
imp 50119 50132
* 696 1242
s 50134
= 184 50135
imp 50136 89
all 50137
imp 50138 89
* 1 50135
+ 50140 17
= 1363 50141
imp 50142 89
all 50143
imp 50144 89
imp 50145 89
imp 50139 50146
imp 50147 89
= 7 50135
imp 50149 89
all 50150
imp 50151 89
+ 50140 5
= 1363 50153
imp 50154 89
all 50155
imp 50156 89
imp 50157 89
imp 50152 50158
imp 50159 89
imp 50160 119
imp 50148 50161
all 50162
* 304 1363
s 50164
= 184 50165
imp 50166 89
all 50167
imp 50168 89
* 1 50165
+ 50170 17
= 1326 50171
imp 50172 89
all 50173
imp 50174 89
imp 50175 89
imp 50169 50176
imp 50177 89
= 7 50165
imp 50179 89
all 50180
imp 50181 89
+ 50170 5
= 1326 50183
imp 50184 89
all 50185
imp 50186 89
imp 50187 89
imp 50182 50188
imp 50189 89
imp 50190 119
imp 50178 50191
all 50192
all 50193
= 1355 372
imp 50195 89
all 50196
imp 50197 89
imp 50198 89
imp 370 50199
imp 50200 89
= 1355 384
imp 50202 89
all 50203
imp 50204 89
imp 50205 89
imp 383 50206
imp 50207 89
imp 50208 119
imp 50201 50209
all 50210
all 50211
all 50212
spec 397 724 5746
spec 50213 558 50214
spec 50194 283 50215
spec 50163 127 50216
spec 50133 1 50217
mp 50104 50218 5746
mp 50077 50219 5746
subst 50092 127 1 50220 5746
intro 50221
* 6 671
s 50223
= 184 50224
imp 50225 89
all 50226
imp 50227 89
* 1 50224
+ 50229 17
= 1242 50230
imp 50231 89
all 50232
imp 50233 89
imp 50234 89
imp 50228 50235
imp 50236 89
subst 3597 283 5 50062 11909
subst 50237 5 283 50238 5746
mp 50077 50222 50239
subst 50061 283 5 50062 50240
mp 49476 5746 50241
intro 50242
mp 49979 50046 50243
intro 50244
dne 50245
intro 50246
intro 50247
gen 50248
gen 50249
mp 49771 49978 50250
intro 50251
intro 50252
mp 49793 5746 5746
intro 50254
intro 50255
mp 49795 5746 50256
intro 50257
dne 50258
mp 49793 50253 50259
intro 50260
mp 49789 5746 5746
intro 50262
intro 50263
mp 49795 5746 50264
intro 50265
dne 50266
mp 49789 50261 50267
intro 50268
mp 49796 50269 5746
mp 49977 5746 50270
intro 50271
gen 50272
mp 49798 49970 50273
intro 50274
dne 50275
mp 49774 5746 50276
intro 50277
gen 50278
mp 49750 49767 50279
intro 50280
dne 50281
mp 49748 5746 50282
intro 50283
gen 50284
mp 49693 49737 50285
intro 50286
dne 50287
intro 50288
= 25 183
imp 50290 89
all 50291
imp 50292 89
imp 201 123
imp 50293 50294
spec 139 208 49915
spec 50295 17 50296
spec 117 1 5746
mp 117 50297 50298
mp 966 50299 5746
mp 868 50289 50300
intro 50301
intro 50302
gen 50303
mp 49712 49736 50304
mp 49696 49699 50305
intro 50306
intro 50307
intro 50308
gen 50309
gen 50310
gen 50311
gen 50312
mp 1116 49687 50313
intro 50314
mp 347 5746 5746
intro 50316
intro 50317
mp 349 5746 50318
intro 50319
dne 50320
+ 5 342
= 50322 142
spec 34952 342 5746
* 5 366
+ 17 50325
= 50326 1
subst 4212 142 343 5746 11467
spec 16040 342 16041
subst 50327 343 142 50328 50329
mp 50323 50324 50330
intro 50331
mp 34954 5746 50332
intro 50333
gen 50334
mp 346 50321 50335
intro 50336
dne 50337
intro 50338
gen 50339
gen 50340
gen 50341
gen 50342
mp 1083 50315 50343
intro 50344
s 35761
* 50346 1
* 49776 17
s 50348
= 50347 50349
imp 50350 89
all 50351
imp 50352 89
imp 3068 50353
all 50354
imp 50355 89
all 50356
imp 219 915
imp 271 50358
all 50359
* 6 420
s 50361
* 50362 1
* 41372 17
s 50364
= 50363 50365
imp 50366 89
all 50367
imp 50368 89
imp 966 50369
all 50370
imp 50371 89
all 50372
imp 50373 89
imp 50360 50374
imp 907 50375
spec 983 17 5746
spec 50376 5 50377
mp 1021 50378 5746
mp 1028 50379 5746
= 444 49776
imp 50381 89
all 50382
imp 50383 89
+ 49781 127
= 5 50385
imp 50386 89
all 50387
imp 50388 89
imp 50389 89
imp 50384 50390
imp 50391 89
imp 1131 49476
imp 632 50393
all 50394
all 50395
imp 50396 89
imp 50392 50397
imp 50398 89
imp 50399 89
all 50400
imp 50401 89
* 366 5
s 50403
* 365 283
+ 50405 17
* 50404 50406
+ 283 50407
= 50408 372
imp 50409 89
all 50410
imp 50411 89
imp 50412 89
imp 370 50413
imp 50414 89
* 49803 127
s 50416
* 49802 506
+ 50418 142
* 50417 50419
+ 506 50420
= 50421 1047
imp 50422 89
all 50423
imp 50424 89
imp 50425 89
imp 1045 50426
imp 50427 89
imp 1054 50428
imp 1039 50429
all 50430
all 50431
imp 50432 89
imp 50415 50433
imp 50434 89
s 351
* 336 142
+ 50437 5
* 50436 50438
+ 142 50439
spec 50400 50440 5746
= 25 365
imp 50442 89
all 50443
imp 50444 89
imp 136 41040
spec 190 5 5746
spec 50446 336 50447
= 143 365
imp 50449 89
all 50450
imp 50451 89
imp 10545 136
imp 35693 50453
imp 123 1087
imp 2623 50455
all 50456
spec 140 5 5746
spec 50457 127 50458
spec 50454 336 50459
mp 7321 50460 5746
+ 41264 1
= 50462 365
imp 50463 89
all 50464
imp 50465 89
= 143 41264
imp 50467 89
all 50468
imp 50469 89
* 51 283
= 2638 50471
imp 50472 89
all 50473
imp 50474 89
+ 50471 1
= 50476 5
imp 50477 89
all 50478
imp 50479 89
imp 50480 10545
imp 50475 50481
spec 12905 30401 12906
spec 50482 336 50483
= 127 30401
spec 12910 30401 12911
= 1 41264
spec 56 127 5746
refl 30401
law 50489
subst 50487 30401 127 50488 50490
mp 50485 50486 50491
mp 50470 50484 50492
= 50476 289
imp 50494 89
all 50495
imp 50496 89
imp 10545 50497
imp 35655 50498
+ 28779 1
= 50500 578
imp 50501 89
all 50502
imp 50503 89
imp 123 50504
imp 26458 50505
all 50506
= 50500 163
imp 50508 89
all 50509
imp 50510 89
imp 123 50511
imp 1021 50512
all 50513
all 50514
spec 172 51 5746
spec 50515 183 50516
spec 50507 127 50517
spec 50499 127 50518
mp 35651 50519 44438
mp 15232 50520 15264
mp 50466 50493 50521
mp 50452 50461 50522
mp 50445 50448 50523
mp 370 5746 50524
* 1 50438
+ 50526 142
* 50527 337
+ 50528 5
= 50440 50529
spec 50410 50527 5746
s 998
* 50532 50406
+ 283 50533
* 1 50406
+ 50535 283
* 50536 366
+ 50537 17
= 50534 50538
* 49776 1
s 50540
* 49775 420
+ 50542 5
* 50541 50543
+ 420 50544
* 1 50543
+ 50546 420
* 50547 49776
+ 50548 5
= 50545 50549
all 50550
* 49803 1
s 50552
* 49802 17
+ 50554 5
* 50553 50555
+ 17 50556
* 1 50555
+ 50558 17
* 50559 49803
+ 50560 5
= 50557 50561
all 50562
all 50563
spec 996 336 5746
spec 50564 142 50565
spec 50551 5 50566
spec 50539 1 50567
mp 50530 50531 50568
intro 50569
mp 50412 50525 50570
intro 50571
mp 50415 5746 50572
* 1041 1
= 50574 50420
imp 50575 89
all 50576
imp 50577 89
* 49041 1
= 50579 5
imp 50580 89
all 50581
imp 50582 89
= 10578 49078
imp 50584 89
all 50585
imp 50586 89
imp 50587 89
imp 49077 50588
imp 50589 89
imp 50583 50590
imp 49085 50591
+ 50542 127
* 50349 50593
= 184 49087
imp 50595 89
all 50596
imp 50597 89
+ 49092 17
= 724 50599
imp 50600 89
all 50601
imp 50602 89
imp 50603 89
imp 50598 50604
imp 50605 89
* 49087 1
= 50607 5
imp 50608 89
all 50609
imp 50610 89
+ 724 5
= 50612 50599
imp 50613 89
all 50614
imp 50615 89
imp 50616 89
imp 50598 50617
imp 50618 89
imp 50611 50619
imp 50606 50620
all 50621
= 184 49579
imp 50623 89
all 50624
imp 50625 89
+ 49584 17
= 671 50627
imp 50628 89
all 50629
imp 50630 89
imp 50631 89
imp 50626 50632
imp 50633 89
* 49579 1
= 50635 5
imp 50636 89
all 50637
imp 50638 89
= 10501 50627
imp 50640 89
all 50641
imp 50642 89
imp 50643 89
imp 50626 50644
imp 50645 89
imp 50639 50646
imp 50634 50647
all 50648
all 50649
= 1242 372
imp 50651 89
all 50652
imp 50653 89
imp 50654 89
imp 370 50655
imp 50656 89
= 10513 372
imp 50658 89
all 50659
imp 50660 89
imp 50661 89
imp 370 50662
imp 50663 89
imp 1002 50664
imp 50657 50665
all 50666
all 50667
all 50668
spec 1016 420 5746
spec 50669 283 50670
spec 50650 5 50671
spec 50622 1 50672
spec 50592 50594 50673
mp 1054 50674 5746
= 50574 50417
imp 50676 89
all 50677
imp 50678 89
* 501 506
s 50680
* 50681 142
s 50682
= 50579 50683
imp 50684 89
all 50685
imp 50686 89
* 50683 5
= 50579 50688
imp 50689 89
all 50690
imp 50691 89
imp 50687 50692
= 50607 17
imp 50694 89
all 50695
imp 50696 89
= 50607 69
imp 50698 89
all 50699
imp 50700 89
imp 50697 50701
all 50702
spec 853 50346 5746
spec 50703 50349 50704
spec 50693 50593 50705
* 17547 1
= 50707 50683
imp 50708 89
all 50709
imp 50710 89
imp 19249 50711
spec 50712 5 5746
mp 1039 50713 5746
mp 50679 50706 50714
mp 50578 50675 50715
intro 50716
intro 50717
gen 50718
gen 50719
mp 50432 50573 50720
intro 50721
mp 50435 50441 50722
intro 50723
mp 50402 5746 50724
intro 50725
gen 50726
mp 50357 50380 50727
intro 50728
dne 50729
intro 50730
intro 50731
intro 50732
gen 50733
gen 50734
gen 50735
gen 50736
mp 1078 50345 50737
intro 50738
mp 370 5746 5746
intro 50740
intro 50741
mp 378 5746 50742
intro 50743
dne 50744
mp 370 5746 50745
mp 376 5746 5746
intro 50747
intro 50748
mp 378 5746 50749
intro 50750
dne 50751
= 15239 50385
imp 50753 89
all 50754
imp 50755 89
= 50540 17
imp 50757 89
all 50758
+ 49808 142
= 1627 50760
imp 50761 89
all 50762
imp 50763 89
* 8 49776
+ 50765 127
= 15239 50766
spec 50762 8 5746
* 18 49803
+ 50769 142
= 4691 50770
* 5 49776
+ 50772 127
subst 3317 420 50773 5746 47423
* 17 49803
+ 50775 142
+ 50776 1
= 50777 50770
* 49803 5
= 1 50779
refl 50540
law 50781
subst 50780 50540 17 5746 50782
subst 2889 17 50540 50783 8418
+ 50776 50779
= 50785 1
* 1 34592
+ 2203 127
+ 45630 50788
+ 5 50789
+ 35865 50790
+ 50787 50791
+ 1 50792
= 1 50770
= 50770 1
+ 45630 2203
+ 5 50796
+ 35865 50797
+ 50787 50798
+ 1 50799
+ 50800 127
+ 45649 17704
+ 17 50802
+ 421 50803
+ 46770 50804
+ 5 50805
+ 50806 142
= 50807 1
+ 50799 127
+ 1 50809
+ 50805 142
+ 5 50811
= 50812 8
= 50811 1
+ 50798 127
+ 50787 50815
+ 50804 142
+ 46770 50817
+ 46770 1
= 50818 50819
= 50817 1
+ 50797 127
+ 35865 50822
+ 50803 142
+ 421 50824
+ 421 1
= 50825 50826
= 50824 1
+ 50796 127
+ 5 50829
+ 50802 142
+ 17 50831
= 50832 25
+ 50802 1
+ 17704 1
+ 45649 50835
= 50834 50836
+ 45778 5
+ 50838 1
+ 45778 8
= 50839 50840
all 50841
spec 23 45630 5746
spec 50842 2203 50843
spec 50837 127 50844
refl 50830
law 50846
subst 50833 50829 50789 50845 50847
+ 50803 1
+ 17 50834
= 50849 50850
spec 10630 50796 10631
spec 50851 127 50852
subst 50828 50830 50790 50848 50853
refl 50823
law 50855
subst 50827 50822 50790 50854 50856
+ 50804 1
+ 421 50849
= 50858 50859
+ 17720 5
+ 50861 1
+ 17720 8
= 50862 50863
all 50864
spec 23 35865 5746
spec 50865 50797 50866
spec 50860 127 50867
subst 50821 50823 50791 50857 50868
refl 50816
law 50870
subst 50820 50815 50791 50869 50871
+ 50805 1
+ 46770 50858
= 50873 50874
+ 46776 5
+ 50876 1
+ 46776 8
= 50877 50878
all 50879
spec 23 50787 5746
spec 50880 50798 50881
spec 50875 127 50882
subst 50814 50816 50792 50872 50883
refl 50810
law 50885
subst 50813 50809 50792 50884 50886
+ 50806 1
+ 5 50873
= 50888 50889
spec 22 50799 16029
spec 50890 127 50891
subst 50808 50810 50793 50887 50892
= 50770 15915
= 50769 1
+ 34592 283
+ 51 50896
* 13 50897
+ 26993 420
+ 51 50899
* 7496 50900
= 50901 1
+ 50787 35865
+ 1 50903
+ 50904 50797
+ 46770 421
+ 5 50906
+ 50907 50803
= 50908 1
+ 50903 50797
+ 1 50910
+ 50906 50803
+ 5 50912
= 50913 8
+ 50906 1
+ 46770 50826
= 50915 50916
spec 50880 35865 50881
spec 50917 50797 50918
refl 50911
law 50920
subst 50914 50910 50799 50919 50921
+ 50907 1
+ 5 50915
= 50923 50924
spec 22 50903 16029
spec 50925 50797 50926
subst 50909 50911 50800 50922 50927
* 1 50897
* 5 50897
+ 50929 50930
* 5 50900
* 17 50900
+ 50932 50933
= 50934 1
+ 50904 50930
+ 50907 50933
= 50937 50923
= 50933 1
* 5 50896
+ 44108 50940
* 17 50899
+ 20082 50942
= 50943 1
+ 5 50940
+ 17 50942
= 50946 25
+ 26993 1
* 17 50948
+ 45649 70
= 50949 50950
spec 46720 34592 46721
spec 50951 283 50952
refl 50945
law 50954
subst 50947 50940 50796 50953 50955
+ 1 50942
= 50943 50957
refl 50941
law 50959
subst 50958 44108 5 39507 50960
subst 50944 50945 50797 50956 50961
* 17 267
+ 20082 70
= 50963 50964
spec 46720 51 46721
spec 50965 50896 50966
subst 50939 50941 50797 50962 50967
refl 50936
law 50969
subst 50938 50930 50797 50968 50970
+ 1 50933
= 50934 50972
= 50932 1
* 1 50896
+ 52 50975
* 5 50899
+ 44108 50977
= 50978 1
+ 1 50975
+ 5 50977
= 50981 8
* 5 50948
+ 46770 59
= 50983 50984
spec 74 1 5746
spec 73 34592 50986
spec 50985 283 50987
refl 50980
law 50989
subst 50982 50975 50903 50988 50990
+ 1 50977
= 50978 50992
refl 50976
law 50994
subst 50993 52 1 29753 50995
subst 50979 50980 50904 50991 50996
* 5 267
+ 44108 59
= 50998 50999
spec 73 51 50986
spec 51000 50896 51001
subst 50974 50976 50904 50997 51002
refl 50931
law 51004
subst 50973 50929 50904 51003 51005
subst 50935 50936 50905 50971 51006
* 7496 1
+ 59 70
= 51008 51009
spec 80 1 5746
spec 79 5 51011
spec 51010 50897 51012
subst 50902 50931 50905 51007 51013
subst 50902 50905 50800 50928 51014
* 13 49776
* 7496 49803
= 51017 51008
= 49803 1
+ 50896 51
+ 50899 51
= 51021 1
+ 34592 18074
+ 26993 267
+ 51 50948
= 51024 51025
+ 26999 8
+ 5 27011
= 51027 51028
all 51029
spec 34 34592 5746
spec 51030 51 51031
spec 51026 283 51032
+ 34592 18133
+ 26993 22283
= 51035 50948
refl 51034
law 51037
subst 51036 18133 18074 22282 51038
+ 50899 1
+ 26993 1311
= 51040 51041
+ 26999 5
+ 51043 1
= 51044 51027
all 51045
spec 23 34592 5746
spec 51046 283 51047
spec 51042 51 51048
subst 51022 51034 51023 51039 51049
subst 51022 51023 50897 51033 51050
s 50896
= 1 51021
+ 50896 0
s 51054
+ 50899 0
s 51056
= 51057 208
add0 50896
law 51059
refl 51055
law 51061
subst 51058 51054 50896 51060 51062
addS 50896 0
law 51064
subst 51022 51055 51052 51063 51065
refl 51020
law 51067
subst 51053 51020 51052 51066 51068
= 49803 208
= 49802 1
* 18071 283
* 18074 420
= 51073 1
+ 283 34592
spec 22280 34592 22281
+ 50471 34592
+ 17603 26993
+ 1 26993
= 51078 51079
spec 56 283 5746
refl 51077
law 51082
subst 51080 50471 283 51081 51083
= 46727 46729
spec 17616 142 17617
spec 51085 283 51086
subst 51074 51077 51075 51084 51087
subst 51074 51075 50896 51076 51088
= 49802 17591
refl 49775
law 51091
subst 51090 281 18071 18147 51092
subst 51071 51072 50896 51089 51093
refl 49776
law 51095
subst 51070 49775 50896 51094 51096
subst 51019 51052 51020 51069 51097
subst 51019 51020 50897 51051 51098
refl 51016
law 51100
subst 51018 49776 50897 51099 51101
= 50769 49808
refl 50765
law 51104
subst 51103 8 13 16042 51105
subst 50895 51016 50898 51102 51106
subst 50895 50898 50800 51015 51107
refl 50766
law 51109
subst 50894 50765 50800 51108 51110
subst 50795 50801 50793 50893 51111
subst 50794 50766 50793 51112 51110
+ 50790 50904
+ 17704 142
+ 45649 51115
+ 17 51116
+ 51117 50907
= 51118 1
+ 35865 50789
+ 50787 51120
+ 1 51121
+ 5 51122
+ 421 51116
+ 46770 51124
+ 5 51125
+ 17 51126
= 51127 1
+ 5 51121
+ 1 51129
+ 17 51125
+ 5 51131
= 51132 8
= 51131 1
+ 5 51120
+ 50787 51135
+ 17 51124
+ 46770 51137
= 51138 50819
+ 17 50826
+ 421 25
= 51140 51141
spec 15989 35865 15990
spec 51142 50789 51143
refl 51136
law 51145
subst 51139 51135 50791 51144 51146
+ 17 50819
+ 46770 25
= 51148 51149
spec 15989 50787 15990
spec 51150 51120 51151
subst 51134 51136 50792 51147 51152
refl 51130
law 51154
subst 51133 51129 50792 51153 51155
spec 32 51121 15991
subst 51128 51130 50793 51156 51157
+ 50789 50904
+ 5 51159
+ 51116 50907
+ 17 51161
= 51162 25
= 51161 1
+ 35865 50788
+ 50787 51165
+ 1 51166
+ 45630 51167
+ 421 51115
+ 46770 51169
+ 5 51170
+ 45649 51171
= 51172 1
+ 45630 51166
+ 1 51174
+ 45649 51170
+ 5 51176
= 51177 8
= 51176 1
+ 45630 51165
+ 50787 51180
+ 45649 51169
+ 46770 51182
= 51183 50819
+ 45649 50826
+ 45649 1
+ 421 51186
= 51185 51187
+ 45778 1
+ 5 51189
= 50840 51190
all 51191
spec 34 45630 5746
spec 51192 35865 51193
spec 51188 50788 51194
refl 51181
law 51196
subst 51184 51180 51120 51195 51197
+ 45649 50819
+ 46770 51186
= 51199 51200
spec 51192 50787 51193
spec 51201 51165 51202
subst 51179 51181 51121 51198 51203
refl 51175
law 51205
subst 51178 51174 51121 51204 51206
+ 45649 8
+ 5 51186
= 51208 51209
spec 51192 1 51193
spec 51210 51166 51211
subst 51173 51175 51122 51207 51212
+ 50788 50904
+ 45630 51214
+ 51115 50907
+ 45649 51216
= 51217 51186
= 51216 1
+ 35865 127
+ 50787 51220
+ 1 51221
+ 2203 51222
+ 421 142
+ 46770 51224
+ 5 51225
+ 17704 51226
= 51227 1
+ 2203 51221
+ 1 51229
+ 17704 51225
+ 5 51231
= 51232 8
= 51231 1
+ 2203 51220
+ 50787 51235
+ 17704 51224
+ 46770 51237
= 51238 50819
+ 17704 50826
+ 421 50835
= 51240 51241
+ 17721 8
+ 5 17732
= 51243 51244
all 51245
spec 34 2203 5746
spec 51246 35865 51247
spec 51242 127 51248
refl 51236
law 51250
subst 51239 51235 51165 51249 51251
+ 17704 50819
+ 46770 50835
= 51253 51254
spec 51246 50787 51247
spec 51255 51220 51256
subst 51234 51236 51166 51252 51257
refl 51230
law 51259
subst 51233 51229 51166 51258 51260
+ 17704 8
+ 5 50835
= 51262 51263
spec 51246 1 51247
spec 51264 51221 51265
subst 51228 51230 51167 51261 51266
+ 127 50904
+ 2203 51268
+ 142 50907
+ 17704 51270
= 51271 50835
= 51270 1
+ 127 50903
+ 1 51274
+ 142 50906
+ 5 51276
= 51277 8
= 51276 1
+ 127 35865
+ 50787 51280
+ 142 421
+ 46770 51282
= 51283 50819
spec 18107 35865 18108
refl 51281
law 51286
subst 51284 51280 51220 51285 51287
+ 142 50819
+ 46770 143
= 51289 51290
spec 18168 50787 18169
spec 51291 35865 51292
subst 51279 51281 51221 51288 51293
refl 51275
law 51295
subst 51278 51274 51221 51294 51296
spec 18168 1 18169
spec 24202 50903 51298
subst 51273 51275 51222 51297 51299
refl 51269
law 51301
subst 51272 51268 51222 51300 51302
+ 51115 1
+ 17704 143
= 51304 51305
+ 17721 5
+ 51307 1
= 51308 51243
all 51309
spec 23 2203 5746
spec 51310 127 51311
spec 51306 50904 51312
subst 51219 51269 51223 51303 51313
subst 51219 51223 51167 51267 51314
refl 51215
law 51316
subst 51218 51214 51167 51315 51317
+ 51116 1
+ 45649 51304
= 51319 51320
spec 50842 50788 50843
spec 51321 50904 51322
subst 51164 51215 51168 51318 51323
subst 51164 51168 51122 51213 51324
refl 51160
law 51326
subst 51163 51159 51122 51325 51327
+ 51117 1
+ 17 51319
= 51329 51330
spec 10630 50789 10631
spec 51331 50904 51332
subst 51119 51160 51123 51328 51333
subst 51119 51123 50793 51158 51334
+ 50790 50540
+ 51117 50779
= 51337 51329
= 50779 1
* 50897 1
* 50900 5
= 51341 1
* 50896 1
+ 55 51343
* 50899 5
+ 401 51345
= 51346 1
+ 1 51343
+ 5 51345
= 51349 8
= 51345 1
+ 39073 2585
* 26993 5
+ 51353 17950
= 51354 1
+ 50787 2585
+ 46770 17950
= 51357 50819
refl 51356
law 51359
subst 51358 2585 35865 46148 51360
= 51354 37408
= 51353 1
* 142 35865
* 283 421
= 51365 1
* 4556 283
* 2203 1
* 5 2585
= 51368 51369
spec 85 142 25742
spec 51370 283 51371
* 2327 283
* 2974 420
= 51374 17591
spec 39044 1 39045
refl 51373
law 51377
subst 51375 2327 4556 51376 51378
= 1 51374
spec 40201 1 40202
spec 33927 283 51381
subst 51380 51373 51364 51382 51378
subst 51366 51373 51367 51379 51383
subst 51366 51367 50787 51372 51384
* 283 17950
= 51386 2585
refl 39074
law 51388
subst 51387 2585 35865 46148 51389
spec 46936 1 46937
subst 51363 39074 51364 51390 51391
subst 51363 51364 50787 51385 51392
refl 51352
law 51394
subst 51362 39073 50787 51393 51395
subst 51355 51356 50903 51361 51396
* 50899 1
+ 46934 2785
= 51398 51399
* 51043 1
+ 46960 59
= 51401 51402
all 51403
spec 80 34592 5746
spec 51404 283 51405
spec 51400 1 51406
subst 51351 51352 50903 51397 51407
refl 51348
law 51409
subst 51350 51343 50903 51408 51410
+ 1 51345
= 51346 51412
refl 51344
law 51414
subst 51413 55 1 24712 51415
subst 51347 51348 50904 51411 51416
* 50900 1
+ 55 51398
= 51418 51419
spec 17616 50896 17617
spec 51420 1 51421
subst 51342 51344 50904 51417 51422
= 50779 64
subst 51424 49776 50897 51099 50782
subst 51339 51340 50904 51423 51425
refl 51336
law 51427
subst 51338 50540 50904 51426 51428
+ 1 50779
= 50785 51430
= 50776 1
= 50776 15915
= 50775 1
= 50775 70
refl 50772
law 51436
subst 51435 49776 50897 51099 51437
subst 51434 50930 50797 50968 51438
refl 50773
law 51440
subst 51433 50772 50797 51439 51441
subst 51432 50822 50790 50854 51442
+ 50773 50540
refl 51444
law 51445
subst 51431 50773 50790 51443 51446
subst 50786 51336 51114 51429 51447
subst 50786 51114 50793 51335 51448
subst 50786 50793 50766 51113 51449
subst 50778 50540 17 50784 51450
subst 50771 50773 420 50774 51451
mp 50767 50768 51452
intro 51453
mp 50764 5746 51454
intro 51455
gen 51456
mp 50759 5746 51457
intro 51458
dne 51459
mp 50756 5746 51460
intro 51461
gen 51462
mp 375 50752 51463
intro 51464
dne 51465
mp 1007 50746 51466
intro 51467
intro 51468
intro 51469
gen 51470
gen 51471
gen 51472
gen 51473
gen 51474
mp 1017 50739 51475
intro 51476
* 636 3101
+ 127 51478
= 51479 1
* 127 127
* 17 51481
* 1 51482
+ 17 3228
+ 5 51484
+ 51483 51485
+ 33881 51486
+ 25736 51487
+ 64 51488
* 5 3101
+ 51490 127
* 51491 281
+ 51492 17
= 1 51493
= 51493 1
+ 51483 51484
+ 33881 51496
+ 25736 51497
+ 64 51498
+ 51499 5
* 142 142
* 127 51501
* 5 51502
+ 127 24713
+ 51503 51504
+ 33883 51505
+ 45657 51506
+ 19972 51507
+ 51508 17
= 51509 1
+ 51498 5
+ 64 51511
+ 51507 17
+ 19972 51513
= 51514 19983
= 51513 1
+ 51497 5
+ 25736 51517
+ 51506 17
+ 45657 51519
= 51520 45685
= 51519 1
+ 51496 5
+ 33881 51523
+ 51505 17
+ 33883 51525
+ 33883 1
= 51526 51527
= 51525 1
+ 51484 5
+ 51483 51530
+ 51504 17
+ 51503 51532
+ 51503 1
= 51533 51534
= 51532 1
+ 5 3228
+ 17 51537
+ 127 25
= 51539 17855
spec 24203 5 24204
spec 51540 3228 51541
+ 17 46312
+ 24713 17
+ 127 51544
= 51545 128
+ 24713 1
+ 1 24713
= 51547 51548
spec 15 3228 5746
spec 51549 5 51550
refl 51543
law 51552
subst 51546 46312 51537 51551 51553
+ 51504 1
+ 127 51547
= 51555 51556
spec 24236 3228 24237
spec 51557 5 51558
subst 51536 51543 51538 51554 51559
subst 51536 51538 51485 51542 51560
refl 51531
law 51562
subst 51535 51530 51485 51561 51563
+ 51505 1
+ 51503 51555
= 51565 51566
* 283 283
* 142 51568
* 17 51569
+ 51570 5
+ 51571 1
+ 51570 8
= 51572 51573
all 51574
spec 23 51483 5746
spec 51575 51484 51576
spec 51567 5 51577
subst 51529 51531 51486 51564 51578
refl 51524
law 51580
subst 51528 51523 51486 51579 51581
+ 51506 1
+ 33883 51565
= 51583 51584
* 17 34592
+ 51586 5
+ 51587 1
+ 51586 8
= 51588 51589
all 51590
spec 23 33881 5746
spec 51591 51496 51592
spec 51585 5 51593
subst 51522 51524 51487 51582 51594
refl 51518
law 51596
subst 51521 51517 51487 51595 51597
+ 51507 1
+ 45657 51583
= 51599 51600
spec 46056 51497 46057
spec 51601 5 51602
subst 51516 51518 51488 51598 51603
refl 51512
law 51605
subst 51515 51511 51488 51604 51606
+ 51508 1
+ 19972 51599
= 51608 51609
spec 47185 51498 47186
spec 51610 5 51611
subst 51510 51512 51489 51607 51612
= 51493 42
= 51492 1
+ 33881 17
+ 64 51616
* 51617 18072
+ 33883 127
+ 19972 51619
* 51620 18071
= 51621 1
+ 64 25736
+ 51623 51497
+ 19972 45657
+ 51625 1
+ 19972 45685
= 51626 51627
spec 47185 25736 47186
spec 51628 51497 51629
* 64 18072
* 51616 18072
+ 51631 51632
* 19972 18071
* 51619 18071
+ 51634 51635
= 51636 1
+ 51623 51632
+ 51625 51635
= 51639 51626
= 51635 1
+ 33881 51483
+ 51642 51484
+ 33883 51503
+ 51644 1
+ 33883 51534
= 51645 51646
spec 51591 51483 51592
spec 51647 51484 51648
* 33881 18072
* 17 18072
+ 51650 51651
* 33883 18071
* 127 18071
+ 51653 51654
= 51655 1
+ 51642 51651
+ 51644 51654
= 51658 51645
= 51654 1
+ 20082 3228
+ 19544 24713
= 51662 51548
refl 51661
law 51664
subst 51663 20082 17 20092 51665
spec 20099 127 20105
subst 51660 51661 51484 51666 51667
refl 51657
law 51669
subst 51659 51651 51484 51668 51670
+ 1 51654
= 51655 51672
= 51653 1
* 33881 51
* 33881 127
+ 51675 51676
* 33883 51
* 33883 142
+ 51678 51679
= 51680 1
+ 33881 51676
+ 33883 51679
= 51683 51527
= 51679 1
* 3228 127
* 1 51686
* 24713 142
* 5 51688
= 51689 59
spec 29472 127 29473
refl 51687
law 51692
subst 51690 51686 51482 51691 51693
* 33883 1
* 5 29470
= 51695 51696
spec 85 3228 25742
spec 51697 127 51698
subst 51685 51687 51483 51694 51699
refl 51682
law 51701
subst 51684 51676 51483 51700 51702
+ 1 51679
= 51680 51704
spec 53 33881 5746
refl 51677
law 51707
subst 51705 51675 33881 51706 51708
subst 51681 51682 51642 51703 51709
* 33883 267
+ 51678 51695
= 51711 51712
* 51586 8
* 51586 5
* 51586 1
+ 51715 51716
= 51714 51717
all 51718
spec 74 33881 5746
spec 51719 51 51720
spec 51713 127 51721
subst 51674 51677 51642 51710 51722
refl 51652
law 51724
subst 51673 51650 51642 51723 51725
subst 51656 51657 51643 51671 51726
* 51619 1
+ 51695 842
= 51728 51729
* 51587 1
+ 51716 59
= 51731 51732
all 51733
spec 80 33881 5746
spec 51734 17 51735
spec 51730 18072 51736
subst 51641 51652 51643 51727 51737
subst 51641 51643 51497 51649 51738
refl 51638
law 51740
subst 51640 51632 51497 51739 51741
+ 1 51635
= 51636 51743
= 51634 1
* 64 51
+ 51746 25587
* 19972 51
+ 51748 25727
= 51749 1
+ 64 25587
+ 19972 25727
= 51752 19983
refl 51751
law 51754
subst 51753 25587 25736 25744 51755
+ 1 25727
= 51749 51757
spec 53 64 5746
refl 51747
law 51760
subst 51758 51746 64 51759 51761
subst 51750 51751 51623 51756 51762
* 19972 267
+ 51748 25739
= 51764 51765
spec 47149 51 47150
spec 51766 127 51767
subst 51745 51747 51623 51763 51768
refl 51633
law 51770
subst 51744 51631 51623 51769 51771
subst 51637 51638 51624 51742 51772
* 51620 1
+ 25739 51728
= 51774 51775
spec 46316 51616 46317
spec 51776 18072 51777
subst 51622 51633 51624 51773 51778
subst 51622 51624 51499 51630 51779
* 51617 304
* 51620 281
= 51782 51774
refl 51781
law 51784
subst 51783 304 18072 18125 51785
* 1 281
= 51492 51787
= 51491 1
+ 64 33881
+ 51790 17
+ 19972 33883
+ 51792 1
+ 19972 51527
= 51793 51794
spec 47185 33881 47186
spec 51795 17 51796
= 51491 4691
= 51490 1
* 1 51537
* 5 25
+ 19972 59
= 51801 51802
spec 73 5 50986
spec 51803 3228 51804
= 51490 59
= 3101 1
= 3101 42
refl 986
law 51809
subst 51808 896 3228 26101 51810
subst 51807 46312 51537 51551 51811
refl 989
law 51813
subst 51806 986 51537 51812 51814
subst 51799 51800 51790 51805 51815
refl 990
law 51817
subst 51798 989 51790 51816 51818
subst 51789 51791 51617 51797 51819
refl 991
law 51821
subst 51788 990 51617 51820 51822
subst 51615 51781 51618 51786 51823
subst 51615 51618 51499 51780 51824
refl 992
law 51826
subst 51614 991 51499 51825 51827
subst 51495 51500 51489 51613 51828
subst 51494 992 51489 51829 51827
+ 51483 51537
+ 33881 51831
+ 25736 51832
+ 64 51833
+ 17 51834
+ 17 24713
+ 51503 51836
+ 33883 51837
+ 45657 51838
+ 19972 51839
+ 127 51840
= 51841 1
+ 17 51833
+ 64 51843
+ 127 51839
+ 19972 51845
= 51846 19983
= 51845 1
+ 17 51832
+ 25736 51849
+ 127 51838
+ 45657 51851
= 51852 45685
= 51851 1
+ 17 51831
+ 33881 51855
+ 127 51837
+ 33883 51857
= 51858 51527
= 51857 1
+ 51483 51538
+ 127 51836
+ 51503 51862
= 51863 51534
refl 51861
law 51865
subst 51864 51538 51485 51542 51866
+ 127 51534
+ 51503 128
= 51868 51869
spec 24203 51483 24204
spec 51870 51537 51871
subst 51860 51861 51486 51867 51872
refl 51856
law 51874
subst 51859 51855 51486 51873 51875
+ 127 51527
+ 33883 128
= 51877 51878
spec 24203 33881 24204
spec 51879 51831 51880
subst 51854 51856 51487 51876 51881
refl 51850
law 51883
subst 51853 51849 51487 51882 51884
+ 127 45685
+ 45657 128
= 51886 51887
spec 24203 25736 24204
spec 51888 51832 51889
subst 51848 51850 51488 51885 51890
refl 51844
law 51892
subst 51847 51843 51488 51891 51893
+ 127 19983
+ 19972 128
= 51895 51896
spec 24203 64 24204
spec 51897 51833 51898
subst 51842 51844 51489 51894 51899
= 51479 128
= 51478 1
+ 1 605
+ 51 51903
* 51904 51537
+ 5 25730
+ 51 51906
* 51907 51836
= 51908 1
+ 25736 51642
+ 64 51910
+ 51537 51911
+ 45657 51644
+ 19972 51913
+ 51836 51914
= 51915 1
+ 51483 3228
+ 33881 51917
+ 25736 51918
+ 64 51919
+ 5 51920
+ 51503 24713
+ 33883 51922
+ 45657 51923
+ 19972 51924
+ 17 51925
= 51926 1
+ 5 51919
+ 64 51928
+ 17 51924
+ 19972 51930
= 51931 19983
= 51930 1
+ 5 51918
+ 25736 51934
+ 17 51923
+ 45657 51936
= 51937 45685
= 51936 1
+ 5 51917
+ 33881 51940
+ 17 51922
+ 33883 51942
= 51943 51527
+ 17 51534
+ 51503 25
= 51945 51946
spec 15989 51483 15990
spec 51947 3228 51948
refl 51941
law 51950
subst 51944 51940 51831 51949 51951
+ 17 51527
+ 33883 25
= 51953 51954
spec 15989 33881 15990
spec 51955 51917 51956
subst 51939 51941 51832 51952 51957
refl 51935
law 51959
subst 51938 51934 51832 51958 51960
+ 17 45685
+ 45657 25
= 51962 51963
spec 15989 25736 15990
spec 51964 51918 51965
subst 51933 51935 51833 51961 51966
refl 51929
law 51968
subst 51932 51928 51833 51967 51969
+ 17 19983
+ 19972 25
= 51971 51972
spec 15989 64 15990
spec 51973 51919 51974
subst 51927 51929 51834 51970 51975
+ 3228 51911
+ 5 51977
+ 24713 51914
+ 17 51979
= 51980 25
= 51979 1
+ 3228 51910
+ 64 51983
+ 24713 51913
+ 19972 51985
= 51986 19983
= 51985 1
+ 3228 51642
+ 25736 51989
+ 24713 51644
+ 45657 51991
= 51992 45685
= 51991 1
+ 3228 51483
+ 33881 51995
+ 24713 51503
+ 33883 51997
= 51998 51527
spec 51549 51483 51550
refl 51996
law 52001
subst 51999 51995 51917 52000 52002
+ 24713 51527
+ 33883 51547
= 52004 52005
+ 34592 8
+ 34592 1
+ 5 52008
= 52007 52009
all 52010
spec 34 3228 5746
spec 52011 33881 52012
spec 52006 51483 52013
subst 51994 51996 51918 52003 52014
refl 51990
law 52016
subst 51993 51989 51918 52015 52017
+ 24713 45685
+ 45657 51547
= 52019 52020
spec 52011 25736 52012
spec 52021 51642 52022
subst 51988 51990 51919 52018 52023
refl 51984
law 52025
subst 51987 51983 51919 52024 52026
+ 24713 19983
+ 19972 51547
= 52028 52029
spec 52011 64 52012
spec 52030 51910 52031
subst 51982 51984 51920 52027 52032
refl 51978
law 52034
subst 51981 51977 51920 52033 52035
+ 51836 1
+ 17 51547
= 52037 52038
spec 10630 3228 10631
spec 52039 51911 52040
subst 51916 51978 51921 52036 52041
subst 51916 51921 51834 51976 52042
* 51 51537
* 51903 51537
+ 52044 52045
* 51 51836
* 51906 51836
+ 52047 52048
= 52049 1
+ 51537 52045
+ 51836 52048
= 52052 52037
= 52048 1
+ 25736 51483
+ 51790 52055
+ 45657 51503
+ 51792 52057
= 52058 1
+ 33881 52055
+ 64 52060
+ 33883 52057
+ 19972 52062
= 52063 19983
+ 33883 45685
+ 45657 51527
= 52065 52066
+ 51586 1
+ 5 52068
= 51589 52069
all 52070
spec 34 33881 5746
spec 52071 25736 52072
spec 52067 51483 52073
refl 52061
law 52075
subst 52064 52060 51910 52074 52076
spec 51795 52055 51796
subst 52059 52061 51911 52077 52078
* 605 51537
+ 51800 52080
* 5 51836
* 25730 51836
+ 52082 52083
= 52084 1
+ 51790 52080
+ 51792 52083
= 52087 51793
= 52083 1
* 605 5
* 605 3228
+ 52090 52091
* 25730 17
* 25730 24713
+ 52093 52094
= 52095 1
+ 25736 52091
+ 45657 52094
= 52098 45685
= 52094 1
* 127 3228
* 1 52101
* 142 24713
* 5 52103
= 52104 59
= 52103 1
* 896 127
* 3100 142
= 52108 4556
refl 52107
law 52110
subst 52109 896 3228 26101 52111
= 1 52108
* 142 842
= 34783 52114
spec 33928 17 33929
spec 52115 127 52116
subst 52113 52107 52101 52117 52111
subst 52106 52107 51686 52112 52118
subst 52106 51686 51482 51691 52119
refl 52102
law 52121
subst 52105 52101 51482 52120 52122
spec 33914 3228 33915
subst 52100 52102 51483 52123 52124
refl 52097
law 52126
subst 52099 52091 51483 52125 52127
+ 1 52094
= 52095 52129
= 52093 1
* 5 161
= 52132 59
refl 32975
law 52134
subst 52133 163 5146 19399 52135
spec 33914 5 33915
subst 52131 32975 25736 52136 52137
refl 52092
law 52139
subst 52130 52090 25736 52138 52140
subst 52096 52097 52055 52128 52141
* 25730 25
+ 52093 33912
= 52143 52144
* 3218 8
* 3218 5
* 3218 1
+ 52147 52148
= 52146 52149
all 52150
spec 74 605 5746
spec 52151 5 52152
spec 52145 3228 52153
subst 52089 52092 52055 52142 52154
refl 52086
law 52156
subst 52088 52080 52055 52155 52157
+ 1 52083
= 52084 52159
refl 52081
law 52161
subst 52160 51800 51790 51805 52162
subst 52085 52086 52056 52158 52163
* 51906 1
+ 59 33912
= 52165 52166
spec 79 605 51011
spec 52167 51537 52168
subst 52054 52081 52056 52164 52169
subst 52054 52056 51911 52079 52170
refl 52051
law 52172
subst 52053 52045 51911 52171 52173
+ 1 52048
= 52049 52175
= 52047 1
* 51 3228
+ 401 52178
* 51 24713
+ 28779 52180
= 52181 1
+ 5 52178
+ 17 52180
= 52184 25
spec 56 3228 5746
refl 52183
law 52187
subst 52185 52178 3228 52186 52188
+ 1 52180
= 52181 52190
refl 52179
law 52192
subst 52191 401 5 41986 52193
subst 52182 52183 51537 52189 52194
* 51 25
+ 28779 55
= 52196 52197
spec 24143 5 24144
spec 52198 3228 52199
subst 52177 52179 51537 52195 52200
refl 52046
law 52202
subst 52176 52044 51537 52201 52203
subst 52050 52051 51912 52174 52204
* 51907 1
+ 55 52165
= 52206 52207
spec 17616 51903 17617
spec 52208 51537 52209
subst 51909 52046 51912 52205 52210
subst 51909 51912 51834 52043 52211
* 51904 986
* 51907 3101
= 52214 52206
refl 52213
law 52216
subst 52215 986 51537 51812 52217
* 1 3101
= 51478 52219
= 636 1
+ 51903 51
+ 51906 51
= 52223 1
+ 51 605
+ 1 52225
spec 22261 605 22263
+ 605 51
+ 1 52228
+ 25730 51
+ 5 52230
= 52231 8
+ 25730 1
+ 1 25730
= 52233 52234
spec 15 605 5746
spec 52235 51 52236
refl 52229
law 52238
subst 52232 52228 52225 52237 52239
+ 51906 1
+ 5 52233
= 52241 52242
spec 22 605 16029
spec 52243 51 52244
subst 52224 52229 52226 52240 52245
subst 52224 52226 51904 52227 52246
s 51903
= 1 52223
+ 51903 0
s 52250
+ 51906 0
s 52252
= 52253 208
add0 51903
law 52255
refl 52251
law 52257
subst 52254 52250 51903 52256 52258
addS 51903 0
law 52260
subst 52224 52251 52248 52259 52261
refl 52222
law 52263
subst 52249 52222 52248 52262 52264
= 636 208
= 289 1
* 18071 5
= 52268 1
+ 401 3006
= 52270 1
+ 1 842
+ 5 3006
= 52273 8
refl 52272
law 52275
subst 52274 842 605 33920 52276
+ 1 3006
= 52270 52278
refl 24153
law 52280
subst 52279 55 1 24712 52281
subst 52271 52272 51903 52277 52282
spec 41993 1 41994
subst 52269 24153 51903 52283 52284
= 289 64
refl 309
law 52287
subst 52286 304 18072 18125 52288
subst 52267 24152 51903 52285 52289
refl 985
law 52291
subst 52266 309 51903 52290 52292
subst 52221 52248 52222 52265 52293
subst 52221 52222 51904 52247 52294
refl 987
law 52296
subst 52220 985 51904 52295 52297
subst 51902 52213 51905 52218 52298
subst 51902 51905 51834 52212 52299
refl 988
law 52301
subst 51901 987 51834 52300 52302
subst 51480 51835 51489 51900 52303
subst 51480 51489 992 51830 52304
gen 52305
gen 52306
gen 52307
gen 52308
mp 997 51477 52309
intro 52310
imp 966 50353
all 52312
imp 52313 89
all 52314
imp 52315 89
imp 219 52316
all 52317
spec 52317 1 5746
mp 107 52319 18984
intro 52320
imp 321 50353
all 52322
imp 52323 89
all 52324
imp 52325 89
imp 277 52326
imp 52317 52327
all 52328
imp 1437 975
all 52330
imp 52331 89
all 52332
imp 52333 89
imp 112 52334
ind 52317
s 35706
* 52337 1
* 337 0
s 52339
= 52338 52340
imp 52341 89
all 52342
imp 52343 89
imp 1437 52344
all 52345
spec 52332 0 5746
mp 52346 52347 40473
intro 52348
intro 52349
mp 52335 52336 52350
spec 50295 5 50296
mp 117 52352 50298
mp 277 52353 5746
mp 219 5746 52354
* 49803 17
s 52356
= 50363 52357
imp 52358 89
all 52359
imp 52360 89
imp 34963 52361
all 52362
imp 52363 89
all 52364
imp 52365 89
* 927 5
= 52367 50541
imp 52368 89
all 52369
imp 52370 89
imp 52371 89
all 52372
* 1041 5
= 52374 50553
imp 52375 89
all 52376
imp 52377 89
imp 52378 89
all 52379
imp 52380 89
imp 3068 52381
imp 15232 52382
imp 49801 52383
imp 11424 52384
imp 35697 3596
imp 271 52386
all 52387
* 1118 5
s 50579
= 52389 52390
imp 52391 89
all 52392
imp 52393 89
imp 52394 89
all 52395
imp 52396 89
imp 277 52397
imp 34954 52398
imp 52388 52399
imp 11866 52400
all 52401
imp 911 3316
imp 271 52403
all 52404
* 1150 5
* 49161 1
s 52407
= 52406 52408
imp 52409 89
all 52410
imp 52411 89
imp 52412 89
all 52413
imp 52414 89
imp 277 52415
imp 922 52416
imp 52405 52417
imp 5167 52418
all 52419
all 52420
spec 943 127 5746
spec 52421 17 52422
spec 52402 17 52423
spec 52385 5 52424
mp 907 52425 5746
mp 918 52426 5746
mp 19789 52427 19819
mp 1171 52428 5746
* 50681 17
s 52430
= 50707 52431
imp 52432 89
all 52433
imp 52434 89
imp 37651 52435
all 52436
imp 52437 89
all 52438
imp 52439 89
* 50048 1
* 50079 17
s 52442
= 52441 52443
imp 52444 89
all 52445
imp 52446 89
imp 10190 52447
all 52448
imp 52449 89
all 52450
imp 52451 89
* 142 52431
+ 52453 17
* 50681 52454
s 52455
= 50707 52456
imp 52457 89
all 52458
imp 52459 89
imp 37651 52460
all 52461
* 17 50541
+ 52463 1
spec 52450 52464 5746
* 1150 1
= 52466 5
imp 52467 89
all 52468
imp 52469 89
s 50779
* 50417 52471
* 127 52471
+ 52473 5
* 49803 52474
s 52475
= 1 52456
* 50681 1
s 52478
* 142 52479
+ 52480 1
* 50681 52481
s 52482
* 50683 52479
= 52483 52484
* 50079 1
s 52486
* 5 52487
+ 52488 1
* 50079 52489
s 52490
* 50079 5
s 52492
* 52493 52487
= 52491 52494
all 52495
spec 954 49803 5746
spec 52496 127 52497
spec 52485 5 52498
refl 52476
law 52500
subst 52477 52476 52472 52499 52501
imp 3744 89
* 50683 52431
= 50707 52504
imp 52505 89
all 52506
imp 52507 89
* 50079 283
s 52509
= 52466 52510
imp 52511 89
all 52512
imp 52513 89
* 52510 5
= 52466 52515
imp 52516 89
all 52517
imp 52518 89
imp 52514 52519
= 50635 17
imp 52521 89
all 52522
imp 52523 89
= 50635 69
imp 52525 89
all 52526
imp 52527 89
imp 52524 52528
all 52529
s 17588
spec 853 52531 5746
spec 52530 50417 52532
spec 52520 52471 52533
= 52441 52510
imp 52535 89
all 52536
imp 52537 89
imp 19249 52538
spec 52539 1 5746
spec 225 1 5746
spec 224 142 52541
spec 855 142 17528
mp 37651 52543 5746
mp 29940 52542 52544
mp 52503 52545 5746
mp 3109 52540 52546
mp 50711 52534 52547
mp 52508 5746 52548
intro 52549
* 50079 127
s 52551
* 52510 52552
= 52441 52553
imp 52554 89
all 52555
imp 52556 89
subst 4901 1 142 5746 7228
* 501 558
s 52559
* 52560 1
= 52561 5
imp 52562 89
all 52563
imp 52564 89
* 52471 50417
= 1 52504
* 50683 1
* 1 50683
= 52568 52569
spec 66 50417 5746
spec 52570 52471 52571
refl 52472
law 52573
subst 52567 52472 52566 52572 52574
* 49131 1
= 52576 52431
imp 52577 89
all 52578
imp 52579 89
= 52561 52552
imp 52581 89
all 52582
imp 52583 89
* 52552 5
= 52561 52585
imp 52586 89
all 52587
imp 52588 89
imp 52584 52589
* 732 724
s 52591
* 52592 1
= 52593 17
imp 52594 89
all 52595
imp 52596 89
= 52593 69
imp 52598 89
all 52599
imp 52600 89
imp 52597 52601
all 52602
spec 853 49102 5746
spec 52603 52471 52604
spec 52590 50417 52605
* 49102 17
= 52607 52471
spec 52578 17 5746
mp 52608 52609 5746
intro 52610
mp 52580 52606 52611
subst 52565 52566 52472 52575 52612
subst 52557 142 1 52558 52613
mp 52508 5746 52614
intro 52615
mp 52503 52550 52616
intro 52617
dne 52618
subst 52470 52472 52476 52502 52619
intro 52620
gen 52621
mp 52462 52465 52622
intro 52623
mp 52452 5746 52624
intro 52625
gen 52626
mp 52370 5746 52627
intro 52628
dne 52629
mp 52440 5746 52630
intro 52631
gen 52632
mp 52373 52429 52633
intro 52634
dne 52635
mp 52366 5746 52636
intro 52637
gen 52638
mp 52315 52355 52639
intro 52640
dne 52641
intro 52642
intro 52643
gen 52644
mp 52329 52351 52645
mp 52318 52321 52646
intro 52647
intro 52648
gen 52649
gen 52650
mp 984 52311 52651
intro 52652
* 17 5154
+ 52654 5
* 127 52655
s 52656
= 52657 1
* 17 17
* 5 52659
* 1 52660
+ 2659 19972
+ 52661 52662
+ 51 52663
s 896
* 52665 5154
= 1 52666
= 52666 1
+ 51 19972
+ 51 2659
* 52669 52670
+ 51 3228
* 52672 19387
= 52673 1
+ 52661 19972
+ 52670 52675
* 5 51482
+ 52677 3228
+ 19387 52678
= 52679 1
+ 2659 52675
+ 51 52681
+ 5146 52678
+ 51 52683
= 52684 267
+ 52677 1
+ 5146 52686
+ 5146 1
+ 52677 52688
= 52687 52689
+ 3223 8
+ 5 19391
= 52691 52692
all 52693
spec 34 2659 5746
spec 52694 52661 52695
spec 52690 19972 52696
refl 52682
law 52698
subst 52685 52681 52663 52697 52699
+ 19387 1
+ 51 52688
= 52701 52702
spec 17870 2659 17871
spec 52703 52675 52704
subst 52680 52682 52664 52700 52705
* 51 52670
* 19972 52670
+ 52707 52708
* 51 19387
* 3228 19387
+ 52710 52711
= 52712 1
+ 52670 52708
+ 19387 52711
= 52715 52701
= 52711 1
+ 19972 52661
spec 19986 52661 19987
* 19972 2659
+ 51748 52720
* 3228 51
* 3228 5146
+ 52722 52723
= 52724 1
+ 19972 52720
+ 3228 52723
= 52727 19984
= 52723 1
* 1 52659
* 5 52730
* 5 51481
* 17 52732
= 52733 1
* 64 52659
spec 25741 52659 25743
* 59 52659
* 69 51481
* 1 51481
= 52738 52739
refl 52737
law 52741
subst 52740 59 64 25750 52742
= 1 52738
spec 84 52659 25760
subst 52744 52737 52731 52745 52742
subst 52734 52737 52735 52743 52746
subst 52734 52735 52661 52736 52747
* 17 2659
* 5 52749
* 127 5146
* 17 52751
= 52752 70
= 52751 1
* 2659 17
spec 34809 17 34810
* 70 17
* 163 127
= 52758 605
refl 52757
law 52760
subst 52759 70 2659 34450 52761
= 1 52758
spec 25757 17 34819
subst 52763 52757 52749 52764 52761
subst 52754 52757 52755 52762 52765
subst 52754 52755 52730 52756 52766
refl 52750
law 52768
subst 52753 52749 52730 52767 52769
spec 29431 2659 29432
subst 52729 52750 52731 52770 52771
subst 52729 52731 52661 52748 52772
refl 52726
law 52774
subst 52728 52720 52661 52773 52775
+ 1 52723
= 52724 52777
spec 53 19972 5746
refl 52721
law 52780
subst 52778 51748 19972 52779 52781
subst 52725 52726 52718 52776 52782
* 3228 267
+ 52722 29429
= 52784 52785
* 24713 8
+ 34801 29470
= 52787 52788
all 52789
spec 74 19972 5746
spec 52790 51 52791
spec 52786 2659 52792
subst 52717 52721 52718 52783 52793
subst 52717 52718 52675 52719 52794
refl 52714
law 52796
subst 52716 52708 52675 52795 52797
+ 1 52711
= 52712 52799
= 52710 1
* 51 2659
+ 24120 52802
* 51 5146
+ 24120 52804
= 52805 1
+ 51 52802
+ 51 52804
= 52808 267
spec 56 2659 5746
refl 52807
law 52811
subst 52809 52802 2659 52810 52812
+ 1 52804
= 52805 52814
refl 52803
law 52816
subst 52815 24120 51 24132 52817
subst 52806 52807 52670 52813 52818
spec 24139 2659 24145
subst 52801 52803 52670 52819 52820
refl 52709
law 52822
subst 52800 52707 52670 52821 52823
subst 52713 52714 52676 52798 52824
* 52672 1
+ 55 29429
= 52826 52827
spec 17616 19972 17617
spec 52828 52670 52829
subst 52674 52709 52676 52825 52830
subst 52674 52676 52664 52706 52831
* 52669 945
* 52672 5154
= 52834 52826
= 5154 1
+ 2659 51
+ 1 5146
= 52688 52838
spec 15 2659 5746
spec 52839 51 52840
s 2659
= 1 19390
= 19390 1
+ 2659 0
s 52845
= 19410 208
add0 2659
law 52848
refl 52846
law 52850
subst 52847 52845 2659 52849 52851
addS 2659 0
law 52853
subst 52844 52846 52842 52852 52854
refl 52837
law 52856
subst 52843 52837 52842 52855 52857
= 5154 208
refl 945
law 52860
subst 52859 70 2659 34450 52861
subst 52836 52842 52837 52858 52862
subst 52836 52837 52670 52841 52863
refl 52833
law 52865
subst 52835 945 52670 52864 52866
* 1 5154
= 52666 52868
= 52665 1
+ 19972 51
spec 19986 51 19987
s 19972
+ 3228 51
= 1 52874
= 52874 1
+ 19972 0
s 52877
s 26105
= 52879 208
add0 19972
law 52881
refl 52878
law 52883
subst 52880 52877 19972 52882 52884
addS 19972 0
law 52886
subst 52876 52878 52873 52885 52887
refl 52871
law 52889
subst 52875 52871 52873 52888 52890
= 52665 208
refl 950
law 52893
subst 52892 69 19972 19978 52894
subst 52870 52873 52871 52891 52895
subst 52870 52871 52669 52872 52896
refl 951
law 52898
subst 52869 950 52669 52897 52899
subst 52668 52833 52671 52867 52900
subst 52668 52671 52664 52832 52901
subst 52667 951 52664 52902 52899
+ 52663 51
+ 5146 3228
+ 52677 52905
+ 52906 51
= 52907 1
+ 51 52662
+ 52661 52909
+ 52677 267
+ 51 52686
= 52911 52912
* 17 51502
+ 52914 8
+ 52914 1
+ 5 52916
= 52915 52917
all 52918
spec 34 52661 5746
spec 52919 51 52920
spec 52913 52662 52921
+ 52662 51
+ 52661 52923
+ 52905 51
+ 52677 52925
= 52926 52686
= 52925 1
+ 2659 52669
+ 5146 267
= 52930 52702
spec 52694 51 52695
spec 52931 19972 52932
+ 2659 52871
+ 5146 52874
= 52935 52688
refl 52934
law 52937
subst 52936 52871 52669 52872 52938
+ 52905 1
+ 5146 19984
= 52940 52941
+ 3223 5
+ 52943 1
= 52944 52691
all 52945
spec 23 2659 5746
spec 52946 19972 52947
spec 52942 51 52948
subst 52928 52934 52929 52939 52949
subst 52928 52929 52909 52933 52950
refl 52924
law 52952
subst 52927 52923 52909 52951 52953
+ 52906 1
+ 52677 52940
= 52955 52956
+ 52914 5
+ 52958 1
= 52959 52915
all 52960
spec 23 52661 5746
spec 52961 52662 52962
spec 52957 51 52963
subst 52908 52924 52910 52954 52964
subst 52908 52910 52664 52922 52965
s 52663
= 1 52907
+ 52663 0
s 52969
+ 52906 0
s 52971
= 52972 208
add0 52663
law 52974
refl 52970
law 52976
subst 52973 52969 52663 52975 52977
addS 52663 0
law 52979
subst 52908 52970 52967 52978 52980
refl 52904
law 52982
subst 52968 52904 52967 52981 52983
= 52657 208
= 52656 1
* 1 19972
+ 52987 5
+ 1 52988
* 17 52989
+ 29426 17
+ 5 52991
* 127 52992
= 52993 1
* 17 52988
+ 70 52995
* 127 52991
+ 163 52997
= 52998 1
+ 2659 52995
+ 5146 52997
= 53001 52688
= 52997 1
* 17 52987
+ 53004 69
* 127 29426
+ 53006 896
= 53007 1
+ 52661 69
+ 52677 896
= 53010 52686
refl 53009
law 53012
subst 53011 69 19972 19978 53013
= 53007 20090
= 53006 1
* 17 19972
* 1 53017
* 5 52101
= 53019 59
= 52101 1
* 19972 17
spec 29431 17 29432
* 69 17
= 52107 605
refl 53024
law 53026
subst 53025 69 19972 19978 53027
= 1 52107
spec 29453 17 29459
subst 53029 53024 53017 53030 53027
subst 53021 53024 53022 53028 53031
subst 53021 53022 52660 53023 53032
refl 53018
law 53034
subst 53020 53017 52660 53033 53035
* 2659 19972
spec 34809 19972 34810
* 70 19972
* 163 3228
= 53040 33881
refl 53039
law 53042
subst 53041 70 2659 34450 53043
= 1 53040
spec 25757 19972 34819
subst 53045 53039 53004 53046 53043
subst 53016 53039 53037 53044 53047
subst 53016 53037 53018 53038 53048
subst 53016 53018 52661 53036 53049
refl 53005
law 53051
subst 53015 53004 52661 53050 53052
subst 53008 53009 52675 53014 53053
+ 29426 1
* 127 53055
+ 53006 842
= 53056 53057
spec 20103 52987 20104
spec 53058 5 53059
subst 53003 53005 52675 53054 53060
refl 53000
law 53062
subst 53002 52995 52675 53061 53063
+ 1 52997
= 52998 53065
refl 52996
law 53067
subst 53066 70 2659 34450 53068
subst 52999 53000 52681 53064 53069
spec 20103 1 20104
spec 46719 52988 53071
subst 52994 52996 52681 53070 53072
subst 52994 52681 52663 52697 53073
= 52656 842
= 52655 1
+ 52988 1
+ 52991 5
= 53078 1
+ 52987 13
+ 29426 8
+ 5 53055
= 53081 53082
* 17 24713
+ 53084 8
+ 53084 1
+ 5 53086
= 53085 53087
all 53088
spec 34 52987 5746
spec 53089 1 53090
spec 53083 5 53091
+ 52987 8
+ 29426 18
= 53094 53055
refl 53093
law 53096
subst 53095 8 13 16042 53097
+ 52991 1
+ 29426 25
= 53099 53100
+ 53084 5
+ 53102 1
= 53103 53085
all 53104
spec 23 52987 5746
spec 53105 5 53106
spec 53101 1 53107
subst 53079 53093 53080 53098 53108
subst 53079 53080 52989 53092 53109
= 52655 13
= 52654 1
* 5 52670
* 17 19387
= 53114 1
+ 5 52987
spec 16040 52987 16041
* 5 2659
+ 44108 53118
+ 20082 29449
= 53120 1
+ 5 53118
+ 17 29449
= 53123 25
= 29449 1
* 64 17
spec 25741 17 25743
* 59 17
= 28817 605
refl 53128
law 53130
subst 53129 59 64 25750 53131
= 1 28817
spec 84 17 25760
subst 53133 53128 53118 53134 53131
subst 53125 53128 53126 53132 53135
subst 53125 53126 52987 53127 53136
refl 53122
law 53138
subst 53124 53118 52987 53137 53139
+ 1 29449
= 53120 53141
refl 53119
law 53143
subst 53142 44108 5 39507 53144
subst 53121 53122 53116 53140 53145
spec 50965 2659 50966
subst 53115 53119 53116 53146 53147
subst 53115 53116 52988 53117 53148
= 52654 70
refl 946
law 53151
subst 53150 945 52670 52864 53152
subst 53112 53113 52988 53149 53153
refl 947
law 53155
subst 53111 946 52988 53154 53156
subst 53076 53077 52989 53110 53157
refl 948
law 53159
subst 53075 947 52989 53158 53160
subst 52986 52990 52663 53074 53161
refl 949
law 53163
subst 52985 948 52663 53162 53164
subst 52658 52967 52904 52984 53165
subst 52658 52904 52664 52966 53166
subst 52658 52664 951 52903 53167
gen 53168
gen 53169
gen 53170
mp 955 52653 53171
intro 53172
* 41372 5
* 49102 1
s 53175
= 53174 53176
imp 53177 89
all 53178
imp 53179 89
imp 53180 89
all 53181
imp 53182 89
= 58 283
imp 53184 89
all 53185
spec 49800 208 5746
spec 476 1 5746
mp 476 53187 53188
spec 27174 127 27179
+ 208 5
= 53191 17
spec 964 5 5746
+ 6 17
= 53194 1
+ 51 13
+ 183 5
= 1 53197
= 53197 1
+ 17838 5
= 53200 1
+ 51 18
= 53202 267
refl 17868
law 53204
subst 53203 8 13 16042 53205
+ 17838 1
= 53207 17841
spec 17870 5 17871
spec 53208 1 53209
subst 53201 17868 53196 53206 53210
= 53197 13
refl 7
law 53213
subst 53212 6 17596 18531 53214
subst 53199 17867 53196 53211 53215
subst 53198 7 53196 53216 53214
+ 267 5
spec 17870 1 17871
spec 17869 5 53219
= 53194 42
refl 53191
law 53222
subst 53221 208 267 17646 53223
subst 53195 53218 53196 53220 53224
subst 53195 53196 7 53217 53225
subst 53195 7 17 5746 53226
mp 53192 53193 53227
intro 53228
mp 966 53190 53229
mp 1930 53230 5746
mp 3068 53189 53231
* 49934 5
s 52576
= 53233 53234
imp 53235 89
all 53236
imp 53237 89
imp 53238 89
all 53239
imp 53240 89
* 41372 1
* 41371 41371
* 41371 53243
s 53244
= 53242 53245
imp 53246 89
all 53247
= 267 41371
imp 53249 89
all 53250
imp 53251 89
spec 894 923 5746
spec 44435 283 44436
mp 35651 53254 44438
mp 11866 53255 5746
mp 53252 53253 53256
* 284 558
s 53258
* 53259 5
s 52561
= 53260 53261
imp 53262 89
all 53263
imp 53264 89
imp 53265 89
all 53266
imp 53267 89
* 281 49933
* 29945 53269
+ 53270 5
* 49934 53271
= 53272 53234
imp 53273 89
all 53274
imp 53275 89
* 304 41371
* 3658 53277
+ 53278 1
spec 53266 53279 5746
* 41372 53279
* 49102 53278
s 53282
= 53281 53283
spec 53274 53278 5746
= 53272 1
* 41372 53278
+ 53287 53242
* 49934 53270
+ 53289 53233
= 53290 1
+ 53287 53245
* 49933 49933
* 49933 53293
s 53294
+ 53289 53295
= 53296 1
* 1040 53278
s 53298
+ 53287 53299
* 24049 53270
s 53301
+ 53289 53302
= 53303 1
+ 41372 1040
* 53305 53278
s 53306
+ 49934 24049
* 53308 53270
s 53309
* 1 53270
s 53311
= 53310 53312
= 1 49131
= 49131 1
+ 304 183
* 53316 420
s 53317
* 18058 506
s 53319
= 53320 1
+ 41371 1040
s 53322
= 1 53308
+ 49934 1
+ 49933 1
s 53326
= 53325 53327
spec 11 41371 5746
spec 53328 1040 53329
refl 53305
law 53331
subst 53324 53305 53323 53330 53332
= 53320 208
* 18058 1
+ 292 309
= 53335 53336
+ 284 5
* 53338 1
+ 44563 59
= 53339 53340
all 53341
spec 80 304 5746
spec 53342 183 53343
spec 53337 420 53344
refl 53318
law 53346
subst 53334 53317 53322 53345 53347
subst 53321 53323 53305 53333 53348
s 17622
= 49131 53350
s 1615
= 1 18058
addS 304 17
law 53354
refl 53316
law 53356
subst 53353 53316 53352 53355 53357
= 284 208
+ 281 127
= 1 53360
refl 1615
law 53362
subst 53361 1615 142 5746 53363
refl 281
law 53365
subst 53359 142 1615 53364 53366
subst 18131 53352 53316 53358 53367
refl 49102
law 53369
subst 53351 281 53316 53368 53370
subst 53315 53318 53305 53349 53371
subst 53314 49102 53305 53372 53370
refl 53307
law 53374
subst 53313 53305 49102 53373 53375
+ 53287 53298
s 53377
+ 53289 53301
s 53379
= 53380 208
= 1 53309
* 53308 1
* 49934 1
* 24049 1
+ 53384 53385
= 53383 53386
+ 53259 5
* 53388 1
* 53259 1
+ 53390 59
= 53389 53391
all 53392
spec 80 41372 5746
spec 53393 1040 53394
spec 53387 53278 53395
refl 53306
law 53397
subst 53382 53306 53377 53396 53398
refl 53378
law 53400
subst 53381 53377 53306 53399 53401
addS 53287 53298
law 53403
subst 53304 53378 53307 53402 53404
subst 53304 53307 53283 53376 53405
+ 53289 208
= 53296 53407
= 1 53301
= 53301 1
* 183 3658
* 420 53277
* 53411 53412
* 506 53269
* 1 53414
= 53415 53294
* 304 29945
= 1 53417
= 53417 1
* 304 676
* 281 48784
= 53421 292
refl 53420
law 53423
subst 53422 676 420 5746 53424
+ 29426 5146
+ 19972 53426
+ 5 53427
= 1 53421
= 53421 1
+ 5 19972
* 18072 53431
* 18071 51484
= 53433 1
+ 53431 53426
+ 51484 1
+ 17 19984
= 53436 53437
spec 10630 19972 10631
spec 53438 53426 53439
* 51 53431
* 127 53431
+ 53441 53442
* 51 51484
* 142 51484
+ 53444 53445
= 53446 1
+ 53431 53442
+ 51484 53445
= 53449 53436
= 53445 1
+ 5146 29426
spec 19393 29426 19394
* 127 19972
+ 163 53454
* 142 3228
+ 161 53456
= 53457 1
+ 5146 53454
+ 3223 53456
= 53460 19391
= 53456 1
* 5 896
* 17 3100
= 53464 70
refl 53463
law 53466
subst 53465 896 3228 26101 53467
* 5146 17
spec 33941 17 33942
* 163 17
* 161 127
= 53472 605
refl 53471
law 53474
subst 53473 163 5146 19399 53475
= 1 53472
spec 39061 17 39062
subst 53477 53471 53454 53478 53475
subst 53462 53471 53469 53476 53479
subst 53462 53469 53463 53470 53480
subst 53462 53463 29426 53468 53481
refl 53459
law 53483
subst 53461 53454 29426 53482 53484
+ 1 53456
= 53457 53486
refl 53455
law 53488
subst 53487 163 5146 19399 53489
subst 53458 53459 53452 53485 53490
* 142 25
+ 161 2327
= 53492 53493
spec 19568 5 19569
spec 53494 19972 53495
subst 53451 53455 53452 53491 53496
subst 53451 53452 53426 53453 53497
refl 53448
law 53499
subst 53450 53442 53426 53498 53500
+ 1 53445
= 53446 53502
= 53444 1
* 51 19972
+ 401 53505
+ 28779 52178
= 53507 1
+ 5 53505
+ 17 52178
= 53510 25
spec 56 19972 5746
refl 53509
law 53513
subst 53511 53505 19972 53512 53514
+ 1 52178
= 53507 53516
refl 53506
law 53518
subst 53517 401 5 41986 53519
subst 53508 53509 53431 53515 53520
spec 52198 19972 52199
subst 53504 53506 53431 53521 53522
refl 53443
law 53524
subst 53503 53441 53431 53523 53525
subst 53447 53448 53435 53501 53526
spec 41993 53431 41994
subst 53434 53443 53435 53527 53528
subst 53434 53435 53428 53440 53529
* 18072 676
* 18071 48784
= 53532 41991
= 48784 1
* 17838 5
* 18072 17
= 53536 1
+ 401 69
+ 28779 896
= 53539 1
+ 5 69
+ 17 896
= 53542 25
refl 53541
law 53544
subst 53543 69 19972 19978 53545
= 53539 20090
refl 53538
law 53548
subst 53547 401 5 41986 53549
subst 53540 53541 53431 53546 53550
spec 24154 5 24155
subst 53537 53538 53431 53551 53552
= 48784 2659
refl 676
law 53555
subst 53554 183 17838 18578 53556
subst 53534 53535 53431 53553 53557
refl 53531
law 53559
subst 53533 676 53431 53558 53560
* 1 48784
= 53421 53562
subst 53563 304 18072 18125 53424
subst 53430 53531 53432 53561 53564
subst 53430 53432 53428 53530 53565
subst 53429 53420 53428 53566 53424
* 17838 41970
+ 17 3223
* 18072 53569
= 53570 1
+ 19972 29426
+ 41970 53572
+ 3228 53084
+ 53569 53574
= 53575 1
+ 5146 53572
+ 5 53577
+ 3223 53574
+ 17 53579
= 53580 25
= 53579 1
+ 19972 53452
+ 3223 53084
+ 3228 53584
= 53585 19984
refl 53583
law 53587
subst 53586 53452 53426 53453 53588
+ 3223 19984
+ 3228 19391
= 53590 53591
+ 2247 8
+ 2247 1
+ 5 53594
= 53593 53595
all 53596
spec 34 5146 5746
spec 53597 19972 53598
spec 53592 29426 53599
subst 53582 53583 53427 53589 53600
refl 53578
law 53602
subst 53581 53577 53427 53601 53603
+ 53569 1
+ 17 19391
= 53605 53606
spec 10630 5146 10631
spec 53607 53572 53608
subst 53576 53578 53428 53604 53609
* 51 41970
* 17 41970
+ 53611 53612
* 51 53569
* 127 53569
+ 53614 53615
= 53616 1
+ 41970 53612
+ 53569 53615
= 53619 53605
= 53615 1
+ 69 29449
+ 896 29450
= 53623 1
+ 19972 29449
+ 3228 29450
= 53626 19984
refl 53625
law 53628
subst 53627 29449 29426 29463 53629
+ 1 29450
= 53623 53631
refl 53622
law 53633
subst 53632 69 19972 19978 53634
subst 53624 53625 53572 53630 53635
* 127 25
+ 896 842
= 53637 53638
spec 20103 5 20104
spec 53639 5146 53640
subst 53621 53622 53572 53636 53641
refl 53618
law 53643
subst 53620 53612 53572 53642 53644
+ 1 53615
= 53616 53646
= 53614 1
+ 401 52804
* 51 3223
+ 28779 53650
= 53651 1
+ 5 52804
+ 17 53650
= 53654 25
spec 56 5146 5746
refl 53653
law 53657
subst 53655 52804 5146 53656 53658
+ 1 53650
= 53651 53660
refl 53649
law 53662
subst 53661 401 5 41986 53663
subst 53652 53653 41970 53659 53664
spec 52198 5146 52199
subst 53648 53649 41970 53665 53666
refl 53613
law 53668
subst 53647 53611 41970 53667 53669
subst 53617 53618 53573 53645 53670
spec 24154 41970 24155
subst 53571 53613 53573 53671 53672
subst 53571 53573 53428 53610 53673
* 17838 3658
* 18072 29945
= 53676 24152
refl 53675
law 53678
subst 53677 3658 41970 42001 53679
* 1 29945
= 53417 53681
refl 53411
law 53683
subst 53682 183 17838 18578 53684
subst 53419 53675 53568 53680 53685
subst 53419 53568 53428 53674 53686
subst 53419 53428 53420 53567 53687
subst 53419 53420 41371 53425 53688
subst 53418 53411 41371 53689 53684
* 49933 1
= 53691 53294
= 1 53414
= 53414 1
* 420 304
* 53695 41371
* 506 281
* 53697 49933
* 1 49933
= 53698 53699
spec 17663 304 17664
refl 53696
law 53702
subst 53700 53695 41371 53701 53703
= 1 53698
* 53697 1
* 506 292
= 53706 53707
spec 31844 304 31845
spec 53708 41371 53709
subst 53705 53696 53412 53710 53703
subst 53694 53696 53243 53704 53711
refl 53412
law 53713
subst 53693 53412 53243 53712 53714
refl 53244
law 53716
subst 53692 53243 53412 53715 53717
subst 53416 41371 53411 53690 53718
* 29945 1
* 24049 53720
* 53417 3370
= 53721 53722
* 49086 59
* 289 5534
= 53724 53725
all 53726
* 45023 59
* 578 70
= 53728 53729
all 53730
all 53731
spec 902 183 5746
spec 53732 420 53733
spec 53727 3658 53734
spec 53723 53277 53735
subst 53410 53413 53244 53719 53736
refl 53298
law 53738
subst 53409 53298 53244 53737 53739
refl 53292
law 53741
subst 53408 53244 53298 53740 53742
subst 53297 53300 53283 53406 53743
+ 53289 1
= 53290 53745
refl 53288
law 53747
subst 53746 53242 53245 5746 53748
subst 53291 53292 53283 53744 53749
+ 53270 1
* 49934 53751
+ 53289 53384
= 53752 53753
* 53259 8
+ 53260 53390
= 53755 53756
all 53757
spec 74 41372 5746
spec 53758 53278 53759
spec 53754 1 53760
subst 53286 53288 53283 53750 53761
mp 53284 53285 53762
intro 53763
mp 53276 53280 53764
intro 53765
mp 53268 5746 53766
intro 53767
gen 53768
mp 53248 53257 53769
intro 53770
dne 53771
mp 53241 5746 53772
intro 53773
gen 53774
mp 53186 53232 53775
intro 53776
dne 53777
mp 53183 5746 53778
intro 53779
gen 53780
mp 276 5746 53781
intro 53782
dne 53783
intro 53784
intro 53785
intro 53786
intro 53787
gen 53788
gen 53789
gen 53790
gen 53791
mp 944 53173 53792
intro 53793
* 3100 69
= 53795 1
* 127 83
* 127 69
* 142 53798
= 53799 1
* 127 25740
* 161 163
= 1 53802
spec 39061 70 39062
refl 898
law 53805
subst 53803 898 53801 53804 53806
= 53799 2327
= 53798 1
= 1 29464
= 29464 1
= 29464 70
refl 25740
law 53813
subst 53812 70 2659 34450 53814
subst 53811 53118 52987 53137 53815
subst 53810 25740 52987 53816 53814
* 17 64
= 53454 1
= 53463 59
refl 3466
law 53821
subst 53820 69 19972 19978 53822
* 2659 5
spec 34809 5 34810
* 70 5
= 53471 2659
refl 53826
law 53828
subst 53827 70 2659 34450 53829
= 1 53471
spec 25757 5 34819
subst 53831 53826 53818 53832 53829
subst 53819 53826 53824 53830 53833
subst 53819 53824 3466 53825 53834
subst 53819 3466 52987 53823 53835
= 53798 842
refl 83
law 53838
subst 53837 59 64 25750 53839
subst 53809 53818 52987 53836 53840
subst 53809 52987 25740 53817 53841
refl 53797
law 53843
subst 53808 83 25740 53842 53844
subst 53800 53801 898 53807 53845
spec 52115 59 52116
subst 53796 53797 898 53846 53847
gen 53848
gen 53849
gen 53850
gen 53851
mp 903 53794 53852
intro 53853
* 17 52659
s 53855
= 1563 53856
imp 53857 89
all 53858
imp 53859 89
s 59
* 6 53861
= 53862 889
spec 53858 53861 5746
s 64
* 208 53865
* 1 1
* 1 53867
s 53868
= 53866 53869
* 6 5
s 53871
* 17530 53872
= 53873 1
+ 53867 53868
+ 53867 53875
+ 53867 53876
+ 1 53877
+ 1 53878
+ 1 53879
+ 51 53880
+ 51 53881
* 208 208
* 208 53883
s 53884
* 6 6
* 6 53886
s 53887
= 1 53888
= 53888 1
+ 53881 51
+ 887 888
+ 887 53892
+ 887 53893
+ 5 53894
+ 5 53895
+ 5 53896
+ 51 53897
+ 53898 51
= 53899 1
+ 53880 51
+ 51 53901
+ 53897 51
+ 51 53903
= 53904 267
= 53903 1
+ 51 53879
+ 1 53907
spec 22261 53879 22263
+ 53879 51
+ 1 53910
+ 53896 51
+ 5 53912
= 53913 8
= 53912 1
+ 51 53878
+ 1 53916
spec 22261 53878 22263
+ 53878 51
+ 1 53919
+ 53895 51
+ 5 53921
= 53922 8
= 53921 1
+ 51 53877
+ 1 53925
spec 22261 53877 22263
+ 53877 51
+ 1 53928
+ 53894 51
+ 5 53930
= 53931 8
= 53930 1
+ 51 53876
+ 53867 53934
+ 887 267
+ 887 1
+ 51 53937
= 53936 53938
+ 52659 8
+ 52659 1
+ 5 53941
= 53940 53942
all 53943
spec 34 53867 5746
spec 53944 51 53945
spec 53939 53876 53946
+ 53876 51
+ 53867 53948
+ 53893 51
+ 887 53950
= 53951 53937
= 53950 1
+ 51 53875
+ 53867 53954
spec 53939 53875 53946
+ 53875 51
+ 53867 53957
+ 53892 51
+ 887 53959
= 53960 53937
= 53959 1
+ 51 53868
+ 53867 53963
spec 53939 53868 53946
+ 53868 51
+ 53867 53966
+ 888 51
+ 887 53968
= 53969 53937
+ 888 1
+ 1 888
= 53971 53972
spec 15 53868 5746
spec 53973 51 53974
refl 53967
law 53976
subst 53970 53966 53963 53975 53977
+ 53892 1
+ 887 53971
= 53979 53980
+ 52659 5
+ 53982 1
= 53983 53940
all 53984
spec 23 53867 5746
spec 53985 53868 53986
spec 53981 51 53987
subst 53962 53967 53964 53978 53988
subst 53962 53964 53954 53965 53989
refl 53958
law 53991
subst 53961 53957 53954 53990 53992
+ 53893 1
+ 887 53979
= 53994 53995
spec 53985 53875 53986
spec 53996 51 53997
subst 53953 53958 53955 53993 53998
subst 53953 53955 53934 53956 53999
refl 53949
law 54001
subst 53952 53948 53934 54000 54002
+ 53894 1
+ 887 53994
= 54004 54005
spec 53985 53876 53986
spec 54006 51 54007
subst 53933 53949 53935 54003 54008
subst 53933 53935 53925 53947 54009
refl 53929
law 54011
subst 53932 53928 53925 54010 54012
+ 53895 1
+ 5 54004
= 54014 54015
spec 22 53877 16029
spec 54016 51 54017
subst 53924 53929 53926 54013 54018
subst 53924 53926 53916 53927 54019
refl 53920
law 54021
subst 53923 53919 53916 54020 54022
+ 53896 1
+ 5 54014
= 54024 54025
spec 22 53878 16029
spec 54026 51 54027
subst 53915 53920 53917 54023 54028
subst 53915 53917 53907 53918 54029
refl 53911
law 54031
subst 53914 53910 53907 54030 54032
+ 53897 1
+ 5 54024
= 54034 54035
spec 22 53879 16029
spec 54036 51 54037
subst 53906 53911 53908 54033 54038
subst 53906 53908 53881 53909 54039
refl 53902
law 54041
subst 53905 53901 53881 54040 54042
+ 53898 1
+ 51 54034
= 54044 54045
spec 17870 53880 17871
spec 54046 51 54047
subst 53900 53902 53882 54043 54048
s 53881
= 1 53899
+ 53881 0
s 54052
+ 53898 0
s 54054
= 54055 208
add0 53881
law 54057
refl 54053
law 54059
subst 54056 54052 53881 54058 54060
addS 53881 0
law 54062
subst 53900 54053 54050 54061 54063
refl 53891
law 54065
subst 54051 53891 54050 54064 54066
= 53888 208
= 53887 1
+ 1 53867
+ 1 54070
+ 51 54071
* 267 54072
+ 5 887
+ 5 54074
+ 51 54075
* 17596 54076
= 54077 1
+ 1 53876
+ 54072 54079
+ 5 53893
+ 54076 54081
= 54082 1
+ 54071 54079
+ 51 54084
+ 54075 54081
+ 51 54086
= 54087 267
= 54086 1
+ 54070 54079
+ 1 54090
+ 54074 54081
+ 5 54092
= 54093 8
= 54092 1
+ 53867 54079
+ 1 54096
+ 887 54081
+ 5 54098
= 54099 8
+ 887 8
+ 5 53937
= 54101 54102
spec 53944 1 53945
spec 54103 53876 54104
refl 54097
law 54106
subst 54100 54096 53878 54105 54107
+ 54074 1
= 54109 54102
spec 22 53867 16029
spec 54110 54079 54111
subst 54095 54097 53879 54108 54112
refl 54091
law 54114
subst 54094 54090 53879 54113 54115
+ 54075 1
+ 5 54109
= 54117 54118
spec 22 54070 16029
spec 54119 54079 54120
subst 54089 54091 53880 54116 54121
refl 54085
law 54123
subst 54088 54084 53880 54122 54124
+ 54076 1
+ 51 54117
= 54126 54127
spec 17870 54071 17871
spec 54128 54079 54129
subst 54083 54085 53881 54125 54130
* 51 54072
* 1 54072
+ 54132 54133
* 51 54076
* 5 54076
+ 54135 54136
= 54137 1
+ 54072 54133
+ 54076 54136
= 54140 54126
= 54136 1
* 1 54071
+ 52 54143
* 5 54075
+ 44108 54145
= 54146 1
+ 1 54143
+ 5 54145
= 54149 8
= 54145 1
* 1 54070
+ 53867 54152
* 5 54074
+ 887 54154
= 54155 53937
* 5 8
+ 887 59
= 54157 54158
spec 73 1 50986
spec 54159 53867 54160
refl 54153
law 54162
subst 54156 54152 53875 54161 54163
spec 54159 54070 54160
subst 54151 54153 53876 54164 54165
refl 54148
law 54167
subst 54150 54143 53876 54166 54168
+ 1 54145
= 54146 54170
refl 54144
law 54172
subst 54171 52 1 29753 54173
subst 54147 54148 54079 54169 54174
spec 51000 54071 51001
subst 54142 54144 54079 54175 54176
refl 54139
law 54178
subst 54141 54133 54079 54177 54179
+ 1 54136
= 54137 54181
= 54135 1
* 51 54071
+ 24120 54184
* 51 54075
+ 24120 54186
= 54187 1
+ 51 54184
+ 51 54186
= 54190 267
= 54186 1
* 51 54070
+ 55 54193
* 51 54074
+ 401 54195
= 54196 1
+ 1 54193
+ 5 54195
= 54199 8
= 54195 1
* 51 53867
+ 55 54202
* 51 887
+ 401 54204
= 54205 1
+ 1 54202
+ 5 54204
= 54208 8
spec 56 53867 5746
refl 54207
law 54211
subst 54209 54202 53867 54210 54212
+ 1 54204
= 54205 54214
refl 54203
law 54216
subst 54215 55 1 24712 54217
subst 54206 54207 54070 54213 54218
spec 24143 1 24144
spec 24142 53867 54220
subst 54201 54203 54070 54219 54221
refl 54198
law 54223
subst 54200 54193 54070 54222 54224
+ 1 54195
= 54196 54226
refl 54194
law 54228
subst 54227 55 1 24712 54229
subst 54197 54198 54071 54225 54230
spec 24142 54070 54220
subst 54192 54194 54071 54231 54232
refl 54189
law 54234
subst 54191 54184 54071 54233 54235
+ 1 54186
= 54187 54237
refl 54185
law 54239
subst 54238 24120 51 24132 54240
subst 54188 54189 54072 54236 54241
spec 24139 54071 24145
subst 54183 54185 54072 54242 54243
refl 54134
law 54245
subst 54182 54132 54072 54244 54246
subst 54138 54139 54080 54180 54247
spec 17615 54072 17618
subst 54078 54134 54080 54248 54249
subst 54078 54080 53881 54131 54250
* 267 53883
* 17596 53886
= 54253 17613
= 53886 1
* 267 267
* 17596 17596
= 54257 1
+ 267 54070
spec 17869 54070 53219
* 1 267
+ 24137 54261
* 51 17596
* 5 17596
+ 54263 54264
= 54265 1
+ 267 54261
+ 17596 54264
= 54268 17867
= 54264 1
+ 52 53867
+ 44108 887
+ 1 887
= 54272 54273
refl 54271
law 54275
subst 54274 52 1 29753 54276
spec 51000 1 51001
subst 54270 54271 54070 54277 54278
refl 54267
law 54280
subst 54269 54261 54070 54279 54281
+ 1 54264
= 54265 54283
= 54263 1
+ 24120 401
= 54286 1
+ 51 55
+ 51 401
= 54289 267
refl 54288
law 54291
subst 54290 55 1 24712 54292
+ 1 401
= 54286 54294
refl 24138
law 54296
subst 54295 24120 51 24132 54297
subst 54287 54288 267 54293 54298
spec 24139 1 24145
subst 54285 24138 267 54299 54300
refl 54262
law 54302
subst 54284 24137 267 54301 54303
subst 54266 54267 54259 54282 54304
spec 17615 267 17618
subst 54258 54262 54259 54305 54306
subst 54258 54259 54072 54260 54307
* 267 208
* 17596 6
= 54310 17613
refl 54309
law 54312
subst 54311 208 267 17646 54313
* 1 6
= 53886 54315
refl 53883
law 54317
subst 54316 208 267 17646 54318
subst 54255 54309 54256 54314 54319
subst 54255 54256 54072 54308 54320
refl 54252
law 54322
subst 54254 53883 54072 54321 54323
* 1 53886
= 53887 54325
refl 53884
law 54327
subst 54326 208 267 17646 54328
subst 54069 54252 54073 54324 54329
subst 54069 54073 53881 54251 54330
refl 53885
law 54332
subst 54068 53884 53881 54331 54333
subst 53890 54050 53891 54067 54334
subst 53890 53891 53882 54049 54335
subst 53889 53885 53882 54336 54333
+ 51 267
+ 51 54070
* 54338 54339
+ 51 17596
+ 51 54074
* 54341 54342
= 54343 1
+ 1 54079
+ 51 54345
+ 54339 54346
+ 5 54081
+ 51 54348
+ 54342 54349
= 54350 1
+ 54070 54346
+ 51 54352
+ 54074 54349
+ 51 54354
= 54355 267
= 54354 1
+ 53867 54346
+ 1 54358
+ 887 54349
+ 5 54360
= 54361 8
= 54360 1
+ 53867 54345
+ 51 54364
+ 887 54348
+ 51 54366
= 54367 267
= 54366 1
spec 54103 54079 54104
subst 54369 54097 53879 54108 54370
refl 54365
law 54372
subst 54368 54364 53879 54371 54373
spec 53939 54345 53946
subst 54363 54365 53907 54374 54375
refl 54359
law 54377
subst 54362 54358 53907 54376 54378
spec 54110 54346 54111
subst 54357 54359 53908 54379 54380
subst 54357 53908 53881 53909 54381
refl 54353
law 54383
subst 54356 54352 53881 54382 54384
+ 54342 1
+ 51 54109
= 54386 54387
spec 17870 54070 17871
spec 54388 54346 54389
subst 54351 54353 53882 54385 54390
* 51 54339
* 267 54339
+ 54392 54393
* 51 54342
* 17596 54342
+ 54395 54396
= 54397 1
+ 54339 54393
+ 54342 54396
= 54400 54386
= 54396 1
+ 1 53875
+ 54339 54403
+ 5 53892
+ 54342 54405
= 54406 1
+ 54070 54403
+ 51 54408
+ 54074 54405
+ 51 54410
= 54411 267
= 54410 1
+ 53867 54403
+ 1 54414
+ 887 54405
+ 5 54416
= 54417 8
spec 54103 53875 54104
refl 54415
law 54420
subst 54418 54414 54079 54419 54421
spec 54110 54403 54111
subst 54413 54415 54345 54422 54423
refl 54409
law 54425
subst 54412 54408 54345 54424 54426
spec 54388 54403 54389
subst 54407 54409 54346 54427 54428
* 1 54339
+ 54392 54430
* 5 54342
+ 54395 54432
= 54433 1
+ 54339 54430
+ 54342 54432
= 54436 54386
= 54432 1
+ 52 54152
+ 44108 54154
= 54440 1
+ 1 54152
+ 5 54154
= 54443 8
refl 54442
law 54445
subst 54444 54152 53875 54161 54446
+ 1 54154
= 54440 54448
refl 54439
law 54450
subst 54449 52 1 29753 54451
subst 54441 54442 54403 54447 54452
spec 51000 54070 51001
subst 54438 54439 54403 54453 54454
refl 54435
law 54456
subst 54437 54430 54403 54455 54457
+ 1 54432
= 54433 54459
= 54395 1
+ 24120 54193
+ 24120 54195
= 54463 1
+ 51 54193
+ 51 54195
= 54466 267
refl 54465
law 54468
subst 54467 54193 54070 54222 54469
= 54463 54226
refl 54462
law 54472
subst 54471 24120 51 24132 54473
subst 54464 54465 54339 54470 54474
spec 24139 54070 24145
subst 54461 54462 54339 54475 54476
refl 54431
law 54478
subst 54460 54392 54339 54477 54479
subst 54434 54435 54404 54458 54480
spec 17615 54339 17618
subst 54402 54431 54404 54481 54482
subst 54402 54404 54346 54429 54483
refl 54399
law 54485
subst 54401 54393 54346 54484 54486
+ 1 54396
= 54397 54488
refl 54394
law 54490
subst 54489 54392 54339 54477 54491
subst 54398 54399 54347 54487 54492
* 54341 1
+ 55 17613
= 54494 54495
spec 17616 267 17617
spec 54496 54339 54497
subst 54344 54394 54347 54493 54498
subst 54344 54347 53882 54391 54499
* 208 1
s 54501
* 54338 54502
* 54341 53872
= 54504 54494
= 53872 1
+ 54070 51
+ 54074 51
= 54508 1
+ 51 53867
+ 1 54510
spec 22261 53867 22263
+ 53867 51
+ 1 54513
+ 887 51
+ 5 54515
= 54516 8
= 53937 54273
spec 15 53867 5746
spec 54518 51 54519
refl 54514
law 54521
subst 54517 54513 54510 54520 54522
spec 54110 51 54111
subst 54509 54514 54511 54523 54524
subst 54509 54511 54339 54512 54525
s 54070
= 1 54508
+ 54070 0
s 54529
+ 54074 0
s 54531
= 54532 208
add0 54070
law 54534
refl 54530
law 54536
subst 54533 54529 54070 54535 54537
addS 54070 0
law 54539
subst 54509 54530 54527 54538 54540
refl 54507
law 54542
subst 54528 54507 54527 54541 54543
= 53872 208
= 53871 1
* 267 1
* 17596 5
= 54548 1
+ 55 53867
+ 401 887
= 54551 54273
refl 54550
law 54553
subst 54552 55 1 24712 54554
spec 17615 1 17618
subst 54549 54550 54070 54555 54556
= 53871 64
refl 54501
law 54559
subst 54558 208 267 17646 54560
subst 54546 54547 54070 54557 54561
refl 54502
law 54563
subst 54545 54501 54070 54562 54564
subst 54506 54527 54507 54544 54565
subst 54506 54507 54339 54526 54566
refl 54503
law 54568
subst 54505 54502 54339 54567 54569
* 1 53872
= 53873 54571
s 208
= 17530 1
+ 267 51
+ 17596 51
= 54576 1
+ 51 4763
+ 51 17627
= 54579 267
refl 54578
law 54581
subst 54580 4763 267 17626 54582
spec 17869 51 53219
subst 54577 54578 54338 54583 54584
s 267
= 1 54576
+ 267 0
s 54588
+ 17596 0
s 54590
= 54591 208
add0 267
law 54593
refl 54589
law 54595
subst 54592 54588 267 54594 54596
addS 267 0
law 54598
subst 54577 54589 54586 54597 54599
refl 54575
law 54601
subst 54587 54575 54586 54600 54602
= 17530 208
refl 54573
law 54605
subst 54604 208 267 17646 54606
subst 54574 54586 54575 54603 54607
subst 54574 54575 54338 54585 54608
* 54573 54502
refl 54610
law 54611
subst 54572 54573 54338 54609 54612
subst 53874 54503 54340 54570 54613
subst 53874 54340 53882 54500 54614
subst 53874 53882 53885 54337 54615
subst 53870 208 5 37620 54616
mp 53863 53864 54617
intro 54618
mp 53860 5746 54619
intro 54620
gen 54621
mp 211 37613 54622
intro 54623
dne 54624
intro 54625
gen 54626
mp 895 53854 54627
intro 54628
imp 43074 872
imp 271 54630
all 54631
imp 54632 876
imp 54633 89
imp 54634 89
imp 271 54635
imp 54636 89
imp 54637 89
all 54638
imp 54639 89
imp 884 54640
all 54641
imp 2862 872
imp 271 54643
all 54644
imp 54645 215
imp 54646 89
imp 54647 89
imp 271 54648
imp 54649 89
imp 54650 89
all 54651
imp 54652 89
ind 884
= 59 183
imp 54655 89
all 54656
imp 54657 89
imp 2862 54658
imp 271 54659
all 54660
imp 117 89
imp 54661 54662
imp 54663 89
imp 54664 89
imp 476 54665
imp 54666 89
spec 54651 208 5746
mp 476 5746 53188
= 267 0
imp 54670 89
all 54671
imp 54672 89
spec 196 0 5746
spec 7288 1 7289
spec 7287 0 54675
mp 271 54676 5746
mp 2862 54677 5746
mp 54673 54674 54678
intro 54679
dne 54680
intro 54681
intro 54682
gen 54683
mp 54661 5746 54684
mp 117 54685 50298
intro 54686
mp 54664 54669 54687
intro 54688
mp 54667 54668 54689
intro 54690
mp 54653 54654 54691
= 8 281
imp 54693 89
all 54694
imp 54695 89
imp 54696 872
imp 271 54697
all 54698
imp 1087 89
imp 54699 54700
imp 54701 89
imp 54702 89
imp 271 54703
imp 54704 89
imp 54705 89
all 54706
imp 54707 89
* 5 183
= 267 54709
imp 54710 89
all 54711
imp 54712 89
* 17 304
= 59 54714
imp 54715 89
all 54716
imp 54717 89
imp 43074 54718
imp 271 54719
all 54720
= 128 54709
imp 54722 89
all 54723
imp 54724 89
imp 54725 89
imp 54721 54726
imp 54727 89
imp 54728 89
imp 54713 54729
imp 54730 89
spec 54706 54315 5746
spec 627 1 5746
spec 626 6 54733
mp 271 54734 5746
spec 476 5 5746
mp 35969 54735 54736
mp 54713 5746 54737
= 1 183
imp 54739 89
spec 34352 183 34354
imp 911 959
imp 271 54742
spec 54743 1 5746
mp 271 54744 5746
spec 855 17 17528
spec 224 183 52541
mp 43074 54747 5746
mp 54740 54748 5746
mp 321 54746 54749
mp 868 54745 54750
mp 872 54741 54751
mp 54718 5746 54752
intro 54753
= 64 54709
spec 54716 5 5746
= 2659 54714
subst 4901 1 183 5746 7228
= 309 32094
spec 66 183 5746
spec 54759 5 54760
subst 54757 183 1 54758 54761
mp 54755 54756 54762
intro 54763
mp 54718 5746 54764
intro 54765
mp 54740 54754 54766
intro 54767
dne 54768
intro 54769
intro 54770
gen 54771
mp 54721 5746 54772
= 8 54709
imp 54774 89
all 54775
imp 54776 89
spec 29886 1 29887
spec 50456 54315 54778
mp 136 54779 5746
spec 863 1 5746
spec 862 6 54781
mp 35969 54782 54736
mp 54777 54780 54783
mp 54725 54773 54784
intro 54785
mp 54728 54738 54786
intro 54787
mp 54731 54732 54788
intro 54789
intro 54790
mp 136 5746 5746
intro 54792
intro 54793
mp 877 5746 54794
intro 54795
dne 54796
mp 136 54791 54797
intro 54798
mp 875 5746 5746
intro 54800
intro 54801
mp 877 5746 54802
intro 54803
dne 54804
mp 875 54799 54805
intro 54806
mp 878 5746 5746
intro 54808
intro 54809
mp 880 5746 54810
intro 54811
dne 54812
mp 878 54807 54813
intro 54814
mp 880 5746 49669
intro 54816
dne 54817
mp 271 54815 54818
intro 54819
mp 881 54820 5746
mp 54708 5746 54821
intro 54822
gen 54823
mp 883 5746 54824
intro 54825
dne 54826
intro 54827
gen 54828
mp 54642 54692 54829
gen 54830
mp 886 54629 54831
intro 54832
+ 20082 1
= 54834 69
imp 54835 89
all 54836
imp 54837 89
= 25 20082
imp 54839 89
all 54840
imp 54841 89
= 128 19544
imp 54843 89
all 54844
imp 54845 89
+ 19544 1
= 54847 5
imp 54848 89
all 54849
imp 54850 89
imp 54851 136
imp 54846 54852
spec 50457 44108 50458
spec 54853 59 54854
= 5 44108
imp 3115 136
spec 125 5 5746
spec 54857 44108 54858
= 1 20082
refl 44108
law 54861
subst 54860 44108 5 39507 54862
mp 54856 54859 54863
mp 54842 54855 54864
= 54847 163
imp 54866 89
all 54867
imp 54868 89
imp 271 54869
imp 19789 54870
all 19795
spec 18978 5 18979
spec 54872 51 54873
spec 54871 1 54874
mp 34856 54875 34874
mp 271 54876 5746
mp 54838 54865 54877
intro 54878
gen 54879
gen 54880
mp 864 54833 54881
intro 54882
+ 17845 1
= 54884 17627
imp 54885 89
all 54886
imp 54887 89
= 24234 18
imp 54889 89
all 54890
imp 54891 89
imp 54892 2623
all 54893
spec 181 5 5746
spec 54894 1 54895
spec 179 51 54896
= 184 17627
imp 54898 89
all 54899
imp 54900 89
= 54884 183
imp 54902 89
all 54903
imp 54904 89
+ 17847 1
= 54906 304
imp 54907 89
all 54908
imp 54909 89
= 54906 5
imp 54911 89
all 54912
imp 54913 89
imp 19612 54914
imp 54910 54915
+ 18110 1
= 54917 17
imp 54918 89
all 54919
imp 54920 89
= 54917 5
imp 54922 89
all 54923
imp 54924 89
imp 123 54925
imp 54921 54926
all 54927
spec 140 17627 5746
spec 54928 6 54929
spec 54916 4763 54930
= 17627 6
imp 18516 54914
spec 125 17627 5746
spec 54933 6 54934
refl 6
law 54936
subst 54739 6 17596 18531 54937
subst 18516 17596 6 54938 18514
mp 54932 54935 54939
mp 54905 54931 54940
= 7 17627
imp 54942 89
all 54943
imp 54944 89
imp 201 19612
imp 35705 54946
spec 42238 208 42239
spec 54947 4763 54948
mp 188 54949 5746
= 208 4763
spec 40582 4763 40583
subst 17628 4763 267 17626 17644
subst 17624 267 4763 54953 17646
mp 54951 54952 54954
mp 54945 54950 54955
mp 54901 54941 54956
mp 54888 54897 54957
intro 54958
gen 54959
gen 54960
mp 857 54883 54961
intro 54962
= 2327 896
imp 54964 89
all 54965
imp 54966 89
* 127 64
= 54968 69
spec 54965 64 5746
* 142 19972
= 54971 1
* 842 5
* 3006 17
= 54974 2659
refl 54973
law 54976
subst 54975 842 17 5746 54977
= 1 54974
spec 29456 5 33930
subst 54979 54973 54968 54980 54977
subst 54972 54973 69 54978 54981
mp 54969 54970 54982
intro 54983
mp 54967 5746 54984
intro 54985
gen 54986
mp 845 5746 54987
intro 54988
dne 54989
intro 54990
gen 54991
gen 54992
gen 54993
mp 854 54963 54994
intro 54995
= 51 683
imp 54997 89
all 54998
imp 54999 89
imp 55000 89
imp 682 55001
imp 55002 89
imp 42068 55003
imp 419 55004
all 55005
all 55006
imp 55007 42087
imp 55008 89
imp 55009 89
imp 42061 55010
imp 55011 89
imp 55012 89
all 55013
imp 55014 89
spec 839 51 5746
= 678 42128
imp 55017 89
all 55018
imp 55019 89
+ 42133 676
= 51 55021
imp 55022 89
all 55023
imp 55024 89
imp 55025 89
imp 55020 55026
imp 55027 89
imp 42125 55028
imp 419 55029
all 55030
all 55031
imp 55032 42146
imp 55033 89
imp 55034 89
imp 42110 55035
imp 55036 89
spec 55013 51 5746
mp 55032 5746 42251
mp 42110 55039 42219
intro 55040
mp 55034 42220 55041
intro 55042
mp 55037 55038 55043
intro 55044
mp 55015 55016 55045
intro 55046
mp 841 54996 55047
intro 55048
mp 668 5746 28762
spec 42238 1 42239
spec 27176 5 55051
mp 201 55052 5746
mp 219 55053 5746
mp 42224 42225 55054
intro 55055
dne 55056
intro 55057
mp 820 55050 55058
intro 55059
intro 55060
gen 55061
gen 55062
mp 826 55049 55063
intro 55064
imp 553 271
all 55066
imp 663 55067
all 55068
imp 468 271
all 55070
ind 663
imp 40030 469
spec 471 5 5746
spec 55073 1 55074
mp 468 55075 5746
subst 4901 1 51 55076 7228
spec 107 51 5746
subst 271 51 1 55077 55078
intro 55079
gen 55080
mp 55071 55072 55081
= 5 4556
imp 55083 89
imp 3975 55084
imp 55085 89
imp 55086 89
all 55087
imp 55088 89
imp 5145 55089
imp 39551 89
imp 39378 55091
all 55092
spec 615 17 5746
spec 55093 5 55094
spec 55090 1 55095
mp 553 55096 5746
mp 606 5746 5746
intro 55098
intro 55099
mp 608 5746 55100
intro 55101
dne 55102
subst 262 5 605 55103 7810
spec 626 127 54733
imp 3975 271
spec 55106 1 5746
mp 604 5746 5746
intro 55108
intro 55109
mp 608 5746 55110
intro 55111
dne 55112
mp 604 55107 55113
mp 271 55105 55114
mp 907 55115 5746
subst 271 605 5 55104 55116
mp 620 5746 55117
intro 55118
gen 55119
mp 611 55097 55120
intro 55121
dne 55122
intro 55123
gen 55124
intro 55125
gen 55126
mp 55069 55082 55127
intro 55128
gen 55129
mp 666 55065 55130
intro 55131
+ 24120 1
= 55133 69
imp 55134 89
all 55135
imp 55136 89
= 267 24120
imp 55138 89
all 55139
imp 55140 89
= 55133 5
imp 55142 89
all 55143
imp 55144 89
imp 55145 271
imp 55141 55146
spec 7288 24120 7289
spec 55147 59 55148
= 51 24120
imp 29761 271
spec 125 51 5746
spec 55151 24120 55152
= 1 24120
refl 24120
law 55155
subst 55154 24120 51 24132 55156
mp 55150 55153 55157
mp 55141 55149 55158
= 55133 163
imp 55160 89
all 55161
imp 55162 89
imp 271 55163
imp 1021 55164
= 50500 3006
imp 55166 89
all 55167
imp 55168 89
imp 123 55169
imp 907 55170
all 55171
spec 50515 5 50516
spec 55172 51 55173
spec 55165 1 55174
mp 620 55175 5746
mp 271 55176 5746
mp 55137 55159 55177
intro 55178
intro 55179
gen 55180
gen 55181
mp 628 55132 55182
intro 55183
imp 40054 89
= 127 35865
imp 55186 89
imp 2617 55187
imp 55188 89
imp 55189 89
all 55190
imp 55191 89
= 142 17591
imp 55193 89
imp 4234 55194
imp 55195 89
imp 55196 89
all 55197
imp 55198 89
spec 55197 1 5746
= 420 2292
imp 55201 89
all 55202
imp 55203 89
imp 55204 89
imp 2291 55205
imp 55206 89
imp 47820 55207
imp 763 55208
all 55209
all 55210
imp 55211 47844
imp 55212 89
imp 55213 89
imp 47813 55214
imp 55215 89
imp 55216 89
all 55217
imp 55218 89
spec 2615 17 5746
= 561 47867
imp 55221 89
all 55222
imp 55223 89
+ 47872 559
= 283 55225
imp 55226 89
all 55227
imp 55228 89
imp 55229 89
imp 55224 55230
imp 55231 89
imp 1178 55232
imp 557 55233
all 55234
all 55235
imp 55236 47790
imp 55237 89
imp 55238 89
imp 47865 55239
imp 55240 89
spec 55217 5 5746
= 2287 47906
imp 55243 89
all 55244
imp 55245 89
+ 47911 2285
= 420 55247
imp 55248 89
all 55249
imp 55250 89
imp 55251 89
imp 55246 55252
imp 55253 89
imp 47904 55254
imp 42954 55255
= 2555 47923
imp 55257 89
all 55258
imp 55259 89
+ 47928 2553
= 506 55261
imp 55262 89
all 55263
imp 55264 89
imp 55265 89
imp 55260 55266
imp 55267 89
imp 1054 55268
imp 19085 55269
all 55270
spec 55271 5 5746
spec 55256 1 55272
mp 5115 55273 47952
mp 1178 55274 5746
intro 55275
intro 55276
gen 55277
gen 55278
mp 55236 5746 55279
mp 47789 55280 5746
intro 55281
mp 55238 47891 55282
intro 55283
mp 55241 55242 55284
intro 55285
mp 55219 55220 55286
intro 55287
mp 2617 5746 55288
= 423 47971
imp 55290 89
all 55291
imp 55292 89
+ 47976 421
= 127 55294
imp 55295 89
all 55296
imp 55297 89
imp 55298 89
imp 55293 55299
imp 55300 89
spec 48025 35865 48094
mp 47996 55302 5746
= 509 47998
imp 55304 89
all 55305
imp 55306 89
+ 48003 507
= 142 55308
imp 55309 89
all 55310
imp 55311 89
imp 55312 89
imp 55307 55313
imp 55314 89
imp 48110 55315
imp 26387 55316
imp 5115 55233
all 55318
spec 55319 142 5746
spec 55317 1 55320
mp 26383 55321 26400
mp 47789 55322 5746
mp 55301 55303 55323
mp 55186 55289 55324
intro 55325
mp 55189 55200 55326
intro 55327
mp 55199 5746 55328
intro 55329
gen 55330
mp 47791 47798 55331
intro 55332
dne 55333
intro 55334
mp 543 5746 48146
intro 55336
dne 55337
mp 541 55335 55338
intro 55339
mp 525 5746 5746
intro 55341
intro 55342
mp 543 5746 55343
intro 55344
dne 55345
mp 525 55340 55346
intro 55347
mp 544 5746 5746
intro 55349
intro 55350
mp 546 5746 55351
intro 55352
dne 55353
mp 544 55348 55354
intro 55355
mp 546 5746 41883
intro 55357
dne 55358
mp 415 55356 55359
intro 55360
mp 547 55361 5746
mp 55192 5746 55362
intro 55363
gen 55364
mp 549 5746 55365
intro 55366
dne 55367
mp 55185 5746 55368
intro 55369
gen 55370
mp 552 5746 55371
intro 55372
dne 55373
intro 55374
gen 55375
gen 55376
gen 55377
mp 616 55184 55378
intro 55379
imp 359 89
all 55381
+ 998 5
= 55383 17
imp 55384 89
all 55385
imp 55386 89
imp 55387 89
imp 383 55388
imp 55389 89
imp 55390 89
all 55391
imp 55392 89
* 208 5
spec 488 55394 5746
spec 55393 17 55395
imp 391 89
all 55397
imp 55398 89
spec 55397 1 5746
= 55383 283
imp 55401 89
all 55402
imp 55403 89
imp 55404 89
imp 383 55405
imp 55406 89
imp 55407 391
* 924 1
+ 55409 5
= 55410 420
imp 55411 89
all 55412
imp 55413 89
imp 55414 89
imp 41088 55415
imp 55416 89
imp 55417 41097
all 55418
= 352 506
imp 55420 89
all 55421
imp 55422 89
imp 55423 89
imp 341 55424
imp 55425 89
= 506 343
imp 55427 89
all 55428
imp 55429 89
imp 55430 89
imp 341 55431
imp 55432 89
imp 55426 55433
all 55434
all 55435
spec 493 127 5746
spec 55436 17 55437
spec 55419 5 55438
spec 55408 1 55439
mp 359 55440 5746
mp 350 55400 55441
intro 55442
mp 55399 5746 55443
intro 55444
gen 55445
mp 55382 55396 55446
intro 55447
dne 55448
gen 55449
gen 55450
gen 55451
mp 500 55380 55452
intro 55453
mp 341 5746 5746
intro 55455
intro 55456
mp 358 5746 55457
intro 55458
dne 55459
mp 341 5746 55460
mp 356 5746 5746
intro 55462
intro 55463
mp 358 5746 55464
intro 55465
dne 55466
spec 374 1 5746
+ 50403 17
= 55469 42
= 998 371
spec 66 337 5746
spec 55471 1 55472
refl 352
law 55474
subst 55470 351 342 55473 55475
= 1 55469
subst 55477 352 142 5746 55475
subst 14974 352 343 55476 55478
mp 344 55468 55479
intro 55480
mp 376 5746 55481
intro 55482
gen 55483
mp 355 55467 55484
intro 55485
dne 55486
mp 347 55461 55487
intro 55488
intro 55489
gen 55490
gen 55491
gen 55492
gen 55493
mp 494 55454 55494
intro 55495
= 322 183
imp 55497 89
all 55498
imp 55499 89
imp 55500 89
imp 321 55501
imp 55502 89
imp 55503 89
all 55504
imp 55505 89
imp 487 55506
all 55507
= 37625 0
imp 55509 89
all 55510
imp 55511 89
imp 55512 89
imp 37624 55513
imp 55514 89
imp 55515 89
all 55516
imp 55517 89
ind 487
+ 58 0
= 55520 0
imp 55521 89
all 55522
imp 55523 89
imp 55524 89
imp 476 55525
imp 55526 89
spec 55516 0 5746
* 208 0
+ 55529 0
= 55530 0
spec 55522 0 5746
* 6 0
+ 55533 0
= 55534 1
mul0 208
law 55536
add0 55529
law 55538
subst 55535 55529 0 55537 55539
mp 55531 55532 55540
intro 55541
mp 55524 54669 55542
intro 55543
mp 55527 55528 55544
intro 55545
mp 55518 55519 55546
+ 292 5
= 55548 304
imp 55549 89
all 55550
imp 55551 89
imp 55552 89
imp 34963 55553
imp 55554 89
imp 55555 89
all 55556
imp 55557 89
mp 481 5746 5746
intro 55559
intro 55560
mp 483 5746 55561
intro 55562
dne 55563
+ 44563 5
= 55565 281
imp 55566 89
all 55567
imp 55568 89
imp 55569 89
imp 37651 55570
imp 55571 89
imp 55572 89
all 55573
imp 55574 89
= 6 304
imp 55576 89
= 17537 281
imp 55578 89
all 55579
imp 55580 89
+ 292 183
= 55582 304
imp 55583 89
all 55584
imp 55585 89
imp 55586 89
imp 55581 55587
imp 55588 89
spec 55573 6 5746
imp 18513 89
imp 55591 43069
imp 19612 55592
spec 225 6 5746
spec 55593 304 55594
mp 49703 55595 5746
mp 55577 55596 5746
mp 55581 5746 55597
+ 309 6
= 55599 183
spec 55584 1 5746
+ 289 183
= 55602 1
s 322
+ 289 17
s 55605
= 55606 208
refl 55604
law 55608
subst 55607 322 17 5746 55609
addS 309 5
law 55611
subst 55603 55604 183 55610 55612
mp 55600 55601 55613
intro 55614
mp 55586 55598 55615
intro 55616
mp 55589 55590 55617
intro 55618
mp 55575 5746 55619
intro 55620
+ 292 0
= 55622 304
imp 55623 89
all 55624
imp 55625 89
imp 55626 89
imp 35655 55627
imp 55628 89
spec 55573 0 5746
spec 476 127 5746
mp 35655 5746 55631
* 304 208
+ 55633 0
= 55634 183
spec 55624 208 5746
* 281 6
+ 55637 0
= 55638 1
+ 309 304
+ 289 281
= 55641 1
+ 64 1
+ 64 183
= 55643 55644
= 1 281
subst 54739 6 304 5746 54937
subst 55646 304 6 55647 19999
+ 58 6
refl 55649
law 55650
subst 55645 6 304 55648 55651
subst 55642 55599 183 55613 55652
mulS 304 1
law 55654
add0 55633
law 55656
subst 55639 55633 55640 55655 55657
subst 55639 55640 183 55653 55658
mp 55635 55636 55659
intro 55660
mp 55626 55632 55661
intro 55662
mp 55629 55630 55663
intro 55664
mp 55575 5746 55665
intro 55666
mp 55577 55621 55667
intro 55668
dne 55669
mp 55575 5746 55670
intro 55671
gen 55672
mp 480 55564 55673
intro 55674
dne 55675
intro 55676
mp 321 5746 5746
intro 55678
intro 55679
mp 483 5746 55680
intro 55681
dne 55682
mp 321 55677 55683
mp 55558 5746 55684
intro 55685
gen 55686
mp 486 5746 55687
intro 55688
dne 55689
intro 55690
gen 55691
mp 55508 55547 55692
gen 55693
mp 489 55496 55694
intro 55695
gen 35975
mp 477 55696 55697
intro 55698
mp 458 5746 48262
intro 55700
dne 55701
mp 456 48259 55702
intro 55703
mp 443 5746 5746
intro 55705
intro 55706
mp 458 5746 55707
intro 55708
dne 55709
mp 443 55704 55710
intro 55711
mp 459 5746 5746
intro 55713
intro 55714
mp 461 5746 55715
intro 55716
dne 55717
mp 459 55712 55718
intro 55719
mp 461 5746 41883
intro 55721
dne 55722
mp 415 55720 55723
intro 55724
mp 462 55725 5746
mp 29759 5746 55726
intro 55727
gen 55728
mp 464 5746 55729
intro 55730
dne 55731
mp 48191 5746 55732
intro 55733
gen 55734
mp 467 5746 55735
intro 55736
dne 55737
intro 55738
gen 55739
gen 55740
mp 472 55699 55741
intro 55742
+ 998 17
= 55744 283
imp 55745 89
all 55746
imp 55747 89
imp 55748 89
imp 370 55749
imp 55750 89
+ 50540 127
= 55752 420
imp 55753 89
all 55754
imp 55755 89
imp 55756 89
imp 50384 55757
imp 55758 89
= 7 49776
imp 55760 89
all 55761
imp 55762 89
+ 50540 5
= 55764 420
imp 55765 89
all 55766
imp 55767 89
imp 55768 89
imp 55763 55769
imp 55770 89
imp 55771 3115
imp 55759 55772
+ 50552 17
= 55774 506
imp 55775 89
all 55776
imp 55777 89
imp 55778 89
imp 49807 55779
imp 55780 89
= 7 49803
imp 55782 89
all 55783
imp 55784 89
+ 50552 5
= 55786 506
imp 55787 89
all 55788
imp 55789 89
imp 55790 89
imp 55785 55791
imp 55792 89
imp 55793 119
imp 55781 55794
all 55795
= 310 558
imp 55797 89
all 55798
imp 55799 89
imp 55800 89
imp 308 55801
imp 55802 89
= 322 558
imp 55804 89
all 55805
imp 55806 89
imp 55807 89
imp 321 55808
imp 55809 89
imp 55810 119
imp 55803 55811
all 55812
all 55813
spec 334 142 5746
spec 55814 336 55815
spec 55796 5 55816
spec 55773 1 55817
+ 49781 5
= 420 55819
imp 55820 89
all 55821
imp 55822 89
imp 55823 89
imp 55763 55824
imp 55825 89
imp 55826 55771
+ 50574 5
= 55828 506
imp 55829 89
all 55830
imp 55831 89
imp 55832 89
imp 1045 55833
imp 55834 89
imp 1054 55835
all 55836
= 558 343
imp 55838 89
all 55839
imp 55840 89
imp 55841 89
imp 341 55842
imp 55843 89
= 352 558
imp 55845 89
all 55846
imp 55847 89
imp 55848 89
imp 341 55849
imp 55850 89
imp 55844 55851
all 55852
all 55853
spec 363 142 5746
spec 55854 127 55855
spec 55837 17 55856
spec 55827 5 55857
mp 379 55858 5746
mp 55751 55818 55859
spec 55827 1 55857
mp 391 55861 5746
mp 55407 55860 55862
intro 55863
intro 55864
gen 55865
gen 55866
gen 55867
gen 55868
gen 55869
mp 398 55743 55870
intro 55871
mp 349 5746 55457
intro 55873
dne 55874
mp 341 5746 55875
spec 55746 1 5746
= 55469 1
subst 55878 343 142 50328 55476
mp 353 55877 55879
intro 55880
mp 55748 5746 55881
intro 55882
gen 55883
mp 346 50321 55884
intro 55885
dne 55886
mp 356 55876 55887
intro 55888
intro 55889
gen 55890
gen 55891
gen 55892
gen 55893
mp 364 55872 55894
intro 55895
imp 294 89
all 55897
= 290 55605
= 15915 4691
imp 55900 28258
spec 35806 17 35807
spec 55901 289 55902
+ 45023 142
= 55904 1
+ 44563 127
+ 45023 127
= 55906 55907
= 444 284
imp 55909 89
all 55910
imp 55911 89
+ 578 127
= 55913 420
+ 44563 142
= 55915 420
imp 55916 219
imp 55914 55917
imp 42757 55918
+ 767 142
= 55920 506
+ 45380 283
= 55922 506
imp 55923 219
imp 55921 55924
imp 42863 55925
all 55926
= 5575 696
imp 55928 89
all 55929
imp 55930 89
+ 733 283
= 55932 558
+ 45224 17
= 55934 558
imp 55935 219
imp 55933 55936
imp 55931 55937
all 55938
all 55939
+ 697 127
= 55941 724
* 696 1
+ 55943 17
= 55944 724
imp 55945 219
imp 55942 55946
imp 43470 55947
all 55948
all 55949
all 55950
all 35737
spec 302 283 5746
spec 55952 142 55953
spec 55951 17 55954
spec 55940 127 55955
spec 55927 1 55956
spec 55919 5 55957
mp 55912 55958 5746
mp 294 55959 5746
mp 291 55960 5746
mp 123 29801 55961
= 55904 420
= 55906 420
imp 55964 868
imp 55963 55965
imp 8359 55966
+ 767 283
= 55968 506
+ 45380 142
= 55970 506
imp 55971 219
imp 55969 55972
imp 9920 55973
all 55974
+ 733 420
= 55976 558
imp 55977 55936
imp 10019 55978
all 55979
all 55980
spec 55951 127 55954
spec 55981 17 55982
spec 55975 5 55983
spec 55967 1 55984
mp 288 55985 5746
mp 291 55986 5746
mp 294 55987 5746
mp 219 55962 55988
subst 262 5 1 55989 7810
subst 4901 1 5 55990 7228
refl 55605
law 55992
subst 55908 5 1 55991 55993
= 1 55913
refl 293
law 55996
subst 55995 293 283 5746 55997
subst 23021 293 55605 55994 55998
subst 55905 283 55605 55999 5746
mp 55899 55903 56000
mp 26277 5746 56001
intro 56002
gen 56003
mp 55898 5746 56004
intro 56005
dne 56006
mp 37 5746 56007
intro 56008
gen 56009
mp 313 5746 56010
intro 56011
dne 56012
intro 56013
mp 326 5746 5746
intro 56015
intro 56016
mp 328 5746 56017
intro 56018
dne 56019
mp 326 56014 56020
intro 56021
mp 328 5746 55680
intro 56023
dne 56024
mp 321 56022 56025
intro 56026
mp 329 56027 5746
intro 56028
mp 314 5746 5746
intro 56030
intro 56031
mp 316 5746 56032
intro 56033
dne 56034
mp 314 56029 56035
intro 56036
intro 37667
intro 56038
mp 316 5746 56039
intro 56040
dne 56041
mp 308 56037 56042
intro 56043
mp 317 56044 5746
intro 56045
intro 56046
gen 56047
gen 56048
gen 56049
gen 56050
mp 335 55896 56051
intro 56052
s 55904
+ 56054 1
= 56055 55904
imp 56056 89
all 56057
imp 56058 89
spec 196 290 5746
+ 55913 1
= 56061 55904
imp 56062 89
all 56063
imp 56064 89
= 56055 55913
imp 56066 89
all 56067
imp 56068 89
+ 45026 283
s 56070
+ 56071 1
+ 42021 142
= 56072 56073
imp 56074 89
all 56075
imp 56076 89
+ 56073 1
= 56078 5
imp 56079 89
all 56080
imp 56081 89
= 56072 5
imp 56083 89
all 56084
imp 56085 89
imp 56082 56086
imp 56077 56087
* 732 142
+ 56089 420
s 56090
+ 56091 1
= 56092 17
imp 56093 89
all 56094
imp 56095 89
= 56092 5
imp 56097 89
all 56098
imp 56099 89
imp 123 56100
imp 56096 56101
all 56102
s 290
spec 140 56104 5746
spec 56103 293 56105
spec 56088 290 56106
+ 45023 284
+ 56108 1
= 56109 55913
imp 56110 89
all 56111
imp 56112 89
= 56055 56108
imp 56114 89
all 56115
imp 56116 89
+ 45026 501
= 56072 56118
imp 56119 89
all 56120
imp 56121 89
+ 56118 1
= 56123 5
imp 56124 89
all 56125
imp 56126 89
imp 56127 56086
imp 56122 56128
spec 56103 55641 56105
spec 56129 293 56130
+ 45023 281
+ 56132 1
= 56133 56108
imp 56134 89
all 56135
imp 56136 89
= 56055 56132
imp 56138 89
all 56139
imp 56140 89
+ 45026 284
= 56072 56142
imp 56143 89
all 56144
imp 56145 89
+ 56142 1
= 56147 5
imp 56148 89
all 56149
imp 56150 89
imp 56151 56086
imp 56146 56152
+ 289 304
spec 56103 56154 56105
spec 56153 55641 56155
= 56104 56154
= 56054 1
imp 56158 56086
spec 125 56104 5746
spec 56159 56154 56160
= 1 56132
addS 289 127
law 56163
refl 56154
law 56165
subst 56162 56154 56104 56164 56166
mp 56157 56161 56167
mp 56141 56156 56168
+ 45023 1
= 56170 45023
imp 56171 89
all 56172
imp 56173 89
+ 45026 1
= 56175 45026
imp 56176 89
all 56177
imp 56178 89
+ 45026 5
= 56147 56180
imp 56181 89
all 56182
imp 56183 89
imp 18305 56184
imp 56179 56185
+ 56089 1
= 56187 56089
imp 56188 89
all 56189
imp 56190 89
+ 56089 17
+ 56192 1
+ 56089 5
= 56193 56194
imp 56195 89
all 56196
imp 56197 89
imp 123 56198
imp 56191 56199
all 56200
+ 41745 1
= 56202 127
imp 56203 89
all 56204
imp 56205 89
+ 41745 17
+ 56207 1
= 56208 150
imp 56209 89
all 56210
imp 56211 89
imp 123 56212
imp 56206 56213
all 56214
all 56215
spec 159 289 5746
spec 56216 289 56217
spec 56201 304 56218
spec 56186 281 56219
spec 107 289 5746
mp 56174 56220 56221
mp 288 56222 5746
mp 56137 56169 56223
mp 56117 56131 56224
+ 578 1
= 56226 55913
imp 56227 89
all 56228
imp 56229 89
= 56109 578
imp 56231 89
all 56232
imp 56233 89
= 56123 42021
imp 56235 89
all 56236
imp 56237 89
= 42022 5
imp 56239 89
all 56240
imp 56241 89
imp 56242 56127
imp 56238 56243
+ 56089 732
+ 56245 1
= 56246 17
imp 56247 89
all 56248
imp 56249 89
= 56246 5
imp 56251 89
all 56252
imp 56253 89
imp 123 56254
imp 56250 56255
all 56256
spec 140 55641 5746
spec 56257 292 56258
spec 56244 293 56259
* 284 183
+ 56261 1
= 56262 578
imp 56263 89
all 56264
imp 56265 89
= 56109 56261
imp 56267 89
all 56268
imp 56269 89
* 501 304
= 56123 56271
imp 56272 89
all 56273
imp 56274 89
+ 56271 1
= 56276 5
imp 56277 89
all 56278
imp 56279 89
imp 56280 56127
imp 56275 56281
spec 56257 55637 56258
spec 56282 292 56283
= 55641 55637
= 56108 1
imp 56286 56127
spec 125 55641 5746
spec 56287 55637 56288
= 1 56261
mulS 281 5
law 56291
refl 55637
law 56293
subst 56290 55637 55641 56292 56294
mp 56285 56289 56295
mp 56270 56284 56296
= 56276 767
imp 56298 89
all 56299
imp 56300 89
imp 19612 56301
imp 26387 56302
= 1304 732
imp 56304 89
all 56305
imp 56306 89
= 42030 733
imp 56308 89
all 56309
imp 56310 89
imp 123 56311
imp 56307 56312
all 56313
* 696 17
+ 56315 1
= 56316 163
imp 56317 89
all 56318
imp 56319 89
imp 123 56320
imp 18330 56321
all 56322
all 56323
spec 172 281 5746
spec 56324 281 56325
spec 56314 6 56326
spec 56303 1 56327
mp 26383 56328 26400
mp 201 56329 5746
mp 56266 56297 56330
mp 56234 56260 56331
= 293 293
spec 56228 17 5746
mp 56333 56334 55997
intro 56335
mp 56230 56332 56336
mp 56113 56225 56337
mp 56069 56107 56338
= 293 290
= 55913 1
imp 56341 56082
spec 125 293 5746
spec 56342 290 56343
= 1 55904
refl 290
law 56346
subst 56345 290 283 5746 56347
subst 56341 283 290 56348 5746
mp 56340 56344 56349
mp 56065 56339 56350
mp 56059 56060 56351
intro 56352
mp 201 56353 19912
intro 56354
dne 56355
intro 56356
intro 56357
intro 56358
gen 56359
gen 56360
gen 56361
gen 56362
gen 56363
gen 56364
mp 303 56053 56365
intro 56366
imp 4901 89
spec 224 5 52541
mp 219 56369 37388
spec 54857 1 54858
subst 4901 1 5 5746 7228
mp 119 56371 56372
mp 123 5746 56373
intro 56374
mp 56368 56370 56375
intro 56376
gen 56377
gen 56378
mp 280 56367 56379
intro 56380
mp 207 42434 27224
intro 56382
gen 56383
mp 273 56381 56384
intro 56385
= 8 7496
= 13 4691
imp 56388 35331
spec 46 1 5746
spec 45 17 56390
spec 56389 5 56391
mp 252 5746 5746
intro 56393
intro 56394
mp 260 5746 56395
intro 56396
dne 56397
= 7496 18
spec 248 17 5746
subst 5756 18 7496 10615 7223
mp 56399 56400 56401
intro 56402
mp 250 56398 56403
subst 5750 18 7496 10615 56404
mp 56387 56392 56405
intro 56406
gen 56407
gen 56408
gen 56409
mp 266 56386 56410
intro 56411
imp 132 89
= 236 235
= 235 39027
imp 56415 35008
imp 1930 56416
= 39027 236
imp 56418 2841
imp 2623 56419
all 56420
spec 241 5 5746
spec 56421 17 56422
spec 56417 1 56423
imp 54700 911
spec 221 17 5746
spec 56425 5 56426
mp 56413 56427 5746
mp 922 56424 56428
= 1 5104
refl 235
law 56431
subst 56430 235 236 5746 56432
mp 56414 56429 56433
subst 262 5 17 56434 7810
mp 37 5746 56435
intro 56436
= 39027 235
imp 56438 26277
imp 147 56439
* 142 208
= 56441 236
imp 56442 28700
imp 29883 56443
all 56444
spec 241 17 5746
spec 56445 5 56446
spec 56440 1 56447
mp 132 56448 5746
mp 237 56449 5746
mp 37 5746 56450
intro 56451
mp 56413 56437 56452
intro 56453
dne 56454
intro 56455
gen 56456
gen 56457
gen 56458
mp 245 56412 56459
intro 56460
= 54315 0
= 142 143
subst 56463 0 1 27222 15202
subst 10575 128 17 5746 56464
intro 56465
= 55643 0
= 19983 0
imp 56468 206
spec 233 64 5746
spec 56469 1 56470
+ 19972 5
= 56472 1
= 1 54709
mulS 1 5
law 56475
refl 54315
law 56477
subst 56474 54315 55643 56476 56478
subst 56473 54315 0 5746 56479
mp 56467 56471 56480
mp 206 56466 56481
intro 56482
+ 5104 54315
+ 5104 0
= 56484 56485
+ 1 54709
= 56487 17630
= 54709 0
imp 56488 56489
+ 1 54714
= 56491 13
= 54714 5
imp 56492 56493
all 56494
spec 46 54315 5746
spec 56495 0 56496
spec 56490 5104 56497
+ 5079 54709
= 56499 1
* 128 6
* 5732 183
= 56502 1
+ 5079 0
= 1 56504
add0 5104
law 56506
refl 56485
law 56508
subst 56505 56485 5104 56507 56509
subst 19537 5104 5050 5746 19576
subst 20076 5104 56485 56510 56511
= 56502 3659
refl 56501
law 56514
subst 56513 128 17 5746 56515
subst 56503 5050 56485 56512 56516
+ 64 19536
+ 1 56518
= 1 56502
* 4691 17596
* 15587 17838
= 56522 1
+ 1 64
+ 56524 19536
+ 53431 1
+ 5 19983
= 56526 56527
spec 22 64 16029
spec 56528 19536 56529
* 1 17596
+ 56531 19539
* 5 17838
+ 56533 19540
= 56534 1
+ 56524 19539
+ 53431 19540
= 56537 56526
refl 56536
law 56539
subst 56538 19539 19536 19573 56540
+ 1 19540
= 56534 56542
= 56533 1
+ 52 64
+ 44108 19972
= 56546 19973
refl 56545
law 56548
subst 56547 52 1 29753 56549
spec 51000 5 51001
subst 56544 56545 56524 56550 56551
refl 56532
law 56553
subst 56543 56531 56524 56552 56554
subst 56535 56536 56525 56541 56555
* 15587 1
+ 59 2327
= 56557 56558
spec 79 127 51011
spec 56559 17596 56560
subst 56523 56532 56525 56556 56561
subst 56523 56525 56519 56530 56562
* 4691 6
* 15587 183
= 56565 56557
refl 56564
law 56567
subst 56566 6 17596 18531 56568
spec 18107 1 18108
subst 56513 128 4691 56570 56515
subst 56503 56564 56521 56569 56571
subst 56503 56521 56519 56563 56572
subst 56520 56501 56519 56573 56515
+ 19536 56524
+ 3223 142
+ 56576 53431
= 56577 1
+ 64 127
+ 1 56579
+ 5146 56580
+ 19972 142
+ 5 56582
+ 3223 56583
= 56584 1
+ 5146 56579
+ 1 56586
+ 3223 56582
+ 5 56588
= 56589 8
+ 3223 19983
+ 19972 19391
= 56591 56592
spec 53597 64 53598
spec 56593 127 56594
refl 56587
law 56596
subst 56590 56586 56518 56595 56597
spec 53597 1 53598
spec 52693 56579 56599
subst 56585 56587 56519 56598 56600
+ 127 56524
+ 5146 56602
+ 142 53431
+ 3223 56604
= 56605 19391
= 56604 1
+ 127 64
+ 1 56608
+ 142 19972
+ 5 56610
= 56611 8
spec 18107 64 18108
refl 56609
law 56614
subst 56612 56608 56579 56613 56615
spec 24202 64 51298
subst 56607 56609 56580 56616 56617
refl 56603
law 56619
subst 56606 56602 56580 56618 56620
+ 56576 1
+ 3223 143
= 56622 56623
+ 2247 5
+ 56625 1
= 56626 53593
all 56627
spec 23 5146 5746
spec 56628 127 56629
spec 56624 56524 56630
subst 56578 56603 56581 56621 56631
subst 56578 56581 56519 56601 56632
+ 19536 54315
+ 56576 54709
= 56635 56622
= 54709 1
= 54709 59
subst 56638 6 17596 18531 56478
subst 56637 56531 56524 56552 56639
refl 56634
law 56641
subst 56636 54315 56524 56640 56642
= 56499 56487
refl 56484
law 56645
subst 56644 5104 19536 19578 56646
subst 56500 56634 56575 56643 56647
subst 56500 56575 56519 56633 56648
subst 56500 56519 56501 56574 56649
subst 56500 56501 56485 56517 56650
mp 56486 56498 56651
mp 56462 56483 56652
mp 26277 5746 56653
intro 56654
gen 56655
mp 131 5746 56656
intro 56657
dne 56658
intro 56659
intro 56660
gen 56661
gen 56662
gen 56663
mp 242 56461 56664
intro 56665
+ 5 208
= 56667 0
= 208 0
imp 56668 56669
imp 232 56670
all 56671
= 17630 0
imp 56673 667
ind 232
mp 56674 56675 28762
= 9 0
nz 8
law 56678
= 17543 1
+ 17 6
= 1 56681
addS 5 1
law 56683
refl 56667
law 56685
subst 56682 56667 9 56684 56686
subst 56680 56667 0 5746 56687
mp 56677 56679 56688
intro 56689
dne 56690
intro 56691
intro 56692
gen 56693
mp 56672 56676 56694
gen 56695
mp 234 56666 56696
intro 56697
spec 41580 1 41581
mp 123 56699 5746
mp 202 56700 5746
mp 201 55052 56701
mp 219 56702 5746
mp 42224 42225 56703
intro 56704
dne 56705
intro 56706
intro 56707
gen 56708
gen 56709
mp 230 56698 56710
intro 56711
spec 1923 1 5746
= 43195 1
= 1 148
refl 150
law 56716
subst 56715 150 17 5746 56717
subst 2889 17 150 56718 8418
= 43195 143
+ 51 4691
+ 127 208
+ 142 6
= 1 56723
= 56723 1
+ 142 17596
= 56726 1
+ 51 5732
= 56728 267
refl 24198
law 56730
subst 56729 128 4691 56570 56731
spec 18167 1 18170
subst 56727 24198 56721 56732 56733
= 56723 143
refl 56722
law 56736
subst 56735 208 267 17646 56737
subst 56725 24197 56721 56734 56738
subst 56724 56722 56721 56739 56737
+ 18072 1
+ 18071 5
= 56742 1
+ 18071 1
= 56744 18166
spec 17870 127 17871
spec 56745 1 56746
subst 56743 24198 56721 56732 56747
= 43195 13
refl 444
law 56750
subst 56749 304 18072 18125 56751
subst 56714 56741 56721 56748 56752
subst 56714 56721 56722 56740 56753
subst 56720 208 5 37620 56754
subst 56714 150 17 56719 56755
mp 1888 56713 56756
intro 56757
mp 1925 5746 56758
intro 56759
gen 56760
mp 211 42435 56761
intro 56762
dne 56763
mp 1891 5746 56764
intro 56765
= 127 128
subst 56767 0 1 27222 39540
subst 14893 25 5 5746 56768
mp 37 5746 56769
intro 56770
dne 56771
mp 1891 5746 56772
intro 56773
mp 207 56766 56774
intro 56775
dne 56776
mp 1891 5746 56777
intro 56778
gen 56779
mp 122 5746 56780
intro 56781
dne 56782
intro 56783
intro 56784
gen 56785
gen 56786
mp 226 56712 56787
intro 56788
imp 1521 43018
all 56790
imp 221 56791
all 56792
imp 112 89
imp 56794 2862
all 56795
ind 221
mp 112 5746 29898
intro 56798
dne 56799
intro 56800
gen 56801
mp 56796 56797 56802
spec 190 1 5746
spec 189 17 56804
spec 56425 1 5746
imp 1087 35677
spec 190 17 5746
spec 56807 1 56808
mp 136 56809 5746
subst 19594 208 5 37620 56810
mp 1891 5746 56811
intro 56812
mp 876 56806 56813
mp 868 56805 56814
subst 54696 208 5 37620 56815
mp 34883 5746 56816
intro 56817
gen 56818
mp 211 42435 56819
intro 56820
dne 56821
mp 43018 5746 56822
intro 56823
spec 112 6 5746
subst 43074 0 1 27222 56825
mp 43018 5746 56826
intro 56827
mp 207 56824 56828
intro 56829
dne 56830
intro 56831
gen 56832
intro 56833
gen 56834
mp 56793 56803 56835
mp 222 56789 56836
intro 56837
imp 56669 89
= 6 208
imp 56840 89
all 56841
imp 56842 89
imp 56839 56843
imp 213 56844
all 56845
= 0 208
imp 56847 89
all 56848
imp 56849 89
imp 2716 56850
ind 213
dne 38249
intro 56853
mp 56851 56852 56854
= 208 208
spec 56841 1 5746
refl 208
law 56858
mp 56856 56857 56859
intro 56860
intro 56861
intro 56862
gen 56863
mp 56846 56855 56864
mp 214 56838 56865
intro 56866
spec 124 5 28588
subst 262 5 1 5746 7810
mp 4901 56868 56869
mp 219 55053 56870
mp 42224 42225 56871
intro 56872
intro 56873
gen 56874
gen 56875
mp 205 56867 56876
intro 56877
nz 1
law 56879
= 56667 17632
+ 1 6
= 56882 17630
= 6 0
imp 56883 56884
= 21405 13
= 183 5
imp 56886 56887
all 56888
spec 46 208 5746
spec 56889 0 56890
spec 56885 5 56891
= 56681 1
= 1 18517
refl 17632
law 56895
subst 56894 17632 5 18521 56896
subst 53199 5 17632 56897 5746
+ 17 17596
= 56899 1
spec 17842 1 17843
subst 56900 17868 53196 53206 56901
= 56681 25
subst 56903 208 267 17646 56686
subst 56893 22260 53196 56902 56904
subst 56893 53196 7 53217 56905
subst 56893 7 17632 56898 56906
mp 56881 56892 56907
mp 56669 56880 56908
mp 89 5746 56909
intro 56910
gen 56911
mp 194 5746 56912
intro 56913
dne 56914
intro 56915
gen 56916
mp 197 56878 56917
intro 56918
spec 35703 1 5746
= 20191 208
= 1 150
refl 25
law 56923
subst 56922 25 5 5746 56924
subst 262 5 25 56925 7810
= 20191 1
+ 51 42
s 25
= 1 20192
= 20192 1
+ 42 51
+ 10576 51
= 56933 1
+ 1 17838
spec 22261 17 22263
+ 1 17845
+ 5 17847
= 56938 8
refl 56937
law 56940
subst 56939 17845 17838 17850 56941
+ 10576 1
= 56943 15987
spec 22 17 16029
spec 56944 51 56945
subst 56934 56937 56935 56942 56946
subst 56934 56935 56928 56936 56947
s 42
= 1 56933
+ 42 0
s 56951
+ 10576 0
s 56953
= 56954 208
add0 42
law 56956
refl 56952
law 56958
subst 56955 56951 42 56957 56959
addS 42 0
law 56961
subst 56934 56952 56949 56960 56962
refl 56932
law 56964
subst 56950 56932 56949 56963 56965
= 20192 208
refl 56929
law 56968
subst 56967 25 42 36766 56969
subst 56931 56949 56932 56966 56970
subst 56931 56932 56928 56948 56971
subst 56930 56929 56928 56972 56969
+ 18072 5
= 56974 1
+ 51 150
= 56976 267
refl 17841
law 56978
subst 56977 25 42 36766 56979
= 56741 24198
spec 17870 17 17871
spec 56981 1 56982
subst 56975 17841 56928 56980 56983
= 20191 13
refl 184
law 56986
subst 56985 183 17838 18578 56987
subst 56927 53207 56928 56984 56988
subst 56927 56928 56929 56973 56989
subst 56921 25 5 56926 56990
mp 185 56920 56991
intro 56992
mp 35705 5746 56993
intro 56994
gen 56995
mp 122 5746 56996
intro 56997
dne 56998
intro 56999
gen 57000
gen 57001
mp 191 56919 57002
intro 57003
spec 145 1 5746
+ 128 5
= 57006 18
= 24234 128
= 5732 127
imp 57008 57009
= 5735 8
= 5727 5
imp 57011 57012
all 57013
spec 40 128 5746
spec 57014 17 57015
spec 57010 5 57016
+ 5732 17
= 57018 1
+ 1 10576
+ 148 5
= 1 57021
= 57021 1
+ 20520 5
= 57024 1
+ 5 4691
spec 32 127 15991
+ 17 5732
= 57028 25
refl 15987
law 57030
subst 57029 128 4691 56570 57031
+ 20520 1
+ 17 143
= 57033 57034
spec 10630 127 10631
spec 57035 1 57036
subst 57025 15987 57026 57032 57037
subst 57025 57026 57020 57027 57038
= 57021 13
refl 174
law 57041
subst 57040 150 10576 37035 57042
subst 57023 56943 57020 57039 57043
subst 57022 174 57020 57044 57042
+ 4691 5
+ 15587 17
= 57047 1
+ 1 150
+ 5 148
= 57050 8
refl 57049
law 57052
subst 57051 150 10576 37035 57053
+ 15587 1
= 57055 24201
spec 22 127 16029
spec 57056 5 57057
subst 57048 57049 57020 57054 57058
= 57018 42
refl 57006
law 57061
subst 57060 128 4691 56570 57062
subst 57019 57046 57020 57059 57063
subst 57019 57020 174 57045 57064
subst 57019 174 18 5746 57065
mp 57007 57017 57066
mp 129 57005 57067
intro 57068
mp 147 5746 57069
intro 57070
gen 57071
mp 177 5746 57072
intro 57073
dne 57074
intro 57075
gen 57076
gen 57077
gen 57078
mp 182 57004 57079
intro 57080
= 19235 161
imp 57082 89
all 57083
imp 57084 89
= 19488 2465
imp 57086 89
all 57087
imp 57088 89
+ 5146 2327
+ 2465 57090
= 57091 161
spec 57087 57090 5746
+ 3223 64
+ 19364 57094
= 57095 605
= 1 15239
refl 1003
law 57098
subst 57097 1003 142 5746 57099
subst 4212 142 1003 57100 11467
* 15239 5
+ 3223 57102
+ 19364 57103
* 15239 1
= 57104 57105
= 1 5732
refl 128
law 57108
subst 57107 128 17 5746 57109
subst 2889 17 128 57110 8418
= 57104 1
+ 5146 2247
+ 35865 57113
+ 64 57114
* 1003 128
* 15239 5732
= 1 57117
= 57117 1
* 21684 4691
* 21891 15587
= 57121 1
+ 64 5146
+ 35865 2247
+ 57123 57124
+ 19972 3223
+ 421 4651
+ 57126 57127
= 57128 1
+ 5146 57124
+ 64 57130
+ 3223 57127
+ 19972 57132
= 57133 19983
+ 3223 50826
+ 421 19391
= 57135 57136
spec 53597 35865 53598
spec 57137 2247 57138
refl 57131
law 57140
subst 57134 57130 57114 57139 57141
+ 57126 1
= 57143 56592
spec 47185 5146 47186
spec 57144 57124 57145
subst 57129 57131 57115 57142 57146
* 5 4691
* 283 4691
+ 57148 57149
* 17 15587
* 420 15587
+ 57151 57152
= 57153 1
+ 57123 57149
+ 57126 57152
= 57156 57143
= 57152 1
+ 2585 2465
+ 17950 19364
= 57160 1
+ 35865 2465
+ 421 19364
= 57163 50826
refl 57162
law 57165
subst 57164 2465 2247 46104 57166
+ 1 19364
= 57160 57168
refl 57159
law 57170
subst 57169 2585 35865 46148 57171
subst 57161 57162 57124 57167 57172
* 420 8
+ 17950 2785
= 57174 57175
spec 30229 1 30230
spec 57176 127 57177
subst 57158 57159 57124 57173 57178
refl 57155
law 57180
subst 57157 57149 57124 57179 57181
+ 1 57152
= 57153 57183
= 57151 1
+ 59 5146
+ 69 3223
= 57187 19392
refl 57186
law 57189
subst 57188 59 64 25750 57190
spec 72 127 46722
subst 57185 57186 57123 57191 57192
refl 57150
law 57194
subst 57184 57148 57123 57193 57195
subst 57154 57155 57125 57182 57196
* 21891 1
+ 70 2785
= 57198 57199
spec 17791 283 17792
spec 57200 4691 57201
subst 57122 57150 57125 57197 57202
subst 57122 57125 57115 57147 57203
* 21684 128
* 21891 5732
= 57206 57198
refl 57205
law 57208
subst 57207 128 4691 56570 57209
* 1 5732
= 57117 57211
spec 22280 5 22281
refl 57116
law 57214
subst 57212 1003 21684 57213 57215
subst 57119 57205 57120 57210 57216
subst 57119 57120 57115 57204 57217
subst 57118 57116 57115 57218 57215
+ 35865 5146
+ 64 57220
+ 2247 57221
+ 421 3223
+ 19972 57223
+ 4651 57224
= 57225 1
+ 2247 57220
+ 64 57227
+ 4651 57223
+ 19972 57229
= 57230 19983
= 57229 1
+ 2247 5146
+ 35865 57233
+ 4651 3223
+ 421 57235
= 57236 50826
+ 4651 1
+ 1 4651
= 57238 57239
spec 15 2247 5746
spec 57240 5146 57241
refl 57234
law 57243
subst 57237 57233 57113 57242 57244
+ 4651 50826
+ 421 57238
= 57246 57247
+ 24768 8
+ 24768 1
+ 5 57250
= 57249 57251
all 57252
spec 34 2247 5746
spec 57253 35865 57254
spec 57248 5146 57255
subst 57232 57234 57114 57245 57256
refl 57228
law 57258
subst 57231 57227 57114 57257 57259
+ 4651 19983
+ 19972 57238
= 57261 57262
spec 57253 64 57254
spec 57263 57220 57264
subst 57226 57228 57115 57260 57265
* 1003 1
+ 5146 57267
+ 2247 57268
+ 4651 57103
= 57270 57238
= 57103 1
+ 64 35865
+ 5146 57273
+ 19972 421
+ 3223 57275
= 57276 1
+ 5146 35865
+ 64 57278
+ 3223 421
+ 19972 57280
= 57281 19983
spec 19393 35865 19394
refl 57279
law 57284
subst 57282 57278 57220 57283 57285
spec 56593 35865 56594
subst 57277 57279 57221 57286 57287
= 57103 19391
= 57102 1
* 21684 1
* 21891 5
= 57292 1
+ 59 2585
+ 69 17950
= 57295 1
+ 64 2585
+ 19972 17950
= 57298 19983
refl 57297
law 57300
subst 57299 2585 35865 46148 57301
= 57295 37408
refl 57294
law 57304
subst 57303 59 64 25750 57305
subst 57296 57297 57273 57302 57306
spec 57200 1 57201
subst 57293 57294 57273 57307 57308
= 57102 64
refl 57267
law 57311
subst 57310 1003 21684 57213 57312
subst 57290 57291 57273 57309 57313
refl 57268
law 57315
subst 57289 57267 57273 57314 57316
subst 57272 57274 57221 57288 57317
refl 57269
law 57319
subst 57271 57268 57221 57318 57320
+ 1 57103
= 57104 57322
+ 2465 57268
refl 57324
law 57325
subst 57323 2465 2247 46104 57326
subst 57112 57269 57222 57321 57327
subst 57112 57222 57115 57266 57328
subst 57112 57115 57116 57219 57329
subst 57106 128 17 57111 57330
subst 57096 1003 142 57101 57331
mp 57092 57093 57332
intro 57333
mp 57089 5746 57334
intro 57335
gen 57336
mp 131 5746 57337
intro 57338
dne 57339
mp 57085 5746 57340
intro 57341
gen 57342
mp 146 5746 57343
intro 57344
dne 57345
intro 57346
intro 57347
gen 57348
gen 57349
gen 57350
gen 57351
mp 173 57081 57352
intro 57353
+ 1240 1
= 57355 148
imp 57356 89
all 57357
imp 57358 89
+ 2468 1
= 57360 1240
imp 57361 89
all 57362
imp 57363 89
+ 1240 8
= 57365 148
spec 57362 8 5746
+ 2468 18
= 57368 4691
= 57368 15240
= 57368 1
+ 5 39756
+ 1 57372
+ 1003 128
+ 15239 5732
= 1 57375
= 57375 1
+ 21684 4691
+ 21891 15587
= 57379 1
+ 1 39756
+ 5 57381
spec 32 39756 15991
+ 283 4691
+ 5 57384
+ 420 15587
+ 17 57386
= 57387 25
= 57386 1
+ 1 1240
+ 5 2468
= 57391 8
spec 22280 127 22281
refl 57390
law 57394
subst 57392 1240 39756 57393 57395
spec 44868 1 44869
spec 16010 127 57397
subst 57389 57390 57381 57396 57398
refl 57385
law 57400
subst 57388 57384 57381 57399 57401
spec 22328 4691 22329
subst 57380 57385 57382 57402 57403
subst 57380 57382 57373 57383 57404
+ 21684 128
+ 21891 5732
= 57407 22326
refl 57406
law 57409
subst 57408 128 4691 56570 57410
+ 1 5732
= 57375 57412
refl 57374
law 57414
subst 57413 1003 21684 57213 57415
subst 57377 57406 57378 57411 57416
subst 57377 57378 57373 57405 57417
subst 57376 57374 57373 57418 57415
+ 39756 13
+ 142 420
+ 57421 7496
= 57422 1
+ 127 22248
+ 142 22311
= 57425 1
+ 127 21684
+ 1 57427
+ 142 21891
+ 5 57429
= 57430 8
+ 142 25
= 57432 57034
spec 18168 5 18169
spec 57433 283 57434
refl 57428
law 57436
subst 57431 57427 57372 57435 57437
spec 24202 21684 51298
subst 57426 57428 57373 57438 57439
+ 283 13
+ 127 57441
+ 420 7496
+ 142 57443
= 57444 143
= 57443 1
+ 1 1003
+ 5 15239
= 57448 8
refl 57447
law 57450
subst 57449 1003 21684 57213 57451
spec 16010 5 57397
subst 57446 57447 22248 57452 57453
refl 57442
law 57455
subst 57445 57441 22248 57454 57456
+ 57421 1
+ 142 1311
= 57458 57459
spec 18182 283 18183
spec 57460 13 57461
subst 57423 57442 57424 57457 57462
subst 57423 57424 57373 57440 57463
+ 39756 8
+ 57421 18
= 57466 57458
refl 57465
law 57468
subst 57467 8 13 16042 57469
+ 1 18
= 57368 57471
refl 57365
law 57473
subst 57472 1240 39756 57393 57474
subst 57371 57465 57420 57470 57475
subst 57371 57420 57373 57464 57476
subst 57371 57373 57374 57419 57477
subst 57370 128 17 57111 57478
subst 57369 1003 142 57101 57479
mp 57366 57367 57480
intro 57481
mp 57364 5746 57482
intro 57483
gen 57484
mp 131 5746 57485
intro 57486
dne 57487
mp 57359 5746 57488
intro 57489
gen 57490
mp 146 5746 57491
intro 57492
dne 57493
intro 57494
intro 57495
gen 57496
gen 57497
gen 57498
gen 57499
mp 160 57354 57500
intro 57501
= 24200 17
spec 18966 8 5746
+ 283 18
= 57505 1
= 57505 13
= 1 5727
subst 57508 5732 127 5746 49358
subst 3744 127 5732 57509 9067
+ 1 15587
+ 5727 5
= 1 57512
= 57512 1
+ 15581 5
= 57515 1
+ 5 15915
spec 32 142 15991
+ 17 1003
= 57519 25
spec 15284 1 15285
refl 24201
law 57522
subst 57520 143 15915 57521 57523
spec 16020 1 16021
subst 57516 24201 57517 57524 57525
subst 57516 57517 57511 57518 57526
= 57512 13
spec 15284 5 15285
refl 24234
law 57530
subst 57528 5732 15587 57529 57531
subst 57514 57055 57511 57527 57532
subst 57513 24234 57511 57533 57531
+ 142 13
+ 283 7496
= 57536 1
+ 5 5727
= 57538 8
refl 57412
law 57540
subst 57539 5732 15587 57529 57541
spec 16007 5 16013
subst 57537 57412 57511 57542 57543
= 57505 2638
refl 24200
law 57546
subst 57545 8 13 16042 57547
subst 57506 57535 57511 57544 57548
subst 57506 57511 24234 57534 57549
subst 57507 5732 127 57510 57550
subst 57506 128 17 57111 57551
mp 57503 57504 57552
intro 57553
mp 18968 5746 57554
intro 57555
gen 57556
mp 131 5746 57557
intro 57558
dne 57559
mp 2623 5746 57560
intro 57561
gen 57562
mp 131 5746 57563
intro 57564
dne 57565
intro 57566
intro 57567
gen 57568
gen 57569
gen 57570
mp 141 57502 57571
intro 57572
= 17632 1
spec 121 0 5746
= 18517 1
subst 57576 5 1 5746 18521
mp 57574 57575 57577
intro 57578
intro 57579
gen 57580
gen 57581
mp 126 57573 57582
intro 57583
= 4763 208
spec 115 51 5746
= 1 6
subst 57587 208 267 17646 56859
subst 17629 267 208 57588 17626
mp 57585 57586 57589
intro 57590
gen 57591
mp 118 57584 57592
intro 57593
spec 110 1 5746
mp 3 57595 35426
intro 57596
gen 57597
mp 113 57594 57598
intro 57599
= 17630 1
spec 105 0 5746
mp 57601 57602 17636
intro 57603
gen 57604
mp 108 57600 57605
intro 57606
= 32184 0
spec 100 0 5746
mul0 1
law 57610
mp 57608 57609 57611
intro 57612
gen 57613
mp 103 57607 57614
intro 57615
spec 95 1 5746
mp 56 57617 24712
intro 57618
gen 57619
mp 98 57616 57620
intro 57621
spec 90 51 5746
mp 53 57623 29753
intro 57624
gen 57625
mp 93 57622 57626
intro 57627
* 69 208
* 17 236
= 57629 57630
imp 84 57631
all 57632
* 5 32184
= 794 57634
ind 84
= 21513 70
= 1 35936
refl 32184
law 57639
subst 57638 32184 0 57611 57640
refl 35936
law 57642
subst 57637 0 32184 57641 57643
= 1 21513
mul0 5
law 57646
subst 57645 35936 0 57647 57643
subst 8952 35936 57634 57644 57648
mul0 59
law 57650
subst 32223 0 57634 57649 57651
mp 57635 57636 57652
* 896 6
= 57654 1
+ 82 69
+ 3906 896
= 57657 1
+ 83 69
+ 53798 896
= 57660 1
+ 59 5
* 17 57662
+ 69 17
* 127 57664
= 57665 842
= 1 5050
mulS 5 1
law 57668
refl 236
law 57670
subst 57667 236 57662 57669 57671
refl 57663
law 57673
subst 57666 57662 236 57672 57674
= 1 57665
* 127 2875
+ 53798 842
= 57677 57678
spec 20103 59 20104
spec 57679 5 57680
subst 57676 57663 57659 57681 57674
subst 57661 57663 57630 57675 57682
= 57657 20090
refl 57656
law 57685
subst 57684 82 83 5746 57686
subst 57658 57659 57630 57683 57687
mulS 69 1
law 57689
subst 57655 57656 57630 57688 57690
intro 57691
gen 57692
mp 57633 57653 57693
gen 57694
gen 57695
mp 87 57628 57696
intro 57697
* 246 5
= 57699 1
* 1 18
* 5 246
= 57702 1
+ 2659 64
+ 5146 19972
= 57705 1
+ 70 64
+ 163 19972
= 57708 5001
spec 66 1 5746
spec 65 5 57710
refl 57707
law 57712
subst 57709 64 59 57711 57713
= 57705 19973
spec 65 17 57710
refl 57704
law 57717
subst 57715 2659 70 57716 57718
subst 57706 57707 77 57714 57719
* 5 128
+ 5146 59
= 57721 57722
spec 73 17 50986
spec 57723 5 57724
subst 57703 57704 77 57720 57725
* 246 1
* 1 246
= 57727 57728
spec 66 18 5746
spec 57729 1 57730
subst 57700 57701 77 57726 57731
gen 57732
gen 57733
gen 57734
mp 81 57698 57735
intro 57736
* 17 56667
+ 69 235
= 57738 57739
imp 72 57740
all 57741
* 5 17630
+ 59 35936
= 57743 57744
ind 72
* 17 17632
= 57747 1
= 69 1
+ 59 0
+ 69 0
= 57751 2875
refl 57750
law 57753
subst 57752 0 35936 57648 57754
= 1 57751
add0 59
law 57757
subst 57756 57750 59 57758 57754
subst 57749 57750 57744 57755 57759
= 57747 70
refl 57743
law 57762
subst 57761 17630 1 17636 57763
subst 57748 59 57744 57760 57764
mp 57745 57746 57765
* 127 56681
= 57767 1
* 17 9
* 127 17543
= 57770 1
+ 68 17
* 127 18
+ 57773 127
= 57774 1
+ 71 17
+ 896 163
+ 57777 127
= 57778 1
+ 70 17
+ 69 57780
+ 896 19469
= 57782 3069
mulS 17 1
law 57784
subst 56430 235 57780 57785 56432
refl 57781
law 57787
subst 57783 57780 235 57786 57788
+ 57777 1
+ 896 5001
= 57790 57791
+ 27194 1
+ 3100 8
= 57793 57794
all 57795
spec 23 69 5746
spec 57796 70 57797
spec 57792 17 57798
subst 57779 57781 57739 57789 57799
= 57774 4691
refl 57772
law 57802
subst 57801 68 71 5746 57803
subst 57775 57776 57739 57800 57804
mulS 17 8
law 57806
subst 57771 57772 57739 57805 57807
= 57767 842
refl 57738
law 57810
subst 57809 56667 9 56684 57811
subst 57768 57769 57739 57808 57812
intro 57813
gen 57814
mp 57742 57766 57815
gen 57816
gen 57817
mp 75 57737 57818
intro 57819
= 236 55394
imp 65 57821
all 57822
= 32184 48
ind 65
= 35936 1
subst 29853 48 0 29851 29855
subst 57826 0 48 57827 57611
mp 57824 57825 57828
= 5050 1
= 57664 1
+ 64 5
= 1 48921
spec 62 1 5746
spec 61 5 57834
refl 55394
law 57836
subst 57833 55394 57832 57835 57837
= 57664 42
refl 57662
law 57840
subst 57839 59 64 5746 57841
subst 57831 57832 55394 57838 57842
subst 57830 57662 55394 57843 57669
intro 57844
gen 57845
mp 57823 57829 57846
gen 57847
mp 67 57820 57848
intro 57849
* 6 208
+ 236 208
= 57851 57852
imp 61 57853
all 57854
+ 32184 0
= 55529 57856
ind 61
= 55533 1
+ 35936 0
= 1 57860
add0 32184
law 57862
refl 57856
law 57864
subst 57861 57856 32184 57863 57865
subst 8952 32184 57856 57866 57641
subst 57859 0 57856 57867 55537
mp 57857 57858 57868
* 183 6
= 57870 1
+ 676 183
= 57872 1
+ 60 6
+ 69 5
+ 57875 183
= 57876 1
+ 60 5
s 57878
+ 57875 17
s 57880
= 57881 1
+ 57662 1
s 57883
+ 57664 5
s 57885
= 57886 1
+ 57662 208
+ 57664 6
= 57889 56882
refl 57888
law 57891
subst 57890 57662 236 57672 57892
= 1 57889
addS 57662 1
law 57895
subst 57894 57888 57884 57896 57892
subst 57887 57888 57852 57893 57897
= 57881 208
+ 57875 1
+ 2875 5
= 57900 57901
+ 986 1
+ 3069 5
= 57903 57904
all 57905
spec 29 59 5746
spec 57906 1 57907
spec 57902 5 57908
refl 57879
law 57910
subst 57899 57878 57883 57909 57911
subst 57882 57884 57852 57898 57912
addS 60 5
law 57914
subst 57877 57879 57852 57913 57915
= 57872 21405
subst 57917 58 60 5746 55651
subst 57873 57874 57852 57916 57918
mulS 6 1
law 57920
subst 57871 55649 57852 57919 57921
intro 57922
gen 57923
mp 57855 57869 57924
gen 57925
mp 63 57850 57926
intro 57927
* 51 208
= 57929 208
imp 56 57930
all 57931
* 51 0
= 57933 0
ind 56
mul0 51
law 57936
mp 57934 57935 57937
* 51 6
= 57939 1
+ 55 51
+ 401 51
= 57942 1
+ 55 0
s 57944
+ 401 0
s 57946
= 57947 1
subst 40587 55 1 5746 40589
= 57947 208
add0 55
law 57951
refl 57945
law 57953
subst 57950 57944 55 57952 57954
subst 57948 40578 208 57949 57955
addS 55 0
law 57957
subst 57943 57945 208 57956 57958
mulS 51 1
law 57960
subst 57940 57941 208 57959 57961
intro 57962
gen 57963
mp 57932 57938 57964
mp 57 57928 57965
intro 57966
= 44108 1
+ 32184 1
+ 35936 5
= 57970 1
= 57970 13
refl 57969
law 57973
subst 57972 32184 0 57611 57974
subst 57971 2 1 35426 57975
mulS 1 0
law 57977
subst 57968 57969 1 57976 57978
gen 57979
mp 54 57967 57980
intro 57981
* 0 208
= 57983 0
imp 49 57984
all 57985
* 0 0
= 57987 0
ind 49
mul0 0
law 57990
mp 57988 57989 57991
* 0 6
= 57993 1
+ 48 0
+ 29852 0
= 57996 1
add0 48
law 57998
subst 57997 48 0 5746 57999
mulS 0 1
law 58001
subst 57994 57995 0 58000 58002
intro 58003
gen 58004
mp 57986 57992 58005
mp 50 57982 58006
intro 58007
= 128 25
imp 58009 26277
= 143 8
imp 58011 28700
all 58012
spec 40 17 5746
spec 58013 5 58014
spec 58010 1 58015
= 150 1
spec 14 5 17625
subst 10577 13 8 58018 5746
subst 58017 42 8 58019 36766
mp 36 58016 58020
intro 58021
gen 58022
gen 58023
gen 58024
mp 47 58008 58025
intro 58026
+ 17 208
= 58028 56667
imp 58029 37
imp 38 58030
all 58031
= 17632 17630
imp 58033 119
ind 38
subst 57576 17630 1 17636 5746
subst 3115 17632 1 58036 56897
intro 58037
mp 58034 58035 58038
= 56929 9
inj 25 8
law 58041
+ 127 6
= 58043 1
subst 58044 56667 9 56684 5746
= 1 58043
addS 17 1
law 58047
refl 58028
law 58049
subst 58046 58028 56929 58048 58050
subst 56931 58028 9 58045 58051
mp 58040 58042 58052
mp 36 5746 58053
intro 58054
intro 58055
gen 58056
mp 58032 58039 58057
gen 58058
gen 58059
mp 41 58027 58060
intro 58061
+ 127 18
= 58063 1
+ 246 5
= 58065 1
spec 17856 1 17857
= 58065 13
refl 19
law 58069
subst 58068 18 7496 10615 58070
subst 58066 16027 31 58067 58071
= 1 58065
= 253 51539
spec 24236 5 24237
spec 58074 1 58075
subst 58073 19 20 58076 58070
subst 58064 19 31 58072 58077
gen 58078
gen 58079
gen 58080
mp 35 58062 58081
intro 58082
+ 17 13
+ 150 17
= 1 58085
spec 24236 1 24237
spec 10629 5 58087
refl 26
law 58089
subst 58086 26 58084 58088 58090
= 58063 128
refl 20
law 58093
subst 58092 8 13 16042 58094
subst 58064 58084 26 58091 58095
subst 58066 20 26 58096 58076
gen 58097
gen 58098
gen 58099
mp 30 58083 58100
intro 58101
+ 18 208
+ 17 56667
= 58103 58104
imp 21 58105
all 58106
+ 8 0
+ 5 17630
= 58108 58109
ind 21
+ 18 0
= 58112 1
= 18 25
subst 58114 1 17630 21469 32484
add0 8
law 58116
subst 58113 8 58109 58115 58117
mp 58110 58111 58118
+ 246 6
= 58120 1
s 19
s 58065
= 58123 1
s 20
s 58063
= 58126 1
+ 17 9
+ 127 17543
= 58129 128
refl 58128
law 58131
subst 58130 9 56667 56687 58132
= 1 58129
addS 17 8
law 58135
subst 58134 58128 58125 58136 58132
subst 58127 58128 58104 58133 58137
= 58123 208
refl 58122
law 58140
subst 58139 19 20 5746 58141
subst 58124 58125 58104 58138 58142
addS 18 1
law 58144
subst 58121 58122 58104 58143 58145
intro 58146
gen 58147
mp 58107 58119 58148
gen 58149
gen 58150
mp 24 58102 58151
intro 58152
= 56667 53191
imp 14 58154
all 58155
= 17630 2
ind 14
= 1 10503
refl 2
law 58160
subst 58159 2 1 35426 58161
subst 57574 1 2 58162 17636
mp 58157 58158 58163
s 13
= 1 53194
spec 11 1 5746
spec 10 5 58167
subst 58166 53191 58165 58168 53223
= 17543 208
refl 9
law 58171
subst 58170 8 13 5746 58172
subst 56680 58165 53191 58169 58173
subst 56893 9 53191 58174 56684
intro 58175
gen 58176
mp 58156 58164 58177
gen 58178
mp 16 58153 58179
intro 58180
+ 6 208
s 56667
= 58182 58183
imp 10 58184
all 58185
+ 208 0
= 58187 17631
ind 10
+ 6 0
= 58190 1
subst 56840 1 17630 21469 56859
add0 208
law 58193
subst 58191 208 17631 58192 58194
mp 58188 58189 58195
+ 183 6
= 58197 1
s 7
s 53197
= 58200 1
s 9
= 17579 208
refl 58202
law 58204
subst 58203 9 56667 56687 58205
= 58200 208
refl 58199
law 58208
subst 58207 7 9 5746 58209
subst 58201 58202 58183 58206 58210
addS 6 1
law 58212
subst 58198 58199 58183 58211 58213
intro 58214
gen 58215
mp 58186 58196 58216
gen 58217
mp 12 58181 58218
intro 58219
+ 0 208
= 58221 208
imp 3 58222
all 58223
= 15295 0
ind 3
mp 58225 58226 15298
+ 0 6
= 58228 1
s 2
s 10503
= 58231 208
refl 58230
law 58233
subst 58232 2 1 5746 58234
addS 0 1
law 58236
subst 58229 58230 208 58235 58237
intro 58238
gen 58239
mp 58224 58227 58240
mp 4 58220 58241"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 11
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 3
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 2
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 6
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 9
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 11
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 7
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 9
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 7
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 3
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 2
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 17
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take Peanis.Theory.pa part21.rest 7
theorem result22 : part22.passed := by decide +kernel
noncomputable def part23 := take Peanis.Theory.pa part22.rest 3
theorem result23 : part23.passed := by decide +kernel
noncomputable def part24 := take Peanis.Theory.pa part23.rest 9
theorem result24 : part24.passed := by decide +kernel
noncomputable def part25 := take Peanis.Theory.pa part24.rest 1
theorem result25 : part25.passed := by decide +kernel
noncomputable def part26 := take Peanis.Theory.pa part25.rest 1
theorem result26 : part26.passed := by decide +kernel
noncomputable def part27 := take Peanis.Theory.pa part26.rest 2
theorem result27 : part27.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part27.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 11 result3
    (link Peanis.Theory.pa target part3.rest 3 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 4 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 2 result12
    (link Peanis.Theory.pa target part12.rest 6 result13
    (link Peanis.Theory.pa target part13.rest 9 result14
    (link Peanis.Theory.pa target part14.rest 11 result15
    (link Peanis.Theory.pa target part15.rest 7 result16
    (link Peanis.Theory.pa target part16.rest 9 result17
    (link Peanis.Theory.pa target part17.rest 7 result18
    (link Peanis.Theory.pa target part18.rest 3 result19
    (link Peanis.Theory.pa target part19.rest 2 result20
    (link Peanis.Theory.pa target part20.rest 17 result21
    (link Peanis.Theory.pa target part21.rest 7 result22
    (link Peanis.Theory.pa target part22.rest 3 result23
    (link Peanis.Theory.pa target part23.rest 9 result24
    (link Peanis.Theory.pa target part24.rest 1 result25
    (link Peanis.Theory.pa target part25.rest 1 result26
    (link Peanis.Theory.pa target part26.rest 2 result27 bodyOk))))))))))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False))) → (((n2 = 0) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n3) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = n2) → False)) → False) → (n4 = 0)) → ((((∀ n8 : Nat, (((n2 + n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n2 + n8) = n3) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n3) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n3) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n3) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n2) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n2) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n4) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n0)))) → False)) → False) → ((∀ n8 : Nat, ((((((∀ n9 : Nat, (((n0 + n9) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n4 = 0) → (n5 = 0)) → (((((∀ n9 : Nat, (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n5) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n9 * n8) = n4) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n0) → False)) → False) → (((n4 = 0) → False) → (((∀ n9 : Nat, (((n0 * n9) = n8) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n0)))) → False)) → False) → False) → (n5 = 0)) → False)) → False) → ((((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n0)))) → False)) → False) → ((∀ n8 : Nat, ((((((∀ n9 : Nat, (((n0 + n9) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → (((((n2 = 0) → (n6 = 0)) → (((((∀ n9 : Nat, (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n9 * n8) = n2) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n9 : Nat, (((n0 * n9) = n8) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n0)))) → False)) → False) → False) → (n6 = 0)) → False)) → False) → ((((((∀ n8 : Nat, (((n6 + n8) = n1) → False)) → False) → ((n6 + n7) = n1)) → ((((∀ n8 : Nat, (((n1 + n8) = n6) → False)) → False) → (n7 = 0)) → False)) → False) → (n5 = n7))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → ((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n2 + n4) = n3)))) → (((n2 = 0) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n3) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n3)))))))) → ((((∃ n8 : Nat, (((Nat.succ n3) + n8) = n2)) → (n4 = 0)) ∧ ((∃ n8 : Nat, ((n2 + n8) = n3)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n2 + n8) = n3) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n3)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n3) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n3) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n2)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n2) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n4) = n9))))))))))) → (((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n0))))) → (∃ n8 : Nat, (((∃ n9 : Nat, ((n0 + n9) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n4 = 0) → (n5 = 0)) ∧ ((∃ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n5)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n5) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n9)))))))) ∧ ((n9 * n8) = n4))) ∧ ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n0)) → (((n4 = 0) → False) → ((∃ n9 : Nat, ((n0 * n9) = n8)) → False)))))))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n0))))) → False) → (n5 = 0))) → (((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n0))))) → (∃ n8 : Nat, (((∃ n9 : Nat, ((n0 + n9) = (Nat.succ 0))) → (n6 = 0)) ∧ (((n2 = 0) → (n6 = 0)) ∧ ((∃ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ ((n9 * n8) = n2))) ∧ ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n0)) → (((n2 = 0) → False) → ((∃ n9 : Nat, ((n0 * n9) = n8)) → False)))))))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n0))))) → False) → (n6 = 0))) → ((((∃ n8 : Nat, ((n6 + n8) = n1)) → ((n6 + n7) = n1)) ∧ ((∃ n8 : Nat, ((n1 + n8) = n6)) → (n7 = 0))) → (n5 = n7))))))))))))))))) :=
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
