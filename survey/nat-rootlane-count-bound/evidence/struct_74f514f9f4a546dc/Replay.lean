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
= 0 1
bot
imp 2 3
v n3
s 5
v n0
+ 6 7
= 8 0
imp 9 3
all 10
imp 11 3
s 1
+ 13 7
v n1
* 13 15
s 16
= 14 17
imp 18 3
all 19
imp 20 3
* 7 17
+ 22 1
= 0 23
imp 24 3
all 25
imp 26 3
imp 27 3
imp 21 28
imp 29 3
s 0
+ 31 7
v n10
v n9
+ 33 34
= 32 35
imp 36 3
all 37
imp 38 3
s 15
+ 40 7
* 31 5
s 42
= 41 43
imp 44 3
all 45
imp 46 3
v n4
* 7 43
+ 49 15
= 48 50
imp 51 3
all 52
imp 53 3
imp 54 3
imp 47 55
imp 56 3
s 13
+ 58 7
= 59 0
imp 60 3
all 61
imp 62 3
* 15 7
= 64 5
imp 65 3
all 66
imp 67 3
= 7 13
imp 69 3
= 7 0
imp 70 71
imp 68 72
all 73
imp 74 3
imp 63 75
imp 76 3
s 40
+ 78 7
s 31
* 80 5
s 81
= 79 82
imp 83 3
all 84
imp 85 3
* 7 82
+ 87 40
= 48 88
imp 89 3
all 90
imp 91 3
imp 92 3
imp 86 93
imp 94 3
imp 77 95
imp 77 3
= 41 82
imp 98 3
all 99
imp 100 3
+ 87 15
= 48 102
imp 103 3
all 104
imp 105 3
imp 106 3
imp 101 107
imp 108 3
imp 97 109
imp 110 3
imp 96 111
imp 112 3
imp 57 113
imp 39 114
all 115
all 116
v n6
s 118
+ 119 7
v n8
v n7
+ 121 122
s 123
* 124 15
s 125
= 120 126
imp 127 3
all 128
imp 129 3
* 7 126
+ 131 118
= 0 132
imp 133 3
all 134
imp 135 3
imp 136 3
imp 130 137
imp 138 3
imp 139 3
imp 117 140
imp 141 3
imp 142 3
imp 30 143
imp 144 3
imp 145 3
all 146
imp 147 3
imp 148 3
all 149
imp 150 3
= 32 33
imp 152 3
all 153
imp 154 3
imp 155 114
all 156
all 157
v n5
s 159
+ 160 7
s 121
* 162 15
s 163
= 161 164
imp 165 3
all 166
imp 167 3
* 7 164
+ 169 159
= 0 170
imp 171 3
all 172
imp 173 3
imp 174 3
imp 168 175
imp 176 3
imp 177 3
imp 158 178
imp 179 3
imp 180 3
imp 30 181
imp 182 3
imp 183 3
all 184
imp 185 3
imp 186 3
all 187
imp 188 3
v n11
= 32 190
imp 191 3
all 192
imp 193 3
v n12
= 64 195
imp 196 3
all 197
imp 198 3
imp 68 69
imp 199 200
all 201
imp 202 95
imp 202 3
imp 204 109
imp 205 3
imp 203 206
imp 207 3
imp 57 208
imp 194 209
all 210
all 211
s 48
+ 213 7
s 34
* 215 15
s 216
= 214 217
imp 218 3
all 219
imp 220 3
* 7 217
+ 222 48
= 0 223
imp 224 3
all 225
imp 226 3
imp 227 3
imp 221 228
imp 229 3
imp 230 3
imp 212 231
imp 232 3
imp 233 3
imp 30 234
imp 235 3
imp 236 3
all 237
imp 238 3
imp 239 3
all 240
imp 241 3
= 118 1
= 7 1
imp 243 244
= 14 122
imp 246 3
all 247
imp 248 3
= 41 121
imp 250 3
all 251
imp 252 3
* 122 15
+ 254 7
= 255 159
imp 256 3
imp 253 257
imp 258 3
imp 259 3
all 260
imp 261 3
imp 249 262
imp 263 3
imp 245 264
imp 265 3
+ 48 7
+ 15 13
* 0 268
+ 5 269
= 267 270
imp 271 3
all 272
imp 273 3
imp 266 274
imp 242 275
imp 189 276
imp 151 277
all 278
all 279
all 280
all 281
imp 12 282
imp 4 283
all 284
all 285
all 286"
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
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
+ 51 1
* 51 5
s 222
= 221 223
imp 224 89
all 225
imp 226 89
* 1 223
+ 228 0
= 17 229
imp 230 89
all 231
imp 232 89
imp 233 89
imp 227 234
imp 235 89
= 174 0
imp 237 89
all 238
imp 239 89
* 173 117
s 241
= 7 242
imp 243 89
all 244
imp 245 89
* 1 242
+ 247 5
= 132 248
imp 249 89
all 250
imp 251 89
imp 252 89
imp 246 253
imp 254 89
v n6
= 59 256
imp 257 89
all 258
imp 259 89
= 59 117
imp 261 89
all 262
imp 263 89
= 1 51
imp 264 265
imp 260 266
all 267
s 6
+ 269 1
s 173
* 271 117
s 272
= 270 273
imp 274 89
all 275
imp 276 89
* 1 273
+ 278 6
= 132 279
imp 280 89
all 281
imp 282 89
imp 283 89
imp 277 284
imp 285 89
imp 268 286
imp 268 89
= 7 273
imp 289 89
all 290
imp 291 89
+ 278 5
= 132 293
imp 294 89
all 295
imp 296 89
imp 297 89
imp 292 298
imp 299 89
imp 288 300
imp 301 89
imp 287 302
imp 303 89
imp 255 304
imp 240 305
all 306
all 307
imp 236 89
imp 308 309
imp 310 89
imp 311 89
imp 236 312
imp 313 89
imp 314 89
all 315
imp 316 89
imp 317 89
all 318
imp 319 89
all 320
= 221 6
imp 322 89
all 323
imp 324 89
all 325
= 221 17
imp 327 89
all 328
imp 329 89
= 221 5
imp 331 89
all 332
imp 333 89
= 221 69
imp 335 89
all 336
imp 337 89
imp 334 338
imp 330 339
all 340
all 341
* 117 1
= 343 17
imp 344 89
all 345
imp 346 89
= 343 69
imp 348 89
all 349
imp 350 89
imp 347 351
all 352
all 353
all 354
imp 178 113
all 356
all 357
= 25 69
imp 359 89
all 360
imp 361 89
imp 334 362
all 363
all 364
= 8 117
imp 366 89
all 367
imp 368 89
= 59 17
imp 370 89
all 371
imp 372 89
imp 369 373
imp 334 374
all 375
imp 126 89
imp 376 377
imp 378 89
imp 379 89
imp 334 380
imp 381 89
imp 382 89
all 383
imp 384 89
all 385
all 386
s 117
= 7 388
imp 389 89
all 390
imp 391 89
* 388 1
+ 393 5
= 394 17
imp 395 89
all 396
imp 397 89
imp 398 89
imp 392 399
imp 400 89
imp 401 89
all 402
imp 403 89
all 404
all 405
* 242 1
+ 407 5
= 408 132
imp 409 89
all 410
imp 411 89
imp 412 89
imp 246 413
imp 414 89
imp 415 255
all 416
all 417
all 418
all 419
imp 255 89
all 421
imp 422 89
all 423
all 424
all 425
imp 334 202
all 427
* 5 5
* 5 429
s 430
= 58 431
imp 432 89
all 433
imp 434 89
imp 334 435
all 436
* 117 17
* 438 59
* 153 70
= 439 440
all 441
all 442
all 443
all 444
= 221 132
imp 446 89
all 447
imp 448 89
= 8 132
imp 450 89
all 451
imp 452 89
v n5
= 59 454
imp 455 89
all 456
imp 457 89
imp 453 458
imp 334 459
all 460
= 25 117
imp 462 89
all 463
imp 464 89
= 7 17
imp 466 89
all 467
imp 468 89
* 173 454
s 470
* 471 5
* 388 454
s 473
* 474 1
s 475
= 472 476
imp 477 89
all 478
imp 479 89
imp 480 89
all 481
imp 482 89
imp 469 483
imp 465 484
imp 461 485
imp 449 486
all 487
all 488
all 489
all 490
s 70
* 5 492
+ 493 1
* 17 494
s 495
s 69
* 497 492
= 496 498
all 499
all 500
all 501
imp 209 264
imp 334 503
all 504
= 7 117
imp 506 89
all 507
imp 508 89
* 6 132
s 510
* 511 1
* 388 132
s 513
* 514 17
s 515
= 512 516
imp 517 89
all 518
imp 519 89
imp 509 520
all 521
imp 522 89
all 523
imp 524 89
imp 505 525
imp 330 526
all 527
all 528
s 393
+ 438 5
* 530 531
+ 17 532
* 1 531
+ 534 17
* 535 388
+ 536 5
= 533 537
all 538
all 539
all 540
all 541
= 174 514
imp 543 89
all 544
imp 545 89
* 1 514
+ 547 17
= 454 548
imp 549 89
all 550
imp 551 89
imp 552 89
imp 546 553
imp 554 89
* 514 1
= 556 5
imp 557 89
all 558
imp 559 89
+ 454 5
= 561 548
imp 562 89
all 563
imp 564 89
imp 565 89
imp 546 566
imp 567 89
imp 560 568
imp 555 569
all 570
all 571
all 572
all 573
all 574
= 221 117
imp 576 89
all 577
imp 578 89
= 59 132
imp 580 89
all 581
imp 582 89
imp 369 583
imp 334 584
all 585
= 5 548
imp 587 89
all 588
imp 589 89
imp 590 89
imp 546 591
imp 592 89
= 174 454
imp 594 89
all 595
imp 596 89
* 173 256
s 598
= 7 599
imp 600 89
all 601
imp 602 89
v n7
* 1 599
+ 605 5
= 604 606
imp 607 89
all 608
imp 609 89
imp 610 89
imp 603 611
imp 612 89
= 117 606
imp 614 89
all 615
imp 616 89
imp 617 89
imp 603 618
imp 619 89
imp 613 620
imp 597 621
all 622
all 623
imp 624 89
imp 593 625
imp 626 89
imp 627 89
all 628
imp 629 89
imp 369 630
imp 586 631
imp 579 632
all 633
all 634
all 635
all 636
imp 255 453
all 638
all 639
all 640
all 641
imp 205 469
all 643
all 644
s 132
+ 646 1
s 454
= 647 648
imp 649 89
all 650
imp 651 89
* 646 5
+ 653 117
= 654 454
* 646 1
+ 656 17
= 657 454
imp 658 209
imp 655 659
imp 652 660
all 661
all 662
all 663
all 664
all 665
all 666
= 174 388
imp 668 89
all 669
imp 670 89
+ 393 17
= 672 132
imp 673 89
all 674
imp 675 89
imp 676 89
imp 671 677
imp 678 89
= 394 132
imp 680 89
all 681
imp 682 89
imp 683 89
imp 392 684
imp 685 89
imp 686 109
imp 679 687
all 688
all 689
all 690
all 691
imp 255 415
all 693
all 694
all 695
all 696
= 7 514
imp 698 89
all 699
imp 700 89
+ 547 5
= 454 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 701 707
imp 708 89
imp 709 109
imp 555 710
all 711
all 712
all 713
all 714
all 715
= 133 5
imp 717 89
all 718
imp 719 89
* 173 132
s 721
= 7 722
imp 723 89
all 724
imp 725 89
* 1 722
+ 727 5
= 117 728
imp 729 89
all 730
imp 731 89
imp 732 89
imp 726 733
imp 734 89
imp 613 735
imp 597 736
all 737
all 738
imp 739 89
all 740
imp 741 89
imp 720 742
imp 376 743
imp 334 744
all 745
all 746
all 747
all 748
+ 388 1
s 653
= 750 751
imp 752 89
all 753
imp 754 89
* 1 751
+ 756 117
= 17 757
imp 758 89
all 759
imp 760 89
imp 761 89
imp 755 762
imp 763 89
= 174 256
imp 765 89
all 766
imp 767 89
* 173 604
s 769
= 7 770
imp 771 89
all 772
imp 773 89
v n8
* 1 770
+ 776 5
= 775 777
imp 778 89
all 779
imp 780 89
imp 781 89
imp 774 782
imp 783 89
imp 784 255
imp 768 785
all 786
all 787
imp 788 89
imp 764 789
imp 790 89
imp 791 89
all 792
imp 793 89
imp 794 89
all 795
imp 796 89
all 797
all 798
all 799
all 800
* 173 775
s 802
= 7 803
imp 804 89
all 805
imp 806 89
v n9
* 1 803
+ 809 5
= 808 810
imp 811 89
all 812
imp 813 89
imp 814 89
imp 807 815
imp 816 89
imp 817 613
imp 597 818
all 819
all 820
= 174 117
imp 822 89
all 823
imp 824 89
= 454 728
imp 826 89
all 827
imp 828 89
imp 829 89
imp 726 830
imp 831 89
imp 832 613
imp 825 833
imp 821 834
all 835
all 836
all 837
all 838
all 839
all 840
all 841
= 59 775
imp 843 89
all 844
imp 845 89
imp 846 266
all 847
imp 848 286
imp 848 89
imp 850 300
imp 851 89
imp 849 852
imp 853 89
imp 255 854
imp 768 855
all 856
all 857
imp 764 89
imp 858 859
imp 860 89
imp 861 89
imp 236 862
imp 863 89
imp 864 89
all 865
imp 866 89
imp 867 89
all 868
imp 869 89
imp 583 266
all 871
imp 872 89
s 256
= 174 874
imp 875 89
all 876
imp 877 89
imp 878 855
all 879
all 880
s 646
* 882 5
s 883
= 750 884
imp 885 89
all 886
imp 887 89
* 1 884
+ 889 117
= 17 890
imp 891 89
all 892
imp 893 89
imp 894 89
imp 888 895
imp 896 89
imp 897 89
imp 881 898
imp 899 89
imp 900 89
imp 236 901
imp 902 89
imp 903 89
all 904
imp 905 89
imp 906 89
all 907
imp 908 89
imp 873 909
imp 870 910
all 911
all 912
all 913
s 388
+ 915 1
= 916 884
imp 917 89
all 918
imp 919 89
+ 889 388
= 17 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 920 926
imp 927 89
imp 928 89
imp 881 929
imp 930 89
imp 931 89
imp 236 932
imp 933 89
imp 934 89
all 935
imp 936 89
imp 937 89
all 938
imp 939 89
imp 872 940
imp 870 941
all 942
all 943
all 944
imp 870 89
all 946
imp 947 89
all 948
all 949
s 51
+ 951 1
= 952 17
imp 953 89
all 954
imp 955 89
imp 265 89
= 1 17
imp 957 958
imp 264 959
all 960
imp 961 89
imp 956 962
imp 963 89
imp 964 286
imp 964 89
imp 966 300
imp 967 89
imp 965 968
imp 969 89
imp 255 970
imp 240 971
all 972
all 973
= 750 223
imp 975 89
all 976
imp 977 89
+ 228 117
= 17 979
imp 980 89
all 981
imp 982 89
imp 983 89
imp 978 984
imp 985 89
imp 986 89
imp 974 987
imp 988 89
imp 989 89
imp 236 990
imp 991 89
imp 992 89
all 993
imp 994 89
imp 995 89
all 996
imp 997 89
imp 998 196
all 999
imp 878 971
all 1001
all 1002
imp 1003 898
imp 1004 89
imp 1005 89
imp 236 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
= 174 604
imp 1015 89
all 1016
imp 1017 89
imp 1018 971
all 1019
all 1020
* 648 5
s 1022
= 750 1023
imp 1024 89
all 1025
imp 1026 89
* 1 1023
+ 1028 117
= 17 1029
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
imp 1027 1034
imp 1035 89
imp 1036 89
imp 1021 1037
imp 1038 89
imp 1039 89
imp 236 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
all 1046
imp 1047 89
= 952 117
imp 1049 89
all 1050
imp 1051 89
= 1 117
imp 957 1053
imp 583 1054
all 1055
imp 1056 89
imp 1052 1057
imp 1058 89
imp 1059 199
imp 1059 89
imp 1061 109
imp 1062 89
imp 1060 1063
imp 1064 89
imp 1065 89
imp 1048 1066
imp 1067 89
imp 1068 89
all 1069
imp 1070 89
imp 1014 1071
all 1072
all 1073
= 647 1023
imp 1075 89
all 1076
imp 1077 89
+ 1028 132
= 17 1079
imp 1080 89
all 1081
imp 1082 89
imp 1083 89
imp 1078 1084
imp 1085 89
imp 1086 89
imp 1021 1087
imp 1088 89
imp 1089 89
imp 236 1090
imp 1091 89
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
all 1096
imp 1097 89
imp 1048 109
imp 1098 1099
all 1100
all 1101
all 1102
= 59 604
imp 1104 89
all 1105
imp 1106 89
imp 1107 266
all 1108
imp 1109 286
imp 1109 89
imp 1111 300
imp 1112 89
imp 1110 1113
imp 1114 89
imp 255 1115
imp 240 1116
all 1117
all 1118
imp 1119 987
imp 1120 89
imp 1121 89
imp 236 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
all 1128
imp 1129 89
imp 1130 196
all 1131
all 1132
= 59 808
imp 1134 89
all 1135
imp 1136 89
imp 1137 266
all 1138
imp 1139 286
imp 1139 89
imp 1141 300
imp 1142 89
imp 1140 1143
imp 1144 89
imp 255 1145
imp 1018 1146
all 1147
all 1148
imp 1149 1037
imp 1150 89
imp 1151 89
imp 236 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
all 1158
imp 1159 89
imp 583 265
imp 458 1161
all 1162
imp 1163 199
imp 1163 89
imp 1165 109
imp 1166 89
imp 1164 1167
imp 1168 89
imp 1169 89
imp 1160 1170
imp 1171 89
imp 1172 89
all 1173
imp 1174 89
imp 909 1175
all 1176
all 1177
all 1178
imp 1149 1087
imp 1180 89
imp 1181 89
imp 236 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
imp 1160 109
imp 1190 1191
all 1192
all 1193
all 1194
all 1195
imp 974 309
imp 1197 89
imp 1198 89
imp 236 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 768 971
all 1208
all 1209
imp 1210 859
imp 1211 89
imp 1212 89
imp 236 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
imp 966 1014
imp 1221 1222
all 1223
all 1224
imp 1003 929
imp 1226 89
imp 1227 89
imp 236 1228
imp 1229 89
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
all 1234
imp 1235 89
imp 964 1236
imp 1221 1237
all 1238
all 1239
imp 1221 89
all 1241
imp 1242 89
all 1243
s 604
= 174 1245
imp 1246 89
all 1247
imp 1248 89
imp 1249 971
all 1250
all 1251
s 648
* 1253 5
s 1254
= 750 1255
imp 1256 89
all 1257
imp 1258 89
* 1 1255
+ 1260 117
= 17 1261
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
imp 1259 1266
imp 1267 89
imp 1268 89
imp 1252 1269
imp 1270 89
imp 1271 89
imp 236 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
all 1278
imp 1279 89
= 1 6
imp 1059 1281
= 1 5
imp 1061 1283
imp 1284 89
imp 1282 1285
imp 1286 89
imp 1280 1287
imp 1098 1288
all 1289
all 1290
all 1291
imp 1249 1146
all 1293
all 1294
imp 1295 1269
imp 1296 89
imp 1297 89
imp 236 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
imp 1163 1281
imp 1165 1283
imp 1308 89
imp 1307 1309
imp 1310 89
imp 1306 1311
imp 1190 1312
all 1313
all 1314
all 1315
all 1316
+ 775 256
= 174 1318
imp 1319 89
all 1320
imp 1321 89
v n10
= 59 1323
imp 1324 89
all 1325
imp 1326 89
imp 1327 266
all 1328
imp 1329 286
imp 1329 89
imp 1331 300
imp 1332 89
imp 1330 1333
imp 1334 89
imp 255 1335
imp 1322 1336
all 1337
all 1338
+ 256 132
s 1340
* 1341 5
s 1342
= 750 1343
imp 1344 89
all 1345
imp 1346 89
* 1 1343
+ 1348 117
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1347 1354
imp 1355 89
imp 1356 89
imp 1339 1357
imp 1358 89
imp 1359 89
imp 236 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
+ 117 17
= 8 1369
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
imp 126 1374
imp 1375 89
imp 1368 1376
all 1377
all 1378
imp 870 1379
all 1380
all 1381
all 1382
= 174 775
imp 1384 89
all 1385
imp 1386 89
imp 1387 1336
all 1388
all 1389
* 874 5
s 1391
= 647 1392
imp 1393 89
all 1394
imp 1395 89
* 1 1392
+ 1397 132
= 17 1398
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
imp 1396 1403
imp 1404 89
imp 1405 89
imp 1390 1406
imp 1407 89
imp 1408 89
imp 236 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1018 1336
all 1418
all 1419
imp 1420 1037
imp 1421 89
imp 1422 89
imp 236 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1431 113
imp 1417 1432
imp 137 1433
all 1434
all 1435
all 1436
all 1437
all 1438
imp 373 265
imp 264 1440
all 1441
imp 373 266
all 1443
imp 1442 1444
all 1445
all 1446
= 70 5
imp 1448 89
all 1449
imp 1450 89
imp 197 113
imp 1451 1452
all 1453
all 1454
= 5 0
imp 1456 89
= 952 5
imp 1458 89
all 1459
imp 1460 89
imp 957 1283
imp 373 1462
all 1463
imp 1464 89
imp 1461 1465
imp 1466 89
imp 1467 1444
imp 191 1468
imp 1457 1469
all 1470
all 1471
= 117 0
imp 1473 89
= 647 117
imp 1475 89
all 1476
imp 1477 89
+ 1323 604
= 174 1479
imp 1480 89
all 1481
imp 1482 89
imp 1483 971
all 1484
all 1485
+ 775 454
s 1487
* 1488 5
s 1489
= 647 1490
imp 1491 89
all 1492
imp 1493 89
* 1 1490
+ 1495 132
= 17 1496
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
imp 1494 1501
imp 1502 89
imp 1503 89
imp 1486 1504
imp 1505 89
imp 1506 89
imp 236 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
v n12
= 59 1516
imp 1517 89
all 1518
imp 1519 89
imp 1520 266
all 1521
imp 1522 286
imp 1522 89
imp 1524 300
imp 1525 89
imp 1523 1526
imp 1527 89
imp 255 1528
imp 1483 1529
all 1530
all 1531
= 750 1490
imp 1533 89
all 1534
imp 1535 89
+ 1495 117
= 17 1537
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
imp 1536 1542
imp 1543 89
imp 1544 89
imp 1532 1545
imp 1546 89
imp 1547 89
imp 236 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
+ 17 132
+ 1557 1
= 1558 561
imp 1559 89
all 1560
imp 1561 89
imp 1556 1562
imp 1515 1563
all 1564
all 1565
all 1566
imp 1160 1567
imp 1098 1568
imp 1478 1569
imp 1474 1570
all 1571
all 1572
all 1573
all 1574
s 138
+ 1576 1
= 1577 140
imp 1578 89
all 1579
imp 1580 89
imp 113 1581
imp 1478 1582
all 1583
all 1584
all 1585
all 1586
imp 1456 196
+ 69 1
= 1589 117
imp 1590 89
imp 509 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
imp 330 1596
imp 1597 89
imp 1588 1598
imp 1599 89
* 17 6
= 750 1601
imp 1602 89
all 1603
imp 1604 89
imp 1600 1605
imp 330 1606
all 1607
all 1608
all 1609
= 343 5
imp 1611 89
all 1612
imp 1613 89
= 343 18
imp 1615 89
all 1616
imp 1617 89
imp 1614 1618
imp 347 1619
all 1620
all 1621
all 1622
= 8 0
imp 1624 89
all 1625
imp 1626 89
imp 1627 196
all 1628
imp 1618 1614
imp 347 1630
all 1631
all 1632
all 1633
= 59 1369
imp 1635 89
all 1636
imp 1637 89
imp 1638 265
imp 264 1639
all 1640
imp 1641 1442
imp 1442 1641
imp 1643 89
imp 1642 1644
imp 1645 89
all 1646
all 1647
imp 768 1116
all 1649
all 1650
imp 1651 859
imp 1652 89
imp 1653 89
imp 236 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
imp 768 1146
all 1663
all 1664
imp 1665 859
imp 1666 89
imp 1667 89
imp 236 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
imp 1322 1146
all 1677
all 1678
+ 454 117
s 1680
+ 1681 1
= 1682 1343
imp 1683 89
all 1684
imp 1685 89
+ 1348 1680
= 17 1687
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
imp 1686 1692
imp 1693 89
imp 1694 89
imp 1679 1695
imp 1696 89
imp 1697 89
imp 236 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1676 1706
all 1707
all 1708
imp 1662 1709
all 1710
all 1711
imp 1387 1146
all 1713
all 1714
imp 1715 1406
imp 1716 89
imp 1717 89
imp 236 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
* 808 454
+ 775 1727
= 174 1728
imp 1729 89
all 1730
imp 1731 89
imp 1732 1336
all 1733
all 1734
* 454 117
+ 132 1736
s 1737
+ 1738 1
* 604 117
+ 256 1740
s 1741
* 1742 5
s 1743
= 1739 1744
imp 1745 89
all 1746
imp 1747 89
* 1 1744
+ 1749 1737
= 17 1750
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
imp 1748 1755
imp 1756 89
imp 1757 89
imp 1735 1758
imp 1759 89
imp 1760 89
imp 236 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
all 1769
imp 1160 1770
imp 1726 1771
all 1772
all 1773
all 1774
all 1775
v n11
= 174 1777
imp 1778 89
all 1779
imp 1780 89
v n13
= 59 1782
imp 1783 89
all 1784
imp 1785 89
imp 1786 266
all 1787
imp 1788 286
imp 1788 89
imp 1790 300
imp 1791 89
imp 1789 1792
imp 1793 89
imp 255 1794
imp 1781 1795
all 1796
all 1797
s 808
* 1799 5
s 1800
= 750 1801
imp 1802 89
all 1803
imp 1804 89
* 1 1801
+ 1806 117
= 17 1807
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 1805 1812
imp 1813 89
imp 1814 89
imp 1798 1815
imp 1816 89
imp 1817 89
imp 236 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
all 1827
v n14
= 59 1829
imp 1830 89
all 1831
imp 1832 89
imp 1833 266
all 1834
imp 1835 286
imp 1835 89
imp 1837 300
imp 1838 89
imp 1836 1839
imp 1840 89
imp 255 1841
imp 768 1842
all 1843
all 1844
imp 1845 859
imp 1846 89
imp 1847 89
imp 236 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
hyp
spec 949 256 1860
spec 1859 454 1861
+ 454 1
+ 17 51
* 117 1864
+ 132 1865
= 1863 1866
imp 1867 89
all 1868
imp 1869 89
+ 1516 1777
= 174 1871
imp 1872 89
all 1873
imp 1874 89
imp 1875 1842
all 1876
all 1877
+ 1323 808
s 1879
* 1880 5
s 1881
= 750 1882
imp 1883 89
all 1884
imp 1885 89
* 1 1882
+ 1887 117
= 17 1888
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
imp 1886 1893
imp 1894 89
imp 1895 89
imp 1878 1896
imp 1897 89
imp 1898 89
imp 236 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
all 1908
v n15
= 59 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 266
all 1915
imp 1916 286
imp 1916 89
imp 1918 300
imp 1919 89
imp 1917 1920
imp 1921 89
imp 255 1922
imp 768 1923
all 1924
all 1925
imp 1926 859
imp 1927 89
imp 1928 89
imp 236 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
+ 256 454
spec 949 604 1860
spec 1940 1941 1942
+ 256 1
+ 117 51
* 132 1945
+ 454 1946
= 1944 1947
imp 1948 89
all 1949
imp 1950 89
+ 604 1
= 1952 5
imp 1953 89
all 1954
imp 1955 89
* 117 173
+ 132 1957
* 132 388
+ 454 1959
= 1960 1
* 17 117
+ 117 132
+ 1962 1963
= 1 1947
= 1947 1
+ 1962 117
+ 132 1967
* 117 132
+ 1969 132
+ 454 1970
= 1971 1
+ 132 117
+ 1962 1973
+ 454 132
+ 1969 1975
+ 1969 1
= 1976 1977
+ 1 454
= 1863 1979
spec 15 132 1860
spec 1980 117 1981
refl 1974
law 1983
subst 1978 1973 1963 1982 1984
+ 454 1977
+ 1969 1863
= 1986 1987
+ 256 8
+ 5 1944
= 1989 1990
all 1991
spec 34 132 1860
spec 1992 1962 1993
spec 1988 117 1994
subst 1972 1974 1964 1985 1995
= 1947 1863
= 1946 1
+ 51 17
* 117 1999
+ 51 117
* 132 2001
= 2002 1
+ 117 1962
+ 1 132
= 133 2005
spec 15 117 1860
spec 2006 1962 2007
* 117 51
+ 2009 438
* 132 51
* 132 117
+ 2011 2012
= 2013 1
+ 117 438
+ 132 2012
= 2016 133
* 132 1
* 1 132
= 2018 2019
spec 66 117 1860
spec 2020 17 2021
refl 2015
law 2023
subst 2017 438 1962 2022 2024
+ 1 2012
= 2013 2026
spec 53 117 1860
refl 2010
law 2029
subst 2027 2009 117 2028 2030
subst 2014 2015 2004 2025 2031
* 132 221
+ 2011 2018
= 2033 2034
* 454 8
* 454 5
* 454 1
+ 2037 2038
= 2036 2039
all 2040
spec 74 117 1860
spec 2041 51 2042
spec 2035 17 2043
subst 2003 2010 2004 2032 2044
subst 2003 2004 1967 2008 2045
= 1946 2018
+ 1 117
= 118 2048
spec 15 17 1860
spec 2049 51 2050
refl 1865
law 2052
subst 2047 1864 1999 2051 2053
subst 1998 2000 1967 2046 2054
refl 1866
law 2056
subst 1997 1865 1967 2055 2057
subst 1966 1968 1964 1996 2058
subst 1965 1866 1964 2059 2057
= 1960 1863
= 1959 1
= 1959 2018
= 388 1
= 1 1945
= 1945 1
+ 17 0
s 2067
+ 117 0
s 2069
= 2070 198
add0 17
law 2072
refl 2068
law 2074
subst 2071 2067 17 2073 2075
addS 17 0
law 2077
subst 2066 2068 173 2076 2078
refl 1864
law 2080
subst 2065 1864 173 2079 2081
subst 2064 1864 1999 2051 2082
refl 1957
law 2084
subst 2063 173 1999 2083 2085
subst 2062 2000 1967 2046 2086
refl 1958
law 2088
subst 2061 1957 1967 2087 2089
subst 1961 1968 1964 1996 2090
subst 1961 1964 1866 2060 2091
+ 256 17
+ 2093 1
+ 1960 17
= 2094 2095
imp 2096 89
all 2097
imp 2098 89
+ 604 5
+ 2100 1
* 454 646
+ 256 2102
+ 2103 5
= 2101 2104
imp 2105 89
all 2106
imp 2107 89
= 1952 2103
imp 2109 89
all 2110
imp 2111 89
imp 2108 2112
+ 775 5
+ 2114 1
= 2115 18
imp 2116 89
all 2117
imp 2118 89
+ 775 1
= 2120 17
imp 2121 89
all 2122
imp 2123 89
imp 2119 2124
all 2125
spec 171 454 1860
spec 2126 1958 2127
spec 2113 5 2128
= 2094 2093
imp 2130 89
all 2131
imp 2132 89
+ 604 117
+ 2134 1
= 2135 2134
imp 2136 89
all 2137
imp 2138 89
= 2135 5
imp 2140 89
all 2141
imp 2142 89
imp 2143 2143
imp 2139 2144
+ 1958 5
+ 775 132
+ 2147 1
= 2148 17
imp 2149 89
all 2150
imp 2151 89
= 2148 5
imp 2153 89
all 2154
imp 2155 89
imp 113 2156
imp 2152 2157
all 2158
spec 130 561 1860
spec 2159 561 2160
spec 2145 2146 2161
= 561 561
= 2093 1
imp 2164 2143
spec 115 561 1860
spec 2165 561 2166
refl 561
law 2168
mp 2163 2167 2169
mp 2133 2162 2170
+ 17 1959
+ 454 2172
+ 2173 1
= 2174 2095
imp 2175 89
all 2176
imp 2177 89
= 2094 2173
imp 2179 89
all 2180
imp 2181 89
+ 117 2102
+ 256 2183
= 2135 2184
imp 2185 89
all 2186
imp 2187 89
+ 2184 1
= 2189 5
imp 2190 89
all 2191
imp 2192 89
imp 2193 2143
imp 2188 2194
+ 5 1957
+ 132 2196
spec 2159 2197 2160
spec 2195 2146 2198
+ 561 1
= 2200 2173
imp 2201 89
all 2202
imp 2203 89
= 2094 561
imp 2205 89
all 2206
imp 2207 89
= 2135 2093
imp 2209 89
all 2210
imp 2211 89
= 2094 5
imp 2213 89
all 2214
imp 2215 89
imp 2216 2143
imp 2212 2217
spec 2159 133 2160
spec 2218 2197 2219
imp 1875 971
all 2221
all 2222
s 775
+ 2224 1
= 2225 1882
imp 2226 89
all 2227
imp 2228 89
+ 1887 775
= 17 2230
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 2229 2235
imp 2236 89
imp 2237 89
imp 2223 2238
imp 2239 89
imp 2240 89
imp 236 2241
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
+ 1782 1516
= 174 2250
imp 2251 89
all 2252
imp 2253 89
imp 2254 971
all 2255
all 2256
+ 1799 1
+ 1777 1323
s 2259
* 2260 5
s 2261
= 2258 2262
imp 2263 89
all 2264
imp 2265 89
* 1 2262
+ 2267 808
= 17 2268
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
imp 2266 2273
imp 2274 89
imp 2275 89
imp 2257 2276
imp 2277 89
imp 2278 89
imp 236 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 2254 1923
all 2288
all 2289
= 750 2262
imp 2291 89
all 2292
imp 2293 89
+ 2267 117
= 17 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 2294 2300
imp 2301 89
imp 2302 89
imp 2290 2303
imp 2304 89
imp 2305 89
imp 236 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
+ 256 5
= 2135 2315
imp 2316 89
all 2317
imp 2318 89
imp 2314 2319
imp 2287 2320
+ 1829 1782
= 174 2322
imp 2323 89
all 2324
imp 2325 89
imp 2326 971
all 2327
all 2328
s 1871
* 2330 5
s 2331
= 647 2332
imp 2333 89
all 2334
imp 2335 89
* 1 2332
+ 2337 132
= 17 2338
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 2336 2343
imp 2344 89
imp 2345 89
imp 2329 2346
imp 2347 89
imp 2348 89
imp 236 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
v n16
= 59 2358
imp 2359 89
all 2360
imp 2361 89
imp 2362 266
all 2363
imp 2364 286
imp 2364 89
imp 2366 300
imp 2367 89
imp 2365 2368
imp 2369 89
imp 255 2370
imp 2326 2371
all 2372
all 2373
= 750 2332
imp 2375 89
all 2376
imp 2377 89
+ 2337 117
= 17 2379
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
imp 2378 2384
imp 2385 89
imp 2386 89
imp 2374 2387
imp 2388 89
imp 2389 89
imp 236 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
= 1558 2100
imp 2399 89
all 2400
imp 2401 89
imp 2398 2402
imp 2357 2403
all 2404
+ 1910 604
= 174 2406
imp 2407 89
all 2408
imp 2409 89
imp 2410 971
all 2411
all 2412
+ 1782 454
s 2414
* 2415 5
s 2416
= 647 2417
imp 2418 89
all 2419
imp 2420 89
* 1 2417
+ 2422 132
= 17 2423
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
imp 2421 2428
imp 2429 89
imp 2430 89
imp 2413 2431
imp 2432 89
imp 2433 89
imp 236 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
v n17
= 59 2443
imp 2444 89
all 2445
imp 2446 89
imp 2447 266
all 2448
imp 2449 286
imp 2449 89
imp 2451 300
imp 2452 89
imp 2450 2453
imp 2454 89
imp 255 2455
imp 2410 2456
all 2457
all 2458
= 750 2417
imp 2460 89
all 2461
imp 2462 89
+ 2422 117
= 17 2464
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
imp 2463 2469
imp 2470 89
imp 2471 89
imp 2459 2472
imp 2473 89
imp 2474 89
imp 236 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
+ 17 454
+ 2484 1
= 2485 2114
imp 2486 89
all 2487
imp 2488 89
imp 2483 2489
imp 2442 2490
all 2491
all 2492
= 174 1516
imp 2494 89
all 2495
imp 2496 89
imp 2497 1842
all 2498
all 2499
s 1323
* 2501 5
s 2502
= 647 2503
imp 2504 89
all 2505
imp 2506 89
* 1 2503
+ 2508 132
= 17 2509
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
imp 2507 2514
imp 2515 89
imp 2516 89
imp 2500 2517
imp 2518 89
imp 2519 89
imp 236 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2497 971
all 2529
all 2530
+ 1245 1
= 2532 2503
imp 2533 89
all 2534
imp 2535 89
+ 2508 604
= 17 2537
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
imp 2536 2542
imp 2543 89
imp 2544 89
imp 2531 2545
imp 2546 89
imp 2547 89
imp 236 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
= 2258 775
imp 2557 89
all 2558
imp 2559 89
= 775 0
imp 2561 89
= 808 0
imp 2563 89
+ 2501 1
= 2565 808
imp 2566 89
all 2567
imp 2568 89
= 174 1782
imp 2570 89
all 2571
imp 2572 89
imp 2573 971
all 2574
all 2575
s 1777
* 2577 5
s 2578
= 2225 2579
imp 2580 89
all 2581
imp 2582 89
* 1 2579
+ 2584 775
= 17 2585
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
imp 2583 2590
imp 2591 89
imp 2592 89
imp 2576 2593
imp 2594 89
imp 2595 89
imp 236 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 2573 1923
all 2605
all 2606
= 750 2579
imp 2608 89
all 2609
imp 2610 89
+ 2584 117
= 17 2612
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
imp 2611 2617
imp 2618 89
imp 2619 89
imp 2607 2620
imp 2621 89
imp 2622 89
imp 236 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
+ 2358 604
= 174 2632
imp 2633 89
all 2634
imp 2635 89
imp 2636 971
all 2637
all 2638
+ 1829 454
s 2640
* 2641 5
s 2642
= 647 2643
imp 2644 89
all 2645
imp 2646 89
* 1 2643
+ 2648 132
= 17 2649
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
imp 2647 2654
imp 2655 89
imp 2656 89
imp 2639 2657
imp 2658 89
imp 2659 89
imp 236 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
v n18
= 59 2669
imp 2670 89
all 2671
imp 2672 89
imp 2673 266
all 2674
imp 2675 286
imp 2675 89
imp 2677 300
imp 2678 89
imp 2676 2679
imp 2680 89
imp 255 2681
imp 2636 2682
all 2683
all 2684
= 750 2643
imp 2686 89
all 2687
imp 2688 89
+ 2648 117
= 17 2690
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
imp 2689 2695
imp 2696 89
imp 2697 89
imp 2685 2698
imp 2699 89
imp 2700 89
imp 236 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
+ 808 5
= 1558 2710
imp 2711 89
all 2712
imp 2713 89
imp 2709 2714
imp 2668 2715
all 2716
all 2717
all 2718
imp 2631 2719
imp 2604 2720
imp 2569 2721
imp 2564 2722
= 1323 0
imp 2724 89
+ 2577 1
= 2726 1323
imp 2727 89
all 2728
imp 2729 89
= 174 1829
imp 2731 89
all 2732
imp 2733 89
imp 2734 971
all 2735
all 2736
s 1516
* 2738 5
s 2739
= 647 2740
imp 2741 89
all 2742
imp 2743 89
* 1 2740
+ 2745 132
= 17 2746
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
imp 2744 2751
imp 2752 89
imp 2753 89
imp 2737 2754
imp 2755 89
imp 2756 89
imp 236 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2734 2371
all 2766
all 2767
= 750 2740
imp 2769 89
all 2770
imp 2771 89
+ 2745 117
= 17 2773
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
imp 2772 2778
imp 2779 89
imp 2780 89
imp 2768 2781
imp 2782 89
imp 2783 89
imp 236 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
+ 2443 604
= 174 2793
imp 2794 89
all 2795
imp 2796 89
imp 2797 971
all 2798
all 2799
+ 1910 454
s 2801
* 2802 5
s 2803
= 647 2804
imp 2805 89
all 2806
imp 2807 89
* 1 2804
+ 2809 132
= 17 2810
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
imp 2808 2815
imp 2816 89
imp 2817 89
imp 2800 2818
imp 2819 89
imp 2820 89
imp 236 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
v n19
= 59 2830
imp 2831 89
all 2832
imp 2833 89
imp 2834 266
all 2835
imp 2836 286
imp 2836 89
imp 2838 300
imp 2839 89
imp 2837 2840
imp 2841 89
imp 255 2842
imp 2797 2843
all 2844
all 2845
= 750 2804
imp 2847 89
all 2848
imp 2849 89
+ 2809 117
= 17 2851
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 2850 2856
imp 2857 89
imp 2858 89
imp 2846 2859
imp 2860 89
imp 2861 89
imp 236 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2870 1562
imp 2829 2871
all 2872
all 2873
all 2874
imp 2792 2875
imp 2765 2876
imp 2730 2877
imp 2725 2878
all 2879
= 1777 0
imp 2881 89
+ 2738 1
= 2883 117
imp 2884 89
all 2885
imp 2886 89
imp 1018 2456
all 2888
all 2889
imp 2890 1037
imp 2891 89
imp 2892 89
imp 236 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
v n20
= 59 2902
imp 2903 89
all 2904
imp 2905 89
imp 2906 266
all 2907
imp 2908 286
imp 2908 89
imp 2910 300
imp 2911 89
imp 2909 2912
imp 2913 89
imp 255 2914
imp 1483 2915
all 2916
all 2917
imp 2918 1545
imp 2919 89
imp 2920 89
imp 236 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 2929 1562
imp 1515 2930
all 2931
all 2932
all 2933
imp 2901 2934
imp 1098 2935
imp 2887 2936
imp 2882 2937
all 2938
all 2939
spec 1574 775 1860
spec 2940 604 2941
spec 2880 132 2942
spec 2723 5 2943
mp 2562 2944 1860
mp 2560 2945 1860
mp 2556 2946 1860
mp 2528 2947 1860
spec 2493 256 2948
spec 2405 454 2949
spec 2321 1 2950
mp 2249 2951 1860
mp 1907 2952 1860
mp 2208 2220 2953
= 8 2172
imp 2955 89
all 2956
imp 2957 89
= 1863 454
imp 2959 89
all 2960
imp 2961 89
= 1944 256
imp 2963 89
all 2964
imp 2965 89
= 2094 2315
imp 2967 89
all 2968
imp 2969 89
imp 113 2970
imp 2966 2971
= 1952 604
imp 2973 89
all 2974
imp 2975 89
+ 604 17
+ 2977 1
= 2978 2100
imp 2979 89
all 2980
imp 2981 89
imp 113 2982
imp 2976 2983
all 2984
= 2120 117
imp 2986 89
all 2987
imp 2988 89
+ 775 17
+ 2990 1
= 2991 140
imp 2992 89
all 2993
imp 2994 89
imp 113 2995
imp 2989 2996
all 2997
all 2998
spec 149 132 1860
spec 2999 132 3000
spec 2985 1 3001
spec 2972 2196 3002
spec 97 132 1860
mp 2962 3003 3004
* 1782 1245
+ 1516 3006
= 174 3007
imp 3008 89
all 3009
imp 3010 89
imp 3011 1842
all 3012
all 3013
* 256 648
+ 132 3015
s 3016
+ 3017 1
* 1777 648
+ 1323 3019
s 3020
* 3021 5
s 3022
= 3018 3023
imp 3024 89
all 3025
imp 3026 89
* 1 3023
+ 3028 3016
= 17 3029
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
imp 3027 3034
imp 3035 89
imp 3036 89
imp 3014 3037
imp 3038 89
imp 3039 89
imp 236 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
+ 775 604
+ 3049 1
* 808 388
+ 775 3051
= 3050 3052
imp 3053 89
all 3054
imp 3055 89
+ 808 775
+ 3057 1
* 1323 646
+ 808 3059
= 3058 3060
imp 3061 89
all 3062
imp 3063 89
= 647 2262
imp 3065 89
all 3066
imp 3067 89
+ 2267 132
= 17 3069
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
imp 3068 3074
imp 3075 89
imp 3076 89
imp 2290 3077
imp 3078 89
imp 3079 89
imp 236 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
* 1829 2224
+ 1782 3089
= 174 3090
imp 3091 89
all 3092
imp 3093 89
imp 3094 1923
all 3095
all 3096
* 1516 874
+ 1777 3098
s 3099
* 3100 5
s 3101
= 750 3102
imp 3103 89
all 3104
imp 3105 89
* 1 3102
+ 3107 117
= 17 3108
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
imp 3106 3113
imp 3114 89
imp 3115 89
imp 3097 3116
imp 3117 89
imp 3118 89
imp 236 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3127 113
imp 3088 3128
imp 3064 3129
+ 1879 1
= 3131 3020
imp 3132 89
all 3133
imp 3134 89
imp 2374 2346
imp 3136 89
imp 3137 89
imp 236 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
* 1910 1799
+ 1829 3147
= 174 3148
imp 3149 89
all 3150
imp 3151 89
imp 3152 2371
all 3153
all 3154
s 3007
* 3156 5
s 3157
= 750 3158
imp 3159 89
all 3160
imp 3161 89
* 1 3158
+ 3163 117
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
imp 236 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 3183 113
imp 3146 3184
imp 3135 3185
all 3186
+ 2259 1
= 3188 117
imp 3189 89
all 3190
imp 3191 89
+ 1910 1829
= 174 3193
imp 3194 89
all 3195
imp 3196 89
imp 3197 2456
all 3198
all 3199
s 2250
* 3201 5
s 3202
= 647 3203
imp 3204 89
all 3205
imp 3206 89
* 1 3203
+ 3208 132
= 17 3209
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
imp 3207 3214
imp 3215 89
imp 3216 89
imp 3200 3217
imp 3218 89
imp 3219 89
imp 236 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
imp 2901 113
imp 3228 3229
imp 3192 3230
all 3231
all 3232
* 775 173
+ 604 3234
imp 1387 2682
all 3236
all 3237
imp 3238 1406
imp 3239 89
imp 3240 89
imp 236 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 1018 2682
all 3250
all 3251
imp 3252 1037
imp 3253 89
imp 3254 89
imp 236 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 3263 113
imp 3249 3264
imp 137 3265
all 3266
all 3267
all 3268
+ 604 256
spec 1438 775 1860
spec 3269 3270 3271
spec 3233 3235 3272
spec 3187 1 3273
spec 3130 2196 3274
= 1952 3051
imp 3276 89
all 3277
imp 3278 89
= 2120 775
imp 3280 89
all 3281
imp 3282 89
+ 808 1
= 3284 808
imp 3285 89
all 3286
imp 3287 89
= 2120 5
imp 3289 89
all 3290
imp 3291 89
= 3058 2710
imp 3293 89
all 3294
imp 3295 89
imp 3292 3296
imp 3288 3297
+ 1323 1
= 3299 1323
imp 3300 89
all 3301
imp 3302 89
+ 1323 17
+ 3304 1
+ 1323 5
= 3305 3306
imp 3307 89
all 3308
imp 3309 89
imp 113 3310
imp 3303 3311
all 3312
+ 1777 1
= 3314 117
imp 3315 89
all 3316
imp 3317 89
+ 1777 17
+ 3319 1
= 3320 140
imp 3321 89
all 3322
imp 3323 89
imp 113 3324
imp 3318 3325
all 3326
all 3327
spec 149 604 1860
spec 3328 604 3329
spec 3313 256 3330
spec 3298 3234 3331
spec 97 604 1860
mp 3283 3332 3333
= 2532 3051
imp 3335 89
all 3336
imp 3337 89
= 1952 1245
imp 3339 89
all 3340
imp 3341 89
= 2120 2224
imp 3343 89
all 3344
imp 3345 89
= 2225 5
imp 3347 89
all 3348
imp 3349 89
imp 3350 3292
imp 3346 3351
= 3284 17
imp 3353 89
all 3354
imp 3355 89
= 3284 5
imp 3357 89
all 3358
imp 3359 89
imp 113 3360
imp 3356 3361
all 3362
spec 130 256 1860
spec 3363 874 3364
spec 3352 3234 3365
spec 107 256 1860
mp 3342 3366 3367
= 17 0
imp 2561 3369
= 221 808
imp 3371 89
all 3372
imp 3373 89
= 7 1323
imp 3375 89
all 3376
imp 3377 89
* 808 117
+ 3379 1
= 3380 604
imp 3381 89
imp 3378 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
imp 3374 3387
imp 3388 89
imp 3370 3389
imp 3390 89
= 221 1323
imp 3392 89
all 3393
imp 3394 89
imp 2563 196
= 7 1777
imp 3397 89
all 3398
imp 3399 89
* 1323 5
+ 3401 1
= 3402 775
imp 3403 89
imp 3400 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3395 3409
imp 3410 89
imp 3396 3411
imp 3412 89
* 1323 6
= 2225 3414
imp 3415 89
all 3416
imp 3417 89
imp 3413 3418
imp 3395 3419
= 1589 808
imp 3421 89
imp 509 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 330 3427
imp 3428 89
imp 1588 3429
imp 3430 89
= 2258 1601
imp 3432 89
all 3433
imp 3434 89
imp 3431 3435
imp 330 3436
all 3437
spec 1609 256 1860
spec 3438 775 3439
spec 3420 17 3440
= 0 775
imp 3442 89
= 2 808
imp 3444 89
all 3445
imp 3446 89
= 0 1
imp 3448 89
imp 3449 334
imp 102 3450
spec 215 0 1860
spec 3451 775 3452
spec 102 775 1860
mp 3447 3453 3454
refl 0
law 3456
subst 196 0 775 1860 3457
mp 2561 1860 3458
intro 3459
mp 3443 3455 3460
mp 3374 3441 3461
mp 3391 3462 1860
mp 3338 3368 3463
mp 3279 3334 3464
mp 3056 3275 3465
mp 1907 3466 1860
* 1829 454
+ 1782 3468
= 174 3469
imp 3470 89
all 3471
imp 3472 89
imp 3473 1923
all 3474
all 3475
+ 454 1740
s 3477
+ 3478 1
* 1516 117
+ 1777 3480
s 3481
* 3482 5
s 3483
= 3479 3484
imp 3485 89
all 3486
imp 3487 89
* 1 3484
+ 3489 3477
= 17 3490
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
imp 3488 3495
imp 3496 89
imp 3497 89
imp 3476 3498
imp 3499 89
imp 3500 89
imp 236 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
imp 2573 1842
all 3510
all 3511
+ 874 1
= 3513 2579
imp 3514 89
all 3515
imp 3516 89
+ 2584 256
= 17 3518
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
imp 3517 3523
imp 3524 89
imp 3525 89
imp 3512 3526
imp 3527 89
imp 3528 89
imp 236 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 2734 1923
all 3538
all 3539
= 2532 2740
imp 3541 89
all 3542
imp 3543 89
+ 2745 604
= 17 3545
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
imp 3544 3550
imp 3551 89
imp 3552 89
imp 3540 3553
imp 3554 89
imp 3555 89
imp 236 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
* 1910 454
+ 1829 3565
= 174 3566
imp 3567 89
all 3568
imp 3569 89
imp 3570 2371
all 3571
all 3572
* 775 117
+ 132 3574
s 3575
+ 3576 1
* 1782 117
+ 1516 3578
s 3579
* 3580 5
s 3581
= 3577 3582
imp 3583 89
all 3584
imp 3585 89
* 1 3582
+ 3587 3575
= 17 3588
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
imp 3586 3593
imp 3594 89
imp 3595 89
imp 3573 3596
imp 3597 89
imp 3598 89
imp 236 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
all 3607
imp 2631 3608
imp 3564 3609
= 174 1910
imp 3611 89
all 3612
imp 3613 89
imp 3614 2371
all 3615
all 3616
s 1782
* 3618 5
s 3619
= 647 3620
imp 3621 89
all 3622
imp 3623 89
* 1 3620
+ 3625 132
= 17 3626
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
imp 3624 3631
imp 3632 89
imp 3633 89
imp 3617 3634
imp 3635 89
imp 3636 89
imp 236 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
* 2358 454
+ 1910 3646
= 174 3647
imp 3648 89
all 3649
imp 3650 89
imp 3651 2456
all 3652
all 3653
* 1829 117
+ 1782 3655
s 3656
* 3657 5
s 3658
= 1739 3659
imp 3660 89
all 3661
imp 3662 89
* 1 3659
+ 3664 1737
= 17 3665
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
imp 3663 3670
imp 3671 89
imp 3672 89
imp 3654 3673
imp 3674 89
imp 3675 89
imp 236 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
all 3684
imp 2792 3685
imp 3645 3686
all 3687
= 174 2358
imp 3689 89
all 3690
imp 3691 89
imp 3692 2456
all 3693
all 3694
s 1829
* 3696 5
s 3697
= 647 3698
imp 3699 89
all 3700
imp 3701 89
* 1 3698
+ 3703 132
= 17 3704
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
imp 3702 3709
imp 3710 89
imp 3711 89
imp 3695 3712
imp 3713 89
imp 3714 89
imp 236 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
* 2443 454
+ 775 3724
= 174 3725
imp 3726 89
all 3727
imp 3728 89
imp 3729 2682
all 3730
all 3731
* 1910 117
+ 256 3733
s 3734
* 3735 5
s 3736
= 1739 3737
imp 3738 89
all 3739
imp 3740 89
* 1 3737
+ 3742 1737
= 17 3743
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
imp 3741 3748
imp 3749 89
imp 3750 89
imp 3732 3751
imp 3752 89
imp 3753 89
imp 236 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
all 3762
imp 2901 3763
imp 3723 3764
all 3765
all 3766
spec 1775 775 1860
spec 3767 604 3768
spec 3688 117 3769
spec 3610 5 3770
mp 3537 3771 1860
mp 2528 3772 1860
spec 3509 173 3773
mp 3048 3467 3774
mp 2958 3005 3775
mp 2204 2954 3776
mp 2182 2199 3777
= 2197 2146
= 2173 1
imp 3780 2193
spec 115 2197 1860
spec 3781 2146 3782
+ 5 1964
= 1 2095
= 2095 1
+ 1964 5
+ 132 454
+ 1969 3788
+ 3789 17
= 3790 1
+ 5 1963
+ 1962 3792
+ 1969 25
+ 17 1977
= 3794 3795
* 132 454
+ 3797 8
+ 3797 1
+ 5 3799
= 3798 3800
all 3801
spec 34 1962 1860
spec 3802 5 3803
spec 3796 1963 3804
+ 1963 5
+ 1962 3806
+ 3788 17
+ 1969 3808
= 3809 1977
= 3808 1
+ 5 132
+ 117 3812
+ 132 25
+ 17 133
= 3814 3815
+ 454 8
+ 5 1863
= 3817 3818
all 3819
spec 34 117 1860
spec 3820 5 3821
spec 3816 132 3822
+ 132 5
+ 117 3824
+ 454 17
+ 132 3826
= 3827 133
spec 1980 5 1981
refl 3825
law 3830
subst 3828 3824 3812 3829 3831
+ 3788 1
+ 132 1863
= 3833 3834
= 2200 3817
all 3836
spec 23 117 1860
spec 3837 132 3838
spec 3835 5 3839
subst 3811 3825 3813 3832 3840
subst 3811 3813 3792 3823 3841
refl 3807
law 3843
subst 3810 3806 3792 3842 3844
+ 3789 1
+ 1969 3833
= 3846 3847
+ 3797 5
+ 3849 1
= 3850 3798
all 3851
spec 23 1962 1860
spec 3852 1963 3853
spec 3848 5 3854
subst 3791 3807 3793 3845 3855
subst 3791 3793 3784 3805 3856
= 2095 42
refl 2146
law 3859
subst 3858 1958 1964 2091 3860
subst 3786 3787 3784 3857 3861
subst 3785 2146 3784 3862 3860
+ 5 1967
+ 132 3864
+ 17 1970
+ 454 3866
= 3867 1
+ 5 1968
+ 17 1971
= 3870 25
refl 3869
law 3872
subst 3871 1968 1964 1996 3873
+ 454 25
+ 17 1863
= 3875 3876
spec 1992 5 1993
spec 3877 1967 3878
subst 3868 3869 3784 3874 3879
= 2173 1863
= 2172 25
refl 2196
law 3883
subst 3882 1957 1967 2087 3884
refl 2197
law 3886
subst 3881 2196 3864 3885 3887
subst 3780 3865 3784 3880 3888
subst 3780 3784 2146 3863 3889
mp 3779 3783 3890
mp 2178 3778 3891
mp 2099 2171 3892
mp 2099 2129 3893
subst 1956 1958 1866 2092 3894
mp 1951 1860 3895
intro 3896
gen 3897
mp 1909 1943 3898
intro 3899
dne 3900
mp 1870 1860 3901
intro 3902
gen 3903
mp 1828 1862 3904
intro 3905
dne 3906
intro 3907
intro 3908
intro 3909
intro 3910
gen 3911
gen 3912
gen 3913
gen 3914
intro 3915
intro 3916
gen 3917
gen 3918
gen 3919
intro 3920
* 808 648
+ 775 3922
= 174 3923
imp 3924 89
all 3925
imp 3926 89
imp 3927 1336
all 3928
all 3929
* 454 388
+ 132 3931
s 3932
+ 3933 1
* 604 388
+ 256 3935
s 3936
* 3937 5
s 3938
= 3934 3939
imp 3940 89
all 3941
imp 3942 89
* 1 3939
+ 3944 3932
= 17 3945
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
imp 3943 3950
imp 3951 89
imp 3952 89
imp 3930 3953
imp 3954 89
imp 3955 89
imp 236 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 1769 3964
all 3965
* 775 0
+ 604 3967
= 174 3968
imp 3969 89
all 3970
imp 3971 89
imp 3972 1146
all 3973
all 3974
* 132 0
+ 117 3976
s 3977
+ 3978 1
* 256 0
+ 454 3980
s 3981
* 3982 5
s 3983
= 3979 3984
imp 3985 89
all 3986
imp 3987 89
* 1 3984
+ 3989 3977
= 17 3990
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
imp 3988 3995
imp 3996 89
imp 3997 89
imp 3975 3998
imp 3999 89
imp 4000 89
imp 236 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
ind 1769
imp 597 1336
all 4011
all 4012
* 454 0
+ 132 4014
s 4015
+ 4016 1
* 388 5
s 4018
= 4017 4019
imp 4020 89
all 4021
imp 4022 89
* 1 4019
+ 4024 4015
= 17 4025
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
imp 4023 4030
imp 4031 89
imp 4032 89
imp 4013 4033
imp 4034 89
imp 4035 89
imp 236 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
* 117 0
+ 17 4045
= 1 3977
= 3977 1
= 3977 118
mul0 117
law 4050
refl 4046
law 4052
subst 4049 4045 0 4051 4053
subst 4048 2067 17 2073 4054
subst 4047 4046 17 4055 4053
= 750 1392
imp 4057 89
all 4058
imp 4059 89
+ 1397 117
= 17 4061
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
imp 4060 4066
imp 4067 89
imp 4068 89
imp 1390 4069
imp 4070 89
imp 4071 89
imp 236 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
* 5 0
+ 1 4081
* 17 0
+ 5 4083
= 1 4084
= 4084 1
+ 1 0
add0 1
law 4088
= 4084 8
mul0 5
law 4091
refl 4082
law 4093
subst 4090 4081 0 4092 4094
subst 4086 4087 1 4089 4095
subst 4085 4082 1 4096 4094
subst 4080 1 4082 4097 1860
subst 4044 17 4046 4056 4098
mp 4009 4010 4099
= 59 1777
imp 4101 89
all 4102
imp 4103 89
imp 4104 266
all 4105
imp 4106 286
imp 4106 89
imp 4108 300
imp 4109 89
imp 4107 4110
imp 4111 89
imp 255 4112
imp 597 4113
all 4114
all 4115
* 256 646
+ 454 4117
s 4118
+ 4119 1
= 4120 4019
imp 4121 89
all 4122
imp 4123 89
+ 4024 4118
= 17 4125
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
imp 4124 4130
imp 4131 89
imp 4132 89
imp 4116 4133
imp 4134 89
imp 4135 89
imp 236 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
+ 117 2018
+ 132 4145
* 132 198
+ 117 4147
+ 132 2037
+ 454 4149
= 4150 1
+ 2019 1963
* 454 6
+ 132 4153
= 1 4154
= 4154 1
+ 2019 132
+ 117 4157
* 5 454
+ 4159 1
+ 132 4160
+ 4159 133
= 4161 4162
spec 3820 2019 3821
spec 4163 132 4164
= 4154 133
= 4153 1
+ 51 5
* 454 4168
= 4169 1
+ 132 2019
spec 1980 2019 1981
* 454 51
+ 4173 2037
= 4174 1
+ 132 2018
+ 454 2037
= 4177 1863
* 1 454
= 2038 4179
spec 66 132 1860
spec 4180 1 4181
refl 4176
law 4183
subst 4178 2018 2019 4182 4184
+ 1 2037
= 4174 4186
spec 53 132 1860
refl 2034
law 4189
subst 4187 2011 132 4188 4190
subst 4175 4176 4171 4185 4191
* 454 221
+ 4173 2038
= 4193 4194
* 256 8
* 256 5
* 256 1
+ 4197 4198
= 4196 4199
all 4200
spec 74 132 1860
spec 4201 51 4202
spec 4195 1 4203
subst 4170 2034 4171 4192 4204
subst 4170 4171 4157 4172 4205
= 4153 2038
= 6 1
+ 1 51
spec 15 1 1860
spec 14 51 4210
+ 5 51
= 1 4212
= 4212 1
s 4087
+ 5 0
s 4216
= 4217 198
refl 4215
law 4219
subst 4218 4087 1 4089 4220
addS 1 0
law 4222
subst 4214 4215 198 4221 4223
refl 4209
law 4225
subst 4213 4209 198 4224 4226
subst 4208 4209 221 4211 4227
refl 4147
law 4229
subst 4207 198 221 4228 4230
subst 4167 2033 4157 4206 4231
refl 4148
law 4233
subst 4166 4147 4157 4232 4234
subst 4156 4158 4152 4165 4235
subst 4155 4148 4152 4236 4234
+ 2019 117
+ 132 4238
+ 4159 132
+ 454 4240
= 4241 1
+ 2019 1973
+ 4159 1975
= 4244 4160
refl 4243
law 4246
subst 4245 1973 1963 1982 4247
+ 454 4160
+ 4159 1863
= 4249 4250
spec 1992 2019 1993
spec 4251 117 4252
subst 4242 4243 4152 4248 4253
= 4150 1863
= 4149 1
+ 117 2019
spec 2006 2019 2007
= 4149 133
refl 4145
law 4260
subst 4259 2018 2019 4182 4261
subst 4256 4257 4238 4258 4262
refl 4146
law 4264
subst 4255 4145 4238 4263 4265
subst 4151 4239 4152 4254 4266
subst 4151 4152 4148 4237 4267
* 1323 256
+ 808 4269
+ 1323 4270
= 174 4271
imp 4272 89
all 4273
imp 4274 89
imp 4275 4113
all 4276
all 4277
* 775 132
+ 604 4279
+ 775 4280
s 4281
* 4282 5
s 4283
= 750 4284
imp 4285 89
all 4286
imp 4287 89
* 1 4284
+ 4289 117
= 17 4290
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
imp 4288 4295
imp 4296 89
imp 4297 89
imp 4278 4298
imp 4299 89
imp 4300 89
imp 236 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
+ 5 70
+ 17 4310
* 17 198
+ 5 4312
+ 17 153
+ 117 4314
= 4315 1
* 1 17
+ 5 17
+ 4317 4318
* 117 6
+ 17 4320
= 1 4321
= 4321 1
+ 4317 17
+ 5 4324
* 5 117
+ 4326 1
+ 17 4327
+ 4326 25
= 4328 4329
+ 117 8
+ 5 118
= 4331 4332
all 4333
spec 34 5 1860
spec 4334 4317 4335
spec 4330 17 4336
= 4321 25
= 4320 1
* 17 221
* 117 4168
= 4341 1
+ 17 4317
spec 2049 4317 2050
* 17 51
+ 4345 70
+ 2009 153
= 4347 1
+ 17 70
+ 117 153
= 4350 118
* 1 117
= 343 4352
spec 66 17 1860
spec 4353 1 4354
refl 4349
law 4356
subst 4351 70 4317 4355 4357
+ 1 153
= 4347 4359
spec 53 17 1860
refl 4346
law 4362
subst 4360 4345 17 4361 4363
subst 4348 4349 4343 4358 4364
* 117 221
+ 2009 343
= 4366 4367
* 132 8
* 132 5
+ 4370 2018
= 4369 4371
all 4372
spec 74 17 1860
spec 4373 51 4374
spec 4368 1 4375
subst 4342 4346 4343 4365 4376
subst 4342 4343 4324 4344 4377
= 4320 343
refl 4312
law 4380
subst 4379 198 221 4228 4381
subst 4339 4340 4324 4378 4382
refl 4313
law 4384
subst 4338 4312 4324 4383 4385
subst 4323 4325 4319 4337 4386
subst 4322 4313 4319 4387 4385
+ 4317 5
+ 17 4389
+ 4326 17
+ 117 4391
= 4392 1
+ 4317 18
+ 4326 1369
= 4395 4327
spec 2049 5 2050
refl 4394
law 4398
subst 4396 18 4318 4397 4399
+ 117 4327
+ 4326 118
= 4401 4402
+ 132 8
+ 5 133
= 4404 4405
all 4406
spec 34 17 1860
spec 4407 4317 4408
spec 4403 5 4409
subst 4393 4394 4319 4400 4410
= 4315 118
= 4314 1
+ 5 4317
= 25 42
spec 15 5 1860
spec 4415 4317 4416
= 4314 25
refl 4310
law 4419
subst 4418 70 4317 4355 4420
subst 4413 4414 4389 4417 4421
refl 4311
law 4423
subst 4412 4310 4389 4422 4424
subst 4316 4390 4319 4411 4425
subst 4316 4319 4313 4388 4426
= 174 4270
imp 4428 89
all 4429
imp 4430 89
imp 4431 4113
all 4432
all 4433
s 4280
* 4435 5
s 4436
= 750 4437
imp 4438 89
all 4439
imp 4440 89
* 1 4437
+ 4442 117
= 17 4443
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
imp 4441 4448
imp 4449 89
imp 4450 89
imp 4434 4451
imp 4452 89
imp 4453 89
imp 236 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
+ 256 117
s 4463
+ 4464 1
= 4465 4284
imp 4466 89
all 4467
imp 4468 89
+ 4289 4463
= 17 4470
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
imp 4469 4475
imp 4476 89
imp 4477 89
imp 4278 4478
imp 4479 89
imp 4480 89
imp 236 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 4462 4489
imp 768 1529
all 4491
all 4492
imp 4493 859
imp 4494 89
imp 4495 89
imp 236 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
+ 1777 256
= 174 4505
imp 4506 89
all 4507
imp 4508 89
imp 4509 1529
all 4510
all 4511
s 2134
+ 4513 1
+ 808 132
s 4515
* 4516 5
s 4517
= 4514 4518
imp 4519 89
all 4520
imp 4521 89
* 1 4518
+ 4523 2134
= 17 4524
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
imp 4522 4529
imp 4530 89
imp 4531 89
imp 4512 4532
imp 4533 89
imp 4534 89
imp 236 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 4504 4543
all 4544
= 174 808
imp 4546 89
all 4547
imp 4548 89
imp 4549 1336
all 4550
all 4551
+ 648 1
* 1245 5
s 4554
= 4553 4555
imp 4556 89
all 4557
imp 4558 89
* 1 4555
+ 4560 454
= 17 4561
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
imp 4559 4566
imp 4567 89
imp 4568 89
imp 4552 4569
imp 4570 89
imp 4571 89
imp 236 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
= 174 1323
imp 4581 89
all 4582
imp 4583 89
imp 4584 4113
all 4585
all 4586
* 2224 5
s 4588
= 750 4589
imp 4590 89
all 4591
imp 4592 89
* 1 4589
+ 4594 117
= 17 4595
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
imp 4593 4600
imp 4601 89
imp 4602 89
imp 4587 4603
imp 4604 89
imp 4605 89
imp 236 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 768 1795
all 4615
all 4616
imp 4617 859
imp 4618 89
imp 4619 89
imp 236 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
+ 1516 256
= 174 4629
imp 4630 89
all 4631
imp 4632 89
imp 4633 1795
all 4634
all 4635
+ 1323 132
s 4637
* 4638 5
s 4639
= 1682 4640
imp 4641 89
all 4642
imp 4643 89
* 1 4640
+ 4645 1680
= 17 4646
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
imp 4644 4651
imp 4652 89
imp 4653 89
imp 4636 4654
imp 4655 89
imp 4656 89
imp 236 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
imp 4628 4665
all 4666
all 4667
imp 4614 4668
spec 1711 132 1860
spec 4669 17 4670
mp 4580 4671 1860
spec 4545 4145 4672
spec 4490 4310 4673
mp 1769 4674 1860
subst 4309 4311 4313 4427 4675
subst 4144 4146 4148 4268 4676
intro 4677
gen 4678
mp 3966 4100 4679
intro 4680
intro 4681
gen 4682
gen 4683
gen 4684
gen 4685
mp 1776 3921 4686
intro 4687
imp 878 1146
all 4689
all 4690
imp 4691 898
imp 4692 89
imp 4693 89
imp 236 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
+ 775 874
= 174 4703
imp 4704 89
all 4705
imp 4706 89
imp 4707 1146
all 4708
all 4709
+ 256 646
s 4711
* 4712 5
s 4713
= 1682 4714
imp 4715 89
all 4716
imp 4717 89
* 1 4714
+ 4719 1680
= 17 4720
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
imp 4718 4725
imp 4726 89
imp 4727 89
imp 4710 4728
imp 4729 89
imp 4730 89
imp 236 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 4702 4739
all 4740
imp 1708 4741
all 4742
imp 240 855
all 4744
all 4745
imp 4746 987
imp 4747 89
imp 4748 89
imp 236 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
+ 604 0
= 174 4758
imp 4759 89
all 4760
imp 4761 89
imp 4762 855
all 4763
all 4764
s 1973
+ 4766 1
+ 454 0
s 4768
* 4769 5
s 4770
= 4767 4771
imp 4772 89
all 4773
imp 4774 89
* 1 4771
+ 4776 1973
= 17 4777
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
imp 4775 4782
imp 4783 89
imp 4784 89
imp 4765 4785
imp 4786 89
imp 4787 89
imp 236 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 4757 4796
all 4797
ind 1708
+ 775 0
= 174 4800
imp 4801 89
all 4802
imp 4803 89
imp 4804 1146
all 4805
all 4806
+ 256 0
s 4808
* 4809 5
s 4810
= 1682 4811
imp 4812 89
all 4813
imp 4814 89
* 1 4811
+ 4816 1680
= 17 4817
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
imp 4815 4822
imp 4823 89
imp 4824 89
imp 4807 4825
imp 4826 89
imp 4827 89
imp 236 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4746 309
imp 4837 89
imp 4838 89
imp 236 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 240 1146
all 4848
all 4849
imp 4850 309
imp 4851 89
imp 4852 89
imp 236 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
imp 4850 987
imp 4862 89
imp 4863 89
imp 236 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
imp 4872 3448
imp 4861 4873
imp 240 1336
all 4875
all 4876
= 647 223
imp 4878 89
all 4879
imp 4880 89
+ 228 132
= 17 4882
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
imp 4881 4887
imp 4888 89
imp 4889 89
imp 4877 4890
imp 4891 89
imp 4892 89
imp 236 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 4877 987
imp 4902 89
imp 4903 89
imp 236 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4912 109
imp 4901 4913
all 4914
imp 1018 4113
all 4916
all 4917
imp 4918 1087
imp 4919 89
imp 4920 89
imp 236 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
imp 4918 1037
imp 4930 89
imp 4931 89
imp 236 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
imp 4940 109
imp 4929 4941
all 4942
all 4943
spec 1195 17 1860
spec 4944 0 4945
spec 4915 0 4946
spec 4874 1 4947
spec 320 17 1860
mp 4847 4948 4949
mp 4757 4950 1860
imp 597 1146
all 4952
all 4953
+ 4769 1
= 4955 4019
imp 4956 89
all 4957
imp 4958 89
+ 4024 4768
= 17 4960
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
imp 4959 4965
imp 4966 89
imp 4967 89
imp 4954 4968
imp 4969 89
imp 4970 89
imp 236 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
= 1 2069
refl 2067
law 4981
subst 4980 2067 17 2073 4982
imp 1715 4069
imp 4984 89
imp 4985 89
imp 236 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
all 4992
imp 4993 89
= 1 2067
add0 5
law 4996
refl 4216
law 4998
subst 4995 4216 5 4997 4999
subst 4994 5 4216 5000 1860
subst 4979 17 2067 4983 5001
subst 4836 0 1 4951 5002
intro 5003
gen 5004
mp 4798 4799 5005
imp 1431 89
all 5007
imp 768 4113
all 5009
all 5010
imp 5011 859
imp 5012 89
imp 5013 89
imp 236 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
spec 949 117 1860
spec 5025 5 5026
+ 808 1245
= 174 5028
imp 5029 89
all 5030
imp 5031 89
imp 5032 1336
all 5033
all 5034
+ 1341 1
+ 604 648
s 5037
* 5038 5
s 5039
= 5036 5040
imp 5041 89
all 5042
imp 5043 89
* 1 5040
+ 5045 1340
= 17 5046
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
imp 5044 5051
imp 5052 89
imp 5053 89
imp 5035 5054
imp 5055 89
imp 5056 89
imp 236 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
+ 808 604
= 174 5066
imp 5067 89
all 5068
imp 5069 89
imp 5070 1336
all 5071
all 5072
+ 604 454
s 5074
* 5075 5
s 5076
= 4465 5077
imp 5078 89
all 5079
imp 5080 89
* 1 5077
+ 5082 4463
= 17 5083
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
imp 5081 5088
imp 5089 89
imp 5090 89
imp 5073 5091
imp 5092 89
imp 5093 89
imp 236 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 260 1161
all 5103
imp 5104 89
+ 1323 2224
= 174 5106
imp 5107 89
all 5108
imp 5109 89
imp 5110 4113
all 5111
all 5112
s 4703
* 5114 5
s 5115
= 4514 5116
imp 5117 89
all 5118
imp 5119 89
* 1 5116
+ 5121 2134
= 17 5122
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
imp 5120 5127
imp 5128 89
imp 5129 89
imp 5113 5130
imp 5131 89
imp 5132 89
imp 236 5133
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
imp 5104 199
imp 5105 109
imp 5143 89
imp 5142 5144
imp 1249 1336
all 5146
all 5147
= 647 1255
imp 5149 89
all 5150
imp 5151 89
+ 1260 132
= 17 5153
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
imp 5152 5158
imp 5159 89
imp 5160 89
imp 5148 5161
imp 5162 89
imp 5163 89
imp 236 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 1387 4113
all 5173
all 5174
imp 5175 1406
imp 5176 89
imp 5177 89
imp 236 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
all 5184
imp 5185 89
= 174 2224
imp 5187 89
all 5188
imp 5189 89
imp 5190 4113
all 5191
all 5192
s 874
* 5194 5
s 5195
= 750 5196
imp 5197 89
all 5198
imp 5199 89
* 1 5196
+ 5201 117
= 17 5202
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
imp 5200 5207
imp 5208 89
imp 5209 89
imp 5193 5210
imp 5211 89
imp 5212 89
imp 236 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
imp 458 265
imp 1107 5222
all 5223
imp 5224 1281
imp 5224 89
imp 5226 1283
imp 5227 89
imp 5225 5228
imp 5229 89
imp 5221 5230
imp 5186 5231
imp 4549 1529
all 5233
all 5234
= 647 4555
imp 5236 89
all 5237
imp 5238 89
+ 4560 132
= 17 5240
imp 5241 89
all 5242
imp 5243 89
imp 5244 89
imp 5239 5245
imp 5246 89
imp 5247 89
imp 5235 5248
imp 5249 89
imp 5250 89
imp 236 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
all 5257
imp 5258 89
= 174 1799
imp 5260 89
all 5261
imp 5262 89
imp 5263 1529
all 5264
all 5265
s 1245
* 5267 5
s 5268
= 750 5269
imp 5270 89
all 5271
imp 5272 89
* 1 5269
+ 5274 117
= 17 5275
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
imp 5273 5280
imp 5281 89
imp 5282 89
imp 5266 5283
imp 5284 89
imp 5285 89
imp 236 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 260 265
imp 846 5295
all 5296
imp 5297 1281
imp 5297 89
imp 5299 1283
imp 5300 89
imp 5298 5301
imp 5302 89
imp 5294 5303
imp 5259 5304
all 5305
imp 1018 1795
all 5307
all 5308
imp 5309 1087
imp 5310 89
imp 5311 89
imp 236 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 1249 1795
all 5321
all 5322
imp 5323 1269
imp 5324 89
imp 5325 89
imp 236 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
imp 1137 1161
all 5335
imp 5336 1281
imp 5336 89
imp 5338 1283
imp 5339 89
imp 5337 5340
imp 5341 89
imp 5334 5342
imp 5320 5343
all 5344
all 5345
spec 1316 132 1860
spec 5346 17 5347
spec 5306 1 5348
spec 5232 5 5349
mp 1431 5350 1860
mp 5172 5351 1860
mp 5143 1860 1860
intro 5353
intro 5354
mp 5145 5352 5355
intro 5356
dne 5357
mp 5105 5358 1860
refl 5
law 5360
subst 958 5 1 5359 5361
+ 604 132
s 5363
+ 5364 1
= 5365 4019
imp 5366 89
all 5367
imp 5368 89
+ 4024 5363
= 17 5370
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
imp 5369 5375
imp 5376 89
imp 5377 89
imp 4116 5378
imp 5379 89
imp 5380 89
imp 236 5381
imp 5382 89
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
+ 132 173
= 1681 1
+ 51 1557
+ 454 388
= 1 5393
= 5393 1
+ 132 1999
+ 454 2001
= 5397 1
+ 51 138
+ 51 1680
= 5400 221
spec 1980 17 1981
refl 5399
law 5403
subst 5401 138 1557 5402 5404
+ 454 221
+ 51 1863
= 5406 5407
spec 1992 51 1993
spec 5408 17 5409
subst 5398 5399 5392 5405 5410
= 5393 1863
refl 5390
law 5413
subst 5412 173 1999 2083 5414
subst 5395 5396 5392 5411 5415
subst 5394 5390 5392 5416 5414
+ 1557 51
+ 117 454
+ 5419 51
= 5420 1
+ 51 132
+ 17 5422
+ 117 221
+ 51 118
= 5424 5425
spec 4407 51 4408
spec 5426 132 5427
+ 132 51
+ 17 5429
+ 454 51
+ 117 5431
= 5432 118
spec 1980 51 1981
refl 5430
law 5435
subst 5433 5429 5422 5434 5436
+ 5419 1
+ 117 1863
= 5438 5439
+ 3824 1
= 5441 4404
all 5442
spec 23 17 1860
spec 5443 132 5444
spec 5440 51 5445
subst 5421 5430 5423 5437 5446
subst 5421 5423 5392 5428 5447
s 1557
= 1 5420
+ 1557 0
s 5451
+ 5419 0
s 5453
= 5454 198
add0 1557
law 5456
refl 5452
law 5458
subst 5455 5451 1557 5457 5459
addS 1557 0
law 5461
subst 5421 5452 5449 5460 5462
refl 5418
law 5464
subst 5450 5418 5449 5463 5465
= 1681 198
refl 1576
law 5468
subst 5467 138 1557 5402 5469
subst 5391 5449 5418 5466 5470
subst 5391 5418 5392 5448 5471
subst 5391 5392 5390 5417 5472
+ 1323 775
s 5474
= 174 5475
imp 5476 89
all 5477
imp 5478 89
imp 5479 4113
all 5480
all 5481
s 1318
s 5483
* 5484 5
s 5485
= 750 5486
imp 5487 89
all 5488
imp 5489 89
* 1 5486
+ 5491 117
= 17 5492
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
imp 5490 5497
imp 5498 89
imp 5499 89
imp 5482 5500
imp 5501 89
imp 5502 89
imp 236 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
refl 118
law 5512
= 59 1340
imp 5514 89
all 5515
imp 5516 89
imp 5517 265
imp 260 5518
all 5519
imp 5520 89
= 174 5474
imp 5522 89
all 5523
imp 5524 89
imp 5525 4113
all 5526
all 5527
* 5483 5
s 5529
= 750 5530
imp 5531 89
all 5532
imp 5533 89
* 1 5530
+ 5535 117
= 17 5536
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
imp 5534 5541
imp 5542 89
imp 5543 89
imp 5528 5544
imp 5545 89
imp 5546 89
imp 236 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
= 59 5074
imp 5556 89
all 5557
imp 5558 89
imp 5559 265
imp 1107 5560
all 5561
imp 5562 89
imp 5563 5511
imp 5555 5564
imp 878 1529
all 5566
all 5567
imp 5568 898
imp 5569 89
imp 5570 89
imp 236 5571
imp 5572 89
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
imp 850 5579
imp 4504 5580
all 5581
spec 913 132 1860
spec 5582 138 5583
spec 5565 118 5584
mp 5102 5585 1860
imp 5520 5104
imp 5104 5520
imp 5588 89
imp 5587 5589
= 59 2977
imp 5591 89
all 5592
imp 5593 89
imp 5594 265
imp 1107 5595
all 5596
imp 1107 1440
all 5598
imp 5597 5599
imp 5599 5597
imp 5601 89
imp 5600 5602
imp 5603 89
spec 1647 132 1860
spec 5604 17 5605
mp 5587 1860 1860
intro 5607
intro 5608
mp 5590 5606 5609
intro 5610
dne 5611
mp 5520 5612 1860
mp 5104 1860 5613
intro 5614
mp 5521 5586 5615
subst 5511 118 118 5513 5616
subst 5389 1576 5390 5473 5617
subst 5141 1 5 5362 5618
mp 5065 1860 5619
intro 5620
mp 5142 1860 1860
intro 5622
intro 5623
mp 5145 5352 5624
intro 5625
dne 5626
mp 5104 5627 1860
subst 958 5 198 5628 5361
+ 604 646
s 5630
+ 5631 1
= 5632 4019
imp 5633 89
all 5634
imp 5635 89
+ 4024 5630
= 17 5637
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
imp 5636 5642
imp 5643 89
imp 5644 89
imp 4116 5645
imp 5646 89
imp 5647 89
imp 236 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
s 118
+ 117 198
s 3824
= 5659 1
+ 51 2048
+ 132 6
= 1 5662
= 5662 1
+ 132 4168
= 5665 1
+ 51 3824
= 5667 221
spec 2006 1 2007
refl 5425
law 5670
subst 5668 118 2048 5669 5671
+ 132 221
+ 51 133
= 5673 5674
spec 3820 51 3821
spec 5675 1 5676
subst 5666 5425 5661 5672 5677
= 5662 133
refl 5658
law 5680
subst 5679 198 221 4228 5681
subst 5664 5424 5661 5678 5682
subst 5663 5658 5661 5683 5681
+ 2048 51
+ 3812 51
= 5686 1
+ 1 2001
+ 5 221
+ 51 8
= 5689 5690
spec 34 1 1860
spec 33 51 5692
spec 5691 117 5693
+ 1 1945
+ 5 5429
= 5696 8
spec 2006 51 2007
refl 5695
law 5699
subst 5697 1945 2001 5698 5700
+ 3812 1
= 5702 4405
spec 23 1 1860
spec 22 117 5704
spec 5703 51 5705
subst 5687 5695 5688 5701 5706
subst 5687 5688 5661 5694 5707
s 2048
= 1 5686
+ 2048 0
s 5711
+ 3812 0
s 5713
= 5714 198
add0 2048
law 5716
refl 5712
law 5718
subst 5715 5711 2048 5717 5719
addS 2048 0
law 5721
subst 5687 5712 5709 5720 5722
refl 5685
law 5724
subst 5710 5685 5709 5723 5725
= 5659 198
refl 5657
law 5728
subst 5727 118 2048 5669 5729
subst 5660 5709 5685 5726 5730
subst 5660 5685 5661 5708 5731
subst 5660 5661 5658 5684 5732
= 916 5486
imp 5734 89
all 5735
imp 5736 89
+ 5491 388
= 17 5738
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
imp 5737 5743
imp 5744 89
imp 5745 89
imp 5482 5746
imp 5747 89
imp 5748 89
imp 236 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 5562 5757
imp 5555 5758
imp 5568 929
imp 5760 89
imp 5761 89
imp 236 5762
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 848 5770
imp 4504 5771
all 5772
spec 944 132 1860
spec 5773 138 5774
spec 5759 118 5775
mp 5102 5776 1860
mp 5588 1860 1860
intro 5778
intro 5779
mp 5590 5606 5780
intro 5781
dne 5782
mp 5104 5783 1860
mp 5520 5777 5784
subst 5511 5657 5658 5733 5785
subst 5656 1576 5390 5473 5786
subst 5141 198 5 5629 5787
mp 5065 1860 5788
intro 5789
mp 5105 5621 5790
intro 5791
dne 5792
intro 5793
imp 5175 4069
imp 5795 89
imp 5796 89
imp 236 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
= 4514 5530
imp 5806 89
all 5807
imp 5808 89
+ 5535 2134
= 17 5810
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
imp 5809 5815
imp 5816 89
imp 5817 89
imp 5528 5818
imp 5819 89
imp 5820 89
imp 236 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5805 5829
spec 5830 1 1860
mp 1431 5831 1860
mp 5102 5794 5832
mp 5065 1860 5833
intro 5834
gen 5835
mp 5008 5027 5836
intro 5837
dne 5838
intro 5839
gen 5840
intro 5841
gen 5842
mp 4743 5006 5843
intro 5844
gen 5845
gen 5846
mp 1712 4688 5847
intro 5848
= 59 1973
imp 5850 89
all 5851
imp 5852 89
imp 5853 265
imp 583 5854
spec 5855 1 1860
mp 264 5856 1860
= 70 132
imp 5858 89
all 5859
imp 5860 89
= 70 3824
imp 5862 89
all 5863
imp 5864 89
imp 1451 5865
imp 5861 5866
spec 1622 1 1860
spec 1621 17 5868
spec 5867 5 5869
mp 264 5870 1860
mp 373 5871 1860
mp 1638 5857 5872
intro 5873
intro 5874
gen 5875
intro 5876
mp 1642 1860 5877
spec 871 1 1860
mp 264 5879 1860
imp 5865 1451
imp 5861 5881
spec 1633 1 1860
spec 1632 17 5883
spec 5882 5 5884
mp 264 5885 1860
mp 1638 5886 1860
mp 373 5880 5887
intro 5888
intro 5889
gen 5890
intro 5891
mp 1643 5878 5892
intro 5893
gen 5894
gen 5895
mp 1648 5849 5896
intro 5897
= 2018 17
imp 5899 89
all 5900
imp 5901 89
= 2018 1369
imp 5903 89
all 5904
= 2038 117
imp 5906 89
all 5907
imp 5908 89
+ 1973 1
= 5910 132
imp 5911 89
all 5912
imp 5913 89
= 4198 5
imp 5915 89
all 5916
imp 5917 89
refl 17
law 5919
subst 1053 17 0 1860 5920
spec 92 132 1860
subst 5918 0 17 5921 5922
intro 5923
= 118 0
imp 5925 89
all 5926
imp 5927 89
spec 1628 17 1860
+ 1963 1
+ 0 132
= 5930 5931
imp 5932 89
all 5933
imp 5934 89
+ 0 5
= 5441 5936
imp 5937 89
all 5938
imp 5939 89
= 133 0
imp 5941 89
all 5942
imp 5943 89
imp 5940 5944
= 2200 18
imp 5946 89
all 5947
imp 5948 89
= 1863 17
imp 5950 89
all 5951
imp 5952 89
imp 5949 5953
all 5954
spec 171 17 1860
spec 5955 0 5956
spec 5945 117 5957
= 5910 5931
imp 5959 89
all 5960
imp 5961 89
= 5930 1973
imp 5963 89
all 5964
imp 5965 89
= 3833 1975
imp 5967 89
all 5968
imp 5969 89
+ 1975 1
= 5971 5
imp 5972 89
all 5973
imp 5974 89
= 3833 5
imp 5976 89
all 5977
imp 5978 89
imp 5975 5979
imp 5970 5980
+ 0 117
+ 454 256
+ 5983 1
= 5984 17
imp 5985 89
all 5986
imp 5987 89
= 5984 5
imp 5989 89
all 5990
imp 5991 89
imp 113 5992
imp 5988 5993
all 5994
+ 17 117
spec 130 5996 1860
spec 5995 1369 5997
spec 5981 5982 5998
= 5996 1369
= 1963 1
imp 6001 5979
spec 115 5996 1860
spec 6002 1369 6003
= 1 1973
spec 2006 17 2007
refl 1369
law 6007
subst 6005 1369 5996 6006 6008
mp 6000 6004 6009
mp 5966 5999 6010
= 133 5931
imp 6012 89
all 6013
imp 6014 89
= 5971 454
imp 6016 89
all 6017
imp 6018 89
= 1863 5
imp 6020 89
all 6021
imp 6022 89
imp 6023 5975
imp 6019 6024
+ 1941 1
= 6026 17
imp 6027 89
all 6028
imp 6029 89
= 6026 5
imp 6031 89
all 6032
imp 6033 89
imp 113 6034
imp 6030 6035
all 6036
spec 130 1369 1860
spec 6037 117 6038
spec 6025 5982 6039
mp 5914 6040 1860
= 117 5982
= 132 1
imp 6043 6023
spec 115 117 1860
spec 6044 5982 6045
= 1 5931
spec 3 117 1860
refl 5982
law 6049
subst 6047 5982 117 6048 6050
mp 6042 6046 6051
mp 6015 6041 6052
mp 5962 6011 6053
mp 5935 5958 6054
mp 5928 5929 6055
mp 3369 5924 6056
intro 6057
+ 2037 1
= 6059 132
imp 6060 89
all 6061
imp 6062 89
= 5910 2037
imp 6064 89
all 6065
imp 6066 89
* 256 17
= 5971 6068
imp 6069 89
all 6070
imp 6071 89
+ 6068 1
= 6073 5
imp 6074 89
all 6075
imp 6076 89
imp 6077 5975
imp 6072 6078
spec 6037 2018 6038
spec 6079 117 6080
= 1369 2018
= 1973 1
imp 6083 5975
spec 115 1369 1860
spec 6084 2018 6085
= 1 2037
refl 2018
law 6088
subst 6087 2018 1369 1860 6089
mp 6082 6086 6090
mp 6067 6081 6091
* 454 17
+ 6093 1
= 6094 132
imp 6095 89
all 6096
imp 6097 89
= 6059 6093
imp 6099 89
all 6100
imp 6101 89
* 256 117
= 6073 6103
imp 6104 89
all 6105
imp 6106 89
+ 6103 1
= 6108 5
imp 6109 89
all 6110
imp 6111 89
imp 6112 6077
imp 6107 6113
+ 1740 1
= 6115 17
imp 6116 89
all 6117
imp 6118 89
= 6115 5
imp 6120 89
all 6121
imp 6122 89
imp 113 6123
imp 6119 6124
all 6125
spec 130 2018 1860
spec 6126 4370 6127
spec 6114 117 6128
= 6073 4197
imp 6130 89
all 6131
imp 6132 89
imp 113 6133
imp 2966 6134
* 604 17
+ 6136 1
* 604 5
= 6137 6138
imp 6139 89
all 6140
imp 6141 89
imp 113 6142
imp 2976 6143
all 6144
* 775 17
+ 6146 1
= 6147 153
imp 6148 89
all 6149
imp 6150 89
imp 113 6151
imp 2989 6152
all 6153
all 6154
spec 162 132 1860
spec 6155 132 6156
spec 6145 1 6157
spec 6135 5 6158
mp 2962 6159 3004
imp 377 369
spec 211 5 1860
spec 6161 1 6162
mp 205 6163 1860
mp 209 6160 6164
mp 6102 6129 6165
= 4370 117
= 6093 1
imp 6168 6112
spec 115 4370 1860
spec 6169 117 6170
mp 6167 6171 1860
mp 6098 6166 6172
mp 6063 6092 6173
mp 5914 6058 6174
mp 5909 1860 6175
intro 6176
= 4198 132
imp 6178 89
all 6179
imp 6180 89
spec 6179 1 1860
+ 132 2038
= 6183 1973
+ 1 4197
= 6185 2005
= 4197 132
imp 6186 6187
+ 1 6136
= 6189 13
= 6136 5
imp 6190 6191
all 6192
spec 46 2038 1860
spec 6193 117 6194
spec 6188 132 6195
+ 454 4197
= 6197 1
+ 6093 2038
+ 6103 4197
= 6200 1
* 454 25
* 256 140
= 6203 1
= 6203 4198
refl 6202
law 6206
subst 6205 25 5 1860 6207
subst 6204 2037 1973 1860 6208
= 1 6203
* 256 118
+ 6103 4198
= 6211 6212
* 604 8
* 604 1
+ 6138 6215
= 6214 6216
all 6217
spec 74 454 1860
spec 6218 17 6219
spec 6213 1 6220
subst 6210 6202 6199 6221 6207
subst 6201 6202 1973 6209 6222
= 6197 6185
= 1 6103
refl 6093
law 6226
subst 6225 6093 132 1860 6227
refl 6183
law 6229
subst 6224 132 6093 6228 6230
subst 6198 6199 1973 6223 6231
mp 6184 6196 6232
mp 5906 6182 6233
intro 6234
mp 6181 1860 6235
intro 6236
gen 6237
mp 112 1860 6238
intro 6239
dne 6240
mp 5909 1860 6241
intro 6242
mp 205 6177 6243
intro 6244
dne 6245
mp 5909 1860 6246
intro 6247
gen 6248
mp 5905 1860 6249
intro 6250
dne 6251
mp 5902 1860 6252
intro 6253
gen 6254
mp 346 1860 6255
intro 6256
dne 6257
intro 6258
intro 6259
gen 6260
gen 6261
gen 6262
mp 1634 5898 6263
intro 6264
spec 219 1 1860
spec 218 0 6266
mp 1627 6267 1860
spec 102 1 1860
mp 102 6268 6269
intro 6270
gen 6271
mp 1629 6265 6272
intro 6273
imp 5905 89
= 2038 1973
imp 6276 89
all 6277
imp 6278 89
= 4369 1369
spec 6277 8 1860
* 454 18
= 6282 1
+ 6093 2037
= 6284 1
subst 4259 2018 17 1860 4261
= 6284 4186
refl 4371
law 6288
subst 6287 4370 117 1860 6289
subst 6285 4145 1369 6286 6290
= 6202 6199
spec 4201 5 4202
spec 6292 1 6293
subst 6283 4371 1369 6291 6294
mp 6280 6281 6295
intro 6296
mp 6279 1860 6297
intro 6298
gen 6299
mp 5901 1860 6300
intro 6301
dne 6302
mp 6275 1860 6303
intro 6304
gen 6305
mp 346 1860 6306
intro 6307
dne 6308
intro 6309
intro 6310
gen 6311
gen 6312
gen 6313
mp 1623 6274 6314
intro 6315
mp 1597 1860 1860
intro 6317
intro 6318
mp 1599 1860 6319
intro 6320
dne 6321
mp 330 6322 1860
= 647 1957
imp 6324 89
all 6325
imp 6326 89
+ 5 438
s 6328
+ 6329 1
= 6330 1957
imp 6331 89
all 6332
imp 6333 89
= 647 6329
imp 6335 89
all 6336
imp 6337 89
+ 17 2012
s 6339
= 4553 6340
imp 6341 89
all 6342
imp 6343 89
+ 6340 1
= 6345 5
imp 6346 89
all 6347
imp 6348 89
= 4553 5
imp 6350 89
all 6351
imp 6352 89
imp 6349 6353
imp 6344 6354
= 3513 17
imp 6356 89
all 6357
imp 6358 89
= 3513 5
imp 6360 89
all 6361
imp 6362 89
imp 113 6363
imp 6359 6364
all 6365
+ 1 69
s 6367
spec 130 388 1860
spec 6366 6368 6369
spec 6355 1601 6370
= 388 6368
= 646 1
imp 6373 6353
spec 115 388 1860
spec 6374 6368 6375
= 646 198
= 531 1
* 5 17
+ 1 6379
= 1 6328
= 6328 8
spec 4353 5 4354
refl 6367
law 6384
subst 6382 69 6379 6383 6385
subst 6381 6367 6380 6386 6385
+ 6379 1
+ 1962 1
+ 1 1962
= 6389 6390
spec 15 6379 1860
spec 6391 1 6392
= 531 13
refl 1589
law 6395
subst 6394 69 6379 6383 6396
subst 6378 6388 6380 6393 6397
subst 6378 6380 6367 6387 6398
= 1 531
subst 6400 1589 117 1860 6396
subst 6043 1589 6367 6399 6401
refl 388
law 6403
subst 6377 117 6367 6402 6404
mp 6372 6376 6405
mp 6338 6371 6406
+ 2015 1
= 6408 1957
imp 6409 89
all 6410
imp 6411 89
= 6330 2015
imp 6413 89
all 6414
imp 6415 89
= 6345 2016
imp 6417 89
all 6418
imp 6419 89
+ 2016 1
= 6421 5
imp 6422 89
all 6423
imp 6424 89
imp 6425 6349
imp 6420 6426
* 454 132
+ 117 6428
s 6429
+ 6430 1
= 6431 17
imp 6432 89
all 6433
imp 6434 89
= 6431 5
imp 6436 89
all 6437
imp 6438 89
imp 113 6439
imp 6435 6440
all 6441
+ 17 69
spec 130 6368 1860
spec 6442 6443 6444
spec 6427 1601 6445
+ 438 1
= 6447 438
imp 6448 89
all 6449
imp 6450 89
= 174 132
imp 6452 89
all 6453
imp 6454 89
+ 2012 1
= 6456 5
imp 6457 89
all 6458
imp 6459 89
= 6345 3824
imp 6461 89
all 6462
imp 6463 89
imp 6460 6464
imp 6455 6465
= 750 454
imp 6467 89
all 6468
imp 6469 89
s 1369
+ 6471 1
= 6472 561
imp 6473 89
all 6474
imp 6475 89
imp 113 6476
imp 6470 6477
all 6478
spec 1586 1 1860
spec 1585 17 6480
spec 6479 69 6481
spec 6466 69 6482
mp 509 6483 1860
spec 97 69 1860
mp 6451 6484 6485
mp 6416 6446 6486
= 6443 1601
= 2015 1
imp 6489 6425
spec 115 6443 1860
spec 6490 1601 6491
+ 6379 17
= 1 1957
= 1957 1
* 17 4168
= 2000 1
+ 17 6379
spec 2049 6379 2050
+ 4345 69
= 2010 1
= 2015 118
refl 6443
law 6503
subst 6502 69 6379 6383 6504
+ 1 438
= 2010 6506
refl 6500
law 6508
subst 6507 4345 17 4361 6509
subst 6501 6443 6498 6505 6510
spec 4368 5 4375
subst 6497 6500 6498 6511 6512
subst 6497 6498 6493 6499 6513
= 1957 343
= 173 1
spec 4415 51 4416
= 1 1864
= 1864 1
= 2068 198
refl 4217
law 6521
subst 6520 4216 5 4997 6522
addS 5 0
law 6524
subst 6519 4217 6 6523 6525
refl 4212
law 6527
subst 6518 4212 6 6526 6528
subst 6516 4212 4168 6517 6529
refl 1601
law 6531
subst 6515 6 4168 6530 6532
subst 6495 6496 6493 6514 6533
subst 6494 1601 6493 6534 6532
subst 6489 6498 6493 6499 6505
subst 6489 6493 1601 6535 6536
mp 6488 6492 6537
mp 6412 6487 6538
mp 6334 6407 6539
intro 6540
mp 1590 1860 1860
intro 6542
intro 6543
mp 1592 1860 6544
intro 6545
dne 6546
mp 1590 6541 6547
intro 6548
mp 509 1860 1860
intro 6550
intro 6551
mp 1592 1860 6552
intro 6553
dne 6554
mp 509 6549 6555
intro 6556
mp 1593 6557 1860
mp 6327 1860 6558
intro 6559
gen 6560
mp 1595 6323 6561
intro 6562
dne 6563
intro 6564
intro 6565
gen 6566
gen 6567
gen 6568
mp 1610 6316 6569
intro 6570
+ 646 17
+ 6572 1
= 6573 140
imp 6574 89
all 6575
imp 6576 89
= 1577 6572
imp 6578 89
all 6579
imp 6580 89
+ 648 117
= 1682 6582
imp 6583 89
all 6584
imp 6585 89
+ 6582 1
= 6587 5
imp 6588 89
all 6589
imp 6590 89
= 1682 5
imp 6592 89
all 6593
imp 6594 89
imp 6591 6595
imp 6586 6596
= 5036 17
imp 6598 89
all 6599
imp 6600 89
= 5036 5
imp 6602 89
all 6603
imp 6604 89
imp 113 6605
imp 6601 6606
all 6607
+ 388 5
s 140
spec 130 6610 1860
spec 6608 6609 6611
spec 6597 25 6612
= 6610 6609
= 1576 1
imp 6615 6595
spec 115 6610 1860
spec 6616 6609 6617
= 1 6572
s 133
= 647 6620
spec 11 117 1860
spec 6621 5 6622
refl 6609
law 6624
subst 6619 6609 6610 6623 6625
mp 6614 6618 6626
mp 6581 6613 6627
= 4553 132
imp 6629 89
all 6630
imp 6631 89
= 6587 3824
imp 6633 89
all 6634
imp 6635 89
imp 126 6636
imp 6632 6637
= 3513 454
imp 6639 89
all 6640
imp 6641 89
+ 874 17
+ 6643 1
= 6644 561
imp 6645 89
all 6646
imp 6647 89
imp 113 6648
imp 6642 6649
all 6650
= 2532 117
imp 6652 89
all 6653
imp 6654 89
+ 1245 17
+ 6656 1
= 6657 140
imp 6658 89
all 6659
imp 6660 89
imp 113 6661
imp 6655 6662
all 6663
all 6664
spec 149 388 1860
spec 6665 17 6666
spec 6651 5 6667
spec 6638 1 6668
mp 1478 6669 1860
mp 113 6670 1860
mp 6577 6628 6671
intro 6672
intro 6673
gen 6674
gen 6675
gen 6676
gen 6677
mp 1587 6571 6678
intro 6679
+ 1323 1245
= 174 6681
imp 6682 89
all 6683
imp 6684 89
imp 6685 971
all 6686
all 6687
+ 775 648
s 6689
* 6690 5
s 6691
= 647 6692
imp 6693 89
all 6694
imp 6695 89
* 1 6692
+ 6697 132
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
imp 236 6709
imp 6710 89
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
all 6715
imp 6716 89
imp 6685 1529
all 6718
all 6719
= 750 6692
imp 6721 89
all 6722
imp 6723 89
+ 6697 117
= 17 6725
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
imp 6724 6730
imp 6731 89
imp 6732 89
imp 6720 6733
imp 6734 89
imp 6735 89
imp 236 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
imp 6744 1562
imp 6717 6745
all 6746
all 6747
imp 1566 6748
all 6749
+ 808 0
= 174 6751
imp 6752 89
all 6753
imp 6754 89
imp 6755 971
all 6756
all 6757
s 4758
* 6759 5
s 6760
= 647 6761
imp 6762 89
all 6763
imp 6764 89
* 1 6761
+ 6766 132
= 17 6767
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
imp 6765 6772
imp 6773 89
imp 6774 89
imp 6758 6775
imp 6776 89
imp 6777 89
imp 236 6778
imp 6779 89
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
all 6784
imp 6785 89
imp 6755 4113
all 6787
all 6788
= 750 6761
imp 6790 89
all 6791
imp 6792 89
+ 6766 117
= 17 6794
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
imp 6793 6799
imp 6800 89
imp 6801 89
imp 6789 6802
imp 6803 89
imp 6804 89
imp 236 6805
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
+ 5996 1
= 6814 3824
imp 6815 89
all 6816
imp 6817 89
imp 6813 6818
imp 6786 6819
all 6820
all 6821
ind 1566
= 4318 118
= 5996 1
= 5930 5
imp 6826 89
all 6827
imp 6828 89
imp 6825 6829
spec 115 4318 1860
spec 6830 118 6831
= 1973 133
imp 4549 4113
all 6834
all 6835
imp 6836 4569
imp 6837 89
imp 6838 89
imp 236 6839
imp 6840 89
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
= 750 4555
imp 6848 89
all 6849
imp 6850 89
+ 4560 117
= 17 6852
imp 6853 89
all 6854
imp 6855 89
imp 6856 89
imp 6851 6857
imp 6858 89
imp 6859 89
imp 6836 6860
imp 6861 89
imp 6862 89
imp 236 6863
imp 6864 89
imp 6865 89
all 6866
imp 6867 89
imp 6868 89
all 6869
imp 6870 89
imp 4584 1529
all 6872
all 6873
= 647 4589
imp 6875 89
all 6876
imp 6877 89
+ 4594 132
= 17 6879
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
imp 6878 6884
imp 6885 89
imp 6886 89
imp 6874 6887
imp 6888 89
imp 6889 89
imp 236 6890
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
all 6896
imp 6897 89
imp 6874 4603
imp 6899 89
imp 6900 89
imp 236 6901
imp 6902 89
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
all 6907
imp 6908 89
imp 6909 109
imp 6898 6910
= 647 1801
imp 6912 89
all 6913
imp 6914 89
+ 1806 132
= 17 6916
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
imp 6915 6921
imp 6922 89
imp 6923 89
imp 1798 6924
imp 6925 89
imp 6926 89
imp 236 6927
imp 6928 89
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
all 6933
imp 6934 89
imp 1826 109
imp 6935 6936
all 6937
imp 1018 1842
all 6939
all 6940
imp 6941 1087
imp 6942 89
imp 6943 89
imp 236 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
imp 6941 1037
imp 6953 89
imp 6954 89
imp 236 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 6963 109
imp 6952 6964
all 6965
all 6966
spec 1195 454 1860
spec 6967 132 6968
spec 6938 1 6969
spec 6911 17 6970
imp 597 1529
all 6972
all 6973
= 647 4019
imp 6975 89
all 6976
imp 6977 89
+ 4024 132
= 17 6979
imp 6980 89
all 6981
imp 6982 89
imp 6983 89
imp 6978 6984
imp 6985 89
imp 6986 89
imp 6974 6987
imp 6988 89
imp 6989 89
imp 236 6990
imp 6991 89
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
all 6996
imp 6997 89
+ 132 0
add0 132
law 7000
subst 6998 6999 132 7001 1860
mp 6871 6971 7002
mp 6847 7003 1860
refl 1
law 7005
subst 1283 1 17 7004 7006
subst 6833 17 1 7007 6008
= 5996 2048
imp 4549 971
all 7010
all 7011
= 3513 4555
imp 7013 89
all 7014
imp 7015 89
+ 4560 256
= 17 7017
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
imp 7016 7022
imp 7023 89
imp 7024 89
imp 7012 7025
imp 7026 89
imp 7027 89
imp 236 7028
imp 7029 89
imp 7030 89
all 7031
imp 7032 89
imp 7033 89
all 7034
imp 7035 89
imp 7012 5248
imp 7037 89
imp 7038 89
imp 236 7039
imp 7040 89
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
imp 4584 971
all 7048
all 7049
= 4553 4589
imp 7051 89
all 7052
imp 7053 89
+ 4594 454
= 17 7055
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
imp 7054 7060
imp 7061 89
imp 7062 89
imp 7050 7063
imp 7064 89
imp 7065 89
imp 236 7066
imp 7067 89
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
imp 7050 4603
imp 7075 89
imp 7076 89
imp 236 7077
imp 7078 89
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
all 7083
imp 7084 89
= 17 1
imp 7085 7086
imp 7074 7087
imp 1781 971
all 7089
all 7090
imp 7091 6924
imp 7092 89
imp 7093 89
imp 236 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
imp 7099 89
all 7100
imp 7101 89
imp 7091 1815
imp 7103 89
imp 7104 89
imp 236 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
imp 7113 109
imp 7102 7114
all 7115
spec 1102 132 1860
spec 7116 5 7117
spec 7088 117 7118
imp 597 971
all 7120
all 7121
= 4553 4019
imp 7123 89
all 7124
imp 7125 89
+ 4024 454
= 17 7127
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
imp 7126 7132
imp 7133 89
imp 7134 89
imp 7122 7135
imp 7136 89
imp 7137 89
imp 236 7138
imp 7139 89
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
all 7144
imp 7145 89
subst 7146 6999 132 7001 1860
mp 7047 7119 7147
mp 7036 7148 1860
refl 4318
law 7150
subst 7009 5 117 7149 7151
subst 6825 1369 118 7008 7152
mp 6824 6832 7153
intro 7154
intro 7155
gen 7156
gen 7157
mp 6822 6823 7158
+ 1777 775
= 174 7160
imp 7161 89
all 7162
imp 7163 89
imp 7164 971
all 7165
all 7166
+ 808 256
s 7168
* 7169 5
s 7170
= 750 7171
imp 7172 89
all 7173
imp 7174 89
* 1 7171
+ 7176 117
= 17 7177
imp 7178 89
all 7179
imp 7180 89
imp 7181 89
imp 7175 7182
imp 7183 89
imp 7184 89
imp 7167 7185
imp 7186 89
imp 7187 89
imp 236 7188
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
all 7197
spec 1243 3826 1860
= 5438 2093
imp 7200 89
all 7201
imp 7202 89
+ 1516 808
= 174 7204
imp 7205 89
all 7206
imp 7207 89
imp 7208 1842
all 7209
all 7210
s 1479
* 7212 5
s 7213
= 750 7214
imp 7215 89
all 7216
imp 7217 89
* 1 7214
+ 7219 117
= 17 7220
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
imp 7218 7225
imp 7226 89
imp 7227 89
imp 7211 7228
imp 7229 89
imp 7230 89
imp 236 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
imp 7239 89
all 7240
spec 1940 4463 1942
+ 132 256
+ 7243 1
= 7244 2134
imp 7245 89
all 7246
imp 7247 89
= 952 1487
imp 7249 89
all 7250
imp 7251 89
= 59 7168
imp 7253 89
all 7254
imp 7255 89
= 1 1487
imp 957 7257
imp 7256 7258
all 7259
imp 7260 89
imp 7252 7261
imp 7262 89
imp 7263 89
+ 5 604
+ 7265 1
= 7266 2147
imp 7267 89
all 7268
imp 7269 89
= 1 132
= 117 6
imp 7263 7272
= 117 5
imp 7264 7274
imp 7275 89
imp 7273 7276
s 7204
= 174 7278
imp 7279 89
all 7280
imp 7281 89
imp 7282 971
all 7283
all 7284
s 7212
* 7286 5
s 7287
= 3513 7288
imp 7289 89
all 7290
imp 7291 89
* 1 7288
+ 7293 256
= 17 7294
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
imp 7292 7299
imp 7300 89
imp 7301 89
imp 7285 7302
imp 7303 89
imp 7304 89
imp 236 7305
imp 7306 89
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
all 7311
imp 7312 89
imp 7208 971
all 7314
all 7315
= 647 7214
imp 7317 89
all 7318
imp 7319 89
+ 7219 132
= 17 7321
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
imp 7320 7326
imp 7327 89
imp 7328 89
imp 7316 7329
imp 7330 89
imp 7331 89
imp 236 7332
imp 7333 89
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
all 7338
imp 7339 89
+ 1782 1323
= 174 7341
imp 7342 89
all 7343
imp 7344 89
imp 7345 971
all 7346
all 7347
s 7160
* 7349 5
s 7350
= 4553 7351
imp 7352 89
all 7353
imp 7354 89
* 1 7351
+ 7356 454
= 17 7357
imp 7358 89
all 7359
imp 7360 89
imp 7361 89
imp 7355 7362
imp 7363 89
imp 7364 89
imp 7348 7365
imp 7366 89
imp 7367 89
imp 236 7368
imp 7369 89
imp 7370 89
all 7371
imp 7372 89
imp 7373 89
all 7374
imp 7375 89
s 7341
= 174 7377
imp 7378 89
all 7379
imp 7380 89
imp 7381 971
all 7382
all 7383
s 7349
* 7385 5
s 7386
= 750 7387
imp 7388 89
all 7389
imp 7390 89
* 1 7387
+ 7392 117
= 17 7393
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
imp 7391 7398
imp 7399 89
imp 7400 89
imp 7384 7401
imp 7402 89
imp 7403 89
imp 236 7404
imp 7405 89
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
all 7410
imp 7411 89
= 952 7168
imp 7413 89
all 7414
imp 7415 89
= 59 1479
imp 7417 89
all 7418
imp 7419 89
= 1 7168
imp 957 7421
imp 7420 7422
all 7423
imp 7424 89
imp 7416 7425
imp 7426 89
= 1 173
imp 7427 7428
imp 7427 89
imp 7430 958
imp 7431 89
imp 7429 7432
imp 7433 89
imp 7412 7434
imp 7376 7435
+ 1829 1777
= 174 7437
imp 7438 89
all 7439
imp 7440 89
imp 7441 971
all 7442
all 7443
* 7278 5
s 7445
= 647 7446
imp 7447 89
all 7448
imp 7449 89
* 1 7446
+ 7451 132
= 17 7452
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
imp 7450 7457
imp 7458 89
imp 7459 89
imp 7444 7460
imp 7461 89
imp 7462 89
imp 236 7463
imp 7464 89
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
all 7469
imp 7470 89
s 7437
= 174 7472
imp 7473 89
all 7474
imp 7475 89
imp 7476 971
all 7477
all 7478
s 7278
* 7480 5
s 7481
= 750 7482
imp 7483 89
all 7484
imp 7485 89
* 1 7482
+ 7487 117
= 17 7488
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
imp 7486 7493
imp 7494 89
imp 7495 89
imp 7479 7496
imp 7497 89
imp 7498 89
imp 236 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
= 952 1479
imp 7508 89
all 7509
imp 7510 89
= 59 7160
imp 7512 89
all 7513
imp 7514 89
= 1 1479
imp 957 7516
imp 7515 7517
all 7518
imp 7519 89
imp 7511 7520
imp 7521 89
imp 7522 1281
imp 7522 89
imp 7524 1283
imp 7525 89
imp 7523 7526
imp 7527 89
imp 7507 7528
imp 7471 7529
all 7530
spec 1291 5363 1860
spec 7531 5 7532
spec 7436 117 7533
mp 7340 7534 1860
= 2532 4019
imp 7536 89
all 7537
imp 7538 89
+ 4024 604
= 17 7540
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
imp 7539 7545
imp 7546 89
imp 7547 89
imp 7122 7548
imp 7549 89
imp 7550 89
imp 236 7551
imp 7552 89
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
all 7557
imp 7558 89
= 6689 1
+ 132 604
+ 51 7561
= 1 1488
= 1488 1
+ 7561 51
+ 454 775
+ 7566 51
= 7567 1
+ 51 604
+ 132 7569
spec 5408 604 5409
+ 604 51
+ 132 7572
+ 775 51
+ 454 7574
= 7575 1863
+ 1 775
= 2120 7577
spec 15 604 1860
spec 7578 51 7579
refl 7573
law 7581
subst 7576 7572 7569 7580 7582
+ 7566 1
+ 454 2120
= 7584 7585
+ 2315 1
= 7587 1989
all 7588
spec 23 132 1860
spec 7589 604 7590
spec 7586 51 7591
subst 7568 7573 7570 7583 7592
subst 7568 7570 7562 7571 7593
s 7561
= 1 7567
+ 7561 0
s 7597
+ 7566 0
s 7599
= 7600 198
add0 7561
law 7602
refl 7598
law 7604
subst 7601 7597 7561 7603 7605
addS 7561 0
law 7607
subst 7568 7598 7595 7606 7608
refl 7565
law 7610
subst 7596 7565 7595 7609 7611
= 1488 198
spec 7578 132 7579
refl 5364
law 7615
subst 7613 5363 7561 7614 7616
subst 7564 7595 7565 7612 7617
subst 7564 7565 7562 7594 7618
subst 7563 5364 7562 7619 7616
+ 604 5422
+ 51 454
+ 775 7622
= 7623 1
+ 51 5363
+ 51 1487
= 7626 221
refl 7625
law 7628
subst 7627 5363 7561 7614 7629
+ 775 221
+ 51 2120
= 7631 7632
+ 808 8
+ 5 3284
= 7634 7635
all 7636
spec 34 604 1860
spec 7637 51 7638
spec 7633 132 7639
subst 7624 7625 7562 7630 7640
= 6689 2120
= 648 1
= 1 5431
= 5431 1
s 6999
= 4769 198
refl 7646
law 7648
subst 7647 6999 132 7001 7649
addS 132 0
law 7651
subst 7645 7646 646 7650 7652
refl 5429
law 7654
subst 7644 5429 646 7653 7655
subst 7643 5429 5422 5434 7656
refl 5630
law 7658
subst 7642 646 5422 7657 7659
subst 7560 7621 7562 7641 7660
subst 7560 7562 5364 7620 7661
subst 7559 5630 5364 7662 1860
mp 7313 7535 7663
mp 7275 1860 1860
intro 7665
intro 7666
mp 7277 7664 7667
intro 7668
dne 7669
mp 7264 7670 1860
refl 117
law 7672
subst 7271 117 5 7671 7673
= 2101 2134
imp 7675 89
all 7676
imp 7677 89
+ 17 256
+ 7679 1
= 7680 2100
imp 7681 89
all 7682
imp 7683 89
+ 117 604
+ 7685 1
= 7686 2990
imp 7687 89
all 7688
imp 7689 89
= 2991 5
imp 7691 89
all 7692
imp 7693 89
= 7686 5
imp 7695 89
all 7696
imp 7697 89
imp 7694 7698
imp 7690 7699
+ 132 775
+ 7701 1
= 7702 17
imp 7703 89
all 7704
imp 7705 89
= 7702 5
imp 7707 89
all 7708
imp 7709 89
imp 113 7710
imp 7706 7711
all 7712
+ 5 454
spec 130 7714 1860
spec 7713 1944 7715
spec 7700 2093 7716
imp 7345 1923
all 7718
all 7719
= 750 7351
imp 7721 89
all 7722
imp 7723 89
+ 7356 117
= 17 7725
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
imp 7724 7730
imp 7731 89
imp 7732 89
imp 7720 7733
imp 7734 89
imp 7735 89
imp 236 7736
imp 7737 89
imp 7738 89
all 7739
imp 7740 89
imp 7741 89
all 7742
imp 7743 89
= 7686 2114
imp 7745 89
all 7746
imp 7747 89
imp 7744 7748
imp 7376 7749
imp 7441 2371
all 7751
all 7752
= 750 7446
imp 7754 89
all 7755
imp 7756 89
+ 7451 117
= 17 7758
imp 7759 89
all 7760
imp 7761 89
imp 7762 89
imp 7757 7763
imp 7764 89
imp 7765 89
imp 7753 7766
imp 7767 89
imp 7768 89
imp 236 7769
imp 7770 89
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
all 7775
imp 7776 89
+ 17 775
+ 7778 1
= 7779 2710
imp 7780 89
all 7781
imp 7782 89
imp 7777 7783
imp 7471 7784
all 7785
spec 7786 5 1860
spec 7750 1 7787
mp 7340 7788 1860
mp 7239 7789 1860
mp 7684 7717 7790
= 2991 2114
imp 7792 89
all 7793
imp 7794 89
imp 113 7795
imp 3283 7796
+ 808 17
+ 7798 1
= 7799 2710
imp 7800 89
all 7801
imp 7802 89
imp 113 7803
imp 3288 7804
all 7805
= 3299 117
imp 7807 89
all 7808
imp 7809 89
= 3305 140
imp 7811 89
all 7812
imp 7813 89
imp 113 7814
imp 7810 7815
all 7816
all 7817
spec 149 256 1860
spec 7818 256 7819
spec 7806 1 7820
spec 7797 17 7821
spec 97 256 1860
mp 2976 7822 7823
imp 7282 1842
all 7825
all 7826
= 4553 7288
imp 7828 89
all 7829
imp 7830 89
+ 7293 454
= 17 7832
imp 7833 89
all 7834
imp 7835 89
imp 7836 89
imp 7831 7837
imp 7838 89
imp 7839 89
imp 7827 7840
imp 7841 89
imp 7842 89
imp 236 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
+ 1487 1
= 7852 1488
imp 7853 89
all 7854
imp 7855 89
+ 7168 1
= 7857 7169
imp 7858 89
all 7859
imp 7860 89
= 647 7351
imp 7862 89
all 7863
imp 7864 89
+ 7356 132
= 17 7866
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
imp 7865 7871
imp 7872 89
imp 7873 89
imp 7720 7874
imp 7875 89
imp 7876 89
imp 236 7877
imp 7878 89
imp 7879 89
all 7880
imp 7881 89
imp 7882 89
all 7883
imp 7884 89
imp 7381 1923
all 7886
all 7887
imp 7888 7401
imp 7889 89
imp 7890 89
imp 236 7891
imp 7892 89
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
all 7897
imp 7898 89
imp 7899 113
imp 7885 7900
imp 7861 7901
+ 1479 1
= 7903 7212
imp 7904 89
all 7905
imp 7906 89
imp 7753 7460
imp 7908 89
imp 7909 89
imp 236 7910
imp 7911 89
imp 7912 89
all 7913
imp 7914 89
imp 7915 89
all 7916
imp 7917 89
imp 7476 2371
all 7919
all 7920
imp 7921 7496
imp 7922 89
imp 7923 89
imp 236 7924
imp 7925 89
imp 7926 89
all 7927
imp 7928 89
imp 7929 89
all 7930
imp 7931 89
imp 7932 113
imp 7918 7933
imp 7907 7934
all 7935
+ 7160 1
= 7937 117
imp 7938 89
all 7939
imp 7940 89
+ 1910 1516
= 174 7942
imp 7943 89
all 7944
imp 7945 89
imp 7946 2456
all 7947
all 7948
* 7377 5
s 7950
= 647 7951
imp 7952 89
all 7953
imp 7954 89
* 1 7951
+ 7956 132
= 17 7957
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
imp 7955 7962
imp 7963 89
imp 7964 89
imp 7949 7965
imp 7966 89
imp 7967 89
imp 236 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
all 7974
imp 7975 89
imp 7976 3229
imp 7941 7977
all 7978
all 7979
spec 3269 5363 3271
spec 7980 5364 7981
spec 7936 1 7982
spec 7902 17 7983
spec 107 5363 1860
mp 7856 7984 7985
mp 7239 7986 1860
imp 597 1923
all 7988
all 7989
= 3513 4019
imp 7991 89
all 7992
imp 7993 89
+ 4024 256
= 17 7995
imp 7996 89
all 7997
imp 7998 89
imp 7999 89
imp 7994 8000
imp 8001 89
imp 8002 89
imp 7990 8003
imp 8004 89
imp 8005 89
imp 236 8006
imp 8007 89
imp 8008 89
all 8009
imp 8010 89
imp 8011 89
all 8012
imp 8013 89
subst 8014 5630 5364 7662 1860
mp 7851 7987 8015
mp 369 7824 8016
mp 7678 7791 8017
subst 7270 5 117 7674 8018
mp 7248 1860 8019
intro 8020
mp 7273 1860 1860
intro 8022
intro 8023
mp 7277 7664 8024
intro 8025
dne 8026
mp 7263 8027 1860
subst 7271 117 6 8028 7673
+ 388 604
+ 8030 1
= 8031 2114
imp 8032 89
all 8033
imp 8034 89
imp 7256 265
imp 1327 8036
all 8037
= 17 198
imp 8038 8039
imp 8038 89
imp 8041 7086
imp 8042 89
imp 8040 8043
imp 7420 265
imp 4104 8045
all 8046
imp 8047 1281
imp 8047 89
imp 8049 1283
imp 8050 89
imp 8048 8051
imp 8052 89
imp 7899 8053
imp 7885 8054
imp 7515 265
imp 1520 8056
all 8057
imp 8058 1281
imp 8058 89
imp 8060 1283
imp 8061 89
imp 8059 8062
imp 8063 89
imp 7932 8064
imp 7918 8065
all 8066
imp 2890 1087
imp 8068 89
imp 8069 89
imp 236 8070
imp 8071 89
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
all 8076
imp 8077 89
imp 1249 2456
all 8079
all 8080
imp 8081 1269
imp 8082 89
imp 8083 89
imp 236 8084
imp 8085 89
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
all 8090
imp 8091 89
imp 1786 1161
all 8093
imp 8094 1281
imp 8094 89
imp 8096 1283
imp 8097 89
imp 8095 8098
imp 8099 89
imp 8092 8100
imp 8078 8101
all 8102
all 8103
spec 1316 775 1860
spec 8104 5363 8105
spec 8067 1 8106
spec 8055 17 8107
mp 7239 8108 1860
mp 7851 8109 8015
mp 8040 1860 1860
intro 8111
intro 8112
mp 8044 8110 8113
intro 8114
dne 8115
imp 1327 265
imp 7256 8117
all 8118
imp 7420 1440
all 8120
imp 373 8045
all 8122
imp 8121 8123
spec 1446 5363 1860
spec 8124 775 8125
= 2258 1487
imp 8127 89
all 8128
imp 8129 89
= 2565 5
imp 8131 89
all 8132
imp 8133 89
imp 4104 265
imp 373 8135
all 8136
imp 1467 8137
imp 8134 8138
imp 2564 8139
spec 1471 775 1860
spec 8140 5363 8141
mp 2562 8142 1860
= 2120 1487
imp 8144 89
all 8145
imp 8146 89
imp 3360 8134
imp 2569 8148
= 2726 17
imp 8150 89
all 8151
imp 8152 89
= 2726 5
imp 8154 89
all 8155
imp 8156 89
imp 113 8157
imp 8153 8158
all 8159
spec 130 2224 1860
spec 8160 604 8161
spec 8149 5363 8162
mp 2560 8163 1860
+ 4800 1
= 8165 1487
imp 8166 89
all 8167
imp 8168 89
= 2120 4800
imp 8170 89
all 8171
imp 8172 89
= 3284 6751
imp 8174 89
all 8175
imp 8176 89
+ 6751 1
= 8178 5
imp 8179 89
all 8180
imp 8181 89
imp 8182 3360
imp 8177 8183
= 3299 17
imp 8185 89
all 8186
imp 8187 89
= 3299 5
imp 8189 89
all 8190
imp 8191 89
imp 113 8192
imp 8188 8193
all 8194
spec 130 604 1860
spec 8195 4758 8196
spec 8184 5363 8197
= 604 4758
= 775 1
imp 8200 3360
spec 115 604 1860
spec 8201 4758 8202
= 1 4800
add0 604
law 8205
refl 4758
law 8207
subst 8204 4758 604 8206 8208
mp 8199 8203 8209
mp 8173 8198 8210
= 7852 1487
imp 8212 89
all 8213
imp 8214 89
= 8178 7168
imp 8216 89
all 8217
imp 8218 89
= 7857 5
imp 8220 89
all 8221
imp 8222 89
imp 8223 8182
imp 8219 8224
+ 1323 0
+ 8226 1
= 8227 17
imp 8228 89
all 8229
imp 8230 89
= 8227 5
imp 8232 89
all 8233
imp 8234 89
imp 113 8235
imp 8231 8236
all 8237
spec 130 4758 1860
spec 8238 5363 8239
spec 8225 5363 8240
= 2 454
imp 8242 89
all 8243
imp 8244 89
= 8178 2710
imp 8246 89
all 8247
imp 8248 89
imp 102 8249
imp 3288 8250
spec 3313 0 3330
spec 8251 132 8252
mp 3283 8253 3333
spec 102 132 1860
mp 8245 8254 8255
mp 8169 8241 8256
= 5363 5363
= 1487 1
imp 8259 8223
spec 115 5363 1860
spec 8260 5363 8261
refl 5363
law 8263
mp 8258 8262 8264
mp 8215 8257 8265
mp 8169 8211 8266
mp 8147 8164 8267
mp 8130 8143 8268
mp 7263 8269 1860
mp 8119 8126 8270
mp 8038 8116 8271
subst 1053 17 198 8272 5920
s 7679
+ 8274 1
+ 604 6
= 8275 8276
imp 8277 89
all 8278
imp 8279 89
+ 173 256
+ 8281 1
= 8282 8274
imp 8283 89
all 8284
imp 8285 89
s 7685
= 8031 8287
imp 8288 89
all 8289
imp 8290 89
+ 8287 1
= 8292 5
imp 8293 89
all 8294
imp 8295 89
= 8031 5
imp 8297 89
all 8298
imp 8299 89
imp 8296 8300
imp 8291 8301
+ 256 198
+ 646 775
+ 8304 1
= 8305 17
imp 8306 89
all 8307
imp 8308 89
= 8305 5
imp 8310 89
all 8311
imp 8312 89
imp 113 8313
imp 8309 8314
all 8315
s 7714
+ 6 454
spec 130 8318 1860
spec 8316 8317 8319
spec 8302 8303 8320
= 8318 8317
= 8281 1
imp 8323 8300
spec 115 8318 1860
spec 8324 8317 8325
+ 51 7714
= 1 8274
= 8274 1
+ 7714 51
+ 7679 51
= 8331 1
+ 5 7622
+ 17 221
+ 51 25
= 8334 8335
spec 4334 51 4335
spec 8336 454 8337
+ 5 5431
+ 256 51
+ 17 8340
= 8341 25
+ 1 256
= 1944 8343
spec 15 454 1860
spec 8344 51 8345
refl 8339
law 8347
subst 8342 5431 7622 8346 8348
+ 17 1944
= 7680 8350
= 164 4331
all 8352
spec 23 5 1860
spec 8353 454 8354
spec 8351 51 8355
subst 8332 8339 8333 8349 8356
subst 8332 8333 8327 8338 8357
= 1 8331
+ 7714 0
s 8360
+ 7679 0
s 8362
= 8363 198
add0 7714
law 8365
refl 8361
law 8367
subst 8364 8360 7714 8366 8368
addS 7714 0
law 8370
subst 8332 8361 8317 8369 8371
refl 8330
law 8373
subst 8359 8330 8317 8372 8374
subst 8329 8330 8327 8358 8375
refl 8317
law 8377
subst 8328 8317 8327 8376 8378
+ 4168 454
+ 1999 1
= 8381 8335
+ 4168 1
= 8383 5690
all 8384
spec 23 51 1860
spec 8385 5 8386
spec 8382 454 8387
= 8281 8343
refl 8318
law 8390
subst 8389 6 4168 6530 8391
subst 8323 8380 8327 8388 8392
subst 8323 8327 8317 8379 8393
mp 8322 8326 8394
mp 8286 8321 8395
s 2100
+ 8397 1
= 8398 8276
imp 8399 89
all 8400
imp 8401 89
= 8275 8397
imp 8403 89
all 8404
imp 8405 89
s 2990
= 8292 8407
imp 8408 89
all 8409
imp 8410 89
+ 8407 1
= 8412 5
imp 8413 89
all 8414
imp 8415 89
imp 8416 8296
imp 8411 8417
s 7701
+ 8419 1
= 8420 17
imp 8421 89
all 8422
imp 8423 89
= 8420 5
imp 8425 89
all 8426
imp 8427 89
imp 113 8428
imp 8424 8429
all 8430
s 1944
spec 130 8317 1860
spec 8431 8432 8433
spec 8418 8303 8434
= 8292 6
imp 8436 89
all 8437
imp 8438 89
imp 7698 8439
spec 180 7714 1860
spec 8440 1944 8441
mp 7684 8442 7790
mp 8406 8435 8443
= 8432 8303
= 8397 1
imp 8446 8416
spec 115 8432 1860
spec 8447 8303 8448
+ 51 8343
= 1 8276
= 8276 1
+ 256 221
+ 604 4168
= 8454 1
+ 51 1944
+ 51 2100
= 8457 221
+ 1 604
= 1952 8459
spec 15 256 1860
spec 8460 1 8461
refl 8456
law 8463
subst 8458 1944 8343 8462 8464
+ 604 221
+ 51 1952
= 8466 8467
+ 775 8
+ 5 2120
= 8469 8470
all 8471
spec 34 256 1860
spec 8472 51 8473
spec 8468 1 8474
subst 8455 8456 8450 8465 8475
= 8276 1952
refl 8303
law 8478
subst 8477 198 221 4228 8479
subst 8452 8453 8450 8476 8480
subst 8451 8303 8450 8481 8479
+ 8343 51
+ 7265 51
= 8484 1
+ 51 256
+ 1 8486
spec 5691 256 5693
+ 1 8340
+ 5 7572
= 8490 8
spec 8460 51 8461
refl 8489
law 8493
subst 8491 8340 8486 8492 8494
+ 5 1952
= 7266 8496
spec 22 256 5704
spec 8497 51 8498
subst 8485 8489 8487 8495 8499
subst 8485 8487 8450 8488 8500
s 8343
= 1 8484
+ 8343 0
s 8504
+ 7265 0
s 8506
= 8507 198
add0 8343
law 8509
refl 8505
law 8511
subst 8508 8504 8343 8510 8512
addS 8343 0
law 8514
subst 8485 8505 8502 8513 8515
refl 8483
law 8517
subst 8503 8483 8502 8516 8518
= 8397 198
refl 8432
law 8521
subst 8520 1944 8343 8462 8522
subst 8446 8502 8483 8519 8523
subst 8446 8483 8450 8501 8524
subst 8446 8450 8303 8482 8525
mp 8445 8449 8526
mp 8402 8444 8527
mp 8280 8396 8528
subst 8035 198 17 8273 8529
subst 7270 6 117 8029 8530
mp 7248 1860 8531
intro 8532
mp 7264 8021 8533
intro 8534
dne 8535
mp 7248 1860 8536
intro 8537
gen 8538
mp 7241 7242 8539
intro 8540
dne 8541
mp 7203 1860 8542
intro 8543
gen 8544
mp 7198 7199 8545
intro 8546
dne 8547
intro 8548
intro 8549
gen 8550
gen 8551
intro 8552
gen 8553
mp 6750 7159 8554
intro 8555
intro 8556
intro 8557
intro 8558
gen 8559
gen 8560
gen 8561
gen 8562
mp 1575 6680 8563
intro 8564
= 70 117
imp 8566 89
all 8567
imp 8568 89
= 750 117
imp 8570 89
all 8571
imp 8572 89
spec 186 17 1860
= 750 17
imp 8575 89
all 8576
imp 8577 89
= 647 5
imp 8579 89
all 8580
imp 8581 89
imp 126 8582
imp 1478 8583
= 4553 17
imp 8585 89
all 8586
imp 8587 89
imp 113 6353
imp 8588 8589
all 8590
spec 130 173 1860
spec 8591 5 8592
spec 8584 17 8593
mp 8578 8594 1860
imp 3369 89
imp 197 126
imp 1614 8597
spec 1454 5 1860
spec 8598 17 8599
mp 8569 8600 1860
mp 8596 8601 1860
mp 465 8595 8602
mp 8573 8574 8603
intro 8604
mp 961 1860 1860
intro 8606
intro 8607
mp 963 1860 8608
intro 8609
dne 8610
spec 960 1 8611
mp 373 8612 1860
mp 957 8613 1860
subst 583 1 5 8614 1860
mp 8569 8605 8615
intro 8616
dne 8617
intro 8618
intro 8619
gen 8620
intro 8621
intro 8622
intro 8623
gen 8624
gen 8625
mp 1472 8565 8626
intro 8627
+ 153 1
= 8629 17
imp 8630 89
all 8631
imp 8632 89
= 118 153
imp 8634 89
all 8635
imp 8636 89
= 133 151
imp 8638 89
all 8639
imp 8640 89
= 152 5
imp 8642 89
all 8643
imp 8644 89
imp 8645 720
imp 8641 8646
imp 113 6023
imp 5953 8648
all 8649
spec 130 17 1860
spec 8650 70 8651
spec 8647 5 8652
= 133 4370
imp 8654 89
all 8655
imp 8656 89
imp 334 8657
spec 364 17 1860
spec 8658 1 8659
spec 3451 1 3452
mp 102 8661 6269
subst 196 0 1 1860 3457
mp 196 1860 8663
intro 8664
mp 3449 8662 8665
mp 334 8660 8666
mp 8637 8653 8667
= 153 1
imp 8669 8645
spec 115 70 1860
spec 8670 5 8671
mp 1448 8672 1860
mp 8633 8668 8673
intro 8674
mul0 17
law 8676
= 153 343
refl 70
law 8679
subst 8678 1 0 1860 8680
subst 8669 4083 0 8677 8681
= 1 153
subst 8683 70 5 1860 8680
subst 7086 70 0 8682 8684
mp 1456 1860 8685
intro 8686
mp 197 8675 8687
mp 122 1860 8688
intro 8689
gen 8690
mp 1450 1860 8691
intro 8692
dne 8693
intro 8694
intro 8695
gen 8696
gen 8697
mp 1455 8628 8698
intro 8699
mp 373 5880 1860
intro 8701
intro 8702
gen 8703
intro 8704
gen 8705
gen 8706
mp 1447 8700 8707
intro 8708
= 25 140
imp 8710 89
all 8711
imp 8712 89
imp 8713 89
imp 122 8714
+ 808 454
= 174 8716
imp 8717 89
all 8718
imp 8719 89
imp 8720 4113
all 8721
all 8722
* 4513 5
s 8724
= 647 8725
imp 8726 89
all 8727
imp 8728 89
* 1 8725
+ 8730 132
= 17 8731
imp 8732 89
all 8733
imp 8734 89
imp 8735 89
imp 8729 8736
imp 8737 89
imp 8738 89
imp 8723 8739
imp 8740 89
imp 8741 89
imp 236 8742
imp 8743 89
imp 8744 89
all 8745
imp 8746 89
imp 8747 89
all 8748
imp 8749 89
+ 1323 256
= 174 8751
imp 8752 89
all 8753
imp 8754 89
imp 8755 1529
all 8756
all 8757
s 2147
* 8759 5
s 8760
= 750 8761
imp 8762 89
all 8763
imp 8764 89
* 1 8761
+ 8766 117
= 17 8767
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
imp 8765 8772
imp 8773 89
imp 8774 89
imp 8758 8775
imp 8776 89
imp 8777 89
imp 236 8778
imp 8779 89
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
all 8784
imp 8785 89
= 8 138
imp 8787 89
all 8788
imp 8789 89
imp 8790 89
imp 720 8791
imp 8792 89
imp 8786 8793
imp 4509 1795
all 8795
all 8796
= 750 4518
imp 8798 89
all 8799
imp 8800 89
+ 4523 117
= 17 8802
imp 8803 89
all 8804
imp 8805 89
imp 8806 89
imp 8801 8807
imp 8808 89
imp 8809 89
imp 8797 8810
imp 8811 89
imp 8812 89
imp 236 8813
imp 8814 89
imp 8815 89
all 8816
imp 8817 89
imp 8818 89
all 8819
imp 8820 89
= 8 3826
imp 8822 89
all 8823
imp 8824 89
imp 8825 89
imp 6023 8826
imp 8827 89
imp 8821 8828
all 8829
imp 4633 1842
all 8831
all 8832
= 750 4640
imp 8834 89
all 8835
imp 8836 89
+ 4645 117
= 17 8838
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
imp 8837 8843
imp 8844 89
imp 8845 89
imp 8833 8846
imp 8847 89
imp 8848 89
imp 236 8849
imp 8850 89
imp 8851 89
all 8852
imp 8853 89
imp 8854 89
all 8855
imp 8856 89
imp 8857 1376
all 8858
all 8859
imp 6909 8860
imp 1322 1923
all 8862
all 8863
imp 8864 1357
imp 8865 89
imp 8866 89
imp 236 8867
imp 8868 89
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
all 8873
imp 8874 89
imp 8875 1376
all 8876
all 8877
imp 4628 8878
all 8879
spec 1382 454 1860
spec 8880 132 8881
spec 8861 17 8882
mp 6847 8883 1860
spec 8830 1 8884
spec 8794 5 8885
imp 6974 7135
imp 8887 89
imp 8888 89
imp 236 8889
imp 8890 89
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
all 8895
imp 8896 89
= 1 561
refl 133
law 8899
subst 8898 133 117 1860 8900
subst 8897 117 133 8901 1860
mp 8750 8886 8902
mp 122 1860 1860
intro 8904
intro 8905
mp 8715 8903 8906
intro 8907
dne 8908
mp 122 1860 8909
intro 8910
gen 8911
mp 136 1860 8912
intro 8913
dne 8914
intro 8915
intro 8916
intro 8917
gen 8918
gen 8919
gen 8920
gen 8921
gen 8922
mp 1439 8709 8923
intro 8924
imp 4707 1336
all 8926
all 8927
= 750 4714
imp 8929 89
all 8930
imp 8931 89
+ 4719 117
= 17 8933
imp 8934 89
all 8935
imp 8936 89
imp 8937 89
imp 8932 8938
imp 8939 89
imp 8940 89
imp 8928 8941
imp 8942 89
imp 8943 89
imp 236 8944
imp 8945 89
imp 8946 89
all 8947
imp 8948 89
imp 8949 89
all 8950
imp 8951 89
+ 117 173
= 8 8953
imp 8954 89
all 8955
imp 8956 89
imp 8957 89
imp 126 8958
imp 8959 89
imp 8952 8960
all 8961
imp 1378 8962
all 8963
imp 4762 1146
all 8965
all 8966
= 750 4771
imp 8968 89
all 8969
imp 8970 89
+ 4776 117
= 17 8972
imp 8973 89
all 8974
imp 8975 89
imp 8976 89
imp 8971 8977
imp 8978 89
imp 8979 89
imp 8967 8980
imp 8981 89
imp 8982 89
imp 236 8983
imp 8984 89
imp 8985 89
all 8986
imp 8987 89
imp 8988 89
all 8989
imp 8990 89
= 8 2067
imp 8992 89
all 8993
imp 8994 89
imp 8995 89
imp 113 8996
imp 8997 89
imp 8991 8998
all 8999
ind 1378
imp 7086 126
spec 115 5 1860
spec 9002 1 9003
= 4553 1392
imp 9005 89
all 9006
imp 9007 89
+ 1397 454
= 17 9009
imp 9010 89
all 9011
imp 9012 89
imp 9013 89
imp 9008 9014
imp 9015 89
imp 9016 89
imp 1390 9017
imp 9018 89
imp 9019 89
imp 236 9020
imp 9021 89
imp 9022 89
all 9023
imp 9024 89
imp 9025 89
all 9026
imp 9027 89
imp 4080 7086
imp 9028 9029
imp 6836 5248
imp 9031 89
imp 9032 89
imp 236 9033
imp 9034 89
imp 9035 89
all 9036
imp 9037 89
imp 9038 89
all 9039
imp 9040 89
imp 6871 109
imp 9041 9042
all 9043
imp 1018 1529
all 9045
all 9046
imp 9047 1087
imp 9048 89
imp 9049 89
imp 236 9050
imp 9051 89
imp 9052 89
all 9053
imp 9054 89
imp 9055 89
all 9056
imp 9057 89
imp 9047 1037
imp 9059 89
imp 9060 89
imp 236 9061
imp 9062 89
imp 9063 89
all 9064
imp 9065 89
imp 9066 89
all 9067
imp 9068 89
imp 9069 109
imp 9058 9070
all 9071
all 9072
spec 1195 117 1860
spec 9073 17 9074
spec 9044 5 9075
spec 9030 1 9076
mp 1190 9077 1860
imp 4013 6987
imp 9079 89
imp 9080 89
imp 236 9081
imp 9082 89
imp 9083 89
all 9084
imp 9085 89
imp 9086 89
all 9087
imp 9088 89
subst 9089 2067 17 2073 1860
mp 1160 9078 9090
mp 109 9004 9091
mp 113 1860 9092
= 1 4216
spec 115 1 1860
spec 114 4216 9095
subst 958 5 1 9091 5361
subst 109 5 4216 5000 9097
mp 9094 9096 9098
mp 8995 9093 9099
intro 9100
intro 9101
gen 9102
mp 9000 9001 9103
imp 5070 4113
all 9105
all 9106
= 750 5077
imp 9108 89
all 9109
imp 9110 89
+ 5082 117
= 17 9112
imp 9113 89
all 9114
imp 9115 89
imp 9116 89
imp 9111 9117
imp 9118 89
imp 9119 89
imp 9107 9120
imp 9121 89
imp 9122 89
imp 236 9123
imp 9124 89
imp 9125 89
all 9126
imp 9127 89
imp 9128 89
all 9129
imp 9130 89
imp 9131 89
all 9132
imp 4504 89
all 9134
imp 9135 89
spec 949 132 1860
spec 9136 140 9137
= 133 17
imp 9139 89
all 9140
imp 9141 89
+ 132 388
= 25 9143
imp 9144 89
all 9145
imp 9146 89
imp 9147 89
imp 9142 9148
imp 9149 89
= 8 1973
imp 9151 89
all 9152
imp 9153 89
imp 9154 89
imp 720 9155
imp 9156 89
imp 1107 5518
all 9158
imp 9159 89
+ 454 646
= 8 9161
imp 9162 89
all 9163
imp 9164 89
imp 9165 89
imp 6023 9166
imp 9167 89
imp 9159 199
imp 9160 109
imp 9170 89
imp 9169 9171
s 5066
= 174 9173
imp 9174 89
all 9175
imp 9176 89
imp 9177 4113
all 9178
all 9179
s 5075
* 9181 5
s 9182
= 647 9183
imp 9184 89
all 9185
imp 9186 89
* 1 9183
+ 9188 132
= 17 9189
imp 9190 89
all 9191
imp 9192 89
imp 9193 89
imp 9187 9194
imp 9195 89
imp 9196 89
imp 9180 9197
imp 9198 89
imp 9199 89
imp 236 9200
imp 9201 89
imp 9202 89
all 9203
imp 9204 89
imp 9205 89
all 9206
imp 9207 89
imp 5525 1529
all 9209
all 9210
= 647 5530
imp 9212 89
all 9213
imp 9214 89
+ 5535 132
= 17 9216
imp 9217 89
all 9218
imp 9219 89
imp 9220 89
imp 9215 9221
imp 9222 89
imp 9223 89
imp 9211 9224
imp 9225 89
imp 9226 89
imp 236 9227
imp 9228 89
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
all 9233
imp 9234 89
imp 5479 1529
all 9236
all 9237
imp 9238 5500
imp 9239 89
imp 9240 89
imp 236 9241
imp 9242 89
imp 9243 89
all 9244
imp 9245 89
imp 9246 89
all 9247
imp 9248 89
imp 846 5560
all 9250
imp 9251 1281
imp 9251 89
imp 9253 1283
imp 9254 89
imp 9252 9255
imp 9256 89
imp 9249 9257
imp 9235 9258
+ 1777 808
= 174 9260
imp 9261 89
all 9262
imp 9263 89
imp 9264 1795
all 9265
all 9266
* 9173 5
s 9268
= 647 9269
imp 9270 89
all 9271
imp 9272 89
* 1 9269
+ 9274 132
= 17 9275
imp 9276 89
all 9277
imp 9278 89
imp 9279 89
imp 9273 9280
imp 9281 89
imp 9282 89
imp 9267 9283
imp 9284 89
imp 9285 89
imp 236 9286
imp 9287 89
imp 9288 89
all 9289
imp 9290 89
imp 9291 89
all 9292
imp 9293 89
s 9260
= 174 9295
imp 9296 89
all 9297
imp 9298 89
imp 9299 1795
all 9300
all 9301
s 9173
* 9303 5
s 9304
= 750 9305
imp 9306 89
all 9307
imp 9308 89
* 1 9305
+ 9310 117
= 17 9311
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
imp 9309 9316
imp 9317 89
imp 9318 89
imp 9302 9319
imp 9320 89
imp 9321 89
imp 236 9322
imp 9323 89
imp 9324 89
all 9325
imp 9326 89
imp 9327 89
all 9328
imp 9329 89
= 59 1318
imp 9331 89
all 9332
imp 9333 89
imp 9334 265
imp 1137 9335
all 9336
imp 9337 1281
imp 9337 89
imp 9339 1283
imp 9340 89
imp 9338 9341
imp 9342 89
imp 9330 9343
imp 9294 9344
all 9345
imp 1249 1842
all 9347
all 9348
imp 9349 1269
imp 9350 89
imp 9351 89
imp 236 9352
imp 9353 89
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
all 9358
imp 9359 89
imp 1327 1161
all 9361
imp 9362 1281
imp 9362 89
imp 9364 1283
imp 9365 89
imp 9363 9366
imp 9367 89
imp 9360 9368
imp 6952 9369
all 9370
all 9371
spec 1316 454 1860
spec 9372 138 9373
spec 9346 1 9374
spec 9259 5 9375
mp 9131 9376 1860
= 1 1681
subst 9378 1576 5392 5472 5469
subst 5395 5392 1576 9379 5416
subst 8897 5390 1576 9380 1860
mp 9208 9377 9381
mp 9170 1860 1860
intro 9383
intro 9384
mp 9172 9382 9385
intro 9386
dne 9387
mp 9160 9388 1860
subst 958 5 1 9389 5361
= 8 9143
imp 9391 89
all 9392
imp 9393 89
mp 720 1860 1860
= 5910 9143
imp 9396 89
all 9397
imp 9398 89
= 25 1975
imp 9400 89
all 9401
imp 9402 89
imp 5975 113
imp 9403 9404
spec 130 1 1860
spec 129 1369 9406
spec 9405 8953 9407
mp 9154 9408 1860
= 118 388
imp 9410 89
all 9411
imp 9412 89
= 133 132
imp 9414 89
all 9415
imp 9416 89
= 5971 561
imp 9418 89
all 9419
imp 9420 89
imp 720 9421
imp 2962 9422
all 2972
= 1952 117
imp 9425 89
all 9426
imp 9427 89
= 2978 140
imp 9429 89
all 9430
imp 9431 89
imp 113 9432
imp 9428 9433
all 9434
all 9435
spec 149 117 1860
spec 9436 117 9437
spec 9424 17 9438
spec 9423 173 9439
spec 97 117 1860
mp 9417 9440 9441
spec 107 17 1860
mp 9413 9442 9443
mp 9399 9409 9444
mp 9394 9395 9445
intro 9446
subst 9168 1 5 9390 9447
mp 9150 1860 9448
intro 9449
mp 9169 1860 1860
intro 9451
intro 9452
mp 9172 9382 9453
intro 9454
dne 9455
mp 9159 9456 1860
subst 958 5 198 9457 5361
= 7 9143
imp 9459 89
all 9460
imp 9461 89
= 133 6
imp 9463 89
all 9464
imp 9465 89
= 1944 17
imp 9467 89
all 9468
imp 9469 89
= 1944 5
imp 9471 89
all 9472
imp 9473 89
imp 113 9474
imp 9470 9475
all 9476
spec 130 117 1860
spec 9477 1 9478
spec 8649 198 9479
mp 720 9480 1860
spec 107 1 1860
mp 107 9481 9482
mp 9466 1860 9483
= 7 6
imp 9485 89
all 9486
imp 9487 89
= 174 173
imp 9489 89
all 9490
imp 9491 89
imp 191 191
imp 9492 9493
= 750 5
imp 9495 89
all 9496
imp 9497 89
imp 113 9498
imp 8578 9499
all 9500
spec 130 198 1860
spec 9501 198 9502
spec 9494 8953 9503
= 198 198
imp 4208 191
spec 115 198 1860
spec 9506 198 9507
refl 198
law 9509
mp 9505 9508 9510
mp 9488 9504 9511
= 4767 9143
imp 9513 89
all 9514
imp 9515 89
= 7 4766
imp 9517 89
all 9518
imp 9519 89
s 1975
= 174 9521
imp 9522 89
all 9523
imp 9524 89
+ 9521 1
= 9526 5
imp 9527 89
all 9528
imp 9529 89
imp 9530 191
imp 9525 9531
spec 9501 6471 9502
spec 9532 8953 9533
spec 180 1 1860
spec 179 1369 9535
mp 9154 9536 1860
mp 9520 9534 9537
= 6471 8953
= 4766 1
imp 9540 9530
spec 115 6471 1860
spec 9541 8953 9542
+ 51 5996
= 1 9143
= 9143 1
+ 117 1999
+ 132 2001
= 9548 1
+ 51 1369
+ 51 1973
= 9551 221
refl 9550
law 9553
subst 9552 1369 5996 6006 9554
spec 5675 17 5676
subst 9549 9550 9544 9555 9556
= 9143 133
refl 8953
law 9559
subst 9558 173 1999 2083 9560
subst 9546 9547 9544 9557 9561
subst 9545 8953 9544 9562 9560
+ 5996 51
+ 1963 51
= 9565 1
+ 17 2001
spec 5426 117 5427
+ 17 1945
+ 117 5429
= 9570 118
refl 9569
law 9572
subst 9571 1945 2001 5698 9573
+ 117 133
= 5930 9575
spec 5443 117 5444
spec 9576 51 9577
subst 9566 9569 9567 9574 9578
subst 9566 9567 9544 9568 9579
s 5996
= 1 9565
+ 5996 0
s 9583
+ 1963 0
s 9585
= 9586 198
add0 5996
law 9588
refl 9584
law 9590
subst 9587 9583 5996 9589 9591
addS 5996 0
law 9593
subst 9566 9584 9581 9592 9594
refl 9564
law 9596
subst 9582 9564 9581 9595 9597
= 4766 198
refl 6471
law 9600
subst 9599 1369 5996 6006 9601
subst 9540 9581 9564 9598 9602
subst 9540 9564 9544 9580 9603
subst 9540 9544 8953 9563 9604
mp 9539 9543 9605
mp 9516 9538 9606
mp 9462 9512 9607
mp 9462 9484 9608
intro 9609
subst 9168 198 5 9458 9610
mp 9150 1860 9611
intro 9612
mp 9160 9450 9613
intro 9614
dne 9615
intro 9616
mp 9154 1860 1860
intro 9618
intro 9619
mp 9156 1860 9620
intro 9621
dne 9622
mp 9154 9617 9623
intro 9624
intro 9395
intro 9626
mp 9156 1860 9627
intro 9628
dne 9629
mp 720 9625 9630
intro 9631
imp 9211 5544
imp 9633 89
imp 9634 89
imp 236 9635
imp 9636 89
imp 9637 89
all 9638
imp 9639 89
imp 9640 89
all 9641
imp 9642 89
= 8 1975
imp 9644 89
all 9645
imp 9646 89
imp 9647 89
imp 6023 9648
imp 9649 89
imp 9643 9650
spec 9651 1 1860
mp 9131 9652 1860
mp 9157 9632 9653
mp 9150 1860 9654
intro 9655
gen 9656
mp 9133 9138 9657
intro 9658
dne 9659
intro 9660
gen 9661
intro 9662
gen 9663
mp 8964 9104 9664
intro 9665
gen 9666
gen 9667
gen 9668
mp 1383 8925 9669
intro 9670
+ 882 1
= 9672 1255
imp 9673 89
all 9674
imp 9675 89
+ 1260 646
= 17 9677
imp 9678 89
all 9679
imp 9680 89
imp 9681 89
imp 9676 9682
imp 9683 89
imp 9684 89
imp 1295 9685
imp 9686 89
imp 9687 89
imp 236 9688
imp 9689 89
imp 9690 89
all 9691
imp 9692 89
imp 9693 89
all 9694
imp 9695 89
imp 5190 1336
all 9697
all 9698
= 647 5196
imp 9700 89
all 9701
imp 9702 89
+ 5201 132
= 17 9704
imp 9705 89
all 9706
imp 9707 89
imp 9708 89
imp 9703 9709
imp 9710 89
imp 9711 89
imp 9699 9712
imp 9713 89
imp 9714 89
imp 236 9715
imp 9716 89
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
all 9721
imp 9722 89
imp 9699 5210
imp 9724 89
imp 9725 89
imp 236 9726
imp 9727 89
imp 9728 89
all 9729
imp 9730 89
imp 9731 89
all 9732
imp 9733 89
imp 9734 109
imp 9723 9735
imp 5263 4113
all 9737
all 9738
= 647 5269
imp 9740 89
all 9741
imp 9742 89
+ 5274 132
= 17 9744
imp 9745 89
all 9746
imp 9747 89
imp 9748 89
imp 9743 9749
imp 9750 89
imp 9751 89
imp 9739 9752
imp 9753 89
imp 9754 89
imp 236 9755
imp 9756 89
imp 9757 89
all 9758
imp 9759 89
imp 9760 89
all 9761
imp 9762 89
imp 9739 5283
imp 9764 89
imp 9765 89
imp 236 9766
imp 9767 89
imp 9768 89
all 9769
imp 9770 89
imp 9771 89
all 9772
imp 9773 89
imp 9774 109
imp 9763 9775
all 9776
spec 9073 173 9074
spec 9777 1 9778
spec 9736 6 9779
mp 1306 9780 1860
imp 260 5222
all 9782
= 916 5196
imp 9784 89
all 9785
imp 9786 89
+ 5201 388
= 17 9788
imp 9789 89
all 9790
imp 9791 89
imp 9792 89
imp 9787 9793
imp 9794 89
imp 9795 89
imp 9699 9796
imp 9797 89
imp 9798 89
imp 236 9799
imp 9800 89
imp 9801 89
all 9802
imp 9803 89
imp 9804 89
all 9805
imp 9806 89
imp 9783 9807
imp 4080 9808
imp 878 4113
all 9810
all 9811
imp 9812 929
imp 9813 89
imp 9814 89
imp 236 9815
imp 9816 89
imp 9817 89
all 9818
imp 9819 89
imp 9820 89
all 9821
imp 9822 89
imp 1109 9823
imp 5022 9824
all 9825
spec 944 117 1860
spec 9826 17 9827
spec 9809 5 9828
mp 1190 9829 1860
mp 1163 9830 1860
mp 9696 9781 9831
intro 9832
mp 1307 1860 9833
imp 1295 5161
imp 9835 89
imp 9836 89
imp 236 9837
imp 9838 89
imp 9839 89
all 9840
imp 9841 89
imp 9842 89
all 9843
imp 9844 89
spec 9736 5 9779
mp 1306 9846 1860
imp 9783 89
imp 9848 9734
imp 4080 9849
imp 9812 898
imp 9851 89
imp 9852 89
imp 236 9853
imp 9854 89
imp 9855 89
all 9856
imp 9857 89
imp 9858 89
all 9859
imp 9860 89
imp 1111 9861
imp 5022 9862
all 9863
spec 913 117 1860
spec 9864 17 9865
spec 9850 5 9866
mp 1190 9867 1860
mp 1165 9868 1860
mp 9845 9847 9869
intro 9870
mp 1308 9834 9871
intro 9872
intro 9873
intro 9874
gen 9875
gen 9876
gen 9877
gen 9878
mp 1317 9671 9879
intro 9880
imp 1252 9685
imp 9882 89
imp 9883 89
imp 236 9884
imp 9885 89
imp 9886 89
all 9887
imp 9888 89
imp 9889 89
all 9890
imp 9891 89
imp 5190 971
all 9893
all 9894
imp 9895 9712
imp 9896 89
imp 9897 89
imp 236 9898
imp 9899 89
imp 9900 89
all 9901
imp 9902 89
imp 9903 89
all 9904
imp 9905 89
imp 9895 5210
imp 9907 89
imp 9908 89
imp 236 9909
imp 9910 89
imp 9911 89
all 9912
imp 9913 89
imp 9914 89
all 9915
imp 9916 89
imp 9917 109
imp 9906 9918
imp 5263 971
all 9920
all 9921
imp 9922 9752
imp 9923 89
imp 9924 89
imp 236 9925
imp 9926 89
imp 9927 89
all 9928
imp 9929 89
imp 9930 89
all 9931
imp 9932 89
imp 9922 5283
imp 9934 89
imp 9935 89
imp 236 9936
imp 9937 89
imp 9938 89
all 9939
imp 9940 89
imp 9941 89
all 9942
imp 9943 89
imp 9944 109
imp 9933 9945
all 9946
spec 1102 173 1860
spec 9947 1 9948
spec 9919 6 9949
mp 1280 9950 1860
imp 1387 971
all 9952
all 9953
imp 9954 4069
imp 9955 89
imp 9956 89
imp 236 9957
imp 9958 89
imp 9959 89
all 9960
imp 9961 89
imp 9962 89
all 9963
imp 9964 89
= 952 132
imp 9966 89
all 9967
imp 9968 89
imp 957 7271
imp 458 9970
all 9971
imp 9972 89
imp 9969 9973
imp 9974 89
imp 9895 9796
imp 9976 89
imp 9977 89
imp 236 9978
imp 9979 89
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
all 9984
imp 9985 89
imp 9975 9986
imp 9965 9987
spec 1239 17 1860
spec 9988 5 9989
mp 1098 9990 1860
mp 1059 9991 1860
mp 9892 9951 9992
intro 9993
mp 1282 1860 9994
imp 1252 5161
imp 9996 89
imp 9997 89
imp 236 9998
imp 9999 89
imp 10000 89
all 10001
imp 10002 89
imp 10003 89
all 10004
imp 10005 89
spec 9919 5 9949
mp 1280 10007 1860
imp 9975 89
imp 10009 9917
imp 9965 10010
spec 1224 17 1860
spec 10011 5 10012
mp 1098 10013 1860
mp 1061 10014 1860
mp 10006 10008 10015
intro 10016
mp 1284 9995 10017
intro 10018
intro 10019
intro 10020
gen 10021
gen 10022
gen 10023
mp 1292 9881 10024
intro 10025
imp 1014 89
all 10027
imp 10028 89
imp 1243 10029
all 10030
imp 998 89
all 10032
imp 10033 89
ind 1243
spec 10032 0 1860
mp 1207 10036 1860
intro 10037
mp 10034 10035 10038
imp 1280 89
all 10040
imp 10041 89
spec 10040 1 1860
imp 1061 1280
imp 1048 10044
spec 1224 5 1860
spec 10045 1 10046
mp 1221 10047 1860
mp 966 10048 1860
mp 1014 10043 10049
intro 10050
mp 10042 1860 10051
intro 10052
spec 10040 198 1860
= 916 1255
imp 10055 89
all 10056
imp 10057 89
+ 1260 388
= 17 10059
imp 10060 89
all 10061
imp 10062 89
imp 10063 89
imp 10058 10064
imp 10065 89
imp 10066 89
imp 1252 10067
imp 10068 89
imp 10069 89
imp 236 10070
imp 10071 89
imp 10072 89
all 10073
imp 10074 89
imp 10075 89
all 10076
imp 10077 89
imp 1059 10078
imp 1048 10079
spec 1239 5 1860
spec 10080 1 10081
mp 1221 10082 1860
mp 964 10083 1860
mp 1236 10054 10084
intro 10085
mp 10042 1860 10086
intro 10087
mp 966 10053 10088
intro 10089
dne 10090
mp 10042 1860 10091
intro 10092
gen 10093
mp 1242 1860 10094
intro 10095
dne 10096
intro 10097
gen 10098
mp 10031 10039 10099
mp 1244 10026 10100
intro 10101
+ 1253 1
= 10103 5196
imp 10104 89
all 10105
imp 10106 89
+ 5201 648
= 17 10108
imp 10109 89
all 10110
imp 10111 89
imp 10112 89
imp 10107 10113
imp 10114 89
imp 10115 89
imp 9895 10116
imp 10117 89
imp 10118 89
imp 236 10119
imp 10120 89
imp 10121 89
all 10122
imp 10123 89
imp 10124 89
all 10125
imp 10126 89
= 7 471
imp 10128 89
all 10129
imp 10130 89
* 1 471
+ 10132 5
= 256 10133
imp 10134 89
all 10135
imp 10136 89
imp 10137 89
imp 10131 10138
imp 10139 89
imp 10140 255
imp 5190 10141
all 10142
all 10143
imp 10144 89
imp 10115 10145
imp 10146 89
imp 10147 89
all 10148
imp 10149 89
imp 10150 89
all 10151
imp 613 255
imp 5263 10153
all 10154
all 10155
imp 10156 89
imp 5282 10157
imp 10158 89
imp 10159 89
all 10160
imp 10161 89
imp 10162 89
all 10163
imp 10164 89
= 808 777
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
imp 774 10170
imp 10171 89
imp 10172 255
imp 768 10173
all 10174
all 10175
imp 10176 89
imp 764 10177
imp 10178 89
imp 10179 89
all 10180
imp 10181 89
imp 10182 89
all 10183
imp 10184 89
all 10185
all 10186
spec 800 5 1860
spec 10187 1 10188
spec 798 388 10189
spec 10165 173 10190
+ 5194 1
= 10192 5269
imp 10193 89
all 10194
imp 10195 89
+ 5274 874
= 17 10197
imp 10198 89
all 10199
imp 10200 89
imp 10201 89
imp 10196 10202
imp 10203 89
imp 10204 89
imp 9922 10205
imp 10206 89
imp 10207 89
imp 236 10208
imp 10209 89
imp 10210 89
all 10211
imp 10212 89
imp 10213 89
all 10214
imp 10215 89
= 174 2501
imp 10217 89
all 10218
imp 10219 89
imp 10220 971
all 10221
all 10222
+ 5267 1
s 2224
* 10225 5
s 10226
= 10224 10227
imp 10228 89
all 10229
imp 10230 89
* 1 10227
+ 10232 1245
= 17 10233
imp 10234 89
all 10235
imp 10236 89
imp 10237 89
imp 10231 10238
imp 10239 89
imp 10240 89
imp 10223 10241
imp 10242 89
imp 10243 89
imp 236 10244
imp 10245 89
imp 10246 89
all 10247
imp 10248 89
imp 10249 89
all 10250
imp 10251 89
= 952 256
imp 10253 89
all 10254
imp 10255 89
= 1 256
imp 957 10257
imp 1107 10258
all 10259
imp 10260 89
imp 10256 10261
imp 10262 89
imp 10263 10115
imp 10263 89
= 4553 5196
imp 10266 89
all 10267
imp 10268 89
+ 5201 454
= 17 10270
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
imp 10269 10275
imp 10276 89
imp 10265 10277
imp 10278 89
imp 10264 10279
imp 10280 89
= 117 229
imp 10282 89
all 10283
imp 10284 89
imp 10285 89
imp 227 10286
imp 10287 89
= 454 248
imp 10289 89
all 10290
imp 10291 89
imp 10292 89
imp 246 10293
imp 10294 89
= 454 279
imp 10296 89
all 10297
imp 10298 89
imp 10299 89
imp 277 10300
imp 10301 89
imp 964 10302
= 454 293
imp 10304 89
all 10305
imp 10306 89
imp 10307 89
imp 292 10308
imp 10309 89
imp 966 10310
imp 10311 89
imp 10303 10312
imp 10313 89
imp 10295 10314
imp 5263 10315
all 10316
all 10317
= 117 10197
imp 10319 89
all 10320
imp 10321 89
imp 10322 89
imp 10196 10323
imp 10324 89
imp 10325 89
imp 10318 10326
imp 10327 89
imp 10328 89
imp 10288 10329
imp 10330 89
imp 10331 89
all 10332
imp 10333 89
spec 10250 5 1860
spec 10332 1 1860
* 51 117
s 10337
= 221 10338
imp 10339 89
all 10340
imp 10341 89
* 1 10338
+ 10343 0
= 132 10344
imp 10345 89
all 10346
imp 10347 89
imp 10348 89
imp 10342 10349
imp 10350 89
= 221 874
imp 10352 89
all 10353
imp 10354 89
= 221 1245
imp 10356 89
all 10357
imp 10358 89
* 51 132
s 10360
= 7 10361
imp 10362 89
all 10363
imp 10364 89
* 1 10361
+ 10366 5
= 454 10367
imp 10368 89
all 10369
imp 10370 89
imp 10371 89
imp 10365 10372
imp 10373 89
* 51 17
s 10375
= 7 10376
imp 10377 89
all 10378
imp 10379 89
* 1 10376
+ 10381 5
= 117 10382
imp 10383 89
all 10384
imp 10385 89
imp 10386 89
imp 10380 10387
imp 10388 89
imp 10374 10389
imp 10359 10390
spec 10143 0 1860
spec 10391 0 10392
spec 325 454 1860
mp 10355 10393 10394
mp 10351 10395 1860
mp 236 1860 10396
= 5 604
imp 10398 89
* 271 454
s 10400
= 270 10401
imp 10402 89
all 10403
imp 10404 89
* 1 10401
+ 10406 6
= 256 10407
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
imp 10405 10412
imp 10413 89
+ 271 1
= 10415 2224
imp 10416 89
all 10417
imp 10418 89
= 916 1799
imp 10420 89
all 10421
imp 10422 89
* 915 256
s 10424
= 7 10425
imp 10426 89
all 10427
imp 10428 89
* 1 10425
+ 10430 5
= 604 10431
imp 10432 89
all 10433
imp 10434 89
imp 10435 89
imp 10429 10436
imp 10437 89
* 915 132
s 10439
= 7 10440
imp 10441 89
all 10442
imp 10443 89
* 1 10440
+ 10445 5
= 454 10446
imp 10447 89
all 10448
imp 10449 89
imp 10450 89
imp 10444 10451
imp 10452 89
imp 10438 10453
imp 10423 10454
imp 784 10140
imp 10220 10456
all 10457
spec 10458 6 1860
spec 10455 198 10459
= 916 6
imp 10461 89
all 10462
imp 10463 89
imp 9498 10464
spec 180 6 1860
spec 10465 604 10466
mp 1387 10467 1860
mp 10419 10460 10468
imp 964 10414
= 7 10401
imp 10471 89
all 10472
imp 10473 89
+ 10406 5
= 256 10475
imp 10476 89
all 10477
imp 10478 89
imp 10479 89
imp 10474 10480
imp 10481 89
imp 966 10482
imp 10483 89
imp 10470 10484
= 750 808
imp 10486 89
all 10487
imp 10488 89
* 388 256
s 10490
= 7 10491
imp 10492 89
all 10493
imp 10494 89
* 1 10491
+ 10496 5
= 604 10497
imp 10498 89
all 10499
imp 10500 89
imp 10501 89
imp 10495 10502
imp 10503 89
= 270 10425
imp 10505 89
all 10506
imp 10507 89
+ 10430 6
= 604 10509
imp 10510 89
all 10511
imp 10512 89
imp 10513 89
imp 10508 10514
imp 10515 89
imp 1059 10516
imp 1061 10438
imp 10518 89
imp 10517 10519
imp 10520 89
imp 10504 10521
imp 10489 10522
* 271 604
s 10524
= 270 10525
imp 10526 89
all 10527
imp 10528 89
* 1 10525
+ 10530 6
= 775 10531
imp 10532 89
all 10533
imp 10534 89
imp 10535 89
imp 10529 10536
imp 10537 89
imp 964 10538
= 7 10525
imp 10540 89
all 10541
imp 10542 89
+ 10530 5
= 775 10544
imp 10545 89
all 10546
imp 10547 89
imp 10548 89
imp 10543 10549
imp 10550 89
imp 966 10551
imp 10552 89
imp 10539 10553
imp 10554 89
imp 784 10555
imp 4584 10556
all 10557
spec 10558 5 1860
spec 10523 1 10559
mp 1387 10560 1860
all 10458
= 174 2577
imp 10563 89
all 10564
imp 10565 89
imp 10566 818
all 10567
all 10568
= 750 1799
imp 10570 89
all 10571
imp 10572 89
imp 709 10504
imp 10573 10574
imp 10569 10575
= 174 2738
imp 10577 89
all 10578
imp 10579 89
* 173 808
s 10581
= 7 10582
imp 10583 89
all 10584
imp 10585 89
* 1 10582
+ 10587 5
= 1323 10588
imp 10589 89
all 10590
imp 10591 89
imp 10592 89
imp 10586 10593
imp 10594 89
imp 10595 784
imp 10580 10596
all 10597
all 10598
imp 10140 784
imp 10220 10600
imp 10599 10601
all 10602
* 173 1323
s 10604
= 7 10605
imp 10606 89
all 10607
imp 10608 89
* 1 10605
+ 10610 5
= 1777 10611
imp 10612 89
all 10613
imp 10614 89
imp 10615 89
imp 10609 10616
imp 10617 89
imp 10618 817
imp 597 10619
all 10620
all 10621
imp 613 817
imp 825 10623
imp 10622 10624
all 10625
all 10626
* 173 1777
s 10628
= 7 10629
imp 10630 89
all 10631
imp 10632 89
* 1 10629
+ 10634 5
= 1516 10635
imp 10636 89
all 10637
imp 10638 89
imp 10639 89
imp 10633 10640
imp 10641 89
= 1323 606
imp 10643 89
all 10644
imp 10645 89
imp 10646 89
imp 603 10647
imp 10648 89
imp 10642 10649
imp 597 10650
all 10651
all 10652
= 775 728
imp 10654 89
all 10655
imp 10656 89
imp 10657 89
imp 726 10658
imp 10659 89
imp 10660 10595
imp 825 10661
imp 10653 10662
all 10663
all 10664
all 10665
* 173 1516
s 10667
= 7 10668
imp 10669 89
all 10670
imp 10671 89
* 1 10668
+ 10673 5
= 1782 10674
imp 10675 89
all 10676
imp 10677 89
imp 10678 89
imp 10672 10679
imp 10680 89
imp 10681 613
imp 597 10682
all 10683
all 10684
imp 832 10618
imp 825 10686
imp 10685 10687
all 10688
all 10689
all 10690
all 10691
= 1829 810
imp 10693 89
all 10694
imp 10695 89
imp 10696 89
imp 807 10697
imp 10698 89
imp 10699 613
imp 597 10700
all 10701
all 10702
= 1516 606
imp 10704 89
all 10705
imp 10706 89
imp 10707 89
imp 603 10708
imp 10709 89
imp 832 10710
imp 825 10711
imp 10703 10712
all 10713
all 10714
all 10715
all 10716
all 10717
spec 841 454 1860
spec 10718 132 10719
spec 10692 117 10720
spec 10666 17 10721
spec 10627 1245 10722
spec 10603 5 10723
spec 10576 1 10724
mp 10562 10725 1860
mp 5190 10726 1860
mp 255 10727 1860
mp 10140 10561 10728
mp 10470 1860 1860
intro 10730
intro 10731
mp 10485 10729 10732
intro 10733
dne 10734
mp 964 10735 1860
mp 10414 10469 10736
intro 10737
mp 965 1860 10738
spec 10455 1 10459
mp 10419 10740 10468
mp 10483 1860 1860
intro 10742
intro 10743
mp 10485 10729 10744
intro 10745
dne 10746
mp 966 10747 1860
mp 10482 10741 10748
intro 10749
mp 967 10739 10750
intro 10751
intro 10752
= 25 775
imp 10754 89
all 10755
imp 10756 89
imp 7086 89
imp 10758 9498
imp 126 10759
spec 215 5 1860
spec 10760 604 10761
= 750 6
imp 10763 89
all 10764
imp 10765 89
imp 10766 126
spec 357 5 1860
spec 10767 604 10768
mp 5190 10769 1860
mp 10757 10762 10770
mp 10399 10771 1860
mp 1387 10753 10772
mp 970 1860 10773
intro 10774
* 269 132
s 10776
= 10415 10777
imp 10778 89
all 10779
imp 10780 89
* 1 10777
+ 10782 173
= 454 10783
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
imp 10781 10788
imp 10789 89
imp 1467 10790
imp 1467 89
= 174 10777
imp 10793 89
all 10794
imp 10795 89
+ 10782 17
= 454 10797
imp 10798 89
all 10799
imp 10800 89
imp 10801 89
imp 10796 10802
imp 10803 89
imp 10792 10804
imp 10805 89
imp 10791 10806
imp 10807 89
subst 958 5 604 1860 5361
= 952 808
imp 10810 89
all 10811
imp 10812 89
= 1 808
imp 957 10814
imp 1327 10815
all 10816
imp 10817 89
imp 10813 10818
imp 10819 89
s 1799
* 10821 132
s 10822
= 270 10823
imp 10824 89
all 10825
imp 10826 89
* 1 10823
+ 10828 6
= 454 10829
imp 10830 89
all 10831
imp 10832 89
imp 10833 89
imp 10827 10834
imp 10835 89
imp 10820 10836
imp 10820 89
= 7 10823
imp 10839 89
all 10840
imp 10841 89
+ 10828 5
= 454 10843
imp 10844 89
all 10845
imp 10846 89
imp 10847 89
imp 10842 10848
imp 10849 89
imp 10838 10850
imp 10851 89
imp 10837 10852
imp 10853 89
* 2224 117
s 10855
= 7 10856
imp 10857 89
all 10858
imp 10859 89
* 1 10856
+ 10861 5
= 132 10862
imp 10863 89
all 10864
imp 10865 89
imp 10866 89
imp 10860 10867
imp 10868 89
= 2532 10856
imp 10870 89
all 10871
imp 10872 89
+ 10861 604
= 132 10874
imp 10875 89
all 10876
imp 10877 89
imp 10878 89
imp 10873 10879
imp 10880 89
* 1799 132
s 10882
= 2225 10883
imp 10884 89
all 10885
imp 10886 89
* 1 10883
+ 10888 775
= 454 10889
imp 10890 89
all 10891
imp 10892 89
imp 10893 89
imp 10887 10894
imp 10895 89
= 7 10883
imp 10897 89
all 10898
imp 10899 89
+ 10888 5
= 454 10901
imp 10902 89
all 10903
imp 10904 89
imp 10905 89
imp 10900 10906
imp 10907 89
= 604 1
imp 10908 10909
imp 10896 10910
* 2501 454
s 10912
= 174 10913
imp 10914 89
all 10915
imp 10916 89
* 1 10913
+ 10918 17
= 256 10919
imp 10920 89
all 10921
imp 10922 89
imp 10923 89
imp 10917 10924
imp 10925 89
= 7 10913
imp 10927 89
all 10928
imp 10929 89
+ 10918 5
= 256 10931
imp 10932 89
all 10933
imp 10934 89
imp 10935 89
imp 10930 10936
imp 10937 89
imp 10938 109
imp 10926 10939
all 10940
= 174 10491
imp 10942 89
all 10943
imp 10944 89
+ 10496 17
= 604 10946
imp 10947 89
all 10948
imp 10949 89
imp 10950 89
imp 10945 10951
imp 10952 89
imp 10504 109
imp 10953 10954
all 10955
all 10956
= 775 548
imp 10958 89
all 10959
imp 10960 89
imp 10961 89
imp 546 10962
imp 10963 89
= 775 702
imp 10965 89
all 10966
imp 10967 89
imp 10968 89
imp 701 10969
imp 10970 89
imp 10971 109
imp 10964 10972
all 10973
all 10974
all 10975
spec 715 117 1860
spec 10976 17 10977
spec 10957 604 10978
spec 10941 256 10979
spec 10911 1 10980
* 2224 454
s 10982
= 2532 10983
imp 10984 89
all 10985
imp 10986 89
* 1 10983
+ 10988 604
= 256 10989
imp 10990 89
all 10991
imp 10992 89
imp 10993 89
imp 10987 10994
imp 10995 89
= 2225 2224
imp 10997 89
all 10998
imp 10999 89
= 2258 1799
imp 11001 89
all 11002
imp 11003 89
* 1799 256
s 11005
= 7 11006
imp 11007 89
all 11008
imp 11009 89
* 1 11006
+ 11011 5
= 604 11012
imp 11013 89
all 11014
imp 11015 89
imp 11016 89
imp 11010 11017
imp 11018 89
imp 11019 10908
imp 11004 11020
spec 10458 604 1860
spec 11021 256 11022
spec 97 1245 1860
mp 11000 11023 11024
mp 10996 11025 1860
mp 10881 10981 11026
= 174 511
imp 11028 89
all 11029
imp 11030 89
* 1 511
+ 11032 17
= 454 11033
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
imp 11031 11038
imp 11039 89
subst 11040 5 604 1860 1860
mp 10869 11027 11041
subst 10854 256 1 11042 1860
subst 10808 604 5 10809 11043
mp 970 1860 11044
intro 11045
mp 10399 10775 11046
intro 11047
dne 11048
intro 11049
intro 11050
gen 11051
gen 11052
mp 9895 1860 11053
mp 10115 11054 1860
intro 11055
mp 10118 10397 11056
intro 11057
mp 10121 10336 11058
intro 11059
mp 10334 10335 11060
intro 11061
intro 11062
intro 1860
mp 10264 1860 11064
mp 10263 1860 1860
intro 11066
dne 11067
intro 11068
mp 10278 11065 11069
intro 11070
mp 10281 11063 11071
intro 11072
mp 10144 1860 1860
intro 11074
intro 11075
mp 10146 1860 11076
intro 11077
dne 11078
mp 10144 11073 11079
intro 11080
mp 10115 1860 1860
intro 11082
intro 11083
mp 10146 1860 11084
intro 11085
dne 11086
mp 10115 11081 11087
intro 11088
mp 10147 11089 1860
mp 10252 1860 11090
intro 11091
gen 11092
mp 10149 1860 11093
intro 11094
dne 11095
mp 10216 1860 11096
intro 11097
gen 11098
mp 10152 10191 11099
intro 11100
dne 11101
intro 11102
mp 764 1860 1860
intro 11104
intro 11105
mp 1211 1860 11106
intro 11107
dne 11108
mp 764 11103 11109
intro 11110
mp 1210 1860 1860
intro 11112
intro 11113
mp 1211 1860 11114
intro 11115
dne 11116
mp 1210 11111 11117
intro 11118
mp 1212 1860 1860
intro 11120
intro 11121
mp 1214 1860 11122
intro 11123
dne 11124
mp 1212 11119 11125
intro 11126
mp 236 1860 1860
intro 11128
intro 11129
mp 1214 1860 11130
intro 11131
dne 11132
mp 236 11127 11133
intro 11134
mp 1215 11135 1860
mp 10127 1860 11136
intro 11137
gen 11138
mp 1217 1860 11139
intro 11140
dne 11141
mp 9892 1860 11142
intro 11143
gen 11144
mp 1220 1860 11145
intro 11146
dne 11147
intro 11148
intro 11149
gen 11150
gen 11151
mp 1240 10102 11152
intro 11153
imp 10277 89
imp 9895 11155
imp 11156 89
imp 11157 89
imp 236 11158
imp 11159 89
imp 11160 89
all 11161
imp 11162 89
imp 11163 89
all 11164
imp 11165 89
imp 10277 10145
imp 11167 89
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
all 11172
spec 10165 17 10190
= 3513 5269
imp 11175 89
all 11176
imp 11177 89
+ 5274 256
= 17 11179
imp 11180 89
all 11181
imp 11182 89
imp 11183 89
imp 11178 11184
imp 11185 89
imp 11186 89
imp 9922 11187
imp 11188 89
imp 11189 89
imp 236 11190
imp 11191 89
imp 11192 89
all 11193
imp 11194 89
imp 11195 89
all 11196
imp 11197 89
= 2532 10227
imp 11199 89
all 11200
imp 11201 89
+ 10232 604
= 17 11203
imp 11204 89
all 11205
imp 11206 89
imp 11207 89
imp 11202 11208
imp 11209 89
imp 11210 89
imp 10223 11211
imp 11212 89
imp 11213 89
imp 236 11214
imp 11215 89
imp 11216 89
all 11217
imp 11218 89
imp 11219 89
all 11220
imp 11221 89
= 117 11179
imp 11223 89
all 11224
imp 11225 89
imp 11226 89
imp 11178 11227
imp 11228 89
imp 11229 89
imp 10318 11230
imp 11231 89
imp 11232 89
imp 10288 11233
imp 11234 89
imp 11235 89
all 11236
imp 11237 89
spec 11220 5 1860
spec 11236 1 1860
mp 10277 11054 1860
intro 11241
mp 11157 10397 11242
intro 11243
mp 11160 11240 11244
intro 11245
mp 11238 11239 11246
intro 11247
intro 11248
mp 10264 1860 11069
mp 10278 11250 11064
intro 11251
mp 10281 11249 11252
intro 11253
mp 11167 1860 11076
intro 11255
dne 11256
mp 10144 11254 11257
intro 11258
mp 10277 1860 1860
intro 11260
intro 11261
mp 11167 1860 11262
intro 11263
dne 11264
mp 10277 11259 11265
intro 11266
mp 11168 11267 1860
mp 11222 1860 11268
intro 11269
gen 11270
mp 11170 1860 11271
intro 11272
dne 11273
mp 11198 1860 11274
intro 11275
gen 11276
mp 11173 11174 11277
intro 11278
dne 11279
intro 11280
mp 764 11281 11109
intro 11282
mp 1210 11283 11117
intro 11284
mp 1212 11285 11125
intro 11286
mp 236 11287 11133
intro 11288
mp 1215 11289 1860
mp 11166 1860 11290
intro 11291
gen 11292
mp 1217 1860 11293
intro 11294
dne 11295
mp 10006 1860 11296
intro 11297
gen 11298
mp 1220 1860 11299
intro 11300
dne 11301
intro 11302
intro 11303
gen 11304
gen 11305
mp 1225 11154 11306
intro 11307
= 0 229
imp 11309 89
all 11310
imp 11311 89
imp 11312 89
imp 227 11313
imp 11314 89
= 0 248
imp 11316 89
all 11317
imp 11318 89
imp 11319 89
imp 246 11320
imp 11321 89
= 0 279
imp 11323 89
all 11324
imp 11325 89
imp 11326 89
imp 277 11327
imp 11328 89
imp 964 11329
= 0 293
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
imp 292 11335
imp 11336 89
imp 966 11337
imp 11338 89
imp 11330 11339
imp 11340 89
imp 11322 11341
imp 240 11342
all 11343
all 11344
imp 11315 89
imp 11345 11346
imp 11347 89
imp 11348 89
imp 11315 11349
imp 11350 89
imp 11351 89
all 11352
imp 11353 89
spec 1205 0 1860
* 51 0
s 11356
= 221 11357
imp 11358 89
all 11359
imp 11360 89
* 1 11357
+ 11362 0
= 0 11363
imp 11364 89
all 11365
imp 11366 89
imp 11367 89
imp 11361 11368
imp 11369 89
* 173 0
s 11371
= 7 11372
imp 11373 89
all 11374
imp 11375 89
* 1 11372
+ 11377 5
= 0 11378
imp 11379 89
all 11380
imp 11381 89
imp 11382 89
imp 11376 11383
imp 11384 89
* 271 0
s 11386
= 270 11387
imp 11388 89
all 11389
imp 11390 89
* 1 11387
+ 11392 6
= 0 11393
imp 11394 89
all 11395
imp 11396 89
imp 11397 89
imp 11391 11398
imp 11399 89
imp 964 11400
= 7 11387
imp 11402 89
all 11403
imp 11404 89
+ 11392 5
= 0 11406
imp 11407 89
all 11408
imp 11409 89
imp 11410 89
imp 11405 11411
imp 11412 89
imp 966 11413
imp 11414 89
imp 11401 11415
imp 11416 89
imp 11385 11417
imp 240 11418
all 11419
all 11420
imp 11370 89
imp 11421 11422
imp 11423 89
imp 11424 89
imp 11370 11425
imp 11426 89
spec 11352 0 1860
+ 51 0
= 11429 11357
spec 11359 0 1860
= 11429 1
= 1 11357
= 11357 198
mul0 51
law 11435
refl 11357
law 11437
subst 11434 11356 0 11436 11438
subst 11433 11357 51 11439 11438
add0 51
law 11441
subst 11432 51 11357 11440 11442
mp 11430 11431 11443
intro 11444
mp 11361 1860 11445
* 0 11357
+ 11447 0
= 0 11448
spec 11365 0 1860
= 1 11448
= 11448 1
+ 0 0
add0 0
law 11454
= 11448 4087
= 11447 1
* 0 51
spec 49 51 1860
= 11447 48
refl 11447
law 11461
subst 11460 11357 51 11439 11462
subst 11457 11458 0 11459 11463
refl 11448
law 11465
subst 11456 11447 0 11464 11466
subst 11452 11453 0 11455 11467
subst 11451 11448 0 11468 11466
mp 11449 11450 11469
intro 11470
mp 11367 11446 11471
intro 11472
mp 11370 1860 11473
= 174 17
imp 11475 89
all 11476
imp 11477 89
spec 186 5 1860
= 2 17
imp 11480 89
all 11481
imp 11482 89
= 750 0
imp 11484 89
all 11485
imp 11486 89
imp 102 9498
imp 11487 11488
= 647 17
imp 11490 89
all 11491
imp 11492 89
imp 113 8582
imp 11493 11494
all 11495
spec 130 6 1860
spec 11496 0 11497
spec 11489 5 11498
mp 240 11499 1860
spec 102 5 1860
mp 11483 11500 11501
mp 11478 11479 11502
intro 11503
dne 11504
intro 11505
intro 11506
gen 11507
gen 11508
mp 11421 1860 11509
mp 11370 11510 11473
intro 11511
mp 11424 11474 11512
intro 11513
mp 11427 11428 11514
intro 11515
mp 11354 11355 11516
intro 11517
mp 1207 11308 11518
intro 11519
imp 1306 109
imp 9845 11521
all 11522
all 11523
imp 1194 11524
all 11525
imp 4746 4890
imp 11527 89
imp 11528 89
imp 236 11529
imp 11530 89
imp 11531 89
all 11532
imp 11533 89
imp 11534 89
all 11535
imp 11536 89
imp 4757 109
imp 11537 11538
all 11539
all 11540
ind 1194
imp 4872 196
spec 1132 17 1860
spec 11543 1 11544
mp 4757 11545 1860
subst 1283 1 0 11546 7006
spec 11543 5 11544
mp 11537 11548 1860
subst 7086 0 1 11547 11549
intro 11550
intro 11551
gen 11552
gen 11553
mp 11541 11542 11554
imp 9783 8039
imp 9848 7086
imp 11557 89
imp 11556 11558
imp 11559 89
imp 11560 89
imp 4080 11561
imp 11562 89
imp 11563 89
all 11564
imp 1107 5295
all 11566
imp 11567 199
imp 11567 89
imp 11569 109
imp 11570 89
imp 11568 11571
imp 11572 89
imp 11573 89
imp 6871 11574
imp 11575 89
imp 11576 89
all 11577
imp 11578 89
imp 9734 11579
imp 846 1161
all 11581
imp 11582 199
imp 11582 89
imp 11584 109
imp 11585 89
imp 11583 11586
imp 11587 89
imp 11588 89
imp 9069 11589
imp 11590 89
imp 11591 89
all 11592
imp 11593 89
imp 9861 11594
all 11595
spec 1178 117 1860
spec 11596 17 11597
spec 11580 5 11598
mp 9845 11599 1860
imp 11567 8039
imp 11569 7086
imp 11602 89
imp 11601 11603
imp 11604 89
imp 11605 89
imp 6871 11606
imp 11607 89
imp 11608 89
all 11609
imp 1107 265
imp 846 11611
all 11612
imp 11613 199
imp 11613 89
imp 11615 109
imp 11616 89
imp 11614 11617
imp 11618 89
imp 11619 89
imp 6909 11620
imp 11621 89
imp 11622 89
all 11623
imp 11624 89
imp 9774 11625
imp 5309 1037
imp 11627 89
imp 11628 89
imp 236 11629
imp 11630 89
imp 11631 89
all 11632
imp 11633 89
imp 11634 89
all 11635
imp 11636 89
imp 5336 199
imp 5338 109
imp 11639 89
imp 11638 11640
imp 11641 89
imp 11642 89
imp 11637 11643
imp 11644 89
imp 11645 89
all 11646
imp 11647 89
imp 5579 11648
all 11649
spec 1178 132 1860
spec 11650 117 11651
spec 11626 5 11652
mp 9723 11653 1860
= 117 17
mp 11602 1860 1860
intro 11656
intro 11657
mp 11604 1860 11658
intro 11659
dne 11660
mp 11569 11661 1860
subst 1053 17 1 11662 5920
imp 6874 7063
imp 11664 89
imp 11665 89
imp 236 11666
imp 11667 89
imp 11668 89
all 11669
imp 11670 89
imp 11671 89
all 11672
imp 11673 89
imp 6909 7086
imp 11674 11675
spec 6938 5 1860
spec 11676 1 11677
mp 9041 11678 1860
mp 6871 11679 1860
subst 7086 1 17 11663 11680
imp 11567 7272
imp 11569 7274
imp 11683 89
imp 11682 11684
mp 11683 1860 1860
intro 11686
intro 11687
mp 11685 1860 11688
intro 11689
dne 11690
mp 11569 11691 1860
subst 6043 5 17 11681 11692
mp 11655 1860 11693
intro 11694
mp 11601 1860 1860
intro 11696
intro 11697
mp 11604 1860 11698
intro 11699
dne 11700
mp 11567 11701 1860
subst 1053 17 198 11702 5920
= 173 198
refl 6
law 11705
subst 11704 5 1 11680 11706
subst 6516 198 17 11703 11707
mp 11682 1860 1860
intro 11709
intro 11710
mp 11685 1860 11711
intro 11712
dne 11713
mp 11567 11714 1860
subst 6043 6 17 11708 11715
mp 11655 1860 11716
intro 11717
mp 11569 11695 11718
intro 11719
dne 11720
intro 11721
mp 11605 1860 1860
intro 11723
intro 11724
mp 11607 1860 11725
intro 11726
dne 11727
mp 11605 11722 11728
intro 11729
mp 6871 1860 1860
intro 11731
intro 11732
mp 11607 1860 11733
intro 11734
dne 11735
mp 6871 11730 11736
intro 11737
mp 11608 11738 1860
mp 11655 1860 11739
intro 11740
gen 11741
mp 11610 11654 11742
intro 11743
dne 11744
intro 11745
mp 11560 1860 1860
intro 11747
intro 11748
mp 11562 1860 11749
intro 11750
dne 11751
mp 11560 11746 11752
intro 11753
mp 4080 1860 1860
intro 11755
intro 11756
mp 11562 1860 11757
intro 11758
dne 11759
mp 4080 11754 11760
intro 11761
mp 11563 11762 1860
mp 37 1860 11763
intro 11764
gen 11765
mp 11565 11600 11766
intro 11767
dne 11768
intro 11769
intro 11770
gen 11771
gen 11772
intro 11773
gen 11774
mp 11526 11555 11775
gen 11776
mp 1196 11520 11777
intro 11778
imp 11565 89
= 117 198
imp 11567 11781
= 117 1
imp 11569 11783
imp 11784 89
imp 11782 11785
imp 11786 89
imp 11787 89
imp 6871 11788
imp 11789 89
imp 11790 89
all 11791
imp 11792 89
* 648 17
s 11794
= 7 11795
imp 11796 89
all 11797
imp 11798 89
* 1 11795
+ 11800 5
= 117 11801
imp 11802 89
all 11803
imp 11804 89
imp 11805 89
imp 11799 11806
imp 11807 89
imp 11808 89
all 11809
imp 10295 89
all 11811
imp 11812 89
all 11813
spec 425 5 1860
spec 11814 1 11815
spec 423 117 11816
= 132 198
imp 11613 11818
imp 11615 6043
imp 11820 89
imp 11819 11821
imp 11822 89
imp 11823 89
imp 6909 11824
imp 11825 89
imp 11826 89
all 11827
imp 11828 89
spec 11827 1 1860
= 132 229
imp 11831 89
all 11832
imp 11833 89
imp 11834 89
imp 227 11835
imp 11836 89
= 256 248
imp 11838 89
all 11839
imp 11840 89
imp 11841 89
imp 246 11842
imp 11843 89
= 256 279
imp 11845 89
all 11846
imp 11847 89
imp 11848 89
imp 277 11849
imp 11850 89
imp 1329 11851
= 256 293
imp 11853 89
all 11854
imp 11855 89
imp 11856 89
imp 292 11857
imp 11858 89
imp 1331 11859
imp 11860 89
imp 11852 11861
imp 11862 89
imp 11844 11863
imp 1387 11864
all 11865
all 11866
= 174 1392
imp 11868 89
all 11869
imp 11870 89
+ 1397 17
= 132 11872
imp 11873 89
all 11874
imp 11875 89
imp 11876 89
imp 11871 11877
imp 11878 89
imp 11879 89
imp 11867 11880
imp 11881 89
imp 11882 89
imp 11837 11883
imp 11884 89
imp 11885 89
all 11886
imp 11887 89
spec 6869 17 1860
= 221 10376
imp 11890 89
all 11891
imp 11892 89
+ 10381 0
= 117 11894
imp 11895 89
all 11896
imp 11897 89
imp 11898 89
imp 11893 11899
imp 11900 89
* 271 132
s 11902
= 270 11903
imp 11904 89
all 11905
imp 11906 89
* 1 11903
+ 11908 6
= 454 11909
imp 11910 89
all 11911
imp 11912 89
imp 11913 89
imp 11907 11914
imp 11915 89
imp 1139 11916
= 7 11903
imp 11918 89
all 11919
imp 11920 89
+ 11908 5
= 454 11922
imp 11923 89
all 11924
imp 11925 89
imp 11926 89
imp 11921 11927
imp 11928 89
imp 1141 11929
imp 11930 89
imp 11917 11931
imp 11932 89
imp 832 11933
imp 1018 11934
all 11935
all 11936
imp 11937 11809
imp 11938 89
imp 11939 89
imp 11901 11940
imp 11941 89
spec 11886 5 1860
mp 11901 1860 1860
= 750 2224
imp 11945 89
all 11946
imp 11947 89
= 7 474
imp 11949 89
all 11950
imp 11951 89
* 1 474
+ 11953 5
= 256 11954
imp 11955 89
all 11956
imp 11957 89
imp 11958 89
imp 11952 11959
imp 11960 89
* 915 454
s 11962
= 270 11963
imp 11964 89
all 11965
imp 11966 89
* 1 11963
+ 11968 6
= 256 11969
imp 11970 89
all 11971
imp 11972 89
imp 11973 89
imp 11967 11974
imp 11975 89
imp 9362 11976
= 7 11963
imp 11978 89
all 11979
imp 11980 89
+ 11968 5
= 256 11982
imp 11983 89
all 11984
imp 11985 89
imp 11986 89
imp 11981 11987
imp 11988 89
imp 9364 11989
imp 11990 89
imp 11977 11991
imp 11992 89
imp 11961 11993
imp 11948 11994
* 271 256
s 11996
= 270 11997
imp 11998 89
all 11999
imp 12000 89
* 1 11997
+ 12002 6
= 604 12003
imp 12004 89
all 12005
imp 12006 89
imp 12007 89
imp 12001 12008
imp 12009 89
imp 4106 12010
= 7 11997
imp 12012 89
all 12013
imp 12014 89
+ 12002 5
= 604 12016
imp 12017 89
all 12018
imp 12019 89
imp 12020 89
imp 12015 12021
imp 12022 89
imp 4108 12023
imp 12024 89
imp 12011 12025
imp 12026 89
imp 613 12027
imp 5263 12028
all 12029
spec 12030 5 1860
spec 11995 1 12031
= 750 775
imp 12033 89
all 12034
imp 12035 89
imp 3292 9498
imp 12036 12037
spec 11496 256 11497
spec 12038 874 12039
mp 1018 12040 1860
mp 3342 12041 3367
mp 1249 12032 12042
mp 832 12043 1860
intro 12044
intro 12045
gen 12046
gen 12047
mp 11937 1860 12048
mp 11808 12049 1860
intro 12050
mp 11939 11944 12051
intro 12052
mp 11942 11943 12053
intro 12054
mp 11888 11889 12055
intro 12056
mp 6871 1860 12057
* 1253 17
s 12059
= 270 12060
imp 12061 89
all 12062
imp 12063 89
* 1 12060
+ 12065 6
= 117 12066
imp 12067 89
all 12068
imp 12069 89
imp 12070 89
imp 12064 12071
imp 12072 89
= 647 12060
imp 12074 89
all 12075
imp 12076 89
+ 12065 132
= 117 12078
imp 12079 89
all 12080
imp 12081 89
imp 12082 89
imp 12077 12083
imp 12084 89
* 5194 117
s 12086
= 4553 12087
imp 12088 89
all 12089
imp 12090 89
* 1 12087
+ 12092 454
= 132 12093
imp 12094 89
all 12095
imp 12096 89
imp 12097 89
imp 12091 12098
imp 12099 89
= 7 12087
imp 12101 89
all 12102
imp 12103 89
+ 12092 5
= 132 12105
imp 12106 89
all 12107
imp 12108 89
imp 12109 89
imp 12104 12110
imp 12111 89
imp 12112 6043
imp 12100 12113
* 5267 132
s 12115
= 174 12116
imp 12117 89
all 12118
imp 12119 89
* 1 12116
+ 12121 17
= 454 12122
imp 12123 89
all 12124
imp 12125 89
imp 12126 89
imp 12120 12127
imp 12128 89
= 7 12116
imp 12130 89
all 12131
imp 12132 89
+ 12121 5
= 454 12134
imp 12135 89
all 12136
imp 12137 89
imp 12138 89
imp 12133 12139
imp 12140 89
imp 12141 109
imp 12129 12142
all 12143
= 174 474
imp 12145 89
all 12146
imp 12147 89
+ 11953 17
= 256 12149
imp 12150 89
all 12151
imp 12152 89
imp 12153 89
imp 12148 12154
imp 12155 89
imp 11961 109
imp 12156 12157
all 12158
all 12159
= 604 548
imp 12161 89
all 12162
imp 12163 89
imp 12164 89
imp 546 12165
imp 12166 89
= 604 702
imp 12168 89
all 12169
imp 12170 89
imp 12171 89
imp 701 12172
imp 12173 89
imp 12174 109
imp 12167 12175
all 12176
all 12177
all 12178
spec 715 17 1860
spec 12179 5 12180
spec 12160 646 12181
spec 12144 117 12182
spec 12114 198 12183
mp 12085 12184 1860
imp 11567 12073
= 7 12060
imp 12187 89
all 12188
imp 12189 89
+ 12065 5
= 117 12191
imp 12192 89
all 12193
imp 12194 89
imp 12195 89
imp 12190 12196
imp 12197 89
imp 11569 12198
imp 12199 89
imp 12186 12200
= 4553 648
imp 12202 89
all 12203
imp 12204 89
= 3513 874
imp 12206 89
all 12207
imp 12208 89
* 874 117
s 12210
= 7 12211
imp 12212 89
all 12213
imp 12214 89
* 1 12211
+ 12216 5
= 132 12217
imp 12218 89
all 12219
imp 12220 89
imp 12221 89
imp 12215 12222
imp 12223 89
= 270 12087
imp 12225 89
all 12226
imp 12227 89
+ 12092 6
= 132 12229
imp 12230 89
all 12231
imp 12232 89
imp 12233 89
imp 12228 12234
imp 12235 89
imp 11613 12236
imp 11615 12112
imp 12238 89
imp 12237 12239
imp 12240 89
imp 12224 12241
imp 12209 12242
imp 1249 11934
all 12244
spec 12245 132 1860
spec 12243 1 12246
spec 97 646 1860
mp 12205 12247 12248
mp 11808 12249 1860
mp 12186 1860 1860
intro 12251
intro 12252
mp 12201 12250 12253
intro 12254
dne 12255
mp 11567 12256 1860
mp 12073 12185 12257
intro 12258
mp 11782 1860 12259
spec 12114 1 12183
mp 12085 12261 1860
mp 12199 1860 1860
intro 12263
intro 12264
mp 12201 12250 12265
intro 12266
dne 12267
mp 11569 12268 1860
mp 12198 12262 12269
intro 12270
mp 11784 12260 12271
intro 12272
mp 11787 12058 12273
intro 12274
mp 11790 11830 12275
intro 12276
mp 11829 1860 12277
intro 12278
gen 12279
mp 11810 11817 12280
intro 12281
dne 12282
intro 12283
mp 897 1860 1860
intro 12285
intro 12286
mp 899 1860 12287
intro 12288
dne 12289
mp 897 12284 12290
intro 12291
mp 881 1860 1860
intro 12293
intro 12294
mp 899 1860 12295
intro 12296
dne 12297
mp 881 12292 12298
intro 12299
mp 900 1860 1860
intro 12301
intro 12302
mp 902 1860 12303
intro 12304
dne 12305
mp 900 12300 12306
intro 12307
mp 902 1860 11130
intro 12309
dne 12310
mp 236 12308 12311
intro 12312
mp 903 12313 1860
mp 11793 1860 12314
intro 12315
gen 12316
mp 905 1860 12317
intro 12318
dne 12319
mp 11780 1860 12320
intro 12321
gen 12322
mp 908 1860 12323
intro 12324
dne 12325
intro 12326
gen 12327
gen 12328
gen 12329
mp 1179 11779 12330
intro 12331
= 647 10376
imp 12333 89
all 12334
imp 12335 89
+ 10381 132
= 117 12337
imp 12338 89
all 12339
imp 12340 89
imp 12341 89
imp 12336 12342
imp 12343 89
imp 10389 11783
imp 12344 12345
= 174 10338
imp 12347 89
all 12348
imp 12349 89
+ 10343 17
= 132 12351
imp 12352 89
all 12353
imp 12354 89
imp 12355 89
imp 12350 12356
imp 12357 89
= 7 10338
imp 12359 89
all 12360
imp 12361 89
+ 10343 5
= 132 12363
imp 12364 89
all 12365
imp 12366 89
imp 12367 89
imp 12362 12368
imp 12369 89
imp 12370 109
imp 12358 12371
all 12372
= 256 548
imp 12374 89
all 12375
imp 12376 89
imp 12377 89
imp 546 12378
imp 12379 89
= 256 702
imp 12381 89
all 12382
imp 12383 89
imp 12384 89
imp 701 12385
imp 12386 89
imp 12387 109
imp 12380 12388
all 12389
all 12390
all 12391
spec 715 5 1860
spec 12392 1 12393
spec 713 0 12394
spec 12373 17 12395
spec 12346 0 12396
mp 986 12397 1860
mp 236 12398 1860
intro 12399
mp 986 1860 1860
intro 12401
intro 12402
mp 1120 1860 12403
intro 12404
dne 12405
mp 986 12400 12406
intro 12407
mp 1119 1860 1860
intro 12409
intro 12410
mp 1120 1860 12411
intro 12412
dne 12413
mp 1119 12408 12414
intro 12415
mp 1121 1860 1860
intro 12417
intro 12418
mp 1123 1860 12419
intro 12420
dne 12421
mp 1121 12416 12422
intro 12423
mp 1123 1860 11130
intro 12425
dne 12426
mp 236 12424 12427
intro 12428
mp 1124 12429 1860
mp 3369 1860 12430
intro 12431
gen 12432
mp 1126 1860 12433
intro 12434
dne 12435
mp 1456 1860 12436
intro 12437
gen 12438
mp 1129 1860 12439
intro 12440
dne 12441
intro 12442
gen 12443
gen 12444
mp 1133 12332 12445
intro 12446
imp 1280 109
imp 10006 12448
all 12449
all 12450
imp 1102 12451
all 12452
imp 974 4890
imp 12454 89
imp 12455 89
imp 236 12456
imp 12457 89
imp 12458 89
all 12459
imp 12460 89
imp 12461 89
all 12462
imp 12463 89
imp 998 109
imp 12464 12465
all 12466
all 12467
ind 1102
spec 999 1 1860
mp 998 12470 1860
subst 1283 1 0 12471 7006
spec 999 5 1860
mp 12464 12473 1860
subst 7086 0 1 12472 12474
intro 12475
intro 12476
gen 12477
gen 12478
mp 12468 12469 12479
imp 9975 8039
imp 10009 7086
imp 12482 89
imp 12481 12483
imp 12484 89
imp 12485 89
imp 9965 12486
imp 12487 89
imp 12488 89
all 12489
imp 7012 6860
imp 12491 89
imp 12492 89
imp 236 12493
imp 12494 89
imp 12495 89
all 12496
imp 12497 89
imp 12498 89
all 12499
imp 12500 89
= 952 454
imp 12502 89
all 12503
imp 12504 89
= 1 454
imp 957 12506
imp 260 12507
all 12508
imp 12509 89
imp 12505 12510
imp 12511 89
imp 12512 199
imp 12512 89
imp 12514 109
imp 12515 89
imp 12513 12516
imp 12517 89
imp 12518 89
imp 12501 12519
imp 12520 89
imp 12521 89
all 12522
imp 12523 89
imp 9917 12524
spec 1073 17 1860
spec 12525 5 12526
mp 10006 12527 1860
imp 12512 8039
imp 12514 7086
imp 12530 89
imp 12529 12531
imp 12532 89
imp 12533 89
imp 12501 12534
imp 12535 89
imp 12536 89
all 12537
imp 10263 199
imp 10265 109
imp 12540 89
imp 12539 12541
imp 12542 89
imp 12543 89
imp 7085 12544
imp 12545 89
imp 12546 89
all 12547
imp 12548 89
imp 9944 12549
spec 1073 117 1860
spec 12550 5 12551
mp 9906 12552 1860
mp 12530 1860 1860
intro 12554
intro 12555
mp 12532 1860 12556
intro 12557
dne 12558
mp 12514 12559 1860
subst 1053 17 1 12560 5920
spec 7116 5 1860
spec 7088 1 12562
mp 7047 12563 1860
mp 12501 12564 1860
subst 7086 1 17 12561 12565
imp 12512 7272
imp 12514 7274
imp 12568 89
imp 12567 12569
mp 12568 1860 1860
intro 12571
intro 12572
mp 12570 1860 12573
intro 12574
dne 12575
mp 12514 12576 1860
subst 6043 5 17 12566 12577
mp 11655 1860 12578
intro 12579
mp 12529 1860 1860
intro 12581
intro 12582
mp 12532 1860 12583
intro 12584
dne 12585
mp 12512 12586 1860
subst 1053 17 198 12587 5920
subst 11704 5 1 12565 11706
subst 6516 198 17 12588 12589
mp 12567 1860 1860
intro 12591
intro 12592
mp 12570 1860 12593
intro 12594
dne 12595
mp 12512 12596 1860
subst 6043 6 17 12590 12597
mp 11655 1860 12598
intro 12599
mp 12514 12580 12600
intro 12601
dne 12602
intro 12603
mp 12533 1860 1860
intro 12605
intro 12606
mp 12535 1860 12607
intro 12608
dne 12609
mp 12533 12604 12610
intro 12611
mp 12501 1860 1860
intro 12613
intro 12614
mp 12535 1860 12615
intro 12616
dne 12617
mp 12501 12612 12618
intro 12619
mp 12536 12620 1860
mp 11655 1860 12621
intro 12622
gen 12623
mp 12538 12553 12624
intro 12625
dne 12626
intro 12627
mp 12485 1860 1860
intro 12629
intro 12630
mp 12487 1860 12631
intro 12632
dne 12633
mp 12485 12628 12634
intro 12635
mp 9965 1860 1860
intro 12637
intro 12638
mp 12487 1860 12639
intro 12640
dne 12641
mp 9965 12636 12642
intro 12643
mp 12488 12644 1860
mp 37 1860 12645
intro 12646
gen 12647
mp 12490 12528 12648
intro 12649
dne 12650
intro 12651
intro 12652
gen 12653
gen 12654
intro 12655
gen 12656
mp 12453 12480 12657
mp 1103 12447 12658
intro 12659
imp 12490 89
imp 12512 11781
imp 12514 11783
imp 12663 89
imp 12662 12664
imp 12665 89
imp 12666 89
imp 12501 12667
imp 12668 89
imp 12669 89
all 12670
imp 12671 89
imp 10263 11818
imp 10265 6043
imp 12674 89
imp 12673 12675
imp 12676 89
imp 12677 89
imp 7085 12678
imp 12679 89
imp 12680 89
all 12681
imp 12682 89
spec 12681 1 1860
imp 964 11851
imp 966 11859
imp 12686 89
imp 12685 12687
imp 12688 89
imp 11844 12689
imp 1387 12690
all 12691
all 12692
imp 12693 11880
imp 12694 89
imp 12695 89
imp 11837 12696
imp 12697 89
imp 12698 89
all 12699
imp 12700 89
spec 12499 17 1860
imp 964 11916
imp 966 11929
imp 12704 89
imp 12703 12705
imp 12706 89
imp 832 12707
imp 1018 12708
all 12709
all 12710
imp 12711 11809
imp 12712 89
imp 12713 89
imp 11901 12714
imp 12715 89
spec 12699 5 1860
imp 1059 11976
imp 1061 11989
imp 12719 89
imp 12718 12720
imp 12721 89
imp 11961 12722
imp 11948 12723
imp 964 12010
imp 966 12023
imp 12726 89
imp 12725 12727
imp 12728 89
imp 613 12729
imp 5263 12730
all 12731
spec 12732 5 1860
spec 12724 1 12733
mp 1249 12734 12042
mp 832 12735 1860
intro 12736
intro 12737
gen 12738
gen 12739
mp 12711 1860 12740
mp 11808 12741 1860
intro 12742
mp 12713 11944 12743
intro 12744
mp 12716 12717 12745
intro 12746
mp 12701 12702 12747
intro 12748
mp 12501 1860 12749
imp 12512 12073
imp 12514 12198
imp 12752 89
imp 12751 12753
imp 10263 12236
imp 10265 12112
imp 12756 89
imp 12755 12757
imp 12758 89
imp 12224 12759
imp 12209 12760
imp 1249 12708
all 12762
spec 12763 132 1860
spec 12761 1 12764
mp 12205 12765 12248
mp 11808 12766 1860
mp 12751 1860 1860
intro 12768
intro 12769
mp 12754 12767 12770
intro 12771
dne 12772
mp 12512 12773 1860
mp 12073 12185 12774
intro 12775
mp 12662 1860 12776
mp 12752 1860 1860
intro 12778
intro 12779
mp 12754 12767 12780
intro 12781
dne 12782
mp 12514 12783 1860
mp 12198 12262 12784
intro 12785
mp 12663 12777 12786
intro 12787
mp 12666 12750 12788
intro 12789
mp 12669 12684 12790
intro 12791
mp 12683 1860 12792
intro 12793
gen 12794
mp 11810 11817 12795
intro 12796
dne 12797
intro 12798
mp 1004 1860 12287
intro 12800
dne 12801
mp 897 12799 12802
intro 12803
mp 1003 1860 1860
intro 12805
intro 12806
mp 1004 1860 12807
intro 12808
dne 12809
mp 1003 12804 12810
intro 12811
mp 1005 1860 1860
intro 12813
intro 12814
mp 1007 1860 12815
intro 12816
dne 12817
mp 1005 12812 12818
intro 12819
mp 1007 1860 11130
intro 12821
dne 12822
mp 236 12820 12823
intro 12824
mp 1008 12825 1860
mp 12672 1860 12826
intro 12827
gen 12828
mp 1010 1860 12829
intro 12830
dne 12831
mp 12661 1860 12832
intro 12833
gen 12834
mp 1013 1860 12835
intro 12836
dne 12837
intro 12838
gen 12839
gen 12840
mp 1074 12660 12841
intro 12842
mp 988 1860 12403
intro 12844
dne 12845
mp 986 12400 12846
intro 12847
mp 974 1860 1860
intro 12849
intro 12850
mp 988 1860 12851
intro 12852
dne 12853
mp 974 12848 12854
intro 12855
mp 989 1860 1860
intro 12857
intro 12858
mp 991 1860 12859
intro 12860
dne 12861
mp 989 12856 12862
intro 12863
mp 991 1860 11130
intro 12865
dne 12866
mp 236 12864 12867
intro 12868
mp 992 12869 1860
mp 3369 1860 12870
intro 12871
gen 12872
mp 994 1860 12873
intro 12874
dne 12875
mp 1456 1860 12876
intro 12877
gen 12878
mp 997 1860 12879
intro 12880
dne 12881
intro 12882
gen 12883
mp 1000 12843 12884
intro 12885
imp 909 89
all 12887
imp 12888 89
imp 948 12889
all 12890
imp 1130 89
all 12892
imp 12893 89
ind 948
spec 12892 0 1860
spec 320 1 1860
mp 320 12896 12897
intro 12898
mp 12894 12895 12899
imp 1306 89
all 12901
imp 12902 89
spec 12901 1 1860
imp 1165 1306
imp 1160 12905
imp 768 1336
all 12907
all 12908
imp 12909 859
imp 12910 89
imp 12911 89
imp 236 12912
imp 12913 89
imp 12914 89
all 12915
imp 12916 89
imp 12917 89
all 12918
imp 12919 89
imp 878 1336
all 12921
all 12922
imp 12923 898
imp 12924 89
imp 12925 89
imp 236 12926
imp 12927 89
imp 12928 89
all 12929
imp 12930 89
imp 12931 89
all 12932
imp 12933 89
imp 288 12934
imp 12920 12935
all 12936
spec 913 17 1860
spec 12937 5 12938
spec 12906 1 12939
mp 870 12940 1860
mp 873 12941 1860
mp 909 12904 12942
intro 12943
mp 12903 1860 12944
intro 12945
spec 12901 198 1860
imp 1295 10067
imp 12948 89
imp 12949 89
imp 236 12950
imp 12951 89
imp 12952 89
all 12953
imp 12954 89
imp 12955 89
all 12956
imp 12957 89
imp 1163 12958
imp 1160 12959
imp 12923 929
imp 12961 89
imp 12962 89
imp 236 12963
imp 12964 89
imp 12965 89
all 12966
imp 12967 89
imp 12968 89
all 12969
imp 12970 89
imp 268 12971
imp 12920 12972
all 12973
spec 944 17 1860
spec 12974 5 12975
spec 12960 1 12976
mp 870 12977 1860
mp 872 12978 1860
mp 940 12947 12979
intro 12980
mp 12903 1860 12981
intro 12982
mp 873 12946 12983
intro 12984
dne 12985
mp 12903 1860 12986
intro 12987
gen 12988
mp 947 1860 12989
intro 12990
dne 12991
intro 12992
gen 12993
mp 12891 12900 12994
gen 12995
mp 950 12886 12996
intro 12997
imp 9699 10116
imp 12999 89
imp 13000 89
imp 236 13001
imp 13002 89
imp 13003 89
all 13004
imp 13005 89
imp 13006 89
all 13007
imp 13008 89
imp 9739 10205
imp 13010 89
imp 13011 89
imp 236 13012
imp 13013 89
imp 13014 89
all 13015
imp 13016 89
imp 13017 89
all 13018
imp 13019 89
imp 10220 1529
all 13021
all 13022
imp 13023 10241
imp 13024 89
imp 13025 89
imp 236 13026
imp 13027 89
imp 13028 89
all 13029
imp 13030 89
imp 13031 89
all 13032
imp 13033 89
imp 11613 10115
imp 11615 10277
imp 13036 89
imp 13035 13037
imp 13038 89
imp 4106 10302
imp 4108 10310
imp 13041 89
imp 13040 13042
imp 13043 89
imp 10295 13044
imp 5263 13045
all 13046
all 13047
imp 13048 10326
imp 13049 89
imp 13050 89
imp 10288 13051
imp 13052 89
imp 13053 89
all 13054
imp 13055 89
spec 13032 5 1860
spec 13054 1 1860
imp 1329 10414
imp 1331 10482
imp 13060 89
imp 13059 13061
imp 4104 1161
all 13063
imp 13064 10516
imp 13064 89
imp 13066 10438
imp 13067 89
imp 13065 13068
imp 13069 89
imp 10504 13070
imp 10489 13071
imp 1522 10538
imp 1524 10551
imp 13074 89
imp 13073 13075
imp 13076 89
imp 784 13077
imp 4584 13078
all 13079
spec 13080 5 1860
spec 13072 1 13081
mp 1387 13082 1860
mp 10140 13083 10728
mp 13059 1860 1860
intro 13085
intro 13086
mp 13062 13084 13087
intro 13088
dne 13089
mp 1329 13090 1860
mp 10414 10469 13091
intro 13092
mp 1330 1860 13093
mp 13060 1860 1860
intro 13095
intro 13096
mp 13062 13084 13097
intro 13098
dne 13099
mp 1331 13100 1860
mp 10482 10741 13101
intro 13102
mp 1332 13094 13103
intro 13104
intro 13105
mp 1387 13106 10772
mp 1335 1860 13107
intro 13108
imp 4104 1440
all 13110
imp 13111 10790
imp 13111 89
imp 13113 10804
imp 13114 89
imp 13112 13115
imp 13116 89
imp 4104 8117
all 13118
imp 13119 10836
imp 13119 89
imp 13121 10850
imp 13122 89
imp 13120 13123
imp 13124 89
subst 13125 256 1 11042 1860
subst 13117 604 5 10809 13126
mp 1335 1860 13127
intro 13128
mp 10399 13109 13129
intro 13130
dne 13131
intro 13132
intro 13133
gen 13134
gen 13135
mp 9699 1860 13136
mp 10115 13137 1860
intro 13138
mp 13000 10397 13139
intro 13140
mp 13003 13058 13141
intro 13142
mp 13056 13057 13143
intro 13144
intro 13145
mp 13035 1860 11064
mp 11613 1860 1860
intro 13148
dne 13149
intro 13150
mp 13036 13147 13151
intro 13152
mp 13039 13146 13153
intro 13154
mp 10144 13155 11079
intro 13156
mp 10115 13157 11087
intro 13158
mp 10147 13159 1860
mp 13034 1860 13160
intro 13161
gen 13162
mp 10149 1860 13163
intro 13164
dne 13165
mp 13020 1860 13166
intro 13167
gen 13168
mp 10152 10191 13169
intro 13170
dne 13171
intro 13172
mp 860 1860 11106
intro 13174
dne 13175
mp 764 13173 13176
intro 13177
mp 858 1860 1860
intro 13179
intro 13180
mp 860 1860 13181
intro 13182
dne 13183
mp 858 13178 13184
intro 13185
mp 861 1860 1860
intro 13187
intro 13188
mp 863 1860 13189
intro 13190
dne 13191
mp 861 13186 13192
intro 13193
mp 863 1860 11130
intro 13195
dne 13196
mp 236 13194 13197
intro 13198
mp 864 13199 1860
mp 13009 1860 13200
intro 13201
gen 13202
mp 866 1860 13203
intro 13204
dne 13205
mp 9696 1860 13206
intro 13207
gen 13208
mp 869 1860 13209
intro 13210
dne 13211
intro 13212
intro 13213
gen 13214
gen 13215
gen 13216
mp 945 12998 13217
intro 13218
imp 9699 11155
imp 13220 89
imp 13221 89
imp 236 13222
imp 13223 89
imp 13224 89
all 13225
imp 13226 89
imp 13227 89
all 13228
imp 13229 89
imp 9739 11187
imp 13231 89
imp 13232 89
imp 236 13233
imp 13234 89
imp 13235 89
all 13236
imp 13237 89
imp 13238 89
all 13239
imp 13240 89
imp 13023 11211
imp 13242 89
imp 13243 89
imp 236 13244
imp 13245 89
imp 13246 89
all 13247
imp 13248 89
imp 13249 89
all 13250
imp 13251 89
imp 13048 11230
imp 13253 89
imp 13254 89
imp 10288 13255
imp 13256 89
imp 13257 89
all 13258
imp 13259 89
spec 13250 5 1860
spec 13258 1 1860
mp 10277 13137 1860
intro 13263
mp 13221 10397 13264
intro 13265
mp 13224 13262 13266
intro 13267
mp 13260 13261 13268
intro 13269
intro 13270
mp 13035 1860 13151
mp 13036 13272 11064
intro 13273
mp 13039 13271 13274
intro 13275
mp 10144 13276 11257
intro 13277
mp 10277 13278 11265
intro 13279
mp 11168 13280 1860
mp 13252 1860 13281
intro 13282
gen 13283
mp 11170 1860 13284
intro 13285
dne 13286
mp 13241 1860 13287
intro 13288
gen 13289
mp 11173 11174 13290
intro 13291
dne 13292
intro 13293
mp 764 13294 13176
intro 13295
mp 858 13296 13184
intro 13297
mp 861 13298 13192
intro 13299
mp 236 13300 13197
intro 13301
mp 864 13302 1860
mp 13230 1860 13303
intro 13304
gen 13305
mp 866 1860 13306
intro 13307
dne 13308
mp 9845 1860 13309
intro 13310
gen 13311
mp 869 1860 13312
intro 13313
dne 13314
intro 13315
intro 13316
gen 13317
gen 13318
gen 13319
mp 914 13219 13320
intro 13321
* 388 604
s 13323
= 7 13324
imp 13325 89
all 13326
imp 13327 89
* 1 13324
+ 13329 5
= 775 13330
imp 13331 89
all 13332
imp 13333 89
imp 13334 89
imp 13328 13335
imp 13336 89
imp 13337 89
all 13338
imp 817 89
all 13340
imp 13341 89
= 1323 248
imp 13343 89
all 13344
imp 13345 89
imp 13346 89
imp 246 13347
imp 13348 89
imp 13349 89
all 13350
imp 13351 89
all 13352
spec 425 256 1860
spec 13353 454 13354
spec 13342 5 13355
= 174 13324
imp 13357 89
all 13358
imp 13359 89
+ 13329 17
= 775 13361
imp 13362 89
all 13363
imp 13364 89
imp 13365 89
imp 13360 13366
imp 13367 89
* 646 775
s 13369
= 7 13370
imp 13371 89
all 13372
imp 13373 89
* 1 13370
+ 13375 5
= 808 13376
imp 13377 89
all 13378
imp 13379 89
imp 13380 89
imp 13374 13381
imp 13382 89
* 646 256
s 13384
= 174 13385
imp 13386 89
all 13387
imp 13388 89
* 1 13385
+ 13390 17
= 604 13391
imp 13392 89
all 13393
imp 13394 89
imp 13395 89
imp 13389 13396
imp 13397 89
= 7 13385
imp 13399 89
all 13400
imp 13401 89
+ 13390 5
= 604 13403
imp 13404 89
all 13405
imp 13406 89
imp 13407 89
imp 13402 13408
imp 13409 89
imp 13410 109
imp 13398 13411
* 648 604
s 13413
= 174 13414
imp 13415 89
all 13416
imp 13417 89
* 1 13414
+ 13419 17
= 775 13420
imp 13421 89
all 13422
imp 13423 89
imp 13424 89
imp 13418 13425
imp 13426 89
= 7 13414
imp 13428 89
all 13429
imp 13430 89
+ 13419 5
= 775 13432
imp 13433 89
all 13434
imp 13435 89
imp 13436 89
imp 13431 13437
imp 13438 89
imp 13439 109
imp 13427 13440
all 13441
* 388 775
s 13443
= 174 13444
imp 13445 89
all 13446
imp 13447 89
* 1 13444
+ 13449 17
= 808 13450
imp 13451 89
all 13452
imp 13453 89
imp 13454 89
imp 13448 13455
imp 13456 89
= 7 13444
imp 13458 89
all 13459
imp 13460 89
+ 13449 5
= 808 13462
imp 13463 89
all 13464
imp 13465 89
imp 13466 89
imp 13461 13467
imp 13468 89
imp 13469 109
imp 13457 13470
all 13471
all 13472
= 1323 548
imp 13474 89
all 13475
imp 13476 89
imp 13477 89
imp 546 13478
imp 13479 89
= 1323 702
imp 13481 89
all 13482
imp 13483 89
imp 13484 89
imp 701 13485
imp 13486 89
imp 13487 109
imp 13480 13488
all 13489
all 13490
all 13491
spec 715 454 1860
spec 13492 132 13493
spec 13473 17 13494
spec 13442 1 13495
spec 13412 5 13496
= 750 132
imp 13498 89
all 13499
imp 13500 89
= 647 454
imp 13502 89
all 13503
imp 13504 89
imp 13383 13410
imp 13505 13506
imp 768 10596
all 13508
spec 13509 17 1860
spec 13507 1 13510
mp 13501 13511 1860
mp 13337 13512 1860
mp 11961 13497 13513
mp 12156 13514 1860
subst 13383 1 5 13515 1860
mp 13368 1860 13516
intro 13517
gen 13518
mp 13339 13356 13519
intro 13520
dne 13521
intro 13522
intro 13523
intro 13524
gen 13525
gen 13526
gen 13527
gen 13528
gen 13529
gen 13530
gen 13531
mp 842 13322 13532
intro 13533
imp 453 373
imp 334 13535
all 13536
+ 3826 1
= 13538 5
imp 13539 89
all 13540
imp 13541 89
imp 13542 89
imp 13537 13543
imp 13544 89
imp 13545 89
imp 334 13546
imp 13547 89
imp 13548 89
all 13549
+ 4463 1
= 13551 5
imp 13552 89
all 13553
imp 13554 89
imp 13555 89
imp 376 13556
imp 13557 89
imp 13558 89
imp 334 13559
imp 13560 89
imp 13561 89
all 13562
imp 13563 89
spec 386 118 1860
spec 13564 5 13565
imp 817 255
imp 1018 13567
all 13568
all 13569
imp 13570 89
imp 1086 13571
imp 13572 89
imp 13573 89
all 13574
imp 13575 89
imp 13576 89
all 13577
imp 13578 89
imp 784 735
imp 768 13580
all 13581
all 13582
imp 13583 89
all 13584
= 8 454
imp 13586 89
all 13587
imp 13588 89
imp 13589 373
imp 334 13590
all 13591
imp 817 735
imp 1018 13593
all 13594
all 13595
imp 13596 89
all 13597
imp 13598 89
imp 9474 13599
imp 13592 13600
imp 334 13601
imp 10595 735
imp 597 13603
all 13604
all 13605
imp 13606 89
all 13607
imp 13608 89
imp 1956 13609
imp 376 13610
imp 334 13611
all 13612
= 1777 606
imp 13614 89
all 13615
imp 13616 89
imp 13617 89
imp 603 13618
imp 13619 89
imp 13620 735
imp 597 13621
all 13622
all 13623
imp 13624 89
all 13625
imp 13626 89
imp 3292 13627
imp 376 13628
imp 334 13629
all 13630
all 13631
spec 748 132 1860
spec 13632 117 13633
spec 13613 17 13634
spec 13602 1 13635
mp 334 13636 1860
mp 13537 13637 1860
= 1863 3826
imp 13639 89
all 13640
imp 13641 89
= 1944 4463
imp 13643 89
all 13644
imp 13645 89
imp 13555 9474
imp 13646 13647
= 1952 17
imp 13649 89
all 13650
imp 13651 89
imp 113 1956
imp 13652 13653
all 13654
spec 130 132 1860
spec 13655 3824 13656
spec 13648 1 13657
= 3824 3824
spec 13640 5 1860
refl 3824
law 13661
mp 13659 13660 13662
intro 13663
mp 13642 13658 13664
mp 13542 13665 1860
mp 6023 13638 13666
imp 10595 255
imp 1387 13668
all 13669
all 13670
imp 13671 89
imp 9016 13672
imp 13673 89
imp 13674 89
all 13675
imp 13676 89
imp 13677 89
all 13678
imp 13679 89
* 648 117
s 13681
= 647 13682
imp 13683 89
all 13684
imp 13685 89
* 1 13682
+ 13687 132
= 5 13688
imp 13689 89
all 13690
imp 13691 89
imp 13692 89
imp 13686 13693
imp 13694 89
= 132 10133
imp 13696 89
all 13697
imp 13698 89
imp 13699 89
imp 10131 13700
imp 13701 89
= 117 10133
imp 13703 89
all 13704
imp 13705 89
imp 13706 89
imp 10131 13707
imp 13708 89
imp 13702 13709
imp 1018 13710
all 13711
all 13712
imp 13713 89
imp 13695 13714
imp 13715 89
imp 13716 89
all 13717
imp 13589 264
imp 334 13719
all 13720
= 8 256
imp 13722 89
all 13723
imp 13724 89
imp 13725 583
imp 334 13726
all 13727
* 874 132
s 13729
= 174 13730
imp 13731 89
all 13732
imp 13733 89
* 1 13730
+ 13735 17
= 5 13736
imp 13737 89
all 13738
imp 13739 89
imp 13740 89
imp 13734 13741
imp 13742 89
= 454 606
imp 13744 89
all 13745
imp 13746 89
imp 13747 89
imp 603 13748
imp 13749 89
imp 13750 620
imp 1387 13751
all 13752
all 13753
imp 13754 89
imp 13743 13755
imp 13756 89
imp 13757 89
all 13758
imp 13759 89
imp 369 13760
imp 13728 13761
imp 579 13762
imp 369 458
imp 334 13764
all 13765
= 5 12149
imp 13767 89
all 13768
imp 13769 89
imp 13770 89
imp 12148 13771
imp 13772 89
= 256 777
imp 13774 89
all 13775
imp 13776 89
imp 13777 89
imp 774 13778
imp 13779 89
= 117 777
imp 13781 89
all 13782
imp 13783 89
imp 13784 89
imp 774 13785
imp 13786 89
imp 13780 13787
imp 597 13788
all 13789
all 13790
imp 13791 89
imp 13773 13792
imp 13793 89
imp 13794 89
all 13795
imp 13796 89
imp 453 13797
imp 13766 13798
imp 449 13799
all 13800
spec 636 1 1860
spec 635 5 13802
spec 13801 117 13803
spec 13763 17 13804
mp 330 13805 1860
mp 13721 13806 1860
= 13551 17
imp 13808 89
all 13809
imp 13810 89
= 118 4463
imp 13812 89
all 13813
imp 13814 89
= 133 5363
imp 13816 89
all 13817
imp 13818 89
+ 5363 1
= 13820 5
imp 13821 89
all 13822
imp 13823 89
imp 13824 720
imp 13819 13825
spec 8650 3826 8651
spec 13826 5 13827
= 2484 3826
spec 13813 454 1860
spec 2049 454 2050
mp 13829 13830 13831
intro 13832
mp 13815 13828 13833
mp 13811 13834 1860
mp 122 13807 13835
imp 10618 255
imp 4549 13837
all 13838
all 13839
imp 13840 89
imp 7024 13841
imp 13842 89
imp 13843 89
all 13844
imp 13845 89
imp 13846 89
all 13847
imp 13848 89
spec 13847 1 1860
imp 817 13709
imp 1018 13851
all 13852
all 13853
imp 13854 89
imp 13695 13855
imp 13856 89
spec 13675 17 1860
mp 13695 1860 1860
= 454 10497
imp 13860 89
all 13861
imp 13862 89
imp 13863 89
imp 10495 13864
imp 13865 89
= 132 10497
imp 13867 89
all 13868
imp 13869 89
imp 13870 89
imp 10495 13871
imp 13872 89
imp 13866 13873
imp 12036 13874
= 454 777
imp 13876 89
all 13877
imp 13878 89
imp 13879 89
imp 774 13880
imp 13881 89
imp 13780 13882
imp 4549 13883
all 13884
spec 13885 5 1860
spec 13875 1 13886
mp 1018 13887 1860
* 388 808
s 13889
= 7 13890
imp 13891 89
all 13892
imp 13893 89
* 1 13890
+ 13895 5
= 1323 13896
imp 13897 89
all 13898
imp 13899 89
imp 13900 89
imp 13894 13901
imp 13902 89
imp 13903 13866
imp 12036 13904
imp 10618 13780
imp 4549 13906
all 13907
spec 13908 5 1860
spec 13905 1 13909
mp 1018 13910 1860
mp 817 13911 1860
mp 13702 13888 13912
intro 13913
intro 13914
gen 13915
gen 13916
mp 13854 13859 13917
intro 13918
mp 13857 13858 13919
intro 13920
mp 13677 13850 13921
intro 13922
intro 13923
mp 13713 1860 1860
intro 13925
intro 13926
mp 13715 1860 13927
intro 13928
dne 13929
mp 13713 13924 13930
intro 13931
intro 13859
intro 13933
mp 13715 1860 13934
intro 13935
dne 13936
mp 13695 13932 13937
intro 13938
mp 13716 13939 1860
mp 13849 1860 13940
intro 13941
gen 13942
mp 13718 13836 13943
intro 13944
dne 13945
mp 13680 1860 13946
intro 13947
gen 13948
mp 13585 13667 13949
intro 13950
dne 13951
intro 13952
mp 13542 1860 1860
intro 13954
intro 13955
mp 13544 1860 13956
intro 13957
dne 13958
mp 13542 13953 13959
intro 13960
mp 13537 1860 1860
intro 13962
intro 13963
mp 13544 1860 13964
intro 13965
dne 13966
mp 13537 13961 13967
intro 13968
mp 13545 1860 1860
intro 13970
intro 13971
mp 13547 1860 13972
intro 13973
dne 13974
mp 13545 13969 13975
intro 13976
mp 334 1860 1860
intro 13978
intro 13979
mp 13547 1860 13980
intro 13981
dne 13982
mp 334 13977 13983
intro 13984
mp 13548 13985 1860
mp 13579 1860 13986
intro 13987
gen 13988
mp 13550 13566 13989
intro 13990
dne 13991
gen 13992
gen 13993
gen 13994
gen 13995
mp 801 13534 13996
intro 13997
imp 784 13709
imp 6455 13999
all 14000
all 14001
imp 14002 89
all 14003
imp 14004 89
imp 369 14005
all 14006
= 25 17
imp 14008 89
all 14009
imp 14010 89
spec 14006 5 1860
spec 97 5 1860
mp 14011 14012 14013
intro 14014
= 174 646
imp 14016 89
all 14017
imp 14018 89
imp 14019 13999
all 14020
all 14021
imp 14022 89
all 14023
imp 14024 89
imp 509 14025
imp 14006 14026
all 14027
imp 240 736
all 14029
all 14030
imp 14031 89
all 14032
imp 14033 89
imp 11483 14034
ind 14006
imp 10140 11322
imp 240 14037
all 14038
all 14039
spec 14032 0 1860
mp 14040 14041 11509
intro 14042
intro 14043
mp 14035 14036 14044
mp 369 1860 1860
= 174 648
imp 14047 89
all 14048
imp 14049 89
imp 817 620
imp 14050 14051
all 14052
all 14053
imp 14054 89
all 14055
imp 14056 89
imp 10504 89
all 14058
imp 784 89
all 14060
imp 14061 89
= 808 248
imp 14063 89
all 14064
imp 14065 89
imp 14066 89
imp 246 14067
imp 14068 89
imp 14069 89
all 14070
imp 14071 89
all 14072
spec 425 454 1860
spec 14073 132 14074
spec 14062 5 14075
imp 10595 13787
imp 878 14077
all 14078
all 14079
imp 14080 89
all 14081
imp 14082 89
* 646 454
s 14084
= 174 14085
imp 14086 89
all 14087
imp 14088 89
* 1 14085
+ 14090 17
= 5 14091
imp 14092 89
all 14093
imp 14094 89
imp 14095 89
imp 14089 14096
imp 14097 89
imp 13882 13787
imp 768 14099
all 14100
all 14101
imp 14102 89
imp 14098 14103
imp 14104 89
imp 14105 89
all 14106
= 221 454
imp 14108 89
all 14109
imp 14110 89
imp 13589 260
imp 334 14112
all 14113
* 648 256
s 14115
= 174 14116
imp 14117 89
all 14118
imp 14119 89
* 1 14116
+ 14121 17
= 5 14122
imp 14123 89
all 14124
imp 14125 89
imp 14126 89
imp 14120 14127
imp 14128 89
= 256 810
imp 14130 89
all 14131
imp 14132 89
imp 14133 89
imp 807 14134
imp 14135 89
= 117 810
imp 14137 89
all 14138
imp 14139 89
imp 14140 89
imp 807 14141
imp 14142 89
imp 14136 14143
imp 1018 14144
all 14145
all 14146
imp 14147 89
imp 14129 14148
imp 14149 89
imp 14150 89
all 14151
imp 14152 89
imp 13589 14153
imp 14114 14154
imp 14111 14155
= 221 256
imp 14157 89
all 14158
imp 14159 89
imp 369 1107
imp 334 14161
all 14162
= 5 13361
imp 14164 89
all 14165
imp 14166 89
imp 14167 89
imp 13360 14168
imp 14169 89
= 604 10588
imp 14171 89
all 14172
imp 14173 89
imp 14174 89
imp 10586 14175
imp 14176 89
= 117 10588
imp 14178 89
all 14179
imp 14180 89
imp 14181 89
imp 10586 14182
imp 14183 89
imp 14177 14184
imp 597 14185
all 14186
all 14187
imp 14188 89
imp 14170 14189
imp 14190 89
imp 14191 89
all 14192
imp 14193 89
imp 13725 14194
imp 14163 14195
imp 14160 14196
all 14197
= 775 606
imp 14199 89
all 14200
imp 14201 89
imp 14202 89
imp 603 14203
imp 14204 89
imp 14205 620
imp 597 14206
all 14207
all 14208
imp 14209 89
imp 593 14210
imp 14211 89
imp 14212 89
all 14213
imp 14214 89
imp 369 14215
imp 586 14216
imp 579 14217
all 14218
all 14219
spec 636 5 1860
spec 14220 117 14221
spec 14198 17 14222
spec 14156 1 14223
mp 449 14224 1860
= 8 604
imp 14226 89
all 14227
imp 14228 89
imp 14229 260
imp 334 14230
spec 14231 1 1860
mp 334 14232 1860
= 133 256
imp 14234 89
all 14235
imp 14236 89
= 25 454
imp 14238 89
all 14239
imp 14240 89
imp 6023 113
imp 14241 14242
spec 129 117 9406
spec 14243 454 14244
mp 453 14245 1860
mp 14237 14246 1860
mp 13725 14233 14247
intro 14248
intro 14249
gen 14250
mp 461 14225 14251
= 1952 132
imp 14253 89
all 14254
imp 14255 89
imp 3292 113
imp 10757 14257
spec 129 256 9406
spec 14258 117 14259
* 646 604
s 14261
= 7 14262
imp 14263 89
all 14264
imp 14265 89
* 1 14262
+ 14267 5
= 775 14268
imp 14269 89
all 14270
imp 14271 89
imp 14272 89
imp 14266 14273
imp 14274 89
= 8 775
imp 14276 89
all 14277
imp 14278 89
imp 14275 14279
= 8 808
imp 14281 89
all 14282
imp 14283 89
imp 817 14284
all 14285
= 8 1323
imp 14287 89
all 14288
imp 14289 89
imp 13349 14290
all 14291
all 14292
spec 641 256 1860
spec 14293 454 14294
spec 14286 17 14295
spec 14280 1 14296
mp 10504 14297 1860
mp 14229 14260 14298
mp 14256 14299 1860
mp 453 14252 14300
imp 10618 14143
imp 1249 14302
all 14303
all 14304
imp 14305 89
all 14306
imp 14307 89
spec 14306 1 1860
= 5 454
imp 14310 89
= 750 604
imp 14312 89
all 14313
imp 14314 89
= 256 13462
imp 14316 89
all 14317
imp 14318 89
imp 14319 89
imp 13461 14320
imp 14321 89
= 132 13462
imp 14323 89
all 14324
imp 14325 89
imp 14326 89
imp 13461 14327
imp 14328 89
imp 14322 14329
imp 14315 14330
= 454 10588
imp 14332 89
all 14333
imp 14334 89
imp 14335 89
imp 10586 14336
imp 14337 89
imp 14177 14338
imp 1387 14339
all 14340
spec 14341 5 1860
spec 14331 1 14342
mp 768 14343 1860
* 388 1323
s 14345
= 7 14346
imp 14347 89
all 14348
imp 14349 89
* 1 14346
+ 14351 5
= 1777 14352
imp 14353 89
all 14354
imp 14355 89
imp 14356 89
imp 14350 14357
imp 14358 89
imp 14359 14322
imp 14315 14360
imp 10642 14177
imp 1387 14362
all 14363
spec 14364 5 1860
spec 14361 1 14365
mp 768 14366 1860
mp 10595 14367 1860
mp 13882 14344 14368
intro 14369
= 25 256
imp 14371 89
all 14372
imp 14373 89
spec 10760 454 10761
spec 10767 454 10768
mp 878 14376 1860
mp 14374 14375 14377
mp 14311 14378 1860
mp 768 14370 14379
mp 13787 1860 14380
intro 14381
* 6 775
s 14383
= 174 14384
imp 14385 89
all 14386
imp 14387 89
* 1 14384
+ 14389 17
= 132 14390
imp 14391 89
all 14392
imp 14393 89
imp 14394 89
imp 14388 14395
imp 14396 89
subst 958 5 454 1860 5361
* 874 808
s 14399
= 7 14400
imp 14401 89
all 14402
imp 14403 89
* 1 14400
+ 14405 5
= 1323 14406
imp 14407 89
all 14408
imp 14409 89
imp 14410 89
imp 14404 14411
imp 14412 89
* 1245 775
s 14414
= 7 14415
imp 14416 89
all 14417
imp 14418 89
* 1 14415
+ 14420 5
= 132 14421
imp 14422 89
all 14423
imp 14424 89
imp 14425 89
imp 14419 14426
imp 14427 89
= 647 14400
imp 14429 89
all 14430
imp 14431 89
+ 14405 132
= 1323 14433
imp 14434 89
all 14435
imp 14436 89
imp 14437 89
imp 14432 14438
imp 14439 89
* 1245 1323
s 14441
= 4553 14442
imp 14443 89
all 14444
imp 14445 89
* 1 14442
+ 14447 454
= 1777 14448
imp 14449 89
all 14450
imp 14451 89
imp 14452 89
imp 14446 14453
imp 14454 89
= 7 14442
imp 14456 89
all 14457
imp 14458 89
+ 14447 5
= 1777 14460
imp 14461 89
all 14462
imp 14463 89
imp 14464 89
imp 14459 14465
imp 14466 89
imp 14467 6043
imp 14455 14468
* 2224 1777
s 14470
= 174 14471
imp 14472 89
all 14473
imp 14474 89
* 1 14471
+ 14476 17
= 1516 14477
imp 14478 89
all 14479
imp 14480 89
imp 14481 89
imp 14475 14482
imp 14483 89
= 7 14471
imp 14485 89
all 14486
imp 14487 89
+ 14476 5
= 1516 14489
imp 14490 89
all 14491
imp 14492 89
imp 14493 89
imp 14488 14494
imp 14495 89
imp 14496 109
imp 14484 14497
all 14498
* 388 1516
s 14500
= 174 14501
imp 14502 89
all 14503
imp 14504 89
* 1 14501
+ 14506 17
= 1782 14507
imp 14508 89
all 14509
imp 14510 89
imp 14511 89
imp 14505 14512
imp 14513 89
= 7 14501
imp 14515 89
all 14516
imp 14517 89
+ 14506 5
= 1782 14519
imp 14520 89
all 14521
imp 14522 89
imp 14523 89
imp 14518 14524
imp 14525 89
imp 14526 109
imp 14514 14527
all 14528
all 14529
= 1829 548
imp 14531 89
all 14532
imp 14533 89
imp 14534 89
imp 546 14535
imp 14536 89
= 1829 702
imp 14538 89
all 14539
imp 14540 89
imp 14541 89
imp 701 14542
imp 14543 89
imp 14544 109
imp 14537 14545
all 14546
all 14547
all 14548
spec 715 808 1860
spec 14549 775 14550
spec 14530 454 14551
spec 14499 117 14552
spec 14469 1 14553
mp 14440 14554 1860
mp 14413 14555 1860
subst 14428 117 1 14556 1860
intro 14557
* 6 1323
s 14559
= 174 14560
imp 14561 89
all 14562
imp 14563 89
* 1 14560
+ 14565 17
= 1777 14566
imp 14567 89
all 14568
imp 14569 89
imp 14570 89
imp 14564 14571
imp 14572 89
refl 454
law 14574
subst 10257 454 5 14398 14575
subst 14573 5 454 14576 1860
mp 14413 14558 14577
subst 14397 454 5 14398 14578
mp 13787 1860 14579
intro 14580
mp 14311 14382 14581
intro 14582
dne 14583
intro 14584
intro 14585
gen 14586
gen 14587
mp 14080 14309 14588
intro 14589
intro 14590
mp 14102 1860 1860
intro 14592
intro 14593
mp 14104 1860 14594
intro 14595
dne 14596
mp 14102 14591 14597
intro 14598
mp 14098 1860 1860
intro 14600
intro 14601
mp 14104 1860 14602
intro 14603
dne 14604
mp 14098 14599 14605
intro 14606
mp 14105 14607 1860
mp 14308 1860 14608
intro 14609
gen 14610
mp 14107 14301 14611
intro 14612
dne 14613
mp 14083 1860 14614
intro 14615
gen 14616
mp 14059 14076 14617
intro 14618
dne 14619
mp 14057 1860 14620
intro 14621
gen 14622
mp 14004 14046 14623
intro 14624
dne 14625
intro 14626
= 25 173
imp 14628 89
all 14629
imp 14630 89
imp 191 113
imp 14631 14632
spec 129 198 9406
spec 14633 17 14634
mp 107 14635 9482
mp 509 14636 1860
mp 369 14627 14637
intro 14638
intro 14639
gen 14640
mp 14028 14045 14641
mp 14007 14015 14642
intro 14643
intro 14644
intro 14645
gen 14646
gen 14647
gen 14648
gen 14649
mp 749 13998 14650
intro 14651
+ 556 5
= 14653 454
imp 14654 89
all 14655
imp 14656 89
imp 14657 89
imp 701 14658
imp 14659 89
+ 556 17
= 14661 454
imp 14662 89
all 14663
imp 14664 89
imp 14665 89
imp 546 14666
imp 14667 89
= 750 14085
imp 14669 89
all 14670
imp 14671 89
* 14085 1
+ 14673 117
= 14674 256
imp 14675 89
all 14676
imp 14677 89
imp 14678 89
imp 14672 14679
imp 14680 89
= 7 14085
imp 14682 89
all 14683
imp 14684 89
+ 14673 5
= 14686 256
imp 14687 89
all 14688
imp 14689 89
imp 14690 89
imp 14685 14691
imp 14692 89
imp 14693 7086
imp 14681 14694
* 14116 1
+ 14696 17
= 14697 604
imp 14698 89
all 14699
imp 14700 89
imp 14701 89
imp 14120 14702
imp 14703 89
= 7 14116
imp 14705 89
all 14706
imp 14707 89
+ 14696 5
= 14709 604
imp 14710 89
all 14711
imp 14712 89
imp 14713 89
imp 14708 14714
imp 14715 89
imp 14716 109
imp 14704 14717
all 14718
= 672 775
imp 14720 89
all 14721
imp 14722 89
imp 14723 89
imp 671 14724
imp 14725 89
= 394 775
imp 14727 89
all 14728
imp 14729 89
imp 14730 89
imp 392 14731
imp 14732 89
imp 14733 109
imp 14726 14734
all 14735
all 14736
spec 691 132 1860
spec 14737 241 14738
spec 14719 5 14739
spec 14695 1 14740
+ 14090 5
= 256 14742
imp 14743 89
all 14744
imp 14745 89
imp 14746 89
imp 14685 14747
imp 14748 89
imp 14749 14693
* 599 1
+ 14751 5
= 14752 604
imp 14753 89
all 14754
imp 14755 89
imp 14756 89
imp 603 14757
imp 14758 89
imp 613 14759
all 14760
= 775 248
imp 14762 89
all 14763
imp 14764 89
imp 14765 89
imp 246 14766
imp 14767 89
= 408 775
imp 14769 89
all 14770
imp 14771 89
imp 14772 89
imp 246 14773
imp 14774 89
imp 14768 14775
all 14776
all 14777
spec 696 132 1860
spec 14778 117 14779
spec 14761 17 14780
spec 14750 5 14781
mp 555 14782 1860
mp 14668 14741 14783
spec 14750 1 14781
mp 709 14785 1860
mp 14660 14784 14786
intro 14787
intro 14788
gen 14789
gen 14790
gen 14791
gen 14792
gen 14793
mp 716 14652 14794
intro 14795
mp 246 1860 1860
intro 14797
intro 14798
mp 254 1860 14799
intro 14800
dne 14801
mp 246 1860 14802
mp 252 1860 1860
intro 14804
intro 14805
mp 254 1860 14806
intro 14807
dne 14808
spec 14663 1 1860
* 514 5
+ 14811 17
= 14812 1
refl 132
law 14814
subst 12506 132 248 1860 14815
= 14812 42
= 556 547
spec 66 242 1860
spec 14818 1 14819
refl 408
law 14821
subst 14817 407 247 14820 14822
subst 14813 248 132 14816 14823
mp 409 14810 14824
intro 14825
mp 14665 1860 14826
intro 14827
gen 14828
mp 251 14809 14829
intro 14830
dne 14831
mp 412 14803 14832
intro 14833
intro 14834
gen 14835
gen 14836
gen 14837
gen 14838
mp 697 14796 14839
intro 14840
imp 658 89
all 14842
+ 653 17
= 654 14844
= 2005 2048
= 132 117
imp 14846 14847
= 1979 13
= 454 5
imp 14849 14850
all 14851
spec 46 117 1860
spec 14852 17 14853
spec 14848 653 14854
+ 11794 132
= 14856 1
= 256 1
* 648 1
+ 14859 117
+ 11794 117
= 14860 14861
imp 369 7086
imp 126 14863
spec 219 5 1860
spec 14864 1 14865
= 750 648
imp 14867 89
all 14868
imp 14869 89
= 647 874
imp 14871 89
all 14872
imp 14873 89
+ 1022 117
= 14875 256
+ 14859 132
= 14877 256
imp 14878 209
imp 14876 14879
imp 14874 14880
= 4553 1245
imp 14882 89
all 14883
imp 14884 89
+ 1391 132
= 14886 604
* 874 1
+ 14888 454
= 14889 604
imp 14890 209
imp 14887 14891
imp 14885 14892
all 14893
= 3513 2224
imp 14895 89
all 14896
imp 14897 89
+ 4554 454
= 14899 775
* 1245 1
+ 14901 17
= 14902 775
imp 14903 209
imp 14900 14904
imp 14898 14905
all 14906
all 14907
= 647 1799
imp 14909 89
all 14910
imp 14911 89
+ 4588 117
= 14913 808
* 2224 1
+ 14915 17
= 14916 808
imp 14917 209
imp 14914 14918
imp 14912 14919
all 14920
all 14921
all 14922
= 654 1323
= 657 1323
imp 14925 209
imp 14924 14926
imp 652 14927
all 14928
all 14929
all 14930
all 14931
spec 666 454 1860
spec 14932 132 14933
spec 14923 17 14934
spec 14908 117 14935
spec 14894 1 14936
spec 14881 5 14937
mp 14870 14938 1860
mp 658 14939 1860
mp 655 14940 1860
mp 113 14866 14941
= 4553 874
imp 14943 89
all 14944
imp 14945 89
= 14856 256
= 14860 256
imp 14948 369
imp 14947 14949
imp 14946 14950
= 3513 1245
imp 14952 89
all 14953
imp 14954 89
+ 1391 454
= 14956 604
+ 14888 132
= 14958 604
imp 14959 209
imp 14957 14960
imp 14955 14961
all 14962
= 2532 2224
imp 14964 89
all 14965
imp 14966 89
+ 4554 256
= 14968 775
imp 14969 14904
imp 14967 14970
all 14971
all 14972
spec 14923 117 14934
spec 14973 17 14974
spec 14963 5 14975
spec 14951 1 14976
mp 652 14977 1860
mp 655 14978 1860
mp 658 14979 1860
mp 209 14942 14980
subst 958 5 1 14981 5361
subst 1283 1 5 14982 7006
refl 14844
law 14984
subst 14862 5 1 14983 14985
= 1 14875
refl 657
law 14988
subst 14987 657 454 1860 14989
subst 14858 657 14844 14986 14990
subst 14857 454 14844 14991 1860
mp 14845 14855 14992
mp 11655 1860 14993
intro 14994
gen 14995
mp 14843 1860 14996
intro 14997
dne 14998
mp 37 1860 14999
intro 15000
gen 15001
mp 675 1860 15002
intro 15003
dne 15004
intro 15005
mp 683 1860 1860
intro 15007
intro 15008
mp 685 1860 15009
intro 15010
dne 15011
mp 683 15006 15012
intro 15013
mp 392 1860 1860
intro 15015
intro 15016
mp 685 1860 15017
intro 15018
dne 15019
mp 392 15014 15020
intro 15021
mp 686 15022 1860
intro 15023
mp 676 1860 1860
intro 15025
intro 15026
mp 678 1860 15027
intro 15028
dne 15029
mp 676 15024 15030
intro 15031
mp 671 1860 1860
intro 15033
intro 15034
mp 678 1860 15035
intro 15036
dne 15037
mp 671 15032 15038
intro 15039
mp 679 15040 1860
intro 15041
intro 15042
gen 15043
gen 15044
gen 15045
gen 15046
mp 692 14841 15047
intro 15048
s 14856
+ 15050 1
= 15051 14856
imp 15052 89
all 15053
imp 15054 89
spec 186 654 1860
+ 14875 1
= 15057 14856
imp 15058 89
all 15059
imp 15060 89
= 15051 14875
imp 15062 89
all 15063
imp 15064 89
+ 12210 454
s 15066
+ 15067 1
* 874 17
+ 15069 132
= 15068 15070
imp 15071 89
all 15072
imp 15073 89
+ 15070 1
= 15075 5
imp 15076 89
all 15077
imp 15078 89
= 15068 5
imp 15080 89
all 15081
imp 15082 89
imp 15079 15083
imp 15074 15084
* 1245 132
+ 15086 256
s 15087
+ 15088 1
= 15089 17
imp 15090 89
all 15091
imp 15092 89
= 15089 5
imp 15094 89
all 15095
imp 15096 89
imp 113 15097
imp 15093 15098
all 15099
s 654
spec 130 15101 1860
spec 15100 657 15102
spec 15085 654 15103
+ 11794 648
+ 15105 1
= 15106 14875
imp 15107 89
all 15108
imp 15109 89
= 15051 15105
imp 15111 89
all 15112
imp 15113 89
+ 12210 874
= 15068 15115
imp 15116 89
all 15117
imp 15118 89
+ 15115 1
= 15120 5
imp 15121 89
all 15122
imp 15123 89
imp 15124 15083
imp 15119 15125
+ 653 646
spec 15100 15127 15102
spec 15126 657 15128
+ 11794 646
+ 15130 1
= 15131 15105
imp 15132 89
all 15133
imp 15134 89
= 15051 15130
imp 15136 89
all 15137
imp 15138 89
+ 12210 648
= 15068 15140
imp 15141 89
all 15142
imp 15143 89
+ 15140 1
= 15145 5
imp 15146 89
all 15147
imp 15148 89
imp 15149 15083
imp 15144 15150
+ 653 388
spec 15100 15152 15102
spec 15151 15127 15153
= 15101 15152
= 15050 1
imp 15156 15083
spec 115 15101 1860
spec 15157 15152 15158
= 1 15130
addS 653 117
law 15161
refl 15152
law 15163
subst 15160 15152 15101 15162 15164
mp 15155 15159 15165
mp 15139 15154 15166
+ 11794 1
= 15168 11794
imp 15169 89
all 15170
imp 15171 89
+ 12210 1
= 15173 12210
imp 15174 89
all 15175
imp 15176 89
+ 12210 5
= 15145 15178
imp 15179 89
all 15180
imp 15181 89
imp 6353 15182
imp 15177 15183
+ 15086 1
= 15185 15086
imp 15186 89
all 15187
imp 15188 89
+ 15086 17
+ 15190 1
+ 15086 5
= 15191 15192
imp 15193 89
all 15194
imp 15195 89
imp 113 15196
imp 15189 15197
all 15198
+ 10982 1
= 15200 117
imp 15201 89
all 15202
imp 15203 89
+ 10982 17
+ 15205 1
= 15206 140
imp 15207 89
all 15208
imp 15209 89
imp 113 15210
imp 15204 15211
all 15212
all 15213
spec 149 653 1860
spec 15214 653 15215
spec 15199 388 15216
spec 15184 646 15217
spec 97 653 1860
mp 15172 15218 15219
mp 652 15220 1860
mp 15135 15167 15221
mp 15114 15129 15222
+ 1022 1
= 15224 14875
imp 15225 89
all 15226
imp 15227 89
= 15106 1022
imp 15229 89
all 15230
imp 15231 89
= 15120 15069
imp 15233 89
all 15234
imp 15235 89
+ 15069 1
= 15237 5
imp 15238 89
all 15239
imp 15240 89
imp 15241 15124
imp 15236 15242
+ 15086 1245
+ 15244 1
= 15245 17
imp 15246 89
all 15247
imp 15248 89
= 15245 5
imp 15250 89
all 15251
imp 15252 89
imp 113 15253
imp 15249 15254
all 15255
spec 130 15127 1860
spec 15256 656 15257
spec 15243 657 15258
* 648 173
+ 15260 1
= 15261 1022
imp 15262 89
all 15263
imp 15264 89
= 15106 15260
imp 15266 89
all 15267
imp 15268 89
* 874 388
= 15120 15270
imp 15271 89
all 15272
imp 15273 89
+ 15270 1
= 15275 5
imp 15276 89
all 15277
imp 15278 89
imp 15279 15124
imp 15274 15280
* 646 6
spec 15256 15282 15257
spec 15281 656 15283
= 15127 15282
= 15105 1
imp 15286 15124
spec 115 15127 1860
spec 15287 15282 15288
= 1 15260
mulS 646 5
law 15291
refl 15282
law 15293
subst 15290 15282 15127 15292 15294
mp 15285 15289 15295
mp 15269 15284 15296
= 15275 1391
imp 15298 89
all 15299
imp 15300 89
imp 9498 15301
imp 12209 15302
= 2532 1245
imp 15304 89
all 15305
imp 15306 89
* 1245 17
+ 15308 1
= 15309 4554
imp 15310 89
all 15311
imp 15312 89
imp 113 15313
imp 15307 15314
all 15315
= 2225 117
imp 15317 89
all 15318
imp 15319 89
* 2224 17
+ 15321 1
= 15322 153
imp 15323 89
all 15324
imp 15325 89
imp 113 15326
imp 15320 15327
all 15328
all 15329
spec 162 646 1860
spec 15330 646 15331
spec 15316 6 15332
spec 15303 1 15333
mp 12205 15334 12248
mp 191 15335 1860
mp 15265 15297 15336
mp 15232 15259 15337
= 657 657
spec 15226 17 1860
mp 15339 15340 14989
intro 15341
mp 15228 15338 15342
mp 15110 15223 15343
mp 15065 15104 15344
= 657 654
= 14875 1
imp 15347 15079
spec 115 657 1860
spec 15348 654 15349
= 1 14856
refl 654
law 15352
subst 15351 654 454 1860 15353
subst 15347 454 654 15354 1860
mp 15346 15350 15355
mp 15061 15345 15356
mp 15055 15056 15357
intro 15358
imp 209 89
spec 644 1 1860
spec 643 5 15361
mp 15360 15362 1860
mp 191 15359 15363
intro 15364
dne 15365
intro 15366
intro 15367
intro 15368
gen 15369
gen 15370
gen 15371
gen 15372
gen 15373
gen 15374
mp 667 15049 15375
intro 15376
imp 1283 89
spec 215 1 1860
spec 214 5 15379
mp 209 15380 6164
subst 1283 1 5 1860 7006
mp 109 9004 15382
mp 113 1860 15383
intro 15384
mp 15378 15381 15385
intro 15386
gen 15387
gen 15388
mp 645 15377 15389
intro 15390
+ 5 247
= 15392 132
spec 14239 247 1860
* 5 514
+ 17 15395
= 15396 1
spec 4415 247 4416
subst 15397 248 132 14816 15398
mp 15393 15394 15399
intro 15400
mp 14241 1860 15401
intro 15402
gen 15403
mp 251 14809 15404
intro 15405
dne 15406
intro 15407
gen 15408
gen 15409
gen 15410
gen 15411
mp 642 15391 15412
intro 15413
= 7 132
imp 15415 89
all 15416
imp 15417 89
* 6 454
s 15419
* 15420 1
* 14085 17
s 15422
= 15421 15423
imp 15424 89
all 15425
imp 15426 89
imp 15418 15427
all 15428
imp 15429 89
all 15430
imp 209 458
imp 334 15432
all 15433
* 6 256
s 15435
* 15436 1
* 10491 17
s 15438
= 15437 15439
imp 15440 89
all 15441
imp 15442 89
imp 509 15443
all 15444
imp 15445 89
all 15446
imp 15447 89
imp 15434 15448
imp 449 15449
spec 528 17 1860
spec 15450 5 15451
mp 579 15452 1860
mp 586 15453 1860
+ 14090 117
= 5 15455
imp 15456 89
all 15457
imp 15458 89
imp 15459 89
imp 14672 15460
imp 15461 89
imp 784 13787
imp 768 15463
all 15464
all 15465
imp 15466 89
imp 15462 15467
imp 15468 89
imp 15469 89
all 15470
imp 15471 89
s 14811
* 513 454
+ 15474 17
* 15473 15475
+ 454 15476
= 15477 548
imp 15478 89
all 15479
imp 15480 89
imp 15481 89
imp 546 15482
imp 15483 89
* 14116 117
s 15485
* 14115 604
+ 15487 132
* 15486 15488
+ 604 15489
= 15490 606
imp 15491 89
all 15492
imp 15493 89
imp 15494 89
imp 603 15495
imp 15496 89
imp 613 15497
imp 597 15498
all 15499
all 15500
imp 15501 89
imp 15484 15502
imp 15503 89
s 407
* 241 132
+ 15506 5
* 15505 15507
+ 132 15508
spec 15470 15509 1860
= 25 513
imp 15511 89
all 15512
imp 15513 89
imp 126 10766
spec 180 5 1860
spec 15515 241 15516
= 133 513
imp 15518 89
all 15519
imp 15520 89
= 25 132
imp 15522 89
all 15523
imp 15524 89
= 118 454
imp 15526 89
all 15527
imp 15528 89
imp 6023 126
imp 15529 15530
imp 113 720
imp 9142 15532
all 15533
spec 130 5 1860
spec 15534 117 15535
spec 15531 241 15536
mp 15525 15537 1860
+ 10360 1
= 15539 513
imp 15540 89
all 15541
imp 15542 89
= 133 10360
imp 15544 89
all 15545
imp 15546 89
* 51 454
= 1863 15548
imp 15549 89
all 15550
imp 15551 89
+ 15548 1
= 15553 5
imp 15554 89
all 15555
imp 15556 89
imp 15557 6023
imp 15552 15558
spec 9477 10337 9478
spec 15559 241 15560
= 117 10337
spec 6044 10337 6045
= 1 10360
spec 56 117 1860
refl 10337
law 15566
subst 15564 10337 117 15565 15567
mp 15562 15563 15568
mp 15547 15561 15569
= 221 388
imp 15571 89
all 15572
imp 15573 89
= 221 646
imp 15575 89
all 15576
imp 15577 89
= 15553 653
imp 15579 89
all 15580
imp 15581 89
imp 6023 15582
imp 15578 15583
= 221 648
imp 15585 89
all 15586
imp 15587 89
+ 10375 1
= 15589 1022
imp 15590 89
all 15591
imp 15592 89
imp 113 15593
imp 15588 15594
all 15595
= 15589 153
imp 15597 89
all 15598
imp 15599 89
imp 113 15600
imp 579 15601
all 15602
all 15603
spec 162 51 1860
spec 15604 173 15605
spec 15596 117 15606
spec 15584 117 15607
spec 325 17 1860
mp 15574 15608 15609
mp 9417 15610 9441
mp 15543 15570 15611
mp 15521 15538 15612
mp 15514 15517 15613
mp 546 1860 15614
* 1 15507
+ 15616 132
* 15617 242
+ 15618 5
= 15509 15619
spec 15479 15617 1860
s 556
* 15622 15475
+ 454 15623
* 1 15475
+ 15625 454
* 15626 514
+ 15627 17
= 15624 15628
s 14673
* 14084 256
+ 15631 5
* 15630 15632
+ 256 15633
* 1 15632
+ 15635 256
* 15636 14085
+ 15637 5
= 15634 15638
all 15639
s 14696
* 14115 17
+ 15642 5
* 15641 15643
+ 17 15644
* 1 15643
+ 15646 17
* 15647 14116
+ 15648 5
= 15645 15649
all 15650
all 15651
spec 541 241 1860
spec 15652 132 15653
spec 15640 5 15654
spec 15629 1 15655
mp 15620 15621 15656
intro 15657
mp 15481 15615 15658
intro 15659
mp 15484 1860 15660
= 14751 15489
imp 15662 89
all 15663
imp 15664 89
* 13324 1
= 15666 5
imp 15667 89
all 15668
imp 15669 89
= 2114 13361
imp 15671 89
all 15672
imp 15673 89
imp 15674 89
imp 13360 15675
imp 15676 89
imp 15670 15677
imp 13368 15678
+ 15631 117
* 15423 15680
= 174 13370
imp 15682 89
all 15683
imp 15684 89
+ 13375 17
= 808 15686
imp 15687 89
all 15688
imp 15689 89
imp 15690 89
imp 15685 15691
imp 15692 89
* 13370 1
= 15694 5
imp 15695 89
all 15696
imp 15697 89
= 2710 15686
imp 15699 89
all 15700
imp 15701 89
imp 15702 89
imp 15685 15703
imp 15704 89
imp 15698 15705
imp 15693 15706
all 15707
= 174 13890
imp 15709 89
all 15710
imp 15711 89
+ 13895 17
= 1323 15713
imp 15714 89
all 15715
imp 15716 89
imp 15717 89
imp 15712 15718
imp 15719 89
* 13890 1
= 15721 5
imp 15722 89
all 15723
imp 15724 89
= 3306 15713
imp 15726 89
all 15727
imp 15728 89
imp 15729 89
imp 15712 15730
imp 15731 89
imp 15725 15732
imp 15720 15733
all 15734
all 15735
= 1777 548
imp 15737 89
all 15738
imp 15739 89
imp 15740 89
imp 546 15741
imp 15742 89
+ 1777 5
= 15744 548
imp 15745 89
all 15746
imp 15747 89
imp 15748 89
imp 546 15749
imp 15750 89
imp 560 15751
imp 15743 15752
all 15753
all 15754
all 15755
spec 574 256 1860
spec 15756 454 15757
spec 15736 5 15758
spec 15708 1 15759
spec 15679 15681 15760
mp 613 15761 1860
= 14751 15486
imp 15763 89
all 15764
imp 15765 89
* 874 604
s 15767
* 15768 132
s 15769
= 15666 15770
imp 15771 89
all 15772
imp 15773 89
* 15770 5
= 15666 15775
imp 15776 89
all 15777
imp 15778 89
imp 15774 15779
= 15694 17
imp 15781 89
all 15782
imp 15783 89
= 15694 69
imp 15785 89
all 15786
imp 15787 89
imp 15784 15788
all 15789
spec 354 15420 1860
spec 15790 15423 15791
spec 15780 15680 15792
= 7 256
imp 15794 89
all 15795
imp 15796 89
* 6 604
s 15798
* 15799 1
= 15800 15770
imp 15801 89
all 15802
imp 15803 89
imp 15797 15804
spec 15805 5 1860
mp 597 15806 1860
mp 15766 15793 15807
mp 15665 15762 15808
intro 15809
intro 15810
gen 15811
gen 15812
mp 15501 15661 15813
intro 15814
mp 15504 15510 15815
intro 15816
mp 15472 1860 15817
intro 15818
gen 15819
mp 15431 15454 15820
intro 15821
dne 15822
intro 15823
intro 15824
intro 15825
gen 15826
gen 15827
gen 15828
gen 15829
mp 637 15414 15830
intro 15831
mp 546 1860 1860
intro 15833
intro 15834
mp 554 1860 15835
intro 15836
dne 15837
mp 546 1860 15838
mp 552 1860 1860
intro 15840
intro 15841
mp 554 1860 15842
intro 15843
dne 15844
= 2093 15455
imp 15846 89
all 15847
imp 15848 89
= 14673 17
imp 15850 89
all 15851
+ 14121 132
= 2134 15853
imp 15854 89
all 15855
imp 15856 89
* 8 14085
+ 15858 117
= 2093 15859
spec 15855 8 1860
* 18 14116
+ 15862 132
= 2048 15863
* 5 14085
+ 15865 117
= 1 604
refl 256
law 15868
subst 15867 256 15866 1860 15869
* 17 14116
+ 15871 132
+ 15872 1
= 15873 15863
* 14116 5
= 1 15875
refl 14673
law 15877
subst 15876 14673 17 1860 15878
subst 1053 17 14673 15879 5920
+ 15872 15875
= 15881 1
* 1 3797
* 5 3797
+ 4159 117
+ 15884 15885
+ 5 15886
+ 4179 15887
+ 15883 15888
+ 1 15889
= 1 15863
= 15863 1
+ 15884 4159
+ 5 15893
+ 4179 15894
+ 15883 15895
+ 1 15896
+ 15897 117
* 454 256
* 5 15899
* 5 256
* 17 15899
* 17 256
+ 15902 15903
+ 17 15904
+ 15901 15905
+ 15900 15906
+ 5 15907
+ 15908 132
= 15909 1
+ 15896 117
+ 1 15911
+ 15907 132
+ 5 15913
= 15914 8
= 15913 1
+ 15895 117
+ 15883 15917
+ 15906 132
+ 15900 15919
+ 15900 1
= 15920 15921
= 15919 1
+ 15894 117
+ 4179 15924
+ 15905 132
+ 15901 15926
+ 15901 1
= 15927 15928
= 15926 1
+ 15893 117
+ 5 15931
+ 15904 132
+ 17 15933
= 15934 25
+ 15904 1
+ 15903 1
+ 15902 15937
= 15936 15938
* 256 604
* 117 15940
+ 15941 5
+ 15942 1
+ 15941 8
= 15943 15944
all 15945
spec 23 15884 1860
spec 15946 4159 15947
spec 15939 117 15948
refl 15932
law 15950
subst 15935 15931 15886 15949 15951
+ 15905 1
+ 17 15936
= 15953 15954
spec 8353 15893 8354
spec 15955 117 15956
subst 15930 15932 15887 15952 15957
refl 15925
law 15959
subst 15929 15924 15887 15958 15960
+ 15906 1
+ 15901 15953
= 15962 15963
* 17 604
+ 15965 5
+ 15966 1
+ 15965 8
= 15967 15968
all 15969
spec 23 4179 1860
spec 15970 15894 15971
spec 15964 117 15972
subst 15923 15925 15888 15961 15973
refl 15918
law 15975
subst 15922 15917 15888 15974 15976
+ 15907 1
+ 15900 15962
= 15978 15979
* 17 15940
+ 15981 5
+ 15982 1
+ 15981 8
= 15983 15984
all 15985
spec 23 15883 1860
spec 15986 15895 15987
spec 15980 117 15988
subst 15916 15918 15889 15977 15989
refl 15912
law 15991
subst 15915 15911 15889 15990 15992
+ 15908 1
+ 5 15978
= 15994 15995
spec 22 15896 5704
spec 15996 117 15997
subst 15910 15912 15890 15993 15998
= 15863 2005
= 15862 1
+ 3797 454
+ 51 16002
* 13 16003
+ 15899 256
+ 51 16005
* 4318 16006
= 16007 1
+ 15883 4179
+ 1 16009
+ 16010 15894
+ 15900 15901
+ 5 16012
+ 16013 15905
= 16014 1
+ 16009 15894
+ 1 16016
+ 16012 15905
+ 5 16018
= 16019 8
+ 16012 1
+ 15900 15928
= 16021 16022
spec 15986 4179 15987
spec 16023 15894 16024
refl 16017
law 16026
subst 16020 16016 15896 16025 16027
+ 16013 1
+ 5 16021
= 16029 16030
spec 22 16009 5704
spec 16031 15894 16032
subst 16015 16017 15897 16028 16033
* 1 16003
* 5 16003
+ 16035 16036
* 5 16006
* 17 16006
+ 16038 16039
= 16040 1
+ 16010 16036
+ 16013 16039
= 16043 16029
= 16039 1
* 5 51
* 5 16002
+ 16046 16047
* 17 16005
+ 4345 16049
= 16050 1
+ 5 16047
+ 17 16049
= 16053 25
+ 15899 1
* 17 16055
+ 15902 70
= 16056 16057
* 117 8
+ 153 343
= 16059 16060
all 16061
spec 74 5 1860
spec 16062 3797 16063
spec 16058 454 16064
refl 16052
law 16066
subst 16054 16047 15893 16065 16067
+ 1 16049
= 16050 16069
spec 53 5 1860
refl 16048
law 16072
subst 16070 16046 5 16071 16073
subst 16051 16052 15894 16068 16074
= 4340 4346
spec 16062 51 16063
spec 16076 16002 16077
subst 16045 16048 15894 16075 16078
refl 16042
law 16080
subst 16044 16036 15894 16079 16081
+ 1 16039
= 16040 16083
= 16038 1
* 1 16002
+ 52 16086
* 5 16005
+ 16046 16088
= 16089 1
+ 1 16086
+ 5 16088
= 16092 8
* 5 16055
+ 15900 59
= 16094 16095
spec 74 1 1860
spec 73 3797 16097
spec 16096 454 16098
refl 16091
law 16100
subst 16093 16086 16009 16099 16101
+ 1 16088
= 16089 16103
spec 53 1 1860
refl 16087
law 16106
subst 16104 52 1 16105 16107
subst 16090 16091 16010 16102 16108
* 5 221
+ 16046 59
= 16110 16111
spec 73 51 16097
spec 16112 16002 16113
subst 16085 16087 16010 16109 16114
refl 16037
law 16116
subst 16084 16035 16010 16115 16117
subst 16041 16042 16011 16082 16118
* 4318 1
+ 59 70
= 16120 16121
spec 80 1 1860
spec 79 5 16123
spec 16122 16003 16124
subst 16008 16037 16011 16119 16125
subst 16008 16011 15897 16034 16126
* 13 14085
* 4318 14116
= 16129 16120
= 14116 1
+ 16002 51
+ 16005 51
= 16133 1
+ 3797 7622
+ 15899 221
+ 51 16055
= 16136 16137
+ 15940 8
+ 15940 1
+ 5 16140
= 16139 16141
all 16142
spec 34 3797 1860
spec 16143 51 16144
spec 16138 454 16145
+ 3797 5431
+ 15899 8340
= 16148 16055
refl 16147
law 16150
subst 16149 5431 7622 8346 16151
+ 16005 1
+ 15899 1944
= 16153 16154
+ 15940 5
+ 16156 1
= 16157 16139
all 16158
spec 23 3797 1860
spec 16159 454 16160
spec 16155 51 16161
subst 16134 16147 16135 16152 16162
subst 16134 16135 16003 16146 16163
s 16002
= 1 16133
+ 16002 0
s 16167
+ 16005 0
s 16169
= 16170 198
add0 16002
law 16172
refl 16168
law 16174
subst 16171 16167 16002 16173 16175
addS 16002 0
law 16177
subst 16134 16168 16165 16176 16178
refl 16132
law 16180
subst 16166 16132 16165 16179 16181
= 14116 198
= 14115 1
* 5422 454
* 7622 256
= 16186 1
+ 454 3797
spec 8344 3797 8345
+ 15548 3797
* 51 256
+ 16191 15899
+ 1 15899
= 16192 16193
spec 56 454 1860
refl 16190
law 16196
subst 16194 15548 454 16195 16197
* 7622 1
+ 55 2038
= 16199 16200
* 4168 1
+ 55 59
= 16202 16203
all 16204
spec 80 51 1860
spec 16205 132 16206
spec 16201 454 16207
subst 16187 16190 16188 16198 16208
subst 16187 16188 16002 16189 16209
* 1 256
= 14115 16211
refl 14084
law 16213
subst 16212 646 5422 7657 16214
subst 16184 16185 16002 16210 16215
refl 14085
law 16217
subst 16183 14084 16002 16216 16218
subst 16131 16165 16132 16182 16219
subst 16131 16132 16003 16164 16220
refl 16128
law 16222
subst 16130 14085 16003 16221 16223
= 15862 14121
spec 4415 1 4416
refl 15858
law 16227
subst 16225 8 13 16226 16228
subst 16001 16128 16004 16224 16229
subst 16001 16004 15897 16127 16230
refl 15859
law 16232
subst 16000 15858 15897 16231 16233
subst 15892 15898 15890 15999 16234
subst 15891 15859 15890 16235 16233
+ 15887 16010
+ 15903 132
+ 15902 16238
+ 17 16239
+ 16240 16013
= 16241 1
+ 4179 15886
+ 15883 16243
+ 1 16244
+ 5 16245
+ 15901 16239
+ 15900 16247
+ 5 16248
+ 17 16249
= 16250 1
+ 5 16244
+ 1 16252
+ 17 16248
+ 5 16254
= 16255 8
= 16254 1
+ 5 16243
+ 15883 16258
+ 17 16247
+ 15900 16260
= 16261 15921
+ 17 15928
+ 15901 25
= 16263 16264
spec 4334 4179 4335
spec 16265 15886 16266
refl 16259
law 16268
subst 16262 16258 15888 16267 16269
+ 17 15921
+ 15900 25
= 16271 16272
spec 4334 15883 4335
spec 16273 16243 16274
subst 16257 16259 15889 16270 16275
refl 16253
law 16277
subst 16256 16252 15889 16276 16278
spec 4334 1 4335
spec 32 16244 16280
subst 16251 16253 15890 16279 16281
+ 15886 16010
+ 5 16283
+ 16239 16013
+ 17 16285
= 16286 25
= 16285 1
+ 4179 15885
+ 15883 16289
+ 1 16290
+ 15884 16291
+ 15901 16238
+ 15900 16293
+ 5 16294
+ 15902 16295
= 16296 1
+ 15884 16290
+ 1 16298
+ 15902 16294
+ 5 16300
= 16301 8
= 16300 1
+ 15884 16289
+ 15883 16304
+ 15902 16293
+ 15900 16306
= 16307 15921
+ 15902 15928
+ 15902 1
+ 15901 16310
= 16309 16311
+ 15941 1
+ 5 16313
= 15944 16314
all 16315
spec 34 15884 1860
spec 16316 4179 16317
spec 16312 15885 16318
refl 16305
law 16320
subst 16308 16304 16243 16319 16321
+ 15902 15921
+ 15900 16310
= 16323 16324
spec 16316 15883 16317
spec 16325 16289 16326
subst 16303 16305 16244 16322 16327
refl 16299
law 16329
subst 16302 16298 16244 16328 16330
+ 15902 8
+ 5 16310
= 16332 16333
spec 16316 1 16317
spec 16334 16290 16335
subst 16297 16299 16245 16331 16336
+ 15885 16010
+ 15884 16338
+ 16238 16013
+ 15902 16340
= 16341 16310
= 16340 1
+ 4179 117
+ 15883 16344
+ 1 16345
+ 4159 16346
+ 15901 132
+ 15900 16348
+ 5 16349
+ 15903 16350
= 16351 1
+ 4159 16345
+ 1 16353
+ 15903 16349
+ 5 16355
= 16356 8
= 16355 1
+ 4159 16344
+ 15883 16359
+ 15903 16348
+ 15900 16361
= 16362 15921
+ 15903 15928
+ 15901 15937
= 16364 16365
* 117 604
+ 16367 8
+ 16367 1
+ 5 16369
= 16368 16370
all 16371
spec 34 4159 1860
spec 16372 4179 16373
spec 16366 117 16374
refl 16360
law 16376
subst 16363 16359 16289 16375 16377
+ 15903 15921
+ 15900 15937
= 16379 16380
spec 16372 15883 16373
spec 16381 16344 16382
subst 16358 16360 16290 16378 16383
refl 16354
law 16385
subst 16357 16353 16290 16384 16386
+ 15903 8
+ 5 15937
= 16388 16389
spec 16372 1 16373
spec 16390 16345 16391
subst 16352 16354 16291 16387 16392
+ 117 16010
+ 4159 16394
+ 132 16013
+ 15903 16396
= 16397 15937
= 16396 1
+ 117 16009
+ 1 16400
+ 132 16012
+ 5 16402
= 16403 8
= 16402 1
+ 117 4179
+ 15883 16406
+ 132 15901
+ 15900 16408
= 16409 15921
spec 2006 4179 2007
refl 16407
law 16412
subst 16410 16406 16344 16411 16413
+ 132 15921
+ 15900 133
= 16415 16416
spec 3820 15883 3821
spec 16417 4179 16418
subst 16405 16407 16345 16414 16419
refl 16401
law 16421
subst 16404 16400 16345 16420 16422
spec 3820 1 3821
spec 4406 16009 16424
subst 16399 16401 16346 16423 16425
refl 16395
law 16427
subst 16398 16394 16346 16426 16428
+ 16238 1
+ 15903 133
= 16430 16431
+ 16367 5
+ 16433 1
= 16434 16368
all 16435
spec 23 4159 1860
spec 16436 117 16437
spec 16432 16010 16438
subst 16343 16395 16347 16429 16439
subst 16343 16347 16291 16393 16440
refl 16339
law 16442
subst 16342 16338 16291 16441 16443
+ 16239 1
+ 15902 16430
= 16445 16446
spec 15946 15885 15947
spec 16447 16010 16448
subst 16288 16339 16292 16444 16449
subst 16288 16292 16245 16337 16450
refl 16284
law 16452
subst 16287 16283 16245 16451 16453
+ 16240 1
+ 17 16445
= 16455 16456
spec 8353 15886 8354
spec 16457 16010 16458
subst 16242 16284 16246 16454 16459
subst 16242 16246 15890 16282 16460
+ 15887 14673
+ 16240 15875
= 16463 16455
= 15875 1
* 16003 1
* 16006 5
= 16467 1
* 16002 1
+ 55 16469
* 16005 5
+ 222 16471
= 16472 1
+ 1 16469
+ 5 16471
= 16475 8
= 16471 1
* 3797 1
+ 16478 2038
* 15899 5
+ 16480 4197
= 16481 1
+ 15883 2038
+ 15900 4197
= 16484 15921
= 4198 16211
spec 66 454 1860
spec 16486 1 16487
refl 16483
law 16489
subst 16485 2038 4179 16488 16490
= 16481 6185
= 16480 1
* 132 4179
* 454 15901
= 16495 1
* 2019 454
* 4159 1
* 5 2038
= 16498 16499
spec 86 1 1860
spec 85 132 16501
spec 16500 454 16502
* 2018 454
* 2037 256
= 16505 16211
refl 16504
law 16507
subst 16506 2018 2019 4182 16508
= 1 16505
* 2037 1
* 454 59
= 16511 16512
* 4197 1
* 256 59
= 16514 16515
all 16516
spec 86 132 1860
spec 16517 1 16518
spec 16513 454 16519
subst 16510 16504 16494 16520 16508
subst 16496 16504 16497 16509 16521
subst 16496 16497 15883 16503 16522
* 132 2038
* 454 4197
= 16525 2038
refl 16524
law 16527
subst 16526 2038 4179 16488 16528
* 15899 1
* 454 4198
= 16530 16531
spec 16517 454 16518
spec 16532 1 16533
subst 16493 16524 16494 16529 16534
subst 16493 16494 15883 16523 16535
refl 16479
law 16537
subst 16492 16478 15883 16536 16538
subst 16482 16483 16009 16491 16539
* 16005 1
+ 16530 4198
= 16541 16542
* 16156 1
* 15940 1
+ 16545 59
= 16544 16546
all 16547
spec 80 3797 1860
spec 16548 454 16549
spec 16543 1 16550
subst 16477 16479 16009 16540 16551
refl 16474
law 16553
subst 16476 16469 16009 16552 16554
+ 1 16471
= 16472 16556
spec 56 1 1860
refl 16470
law 16559
subst 16557 55 1 16558 16560
subst 16473 16474 16010 16555 16561
* 16006 1
+ 55 16541
= 16563 16564
spec 16205 16002 16206
spec 16565 1 16566
subst 16468 16470 16010 16562 16567
= 15875 64
subst 16569 14085 16003 16221 15878
subst 16465 16466 16010 16568 16570
refl 16462
law 16572
subst 16464 14673 16010 16571 16573
+ 1 15875
= 15881 16575
= 15872 1
= 15872 2005
= 15871 1
= 15871 70
refl 15865
law 16581
subst 16580 14085 16003 16221 16582
subst 16579 16036 15894 16079 16583
refl 15866
law 16585
subst 16578 15865 15894 16584 16586
subst 16577 15924 15887 15958 16587
+ 15866 14673
refl 16589
law 16590
subst 16576 15866 15887 16588 16591
subst 15882 16462 16237 16574 16592
subst 15882 16237 15890 16461 16593
subst 15882 15890 15859 16236 16594
subst 15874 14673 17 15880 16595
subst 15864 15866 256 15870 16596
mp 15860 15861 16597
intro 16598
mp 15857 1860 16599
intro 16600
gen 16601
mp 15852 1860 16602
intro 16603
dne 16604
mp 15849 1860 16605
intro 16606
gen 16607
mp 551 15845 16608
intro 16609
dne 16610
mp 565 15839 16611
intro 16612
intro 16613
intro 16614
gen 16615
gen 16616
gen 16617
gen 16618
gen 16619
mp 575 15832 16620
intro 16621
+ 2012 17
* 751 16623
+ 117 16624
= 16625 1
* 1 4326
* 1 1962
* 117 117
* 17 16629
* 1 16630
+ 17 1962
+ 5 16632
+ 16631 16633
+ 16628 16634
+ 16627 16635
+ 64 16636
* 5 16623
+ 16638 117
* 16639 646
+ 16640 17
= 1 16641
= 16641 1
+ 16631 16632
+ 16628 16644
+ 16627 16645
+ 64 16646
+ 16647 5
* 17 132
* 5 16649
* 5 1969
* 132 132
* 117 16652
* 5 16653
+ 117 1969
+ 16654 16655
+ 16651 16656
+ 16650 16657
+ 6379 16658
+ 16659 17
= 16660 1
+ 16646 5
+ 64 16662
+ 16658 17
+ 6379 16664
= 16665 6388
= 16664 1
+ 16645 5
+ 16627 16668
+ 16657 17
+ 16650 16670
+ 16650 1
= 16671 16672
= 16670 1
+ 16644 5
+ 16628 16675
+ 16656 17
+ 16651 16677
+ 16651 1
= 16678 16679
= 16677 1
+ 16632 5
+ 16631 16682
+ 16655 17
+ 16654 16684
+ 16654 1
= 16685 16686
= 16684 1
+ 5 1962
+ 17 16689
+ 117 25
+ 17 118
= 16691 16692
spec 4407 5 4408
spec 16693 1962 16694
+ 1962 5
+ 17 16696
+ 1969 17
+ 117 16698
= 16699 118
+ 1 1969
= 1977 16701
spec 15 1962 1860
spec 16702 5 16703
refl 16697
law 16705
subst 16700 16696 16689 16704 16706
+ 16655 1
+ 117 1977
= 16708 16709
spec 5443 1962 5444
spec 16710 5 16711
subst 16688 16697 16690 16707 16712
subst 16688 16690 16633 16695 16713
refl 16683
law 16715
subst 16687 16682 16633 16714 16716
+ 16656 1
+ 16654 16708
= 16718 16719
* 454 454
* 132 16721
* 17 16722
+ 16723 5
+ 16724 1
+ 16723 8
= 16725 16726
all 16727
spec 23 16631 1860
spec 16728 16632 16729
spec 16720 5 16730
subst 16681 16683 16634 16717 16731
refl 16676
law 16733
subst 16680 16675 16634 16732 16734
+ 16657 1
+ 16651 16718
= 16736 16737
* 17 3797
+ 16739 5
+ 16740 1
+ 16739 8
= 16741 16742
all 16743
spec 23 16628 1860
spec 16744 16644 16745
spec 16738 5 16746
subst 16674 16676 16635 16735 16747
refl 16669
law 16749
subst 16673 16668 16635 16748 16750
+ 16658 1
+ 16650 16736
= 16752 16753
* 117 454
* 17 16755
+ 16756 5
+ 16757 1
+ 16756 8
= 16758 16759
all 16760
spec 23 16627 1860
spec 16761 16645 16762
spec 16754 5 16763
subst 16667 16669 16636 16751 16764
refl 16663
law 16766
subst 16666 16662 16636 16765 16767
+ 16659 1
+ 6379 16752
= 16769 16770
+ 16696 1
+ 1962 8
= 16772 16773
all 16774
spec 23 64 1860
spec 16775 16646 16776
spec 16771 5 16777
subst 16661 16663 16637 16768 16778
= 16641 42
= 16640 1
+ 16628 17
+ 64 16782
* 16783 2001
+ 16651 117
+ 6379 16785
* 16786 5422
= 16787 1
+ 64 16627
+ 16789 16645
+ 6379 16650
+ 16791 1
+ 6379 16672
= 16792 16793
spec 16775 16627 16776
spec 16794 16645 16795
* 64 2001
* 16782 2001
+ 16797 16798
* 6379 5422
* 16785 5422
+ 16800 16801
= 16802 1
+ 16789 16798
+ 16791 16801
= 16805 16792
= 16801 1
+ 16628 16631
+ 16808 16632
+ 16651 16654
+ 16810 1
+ 16651 16686
= 16811 16812
spec 16744 16631 16745
spec 16813 16632 16814
* 16628 2001
* 17 2001
+ 16816 16817
* 16651 5422
* 117 5422
+ 16819 16820
= 16821 1
+ 16808 16817
+ 16810 16820
= 16824 16811
= 16820 1
+ 4345 1962
+ 2009 1969
= 16828 16701
refl 16827
law 16830
subst 16829 4345 17 4361 16831
spec 4368 117 4375
subst 16826 16827 16632 16832 16833
refl 16823
law 16835
subst 16825 16817 16632 16834 16836
+ 1 16820
= 16821 16838
= 16819 1
* 16628 51
* 16628 117
+ 16841 16842
* 16651 51
* 16651 132
+ 16844 16845
= 16846 1
+ 16628 16842
+ 16651 16845
= 16849 16679
= 16845 1
* 1962 117
* 1 16852
* 1969 132
* 5 16854
= 16855 59
* 1969 1
* 117 2018
= 16857 16858
* 4370 1
* 132 59
= 16860 16861
all 16862
spec 86 17 1860
spec 16863 117 16864
spec 16859 117 16865
refl 16853
law 16867
subst 16856 16852 16630 16866 16868
* 16651 1
* 5 16857
= 16870 16871
spec 85 1962 16501
spec 16872 117 16873
subst 16851 16853 16631 16869 16874
refl 16848
law 16876
subst 16850 16842 16631 16875 16877
+ 1 16845
= 16846 16879
spec 53 16628 1860
refl 16843
law 16882
subst 16880 16841 16628 16881 16883
subst 16847 16848 16808 16878 16884
* 16651 221
+ 16844 16870
= 16886 16887
* 16739 8
* 16739 5
* 16739 1
+ 16890 16891
= 16889 16892
all 16893
spec 74 16628 1860
spec 16894 51 16895
spec 16888 117 16896
subst 16840 16843 16808 16885 16897
refl 16818
law 16899
subst 16839 16816 16808 16898 16900
subst 16822 16823 16809 16837 16901
* 16785 1
+ 16870 343
= 16903 16904
* 16740 1
+ 16891 59
= 16906 16907
all 16908
spec 80 16628 1860
spec 16909 17 16910
spec 16905 2001 16911
subst 16807 16818 16809 16902 16912
subst 16807 16809 16645 16815 16913
refl 16804
law 16915
subst 16806 16798 16645 16914 16916
+ 1 16801
= 16802 16918
= 16800 1
* 64 51
* 64 117
+ 16921 16922
* 6379 51
* 6379 132
+ 16924 16925
= 16926 1
+ 64 16922
+ 6379 16925
= 16929 6388
* 6379 1
* 5 70
= 16931 16932
spec 85 5 16501
spec 16933 117 16934
refl 16928
law 16936
subst 16930 16922 16627 16935 16937
+ 1 16925
= 16926 16939
spec 53 64 1860
refl 16923
law 16942
subst 16940 16921 64 16941 16943
subst 16927 16928 16789 16938 16944
* 6379 221
+ 16924 16931
= 16946 16947
* 1962 8
* 1962 5
* 1962 1
+ 16950 16951
= 16949 16952
all 16953
spec 74 64 1860
spec 16954 51 16955
spec 16948 117 16956
subst 16920 16923 16789 16945 16957
refl 16799
law 16959
subst 16919 16797 16789 16958 16960
subst 16803 16804 16790 16917 16961
* 16786 1
+ 16931 16903
= 16963 16964
* 16696 1
+ 16951 59
= 16966 16967
all 16968
spec 80 64 1860
spec 16969 16782 16970
spec 16965 2001 16971
subst 16788 16799 16790 16962 16972
subst 16788 16790 16647 16796 16973
* 16783 388
* 16786 646
= 16976 16963
= 1 5429
= 5429 1
= 7646 198
add0 117
law 16981
refl 2070
law 16983
subst 16980 2069 117 16982 16984
addS 117 0
law 16986
subst 16979 2070 388 16985 16987
refl 1945
law 16989
subst 16978 1945 388 16988 16990
subst 6373 1945 2001 5698 16991
refl 16975
law 16993
subst 16977 388 2001 16992 16994
* 1 646
= 16640 16996
= 16639 1
+ 64 16628
+ 16999 17
+ 6379 16651
+ 17001 1
+ 6379 16679
= 17002 17003
spec 16775 16628 16776
spec 17004 17 17005
= 16639 2048
= 16638 1
* 1 16689
* 5 25
+ 6379 59
= 17010 17011
spec 73 5 16097
spec 17012 1962 17013
= 16638 59
= 16623 1
= 16623 42
refl 531
law 17018
subst 17017 438 1962 2022 17019
subst 17016 16696 16689 16704 17020
refl 534
law 17022
subst 17015 531 16689 17021 17023
subst 17008 17009 16999 17014 17024
refl 535
law 17026
subst 17007 534 16999 17025 17027
subst 16998 17000 16783 17006 17028
refl 536
law 17030
subst 16997 535 16783 17029 17031
subst 16781 16975 16784 16995 17032
subst 16781 16784 16647 16974 17033
refl 537
law 17035
subst 16780 536 16647 17034 17036
subst 16643 16648 16637 16779 17037
subst 16642 537 16637 17038 17036
+ 16631 16689
+ 16628 17040
+ 16627 17041
+ 64 17042
+ 17 17043
+ 17 1969
+ 16654 17045
+ 16651 17046
+ 16650 17047
+ 6379 17048
+ 117 17049
= 17050 1
+ 17 17042
+ 64 17052
+ 117 17048
+ 6379 17054
= 17055 6388
= 17054 1
+ 17 17041
+ 16627 17058
+ 117 17047
+ 16650 17060
= 17061 16672
= 17060 1
+ 17 17040
+ 16628 17064
+ 117 17046
+ 16651 17066
= 17067 16679
= 17066 1
+ 16631 16690
+ 117 17045
+ 16654 17071
= 17072 16686
refl 17070
law 17074
subst 17073 16690 16633 16695 17075
+ 117 16686
+ 16654 118
= 17077 17078
spec 4407 16631 4408
spec 17079 16689 17080
subst 17069 17070 16634 17076 17081
refl 17065
law 17083
subst 17068 17064 16634 17082 17084
+ 117 16679
+ 16651 118
= 17086 17087
spec 4407 16628 4408
spec 17088 17040 17089
subst 17063 17065 16635 17085 17090
refl 17059
law 17092
subst 17062 17058 16635 17091 17093
+ 117 16672
+ 16650 118
= 17095 17096
spec 4407 16627 4408
spec 17097 17041 17098
subst 17057 17059 16636 17094 17099
refl 17053
law 17101
subst 17056 17052 16636 17100 17102
+ 117 6388
+ 6379 118
= 17104 17105
spec 4407 64 4408
spec 17106 17042 17107
subst 17051 17053 16637 17103 17108
= 16625 118
= 16624 1
+ 1 4352
+ 51 17112
* 17113 16689
* 5 132
+ 5 17115
+ 51 17116
* 17117 17045
= 17118 1
+ 16627 16808
+ 64 17120
+ 16689 17121
+ 16650 16810
+ 6379 17123
+ 17045 17124
= 17125 1
+ 16631 1962
+ 16628 17127
+ 16627 17128
+ 64 17129
+ 5 17130
+ 16654 1969
+ 16651 17132
+ 16650 17133
+ 6379 17134
+ 17 17135
= 17136 1
+ 5 17129
+ 64 17138
+ 17 17134
+ 6379 17140
= 17141 6388
= 17140 1
+ 5 17128
+ 16627 17144
+ 17 17133
+ 16650 17146
= 17147 16672
= 17146 1
+ 5 17127
+ 16628 17150
+ 17 17132
+ 16651 17152
= 17153 16679
+ 17 16686
+ 16654 25
= 17155 17156
spec 4334 16631 4335
spec 17157 1962 17158
refl 17151
law 17160
subst 17154 17150 17040 17159 17161
+ 17 16679
+ 16651 25
= 17163 17164
spec 4334 16628 4335
spec 17165 17127 17166
subst 17149 17151 17041 17162 17167
refl 17145
law 17169
subst 17148 17144 17041 17168 17170
+ 17 16672
+ 16650 25
= 17172 17173
spec 4334 16627 4335
spec 17174 17128 17175
subst 17143 17145 17042 17171 17176
refl 17139
law 17178
subst 17142 17138 17042 17177 17179
+ 17 6388
+ 6379 25
= 17181 17182
spec 4334 64 4335
spec 17183 17129 17184
subst 17137 17139 17043 17180 17185
+ 1962 17121
+ 5 17187
+ 1969 17124
+ 17 17189
= 17190 25
= 17189 1
+ 1962 17120
+ 64 17193
+ 1969 17123
+ 6379 17195
= 17196 6388
= 17195 1
+ 1962 16808
+ 16627 17199
+ 1969 16810
+ 16650 17201
= 17202 16672
= 17201 1
+ 1962 16631
+ 16628 17205
+ 1969 16654
+ 16651 17207
= 17208 16679
spec 16702 16631 16703
refl 17206
law 17211
subst 17209 17205 17127 17210 17212
+ 1969 16679
+ 16651 1977
= 17214 17215
spec 3802 16628 3803
spec 17216 16631 17217
subst 17204 17206 17128 17213 17218
refl 17200
law 17220
subst 17203 17199 17128 17219 17221
+ 1969 16672
+ 16650 1977
= 17223 17224
spec 3802 16627 3803
spec 17225 16808 17226
subst 17198 17200 17129 17222 17227
refl 17194
law 17229
subst 17197 17193 17129 17228 17230
+ 1969 6388
+ 6379 1977
= 17232 17233
spec 3802 64 3803
spec 17234 17120 17235
subst 17192 17194 17130 17231 17236
refl 17188
law 17238
subst 17191 17187 17130 17237 17239
+ 17045 1
= 17241 3795
spec 8353 1962 8354
spec 17242 17121 17243
subst 17126 17188 17131 17240 17244
subst 17126 17131 17043 17186 17245
* 51 16689
* 17112 16689
+ 17247 17248
* 51 17045
* 17116 17045
+ 17250 17251
= 17252 1
+ 16689 17248
+ 17045 17251
= 17255 17241
= 17251 1
+ 16627 16631
+ 16999 17258
+ 16650 16654
+ 17001 17260
= 17261 1
+ 16628 17258
+ 64 17263
+ 16651 17260
+ 6379 17265
= 17266 6388
+ 16651 16672
+ 16650 16679
= 17268 17269
+ 16739 1
+ 5 17271
= 16742 17272
all 17273
spec 34 16628 1860
spec 17274 16627 17275
spec 17270 16631 17276
refl 17264
law 17278
subst 17267 17263 17120 17277 17279
spec 17004 17258 17005
subst 17262 17264 17121 17280 17281
* 4352 16689
+ 17009 17283
* 5 17045
* 17115 17045
+ 17285 17286
= 17287 1
+ 16999 17283
+ 17001 17286
= 17290 17002
= 17286 1
* 4352 5
* 4352 1962
+ 17293 17294
* 17115 17
* 17115 1969
+ 17296 17297
= 17298 1
+ 16627 17294
+ 16650 17297
= 17301 16672
= 17297 1
* 117 1962
* 1 17304
* 132 1969
* 5 17306
= 17307 59
= 17306 1
* 438 117
* 2012 132
= 17311 2019
refl 17310
law 17313
subst 17312 438 1962 2022 17314
= 1 17311
* 2012 1
* 132 343
= 17317 17318
all 16513
spec 86 117 1860
spec 17320 17 17321
spec 17319 117 17322
subst 17316 17310 17304 17323 17314
subst 17309 17310 16852 17315 17324
subst 17309 16852 16630 16866 17325
refl 17305
law 17327
subst 17308 17304 16630 17326 17328
* 17115 1
* 5 2018
= 17330 17331
spec 85 117 16501
spec 17332 1962 17333
subst 17303 17305 16631 17329 17334
refl 17300
law 17336
subst 17302 17294 16631 17335 17337
+ 1 17297
= 17298 17339
= 17296 1
* 1 153
* 5 151
= 17343 59
spec 2020 5 2021
refl 17342
law 17346
subst 17344 153 4326 17345 17347
spec 17332 5 17333
subst 17341 17342 16627 17348 17349
refl 17295
law 17351
subst 17340 17293 16627 17350 17352
subst 17299 17300 17258 17338 17353
* 17115 25
+ 17296 17330
= 17355 17356
* 17 454
* 17358 8
* 17358 5
* 17358 1
+ 17360 17361
= 17359 17362
all 17363
spec 74 4352 1860
spec 17364 5 17365
spec 17357 1962 17366
subst 17292 17295 17258 17354 17367
refl 17289
law 17369
subst 17291 17283 17258 17368 17370
+ 1 17286
= 17287 17372
refl 17284
law 17374
subst 17373 17009 16999 17014 17375
subst 17288 17289 17259 17371 17376
* 17116 1
+ 59 17330
= 17378 17379
spec 79 4352 16123
spec 17380 16689 17381
subst 17257 17284 17259 17377 17382
subst 17257 17259 17121 17282 17383
refl 17254
law 17385
subst 17256 17248 17121 17384 17386
+ 1 17251
= 17252 17388
= 17250 1
* 51 1962
+ 222 17391
* 51 1969
+ 10375 17393
= 17394 1
+ 5 17391
+ 17 17393
= 17397 25
spec 56 1962 1860
refl 17396
law 17400
subst 17398 17391 1962 17399 17401
+ 1 17393
= 17394 17403
spec 56 5 1860
refl 17392
law 17406
subst 17404 222 5 17405 17407
subst 17395 17396 16689 17402 17408
* 51 25
+ 10375 55
= 17410 17411
* 51 8
+ 222 55
= 17413 17414
all 17415
spec 74 51 1860
spec 17416 5 17417
spec 17412 1962 17418
subst 17390 17392 16689 17409 17419
refl 17249
law 17421
subst 17389 17247 16689 17420 17422
subst 17253 17254 17122 17387 17423
* 17117 1
+ 55 17378
= 17425 17426
spec 16205 17112 16206
spec 17427 16689 17428
subst 17119 17249 17122 17424 17429
subst 17119 17122 17043 17246 17430
* 17113 531
* 17117 16623
= 17433 17425
refl 17432
law 17435
subst 17434 531 16689 17021 17436
* 1 16623
= 16624 17438
= 751 1
+ 17112 51
+ 17116 51
= 17442 1
+ 51 4352
+ 1 17444
spec 5691 4352 5693
+ 4352 51
+ 1 17447
+ 17115 51
+ 5 17449
= 17450 8
+ 17115 1
+ 1 17115
= 17452 17453
spec 15 4352 1860
spec 17454 51 17455
refl 17448
law 17457
subst 17451 17447 17444 17456 17458
+ 17116 1
+ 5 17452
= 17460 17461
spec 22 4352 5704
spec 17462 51 17463
subst 17443 17448 17445 17459 17464
subst 17443 17445 17113 17446 17465
s 17112
= 1 17442
+ 17112 0
s 17469
+ 17116 0
s 17471
= 17472 198
add0 17112
law 17474
refl 17470
law 17476
subst 17473 17469 17112 17475 17477
addS 17112 0
law 17479
subst 17443 17470 17467 17478 17480
refl 17441
law 17482
subst 17468 17441 17467 17481 17483
= 751 198
= 653 1
* 2001 1
* 5422 5
= 17488 1
+ 55 343
+ 222 4370
= 17491 1
+ 1 343
+ 5 4370
= 17494 8
spec 2020 1 2021
refl 17493
law 17497
subst 17495 343 4352 17496 17498
+ 1 4370
= 17491 17500
refl 17490
law 17502
subst 17501 55 1 16558 17503
subst 17492 17493 17112 17499 17504
* 5422 1
+ 55 2018
= 17506 17507
spec 16205 117 16206
spec 17508 1 17509
subst 17489 17490 17112 17505 17510
= 653 64
refl 393
law 17513
subst 17512 388 2001 16992 17514
subst 17486 17487 17112 17511 17515
refl 530
law 17517
subst 17485 393 17112 17516 17518
subst 17440 17467 17441 17484 17519
subst 17440 17441 17113 17466 17520
refl 532
law 17522
subst 17439 530 17113 17521 17523
subst 17111 17432 17114 17437 17524
subst 17111 17114 17043 17431 17525
refl 533
law 17527
subst 17110 532 17043 17526 17528
subst 16626 17044 16637 17109 17529
subst 16626 16637 537 17039 17530
gen 17531
gen 17532
gen 17533
gen 17534
mp 542 16622 17535
intro 17536
imp 509 15427
all 17538
imp 17539 89
all 17540
imp 17541 89
imp 209 17542
all 17543
spec 17543 1 1860
spec 97 1 1860
mp 97 17545 17546
intro 17547
imp 392 15427
all 17549
imp 17550 89
all 17551
imp 17552 89
imp 469 17553
imp 17543 17554
all 17555
= 7 0
imp 17557 89
all 17558
imp 17559 89
imp 17560 520
all 17561
imp 17562 89
all 17563
imp 17564 89
imp 102 17565
ind 17543
* 6 117
s 17568
* 17569 1
* 242 0
s 17571
= 17570 17572
imp 17573 89
all 17574
imp 17575 89
imp 17560 17576
all 17577
spec 17563 0 1860
spec 186 1 1860
imp 102 191
imp 240 17581
spec 9501 0 9502
spec 17582 1 17583
mp 17560 17584 1860
mp 102 17585 6269
mp 185 17580 17586
intro 17587
dne 17588
intro 17589
gen 17590
mp 17578 17579 17591
intro 17592
intro 17593
mp 17566 17567 17594
spec 14633 5 14634
mp 107 17596 9482
mp 469 17597 1860
mp 209 1860 17598
= 7 646
imp 17600 89
all 17601
imp 17602 89
* 14116 17
s 17604
= 15437 17605
imp 17606 89
all 17607
imp 17608 89
imp 17603 17609
all 17610
imp 17611 89
all 17612
imp 17613 89
* 474 5
= 17615 15630
imp 17616 89
all 17617
imp 17618 89
imp 17619 89
all 17620
= 118 117
imp 17622 89
all 17623
imp 17624 89
* 599 5
= 17626 15641
imp 17627 89
all 17628
imp 17629 89
imp 17630 89
all 17631
imp 17632 89
imp 15418 17633
imp 9417 17634
imp 14114 17635
imp 14111 17636
imp 13725 1107
imp 334 17638
all 17639
* 770 5
s 15666
= 17641 17642
imp 17643 89
all 17644
imp 17645 89
imp 17646 89
all 17647
imp 17648 89
imp 469 17649
imp 14241 17650
imp 17640 17651
imp 14160 17652
all 17653
= 221 604
imp 17655 89
all 17656
imp 17657 89
imp 453 846
imp 334 17659
all 17660
* 803 5
* 13444 1
s 17663
= 17662 17664
imp 17665 89
all 17666
imp 17667 89
imp 17668 89
all 17669
imp 17670 89
imp 469 17671
imp 465 17672
imp 17661 17673
imp 17658 17674
all 17675
all 17676
spec 490 117 1860
spec 17677 17 17678
spec 17654 17 17679
spec 17637 5 17680
mp 449 17681 1860
mp 461 17682 1860
spec 97 17 1860
mp 17625 17683 17684
mp 825 17685 1860
= 7 648
imp 17687 89
all 17688
imp 17689 89
* 15768 17
s 17691
= 15800 17692
imp 17693 89
all 17694
imp 17695 89
imp 17690 17696
all 17697
imp 17698 89
all 17699
imp 17700 89
= 7 874
imp 17702 89
all 17703
imp 17704 89
* 14384 1
* 14415 17
s 17707
= 17706 17708
imp 17709 89
all 17710
imp 17711 89
imp 17705 17712
all 17713
imp 17714 89
all 17715
imp 17716 89
* 132 17692
+ 17718 17
* 15768 17719
s 17720
= 15800 17721
imp 17722 89
all 17723
imp 17724 89
imp 17690 17725
all 17726
* 17 15630
+ 17728 1
spec 17715 17729 1860
* 803 1
= 17731 5
imp 17732 89
all 17733
imp 17734 89
s 15875
* 15486 17736
* 117 17736
+ 17738 5
* 14116 17739
s 17740
= 1 17721
* 15768 1
s 17743
* 132 17744
+ 17745 1
* 15768 17746
s 17747
* 15770 17744
= 17748 17749
* 14415 1
s 17751
* 5 17752
+ 17753 1
* 14415 17754
s 17755
* 14415 5
s 17757
* 17758 17752
= 17756 17759
all 17760
spec 501 14116 1860
spec 17761 117 17762
spec 17750 5 17763
refl 17741
law 17765
subst 17742 17741 17737 17764 17766
imp 7271 89
* 15770 17692
= 15800 17769
imp 17770 89
all 17771
imp 17772 89
* 14415 454
s 17774
= 17731 17775
imp 17776 89
all 17777
imp 17778 89
* 17775 5
= 17731 17780
imp 17781 89
all 17782
imp 17783 89
imp 17779 17784
= 15721 17
imp 17786 89
all 17787
imp 17788 89
= 15721 69
imp 17790 89
all 17791
imp 17792 89
imp 17789 17793
all 17794
* 198 256
s 17796
spec 354 17797 1860
spec 17795 15486 17798
spec 17785 17736 17799
= 7 454
imp 17801 89
all 17802
imp 17803 89
= 17706 17775
imp 17805 89
all 17806
imp 17807 89
imp 15797 17808
spec 17809 1 1860
spec 214 132 15379
spec 357 1 1860
spec 356 132 17812
mp 17690 17813 1860
mp 13589 17811 17814
mp 17768 17815 1860
mp 17804 17810 17816
mp 15804 17800 17817
mp 17773 1860 17818
intro 17819
* 14415 117
s 17821
* 17775 17822
= 17706 17823
imp 17824 89
all 17825
imp 17826 89
subst 1283 1 132 1860 7006
* 874 775
s 17829
* 17830 1
= 17831 5
imp 17832 89
all 17833
imp 17834 89
* 17736 15486
= 1 17769
* 15770 1
* 1 15770
= 17838 17839
spec 66 15486 1860
spec 17840 17736 17841
refl 17737
law 17843
subst 17837 17737 17836 17842 17844
* 13414 1
= 17846 17692
imp 17847 89
all 17848
imp 17849 89
= 17831 17822
imp 17851 89
all 17852
imp 17853 89
* 17822 5
= 17831 17855
imp 17856 89
all 17857
imp 17858 89
imp 17854 17859
* 1245 808
s 17861
* 17862 1
= 17863 17
imp 17864 89
all 17865
imp 17866 89
= 17863 69
imp 17868 89
all 17869
imp 17870 89
imp 17867 17871
all 17872
spec 354 13385 1860
spec 17873 17736 17874
spec 17860 15486 17875
* 13385 17
= 17877 17736
spec 17848 17 1860
mp 17878 17879 1860
intro 17880
mp 17850 17876 17881
subst 17835 17836 17737 17845 17882
subst 17827 132 1 17828 17883
mp 17773 1860 17884
intro 17885
mp 17768 17820 17886
intro 17887
dne 17888
subst 17735 17737 17741 17767 17889
intro 17890
gen 17891
mp 17727 17730 17892
intro 17893
mp 17717 1860 17894
intro 17895
gen 17896
mp 17618 1860 17897
intro 17898
dne 17899
mp 17701 1860 17900
intro 17901
gen 17902
mp 17621 17686 17903
intro 17904
dne 17905
mp 17614 1860 17906
intro 17907
gen 17908
mp 17541 17599 17909
intro 17910
dne 17911
intro 17912
intro 17913
gen 17914
mp 17556 17595 17915
mp 17544 17548 17916
intro 17917
intro 17918
gen 17919
gen 17920
mp 529 17537 17921
intro 17922
s 153
* 17 17924
+ 17925 5
* 117 17926
s 17927
= 17928 1
* 17 17
* 5 17930
* 1 17931
+ 4317 6379
+ 17932 17933
+ 51 17934
s 438
* 17936 17924
= 1 17937
= 17937 1
+ 51 6379
+ 51 4317
* 17940 17941
+ 51 1962
+ 51 4326
* 17943 17944
= 17945 1
+ 17932 6379
+ 17941 17947
* 5 16630
+ 17949 1962
+ 17944 17950
= 17951 1
+ 4317 17947
+ 51 17953
+ 4326 17950
+ 51 17955
= 17956 221
+ 17949 1
+ 4326 17958
+ 17949 4327
= 17959 17960
+ 16649 8
+ 16649 1
+ 5 17963
= 17962 17964
all 17965
spec 34 4317 1860
spec 17966 17932 17967
spec 17961 6379 17968
refl 17954
law 17970
subst 17957 17953 17934 17969 17971
+ 17944 1
+ 51 4327
= 17973 17974
spec 8385 4317 8386
spec 17975 17947 17976
subst 17952 17954 17935 17972 17977
* 51 17941
* 6379 17941
+ 17979 17980
* 51 17944
* 1962 17944
+ 17982 17983
= 17984 1
+ 17941 17980
+ 17944 17983
= 17987 17973
= 17983 1
+ 6379 17932
spec 6391 17932 6392
* 6379 4317
+ 16924 17992
* 1962 51
* 1962 4326
+ 17994 17995
= 17996 1
+ 6379 17992
+ 1962 17995
= 17999 6389
= 17995 1
* 1 17930
* 5 18002
* 5 16629
* 17 18004
= 18005 1
* 64 17930
spec 16933 17930 16934
* 59 17930
* 69 16629
* 1 16629
= 18010 18011
= 70 4317
spec 66 5 1860
spec 18013 1 18014
refl 18009
law 18016
subst 18012 59 64 18015 18017
= 1 18010
* 153 1
* 117 59
= 18020 18021
all 18022
spec 86 5 1860
spec 18023 1 18024
spec 84 17930 18025
subst 18019 18009 18003 18026 18017
subst 18006 18009 18007 18018 18027
subst 18006 18007 17932 18008 18028
* 17 4317
* 5 18030
* 117 4326
* 17 18032
= 18033 70
= 18032 1
* 4317 17
* 4326 1
* 5 343
= 18037 18038
spec 85 17 16501
spec 18039 17 18040
* 70 17
* 153 117
= 18043 4352
refl 18042
law 18045
subst 18044 70 4317 4355 18046
= 1 18043
spec 16863 1 16864
spec 18022 17 18049
subst 18048 18042 18030 18050 18046
subst 18035 18042 18036 18047 18051
subst 18035 18036 18002 18041 18052
refl 18031
law 18054
subst 18034 18030 18002 18053 18055
* 17 343
= 16951 18057
spec 18023 17 18024
spec 18058 4317 18059
subst 18001 18031 18003 18056 18060
subst 18001 18003 17932 18029 18061
refl 17998
law 18063
subst 18000 17992 17932 18062 18064
+ 1 17995
= 17996 18066
spec 53 6379 1860
refl 17993
law 18069
subst 18067 16924 6379 18068 18070
subst 17997 17998 17990 18065 18071
* 1962 221
+ 17994 16951
= 18073 18074
* 1969 8
* 1969 5
+ 18077 16857
= 18076 18078
all 18079
spec 74 6379 1860
spec 18080 51 18081
spec 18075 4317 18082
subst 17989 17993 17990 18072 18083
subst 17989 17990 17947 17991 18084
refl 17986
law 18086
subst 17988 17980 17947 18085 18087
+ 1 17983
= 17984 18089
= 17982 1
* 51 51
* 51 4317
+ 18092 18093
* 51 4326
+ 18092 18095
= 18096 1
+ 51 18093
+ 51 18095
= 18099 221
spec 56 4317 1860
refl 18098
law 18102
subst 18100 18093 4317 18101 18103
+ 1 18095
= 18096 18105
spec 56 51 1860
refl 18094
law 18108
subst 18106 18092 51 18107 18109
subst 18097 18098 17941 18104 18110
* 51 221
+ 18092 55
= 18112 18113
spec 17416 51 17417
spec 18114 4317 18115
subst 18091 18094 17941 18111 18116
refl 17981
law 18118
subst 18090 17979 17941 18117 18119
subst 17985 17986 17948 18088 18120
* 17943 1
+ 55 16951
= 18122 18123
spec 16205 6379 16206
spec 18124 17941 18125
subst 17946 17981 17948 18121 18126
subst 17946 17948 17935 17978 18127
* 17940 492
* 17943 17924
= 18130 18122
= 17924 1
+ 4317 51
+ 1 4326
= 4327 18134
spec 15 4317 1860
spec 18135 51 18136
s 4317
+ 4326 51
= 1 18139
= 18139 1
+ 4317 0
s 18142
+ 4326 0
s 18144
= 18145 198
add0 4317
law 18147
refl 18143
law 18149
subst 18146 18142 4317 18148 18150
addS 4317 0
law 18152
subst 18141 18143 18138 18151 18153
refl 18133
law 18155
subst 18140 18133 18138 18154 18156
= 17924 198
refl 492
law 18159
subst 18158 70 4317 4355 18160
subst 18132 18138 18133 18157 18161
subst 18132 18133 17941 18137 18162
refl 18129
law 18164
subst 18131 492 17941 18163 18165
* 1 17924
= 17937 18167
= 17936 1
+ 6379 51
spec 6391 51 6392
s 6379
+ 1962 51
= 1 18173
= 18173 1
+ 6379 0
s 18176
+ 1962 0
s 18178
= 18179 198
add0 6379
law 18181
refl 18177
law 18183
subst 18180 18176 6379 18182 18184
addS 6379 0
law 18186
subst 18175 18177 18172 18185 18187
refl 18170
law 18189
subst 18174 18170 18172 18188 18190
= 17936 198
refl 497
law 18193
subst 18192 69 6379 6383 18194
subst 18169 18172 18170 18191 18195
subst 18169 18170 17940 18171 18196
refl 498
law 18198
subst 18168 497 17940 18197 18199
subst 17939 18129 17942 18166 18200
subst 17939 17942 17935 18128 18201
subst 17938 498 17935 18202 18199
+ 17934 51
+ 4326 1962
+ 17949 18205
+ 18206 51
= 18207 1
+ 51 17933
+ 17932 18209
+ 17949 221
+ 51 17958
= 18211 18212
* 17 16653
+ 18214 8
+ 18214 1
+ 5 18216
= 18215 18217
all 18218
spec 34 17932 1860
spec 18219 51 18220
spec 18213 17933 18221
+ 17933 51
+ 17932 18223
+ 18205 51
+ 17949 18225
= 18226 17958
= 18225 1
+ 4317 17940
+ 4326 221
= 18230 17974
spec 17966 51 17967
spec 18231 6379 18232
+ 4317 18170
+ 4326 18173
= 18235 4327
refl 18234
law 18237
subst 18236 18170 17940 18171 18238
+ 18205 1
+ 4326 6389
= 18240 18241
+ 16649 5
+ 18243 1
= 18244 17962
all 18245
spec 23 4317 1860
spec 18246 6379 18247
spec 18242 51 18248
subst 18228 18234 18229 18239 18249
subst 18228 18229 18209 18233 18250
refl 18224
law 18252
subst 18227 18223 18209 18251 18253
+ 18206 1
+ 17949 18240
= 18255 18256
+ 18214 5
+ 18258 1
= 18259 18215
all 18260
spec 23 17932 1860
spec 18261 17933 18262
spec 18257 51 18263
subst 18208 18224 18210 18254 18264
subst 18208 18210 17935 18222 18265
s 17934
= 1 18207
+ 17934 0
s 18269
+ 18206 0
s 18271
= 18272 198
add0 17934
law 18274
refl 18270
law 18276
subst 18273 18269 17934 18275 18277
addS 17934 0
law 18279
subst 18208 18270 18267 18278 18280
refl 18204
law 18282
subst 18268 18204 18267 18281 18283
= 17928 198
= 17927 1
* 1 6379
+ 18287 5
+ 1 18288
* 17 18289
* 5 1962
+ 18291 17
+ 5 18292
* 117 18293
= 18294 1
* 17 18288
+ 70 18296
* 117 18292
+ 153 18298
= 18299 1
+ 4317 18296
+ 4326 18298
= 18302 4327
= 18298 1
* 17 18287
+ 18305 69
* 117 18291
+ 18307 438
= 18308 1
+ 17932 69
+ 17949 438
= 18311 17958
refl 18310
law 18313
subst 18312 69 6379 6383 18314
= 18308 6506
= 18307 1
* 17 6379
* 1 18318
* 5 17304
= 18320 59
= 17304 1
* 6379 17
spec 18058 17 18059
* 69 17
= 17310 4352
refl 18325
law 18327
subst 18326 69 6379 6383 18328
= 1 17310
* 438 1
* 117 70
= 18331 18332
spec 16863 5 16864
spec 18333 17 18334
subst 18330 18325 18318 18335 18328
subst 18322 18325 18323 18329 18336
subst 18322 18323 17931 18324 18337
refl 18319
law 18339
subst 18321 18318 17931 18338 18340
* 4317 6379
spec 18039 6379 18040
* 70 6379
* 153 1962
= 18345 16628
refl 18344
law 18347
subst 18346 70 4317 4355 18348
= 1 18345
spec 18022 6379 18049
subst 18350 18344 18305 18351 18348
subst 18317 18344 18342 18349 18352
subst 18317 18342 18319 18343 18353
subst 18317 18319 17932 18341 18354
refl 18306
law 18356
subst 18316 18305 17932 18355 18357
subst 18309 18310 17947 18315 18358
+ 18291 1
* 117 18360
+ 18307 343
= 18361 18362
spec 4373 18287 4374
spec 18363 5 18364
subst 18304 18306 17947 18359 18365
refl 18301
law 18367
subst 18303 18296 17947 18366 18368
+ 1 18298
= 18299 18370
refl 18297
law 18372
subst 18371 70 4317 4355 18373
subst 18300 18301 17953 18369 18374
spec 4373 1 4374
spec 16061 18288 18376
subst 18295 18297 17953 18375 18377
subst 18295 17953 17934 17969 18378
= 17927 343
= 17926 1
+ 18288 1
+ 18292 5
= 18383 1
+ 18287 13
+ 18291 8
+ 5 18360
= 18386 18387
* 17 1969
+ 18389 8
+ 18389 1
+ 5 18391
= 18390 18392
all 18393
spec 34 18287 1860
spec 18394 1 18395
spec 18388 5 18396
+ 18287 8
+ 18291 18
= 18399 18360
refl 18398
law 18401
subst 18400 8 13 16226 18402
+ 18292 1
+ 18291 25
= 18404 18405
+ 18389 5
+ 18407 1
= 18408 18390
all 18409
spec 23 18287 1860
spec 18410 5 18411
spec 18406 1 18412
subst 18384 18398 18385 18403 18413
subst 18384 18385 18289 18397 18414
= 17926 13
= 17925 1
* 5 17941
* 17 17944
= 18419 1
+ 5 18287
spec 4415 18287 4416
* 5 4317
+ 16046 18423
* 17 4326
+ 4345 18425
= 18426 1
+ 5 18423
+ 17 18425
= 18429 25
= 18425 1
* 64 17
spec 16933 17 16934
* 59 17
* 69 117
= 18435 4352
refl 18434
law 18437
subst 18436 59 64 18015 18438
= 1 18435
spec 84 17 18025
subst 18440 18434 18423 18441 18438
subst 18431 18434 18432 18439 18442
subst 18431 18432 18287 18433 18443
refl 18428
law 18445
subst 18430 18423 18287 18444 18446
+ 1 18425
= 18426 18448
refl 18424
law 18450
subst 18449 16046 5 16071 18451
subst 18427 18428 18421 18447 18452
spec 16076 4317 16077
subst 18420 18424 18421 18453 18454
subst 18420 18421 18288 18422 18455
= 17925 70
refl 493
law 18458
subst 18457 492 17941 18163 18459
subst 18417 18418 18288 18456 18460
refl 494
law 18462
subst 18416 493 18288 18461 18463
subst 18381 18382 18289 18415 18464
refl 495
law 18466
subst 18380 494 18289 18465 18467
subst 18286 18290 17934 18379 18468
refl 496
law 18470
subst 18285 495 17934 18469 18471
subst 17929 18267 18204 18284 18472
subst 17929 18204 17935 18266 18473
subst 17929 17935 498 18203 18474
gen 18475
gen 18476
gen 18477
mp 502 17923 18478
intro 18479
* 10491 5
* 13385 1
s 18482
= 18481 18483
imp 18484 89
all 18485
imp 18486 89
imp 18487 89
all 18488
imp 18489 89
= 58 454
imp 18491 89
all 18492
spec 14113 198 1860
spec 325 1 1860
mp 325 18494 18495
= 118 132
imp 18497 89
all 18498
imp 18499 89
imp 720 191
imp 6455 18501
spec 9501 17 9502
spec 18502 117 18503
+ 198 5
= 18505 17
spec 507 5 1860
+ 6 17
= 18508 1
+ 51 13
+ 173 5
= 1 18511
= 18511 1
+ 1999 5
= 18514 1
+ 51 18
= 18516 221
refl 5690
law 18518
subst 18517 8 13 16226 18519
spec 8382 1 8387
subst 18515 5690 18510 18520 18521
= 18511 13
refl 7
law 18524
subst 18523 6 4168 6530 18525
subst 18513 8383 18510 18522 18526
subst 18512 7 18510 18527 18525
+ 221 5
spec 8385 1 8386
spec 8384 5 18530
= 18508 42
refl 18505
law 18533
subst 18532 198 221 4228 18534
subst 18509 18529 18510 18531 18535
subst 18509 18510 7 18528 18536
subst 18509 7 17 1860 18537
mp 18506 18507 18538
intro 18539
mp 509 18504 18540
mp 18500 18541 1860
mp 15418 18496 18542
* 14262 5
s 17846
= 18544 18545
imp 18546 89
all 18547
imp 18548 89
imp 18549 89
all 18550
imp 18551 89
* 10491 1
* 10490 10490
* 10490 18554
s 18555
= 18553 18556
imp 18557 89
all 18558
= 221 10490
imp 18560 89
all 18561
imp 18562 89
spec 436 470 1860
= 221 653
imp 18565 89
all 18566
imp 18567 89
imp 334 18568
imp 15578 18569
spec 341 173 1860
spec 18570 454 18571
mp 15574 18572 15609
mp 14160 18573 1860
mp 18563 18564 18574
* 648 775
s 18576
* 18577 5
s 17831
= 18578 18579
imp 18580 89
all 18581
imp 18582 89
imp 18583 89
all 18584
imp 18585 89
* 646 17
* 646 14261
* 18587 18588
+ 18589 5
* 14262 18590
= 18591 18545
imp 18592 89
all 18593
imp 18594 89
* 388 10490
* 4018 18596
+ 18597 1
spec 18584 18598 1860
* 10491 18598
* 13385 18597
s 18601
= 18600 18602
spec 18593 18597 1860
= 18591 1
* 10491 18597
+ 18606 18553
* 14262 18589
+ 18608 18544
= 18609 1
+ 18606 18556
* 14261 14261
* 14261 18612
s 18613
+ 18608 18614
= 18615 1
* 598 18597
s 18617
+ 18606 18618
* 13323 18589
s 18620
+ 18608 18621
= 18622 1
+ 10491 598
* 18624 18597
s 18625
+ 14262 13323
* 18627 18589
s 18628
* 1 18589
s 18630
= 18629 18631
= 1 13414
= 13414 1
+ 388 173
* 18635 256
s 18636
+ 646 388
* 18638 604
s 18639
= 18640 1
+ 10490 598
s 18642
= 1 18627
+ 14262 1
+ 14261 1
s 18646
= 18645 18647
spec 11 10490 1860
spec 18648 598 18649
refl 18624
law 18651
subst 18644 18624 18643 18650 18652
= 18640 198
* 18638 1
+ 656 393
= 18655 18656
+ 648 5
* 18658 1
+ 14859 59
= 18659 18660
all 18661
spec 80 388 1860
spec 18662 173 18663
spec 18657 256 18664
refl 18637
law 18666
subst 18654 18636 18642 18665 18667
subst 18641 18643 18624 18653 18668
* 1 604
s 18670
= 13414 18671
+ 388 17
s 18673
= 1 18638
addS 388 17
law 18676
refl 18635
law 18678
subst 18675 18635 18674 18677 18679
= 648 198
+ 646 117
= 1 18682
refl 18673
law 18684
subst 18683 18673 132 1860 18685
refl 646
law 18687
subst 18681 132 18673 18686 18688
subst 7643 18674 18635 18680 18689
refl 13385
law 18691
subst 18672 646 18635 18690 18692
subst 18634 18637 18624 18669 18693
subst 18633 13385 18624 18694 18692
refl 18626
law 18696
subst 18632 18624 13385 18695 18697
+ 18606 18617
s 18699
+ 18608 18620
s 18701
= 18702 198
= 1 18628
* 18627 1
* 14262 1
* 13323 1
+ 18706 18707
= 18705 18708
+ 18577 5
* 18710 1
* 18577 1
+ 18712 59
= 18711 18713
all 18714
spec 80 10491 1860
spec 18715 598 18716
spec 18709 18597 18717
refl 18625
law 18719
subst 18704 18625 18699 18718 18720
refl 18700
law 18722
subst 18703 18699 18625 18721 18723
addS 18606 18617
law 18725
subst 18623 18700 18626 18724 18726
subst 18623 18626 18602 18698 18727
+ 18608 198
= 18615 18729
= 1 18620
= 18620 1
* 173 4018
* 256 18596
* 18733 18734
* 604 18588
* 1 18736
= 18737 18613
* 388 18587
= 1 18739
= 18739 1
* 173 5
* 388 18742
* 388 17
* 646 18744
= 18745 656
refl 18743
law 18747
subst 18746 18742 256 1860 18748
+ 18291 4326
+ 6379 18750
+ 5 18751
= 1 18745
= 18745 1
+ 5 6379
* 2001 18755
* 5422 16632
= 18757 1
+ 18755 18750
+ 16632 1
+ 17 6389
= 18760 18761
spec 8353 6379 8354
spec 18762 18750 18763
* 51 18755
* 117 18755
+ 18765 18766
* 51 16632
* 132 16632
+ 18768 18769
= 18770 1
+ 18755 18766
+ 16632 18769
= 18773 18760
= 18769 1
+ 4326 18291
+ 1 16649
= 17963 18777
spec 15 4326 1860
spec 18778 18291 18779
* 117 6379
+ 153 18781
* 132 1962
+ 151 18783
= 18784 1
+ 4326 18781
+ 16649 18783
= 18787 17963
= 18783 1
* 5 438
* 17 2012
= 18791 70
refl 18790
law 18793
subst 18792 438 1962 2022 18794
* 4326 17
* 16649 1
* 17 2018
= 18797 18798
spec 18023 117 18024
spec 18799 17 18800
* 153 17
* 151 117
= 18803 4352
refl 18802
law 18805
subst 18804 153 4326 17345 18806
= 1 18803
* 151 1
* 132 70
= 18809 18810
spec 17320 5 17321
spec 18811 17 18812
subst 18808 18802 18781 18813 18806
subst 18789 18802 18796 18807 18814
subst 18789 18796 18790 18801 18815
subst 18789 18790 18291 18795 18816
refl 18786
law 18818
subst 18788 18781 18291 18817 18819
+ 1 18783
= 18784 18821
refl 18782
law 18823
subst 18822 153 4326 17345 18824
subst 18785 18786 18776 18820 18825
* 132 25
+ 151 2018
= 18827 18828
spec 2041 5 2042
spec 18829 6379 18830
subst 18775 18782 18776 18826 18831
subst 18775 18776 18750 18780 18832
refl 18772
law 18834
subst 18774 18766 18750 18833 18835
+ 1 18769
= 18770 18837
= 18768 1
* 51 6379
+ 222 18840
+ 10375 17391
= 18842 1
+ 5 18840
+ 17 17391
= 18845 25
spec 56 6379 1860
refl 18844
law 18848
subst 18846 18840 6379 18847 18849
+ 1 17391
= 18842 18851
refl 18841
law 18853
subst 18852 222 5 17405 18854
subst 18843 18844 18755 18850 18855
spec 17412 6379 17418
subst 18839 18841 18755 18856 18857
refl 18767
law 18859
subst 18838 18765 18755 18858 18860
subst 18771 18772 18759 18836 18861
spec 17508 18755 17509
subst 18758 18767 18759 18862 18863
subst 18758 18759 18752 18764 18864
* 2001 18742
* 5422 18744
= 18867 17506
= 18744 1
* 1999 5
* 2001 17
= 18871 1
+ 222 69
+ 10375 438
= 18874 1
+ 5 69
+ 17 438
= 18877 25
refl 18876
law 18879
subst 18878 69 6379 6383 18880
= 18874 6506
refl 18873
law 18883
subst 18882 222 5 17405 18884
subst 18875 18876 18755 18881 18885
= 17487 17490
spec 16205 17 16206
spec 18887 5 18888
subst 18872 18873 18755 18886 18889
= 18744 4317
refl 18742
law 18892
subst 18891 173 1999 2083 18893
subst 18869 18870 18755 18890 18894
refl 18866
law 18896
subst 18868 18742 18755 18895 18897
* 1 18744
= 18745 18899
subst 18900 388 2001 16992 18748
subst 18754 18866 18756 18898 18901
subst 18754 18756 18752 18865 18902
subst 18753 18743 18752 18903 18748
+ 5 4326
* 1999 18905
+ 17 16649
* 2001 18907
= 18908 1
+ 6379 18291
+ 18905 18910
+ 1962 18389
+ 18907 18912
= 18913 1
+ 4326 18910
+ 5 18915
+ 16649 18912
+ 17 18917
= 18918 25
= 18917 1
+ 6379 18776
+ 16649 18389
+ 1962 18922
= 18923 6389
refl 18921
law 18925
subst 18924 18776 18750 18780 18926
+ 16649 6389
+ 1962 17963
= 18928 18929
+ 16755 8
+ 16755 1
+ 5 18932
= 18931 18933
all 18934
spec 34 4326 1860
spec 18935 6379 18936
spec 18930 18291 18937
subst 18920 18921 18751 18927 18938
refl 18916
law 18940
subst 18919 18915 18751 18939 18941
+ 18907 1
+ 17 17963
= 18943 18944
spec 8353 4326 8354
spec 18945 18910 18946
subst 18914 18916 18752 18942 18947
* 51 18905
* 17 18905
+ 18949 18950
* 51 18907
* 117 18907
+ 18952 18953
= 18954 1
+ 18905 18950
+ 18907 18953
= 18957 18943
= 18953 1
+ 69 18425
* 117 16649
+ 438 18961
= 18962 1
+ 6379 18425
+ 1962 18961
= 18965 6389
= 18961 1
* 6379 117
spec 18058 117 18059
* 438 132
= 18970 2019
refl 18435
law 18972
subst 18971 69 6379 6383 18973
= 1 18970
spec 18333 117 18334
subst 18975 18435 18425 18976 18973
subst 18967 18435 18968 18974 18977
subst 18967 18968 18291 18969 18978
refl 18964
law 18980
subst 18966 18425 18291 18979 18981
+ 1 18961
= 18962 18983
refl 18960
law 18985
subst 18984 69 6379 6383 18986
subst 18963 18964 18910 18982 18987
* 117 25
+ 438 343
= 18989 18990
spec 4373 5 4374
spec 18991 4326 18992
subst 18959 18960 18910 18988 18993
refl 18956
law 18995
subst 18958 18950 18910 18994 18996
+ 1 18953
= 18954 18998
= 18952 1
+ 222 18095
* 51 16649
+ 10375 19002
= 19003 1
+ 5 18095
+ 17 19002
= 19006 25
spec 56 4326 1860
refl 19005
law 19009
subst 19007 18095 4326 19008 19010
+ 1 19002
= 19003 19012
refl 19001
law 19014
subst 19013 222 5 17405 19015
subst 19004 19005 18905 19011 19016
spec 17412 4326 17418
subst 19000 19001 18905 19017 19018
refl 18951
law 19020
subst 18999 18949 18905 19019 19021
subst 18955 18956 18911 18997 19022
spec 18887 18905 18888
subst 18909 18951 18911 19023 19024
subst 18909 18911 18752 18948 19025
* 1999 4018
* 2001 18587
= 19028 17487
= 18587 1
* 2001 5
* 5422 17
= 19032 1
+ 222 153
+ 10375 151
= 19035 1
+ 5 153
+ 17 151
= 19038 25
refl 19037
law 19040
subst 19039 153 4326 17345 19041
+ 1 151
= 19035 19043
refl 19034
law 19045
subst 19044 222 5 17405 19046
subst 19036 19037 18905 19042 19047
spec 17508 5 17509
subst 19033 19034 18905 19048 19049
= 18587 4317
refl 4018
law 19052
subst 19051 388 2001 16992 19053
subst 19030 19031 18905 19050 19054
refl 19027
law 19056
subst 19029 4018 18905 19055 19057
* 1 18587
= 18739 19059
refl 18733
law 19061
subst 19060 173 1999 2083 19062
subst 18741 19027 18906 19058 19063
subst 18741 18906 18752 19026 19064
subst 18741 18752 18743 18904 19065
subst 18741 18743 10490 18749 19066
subst 18740 18733 10490 19067 19062
* 14261 1
= 19069 18613
= 1 18736
= 18736 1
* 256 388
* 19073 10490
* 604 646
* 19075 14261
* 1 14261
= 19076 19077
= 6215 18670
spec 66 256 1860
spec 19079 388 19080
refl 19074
law 19082
subst 19078 19073 10490 19081 19083
= 1 19076
* 19075 1
* 604 656
= 19086 19087
* 775 5
* 19089 1
* 775 59
= 19090 19091
all 19092
spec 86 256 1860
spec 19093 388 19094
spec 19088 10490 19095
subst 19085 19074 18734 19096 19083
subst 19072 19074 18554 19084 19097
refl 18734
law 19099
subst 19071 18734 18554 19098 19100
refl 18555
law 19102
subst 19070 18554 18734 19101 19103
subst 18738 10490 18733 19068 19104
* 18587 1
* 13323 19106
* 18739 6215
= 19107 19108
* 13369 59
* 775 1
* 653 19111
= 19110 19112
all 19113
* 11794 59
* 1022 70
= 19115 19116
all 19117
all 19118
spec 444 173 1860
spec 19119 256 19120
spec 19114 4018 19121
spec 19109 18596 19122
subst 18732 18735 18555 19105 19123
refl 18617
law 19125
subst 18731 18617 18555 19124 19126
refl 18611
law 19128
subst 18730 18555 18617 19127 19129
subst 18616 18619 18602 18728 19130
+ 18608 1
= 18609 19132
refl 18607
law 19134
subst 19133 18553 18556 1860 19135
subst 18610 18611 18602 19131 19136
+ 18589 1
* 14262 19138
+ 18608 18706
= 19139 19140
* 18577 8
+ 18578 18712
= 19142 19143
all 19144
spec 74 10491 1860
spec 19145 18597 19146
spec 19141 1 19147
subst 18605 18607 18602 19137 19148
mp 18603 18604 19149
intro 19150
mp 18595 18599 19151
intro 19152
mp 18586 1860 19153
intro 19154
gen 19155
mp 18559 18575 19156
intro 19157
dne 19158
mp 18552 1860 19159
intro 19160
gen 19161
mp 18493 18543 19162
intro 19163
dne 19164
mp 18490 1860 19165
intro 19166
gen 19167
mp 468 1860 19168
intro 19169
dne 19170
intro 19171
intro 19172
intro 19173
intro 19174
gen 19175
gen 19176
gen 19177
gen 19178
mp 491 18480 19179
intro 19180
* 2012 69
= 19182 1
* 117 83
* 117 69
* 132 19185
= 19186 1
* 117 16932
* 151 153
= 1 19189
spec 18811 70 18812
refl 440
law 19192
subst 19190 440 19188 19191 19193
= 19186 2018
= 19185 1
* 17 153
= 1 19197
= 19197 1
= 19197 70
refl 16932
law 19201
subst 19200 70 4317 4355 19202
subst 19199 18423 18287 18444 19203
subst 19198 16932 18287 19204 19202
* 17 64
= 18781 1
* 1 69
= 18790 59
refl 19208
law 19210
subst 19209 69 6379 6383 19211
* 4317 5
spec 18039 5 18040
* 70 5
= 18802 4317
refl 19215
law 19217
subst 19216 70 4317 4355 19218
= 1 18802
spec 18022 5 18049
subst 19220 19215 19206 19221 19218
subst 19207 19215 19213 19219 19222
subst 19207 19213 19208 19214 19223
subst 19207 19208 18287 19212 19224
= 19185 343
refl 83
law 19227
subst 19226 59 64 18015 19228
subst 19196 19206 18287 19225 19229
subst 19196 18287 16932 19205 19230
refl 19184
law 19232
subst 19195 83 16932 19231 19233
subst 19187 19188 440 19194 19234
spec 17319 59 17322
subst 19183 19184 440 19235 19236
gen 19237
gen 19238
gen 19239
gen 19240
mp 445 19181 19241
intro 19242
spec 427 1 1860
mp 334 19244 1860
* 173 1
* 17 17930
s 19247
= 19246 19248
imp 19249 89
all 19250
imp 19251 89
s 59
* 6 19253
= 19254 431
spec 19250 19253 1860
s 64
* 198 19257
* 1 1
* 1 19259
s 19260
= 19258 19261
subst 958 5 198 1860 5361
* 6 5
s 19264
* 269 19265
= 19266 1
+ 19259 19260
+ 19259 19268
+ 19259 19269
+ 1 19270
+ 1 19271
+ 1 19272
+ 51 19273
+ 51 19274
* 198 198
* 198 19276
s 19277
* 6 6
* 6 19279
s 19280
= 1 19281
= 19281 1
+ 19274 51
+ 429 430
+ 429 19285
+ 429 19286
+ 5 19287
+ 5 19288
+ 5 19289
+ 51 19290
+ 19291 51
= 19292 1
+ 19273 51
+ 51 19294
+ 19290 51
+ 51 19296
= 19297 221
= 19296 1
+ 51 19272
+ 1 19300
spec 5691 19272 5693
+ 19272 51
+ 1 19303
+ 19289 51
+ 5 19305
= 19306 8
= 19305 1
+ 51 19271
+ 1 19309
spec 5691 19271 5693
+ 19271 51
+ 1 19312
+ 19288 51
+ 5 19314
= 19315 8
= 19314 1
+ 51 19270
+ 1 19318
spec 5691 19270 5693
+ 19270 51
+ 1 19321
+ 19287 51
+ 5 19323
= 19324 8
= 19323 1
+ 51 19269
+ 19259 19327
+ 429 221
+ 429 1
+ 51 19330
= 19329 19331
+ 17930 8
+ 17930 1
+ 5 19334
= 19333 19335
all 19336
spec 34 19259 1860
spec 19337 51 19338
spec 19332 19269 19339
+ 19269 51
+ 19259 19341
+ 19286 51
+ 429 19343
= 19344 19330
= 19343 1
+ 51 19268
+ 19259 19347
spec 19332 19268 19339
+ 19268 51
+ 19259 19350
+ 19285 51
+ 429 19352
= 19353 19330
= 19352 1
+ 51 19260
+ 19259 19356
spec 19332 19260 19339
+ 19260 51
+ 19259 19359
+ 430 51
+ 429 19361
= 19362 19330
+ 430 1
+ 1 430
= 19364 19365
spec 15 19260 1860
spec 19366 51 19367
refl 19360
law 19369
subst 19363 19359 19356 19368 19370
+ 19285 1
+ 429 19364
= 19372 19373
+ 17930 5
+ 19375 1
= 19376 19333
all 19377
spec 23 19259 1860
spec 19378 19260 19379
spec 19374 51 19380
subst 19355 19360 19357 19371 19381
subst 19355 19357 19347 19358 19382
refl 19351
law 19384
subst 19354 19350 19347 19383 19385
+ 19286 1
+ 429 19372
= 19387 19388
spec 19378 19268 19379
spec 19389 51 19390
subst 19346 19351 19348 19386 19391
subst 19346 19348 19327 19349 19392
refl 19342
law 19394
subst 19345 19341 19327 19393 19395
+ 19287 1
+ 429 19387
= 19397 19398
spec 19378 19269 19379
spec 19399 51 19400
subst 19326 19342 19328 19396 19401
subst 19326 19328 19318 19340 19402
refl 19322
law 19404
subst 19325 19321 19318 19403 19405
+ 19288 1
+ 5 19397
= 19407 19408
spec 22 19270 5704
spec 19409 51 19410
subst 19317 19322 19319 19406 19411
subst 19317 19319 19309 19320 19412
refl 19313
law 19414
subst 19316 19312 19309 19413 19415
+ 19289 1
+ 5 19407
= 19417 19418
spec 22 19271 5704
spec 19419 51 19420
subst 19308 19313 19310 19416 19421
subst 19308 19310 19300 19311 19422
refl 19304
law 19424
subst 19307 19303 19300 19423 19425
+ 19290 1
+ 5 19417
= 19427 19428
spec 22 19272 5704
spec 19429 51 19430
subst 19299 19304 19301 19426 19431
subst 19299 19301 19274 19302 19432
refl 19295
law 19434
subst 19298 19294 19274 19433 19435
+ 19291 1
+ 51 19427
= 19437 19438
spec 8385 19273 8386
spec 19439 51 19440
subst 19293 19295 19275 19436 19441
s 19274
= 1 19292
+ 19274 0
s 19445
+ 19291 0
s 19447
= 19448 198
add0 19274
law 19450
refl 19446
law 19452
subst 19449 19445 19274 19451 19453
addS 19274 0
law 19455
subst 19293 19446 19443 19454 19456
refl 19284
law 19458
subst 19444 19284 19443 19457 19459
= 19281 198
= 19280 1
+ 1 19259
+ 1 19463
+ 51 19464
* 221 19465
+ 5 429
+ 5 19467
+ 51 19468
* 4168 19469
= 19470 1
+ 1 19269
+ 19465 19472
+ 5 19286
+ 19469 19474
= 19475 1
+ 19464 19472
+ 51 19477
+ 19468 19474
+ 51 19479
= 19480 221
= 19479 1
+ 19463 19472
+ 1 19483
+ 19467 19474
+ 5 19485
= 19486 8
= 19485 1
+ 19259 19472
+ 1 19489
+ 429 19474
+ 5 19491
= 19492 8
+ 429 8
+ 5 19330
= 19494 19495
spec 19337 1 19338
spec 19496 19269 19497
refl 19490
law 19499
subst 19493 19489 19271 19498 19500
+ 19467 1
= 19502 19495
spec 22 19259 5704
spec 19503 19472 19504
subst 19488 19490 19272 19501 19505
refl 19484
law 19507
subst 19487 19483 19272 19506 19508
+ 19468 1
+ 5 19502
= 19510 19511
spec 22 19463 5704
spec 19512 19472 19513
subst 19482 19484 19273 19509 19514
refl 19478
law 19516
subst 19481 19477 19273 19515 19517
+ 19469 1
+ 51 19510
= 19519 19520
spec 8385 19464 8386
spec 19521 19472 19522
subst 19476 19478 19274 19518 19523
* 51 19465
* 1 19465
+ 19525 19526
* 51 19469
* 5 19469
+ 19528 19529
= 19530 1
+ 19465 19526
+ 19469 19529
= 19533 19519
= 19529 1
* 1 19464
+ 52 19536
* 5 19468
+ 16046 19538
= 19539 1
+ 1 19536
+ 5 19538
= 19542 8
= 19538 1
* 1 19463
+ 19259 19545
* 5 19467
+ 429 19547
= 19548 19330
* 5 8
+ 429 59
= 19550 19551
spec 73 1 16097
spec 19552 19259 19553
refl 19546
law 19555
subst 19549 19545 19268 19554 19556
spec 19552 19463 19553
subst 19544 19546 19269 19557 19558
refl 19541
law 19560
subst 19543 19536 19269 19559 19561
+ 1 19538
= 19539 19563
refl 19537
law 19565
subst 19564 52 1 16105 19566
subst 19540 19541 19472 19562 19567
spec 16112 19464 16113
subst 19535 19537 19472 19568 19569
refl 19532
law 19571
subst 19534 19526 19472 19570 19572
+ 1 19529
= 19530 19574
= 19528 1
* 51 19464
+ 18092 19577
* 51 19468
+ 18092 19579
= 19580 1
+ 51 19577
+ 51 19579
= 19583 221
= 19579 1
* 51 19463
+ 55 19586
* 51 19467
+ 222 19588
= 19589 1
+ 1 19586
+ 5 19588
= 19592 8
= 19588 1
* 51 19259
+ 55 19595
* 51 429
+ 222 19597
= 19598 1
+ 1 19595
+ 5 19597
= 19601 8
spec 56 19259 1860
refl 19600
law 19604
subst 19602 19595 19259 19603 19605
+ 1 19597
= 19598 19607
refl 19596
law 19609
subst 19608 55 1 16558 19610
subst 19599 19600 19463 19606 19611
spec 17416 1 17417
spec 17415 19259 19613
subst 19594 19596 19463 19612 19614
refl 19591
law 19616
subst 19593 19586 19463 19615 19617
+ 1 19588
= 19589 19619
refl 19587
law 19621
subst 19620 55 1 16558 19622
subst 19590 19591 19464 19618 19623
spec 17415 19463 19613
subst 19585 19587 19464 19624 19625
refl 19582
law 19627
subst 19584 19577 19464 19626 19628
+ 1 19579
= 19580 19630
refl 19578
law 19632
subst 19631 18092 51 18107 19633
subst 19581 19582 19465 19629 19634
spec 18114 19464 18115
subst 19576 19578 19465 19635 19636
refl 19527
law 19638
subst 19575 19525 19465 19637 19639
subst 19531 19532 19473 19573 19640
spec 16205 1 16206
spec 16204 19465 19642
subst 19471 19527 19473 19641 19643
subst 19471 19473 19274 19524 19644
* 221 19276
* 4168 19279
= 19647 16202
= 19279 1
* 221 221
* 4168 4168
= 19651 1
+ 221 19463
spec 8384 19463 18530
* 1 221
+ 18112 19655
* 51 4168
* 5 4168
+ 19657 19658
= 19659 1
+ 221 19655
+ 4168 19658
= 19662 8383
= 19658 1
+ 52 19259
+ 16046 429
+ 1 429
= 19666 19667
refl 19665
law 19669
subst 19668 52 1 16105 19670
spec 16112 1 16113
subst 19664 19665 19463 19671 19672
refl 19661
law 19674
subst 19663 19655 19463 19673 19675
+ 1 19658
= 19659 19677
= 19657 1
+ 18092 222
= 19680 1
+ 51 55
+ 51 222
= 19683 221
refl 19682
law 19685
subst 19684 55 1 16558 19686
+ 1 222
= 19680 19688
refl 18113
law 19690
subst 19689 18092 51 18107 19691
subst 19681 19682 221 19687 19692
spec 18114 1 18115
subst 19679 18113 221 19693 19694
refl 19656
law 19696
subst 19678 18112 221 19695 19697
subst 19660 19661 19653 19676 19698
spec 16204 221 19642
subst 19652 19656 19653 19699 19700
subst 19652 19653 19465 19654 19701
* 221 198
* 4168 6
= 19704 16202
refl 19703
law 19706
subst 19705 198 221 4228 19707
* 1 6
= 19279 19709
refl 19276
law 19711
subst 19710 198 221 4228 19712
subst 19649 19703 19650 19708 19713
subst 19649 19650 19465 19702 19714
refl 19646
law 19716
subst 19648 19276 19465 19715 19717
* 1 19279
= 19280 19719
refl 19277
law 19721
subst 19720 198 221 4228 19722
subst 19462 19646 19466 19718 19723
subst 19462 19466 19274 19645 19724
refl 19278
law 19726
subst 19461 19277 19274 19725 19727
subst 19283 19443 19284 19460 19728
subst 19283 19284 19275 19442 19729
subst 19282 19278 19275 19730 19727
+ 51 221
+ 51 19463
* 19732 19733
+ 51 4168
+ 51 19467
* 19735 19736
= 19737 1
+ 1 19472
+ 51 19739
+ 19733 19740
+ 5 19474
+ 51 19742
+ 19736 19743
= 19744 1
+ 19463 19740
+ 51 19746
+ 19467 19743
+ 51 19748
= 19749 221
= 19748 1
+ 19259 19740
+ 1 19752
+ 429 19743
+ 5 19754
= 19755 8
= 19754 1
+ 19259 19739
+ 51 19758
+ 429 19742
+ 51 19760
= 19761 221
= 19760 1
spec 19496 19472 19497
subst 19763 19490 19272 19501 19764
refl 19759
law 19766
subst 19762 19758 19272 19765 19767
spec 19332 19739 19339
subst 19757 19759 19300 19768 19769
refl 19753
law 19771
subst 19756 19752 19300 19770 19772
spec 19503 19740 19504
subst 19751 19753 19301 19773 19774
subst 19751 19301 19274 19302 19775
refl 19747
law 19777
subst 19750 19746 19274 19776 19778
+ 19736 1
+ 51 19502
= 19780 19781
spec 8385 19463 8386
spec 19782 19740 19783
subst 19745 19747 19275 19779 19784
* 51 19733
* 221 19733
+ 19786 19787
* 51 19736
* 4168 19736
+ 19789 19790
= 19791 1
+ 19733 19787
+ 19736 19790
= 19794 19780
= 19790 1
+ 1 19268
+ 19733 19797
+ 5 19285
+ 19736 19799
= 19800 1
+ 19463 19797
+ 51 19802
+ 19467 19799
+ 51 19804
= 19805 221
= 19804 1
+ 19259 19797
+ 1 19808
+ 429 19799
+ 5 19810
= 19811 8
spec 19496 19268 19497
refl 19809
law 19814
subst 19812 19808 19472 19813 19815
spec 19503 19797 19504
subst 19807 19809 19739 19816 19817
refl 19803
law 19819
subst 19806 19802 19739 19818 19820
spec 19782 19797 19783
subst 19801 19803 19740 19821 19822
* 1 19733
+ 19786 19824
* 5 19736
+ 19789 19826
= 19827 1
+ 19733 19824
+ 19736 19826
= 19830 19780
= 19826 1
+ 52 19545
+ 16046 19547
= 19834 1
+ 1 19545
+ 5 19547
= 19837 8
refl 19836
law 19839
subst 19838 19545 19268 19554 19840
+ 1 19547
= 19834 19842
refl 19833
law 19844
subst 19843 52 1 16105 19845
subst 19835 19836 19797 19841 19846
spec 16112 19463 16113
subst 19832 19833 19797 19847 19848
refl 19829
law 19850
subst 19831 19824 19797 19849 19851
+ 1 19826
= 19827 19853
= 19789 1
+ 18092 19586
+ 18092 19588
= 19857 1
+ 51 19586
+ 51 19588
= 19860 221
refl 19859
law 19862
subst 19861 19586 19463 19615 19863
= 19857 19619
refl 19856
law 19866
subst 19865 18092 51 18107 19867
subst 19858 19859 19733 19864 19868
spec 18114 19463 18115
subst 19855 19856 19733 19869 19870
refl 19825
law 19872
subst 19854 19786 19733 19871 19873
subst 19828 19829 19798 19852 19874
spec 16204 19733 19642
subst 19796 19825 19798 19875 19876
subst 19796 19798 19740 19823 19877
refl 19793
law 19879
subst 19795 19787 19740 19878 19880
+ 1 19790
= 19791 19882
refl 19788
law 19884
subst 19883 19786 19733 19871 19885
subst 19792 19793 19741 19881 19886
* 19735 1
+ 55 16202
= 19888 19889
spec 16205 221 16206
spec 19890 19733 19891
subst 19738 19788 19741 19887 19892
subst 19738 19741 19275 19785 19893
* 198 1
s 19895
* 19732 19896
* 19735 19265
= 19898 19888
= 19265 1
+ 19463 51
+ 19467 51
= 19902 1
+ 51 19259
+ 1 19904
spec 5691 19259 5693
+ 19259 51
+ 1 19907
+ 429 51
+ 5 19909
= 19910 8
= 19330 19667
spec 15 19259 1860
spec 19912 51 19913
refl 19908
law 19915
subst 19911 19907 19904 19914 19916
spec 19503 51 19504
subst 19903 19908 19905 19917 19918
subst 19903 19905 19733 19906 19919
s 19463
= 1 19902
+ 19463 0
s 19923
+ 19467 0
s 19925
= 19926 198
add0 19463
law 19928
refl 19924
law 19930
subst 19927 19923 19463 19929 19931
addS 19463 0
law 19933
subst 19903 19924 19921 19932 19934
refl 19901
law 19936
subst 19922 19901 19921 19935 19937
= 19265 198
= 19264 1
* 221 1
* 4168 5
= 19942 1
+ 55 19259
+ 222 429
= 19945 19667
refl 19944
law 19947
subst 19946 55 1 16558 19948
spec 16204 1 19642
subst 19943 19944 19463 19949 19950
= 19264 64
refl 19895
law 19953
subst 19952 198 221 4228 19954
subst 19940 19941 19463 19951 19955
refl 19896
law 19957
subst 19939 19895 19463 19956 19958
subst 19900 19921 19901 19938 19959
subst 19900 19901 19733 19920 19960
refl 19897
law 19962
subst 19899 19896 19733 19961 19963
* 1 19265
= 19266 19965
s 198
= 269 1
+ 221 51
+ 4168 51
= 19970 1
+ 51 4209
+ 51 4212
= 19973 221
refl 19972
law 19975
subst 19974 4209 221 4211 19976
spec 8384 51 18530
subst 19971 19972 19732 19977 19978
s 221
= 1 19970
+ 221 0
s 19982
+ 4168 0
s 19984
= 19985 198
add0 221
law 19987
refl 19983
law 19989
subst 19986 19982 221 19988 19990
addS 221 0
law 19992
subst 19971 19983 19980 19991 19993
refl 19969
law 19995
subst 19981 19969 19980 19994 19996
= 269 198
refl 19967
law 19999
subst 19998 198 221 4228 20000
subst 19968 19980 19969 19997 20001
subst 19968 19969 19732 19979 20002
* 19967 19896
refl 20004
law 20005
subst 19966 19967 19732 20003 20006
subst 19267 19897 19734 19964 20007
subst 19267 19734 19275 19894 20008
subst 19267 19275 19278 19731 20009
subst 19262 198 5 19263 20010
mp 19255 19256 20011
intro 20012
mp 19252 1860 20013
intro 20014
gen 20015
mp 201 19245 20016
intro 20017
dne 20018
intro 20019
gen 20020
mp 437 19243 20021
intro 20022
spec 203 1 1860
imp 334 3449
spec 194 0 1860
spec 20025 1 20026
mp 334 20027 1860
subst 1283 1 0 1860 7006
mp 3448 20028 20029
intro 20030
mp 197 20024 20031
intro 20032
gen 20033
mp 428 20023 20034
intro 20035
imp 415 89
all 20037
= 14653 17
imp 20039 89
all 20040
imp 20041 89
imp 20042 89
imp 701 20043
imp 20044 89
imp 20045 89
all 20046
imp 20047 89
* 198 5
spec 405 20049 1860
spec 20048 17 20050
imp 709 89
all 20052
imp 20053 89
spec 20052 1 1860
imp 14660 709
* 471 1
+ 20057 5
= 20058 256
imp 20059 89
all 20060
imp 20061 89
imp 20062 89
imp 10131 20063
imp 20064 89
imp 20065 10140
all 20066
= 408 604
imp 20068 89
all 20069
imp 20070 89
imp 20071 89
imp 246 20072
imp 20073 89
= 604 248
imp 20075 89
all 20076
imp 20077 89
imp 20078 89
imp 246 20079
imp 20080 89
imp 20074 20081
all 20082
all 20083
spec 419 117 1860
spec 20084 17 20085
spec 20067 5 20086
spec 20056 1 20087
mp 415 20088 1860
mp 255 20055 20089
intro 20090
mp 20054 1860 20091
intro 20092
gen 20093
mp 20038 20051 20094
intro 20095
dne 20096
gen 20097
gen 20098
gen 20099
mp 426 20036 20100
intro 20101
mp 414 1860 14799
intro 20103
dne 20104
mp 246 1860 20105
mp 412 1860 1860
intro 20107
intro 20108
mp 414 1860 20109
intro 20110
dne 20111
spec 550 1 1860
= 454 1
= 1 14812
subst 20115 408 132 1860 14822
subst 20114 408 248 14823 20116
mp 249 20113 20117
intro 20118
mp 552 1860 20119
intro 20120
gen 20121
mp 411 20112 20122
intro 20123
dne 20124
mp 252 20106 20125
intro 20126
intro 20127
gen 20128
gen 20129
gen 20130
gen 20131
mp 420 20102 20132
intro 20133
= 394 173
imp 20135 89
all 20136
imp 20137 89
imp 20138 89
imp 392 20139
imp 20140 89
imp 20141 89
all 20142
imp 20143 89
imp 404 20144
all 20145
= 7 173
imp 20147 89
all 20148
imp 20149 89
+ 19246 5
= 20151 0
imp 20152 89
all 20153
imp 20154 89
imp 20155 89
imp 20150 20156
imp 20157 89
imp 20158 89
all 20159
imp 20160 89
ind 404
+ 58 0
= 20163 0
imp 20164 89
all 20165
imp 20166 89
imp 20167 89
imp 325 20168
imp 20169 89
spec 20159 0 1860
mp 325 1860 18495
* 198 0
+ 20173 0
= 20174 0
spec 20165 0 1860
* 6 0
+ 20177 0
= 20178 1
mul0 198
law 20180
add0 20173
law 20182
subst 20179 20173 0 20181 20183
mp 20175 20176 20184
intro 20185
mp 20167 20172 20186
intro 20187
mp 20170 20171 20188
intro 20189
mp 20161 20162 20190
+ 656 5
= 20192 388
imp 20193 89
all 20194
imp 20195 89
imp 20196 89
imp 17603 20197
imp 20198 89
imp 20199 89
all 20200
imp 20201 89
mp 398 1860 1860
intro 20203
intro 20204
mp 400 1860 20205
intro 20206
dne 20207
+ 14859 5
= 20209 646
imp 20210 89
all 20211
imp 20212 89
imp 20213 89
imp 17690 20214
imp 20215 89
imp 20216 89
all 20217
imp 20218 89
= 6 388
imp 20220 89
= 10415 646
imp 20222 89
all 20223
imp 20224 89
+ 656 173
= 20226 388
imp 20227 89
all 20228
imp 20229 89
imp 20230 89
imp 20225 20231
imp 20232 89
spec 20217 6 1860
imp 6516 89
= 916 5
imp 20236 89
all 20237
imp 20238 89
imp 20235 20239
imp 9498 20240
spec 215 6 1860
spec 20241 388 20242
mp 14019 20243 1860
mp 20221 20244 1860
mp 20225 1860 20245
+ 393 6
= 20247 173
spec 20228 1 1860
+ 653 173
= 20250 1
s 394
s 14844
= 20253 198
refl 20252
law 20255
subst 20254 394 17 1860 20256
addS 393 5
law 20258
subst 20251 20252 173 20257 20259
mp 20248 20249 20260
intro 20261
mp 20230 20246 20262
intro 20263
mp 20233 20234 20264
intro 20265
mp 20219 1860 20266
intro 20267
+ 656 0
= 20269 388
imp 20270 89
all 20271
imp 20272 89
imp 20273 89
imp 15578 20274
imp 20275 89
spec 20217 0 1860
spec 325 117 1860
mp 15578 1860 20278
* 388 198
+ 20280 0
= 20281 173
spec 20271 198 1860
+ 15282 0
= 20284 1
+ 393 388
= 15127 1
+ 64 1
+ 64 173
= 20288 20289
= 1 646
subst 7428 6 388 1860 11706
subst 20291 388 6 20292 6404
+ 58 6
refl 20294
law 20295
subst 20290 6 388 20293 20296
subst 20287 20247 173 20260 20297
mulS 388 1
law 20299
add0 20280
law 20301
subst 20285 20280 20286 20300 20302
subst 20285 20286 173 20298 20303
mp 20282 20283 20304
intro 20305
mp 20273 20279 20306
intro 20307
mp 20276 20277 20308
intro 20309
mp 20219 1860 20310
intro 20311
mp 20221 20268 20312
intro 20313
dne 20314
mp 20219 1860 20315
intro 20316
gen 20317
mp 397 20208 20318
intro 20319
dne 20320
intro 20321
mp 400 1860 15017
intro 20323
dne 20324
mp 392 20322 20325
mp 20202 1860 20326
intro 20327
gen 20328
mp 403 1860 20329
intro 20330
dne 20331
intro 20332
gen 20333
mp 20146 20191 20334
gen 20335
mp 406 20134 20336
intro 20337
= 8 388
imp 20339 89
all 20340
imp 20341 89
imp 20342 373
imp 334 20343
all 20344
imp 20345 377
imp 20346 89
imp 20347 89
imp 334 20348
imp 20349 89
imp 20350 89
all 20351
imp 20352 89
imp 385 20353
all 20354
imp 1627 373
imp 334 20356
all 20357
imp 20358 205
imp 20359 89
imp 20360 89
imp 334 20361
imp 20362 89
imp 20363 89
all 20364
imp 20365 89
ind 385
= 59 173
imp 20368 89
all 20369
imp 20370 89
imp 1627 20371
imp 334 20372
all 20373
imp 107 89
imp 20374 20375
imp 20376 89
imp 20377 89
imp 325 20378
imp 20379 89
spec 20364 198 1860
= 221 0
imp 20382 89
all 20383
imp 20384 89
spec 186 0 1860
imp 113 334
imp 330 20387
all 20388
spec 130 51 1860
spec 20389 1 20390
spec 20388 0 20391
mp 334 20392 1860
mp 1627 20393 1860
mp 20385 20386 20394
intro 20395
dne 20396
intro 20397
intro 20398
gen 20399
mp 20374 1860 20400
mp 107 20401 9482
intro 20402
mp 20377 20172 20403
intro 20404
mp 20380 20381 20405
intro 20406
mp 20366 20367 20407
= 8 646
imp 20409 89
all 20410
imp 20411 89
imp 20412 373
imp 334 20413
all 20414
imp 720 89
imp 20415 20416
imp 20417 89
imp 20418 89
imp 334 20419
imp 20420 89
imp 20421 89
all 20422
imp 20423 89
* 5 173
= 221 20425
imp 20426 89
all 20427
imp 20428 89
* 17 388
= 59 20430
imp 20431 89
all 20432
imp 20433 89
imp 20342 20434
imp 334 20435
all 20436
= 118 20425
imp 20438 89
all 20439
imp 20440 89
imp 20441 89
imp 20437 20442
imp 20443 89
imp 20444 89
imp 20429 20445
imp 20446 89
spec 20422 19709 1860
= 221 173
imp 20449 89
all 20450
imp 20451 89
spec 341 1 1860
spec 340 6 20453
mp 334 20454 1860
spec 325 5 1860
mp 20452 20455 20456
mp 20429 1860 20457
imp 7428 89
= 70 153
imp 20460 89
all 20461
imp 20462 89
imp 8569 20463
spec 354 1 1860
spec 353 5 20465
spec 20464 173 20466
imp 453 264
imp 334 20468
spec 20469 1 1860
mp 334 20470 1860
spec 356 17 17812
spec 214 173 15379
mp 20342 20473 1860
mp 20459 20474 1860
mp 392 20472 20475
mp 369 20471 20476
mp 373 20467 20477
mp 20434 1860 20478
intro 20479
= 64 20425
spec 20432 5 1860
= 4317 20430
subst 1283 1 173 1860 7006
* 1 388
= 393 20485
spec 66 173 1860
spec 20486 5 20487
subst 20483 173 1 20484 20488
mp 20481 20482 20489
intro 20490
mp 20434 1860 20491
intro 20492
mp 20459 20480 20493
intro 20494
dne 20495
intro 20496
intro 20497
gen 20498
mp 20437 1860 20499
= 8 20425
imp 20501 89
all 20502
imp 20503 89
spec 8650 1 8651
spec 15533 19709 20505
mp 126 20506 1860
spec 364 1 1860
spec 363 6 20508
mp 20452 20509 20456
mp 20504 20507 20510
mp 20441 20500 20511
intro 20512
mp 20444 20458 20513
intro 20514
mp 20447 20448 20515
intro 20516
intro 20517
mp 126 1860 1860
intro 20519
intro 20520
mp 378 1860 20521
intro 20522
dne 20523
mp 126 20518 20524
intro 20525
mp 376 1860 1860
intro 20527
intro 20528
mp 378 1860 20529
intro 20530
dne 20531
mp 376 20526 20532
intro 20533
mp 379 1860 1860
intro 20535
intro 20536
mp 381 1860 20537
intro 20538
dne 20539
mp 379 20534 20540
intro 20541
mp 381 1860 13980
intro 20543
dne 20544
mp 334 20542 20545
intro 20546
mp 382 20547 1860
mp 20424 1860 20548
intro 20549
gen 20550
mp 384 1860 20551
intro 20552
dne 20553
intro 20554
gen 20555
mp 20355 20408 20556
gen 20557
mp 387 20338 20558
intro 20559
+ 4345 1
= 20561 69
imp 20562 89
all 20563
imp 20564 89
= 25 4345
imp 20566 89
all 20567
imp 20568 89
= 118 2009
imp 20570 89
all 20571
imp 20572 89
+ 2009 1
= 20574 5
imp 20575 89
all 20576
imp 20577 89
imp 20578 126
imp 20573 20579
spec 15534 16046 15535
spec 20580 59 20581
= 5 16046
spec 9002 16046 9003
= 1 4345
refl 16046
law 20586
subst 20585 16046 5 16071 20587
mp 20583 20584 20588
mp 20569 20582 20589
= 20574 153
imp 20591 89
all 20592
imp 20593 89
imp 334 20594
imp 17625 20595
= 152 4370
imp 20597 89
all 20598
imp 20599 89
imp 113 20600
imp 9417 20601
all 20602
= 1863 117
imp 20604 89
all 20605
imp 20606 89
= 6094 153
imp 20608 89
all 20609
imp 20610 89
imp 113 20611
imp 20607 20612
all 20613
all 20614
spec 162 5 1860
spec 20615 5 20616
spec 20603 51 20617
spec 20596 1 20618
mp 14011 20619 14013
mp 334 20620 1860
mp 20565 20590 20621
intro 20622
gen 20623
gen 20624
mp 365 20560 20625
intro 20626
+ 1864 1
= 20628 4212
imp 20629 89
all 20630
imp 20631 89
= 5441 18
imp 20633 89
all 20634
imp 20635 89
imp 20636 9142
all 20637
spec 171 5 1860
spec 20638 1 20639
spec 169 51 20640
= 174 4212
imp 20642 89
all 20643
imp 20644 89
= 20628 173
imp 20646 89
all 20647
imp 20648 89
+ 1945 1
= 20650 388
imp 20651 89
all 20652
imp 20653 89
= 20650 5
imp 20655 89
all 20656
imp 20657 89
imp 9498 20658
imp 20654 20659
+ 5429 1
= 20661 17
imp 20662 89
all 20663
imp 20664 89
= 20661 5
imp 20666 89
all 20667
imp 20668 89
imp 113 20669
imp 20665 20670
all 20671
spec 130 4212 1860
spec 20672 6 20673
spec 20660 4209 20674
= 4212 6
imp 6519 20658
spec 115 4212 1860
spec 20677 6 20678
subst 7428 6 4168 6530 11706
subst 6519 4168 6 20680 6517
mp 20676 20679 20681
mp 20649 20675 20682
= 7 4212
imp 20684 89
all 20685
imp 20686 89
= 750 173
imp 20688 89
all 20689
imp 20690 89
imp 191 9498
imp 20691 20692
spec 11496 198 11497
spec 20693 4209 20694
mp 178 20695 1860
= 198 4209
spec 9506 4209 9507
subst 4213 4209 221 4211 4226
subst 4208 221 4209 20699 4228
mp 20697 20698 20700
mp 20687 20696 20701
mp 20645 20683 20702
mp 20632 20641 20703
intro 20704
gen 20705
gen 20706
mp 358 20627 20707
intro 20708
= 2018 438
imp 20710 89
all 20711
imp 20712 89
* 117 64
= 20714 69
spec 20711 64 1860
* 132 6379
= 20717 1
* 343 5
* 4370 17
= 20720 4317
refl 20719
law 20722
subst 20721 343 17 1860 20723
= 1 20720
spec 17320 1 17321
spec 16862 5 20726
subst 20725 20719 20714 20727 20723
subst 20718 20719 69 20724 20728
mp 20715 20716 20729
intro 20730
mp 20713 1860 20731
intro 20732
gen 20733
mp 346 1860 20734
intro 20735
dne 20736
intro 20737
gen 20738
gen 20739
gen 20740
mp 355 20709 20741
intro 20742
+ 18092 1
= 20744 69
imp 20745 89
all 20746
imp 20747 89
= 221 18092
imp 20749 89
all 20750
imp 20751 89
= 20744 5
imp 20753 89
all 20754
imp 20755 89
imp 20756 334
imp 20752 20757
spec 20389 18092 20390
spec 20758 59 20759
= 51 18092
= 51 1
imp 20762 334
spec 115 51 1860
spec 20763 18092 20764
= 1 18092
refl 18092
law 20767
subst 20766 18092 51 18107 20768
mp 20761 20765 20769
mp 20752 20760 20770
= 20744 153
imp 20772 89
all 20773
imp 20774 89
imp 334 20775
imp 579 20776
= 15589 4370
imp 20778 89
all 20779
imp 20780 89
imp 113 20781
imp 449 20782
all 20783
spec 15604 5 15605
spec 20784 51 20785
spec 20777 1 20786
mp 330 20787 1860
mp 334 20788 1860
mp 20748 20771 20789
intro 20790
intro 20791
gen 20792
gen 20793
mp 342 20743 20794
intro 20795
imp 102 325
spec 180 0 1860
spec 20797 1 20798
mp 102 20799 6269
gen 20800
mp 326 20796 20801
intro 20802
imp 458 266
all 20804
imp 20805 11329
imp 20805 89
imp 20807 11337
imp 20808 89
imp 20806 20809
imp 20810 89
imp 11322 20811
imp 240 20812
all 20813
all 20814
imp 20815 11346
imp 20816 89
imp 20817 89
imp 11315 20818
imp 20819 89
imp 20820 89
all 20821
imp 20822 89
spec 318 0 1860
imp 872 11400
imp 873 11413
imp 20826 89
imp 20825 20827
imp 20828 89
imp 11385 20829
imp 240 20830
all 20831
all 20832
imp 20833 11422
imp 20834 89
imp 20835 89
imp 11370 20836
imp 20837 89
spec 20821 0 1860
mp 20833 1860 11509
mp 11370 20840 11473
intro 20841
mp 20835 11474 20842
intro 20843
mp 20838 20839 20844
intro 20845
mp 20823 20824 20846
intro 20847
gen 20848
mp 321 20803 20849
intro 20850
spec 11496 1 11497
spec 9500 5 20852
spec 10760 1 10761
mp 113 20854 1860
mp 192 20855 1860
mp 191 20853 20856
mp 209 20857 1860
mp 11478 11479 20858
intro 20859
dne 20860
intro 20861
intro 20862
gen 20863
gen 20864
mp 220 20851 20865
intro 20866
mp 197 20024 1860
spec 1476 1 1860
+ 646 5
= 20870 1
= 1 138
refl 140
law 20873
subst 20872 140 17 1860 20874
subst 1053 17 140 20875 5920
= 20870 133
+ 2001 1
+ 5422 5
= 20879 1
+ 5422 1
= 20881 5674
spec 8385 117 8386
spec 20882 1 20883
subst 20880 5425 5661 5672 20884
= 20870 13
refl 750
law 20887
subst 20886 388 2001 16992 20888
subst 20871 20878 5661 20885 20889
subst 20871 5661 5658 5684 20890
subst 20877 198 5 19263 20891
subst 20871 140 17 20876 20892
mp 8575 20869 20893
intro 20894
mp 1478 1860 20895
intro 20896
gen 20897
mp 201 20868 20898
intro 20899
dne 20900
mp 8578 1860 20901
intro 20902
= 117 118
subst 20904 0 1 20029 4983
subst 11783 25 5 1860 20905
mp 37 1860 20906
intro 20907
dne 20908
mp 8578 1860 20909
intro 20910
mp 197 20903 20911
intro 20912
dne 20913
mp 8578 1860 20914
intro 20915
gen 20916
mp 112 1860 20917
intro 20918
dne 20919
intro 20920
intro 20921
gen 20922
gen 20923
mp 216 20867 20924
intro 20925
imp 191 89
= 8 173
imp 20928 89
all 20929
imp 20930 89
imp 20927 20931
all 20932
imp 211 20933
all 20934
imp 102 89
imp 20936 1627
all 20937
ind 211
mp 102 1860 6269
intro 20940
dne 20941
intro 20942
gen 20943
mp 20938 20939 20944
= 25 388
imp 20946 89
all 20947
imp 20948 89
spec 179 17 9535
imp 20416 453
spec 20951 1 1860
= 647 6
imp 20953 89
all 20954
imp 20955 89
imp 720 20956
spec 180 17 1860
spec 20957 1 20958
mp 126 20959 1860
subst 8582 198 5 19263 20960
mp 8578 1860 20961
intro 20962
mp 377 20952 20963
mp 369 20950 20964
subst 20412 198 5 19263 20965
mp 20949 1860 20966
intro 20967
gen 20968
mp 201 20868 20969
intro 20970
dne 20971
mp 20931 1860 20972
intro 20973
spec 102 6 1860
subst 20342 0 1 20029 20975
mp 20931 1860 20976
intro 20977
mp 197 20974 20978
intro 20979
dne 20980
intro 20981
gen 20982
intro 20983
gen 20984
mp 20935 20945 20985
mp 212 20926 20986
intro 20987
= 198 0
imp 20989 89
= 6 198
imp 20991 89
all 20992
imp 20993 89
imp 20990 20994
imp 203 20995
all 20996
= 0 0
imp 20998 89
= 0 198
imp 21000 89
all 21001
imp 21002 89
imp 20999 21003
ind 203
mp 20998 1860 3457
intro 21006
dne 21007
intro 21008
mp 21004 21005 21009
spec 20992 1 1860
mp 9505 21011 9510
intro 21012
intro 21013
intro 21014
gen 21015
mp 20997 21010 21016
mp 204 20988 21017
intro 21018
mp 191 20853 1860
spec 114 5 9095
subst 958 5 1 1860 5361
mp 1283 21021 21022
mp 209 21020 21023
mp 11478 11479 21024
intro 21025
intro 21026
gen 21027
gen 21028
mp 195 21019 21029
intro 21030
nz 1
law 21032
+ 5 198
= 21034 4216
+ 1 6
= 21036 4087
= 6 0
imp 21037 21038
+ 1 173
= 21040 13
= 173 5
imp 21041 21042
all 21043
spec 46 198 1860
spec 21044 0 21045
spec 21039 5 21046
+ 17 6
= 21048 1
subst 18513 5 4216 5000 1860
+ 17 4168
= 21051 1
spec 8336 1 8337
subst 21052 5690 18510 18520 21053
= 21048 25
refl 21034
law 21056
subst 21055 198 221 4228 21057
subst 21049 5689 18510 21054 21058
subst 21049 18510 7 18528 21059
subst 21049 7 4216 21050 21060
mp 21035 21047 21061
mp 20989 21033 21062
mp 89 1860 21063
intro 21064
gen 21065
mp 184 1860 21066
intro 21067
dne 21068
intro 21069
gen 21070
mp 187 21031 21071
intro 21072
spec 20689 1 1860
= 6609 198
= 1 140
refl 25
law 21077
subst 21076 25 5 1860 21078
subst 958 5 25 21079 5361
= 6609 1
+ 51 42
s 25
= 1 6610
= 6610 1
+ 42 51
+ 5 117
+ 21087 51
= 21088 1
+ 1 1999
spec 5691 17 5693
+ 1 1864
+ 5 1945
= 21093 8
refl 21092
law 21095
subst 21094 1864 1999 2051 21096
+ 21087 1
= 21098 4332
spec 22 17 5704
spec 21099 51 21100
subst 21089 21092 21090 21097 21101
subst 21089 21090 21082 21091 21102
s 42
= 1 21088
+ 42 0
s 21106
+ 21087 0
s 21108
= 21109 198
add0 42
law 21111
refl 21107
law 21113
subst 21110 21106 42 21112 21114
addS 42 0
law 21116
subst 21089 21107 21104 21115 21117
refl 21086
law 21119
subst 21105 21086 21104 21118 21120
= 6610 198
spec 2049 1 2050
refl 21083
law 21124
subst 21122 25 42 21123 21125
subst 21085 21104 21086 21121 21126
subst 21085 21086 21082 21103 21127
subst 21084 21083 21082 21128 21125
+ 2001 5
= 21130 1
+ 51 140
= 21132 221
refl 8335
law 21134
subst 21133 25 42 21123 21135
= 20878 5425
spec 8385 17 8386
spec 21137 1 21138
subst 21131 8335 21082 21136 21139
= 6609 13
refl 174
law 21142
subst 21141 173 1999 2083 21143
subst 21081 8381 21082 21140 21144
subst 21081 21082 21083 21129 21145
subst 21075 25 5 21080 21146
mp 175 21074 21147
intro 21148
mp 20691 1860 21149
intro 21150
gen 21151
mp 112 1860 21152
intro 21153
dne 21154
intro 21155
gen 21156
gen 21157
mp 181 21073 21158
intro 21159
spec 135 1 1860
+ 118 5
= 21162 18
= 5441 118
= 3824 117
imp 21164 21165
= 13538 8
= 3826 5
imp 21167 21168
all 21169
spec 40 118 1860
spec 21170 17 21171
spec 21166 5 21172
+ 3824 17
= 21174 1
+ 1 21087
+ 138 5
= 1 21177
= 21177 1
+ 1557 5
= 21180 1
+ 5 2048
spec 32 117 16280
+ 17 3824
= 21184 25
refl 4332
law 21186
subst 21185 118 2048 5669 21187
= 1558 3815
spec 8353 117 8354
spec 21189 1 21190
subst 21181 4332 21182 21188 21191
subst 21181 21182 21176 21183 21192
= 21177 13
spec 2006 5 2007
refl 164
law 21196
subst 21194 140 21087 21195 21197
subst 21179 21098 21176 21193 21198
subst 21178 164 21176 21199 21197
+ 2048 5
+ 3812 17
= 21202 1
+ 1 140
+ 5 138
= 21205 8
refl 21204
law 21207
subst 21206 140 21087 21195 21208
spec 5703 5 5705
subst 21203 21204 21176 21209 21210
= 21174 42
refl 21162
law 21213
subst 21212 118 2048 5669 21214
subst 21175 21201 21176 21211 21215
subst 21175 21176 164 21200 21216
subst 21175 164 18 1860 21217
mp 21163 21173 21218
mp 119 21161 21219
intro 21220
mp 137 1860 21221
intro 21222
gen 21223
mp 167 1860 21224
intro 21225
dne 21226
intro 21227
gen 21228
gen 21229
gen 21230
mp 172 21160 21231
intro 21232
+ 1736 1
= 21234 151
imp 21235 89
all 21236
imp 21237 89
* 256 132
+ 21239 1
= 21240 1736
imp 21241 89
all 21242
imp 21243 89
+ 4326 2018
+ 1736 21245
= 21246 151
spec 21242 21245 1860
+ 16649 64
+ 21239 21249
= 21250 4352
= 1 2093
subst 21252 561 132 1860 2169
subst 12506 132 561 21253 14815
* 2093 5
+ 16649 21255
+ 21239 21256
* 2093 1
= 21257 21258
= 1 3824
subst 21260 118 17 1860 5513
subst 1053 17 118 21261 5920
= 21257 1
+ 4326 16755
+ 4179 21264
+ 64 21265
* 561 118
* 2093 3824
= 1 21268
= 21268 1
* 7714 2048
* 7679 3812
= 21272 1
+ 64 4326
+ 4179 16755
+ 21274 21275
+ 6379 16649
* 132 256
+ 15901 21278
+ 21277 21279
= 21280 1
+ 4326 21275
+ 64 21282
+ 16649 21279
+ 6379 21284
= 21285 6388
+ 16649 15928
+ 15901 17963
= 21287 21288
spec 18935 4179 18936
spec 21289 16755 21290
refl 21283
law 21292
subst 21286 21282 21265 21291 21293
+ 21277 1
+ 6379 17963
= 21295 21296
spec 16775 4326 16776
spec 21297 21275 21298
subst 21281 21283 21266 21294 21299
* 5 2048
* 454 2048
+ 21301 21302
* 17 3812
* 256 3812
+ 21304 21305
= 21306 1
+ 21274 21302
+ 21277 21305
= 21309 21295
= 21305 1
+ 2038 1736
+ 4197 21239
= 21313 1
+ 4179 1736
+ 15901 21239
= 21316 15928
spec 16486 117 16487
refl 21315
law 21319
subst 21317 1736 16755 21318 21320
+ 1 21239
= 21313 21322
refl 21312
law 21324
subst 21323 2038 4179 16488 21325
subst 21314 21315 21275 21321 21326
spec 6218 1 6219
spec 4200 117 21328
subst 21311 21312 21275 21327 21329
refl 21308
law 21331
subst 21310 21302 21275 21330 21332
+ 1 21305
= 21306 21334
= 21304 1
+ 59 4326
+ 69 16649
= 21338 18777
refl 21337
law 21340
subst 21339 59 64 18015 21341
spec 16062 1 16063
spec 72 117 21343
subst 21336 21337 21274 21342 21344
refl 21303
law 21346
subst 21335 21301 21274 21345 21347
subst 21307 21308 21276 21333 21348
* 7679 1
+ 70 4198
= 21350 21351
* 140 1
+ 343 59
= 21353 21354
all 21355
spec 80 5 1860
spec 21356 454 21357
spec 21352 2048 21358
subst 21273 21303 21276 21349 21359
subst 21273 21276 21266 21300 21360
* 7714 118
* 7679 3824
= 21363 21350
refl 21362
law 21365
subst 21364 118 2048 5669 21366
* 1 3824
= 21268 21368
spec 8344 5 8345
refl 21267
law 21371
subst 21369 561 7714 21370 21372
subst 21270 21362 21271 21367 21373
subst 21270 21271 21266 21361 21374
subst 21269 21267 21266 21375 21372
+ 4179 4326
+ 64 21377
+ 16755 21378
+ 15901 16649
+ 6379 21380
+ 21278 21381
= 21382 1
+ 16755 21377
+ 64 21384
+ 21278 21380
+ 6379 21386
= 21387 6388
= 21386 1
+ 16755 4326
+ 4179 21390
+ 21278 16649
+ 15901 21392
= 21393 15928
+ 21278 1
+ 1 21278
= 21395 21396
spec 15 16755 1860
spec 21397 4326 21398
refl 21391
law 21400
subst 21394 21390 21264 21399 21401
+ 21278 15928
+ 15901 21395
= 21403 21404
* 454 604
+ 21406 8
+ 21406 1
+ 5 21408
= 21407 21409
all 21410
spec 34 16755 1860
spec 21411 4179 21412
spec 21405 4326 21413
subst 21389 21391 21265 21402 21414
refl 21385
law 21416
subst 21388 21384 21265 21415 21417
+ 21278 6388
+ 6379 21395
= 21419 21420
spec 21411 64 21412
spec 21421 21377 21422
subst 21383 21385 21266 21418 21423
* 561 1
+ 4326 21425
+ 16755 21426
+ 21278 21256
= 21428 21395
= 21256 1
+ 64 4179
+ 4326 21431
+ 6379 15901
+ 16649 21433
= 21434 1
+ 4326 4179
+ 64 21436
+ 16649 15901
+ 6379 21438
= 21439 6388
spec 18778 4179 18779
refl 21437
law 21442
subst 21440 21436 21377 21441 21443
+ 16649 6388
= 21445 21296
spec 18935 64 18936
spec 21446 4179 21447
subst 21435 21437 21378 21444 21448
= 21256 17963
= 21255 1
* 7714 1
* 7679 5
= 21453 1
+ 59 2038
+ 69 4197
= 21456 1
+ 64 2038
+ 6379 4197
= 21459 6388
refl 21458
law 21461
subst 21460 2038 4179 16488 21462
= 21456 6185
refl 21455
law 21465
subst 21464 59 64 18015 21466
subst 21457 21458 21431 21463 21467
spec 21352 1 21358
subst 21454 21455 21431 21468 21469
= 21255 64
refl 21425
law 21472
subst 21471 561 7714 21370 21473
subst 21451 21452 21431 21470 21474
refl 21426
law 21476
subst 21450 21425 21431 21475 21477
subst 21430 21432 21378 21449 21478
refl 21427
law 21480
subst 21429 21426 21378 21479 21481
+ 1 21256
= 21257 21483
+ 1736 21426
refl 21485
law 21486
subst 21484 1736 16755 21318 21487
subst 21263 21427 21379 21482 21488
subst 21263 21379 21266 21424 21489
subst 21263 21266 21267 21376 21490
subst 21259 118 17 21262 21491
subst 21251 561 132 21254 21492
mp 21247 21248 21493
intro 21494
mp 21244 1860 21495
intro 21496
gen 21497
mp 121 1860 21498
intro 21499
dne 21500
mp 21238 1860 21501
intro 21502
gen 21503
mp 136 1860 21504
intro 21505
dne 21506
intro 21507
intro 21508
gen 21509
gen 21510
gen 21511
gen 21512
mp 163 21233 21513
intro 21514
+ 1680 1
= 21516 138
imp 21517 89
all 21518
imp 21519 89
+ 1340 1
= 21521 1680
imp 21522 89
all 21523
imp 21524 89
+ 1680 8
= 21526 138
spec 21523 8 1860
+ 1340 18
= 21529 2048
= 21529 2094
= 21529 1
+ 5 5419
+ 1 21533
+ 561 118
+ 2093 3824
= 1 21536
= 21536 1
+ 7714 2048
+ 7679 3812
= 21540 1
+ 1 5419
+ 5 21542
spec 32 5419 16280
+ 454 2048
+ 5 21545
+ 256 3812
+ 17 21547
= 21548 25
= 21547 1
+ 1 1680
+ 5 1340
= 21552 8
spec 8344 117 8345
refl 21551
law 21555
subst 21553 1680 5419 21554 21556
+ 604 8
= 21558 8496
all 21559
spec 34 454 1860
spec 21560 1 21561
spec 1991 117 21562
subst 21550 21551 21542 21557 21563
refl 21546
law 21565
subst 21549 21545 21542 21564 21566
spec 8351 2048 8355
subst 21541 21546 21543 21567 21568
subst 21541 21543 21534 21544 21569
+ 7714 118
+ 7679 3824
= 21572 7680
refl 21571
law 21574
subst 21573 118 2048 5669 21575
+ 1 3824
= 21536 21577
refl 21535
law 21579
subst 21578 561 7714 21370 21580
subst 21538 21571 21539 21576 21581
subst 21538 21539 21534 21570 21582
subst 21537 21535 21534 21583 21580
+ 5419 13
+ 7243 4318
= 21586 1
+ 1 7714
+ 117 21588
+ 5 7679
+ 132 21590
= 21591 1
+ 117 7714
+ 1 21593
+ 132 7679
+ 5 21595
= 21596 8
spec 3816 454 3822
refl 21594
law 21599
subst 21597 21593 21533 21598 21600
spec 4406 7714 16424
subst 21592 21594 21534 21601 21602
+ 454 13
+ 117 21604
+ 256 4318
+ 132 21606
= 21607 133
= 21606 1
+ 1 561
+ 5 2093
= 21611 8
refl 21610
law 21613
subst 21612 561 7714 21370 21614
spec 1991 5 21562
subst 21609 21610 21588 21615 21616
refl 21605
law 21618
subst 21608 21604 21588 21617 21619
+ 132 1944
= 7244 21621
spec 3837 454 3838
spec 21622 13 21623
subst 21587 21605 21589 21620 21624
subst 21587 21589 21534 21603 21625
+ 5419 8
+ 7243 18
= 21628 7244
refl 21627
law 21630
subst 21629 8 13 16226 21631
+ 1 18
= 21529 21633
refl 21526
law 21635
subst 21634 1680 5419 21554 21636
subst 21532 21627 21585 21632 21637
subst 21532 21585 21534 21626 21638
subst 21532 21534 21535 21584 21639
subst 21531 118 17 21262 21640
subst 21530 561 132 21254 21641
mp 21527 21528 21642
intro 21643
mp 21525 1860 21644
intro 21645
gen 21646
mp 121 1860 21647
intro 21648
dne 21649
mp 21520 1860 21650
intro 21651
gen 21652
mp 136 1860 21653
intro 21654
dne 21655
intro 21656
intro 21657
gen 21658
gen 21659
gen 21660
gen 21661
mp 150 21515 21662
intro 21663
= 4404 17
spec 20605 8 1860
+ 454 18
= 21667 1
= 21667 13
= 1 3826
subst 21670 3824 117 1860 13662
subst 7271 117 3824 21671 7673
+ 1 3812
+ 3826 5
= 1 21674
= 21674 1
+ 2484 5
= 21677 1
+ 5 2005
spec 32 132 16280
+ 17 561
= 21681 25
spec 1980 1 1981
refl 4405
law 21684
subst 21682 133 2005 21683 21685
= 2485 3876
spec 8353 132 8354
spec 21687 1 21688
subst 21678 4405 21679 21686 21689
subst 21678 21679 21673 21680 21690
= 21674 13
refl 5441
law 21693
subst 21692 3824 3812 3829 21694
subst 21676 5702 21673 21691 21695
subst 21675 5441 21673 21696 21694
+ 132 13
+ 454 4318
= 21699 1
+ 5 3826
= 21701 8
refl 21577
law 21703
subst 21702 3824 3812 3829 21704
spec 1992 1 1993
spec 3819 5 21706
subst 21700 21577 21673 21705 21707
= 21667 1863
refl 4404
law 21710
subst 21709 8 13 16226 21711
subst 21668 21698 21673 21708 21712
subst 21668 21673 5441 21697 21713
subst 21669 3824 117 21672 21714
subst 21668 118 17 21262 21715
mp 21665 21666 21716
intro 21717
mp 20607 1860 21718
intro 21719
gen 21720
mp 121 1860 21721
intro 21722
dne 21723
mp 9142 1860 21724
intro 21725
gen 21726
mp 121 1860 21727
intro 21728
dne 21729
intro 21730
intro 21731
gen 21732
gen 21733
gen 21734
mp 131 21664 21735
intro 21736
= 4216 1
spec 111 0 1860
= 2067 1
subst 21740 5 1 1860 4997
mp 21738 21739 21741
intro 21742
intro 21743
gen 21744
gen 21745
mp 116 21737 21746
intro 21747
= 4209 198
spec 105 51 1860
subst 1281 198 221 4228 9510
subst 4214 221 198 21751 4211
mp 21749 21750 21752
intro 21753
gen 21754
mp 108 21748 21755
intro 21756
spec 100 1 1860
spec 3 1 1860
mp 3 21758 21759
intro 21760
gen 21761
mp 103 21757 21762
intro 21763
= 4087 1
spec 95 0 1860
mp 21765 21766 4089
intro 21767
gen 21768
mp 98 21764 21769
intro 21770
* 1 0
= 21772 0
spec 90 0 1860
mul0 1
law 21775
mp 21773 21774 21776
intro 21777
gen 21778
mp 93 21771 21779
intro 21780
* 69 198
* 5 198
* 17 21783
= 21782 21784
imp 84 21785
all 21786
* 59 0
* 5 21772
= 21788 21789
ind 84
* 69 0
= 21792 1
= 4083 70
= 1 4081
refl 21772
law 21796
subst 21795 21772 0 21776 21797
refl 4081
law 21799
subst 21794 0 21772 21798 21800
= 1 4083
subst 21802 4081 0 4092 21800
subst 3448 4081 21789 21801 21803
mul0 59
law 21805
subst 21793 0 21789 21804 21806
mp 21790 21791 21807
* 438 6
= 21809 1
+ 82 69
* 438 5
+ 21812 438
= 21813 1
+ 83 69
+ 19185 438
= 21816 1
+ 59 5
* 17 21818
+ 69 17
* 117 21820
= 21821 343
= 1 1601
mulS 5 1
law 21824
refl 21783
law 21826
subst 21823 21783 21818 21825 21827
refl 21819
law 21829
subst 21822 21818 21783 21828 21830
= 1 21821
* 117 1589
+ 19185 343
= 21833 21834
spec 4373 59 4374
spec 21835 5 21836
subst 21832 21819 21815 21837 21830
subst 21817 21819 21784 21831 21838
= 21813 6506
refl 21811
law 21841
subst 21840 82 83 1860 21842
subst 21814 21815 21784 21839 21843
mulS 69 1
law 21845
subst 21810 21811 21784 21844 21846
intro 21847
gen 21848
mp 21787 21808 21849
gen 21850
gen 21851
mp 87 21781 21852
intro 21853
* 1369 5
= 21855 1
* 1 18
* 5 1369
= 21858 1
+ 4317 64
+ 4326 6379
= 21861 1
+ 70 64
+ 153 6379
= 21864 8629
spec 66 1 1860
spec 65 5 21866
refl 21863
law 21868
subst 21865 64 59 21867 21869
= 21861 6380
spec 65 17 21866
refl 21860
law 21873
subst 21871 4317 70 21872 21874
subst 21862 21863 77 21870 21875
* 5 118
+ 4326 59
= 21877 21878
spec 73 17 16097
spec 21879 5 21880
subst 21859 21860 77 21876 21881
* 1369 1
* 1 1369
= 21883 21884
spec 66 18 1860
spec 21885 1 21886
subst 21856 21857 77 21882 21887
gen 21888
gen 21889
gen 21890
mp 81 21854 21891
intro 21892
* 17 21034
+ 69 4312
= 21894 21895
imp 72 21896
all 21897
* 5 4087
+ 59 4081
= 21899 21900
ind 72
* 17 4216
= 21903 1
= 69 1
+ 59 0
+ 69 0
= 21907 1589
refl 21906
law 21909
subst 21908 0 4081 21803 21910
= 1 21907
add0 59
law 21913
subst 21912 21906 59 21914 21910
subst 21905 21906 21900 21911 21915
= 21903 70
refl 21899
law 21918
subst 21917 4087 1 4089 21919
subst 21904 59 21900 21916 21920
mp 21901 21902 21921
* 117 21048
= 21923 1
* 17 9
s 18
* 117 21926
= 21927 1
+ 68 17
* 117 18
+ 21930 117
= 21931 1
+ 71 17
+ 438 153
+ 21934 117
= 21935 1
+ 70 17
+ 69 21937
+ 153 117
+ 438 21939
= 21940 6447
= 1 4320
mulS 17 1
law 21943
subst 21942 4312 21937 21944 4381
refl 21938
law 21946
subst 21941 21937 4312 21945 21947
+ 21934 1
+ 438 8629
= 21949 21950
+ 2012 5
+ 21952 1
+ 2012 8
= 21953 21954
all 21955
spec 23 69 1860
spec 21956 70 21957
spec 21951 17 21958
subst 21936 21938 21895 21948 21959
= 21931 2048
refl 21929
law 21962
subst 21961 68 71 1860 21963
subst 21932 21933 21895 21960 21964
mulS 17 8
law 21966
subst 21928 21929 21895 21965 21967
= 21923 343
addS 5 1
law 21970
refl 21894
law 21972
subst 21969 21034 9 21971 21973
subst 21924 21925 21895 21968 21974
intro 21975
gen 21976
mp 21898 21922 21977
gen 21978
gen 21979
mp 75 21893 21980
intro 21981
= 21783 20049
imp 65 21983
all 21984
= 21772 48
ind 65
= 4081 1
* 0 5
= 1 21989
spec 49 1 1860
refl 48
law 21992
subst 21990 48 0 21991 21993
subst 21988 0 48 21994 21776
mp 21986 21987 21995
= 1601 1
= 21820 1
+ 64 5
* 6 17
= 1 22000
spec 62 1 1860
spec 61 5 22002
refl 20049
law 22004
subst 22001 20049 21999 22003 22005
= 21820 42
refl 21818
law 22008
subst 22007 59 64 1860 22009
subst 21998 21999 20049 22006 22010
subst 21997 21818 20049 22011 21825
intro 22012
gen 22013
mp 21985 21996 22014
gen 22015
mp 67 21982 22016
intro 22017
* 6 198
+ 21783 198
= 22019 22020
imp 61 22021
all 22022
+ 21772 0
= 20173 22024
ind 61
= 20177 1
+ 4081 0
= 1 22028
add0 21772
law 22030
refl 22024
law 22032
subst 22029 22024 21772 22031 22033
subst 3448 21772 22024 22034 21798
subst 22027 0 22024 22035 20181
mp 22025 22026 22036
* 173 6
= 22038 1
+ 18742 173
= 22040 1
+ 60 6
+ 69 5
+ 22043 173
= 22044 1
+ 60 5
s 22046
+ 22043 17
s 22048
= 22049 1
+ 21818 1
s 22051
+ 21820 5
s 22053
= 22054 1
+ 21818 198
+ 21820 6
= 22057 21036
refl 22056
law 22059
subst 22058 21818 21783 21828 22060
= 1 22057
addS 21818 1
law 22063
subst 22062 22056 22052 22064 22060
subst 22055 22056 22020 22061 22065
= 22049 198
+ 22043 1
+ 1589 5
= 22068 22069
+ 531 1
+ 6447 5
= 22071 22072
all 22073
spec 29 59 1860
spec 22074 1 22075
spec 22070 5 22076
refl 22047
law 22078
subst 22067 22046 22051 22077 22079
subst 22050 22052 22020 22066 22080
addS 60 5
law 22082
subst 22045 22047 22020 22081 22083
= 22040 21040
subst 22085 58 60 1860 20296
subst 22041 22042 22020 22084 22086
mulS 6 1
law 22088
subst 22039 20294 22020 22087 22089
intro 22090
gen 22091
mp 22023 22037 22092
gen 22093
mp 63 22018 22094
intro 22095
* 51 198
= 22097 198
imp 56 22098
all 22099
= 11356 0
ind 56
mp 22101 22102 11436
* 51 6
= 22104 1
+ 55 51
+ 222 51
= 22107 1
+ 55 0
s 22109
+ 222 0
s 22111
= 22112 1
s 55
= 223 198
refl 22114
law 22116
subst 22115 55 1 1860 22117
= 22112 198
add0 55
law 22120
refl 22110
law 22122
subst 22119 22109 55 22121 22123
subst 22113 22114 198 22118 22124
addS 55 0
law 22126
subst 22108 22110 198 22125 22127
mulS 51 1
law 22129
subst 22105 22106 198 22128 22130
intro 22131
gen 22132
mp 22100 22103 22133
mp 57 22096 22134
intro 22135
= 16046 1
+ 21772 1
+ 4081 5
= 22139 1
= 22139 13
refl 22138
law 22142
subst 22141 21772 0 21776 22143
subst 22140 2 1 21759 22144
mulS 1 0
law 22146
subst 22137 22138 1 22145 22147
gen 22148
mp 54 22136 22149
intro 22150
* 0 198
= 22152 0
imp 49 22153
all 22154
* 0 0
= 22156 0
ind 49
mul0 0
law 22159
mp 22157 22158 22160
* 0 6
= 22162 1
+ 48 0
+ 21989 0
= 22165 1
add0 48
law 22167
subst 22166 48 0 1860 22168
mulS 0 1
law 22170
subst 22163 22164 0 22169 22171
intro 22172
gen 22173
mp 22155 22161 22174
mp 50 22151 22175
intro 22176
= 118 25
imp 22178 11655
= 133 8
= 132 5
imp 22180 22181
all 22182
spec 40 17 1860
spec 22183 5 22184
spec 22179 1 22185
= 140 1
= 21087 1
spec 14 5 4210
subst 22188 13 8 22189 1860
subst 22187 42 8 22190 21123
mp 36 22186 22191
intro 22192
gen 22193
gen 22194
gen 22195
mp 47 22177 22196
intro 22197
+ 17 198
= 22199 21034
imp 22200 37
imp 38 22201
all 22202
= 4216 4087
imp 22204 109
ind 38
subst 21740 4087 1 4089 1860
subst 7086 4216 1 22207 5000
intro 22208
mp 22205 22206 22209
= 21083 9
inj 25 8
law 22212
+ 117 6
= 22214 1
subst 22215 21034 9 21971 1860
= 1 22214
addS 17 1
law 22218
refl 22199
law 22220
subst 22217 22199 21083 22219 22221
subst 21085 22199 9 22216 22222
mp 22211 22213 22223
mp 36 1860 22224
intro 22225
intro 22226
gen 22227
mp 22203 22210 22228
gen 22229
gen 22230
mp 41 22198 22231
intro 22232
+ 117 18
= 22234 1
+ 1369 5
= 22236 1
+ 4318 1
= 6814 16692
spec 8353 17 8354
spec 22239 1 22240
= 22236 13
refl 19
law 22243
subst 22242 18 4318 4397 22244
subst 22237 22238 31 22241 22245
= 1 22236
+ 1369 1
= 22248 16691
spec 5443 5 5444
spec 22249 1 22250
subst 22247 19 20 22251 22244
subst 22235 19 31 22246 22252
gen 22253
gen 22254
gen 22255
mp 35 22233 22256
intro 22257
+ 17 13
+ 140 17
= 1 22260
spec 5443 1 5444
spec 8352 5 22262
refl 26
law 22264
subst 22261 26 22259 22263 22265
= 22234 118
refl 20
law 22268
subst 22267 8 13 16226 22269
subst 22235 22259 26 22266 22270
subst 22237 20 26 22271 22251
gen 22272
gen 22273
gen 22274
mp 30 22258 22275
intro 22276
+ 18 198
+ 17 21034
= 22278 22279
imp 21 22280
all 22281
+ 8 0
+ 5 4087
= 22283 22284
ind 21
+ 18 0
= 22287 1
= 18 25
refl 4087
law 22290
subst 9094 4087 1 4089 22291
refl 8
law 22293
subst 22289 1 4087 22292 22294
add0 8
law 22296
subst 22288 8 22284 22295 22297
mp 22285 22286 22298
+ 1369 6
= 22300 1
s 19
s 22236
= 22303 1
s 20
s 22234
= 22306 1
+ 17 9
+ 117 21926
= 22309 118
= 1 21048
subst 22311 21034 9 21971 21057
refl 22308
law 22313
subst 22310 9 21034 22312 22314
= 1 22309
addS 17 8
law 22317
subst 22316 22308 22305 22318 22314
subst 22307 22308 22279 22315 22319
= 22303 198
refl 22302
law 22322
subst 22321 19 20 1860 22323
subst 22304 22305 22279 22320 22324
addS 18 1
law 22326
subst 22301 22302 22279 22325 22327
intro 22328
gen 22329
mp 22282 22299 22330
gen 22331
gen 22332
mp 24 22277 22333
intro 22334
= 21034 18505
imp 14 22336
all 22337
= 4087 2
ind 14
= 1 5936
refl 2
law 22342
subst 22341 2 1 21759 22343
subst 21738 1 2 22344 4089
mp 22339 22340 22345
= 21926 1
s 13
= 1 18508
spec 11 1 1860
spec 10 5 22350
subst 22349 18505 22348 22351 18534
= 21926 198
refl 9
law 22354
subst 22353 8 13 1860 22355
subst 22347 22348 18505 22352 22356
subst 21049 9 18505 22357 21971
intro 22358
gen 22359
mp 22338 22346 22360
gen 22361
mp 16 22335 22362
intro 22363
+ 6 198
s 21034
= 22365 22366
imp 10 22367
all 22368
+ 198 0
= 22370 4215
ind 10
+ 6 0
= 22373 1
subst 20991 1 4087 22292 9510
add0 198
law 22376
subst 22374 198 4215 22375 22377
mp 22371 22372 22378
+ 173 6
= 22380 1
s 7
s 18511
= 22383 1
s 9
s 21926
= 22386 198
refl 22385
law 22388
subst 22387 9 21034 22312 22389
= 22383 198
refl 22382
law 22392
subst 22391 7 9 1860 22393
subst 22384 22385 22366 22390 22394
addS 6 1
law 22396
subst 22381 22382 22366 22395 22397
intro 22398
gen 22399
mp 22369 22379 22400
gen 22401
mp 12 22364 22402
intro 22403
+ 0 198
= 22405 198
imp 3 22406
all 22407
= 11453 0
ind 3
mp 22409 22410 11455
+ 0 6
= 22412 1
s 2
s 5936
= 22415 198
refl 22414
law 22417
subst 22416 2 1 1860 22418
addS 0 1
law 22420
subst 22413 22414 198 22419 22421
intro 22422
gen 22423
mp 22408 22411 22424
mp 4 22404 22425"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 5
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 6
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 3
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 6
theorem result13 : part13.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part13.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 5 result9
    (link Peanis.Theory.pa target part9.rest 5 result10
    (link Peanis.Theory.pa target part10.rest 6 result11
    (link Peanis.Theory.pa target part11.rest 3 result12
    (link Peanis.Theory.pa target part12.rest 6 result13 bodyOk))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (n1 + n2)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = n9) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = n9) → False)) → False) → (((n11 = (Nat.succ 0)) → False) → (n11 = n9)))) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (Nat.succ n10))) → False)) → False) → False)) → False)) → (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = n9) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = n9) → False)) → False) → (((n11 = (Nat.succ 0)) → False) → (n11 = n9)))) → False)) → False) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n10)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ (n1 + n2)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (n1 + n2)) * n8))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = n9) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = n9) → False)) → False) → (((n11 = (Nat.succ 0)) → False) → (n11 = n9)))) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (Nat.succ n10))) → False)) → False) → False)) → False)) → (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = n9) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = n9) → False)) → False) → (((n11 = (Nat.succ 0)) → False) → (n11 = n9)))) → False)) → False) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n10)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = n0) → False)) → False) → (((∀ n12 : Nat, (((n11 * n12) = n9) → False)) → False) → (n11 = (Nat.succ 0))))) → ((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (Nat.succ n10))) → False)) → False) → False)) → False)) → ((((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = n0) → False)) → False) → (((∀ n12 : Nat, (((n11 * n12) = n9) → False)) → False) → (n11 = (Nat.succ 0))))) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n10)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n0 = 0) → (n6 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n0) → False)) → False) → ((((n0 * n6) + n7) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n7 : Nat, (((n3 + n7) = (n4 + (n5 * (n6 + (Nat.succ 0))))) → False)) → False)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (n1 + n2))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = n9)) ∧ (∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = n9)) → (((n11 = (Nat.succ 0)) → False) → (n11 = n9))))) → ((∃ n11 : Nat, (((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (Nat.succ n10)))))) ∧ ((((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = n9)) ∧ (∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = n9)) → (((n11 = (Nat.succ 0)) → False) → (n11 = n9))))) → False) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n10)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ (n1 + n2)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (n1 + n2)) * n8))) + n3)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = n9)) ∧ (∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = n9)) → (((n11 = (Nat.succ 0)) → False) → (n11 = n9))))) → ((∃ n11 : Nat, (((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (Nat.succ n10)))))) ∧ ((((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = n9)) ∧ (∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = n9)) → (((n11 = (Nat.succ 0)) → False) → (n11 = n9))))) → False) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n10)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n4)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = n0)) → ((∃ n12 : Nat, ((n11 * n12) = n9)) → (n11 = (Nat.succ 0))))) → ((∃ n11 : Nat, (((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (Nat.succ n10)))))) ∧ (((∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = n0)) → ((∃ n12 : Nat, ((n11 * n12) = n9)) → (n11 = (Nat.succ 0))))) → False) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n10)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) → ((((n0 = 0) → (n6 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n0)) ∧ (((n0 * n6) + n7) = n2))))) → (∃ n7 : Nat, ((n3 + n7) = (n4 + (n5 * (n6 + (Nat.succ 0))))))))))))))))))) :=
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
