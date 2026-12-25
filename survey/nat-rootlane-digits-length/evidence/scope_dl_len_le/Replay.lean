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
v n5
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n4
= 11 0
v n3
= 13 0
v n2
= 15 0
imp 14 16
imp 14 7
= 15 1
imp 18 19
imp 20 7
imp 17 21
imp 22 7
imp 12 23
= 11 1
= 15 13
imp 25 26
v n1
* 1 28
s 29
= 4 30
imp 31 7
all 32
imp 33 7
* 3 30
+ 35 1
= 15 36
imp 37 7
all 38
imp 39 7
imp 40 7
imp 34 41
imp 42 7
s 15
+ 44 3
v n8
= 45 46
imp 47 7
all 48
imp 49 7
s 28
+ 51 3
* 44 13
s 53
= 52 54
imp 55 7
all 56
imp 57 7
* 3 54
+ 59 28
= 11 60
imp 61 7
all 62
imp 63 7
imp 64 7
imp 58 65
imp 66 7
v n10
* 28 68
s 69
+ 70 3
s 44
* 72 13
s 73
= 71 74
imp 75 7
all 76
imp 77 7
* 3 74
+ 79 69
= 11 80
imp 81 7
all 82
imp 83 7
imp 84 7
imp 78 85
imp 86 7
imp 67 87
imp 50 88
all 89
all 90
s 13
+ 92 3
v n6
s 94
* 95 28
s 96
= 93 97
imp 98 7
all 99
imp 100 7
* 3 97
+ 102 13
= 15 103
imp 104 7
all 105
imp 106 7
imp 107 7
imp 101 108
imp 109 7
imp 110 7
imp 91 111
imp 112 7
imp 113 7
imp 43 114
imp 115 7
imp 116 7
all 117
imp 118 7
imp 119 7
all 120
imp 121 7
s 5
+ 123 3
= 124 28
imp 125 7
all 126
imp 127 7
imp 122 128
all 129
+ 1 3
= 131 13
imp 132 7
all 133
imp 134 7
= 51 11
= 45 94
imp 137 7
all 138
imp 139 7
v n11
* 28 141
s 142
+ 143 3
= 144 74
imp 145 7
all 146
imp 147 7
+ 79 142
= 11 149
imp 150 7
all 151
imp 152 7
imp 153 7
imp 148 154
imp 155 7
imp 67 156
imp 140 157
all 158
all 159
s 11
* 161 28
s 162
= 93 163
imp 164 7
all 165
imp 166 7
* 3 163
+ 168 13
= 15 169
imp 170 7
all 171
imp 172 7
imp 173 7
imp 167 174
imp 175 7
imp 176 7
imp 160 177
imp 178 7
imp 179 7
imp 43 180
imp 181 7
imp 182 7
all 183
imp 184 7
imp 185 7
all 186
imp 187 7
+ 28 3
= 189 94
imp 190 7
all 191
imp 192 7
imp 188 193
imp 136 194
all 195
all 196
imp 197 7
imp 135 198
imp 199 7
imp 18 200
imp 201 7
imp 130 202
imp 203 7
imp 204 7
imp 17 205
imp 206 7
imp 10 207
imp 208 7
imp 27 209
imp 210 7
imp 211 7
imp 24 212
imp 213 7
v n9
* 28 215
s 216
+ 217 3
= 218 74
imp 219 7
all 220
imp 221 7
+ 79 216
= 11 223
imp 224 7
all 225
imp 226 7
imp 227 7
imp 222 228
imp 229 7
imp 67 230
imp 140 231
all 232
all 233
imp 234 177
imp 235 7
imp 236 7
imp 43 237
imp 238 7
imp 239 7
all 240
imp 241 7
imp 242 7
all 243
imp 244 7
+ 13 3
= 246 15
imp 247 7
all 248
imp 249 7
+ 161 3
= 251 28
imp 252 7
all 253
imp 254 7
imp 250 255
imp 255 250
imp 257 7
imp 256 258
imp 259 7
imp 245 260
imp 214 261
imp 10 262
all 263
all 264
all 265
all 266
all 267"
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
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
all 891
all 892
= 70 5
imp 894 89
all 895
imp 896 89
imp 192 108
imp 897 898
all 899
all 900
* 5 569
s 902
+ 903 1
= 904 258
imp 905 89
all 906
imp 907 89
+ 263 902
= 127 909
imp 910 89
all 911
imp 912 89
imp 913 89
imp 908 914
imp 915 89
imp 251 916
imp 236 917
all 918
all 919
= 722 219
imp 921 89
all 922
imp 923 89
+ 224 112
= 17 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 924 930
imp 931 89
imp 932 89
imp 920 933
imp 934 89
imp 935 89
imp 232 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 941 89
all 942
imp 943 89
= 1 51
imp 944 945
all 946
all 947
= 722 859
imp 949 89
all 950
imp 951 89
+ 864 112
= 17 953
imp 954 89
all 955
imp 956 89
imp 957 89
imp 952 958
imp 959 89
imp 960 89
imp 853 961
imp 962 89
imp 963 89
imp 232 964
imp 965 89
imp 966 89
all 967
imp 968 89
imp 969 89
all 970
imp 971 89
= 169 576
imp 973 89
all 974
imp 975 89
* 5 747
s 977
+ 978 1
= 979 258
imp 980 89
all 981
imp 982 89
+ 263 977
= 127 984
imp 985 89
all 986
imp 987 89
imp 988 89
imp 983 989
imp 990 89
imp 251 991
imp 976 992
all 993
all 994
* 620 5
s 996
= 722 997
imp 998 89
all 999
imp 1000 89
* 1 997
+ 1002 112
= 17 1003
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 1001 1008
imp 1009 89
imp 1010 89
imp 995 1011
imp 1012 89
imp 1013 89
imp 232 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
* 1 112
= 5 1023
imp 1024 89
imp 1022 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 972 1030
all 1031
all 1032
all 1033
= 619 997
imp 1035 89
all 1036
imp 1037 89
+ 1002 127
= 17 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
imp 1038 1044
imp 1045 89
imp 1046 89
imp 995 1047
imp 1048 89
imp 1049 89
imp 232 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
imp 1022 104
imp 1058 1059
all 1060
all 1061
all 1062
all 1063
* 5 780
s 1065
+ 1066 1
= 1067 258
imp 1068 89
all 1069
imp 1070 89
+ 263 1065
= 127 1072
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
imp 1071 1077
imp 1078 89
imp 251 1079
imp 740 1080
all 1081
all 1082
imp 1083 834
imp 1084 89
imp 1085 89
imp 232 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
+ 747 569
= 169 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 1080
all 1100
all 1101
* 252 112
s 1103
+ 1104 1
+ 569 127
s 1106
* 1107 5
s 1108
= 1105 1109
imp 1110 89
all 1111
imp 1112 89
* 1 1109
+ 1114 1103
= 17 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
imp 1113 1120
imp 1121 89
imp 1122 89
imp 1102 1123
imp 1124 89
imp 1125 89
imp 232 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
imp 1094 1134
all 1135
all 1136
imp 845 1137
all 1138
all 1139
all 1140
= 169 747
imp 1142 89
all 1143
imp 1144 89
imp 1145 1080
all 1146
all 1147
* 846 5
s 1149
= 619 1150
imp 1151 89
all 1152
imp 1153 89
* 1 1150
+ 1155 127
= 17 1156
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
imp 1154 1161
imp 1162 89
imp 1163 89
imp 1148 1164
imp 1165 89
imp 1166 89
imp 232 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
all 1173
imp 1174 89
imp 976 1080
all 1176
all 1177
imp 1178 1011
imp 1179 89
imp 1180 89
imp 232 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
imp 1189 897
imp 1175 1190
imp 132 1191
all 1192
all 1193
all 1194
all 1195
all 1196
imp 845 302
all 1198
all 1199
imp 302 1200
all 1201
= 289 252
imp 1203 89
all 1204
imp 1205 89
imp 1189 108
imp 1175 1207
imp 132 1208
imp 1206 1209
all 1210
all 1211
all 1212
all 1213
all 1214
imp 186 89
imp 1216 204
all 1217
all 1218
= 619 5
imp 1220 89
all 1221
imp 1222 89
imp 1223 117
imp 117 1223
hyp
v n10
* 5 1227
s 1228
+ 1229 1
= 1230 258
imp 1231 89
all 1232
imp 1233 89
+ 263 1228
= 127 1235
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
imp 1234 1240
imp 1241 89
imp 251 1242
imp 1145 1243
all 1244
all 1245
= 722 1150
imp 1247 89
all 1248
imp 1249 89
+ 1155 112
= 17 1251
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
imp 1250 1256
imp 1257 89
imp 1258 89
imp 1246 1259
imp 1260 89
imp 1261 89
imp 232 1262
imp 1263 89
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
all 1271
v n11
* 5 1273
s 1274
+ 1275 1
= 1276 258
imp 1277 89
all 1278
imp 1279 89
+ 263 1274
= 127 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
imp 1280 1286
imp 1287 89
imp 251 1288
imp 740 1289
all 1290
all 1291
imp 1292 834
imp 1293 89
imp 1294 89
imp 232 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
spec 892 127 1226
spec 1306 17 1307
+ 620 1
= 1309 17
imp 1310 89
all 1311
imp 1312 89
= 1309 5
imp 1314 89
all 1315
imp 1316 89
+ 846 1
= 1318 17
imp 1319 89
all 1320
imp 1321 89
= 1318 5
imp 1323 89
all 1324
imp 1325 89
imp 108 1326
imp 1322 1327
s 576
+ 1329 1
= 1330 17
imp 1331 89
all 1332
imp 1333 89
= 1330 5
imp 1335 89
all 1336
imp 1337 89
imp 108 1338
imp 1334 1339
all 1340
spec 125 618 1226
spec 1341 1 1342
spec 1328 5 1343
= 169 780
imp 1345 89
all 1346
imp 1347 89
imp 1348 1289
all 1349
all 1350
* 1329 5
s 1352
= 722 1353
imp 1354 89
all 1355
imp 1356 89
* 1 1353
+ 1358 112
= 17 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1357 1364
imp 1365 89
imp 1366 89
imp 1351 1367
imp 1368 89
imp 1369 89
imp 232 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
imp 1378 1326
all 1379
= 127 0
imp 1381 89
= 6 252
v n12
* 5 1384
s 1385
+ 1386 1
= 1387 258
imp 1388 89
all 1389
imp 1390 89
+ 263 1385
= 127 1392
imp 1393 89
all 1394
imp 1395 89
imp 1396 89
imp 1391 1397
imp 1398 89
imp 251 1399
imp 740 1400
all 1401
all 1402
imp 1403 834
imp 1404 89
imp 1405 89
imp 232 1406
imp 1407 89
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
= 8 576
imp 1415 89
all 1416
imp 1417 89
imp 1414 1418
imp 1383 1419
all 1420
all 1421
imp 1422 89
imp 417 1423
imp 1424 89
imp 1382 1425
imp 1426 89
imp 1380 1427
= 112 0
imp 1381 1429
imp 1428 89
imp 1431 89
imp 1430 1432
= 217 569
imp 1434 89
all 1435
imp 1436 89
= 252 51
= 112 127
imp 1438 1439
imp 1433 89
imp 1437 1441
imp 1442 89
imp 1440 1443
= 252 0
= 112 51
imp 1382 1446
imp 1447 89
imp 1430 1448
imp 1449 89
imp 1445 1450
imp 1444 89
imp 1452 89
imp 1451 1453
mp 1452 1226 1226
intro 1455
intro 1456
mp 1454 1226 1457
intro 1458
dne 1459
mp 1442 1226 1226
intro 1461
intro 1462
mp 1444 1460 1463
intro 1464
dne 1465
mp 1437 1466 1226
mp 1431 1226 1226
intro 1468
intro 1469
mp 1433 1467 1470
intro 1471
dne 1472
mp 1380 1226 1226
intro 1474
intro 1475
mp 1428 1473 1476
intro 1477
dne 1478
spec 1379 1 1479
mp 1270 1480 1226
mp 1317 1344 1481
imp 976 1243
all 1483
all 1484
imp 1485 1047
imp 1486 89
imp 1487 89
imp 232 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
= 289 569
imp 1497 89
all 1498
imp 1499 89
= 289 576
imp 1501 89
all 1502
imp 1503 89
+ 252 1
= 1505 127
imp 1506 89
all 1507
imp 1508 89
= 619 1353
imp 1510 89
all 1511
imp 1512 89
+ 1358 127
= 17 1514
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
imp 1513 1519
imp 1520 89
imp 1521 89
imp 1351 1522
imp 1523 89
imp 1524 89
imp 232 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
imp 1145 1289
all 1534
all 1535
imp 1536 1259
imp 1537 89
imp 1538 89
imp 232 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 1547 108
imp 1533 1548
imp 1509 1549
imp 1504 1550
= 289 747
imp 1552 89
all 1553
imp 1554 89
+ 569 1
= 1556 252
imp 1557 89
all 1558
imp 1559 89
= 169 1227
imp 1561 89
all 1562
imp 1563 89
imp 1564 1400
all 1565
all 1566
s 747
* 1568 5
s 1569
= 619 1570
imp 1571 89
all 1572
imp 1573 89
* 1 1570
+ 1575 127
= 17 1576
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
imp 1574 1581
imp 1582 89
imp 1583 89
imp 1567 1584
imp 1585 89
imp 1586 89
imp 232 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
imp 1348 1400
all 1596
all 1597
imp 1598 1367
imp 1599 89
imp 1600 89
imp 232 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1609 108
imp 1595 1610
imp 1560 1611
imp 1555 1612
all 1613
= 289 780
imp 1615 89
all 1616
imp 1617 89
+ 576 1
= 1619 112
imp 1620 89
all 1621
imp 1622 89
= 169 1273
imp 1624 89
all 1625
imp 1626 89
v n13
* 5 1628
s 1629
+ 1630 1
= 1631 258
imp 1632 89
all 1633
imp 1634 89
+ 263 1629
= 127 1636
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
imp 1635 1641
imp 1642 89
imp 251 1643
imp 1627 1644
all 1645
all 1646
s 780
* 1648 5
s 1649
= 619 1650
imp 1651 89
all 1652
imp 1653 89
* 1 1650
+ 1655 127
= 17 1656
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
imp 1654 1661
imp 1662 89
imp 1663 89
imp 1647 1664
imp 1665 89
imp 1666 89
imp 232 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 976 1644
all 1676
all 1677
imp 1678 1011
imp 1679 89
imp 1680 89
imp 232 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
imp 1689 108
imp 1675 1690
imp 1623 1691
imp 1618 1692
all 1693
all 1694
= 289 1227
imp 1696 89
all 1697
imp 1698 89
v n14
* 5 1700
s 1701
+ 1702 1
= 1703 258
imp 1704 89
all 1705
imp 1706 89
+ 263 1701
= 127 1708
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
imp 1707 1713
imp 1714 89
imp 251 1715
imp 1145 1716
all 1717
all 1718
imp 1719 1164
imp 1720 89
imp 1721 89
imp 232 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 976 1716
all 1731
all 1732
imp 1733 1011
imp 1734 89
imp 1735 89
imp 232 1736
imp 1737 89
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 1744 108
imp 1730 1745
imp 132 1746
imp 1699 1747
all 1748
all 1749
all 1750
spec 1214 252 1226
spec 1751 112 1752
spec 1695 17 1753
spec 1614 1 1754
spec 1551 5 1755
= 289 51
imp 1757 89
all 1758
imp 1759 89
imp 302 302
imp 1760 1761
imp 108 302
imp 298 1763
all 1764
spec 125 51 1226
spec 1765 51 1766
spec 1762 252 1767
spec 293 0 1226
mp 1760 1768 1769
= 289 216
imp 1771 89
all 1772
imp 1773 89
= 217 5
imp 1775 89
all 1776
imp 1777 89
imp 1778 302
imp 1774 1779
spec 1765 216 1766
spec 1780 252 1781
spec 102 51 1226
mp 1774 1782 1783
mp 1437 1784 1226
mp 1500 1770 1785
mp 1500 1756 1786
mp 132 1787 1226
mp 1270 1788 1226
mp 1496 1789 1226
mp 204 1482 1790
mp 1313 1226 1791
intro 1792
gen 1793
mp 1272 1308 1794
intro 1795
dne 1796
intro 1797
mp 1225 1226 1798
imp 1429 89
imp 797 89
= 722 5
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1806 337
spec 1218 5 1226
spec 1807 17 1808
= 112 193
imp 1810 89
all 1811
spec 395 17 1226
= 6 127
= 8 569
imp 1815 89
all 1816
imp 1817 89
imp 1303 1818
imp 1814 1819
all 1820
all 1821
imp 1822 89
imp 550 1823
imp 1270 1317
all 1825
imp 1824 89
imp 1800 1827
imp 1828 89
imp 1826 1829
= 17 0
imp 1429 1831
imp 1830 89
imp 1833 89
imp 1832 1834
= 217 252
imp 1836 89
all 1837
imp 1838 89
= 127 51
= 17 112
imp 1840 1841
imp 1835 89
imp 1839 1843
imp 1844 89
imp 1842 1845
= 17 51
imp 1800 1847
imp 1848 89
imp 1832 1849
imp 1850 89
imp 1381 1851
imp 1846 89
imp 1853 89
imp 1852 1854
mp 1853 1226 1226
intro 1856
intro 1857
mp 1855 1226 1858
intro 1859
dne 1860
mp 1844 1226 1226
intro 1862
intro 1863
mp 1846 1861 1864
intro 1865
dne 1866
mp 1839 1867 1226
mp 1833 1226 1226
intro 1869
intro 1870
mp 1835 1868 1871
intro 1872
dne 1873
mp 1828 1226 1226
intro 1875
intro 1876
mp 1830 1874 1877
intro 1878
dne 1879
mp 1800 1880 1226
mp 550 1226 1226
intro 1882
intro 1883
mp 1824 1881 1884
intro 1885
dne 1886
mp 550 1813 1887
imp 1414 89
all 1889
imp 1890 89
spec 892 252 1226
spec 1891 1 1892
= 1318 569
imp 1894 89
all 1895
imp 1896 89
spec 181 252 1226
= 113 569
imp 1899 89
all 1900
imp 1901 89
= 1318 112
imp 1903 89
all 1904
imp 1905 89
= 1330 127
imp 1907 89
all 1908
imp 1909 89
imp 692 1338
imp 1910 1911
+ 1568 1
= 1913 17
imp 1914 89
all 1915
imp 1916 89
= 1913 5
imp 1918 89
all 1919
imp 1920 89
imp 108 1921
imp 1917 1922
all 1923
spec 125 620 1226
spec 1924 17 1925
spec 1912 252 1926
mp 1906 1927 1226
= 128 17
imp 1929 89
all 1930
imp 1931 89
imp 108 692
imp 1932 1933
= 1505 17
imp 1935 89
all 1936
imp 1937 89
= 1505 5
imp 1939 89
all 1940
imp 1941 89
imp 108 1942
imp 1938 1943
all 1944
spec 125 17 1226
spec 1945 1 1946
spec 1934 252 1947
= 1309 1150
imp 1949 89
all 1950
imp 1951 89
+ 1155 252
= 17 1953
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
imp 1952 1958
imp 1959 89
imp 1960 89
imp 1536 1961
imp 1962 89
imp 1963 89
imp 232 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
= 1505 112
imp 1973 89
all 1974
imp 1975 89
= 1318 1353
imp 1977 89
all 1978
imp 1979 89
+ 1358 569
= 17 1981
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
imp 1980 1986
imp 1987 89
imp 1988 89
imp 1598 1989
imp 1990 89
imp 1991 89
imp 232 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
imp 976 1400
all 2001
all 2002
imp 2003 1011
imp 2004 89
imp 2005 89
imp 232 2006
imp 2007 89
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 2014 692
imp 2000 2015
imp 1976 2016
imp 1555 2017
= 1556 127
imp 2019 89
all 2020
imp 2021 89
imp 1564 1644
all 2023
all 2024
imp 2025 1584
imp 2026 89
imp 2027 89
imp 232 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 1145 1644
all 2037
all 2038
imp 2039 1259
imp 2040 89
imp 2041 89
imp 232 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 2050 108
imp 2036 2051
imp 2022 2052
imp 1618 2053
all 2054
imp 1627 1716
all 2056
all 2057
imp 2058 1664
imp 2059 89
imp 2060 89
imp 232 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2069 1745
imp 1623 2070
imp 1699 2071
all 2072
all 2073
= 289 1273
imp 2075 89
all 2076
imp 2077 89
v n15
* 5 2079
s 2080
+ 2081 1
= 2082 258
imp 2083 89
all 2084
imp 2085 89
+ 263 2080
= 127 2087
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 2086 2092
imp 2093 89
imp 251 2094
imp 1145 2095
all 2096
all 2097
imp 2098 1164
imp 2099 89
imp 2100 89
imp 232 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 976 2095
all 2110
all 2111
imp 2112 1011
imp 2113 89
imp 2114 89
imp 232 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 2123 108
imp 2109 2124
imp 132 2125
imp 2078 2126
all 2127
all 2128
all 2129
spec 1214 569 1226
spec 2130 112 2131
spec 2074 5 2132
spec 2055 17 2133
spec 2018 1 2134
spec 1762 569 1767
mp 1760 2136 1769
= 217 576
imp 2138 89
all 2139
imp 2140 89
spec 1780 569 1781
mp 1774 2142 1783
mp 2141 2143 1226
mp 1504 2137 2144
mp 1504 2135 2145
= 619 168
imp 2147 89
all 2148
imp 2149 89
= 1309 6
imp 2151 89
all 2152
imp 2153 89
imp 2154 1942
spec 325 112 1226
spec 2155 5 2156
subst 1317 127 6 1226 1226
mp 2150 2157 2158
mp 1932 2146 2159
mp 1972 2160 1226
mp 1303 2161 1226
mp 121 1948 2162
= 168 252
imp 2014 1418
imp 2164 2165
= 6 569
imp 740 1644
all 2168
all 2169
imp 2170 834
imp 2171 89
imp 2172 89
imp 232 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
= 8 747
imp 2182 89
all 2183
imp 2184 89
imp 2181 2185
imp 2167 2186
all 2187
all 2188
imp 2189 89
imp 1206 2190
imp 1445 89
= 722 1570
imp 2193 89
all 2194
imp 2195 89
+ 1575 112
= 17 2197
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
imp 2196 2202
imp 2203 89
imp 2204 89
imp 1567 2205
imp 2206 89
imp 2207 89
imp 232 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2216 1338
all 2217
imp 2191 89
imp 2192 2219
imp 2220 89
imp 2218 2221
imp 1445 1381
imp 2222 89
imp 2224 89
imp 2223 2225
= 569 51
= 127 252
imp 2227 2228
imp 2226 89
imp 2141 2230
imp 2231 89
imp 2229 2232
= 569 0
imp 2192 1840
imp 2235 89
imp 2223 2236
imp 2237 89
imp 2234 2238
imp 2233 89
imp 2240 89
imp 2239 2241
mp 2240 1226 1226
intro 2243
intro 2244
mp 2242 1226 2245
intro 2246
dne 2247
mp 2231 1226 1226
intro 2249
intro 2250
mp 2233 2248 2251
intro 2252
dne 2253
mp 2141 2254 1226
mp 2224 1226 1226
intro 2256
intro 2257
mp 2226 2255 2258
intro 2259
dne 2260
mp 2220 1226 1226
intro 2262
intro 2263
mp 2222 2261 2264
intro 2265
dne 2266
mp 2192 2267 1226
mp 2189 1226 1226
intro 2269
intro 2270
mp 2191 2268 2271
intro 2272
dne 2273
spec 2188 5 2274
spec 2166 1 2275
= 1 252
refl 127
law 2278
subst 2277 127 6 1226 2279
mp 1814 2276 2280
mp 1303 2281 1226
mp 1818 2163 2282
mp 1902 1928 2283
mp 1897 1898 2284
mp 89 1226 2285
intro 2286
gen 2287
mp 1305 1893 2288
intro 2289
dne 2290
mp 89 1226 2291
intro 2292
gen 2293
mp 1812 1888 2294
intro 2295
dne 2296
intro 2297
mp 1801 1809 2298
mp 117 1226 2299
intro 2300
= 1 112
mp 1832 1226 1226
intro 2303
intro 2304
mp 1835 1868 2305
intro 2306
dne 2307
mp 1429 2308 1226
refl 17
law 2310
subst 2302 17 0 2309 2311
spec 97 5 1226
subst 337 0 17 2312 2313
mp 117 1226 2314
intro 2315
mp 1800 2301 2316
intro 2317
dne 2318
intro 2319
mp 1224 1799 2320
intro 2321
intro 2322
intro 2323
intro 2324
gen 2325
gen 2326
gen 2327
gen 2328
gen 2329
intro 2330
imp 204 89
spec 616 1 1226
spec 615 5 2333
mp 2332 2334 1226
mp 186 1226 2335
intro 2336
dne 2337
intro 2338
gen 2339
gen 2340
mp 1219 2331 2341
intro 2342
= 311 5
imp 2344 89
all 2345
imp 2346 89
imp 192 121
imp 2347 2348
spec 900 5 1226
spec 2349 1 2350
imp 1348 1243
all 2352
all 2353
= 1309 1353
imp 2355 89
all 2356
imp 2357 89
+ 1358 252
= 17 2359
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
imp 2358 2364
imp 2365 89
imp 2366 89
imp 2354 2367
imp 2368 89
imp 2369 89
imp 232 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 1270 2347
imp 2378 2379
imp 1509 2380
imp 1564 1289
all 2382
all 2383
imp 2384 1584
imp 2385 89
imp 2386 89
imp 232 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 1378 897
imp 2395 2396
imp 1560 2397
all 2398
imp 1627 1400
all 2400
all 2401
imp 2402 1664
imp 2403 89
imp 2404 89
imp 232 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 2014 897
imp 2413 2414
imp 1623 2415
all 2416
all 2417
imp 2039 1164
imp 2419 89
imp 2420 89
imp 232 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 1689 897
imp 2429 2430
imp 132 2431
all 2432
all 2433
all 2434
spec 1196 127 1226
spec 2435 112 2436
spec 2418 17 2437
spec 2399 5 2438
spec 2381 1 2439
mp 132 2440 1226
mp 1175 2441 1226
mp 1189 2442 1226
mp 897 2351 2443
= 0 1
imp 2445 89
imp 302 2446
spec 189 0 1226
spec 2447 1 2448
imp 1270 302
imp 1303 302
all 2451
spec 1201 127 1226
mp 1206 2453 1226
spec 2452 17 2454
spec 2450 1 2455
mp 1189 2456 1226
mp 302 2449 2457
= 1 5
refl 1
law 2460
subst 2459 1 0 1226 2461
mp 2445 2458 2462
intro 2463
mp 192 2444 2464
intro 2465
intro 2466
intro 2467
intro 2468
gen 2469
gen 2470
gen 2471
gen 2472
gen 2473
mp 1215 2343 2474
intro 2475
imp 972 302
all 2477
imp 1199 2478
all 2479
imp 944 302
all 2481
ind 1199
imp 236 830
all 2484
all 2485
imp 2486 933
imp 2487 89
imp 2488 89
imp 232 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 2497 945
spec 947 5 1226
spec 2498 1 2499
mp 944 2500 1226
subst 2459 1 51 2501 2461
spec 92 51 1226
subst 302 51 1 2502 2503
intro 2504
gen 2505
mp 2482 2483 2506
= 169 1329
imp 2508 89
all 2509
imp 2510 89
imp 2511 992
all 2512
all 2513
s 620
* 2515 5
s 2516
= 722 2517
imp 2518 89
all 2519
imp 2520 89
* 1 2517
+ 2522 112
= 17 2523
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
imp 2521 2528
imp 2529 89
imp 2530 89
imp 2514 2531
imp 2532 89
imp 2533 89
imp 232 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 1148 1259
imp 2543 89
imp 2544 89
imp 232 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
* 1 127
= 5 2554
imp 2555 89
imp 2553 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2542 2561
imp 850 1080
all 2563
all 2564
imp 2565 961
imp 2566 89
imp 2567 89
imp 232 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 1485 1011
imp 2577 89
imp 2578 89
imp 232 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
* 1 252
= 5 2588
imp 2589 89
imp 2587 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
imp 2576 2595
all 2596
spec 1033 17 1226
spec 2597 5 2598
spec 2562 1 2599
mp 972 2600 1226
= 1 17
mp 1024 1226 1226
intro 2603
intro 2604
mp 1026 1226 2605
intro 2606
dne 2607
refl 5
law 2609
subst 2602 5 1023 2608 2610
spec 309 1 1226
spec 308 112 2612
imp 2553 302
spec 2614 1 1226
mp 1022 1226 1226
intro 2616
intro 2617
mp 1026 1226 2618
intro 2619
dne 2620
mp 1022 2615 2621
mp 302 2613 2622
mp 417 2623 1226
subst 302 1023 5 2611 2624
mp 298 1226 2625
intro 2626
gen 2627
mp 1029 2601 2628
intro 2629
dne 2630
intro 2631
gen 2632
intro 2633
gen 2634
mp 2480 2507 2635
intro 2636
gen 2637
mp 1202 2476 2638
intro 2639
* 127 1
= 2641 112
imp 2642 89
all 2643
imp 2644 89
* 252 1
= 2646 5
imp 2647 89
all 2648
imp 2649 89
imp 1351 2367
imp 2651 89
imp 2652 89
imp 232 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
* 569 112
s 2662
+ 2663 1
= 2664 1353
imp 2665 89
all 2666
imp 2667 89
+ 1358 2662
= 17 2669
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
imp 2668 2674
imp 2675 89
imp 2676 89
imp 1351 2677
imp 2678 89
imp 2679 89
imp 232 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
* 576 127
s 2689
+ 2690 1
= 2691 1570
imp 2692 89
all 2693
imp 2694 89
+ 1575 2689
= 17 2696
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
imp 2695 2701
imp 2702 89
imp 2703 89
imp 1567 2704
imp 2705 89
imp 2706 89
imp 232 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
* 127 5
= 2716 1
imp 2216 2717
imp 2715 2718
= 722 1650
imp 2720 89
all 2721
imp 2722 89
+ 1655 112
= 17 2724
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
imp 2723 2729
imp 2730 89
imp 2731 89
imp 1647 2732
imp 2733 89
imp 2734 89
imp 232 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
imp 2743 104
imp 1675 2744
all 2745
imp 1733 1047
imp 2747 89
imp 2748 89
imp 232 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
imp 1744 104
imp 2757 2758
all 2759
all 2760
spec 1063 569 1226
spec 2761 127 2762
spec 2746 311 2763
spec 2719 17 2764
imp 568 1400
all 2766
all 2767
* 356 5
s 2769
= 2691 2770
imp 2771 89
all 2772
imp 2773 89
* 1 2770
+ 2775 2689
= 17 2776
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
imp 2774 2781
imp 2782 89
imp 2783 89
imp 2768 2784
imp 2785 89
imp 2786 89
imp 232 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
+ 1273 576
= 169 2796
imp 2797 89
all 2798
imp 2799 89
imp 2800 1400
all 2801
all 2802
* 576 112
s 2804
+ 2805 1
+ 780 252
s 2807
* 2808 5
s 2809
= 2806 2810
imp 2811 89
all 2812
imp 2813 89
* 1 2810
+ 2815 2804
= 17 2816
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
imp 2814 2821
imp 2822 89
imp 2823 89
imp 2803 2824
imp 2825 89
imp 2826 89
imp 232 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 2014 2835
+ 1384 569
= 169 2837
imp 2838 89
all 2839
imp 2840 89
imp 2841 1644
all 2842
all 2843
* 747 112
s 2845
+ 2846 1
+ 1227 127
s 2848
* 2849 5
s 2850
= 2847 2851
imp 2852 89
all 2853
imp 2854 89
* 1 2851
+ 2856 2845
= 17 2857
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
imp 2855 2862
imp 2863 89
imp 2864 89
imp 2844 2865
imp 2866 89
imp 2867 89
imp 232 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2181 2876
all 2877
= 1318 1570
imp 2879 89
all 2880
imp 2881 89
+ 1575 569
= 17 2883
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
imp 2882 2888
imp 2889 89
imp 2890 89
imp 2384 2891
imp 2892 89
imp 2893 89
imp 232 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
imp 2402 2732
imp 2903 89
imp 2904 89
imp 232 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 740 1716
all 2914
all 2915
imp 2916 834
imp 2917 89
imp 2918 89
imp 232 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
+ 1628 569
= 169 2928
imp 2929 89
all 2930
imp 2931 89
imp 2932 1716
all 2933
all 2934
+ 1273 127
s 2936
* 2937 5
s 2938
= 1105 2939
imp 2940 89
all 2941
imp 2942 89
* 1 2939
+ 2944 1103
= 17 2945
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
imp 2943 2950
imp 2951 89
imp 2952 89
imp 2935 2953
imp 2954 89
imp 2955 89
imp 232 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2927 2964
all 2965
all 2966
imp 2913 2967
imp 740 2095
all 2969
all 2970
imp 2971 834
imp 2972 89
imp 2973 89
imp 232 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
imp 1099 2095
all 2983
all 2984
imp 2985 1123
imp 2986 89
imp 2987 89
imp 232 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 2982 2996
all 2997
all 2998
imp 2181 2999
all 3000
spec 1140 569 1226
spec 3001 252 3002
spec 2968 112 3003
mp 2902 3004 1226
spec 2878 5 3005
spec 2836 1 3006
mp 1303 3007 1226
subst 2795 532 127 1226 3008
mp 2688 2765 3009
mp 2661 3010 1226
= 311 311
= 2641 2716
imp 3013 89
spec 3014 1 1226
refl 311
law 3016
mp 3012 3015 3017
intro 3018
subst 2650 311 17 3011 3019
mp 2645 1226 3020
intro 3021
gen 3022
mp 1305 1893 3023
intro 3024
dne 3025
mp 315 1226 3026
intro 3027
gen 3028
mp 131 1226 3029
intro 3030
dne 3031
intro 3032
intro 3033
intro 3034
gen 3035
gen 3036
gen 3037
gen 3038
gen 3039
mp 1197 2640 3040
intro 3041
+ 747 846
= 169 3043
imp 3044 89
all 3045
imp 3046 89
imp 3047 1080
all 3048
all 3049
+ 569 618
s 3051
* 3052 5
s 3053
= 1105 3054
imp 3055 89
all 3056
imp 3057 89
* 1 3054
+ 3059 1103
= 17 3060
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
imp 3058 3065
imp 3066 89
imp 3067 89
imp 3050 3068
imp 3069 89
imp 3070 89
imp 232 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 2576 3079
all 3080
imp 1136 3081
all 3082
imp 236 992
all 3084
all 3085
imp 3086 933
imp 3087 89
imp 3088 89
imp 232 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
+ 576 0
= 169 3098
imp 3099 89
all 3100
imp 3101 89
imp 3102 992
all 3103
all 3104
* 127 112
s 3106
+ 3107 1
+ 252 0
s 3109
* 3110 5
s 3111
= 3108 3112
imp 3113 89
all 3114
imp 3115 89
* 1 3112
+ 3117 3106
= 17 3118
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
imp 3116 3123
imp 3124 89
imp 3125 89
imp 3105 3126
imp 3127 89
imp 3128 89
imp 232 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 3097 3137
all 3138
ind 1136
+ 747 0
= 169 3141
imp 3142 89
all 3143
imp 3144 89
imp 3145 1080
all 3146
all 3147
+ 569 0
s 3149
* 3150 5
s 3151
= 722 3152
imp 3153 89
all 3154
imp 3155 89
* 1 3152
+ 3157 112
= 17 3158
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
imp 3156 3163
imp 3164 89
imp 3165 89
imp 3148 3166
imp 3167 89
imp 3168 89
imp 232 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
= 1 69
= 70 17
imp 236 1080
all 3180
all 3181
imp 3182 933
imp 3183 89
imp 3184 89
imp 232 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3193 945
spec 947 112 1226
spec 3194 1 3195
mp 3097 3196 1226
subst 2459 1 51 3197 2461
spec 53 5 1226
subst 3179 51 1 3198 3199
refl 59
law 3201
subst 3178 59 5 3200 3202
imp 568 1080
all 3204
all 3205
= 1309 2770
imp 3207 89
all 3208
imp 3209 89
+ 2775 252
= 17 3211
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
imp 3210 3216
imp 3217 89
imp 3218 89
imp 3206 3219
imp 3220 89
imp 3221 89
imp 232 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
+ 17 0
+ 112 0
= 1 3232
add0 17
law 3234
refl 3231
law 3236
subst 3233 3231 17 3235 3237
subst 3230 17 3231 3238 1226
subst 3177 5 59 3203 3239
intro 3240
gen 3241
mp 3139 3140 3242
imp 2511 1243
all 3244
all 3245
imp 3246 2531
imp 3247 89
imp 3248 89
imp 232 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
* 1 569
= 5 3258
imp 3259 89
imp 1547 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3257 3265
imp 850 1289
all 3267
all 3268
imp 3269 961
imp 3270 89
imp 3271 89
imp 232 3272
imp 3273 89
imp 3274 89
all 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
* 1 576
= 5 3281
imp 3282 89
imp 2014 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 3280 3288
all 3289
spec 1033 127 1226
spec 3290 5 3291
spec 3266 1 3292
mp 2576 3293 1226
+ 780 1329
= 169 3295
imp 3296 89
all 3297
imp 3298 89
imp 3299 1243
all 3300
all 3301
* 569 127
s 3303
+ 3304 1
+ 576 620
s 3306
* 3307 5
s 3308
= 3305 3309
imp 3310 89
all 3311
imp 3312 89
* 1 3309
+ 3314 3303
= 17 3315
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
imp 3313 3320
imp 3321 89
imp 3322 89
imp 3302 3323
imp 3324 89
imp 3325 89
imp 232 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
+ 1227 1568
= 169 3335
imp 3336 89
all 3337
imp 3338 89
imp 3339 1289
all 3340
all 3341
s 3043
* 3343 5
s 3344
= 722 3345
imp 3346 89
all 3347
imp 3348 89
* 1 3345
+ 3350 112
= 17 3351
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
imp 3349 3356
imp 3357 89
imp 3358 89
imp 3342 3359
imp 3360 89
imp 3361 89
imp 232 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
* 311 252
* 2716 569
= 3372 1
* 112 2588
* 127 902
= 3375 2641
subst 2602 5 2588 1226 2610
refl 3374
law 3378
subst 3376 2588 5 3377 3379
* 1 854
= 1 3375
= 3375 1
* 1023 252
* 5 127
* 3385 1
* 5 2641
= 3386 3387
spec 86 1 1226
spec 85 112 3389
spec 3388 252 3390
= 3372 3258
= 2641 2554
spec 66 112 1226
spec 3393 1 3394
refl 3371
law 3396
subst 3392 311 1023 3395 3397
= 1 3372
* 2716 1
* 127 59
= 3400 3401
* 252 5
* 3403 1
* 252 59
= 3404 3405
all 3406
spec 86 112 1226
spec 3407 1 3408
spec 3402 252 3409
subst 3399 3371 3374 3410 3397
subst 3383 3371 3384 3398 3411
subst 3383 3384 3381 3391 3412
subst 3382 3374 3381 3413 3379
subst 3373 3384 3381 3391 3398
subst 3373 3381 3374 3414 3415
subst 3373 3374 148 3380 3416
imp 568 1289
all 3418
all 3419
* 2689 780
s 3421
+ 3422 1
= 3423 2770
imp 3424 89
all 3425
imp 3426 89
+ 2775 3421
= 17 3428
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
imp 3427 3433
imp 3434 89
imp 3435 89
imp 3420 3436
imp 3437 89
imp 3438 89
imp 232 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
s 133
+ 127 168
+ 252 112
s 3450
= 3451 1
+ 17 127
+ 51 3453
+ 252 356
= 1 3455
= 3455 1
+ 51 17
+ 127 3458
+ 51 112
+ 252 3460
= 3461 1
+ 51 133
+ 51 3450
= 3464 289
+ 1 252
= 1505 3466
spec 15 127 1226
spec 3467 17 3468
refl 3463
law 3470
subst 3465 133 3453 3469 3471
+ 252 289
+ 51 1505
= 3473 3474
+ 569 8
+ 5 1556
= 3476 3477
all 3478
spec 34 127 1226
spec 3479 51 3480
spec 3475 17 3481
subst 3462 3463 3454 3472 3482
= 3455 1505
= 356 1
+ 17 51
+ 1 112
= 113 3487
spec 15 17 1226
spec 3488 51 3489
+ 112 51
= 1 3491
= 3491 1
s 3231
s 3232
= 3495 193
refl 3494
law 3497
subst 3496 3231 17 3235 3498
addS 17 0
law 3500
subst 3493 3494 168 3499 3501
refl 3486
law 3503
subst 3492 3486 168 3502 3504
subst 3485 3486 3458 3490 3505
refl 3449
law 3507
subst 3484 168 3458 3506 3508
subst 3457 3459 3454 3483 3509
subst 3456 3449 3454 3510 3508
+ 3453 51
+ 112 252
+ 3513 51
= 3514 1
+ 51 127
+ 17 3516
+ 112 289
+ 51 113
= 3518 3519
+ 127 8
+ 5 128
= 3521 3522
all 3523
spec 34 17 1226
spec 3524 51 3525
spec 3520 127 3526
+ 127 51
+ 17 3528
+ 252 51
+ 112 3530
= 3531 113
spec 3467 51 3468
refl 3529
law 3534
subst 3532 3528 3516 3533 3535
+ 3513 1
+ 112 1505
= 3537 3538
+ 127 5
+ 3540 1
= 3541 3521
all 3542
spec 23 17 1226
spec 3543 127 3544
spec 3539 51 3545
subst 3515 3529 3517 3536 3546
subst 3515 3517 3454 3527 3547
s 3453
= 1 3514
+ 3453 0
s 3551
+ 3513 0
s 3553
= 3554 193
add0 3453
law 3556
refl 3552
law 3558
subst 3555 3551 3453 3557 3559
addS 3453 0
law 3561
subst 3515 3552 3549 3560 3562
refl 3512
law 3564
subst 3550 3512 3549 3563 3565
= 3451 193
refl 3448
law 3568
subst 3567 133 3453 3469 3569
subst 3452 3549 3512 3566 3570
subst 3452 3512 3454 3548 3571
subst 3452 3454 3449 3511 3572
+ 780 576
= 169 3574
imp 3575 89
all 3576
imp 3577 89
imp 3578 1243
all 3579
all 3580
+ 576 252
s 3582
* 3583 5
s 3584
= 2664 3585
imp 3586 89
all 3587
imp 3588 89
* 1 3585
+ 3590 2662
= 17 3591
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
imp 3589 3596
imp 3597 89
imp 3598 89
imp 3581 3599
imp 3600 89
imp 3601 89
imp 232 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
+ 1227 747
= 169 3611
imp 3612 89
all 3613
imp 3614 89
imp 3615 1289
all 3616
all 3617
s 1095
* 3619 5
s 3620
= 722 3621
imp 3622 89
all 3623
imp 3624 89
* 1 3621
+ 3626 112
= 17 3627
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
imp 3625 3632
imp 3633 89
imp 3634 89
imp 3618 3635
imp 3636 89
imp 3637 89
imp 232 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
s 3611
= 169 3647
imp 3648 89
all 3649
imp 3650 89
imp 3651 1289
all 3652
all 3653
* 112 780
s 3655
+ 3656 1
s 3619
* 3658 5
s 3659
= 3657 3660
imp 3661 89
all 3662
imp 3663 89
* 1 3660
+ 3665 3655
= 17 3666
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
imp 3664 3671
imp 3672 89
imp 3673 89
imp 3654 3674
imp 3675 89
imp 3676 89
imp 232 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 3646 3685
imp 850 1400
all 3687
all 3688
* 112 1227
s 3690
+ 3691 1
= 3692 859
imp 3693 89
all 3694
imp 3695 89
+ 864 3690
= 17 3697
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
imp 3696 3702
imp 3703 89
imp 3704 89
imp 3689 3705
imp 3706 89
imp 3707 89
imp 232 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 1414 3716
all 3717
spec 887 252 1226
spec 3718 133 3719
spec 3686 311 3720
= 2806 3621
imp 3722 89
all 3723
imp 3724 89
+ 3626 2804
= 17 3726
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
imp 3725 3731
imp 3732 89
imp 3733 89
imp 3618 3734
imp 3735 89
imp 3736 89
imp 232 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 1547 3745
spec 3746 1 1226
mp 2587 3747 1226
mp 3610 3721 3748
subst 3447 3448 3449 3573 3749
subst 3370 3371 148 3417 3750
intro 3751
mp 2589 1226 1226
intro 3753
intro 3754
mp 2591 1226 3755
intro 3756
dne 3757
mp 2589 3752 3758
intro 3759
mp 2587 1226 1226
intro 3761
intro 3762
mp 2591 1226 3763
intro 3764
dne 3765
mp 2587 3760 3766
intro 3767
mp 2592 3768 1226
mp 3334 1226 3769
intro 3770
gen 3771
mp 2594 3294 3772
intro 3773
dne 3774
intro 3775
gen 3776
intro 3777
gen 3778
mp 3083 3243 3779
intro 3780
gen 3781
gen 3782
gen 3783
mp 1141 3042 3784
intro 3785
= 619 2517
imp 3787 89
all 3788
imp 3789 89
+ 2522 127
= 17 3791
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
imp 3790 3796
imp 3797 89
imp 3798 89
imp 2514 3799
imp 3800 89
imp 3801 89
imp 232 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
imp 2542 104
imp 3810 3811
all 3812
all 3813
imp 1062 3814
all 3815
= 619 219
imp 3817 89
all 3818
imp 3819 89
+ 224 127
= 17 3821
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
imp 3820 3826
imp 3827 89
imp 3828 89
imp 2486 3829
imp 3830 89
imp 3831 89
imp 232 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
imp 2497 104
imp 3840 3841
all 3842
all 3843
ind 1062
= 17 1
imp 3097 945
spec 947 17 1226
spec 3847 1 3848
mp 2497 3849 1226
subst 2459 1 51 3850 2461
spec 3847 5 3848
mp 3840 3852 1226
subst 3846 51 1 3851 3853
intro 3854
intro 3855
gen 3856
gen 3857
mp 3844 3845 3858
= 17 2554
imp 3860 89
imp 2553 3861
imp 3862 89
imp 3863 89
all 3864
= 169 1568
imp 3866 89
all 3867
imp 3868 89
imp 3869 1080
all 3870
all 3871
s 846
* 3873 5
s 3874
= 722 3875
imp 3876 89
all 3877
imp 3878 89
* 1 3875
+ 3880 112
= 17 3881
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
imp 3879 3886
imp 3887 89
imp 3888 89
imp 3872 3889
imp 3890 89
imp 3891 89
imp 232 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 2354 1367
imp 3901 89
imp 3902 89
imp 232 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 3911 2590
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3900 3916
imp 850 1243
all 3918
all 3919
imp 3920 961
imp 3921 89
imp 3922 89
imp 232 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 976 1289
all 3932
all 3933
imp 3934 1011
imp 3935 89
imp 3936 89
imp 232 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 3945 3260
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3931 3950
all 3951
spec 1033 112 1226
spec 3952 17 3953
spec 3917 5 3954
mp 3810 3955 1226
= 17 2588
imp 3957 89
imp 3911 3958
imp 3959 89
imp 3960 89
all 3961
= 619 3875
imp 3963 89
all 3964
imp 3965 89
+ 3880 127
= 17 3967
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
imp 3966 3972
imp 3973 89
imp 3974 89
imp 3872 3975
imp 3976 89
imp 3977 89
imp 232 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
= 169 1648
imp 3987 89
all 3988
imp 3989 89
imp 3990 1243
all 3991
all 3992
s 1329
* 3994 5
s 3995
= 722 3996
imp 3997 89
all 3998
imp 3999 89
* 1 3996
+ 4001 112
= 17 4002
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
imp 4000 4007
imp 4008 89
imp 4009 89
imp 3993 4010
imp 4011 89
imp 4012 89
imp 232 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 2384 2205
imp 4022 89
imp 4023 89
imp 232 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 4032 3260
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4021 4037
spec 3290 112 3291
spec 4038 5 4039
mp 3986 4040 1226
= 112 17
= 127 1
* 17 569
= 4044 1
mp 3957 1226 1226
intro 4046
intro 4047
mp 3959 1226 4048
intro 4049
dne 4050
subst 2302 17 2588 4051 2311
= 4044 3258
imp 2354 1522
imp 4054 89
imp 4055 89
imp 232 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
= 1309 1570
imp 4065 89
all 4066
imp 4067 89
+ 1575 252
= 17 4069
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
imp 4068 4074
imp 4075 89
imp 4076 89
imp 2384 4077
imp 4078 89
imp 4079 89
imp 232 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 4032 3846
imp 4088 4089
imp 2913 104
imp 2413 4091
all 4092
spec 4093 5 1226
spec 4090 1 4094
= 112 253
imp 4096 89
imp 4064 4097
mp 4064 1226 1226
intro 4099
intro 4100
mp 4098 1226 4101
intro 4102
dne 4103
mp 4064 4095 4104
mp 3911 1226 1226
intro 4106
intro 4107
mp 3959 1226 4108
intro 4109
dne 4110
mp 3911 4105 4111
refl 253
law 4113
subst 4053 5 1 4112 4114
subst 4045 2588 17 4052 4115
mp 4096 1226 1226
intro 4117
intro 4118
mp 4098 1226 4119
intro 4120
dne 4121
subst 4043 253 17 4116 4122
mp 4042 1226 4123
intro 4124
gen 4125
mp 3962 4041 4126
intro 4127
dne 4128
mp 37 1226 4129
intro 4130
gen 4131
mp 3865 3956 4132
intro 4133
dne 4134
intro 4135
intro 4136
gen 4137
gen 4138
intro 4139
gen 4140
mp 3816 3859 4141
gen 4142
mp 1064 3786 4143
intro 4144
imp 3865 89
= 112 2588
imp 4147 89
imp 3911 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
* 620 17
s 4154
= 7 4155
imp 4156 89
all 4157
imp 4158 89
* 1 4155
+ 4160 5
= 112 4161
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
imp 4159 4166
imp 4167 89
imp 4168 89
all 4169
= 252 244
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
imp 242 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
all 4180
spec 393 5 1226
spec 4181 1 4182
spec 391 112 4183
= 127 3258
imp 4185 89
imp 4032 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
spec 4189 1 1226
= 127 225
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
imp 223 4197
imp 4198 89
= 569 244
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
imp 242 4204
imp 4205 89
= 569 1072
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
imp 1071 4211
imp 4212 89
imp 4206 4213
imp 1145 4214
all 4215
all 4216
= 169 1150
imp 4218 89
all 4219
imp 4220 89
+ 1155 17
= 127 4222
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
imp 4221 4227
imp 4228 89
imp 4229 89
imp 4217 4230
imp 4231 89
imp 4232 89
imp 4199 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
spec 3909 17 1226
* 51 17
s 4240
= 217 4241
imp 4242 89
all 4243
imp 4244 89
* 1 4241
+ 4246 51
= 112 4247
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
imp 4245 4252
imp 4253 89
* 256 127
s 4255
= 979 4256
imp 4257 89
all 4258
imp 4259 89
* 1 4256
+ 4261 977
= 252 4262
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
imp 4260 4267
imp 4268 89
imp 804 4269
imp 976 4270
all 4271
all 4272
imp 4273 4169
imp 4274 89
imp 4275 89
imp 4254 4276
imp 4277 89
spec 4236 5 1226
mp 4254 1226 1226
= 722 1568
imp 4281 89
all 4282
imp 4283 89
= 7 441
imp 4285 89
all 4286
imp 4287 89
* 1 441
+ 4289 5
= 569 4290
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
imp 4288 4295
imp 4296 89
s 356
* 4298 252
s 4299
= 1067 4300
imp 4301 89
all 4302
imp 4303 89
* 1 4300
+ 4305 1065
= 569 4306
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
imp 4304 4311
imp 4312 89
imp 4297 4313
imp 4284 4314
* 256 569
s 4316
= 1230 4317
imp 4318 89
all 4319
imp 4320 89
* 1 4317
+ 4322 1228
= 576 4323
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
imp 4321 4328
imp 4329 89
imp 585 4330
imp 3990 4331
all 4332
spec 4333 5 1226
spec 4315 1 4334
= 1619 1329
imp 4336 89
all 4337
imp 4338 89
= 722 747
imp 4340 89
all 4341
imp 4342 89
+ 747 1
= 4344 5
imp 4345 89
all 4346
imp 4347 89
imp 4348 1805
imp 4343 4349
= 619 17
imp 4351 89
all 4352
imp 4353 89
imp 108 1223
imp 4354 4355
all 4356
spec 125 6 1226
spec 4357 569 4358
spec 4350 846 4359
mp 976 4360 1226
spec 102 569 1226
mp 4339 4361 4362
mp 2511 4335 4363
mp 804 4364 1226
intro 4365
intro 4366
gen 4367
gen 4368
mp 4273 1226 4369
mp 4168 4370 1226
intro 4371
mp 4275 4280 4372
intro 4373
mp 4278 4279 4374
intro 4375
mp 4238 4239 4376
intro 4377
mp 3911 1226 4378
* 2515 17
s 4380
= 904 4381
imp 4382 89
all 4383
imp 4384 89
* 1 4381
+ 4386 902
= 112 4387
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
imp 4385 4392
imp 4393 89
= 619 4381
imp 4395 89
all 4396
imp 4397 89
+ 4386 127
= 112 4399
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
imp 4398 4404
imp 4405 89
* 3873 112
s 4407
= 1309 4408
imp 4409 89
all 4410
imp 4411 89
* 1 4408
+ 4413 252
= 127 4414
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
imp 4412 4419
imp 4420 89
= 7 4408
imp 4422 89
all 4423
imp 4424 89
+ 4413 5
= 127 4426
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
imp 4425 4431
imp 4432 89
imp 4433 4043
imp 4421 4434
* 3994 127
s 4436
= 169 4437
imp 4438 89
all 4439
imp 4440 89
* 1 4437
+ 4442 17
= 252 4443
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
imp 4441 4448
imp 4449 89
= 7 4437
imp 4451 89
all 4452
imp 4453 89
+ 4442 5
= 252 4455
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
imp 4454 4460
imp 4461 89
imp 4462 104
imp 4450 4463
all 4464
= 169 441
imp 4466 89
all 4467
imp 4468 89
+ 4289 17
= 569 4470
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
imp 4469 4475
imp 4476 89
imp 4297 104
imp 4477 4478
all 4479
all 4480
= 576 519
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
imp 517 4486
imp 4487 89
= 576 674
imp 4489 89
all 4490
imp 4491 89
imp 4492 89
imp 673 4493
imp 4494 89
imp 4495 104
imp 4488 4496
all 4497
all 4498
all 4499
spec 687 17 1226
spec 4500 5 4501
spec 4481 618 4502
spec 4465 112 4503
spec 4435 2588 4504
mp 4406 4505 1226
= 1309 620
imp 4507 89
all 4508
imp 4509 89
= 1318 846
imp 4511 89
all 4512
imp 4513 89
* 846 112
s 4515
= 7 4516
imp 4517 89
all 4518
imp 4519 89
* 1 4516
+ 4521 5
= 127 4522
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
imp 4520 4527
imp 4528 89
= 817 4408
imp 4530 89
all 4531
imp 4532 89
+ 4413 815
= 127 4534
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
imp 4533 4539
imp 4540 89
imp 4529 4541
imp 4514 4542
imp 2511 4270
all 4544
spec 4545 127 1226
spec 4543 1 4546
spec 92 618 1226
mp 4510 4547 4548
mp 4168 4549 1226
mp 4394 4506 4550
mp 4147 4379 4551
intro 4552
mp 4150 4192 4553
intro 4554
mp 4191 1226 4555
intro 4556
gen 4557
mp 4170 4184 4558
intro 4559
dne 4560
intro 4561
mp 960 1226 1226
intro 4563
intro 4564
mp 962 1226 4565
intro 4566
dne 4567
mp 960 4562 4568
intro 4569
mp 853 1226 1226
intro 4571
intro 4572
mp 962 1226 4573
intro 4574
dne 4575
mp 853 4570 4576
intro 4577
mp 963 1226 1226
intro 4579
intro 4580
mp 965 1226 4581
intro 4582
dne 4583
mp 963 4578 4584
intro 4585
mp 232 1226 1226
intro 4587
intro 4588
mp 965 1226 4589
intro 4590
dne 4591
mp 232 4586 4592
intro 4593
mp 966 4594 1226
mp 4153 1226 4595
intro 4596
gen 4597
mp 968 1226 4598
intro 4599
dne 4600
mp 4146 1226 4601
intro 4602
gen 4603
mp 971 1226 4604
intro 4605
dne 4606
intro 4607
gen 4608
gen 4609
gen 4610
mp 1034 4145 4611
intro 4612
= 5 51
= 619 4241
imp 4615 89
all 4616
imp 4617 89
+ 4246 127
= 112 4619
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
imp 4618 4624
imp 4625 89
= 7 4241
imp 4627 89
all 4628
imp 4629 89
+ 4246 5
= 112 4631
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
imp 4630 4636
imp 4637 89
= 112 1
imp 4638 4639
imp 4626 4640
* 51 112
s 4642
= 169 4643
imp 4644 89
all 4645
imp 4646 89
* 1 4643
+ 4648 17
= 127 4649
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
imp 4647 4654
imp 4655 89
= 7 4643
imp 4657 89
all 4658
imp 4659 89
+ 4648 5
= 127 4661
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
imp 4660 4666
imp 4667 89
imp 4668 104
imp 4656 4669
all 4670
= 569 519
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
imp 517 4676
imp 4677 89
= 569 674
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
imp 673 4683
imp 4684 89
imp 4685 104
imp 4678 4686
all 4687
all 4688
all 4689
spec 687 5 1226
spec 4690 1 4691
spec 685 0 4692
spec 4671 17 4693
spec 4641 51 4694
mp 932 4695 1226
mp 232 4696 1226
intro 4697
mp 932 1226 1226
intro 4699
intro 4700
mp 934 1226 4701
intro 4702
dne 4703
mp 932 4698 4704
intro 4705
mp 920 1226 1226
intro 4707
intro 4708
mp 934 1226 4709
intro 4710
dne 4711
mp 920 4706 4712
intro 4713
mp 935 1226 1226
intro 4715
intro 4716
mp 937 1226 4717
intro 4718
dne 4719
mp 935 4714 4720
intro 4721
mp 937 1226 4589
intro 4723
dne 4724
mp 232 4722 4725
intro 4726
mp 938 4727 1226
mp 1847 1226 4728
intro 4729
gen 4730
mp 940 1226 4731
intro 4732
dne 4733
mp 4614 1226 4734
intro 4735
gen 4736
mp 943 1226 4737
intro 4738
dne 4739
intro 4740
gen 4741
gen 4742
mp 948 4613 4743
intro 4744
+ 148 1
= 4746 17
imp 4747 89
all 4748
imp 4749 89
= 113 148
imp 4751 89
all 4752
imp 4753 89
= 128 146
imp 4755 89
all 4756
imp 4757 89
= 147 5
imp 4759 89
all 4760
imp 4761 89
imp 4762 692
imp 4758 4763
spec 1945 70 1946
spec 4764 5 4765
= 128 2716
imp 4767 89
all 4768
imp 4769 89
imp 302 4770
spec 332 17 1226
spec 4771 1 4772
imp 2446 302
imp 97 4774
spec 210 0 1226
spec 4775 1 4776
spec 97 1 1226
mp 97 4777 4778
refl 0
law 4780
subst 191 0 1 1226 4781
mp 191 1226 4782
intro 4783
mp 2446 4779 4784
mp 302 4773 4785
mp 4754 4766 4786
= 148 1
imp 4788 4762
spec 110 70 1226
spec 4789 5 4790
mp 894 4791 1226
mp 4750 4787 4792
intro 4793
= 5 0
* 17 0
mul0 17
law 4797
= 148 311
refl 70
law 4800
subst 4799 1 0 1226 4801
subst 4788 4796 0 4798 4802
= 1 148
subst 4804 70 5 1226 4801
subst 3846 70 0 4803 4805
mp 4795 1226 4806
intro 4807
mp 192 4794 4808
mp 117 1226 4809
intro 4810
gen 4811
mp 896 1226 4812
intro 4813
dne 4814
intro 4815
intro 4816
gen 4817
gen 4818
mp 901 4745 4819
intro 4820
imp 972 89
all 4822
imp 4823 89
imp 891 4824
all 4825
imp 944 89
all 4827
imp 4828 89
ind 891
spec 4827 51 1226
spec 287 1 1226
mp 287 4831 4832
intro 4833
mp 4829 4830 4834
imp 2542 89
all 4836
imp 4837 89
* 1 17
spec 4836 4839 1226
* 112 569
s 4841
+ 4842 1
= 4843 2517
imp 4844 89
all 4845
imp 4846 89
+ 2522 4841
= 17 4848
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
imp 4847 4853
imp 4854 89
imp 4855 89
imp 2514 4856
imp 4857 89
imp 4858 89
imp 232 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
imp 1022 4867
* 112 576
s 4869
+ 4870 1
= 4871 859
imp 4872 89
all 4873
imp 4874 89
+ 864 4869
= 17 4876
imp 4877 89
all 4878
imp 4879 89
imp 4880 89
imp 4875 4881
imp 4882 89
imp 4883 89
imp 2565 4884
imp 4885 89
imp 4886 89
imp 232 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
all 4893
imp 4894 89
imp 1094 4895
all 4896
spec 887 17 1226
spec 4897 5 4898
spec 4868 1 4899
mp 845 4900 1226
mp 884 4840 4901
intro 4902
mp 4838 1226 4903
intro 4904
gen 4905
mp 890 1226 4906
intro 4907
dne 4908
intro 4909
gen 4910
mp 4826 4835 4911
gen 4912
mp 893 4821 4913
intro 4914
* 127 569
s 4916
+ 4917 1
= 4918 2517
imp 4919 89
all 4920
imp 4921 89
+ 2522 4916
= 17 4923
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
imp 4922 4928
imp 4929 89
imp 4930 89
imp 2514 4931
imp 4932 89
imp 4933 89
imp 232 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
* 252 576
s 4943
+ 4944 1
= 4945 3875
imp 4946 89
all 4947
imp 4948 89
+ 3880 4943
= 17 4950
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
imp 4949 4955
imp 4956 89
imp 4957 89
imp 3872 4958
imp 4959 89
imp 4960 89
imp 232 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
= 7 438
imp 4970 89
all 4971
imp 4972 89
* 1 438
+ 4974 5
= 569 4975
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
imp 4973 4980
imp 4981 89
imp 4982 251
imp 3869 4983
all 4984
all 4985
imp 4986 89
imp 4957 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
all 4993
imp 585 251
imp 3990 4995
all 4996
all 4997
imp 4998 89
imp 4009 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
* 17 127
= 780 749
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
imp 746 5013
imp 5014 89
imp 5015 251
imp 740 5016
all 5017
all 5018
imp 5019 89
imp 736 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
all 5028
all 5029
spec 772 5 1226
spec 5030 1 5031
spec 770 356 5032
spec 5007 5008 5033
* 569 747
s 5035
+ 5036 1
= 5037 3996
imp 5038 89
all 5039
imp 5040 89
+ 4001 5035
= 17 5042
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
imp 5041 5047
imp 5048 89
imp 5049 89
imp 3993 5050
imp 5051 89
imp 5052 89
imp 232 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
s 1227
= 169 5062
imp 5063 89
all 5064
imp 5065 89
imp 5066 1289
all 5067
all 5068
* 576 780
s 5070
+ 5071 1
s 1568
* 5073 5
s 5074
= 5072 5075
imp 5076 89
all 5077
imp 5078 89
* 1 5075
+ 5080 5070
= 17 5081
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
imp 5079 5086
imp 5087 89
imp 5088 89
imp 5069 5089
imp 5090 89
imp 5091 89
imp 232 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
= 112 225
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
imp 223 5105
imp 5106 89
= 252 1235
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
imp 1234 5112
imp 5113 89
imp 4177 5114
imp 3990 5115
all 5116
all 5117
= 112 5042
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
imp 5041 5123
imp 5124 89
imp 5125 89
imp 5118 5126
imp 5127 89
imp 5128 89
imp 5107 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
spec 5098 5 1226
spec 5132 1 1226
= 217 4643
imp 5137 89
all 5138
imp 5139 89
+ 4648 51
= 127 5141
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
imp 5140 5146
imp 5147 89
= 289 846
imp 5149 89
all 5150
imp 5151 89
= 289 1329
imp 5153 89
all 5154
imp 5155 89
* 51 127
s 5157
= 7 5158
imp 5159 89
all 5160
imp 5161 89
* 1 5158
+ 5163 5
= 252 5164
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
imp 5162 5169
imp 5170 89
imp 5171 4638
imp 5156 5172
spec 4985 0 1226
spec 5173 51 5174
spec 293 252 1226
mp 5152 5175 5176
mp 5148 5177 1226
mp 232 1226 5178
= 5 576
imp 5180 89
* 256 252
s 5182
= 1067 5183
imp 5184 89
all 5185
imp 5186 89
* 1 5183
+ 5188 1065
= 569 5189
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
imp 5187 5194
imp 5195 89
+ 256 1
= 5197 1568
imp 5198 89
all 5199
imp 5200 89
+ 4298 1
= 5202 1648
imp 5203 89
all 5204
imp 5205 89
* 4298 569
s 5207
= 7 5208
imp 5209 89
all 5210
imp 5211 89
* 1 5208
+ 5213 5
= 576 5214
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
imp 5212 5219
imp 5220 89
* 4298 127
s 5222
= 7 5223
imp 5224 89
all 5225
imp 5226 89
* 1 5223
+ 5228 5
= 252 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 5227 5234
imp 5235 89
imp 5221 5236
imp 5206 5237
* 1 747
imp 756 4982
imp 5066 5240
all 5241
spec 5242 6 1226
spec 5238 5239 5243
= 5202 6
imp 5245 89
all 5246
imp 5247 89
imp 1805 5248
spec 175 6 1226
spec 5249 576 5250
mp 1145 5251 1226
mp 5201 5244 5252
= 722 780
imp 5254 89
all 5255
imp 5256 89
* 356 569
s 5258
= 7 5259
imp 5260 89
all 5261
imp 5262 89
* 1 5259
+ 5264 5
= 576 5265
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
imp 5263 5270
imp 5271 89
= 1230 5208
imp 5273 89
all 5274
imp 5275 89
+ 5213 1228
= 576 5277
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
imp 5276 5282
imp 5283 89
imp 5272 5284
imp 5257 5285
* 256 576
s 5287
= 1276 5288
imp 5289 89
all 5290
imp 5291 89
* 1 5288
+ 5293 1274
= 747 5294
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
imp 5292 5299
imp 5300 89
imp 756 5301
imp 1564 5302
all 5303
spec 5304 5 1226
spec 5286 1 5305
mp 1145 5306 1226
all 5242
s 1273
= 169 5309
imp 5310 89
all 5311
imp 5312 89
imp 5313 790
all 5314
all 5315
= 722 1648
imp 5317 89
all 5318
imp 5319 89
imp 681 5272
imp 5320 5321
imp 5316 5322
s 1384
= 169 5324
imp 5325 89
all 5326
imp 5327 89
* 168 780
s 5329
= 7 5330
imp 5331 89
all 5332
imp 5333 89
* 1 5330
+ 5335 5
= 1227 5336
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
imp 5334 5341
imp 5342 89
imp 5343 756
imp 5328 5344
all 5345
all 5346
imp 4982 756
imp 5066 5348
imp 5347 5349
all 5350
* 168 1227
s 5352
= 7 5353
imp 5354 89
all 5355
imp 5356 89
* 1 5353
+ 5358 5
= 1273 5359
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
imp 5357 5364
imp 5365 89
imp 5366 789
imp 568 5367
all 5368
all 5369
imp 585 789
imp 797 5371
imp 5370 5372
all 5373
all 5374
* 168 1273
s 5376
= 7 5377
imp 5378 89
all 5379
imp 5380 89
* 1 5377
+ 5382 5
= 1384 5383
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
imp 5381 5388
imp 5389 89
= 1227 578
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
imp 575 5395
imp 5396 89
imp 5390 5397
imp 568 5398
all 5399
all 5400
= 747 700
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
imp 698 5406
imp 5407 89
imp 5408 5343
imp 797 5409
imp 5401 5410
all 5411
all 5412
all 5413
* 168 1384
s 5415
= 7 5416
imp 5417 89
all 5418
imp 5419 89
* 1 5416
+ 5421 5
= 1628 5422
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
imp 5420 5427
imp 5428 89
imp 5429 585
imp 568 5430
all 5431
all 5432
imp 804 5366
imp 797 5434
imp 5433 5435
all 5436
all 5437
all 5438
all 5439
= 1700 782
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
imp 779 5445
imp 5446 89
imp 5447 585
imp 568 5448
all 5449
all 5450
= 1384 578
imp 5452 89
all 5453
imp 5454 89
imp 5455 89
imp 575 5456
imp 5457 89
imp 804 5458
imp 797 5459
imp 5451 5460
all 5461
all 5462
all 5463
all 5464
all 5465
spec 813 252 1226
spec 5466 127 5467
spec 5440 112 5468
spec 5414 17 5469
spec 5375 1329 5470
spec 5351 5 5471
spec 5323 1 5472
mp 5308 5473 1226
mp 3869 5474 1226
mp 251 5475 1226
mp 4982 5307 5476
mp 5196 5253 5477
intro 5478
= 25 747
imp 5480 89
all 5481
imp 5482 89
imp 3846 89
imp 5484 1805
imp 121 5485
spec 210 5 1226
spec 5486 576 5487
= 722 6
imp 5489 89
all 5490
imp 5491 89
imp 5492 121
spec 325 5 1226
spec 5493 576 5494
mp 3869 5495 1226
mp 5483 5488 5496
mp 5181 5497 1226
mp 1145 5479 5498
mp 1079 1226 5499
intro 5500
* 17 1227
s 5502
+ 5503 1
s 6
* 5505 127
s 5506
= 5504 5507
imp 5508 89
all 5509
imp 5510 89
* 1 5507
+ 5512 5502
= 252 5513
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
imp 5511 5518
imp 5519 89
subst 2602 5 576 1226 2610
s 1648
* 5522 127
s 5523
= 1230 5524
imp 5525 89
all 5526
imp 5527 89
* 1 5524
+ 5529 1228
= 252 5530
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
imp 5528 5535
imp 5536 89
* 1568 112
s 5538
= 7 5539
imp 5540 89
all 5541
imp 5542 89
* 1 5539
+ 5544 5
= 127 5545
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
imp 5543 5550
imp 5551 89
= 1330 5539
imp 5553 89
all 5554
imp 5555 89
+ 5544 576
= 127 5557
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
imp 5556 5562
imp 5563 89
* 1648 127
s 5565
= 1913 5566
imp 5567 89
all 5568
imp 5569 89
* 1 5566
+ 5571 747
= 252 5572
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
imp 5570 5577
imp 5578 89
= 7 5566
imp 5580 89
all 5581
imp 5582 89
+ 5571 5
= 252 5584
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
imp 5583 5589
imp 5590 89
= 576 1
imp 5591 5592
imp 5579 5593
* 5062 252
s 5595
= 169 5596
imp 5597 89
all 5598
imp 5599 89
* 1 5596
+ 5601 17
= 569 5602
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
imp 5600 5607
imp 5608 89
= 7 5596
imp 5610 89
all 5611
imp 5612 89
+ 5601 5
= 569 5614
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
imp 5613 5619
imp 5620 89
imp 5621 104
imp 5609 5622
all 5623
= 169 5259
imp 5625 89
all 5626
imp 5627 89
+ 5264 17
= 576 5629
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
imp 5628 5634
imp 5635 89
imp 5272 104
imp 5636 5637
all 5638
all 5639
= 747 519
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
imp 517 5645
imp 5646 89
= 747 674
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
imp 673 5652
imp 5653 89
imp 5654 104
imp 5647 5655
all 5656
all 5657
all 5658
spec 687 112 1226
spec 5659 17 5660
spec 5640 576 5661
spec 5624 569 5662
spec 5594 1 5663
* 1568 252
s 5665
= 1330 5666
imp 5667 89
all 5668
imp 5669 89
* 1 5666
+ 5671 576
= 569 5672
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
imp 5670 5677
imp 5678 89
= 1913 1568
imp 5680 89
all 5681
imp 5682 89
+ 1648 1
= 5684 1648
imp 5685 89
all 5686
imp 5687 89
* 1648 569
s 5689
= 7 5690
imp 5691 89
all 5692
imp 5693 89
* 1 5690
+ 5695 5
= 576 5696
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
imp 5694 5701
imp 5702 89
imp 5703 5591
imp 5688 5704
spec 5242 576 1226
spec 5705 569 5706
spec 92 1329 1226
mp 5683 5707 5708
mp 5679 5709 1226
mp 5564 5664 5710
= 169 482
imp 5712 89
all 5713
imp 5714 89
* 1 482
+ 5716 17
= 252 5717
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
imp 5715 5722
imp 5723 89
subst 5724 5 576 1226 1226
mp 5552 5711 5725
subst 5537 569 1 5726 1226
subst 5520 576 5 5521 5727
mp 1079 1226 5728
intro 5729
mp 5181 5501 5730
intro 5731
dne 5732
intro 5733
intro 5734
gen 5735
gen 5736
mp 3872 1226 5737
mp 4957 5738 1226
intro 5739
mp 4960 5179 5740
intro 5741
mp 4963 5136 5742
intro 5743
mp 5134 5135 5744
intro 5745
intro 5746
mp 4986 1226 1226
intro 5748
intro 5749
mp 4988 1226 5750
intro 5751
dne 5752
mp 4986 5747 5753
intro 5754
mp 4957 1226 1226
intro 5756
intro 5757
mp 4988 1226 5758
intro 5759
dne 5760
mp 4957 5755 5761
intro 5762
mp 4989 5763 1226
mp 5100 1226 5764
intro 5765
gen 5766
mp 4991 1226 5767
intro 5768
dne 5769
mp 5061 1226 5770
intro 5771
gen 5772
mp 4994 5034 5773
intro 5774
dne 5775
intro 5776
mp 736 1226 1226
intro 5778
intro 5779
mp 835 1226 5780
intro 5781
dne 5782
mp 736 5777 5783
intro 5784
mp 833 1226 1226
intro 5786
intro 5787
mp 835 1226 5788
intro 5789
dne 5790
mp 833 5785 5791
intro 5792
mp 836 1226 1226
intro 5794
intro 5795
mp 838 1226 5796
intro 5797
dne 5798
mp 836 5793 5799
intro 5800
mp 838 1226 4589
intro 5802
dne 5803
mp 232 5801 5804
intro 5805
mp 839 5806 1226
mp 4969 1226 5807
intro 5808
gen 5809
mp 841 1226 5810
intro 5811
dne 5812
mp 4942 1226 5813
intro 5814
gen 5815
mp 844 1226 5816
intro 5817
dne 5818
intro 5819
gen 5820
gen 5821
gen 5822
mp 888 4915 5823
intro 5824
* 356 576
s 5826
= 7 5827
imp 5828 89
all 5829
imp 5830 89
* 1 5827
+ 5832 5
= 747 5833
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
imp 5831 5838
imp 5839 89
imp 5840 89
all 5841
imp 789 89
all 5843
imp 5844 89
= 1227 244
imp 5846 89
all 5847
imp 5848 89
imp 5849 89
imp 242 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
all 5855
spec 393 569 1226
spec 5856 252 5857
spec 5845 5 5858
= 169 5827
imp 5860 89
all 5861
imp 5862 89
+ 5832 17
= 747 5864
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
imp 5863 5869
imp 5870 89
* 618 747
s 5872
= 7 5873
imp 5874 89
all 5875
imp 5876 89
* 1 5873
+ 5878 5
= 780 5879
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
imp 5877 5884
imp 5885 89
* 618 569
s 5887
= 169 5888
imp 5889 89
all 5890
imp 5891 89
* 1 5888
+ 5893 17
= 576 5894
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
imp 5892 5899
imp 5900 89
= 7 5888
imp 5902 89
all 5903
imp 5904 89
+ 5893 5
= 576 5906
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
imp 5905 5911
imp 5912 89
imp 5913 104
imp 5901 5914
* 620 576
s 5916
= 169 5917
imp 5918 89
all 5919
imp 5920 89
* 1 5917
+ 5922 17
= 747 5923
imp 5924 89
all 5925
imp 5926 89
imp 5927 89
imp 5921 5928
imp 5929 89
= 7 5917
imp 5931 89
all 5932
imp 5933 89
+ 5922 5
= 747 5935
imp 5936 89
all 5937
imp 5938 89
imp 5939 89
imp 5934 5940
imp 5941 89
imp 5942 104
imp 5930 5943
all 5944
* 356 747
s 5946
= 169 5947
imp 5948 89
all 5949
imp 5950 89
* 1 5947
+ 5952 17
= 780 5953
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
imp 5951 5958
imp 5959 89
= 7 5947
imp 5961 89
all 5962
imp 5963 89
+ 5952 5
= 780 5965
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
imp 5964 5970
imp 5971 89
imp 5972 104
imp 5960 5973
all 5974
all 5975
= 1227 519
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
imp 517 5981
imp 5982 89
= 1227 674
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
imp 673 5988
imp 5989 89
imp 5990 104
imp 5983 5991
all 5992
all 5993
all 5994
spec 687 252 1226
spec 5995 127 5996
spec 5976 17 5997
spec 5945 1 5998
spec 5915 5 5999
= 722 127
imp 6001 89
all 6002
imp 6003 89
= 619 252
imp 6005 89
all 6006
imp 6007 89
imp 5886 5913
imp 6008 6009
imp 740 5344
all 6011
spec 6012 17 1226
spec 6010 1 6013
mp 6004 6014 1226
mp 5840 6015 1226
mp 4297 6000 6016
mp 4477 6017 1226
subst 5886 1 5 6018 1226
mp 5871 1226 6019
intro 6020
gen 6021
mp 5842 5859 6022
intro 6023
dne 6024
intro 6025
intro 6026
intro 6027
gen 6028
gen 6029
gen 6030
gen 6031
gen 6032
gen 6033
gen 6034
mp 814 5825 6035
intro 6036
imp 421 341
imp 302 6038
all 6039
+ 252 17
+ 6041 1
= 6042 5
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
imp 6040 6047
imp 6048 89
imp 6049 89
imp 302 6050
imp 6051 89
imp 6052 89
all 6053
+ 569 112
+ 6055 1
= 6056 5
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
imp 344 6061
imp 6062 89
imp 6063 89
imp 302 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
spec 354 113 1226
spec 6069 5 6070
imp 789 251
imp 976 6072
all 6073
all 6074
imp 6075 89
imp 1046 6076
imp 6077 89
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
all 6082
imp 6083 89
imp 756 707
imp 740 6085
all 6086
all 6087
imp 6088 89
all 6089
= 8 252
imp 6091 89
all 6092
imp 6093 89
imp 6094 341
imp 302 6095
all 6096
= 1556 5
imp 6098 89
all 6099
imp 6100 89
imp 789 707
imp 976 6102
all 6103
all 6104
imp 6105 89
all 6106
imp 6107 89
imp 6101 6108
imp 6097 6109
imp 302 6110
= 1619 5
imp 6112 89
all 6113
imp 6114 89
imp 5343 707
imp 568 6116
all 6117
all 6118
imp 6119 89
all 6120
imp 6121 89
imp 6115 6122
imp 344 6123
imp 302 6124
all 6125
= 1273 578
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
imp 575 6131
imp 6132 89
imp 6133 707
imp 568 6134
all 6135
all 6136
imp 6137 89
all 6138
imp 6139 89
imp 4348 6140
imp 344 6141
imp 302 6142
all 6143
all 6144
spec 720 127 1226
spec 6145 112 6146
spec 6126 17 6147
spec 6111 1 6148
mp 302 6149 1226
mp 6040 6150 1226
= 1505 6041
imp 6152 89
all 6153
imp 6154 89
= 1556 6055
imp 6156 89
all 6157
imp 6158 89
imp 6060 6101
imp 6159 6160
= 1619 17
imp 6162 89
all 6163
imp 6164 89
imp 108 6115
imp 6165 6166
all 6167
spec 125 127 1226
spec 6168 3540 6169
spec 6161 1 6170
= 3540 3540
spec 6153 5 1226
refl 3540
law 6174
mp 6172 6173 6175
intro 6176
mp 6155 6171 6177
mp 6046 6178 1226
mp 1942 6151 6179
imp 5343 251
imp 1145 6181
all 6182
all 6183
imp 6184 89
imp 1960 6185
imp 6186 89
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
all 6191
imp 6192 89
* 620 112
s 6194
= 619 6195
imp 6196 89
all 6197
imp 6198 89
* 1 6195
+ 6200 127
= 5 6201
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
imp 6199 6206
imp 6207 89
= 127 4975
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
imp 4973 6213
imp 6214 89
= 112 4975
imp 6216 89
all 6217
imp 6218 89
imp 6219 89
imp 4973 6220
imp 6221 89
imp 6215 6222
imp 976 6223
all 6224
all 6225
imp 6226 89
imp 6208 6227
imp 6228 89
imp 6229 89
all 6230
imp 6094 473
imp 302 6232
all 6233
imp 1818 554
imp 302 6235
all 6236
* 846 127
s 6238
= 169 6239
imp 6240 89
all 6241
imp 6242 89
* 1 6239
+ 6244 17
= 5 6245
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
imp 6243 6250
imp 6251 89
= 252 578
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
imp 575 6257
imp 6258 89
imp 6259 592
imp 1145 6260
all 6261
all 6262
imp 6263 89
imp 6252 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
imp 337 6269
imp 6237 6270
imp 550 6271
imp 337 425
imp 302 6273
all 6274
= 5 4470
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
imp 4469 6280
imp 6281 89
= 569 749
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
imp 746 6287
imp 6288 89
= 112 749
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
imp 746 6294
imp 6295 89
imp 6289 6296
imp 568 6297
all 6298
all 6299
imp 6300 89
imp 6282 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
imp 421 6306
imp 6275 6307
imp 417 6308
all 6309
spec 608 1 1226
spec 607 5 6311
spec 6310 112 6312
spec 6272 17 6313
mp 298 6314 1226
mp 6234 6315 1226
= 6056 17
imp 6317 89
all 6318
imp 6319 89
= 113 6055
imp 6321 89
all 6322
imp 6323 89
+ 576 127
= 128 6325
imp 6326 89
all 6327
imp 6328 89
+ 6325 1
= 6330 5
imp 6331 89
all 6332
imp 6333 89
imp 6334 692
imp 6329 6335
spec 1945 6041 1946
spec 6336 5 6337
+ 17 252
= 6339 6041
spec 6322 252 1226
spec 3488 252 3489
mp 6340 6341 6342
intro 6343
mp 6324 6338 6344
mp 6320 6345 1226
mp 117 6316 6346
imp 5366 251
imp 1348 6348
all 6349
all 6350
imp 6351 89
imp 1988 6352
imp 6353 89
imp 6354 89
all 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
spec 6358 1 1226
imp 789 6222
imp 976 6362
all 6363
all 6364
imp 6365 89
imp 6208 6366
imp 6367 89
spec 6188 17 1226
mp 6208 1226 1226
= 252 5265
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
imp 5263 6375
imp 6376 89
= 127 5265
imp 6378 89
all 6379
imp 6380 89
imp 6381 89
imp 5263 6382
imp 6383 89
imp 6377 6384
imp 4343 6385
= 252 749
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
imp 746 6391
imp 6392 89
imp 6289 6393
imp 1348 6394
all 6395
spec 6396 5 1226
spec 6386 1 6397
mp 976 6398 1226
* 356 780
s 6400
= 7 6401
imp 6402 89
all 6403
imp 6404 89
* 1 6401
+ 6406 5
= 1227 6407
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
imp 6405 6412
imp 6413 89
imp 6414 6377
imp 4343 6415
imp 5366 6289
imp 1348 6417
all 6418
spec 6419 5 1226
spec 6416 1 6420
mp 976 6421 1226
mp 789 6422 1226
mp 6215 6399 6423
intro 6424
intro 6425
gen 6426
gen 6427
mp 6365 6370 6428
intro 6429
mp 6368 6369 6430
intro 6431
mp 6190 6361 6432
intro 6433
intro 6434
mp 6226 1226 1226
intro 6436
intro 6437
mp 6228 1226 6438
intro 6439
dne 6440
mp 6226 6435 6441
intro 6442
intro 6370
intro 6444
mp 6228 1226 6445
intro 6446
dne 6447
mp 6208 6443 6448
intro 6449
mp 6229 6450 1226
mp 6360 1226 6451
intro 6452
gen 6453
mp 6231 6347 6454
intro 6455
dne 6456
mp 6193 1226 6457
intro 6458
gen 6459
mp 6090 6180 6460
intro 6461
dne 6462
intro 6463
mp 6046 1226 1226
intro 6465
intro 6466
mp 6048 1226 6467
intro 6468
dne 6469
mp 6046 6464 6470
intro 6471
mp 6040 1226 1226
intro 6473
intro 6474
mp 6048 1226 6475
intro 6476
dne 6477
mp 6040 6472 6478
intro 6479
mp 6049 1226 1226
intro 6481
intro 6482
mp 6051 1226 6483
intro 6484
dne 6485
mp 6049 6480 6486
intro 6487
mp 302 1226 1226
intro 6489
intro 6490
mp 6051 1226 6491
intro 6492
dne 6493
mp 302 6488 6494
intro 6495
mp 6052 6496 1226
mp 6084 1226 6497
intro 6498
gen 6499
mp 6054 6071 6500
intro 6501
dne 6502
gen 6503
gen 6504
gen 6505
gen 6506
mp 773 6037 6507
intro 6508
= 169 127
imp 6510 89
all 6511
imp 6512 89
imp 756 6222
imp 6513 6514
all 6515
all 6516
imp 6517 89
all 6518
imp 6519 89
imp 337 6520
all 6521
= 25 17
imp 6523 89
all 6524
imp 6525 89
spec 6521 5 1226
spec 92 5 1226
mp 6526 6527 6528
intro 6529
= 169 618
imp 6531 89
all 6532
imp 6533 89
imp 6534 6514
all 6535
all 6536
imp 6537 89
all 6538
imp 6539 89
imp 480 6540
imp 6521 6541
all 6542
= 2 17
imp 6544 89
all 6545
imp 6546 89
imp 236 708
all 6548
all 6549
imp 6550 89
all 6551
imp 6552 89
imp 6547 6553
ind 6521
= 0 244
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
imp 242 6560
imp 6561 89
imp 4982 6562
imp 236 6563
all 6564
all 6565
spec 6551 0 1226
= 169 17
imp 6568 89
all 6569
imp 6570 89
spec 181 5 1226
= 722 0
imp 6573 89
all 6574
imp 6575 89
imp 97 1805
imp 6576 6577
spec 4357 0 4358
spec 6578 5 6579
mp 236 6580 1226
mp 6547 6581 2313
mp 6571 6572 6582
intro 6583
dne 6584
intro 6585
intro 6586
gen 6587
gen 6588
mp 6566 6567 6589
intro 6590
intro 6591
mp 6554 6555 6592
mp 337 1226 1226
= 169 620
imp 6595 89
all 6596
imp 6597 89
imp 789 592
imp 6598 6599
all 6600
all 6601
imp 6602 89
all 6603
imp 6604 89
imp 5272 89
all 6606
imp 756 89
all 6608
imp 6609 89
= 780 244
imp 6611 89
all 6612
imp 6613 89
imp 6614 89
imp 242 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
all 6620
spec 393 252 1226
spec 6621 127 6622
spec 6610 5 6623
imp 5343 6296
imp 850 6625
all 6626
all 6627
imp 6628 89
all 6629
imp 6630 89
* 618 252
s 6632
= 169 6633
imp 6634 89
all 6635
imp 6636 89
* 1 6633
+ 6638 17
= 5 6639
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
imp 6637 6644
imp 6645 89
imp 6393 6296
imp 740 6647
all 6648
all 6649
imp 6650 89
imp 6646 6651
imp 6652 89
imp 6653 89
all 6654
= 59 569
imp 6656 89
all 6657
imp 6658 89
imp 6094 6659
imp 302 6660
all 6661
* 620 569
s 6663
= 169 6664
imp 6665 89
all 6666
imp 6667 89
* 1 6664
+ 6669 17
= 5 6670
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
imp 6668 6675
imp 6676 89
= 569 782
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
imp 779 6682
imp 6683 89
= 112 782
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
imp 779 6689
imp 6690 89
imp 6684 6691
imp 976 6692
all 6693
all 6694
imp 6695 89
imp 6677 6696
imp 6697 89
imp 6698 89
all 6699
imp 6700 89
imp 6094 6701
imp 6662 6702
imp 1206 6703
= 59 576
imp 6705 89
all 6706
imp 6707 89
imp 337 6708
imp 302 6709
all 6710
= 5 5864
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
imp 5863 6716
imp 6717 89
= 576 5336
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
imp 5334 6723
imp 6724 89
= 112 5336
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
imp 5334 6730
imp 6731 89
imp 6725 6732
imp 568 6733
all 6734
all 6735
imp 6736 89
imp 6718 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
imp 1818 6742
imp 6711 6743
imp 1500 6744
all 6745
= 747 578
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
imp 575 6751
imp 6752 89
imp 6753 592
imp 568 6754
all 6755
all 6756
imp 6757 89
imp 564 6758
imp 6759 89
imp 6760 89
all 6761
imp 6762 89
imp 337 6763
imp 557 6764
imp 550 6765
all 6766
all 6767
spec 608 5 1226
spec 6768 112 6769
spec 6746 17 6770
spec 6704 1 6771
mp 417 6772 1226
imp 1418 6659
imp 302 6774
spec 6775 1 1226
mp 302 6776 1226
= 128 569
imp 6778 89
all 6779
imp 6780 89
= 25 252
imp 6782 89
all 6783
imp 6784 89
imp 1942 108
imp 6785 6786
spec 125 1 1226
spec 124 112 6788
spec 6787 252 6789
mp 421 6790 1226
mp 6781 6791 1226
mp 1818 6777 6792
intro 6793
intro 6794
gen 6795
mp 428 6773 6796
= 1619 127
imp 6798 89
all 6799
imp 6800 89
imp 4348 108
imp 5483 6802
spec 124 569 6788
spec 6803 112 6804
* 618 576
s 6806
= 7 6807
imp 6808 89
all 6809
imp 6810 89
* 1 6807
+ 6812 5
= 747 6813
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
imp 6811 6818
imp 6819 89
imp 6820 2185
= 8 780
imp 6822 89
all 6823
imp 6824 89
imp 789 6825
all 6826
= 8 1227
imp 6828 89
all 6829
imp 6830 89
imp 5852 6831
all 6832
all 6833
spec 613 569 1226
spec 6834 252 6835
spec 6827 17 6836
spec 6821 1 6837
mp 5272 6838 1226
mp 1418 6805 6839
mp 6801 6840 1226
mp 421 6797 6841
imp 5366 6691
imp 2511 6843
all 6844
all 6845
imp 6846 89
all 6847
imp 6848 89
spec 6847 1 1226
= 5 252
imp 6851 89
= 722 576
imp 6853 89
all 6854
imp 6855 89
= 569 5965
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
imp 5964 6861
imp 6862 89
= 127 5965
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
imp 5964 6868
imp 6869 89
imp 6863 6870
imp 6856 6871
= 252 5336
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
imp 5334 6877
imp 6878 89
imp 6725 6879
imp 1145 6880
all 6881
spec 6882 5 1226
spec 6872 1 6883
mp 740 6884 1226
* 356 1227
s 6886
= 7 6887
imp 6888 89
all 6889
imp 6890 89
* 1 6887
+ 6892 5
= 1273 6893
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
imp 6891 6898
imp 6899 89
imp 6900 6863
imp 6856 6901
imp 5390 6725
imp 1145 6903
all 6904
spec 6905 5 1226
spec 6902 1 6906
mp 740 6907 1226
mp 5343 6908 1226
mp 6393 6885 6909
intro 6910
= 25 569
imp 6912 89
all 6913
imp 6914 89
spec 5486 252 5487
spec 5493 252 5494
mp 850 6917 1226
mp 6915 6916 6918
mp 6852 6919 1226
mp 740 6911 6920
mp 6296 1226 6921
intro 6922
* 6 747
s 6924
= 169 6925
imp 6926 89
all 6927
imp 6928 89
* 1 6925
+ 6930 17
= 127 6931
imp 6932 89
all 6933
imp 6934 89
imp 6935 89
imp 6929 6936
imp 6937 89
subst 2602 5 252 1226 2610
* 846 780
s 6940
= 7 6941
imp 6942 89
all 6943
imp 6944 89
* 1 6941
+ 6946 5
= 1227 6947
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
imp 6945 6952
imp 6953 89
* 1329 747
s 6955
= 7 6956
imp 6957 89
all 6958
imp 6959 89
* 1 6956
+ 6961 5
= 127 6962
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
imp 6960 6967
imp 6968 89
= 619 6941
imp 6970 89
all 6971
imp 6972 89
+ 6946 127
= 1227 6974
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
imp 6973 6979
imp 6980 89
* 1329 1227
s 6982
= 1309 6983
imp 6984 89
all 6985
imp 6986 89
* 1 6983
+ 6988 252
= 1273 6989
imp 6990 89
all 6991
imp 6992 89
imp 6993 89
imp 6987 6994
imp 6995 89
= 7 6983
imp 6997 89
all 6998
imp 6999 89
+ 6988 5
= 1273 7001
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
imp 7000 7006
imp 7007 89
imp 7008 4043
imp 6996 7009
* 1568 1273
s 7011
= 169 7012
imp 7013 89
all 7014
imp 7015 89
* 1 7012
+ 7017 17
= 1384 7018
imp 7019 89
all 7020
imp 7021 89
imp 7022 89
imp 7016 7023
imp 7024 89
= 7 7012
imp 7026 89
all 7027
imp 7028 89
+ 7017 5
= 1384 7030
imp 7031 89
all 7032
imp 7033 89
imp 7034 89
imp 7029 7035
imp 7036 89
imp 7037 104
imp 7025 7038
all 7039
* 356 1384
s 7041
= 169 7042
imp 7043 89
all 7044
imp 7045 89
* 1 7042
+ 7047 17
= 1628 7048
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
imp 7046 7053
imp 7054 89
= 7 7042
imp 7056 89
all 7057
imp 7058 89
+ 7047 5
= 1628 7060
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
imp 7059 7065
imp 7066 89
imp 7067 104
imp 7055 7068
all 7069
all 7070
= 1700 519
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
imp 517 7076
imp 7077 89
= 1700 674
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
imp 673 7083
imp 7084 89
imp 7085 104
imp 7078 7086
all 7087
all 7088
all 7089
spec 687 780 1226
spec 7090 747 7091
spec 7071 252 7092
spec 7040 112 7093
spec 7010 1 7094
mp 6981 7095 1226
mp 6954 7096 1226
subst 6969 112 1 7097 1226
intro 7098
* 6 1227
s 7100
= 169 7101
imp 7102 89
all 7103
imp 7104 89
* 1 7101
+ 7106 17
= 1273 7107
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
imp 7105 7112
imp 7113 89
= 1 569
refl 252
law 7116
subst 7115 252 5 6939 7117
subst 7114 5 252 7118 1226
mp 6954 7099 7119
subst 6938 252 5 6939 7120
mp 6296 1226 7121
intro 7122
mp 6852 6923 7123
intro 7124
dne 7125
intro 7126
intro 7127
gen 7128
gen 7129
mp 6628 6850 7130
intro 7131
intro 7132
mp 6650 1226 1226
intro 7134
intro 7135
mp 6652 1226 7136
intro 7137
dne 7138
mp 6650 7133 7139
intro 7140
mp 6646 1226 1226
intro 7142
intro 7143
mp 6652 1226 7144
intro 7145
dne 7146
mp 6646 7141 7147
intro 7148
mp 6653 7149 1226
mp 6849 1226 7150
intro 7151
gen 7152
mp 6655 6842 7153
intro 7154
dne 7155
mp 6631 1226 7156
intro 7157
gen 7158
mp 6607 6624 7159
intro 7160
dne 7161
mp 6605 1226 7162
intro 7163
gen 7164
mp 6519 6594 7165
intro 7166
dne 7167
intro 7168
= 25 168
imp 7170 89
all 7171
imp 7172 89
imp 186 108
imp 7173 7174
spec 124 193 6788
spec 7175 17 7176
spec 102 1 1226
mp 102 7177 7178
mp 480 7179 1226
mp 337 7169 7180
intro 7181
intro 7182
gen 7183
mp 6543 6593 7184
mp 6522 6530 7185
intro 7186
intro 7187
intro 7188
gen 7189
gen 7190
gen 7191
gen 7192
mp 721 6509 7193
intro 7194
+ 527 5
= 7196 252
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
imp 673 7201
imp 7202 89
+ 527 17
= 7204 252
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
imp 517 7209
imp 7210 89
= 722 6633
imp 7212 89
all 7213
imp 7214 89
* 6633 1
+ 7216 112
= 7217 569
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
imp 7215 7222
imp 7223 89
= 7 6633
imp 7225 89
all 7226
imp 7227 89
+ 7216 5
= 7229 569
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
imp 7228 7234
imp 7235 89
imp 7236 3846
imp 7224 7237
* 6664 1
+ 7239 17
= 7240 576
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
imp 6668 7245
imp 7246 89
= 7 6664
imp 7248 89
all 7249
imp 7250 89
+ 7239 5
= 7252 576
imp 7253 89
all 7254
imp 7255 89
imp 7256 89
imp 7251 7257
imp 7258 89
imp 7259 104
imp 7247 7260
all 7261
= 644 747
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
imp 643 7267
imp 7268 89
= 362 747
imp 7270 89
all 7271
imp 7272 89
imp 7273 89
imp 360 7274
imp 7275 89
imp 7276 104
imp 7269 7277
all 7278
all 7279
spec 663 127 1226
spec 7280 237 7281
spec 7262 5 7282
spec 7238 1 7283
+ 6638 5
= 569 7285
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
imp 7228 7290
imp 7291 89
imp 7292 7236
* 571 1
+ 7294 5
= 7295 576
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
imp 575 7300
imp 7301 89
imp 585 7302
all 7303
= 747 244
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
imp 242 7309
imp 7310 89
= 376 747
imp 7312 89
all 7313
imp 7314 89
imp 7315 89
imp 242 7316
imp 7317 89
imp 7311 7318
all 7319
all 7320
spec 668 127 1226
spec 7321 112 7322
spec 7304 17 7323
spec 7293 5 7324
mp 526 7325 1226
mp 7211 7284 7326
spec 7293 1 7324
mp 681 7328 1226
mp 7203 7327 7329
intro 7330
intro 7331
gen 7332
gen 7333
gen 7334
gen 7335
gen 7336
mp 688 7195 7337
intro 7338
mp 242 1226 1226
intro 7340
intro 7341
mp 250 1226 7342
intro 7343
dne 7344
mp 242 1226 7345
mp 248 1226 1226
intro 7347
intro 7348
mp 250 1226 7349
intro 7350
dne 7351
spec 7206 1 1226
* 485 5
+ 7354 17
= 7355 1
subst 2277 127 244 1226 2279
= 7355 42
= 527 518
spec 66 238 1226
spec 7359 1 7360
refl 376
law 7362
subst 7358 375 243 7361 7363
subst 7356 244 127 7357 7364
mp 377 7353 7365
intro 7366
mp 7208 1226 7367
intro 7368
gen 7369
mp 247 7352 7370
intro 7371
dne 7372
mp 380 7346 7373
intro 7374
intro 7375
gen 7376
gen 7377
gen 7378
gen 7379
mp 669 7339 7380
intro 7381
imp 630 89
all 7383
+ 625 17
= 626 7385
+ 1 127
= 7387 3487
= 127 112
imp 7388 7389
= 3466 13
= 252 5
imp 7391 7392
all 7393
spec 46 112 1226
spec 7394 17 7395
spec 7390 625 7396
+ 4154 127
= 7398 1
= 569 1
* 620 1
+ 7401 112
+ 4154 112
= 7402 7403
imp 337 3846
imp 121 7405
spec 214 5 1226
spec 7406 1 7407
= 722 620
imp 7409 89
all 7410
imp 7411 89
= 619 846
imp 7413 89
all 7414
imp 7415 89
+ 996 112
= 7417 569
+ 7401 127
= 7419 569
imp 7420 204
imp 7418 7421
imp 7416 7422
= 1309 1329
imp 7424 89
all 7425
imp 7426 89
+ 1149 127
= 7428 576
* 846 1
+ 7430 252
= 7431 576
imp 7432 204
imp 7429 7433
imp 7427 7434
all 7435
= 1318 1568
imp 7437 89
all 7438
imp 7439 89
+ 1352 252
= 7441 747
* 1329 1
+ 7443 17
= 7444 747
imp 7445 204
imp 7442 7446
imp 7440 7447
all 7448
all 7449
= 619 1648
imp 7451 89
all 7452
imp 7453 89
+ 1569 112
= 7455 780
* 1568 1
+ 7457 17
= 7458 780
imp 7459 204
imp 7456 7460
imp 7454 7461
all 7462
all 7463
all 7464
= 626 1227
= 629 1227
imp 7467 204
imp 7466 7468
imp 624 7469
all 7470
all 7471
all 7472
all 7473
spec 638 252 1226
spec 7474 127 7475
spec 7465 17 7476
spec 7450 112 7477
spec 7436 1 7478
spec 7423 5 7479
mp 7412 7480 1226
mp 630 7481 1226
mp 627 7482 1226
mp 108 7408 7483
= 1309 846
imp 7485 89
all 7486
imp 7487 89
= 7398 569
= 7402 569
imp 7490 337
imp 7489 7491
imp 7488 7492
= 1318 1329
imp 7494 89
all 7495
imp 7496 89
+ 1149 252
= 7498 576
+ 7430 127
= 7500 576
imp 7501 204
imp 7499 7502
imp 7497 7503
all 7504
= 1330 1568
imp 7506 89
all 7507
imp 7508 89
+ 1352 569
= 7510 747
imp 7511 7446
imp 7509 7512
all 7513
all 7514
spec 7465 112 7476
spec 7515 17 7516
spec 7505 5 7517
spec 7493 1 7518
mp 624 7519 1226
mp 627 7520 1226
mp 630 7521 1226
mp 204 7484 7522
subst 2602 5 1 7523 2610
subst 2459 1 5 7524 2461
refl 7385
law 7526
subst 7404 5 1 7525 7527
= 1 7417
refl 629
law 7530
subst 7529 629 252 1226 7531
subst 7400 629 7385 7528 7532
subst 7399 252 7385 7533 1226
mp 7386 7397 7534
mp 4042 1226 7535
intro 7536
gen 7537
mp 7384 1226 7538
intro 7539
dne 7540
mp 37 1226 7541
intro 7542
gen 7543
mp 647 1226 7544
intro 7545
dne 7546
intro 7547
mp 655 1226 1226
intro 7549
intro 7550
mp 657 1226 7551
intro 7552
dne 7553
mp 655 7548 7554
intro 7555
mp 360 1226 1226
intro 7557
intro 7558
mp 657 1226 7559
intro 7560
dne 7561
mp 360 7556 7562
intro 7563
mp 658 7564 1226
intro 7565
mp 648 1226 1226
intro 7567
intro 7568
mp 650 1226 7569
intro 7570
dne 7571
mp 648 7566 7572
intro 7573
mp 643 1226 1226
intro 7575
intro 7576
mp 650 1226 7577
intro 7578
dne 7579
mp 643 7574 7580
intro 7581
mp 651 7582 1226
intro 7583
intro 7584
gen 7585
gen 7586
gen 7587
gen 7588
mp 664 7382 7589
intro 7590
s 7398
+ 7592 1
= 7593 7398
imp 7594 89
all 7595
imp 7596 89
spec 181 626 1226
+ 7417 1
= 7599 7398
imp 7600 89
all 7601
imp 7602 89
= 7593 7417
imp 7604 89
all 7605
imp 7606 89
+ 4515 252
s 7608
+ 7609 1
* 846 17
+ 7611 127
= 7610 7612
imp 7613 89
all 7614
imp 7615 89
+ 7612 1
= 7617 5
imp 7618 89
all 7619
imp 7620 89
= 7610 5
imp 7622 89
all 7623
imp 7624 89
imp 7621 7625
imp 7616 7626
* 1329 127
+ 7628 569
s 7629
+ 7630 1
= 7631 17
imp 7632 89
all 7633
imp 7634 89
= 7631 5
imp 7636 89
all 7637
imp 7638 89
imp 108 7639
imp 7635 7640
all 7641
s 626
spec 125 7643 1226
spec 7642 629 7644
spec 7627 626 7645
+ 4154 620
+ 7647 1
= 7648 7417
imp 7649 89
all 7650
imp 7651 89
= 7593 7647
imp 7653 89
all 7654
imp 7655 89
+ 4515 846
= 7610 7657
imp 7658 89
all 7659
imp 7660 89
+ 7657 1
= 7662 5
imp 7663 89
all 7664
imp 7665 89
imp 7666 7625
imp 7661 7667
+ 625 618
spec 7642 7669 7644
spec 7668 629 7670
+ 4154 618
+ 7672 1
= 7673 7647
imp 7674 89
all 7675
imp 7676 89
= 7593 7672
imp 7678 89
all 7679
imp 7680 89
+ 4515 620
= 7610 7682
imp 7683 89
all 7684
imp 7685 89
+ 7682 1
= 7687 5
imp 7688 89
all 7689
imp 7690 89
imp 7691 7625
imp 7686 7692
+ 625 356
spec 7642 7694 7644
spec 7693 7669 7695
= 7643 7694
= 7592 1
imp 7698 7625
spec 110 7643 1226
spec 7699 7694 7700
= 1 7672
addS 625 112
law 7703
refl 7694
law 7705
subst 7702 7694 7643 7704 7706
mp 7697 7701 7707
mp 7681 7696 7708
+ 4154 1
= 7710 4154
imp 7711 89
all 7712
imp 7713 89
+ 4515 1
= 7715 4515
imp 7716 89
all 7717
imp 7718 89
+ 4515 5
= 7687 7720
imp 7721 89
all 7722
imp 7723 89
imp 1317 7724
imp 7719 7725
+ 7628 1
= 7727 7628
imp 7728 89
all 7729
imp 7730 89
+ 7628 17
+ 7732 1
+ 7628 5
= 7733 7734
imp 7735 89
all 7736
imp 7737 89
imp 108 7738
imp 7731 7739
all 7740
+ 5665 1
= 7742 112
imp 7743 89
all 7744
imp 7745 89
+ 5665 17
+ 7747 1
= 7748 135
imp 7749 89
all 7750
imp 7751 89
imp 108 7752
imp 7746 7753
all 7754
all 7755
spec 144 625 1226
spec 7756 625 7757
spec 7741 356 7758
spec 7726 618 7759
spec 92 625 1226
mp 7714 7760 7761
mp 624 7762 1226
mp 7677 7709 7763
mp 7656 7671 7764
+ 996 1
= 7766 7417
imp 7767 89
all 7768
imp 7769 89
= 7648 996
imp 7771 89
all 7772
imp 7773 89
= 7662 7611
imp 7775 89
all 7776
imp 7777 89
+ 7611 1
= 7779 5
imp 7780 89
all 7781
imp 7782 89
imp 7783 7666
imp 7778 7784
+ 7628 1329
+ 7786 1
= 7787 17
imp 7788 89
all 7789
imp 7790 89
= 7787 5
imp 7792 89
all 7793
imp 7794 89
imp 108 7795
imp 7791 7796
all 7797
spec 125 7669 1226
spec 7798 628 7799
spec 7785 629 7800
* 620 168
+ 7802 1
= 7803 996
imp 7804 89
all 7805
imp 7806 89
= 7648 7802
imp 7808 89
all 7809
imp 7810 89
* 846 356
= 7662 7812
imp 7813 89
all 7814
imp 7815 89
+ 7812 1
= 7817 5
imp 7818 89
all 7819
imp 7820 89
imp 7821 7666
imp 7816 7822
* 618 6
spec 7798 7824 7799
spec 7823 628 7825
= 7669 7824
= 7647 1
imp 7828 7666
spec 110 7669 1226
spec 7829 7824 7830
= 1 7802
mulS 618 5
law 7833
refl 7824
law 7835
subst 7832 7824 7669 7834 7836
mp 7827 7831 7837
mp 7811 7826 7838
= 7817 1149
imp 7840 89
all 7841
imp 7842 89
imp 1805 7843
imp 4514 7844
= 1330 1329
imp 7846 89
all 7847
imp 7848 89
* 1329 17
+ 7850 1
= 7851 1352
imp 7852 89
all 7853
imp 7854 89
imp 108 7855
imp 7849 7856
all 7857
= 1913 112
imp 7859 89
all 7860
imp 7861 89
* 1568 17
+ 7863 1
= 7864 148
imp 7865 89
all 7866
imp 7867 89
imp 108 7868
imp 7862 7869
all 7870
all 7871
spec 157 618 1226
spec 7872 618 7873
spec 7858 6 7874
spec 7845 1 7875
mp 4510 7876 4548
mp 186 7877 1226
mp 7807 7839 7878
mp 7774 7801 7879
= 629 629
spec 7768 17 1226
mp 7881 7882 7531
intro 7883
mp 7770 7880 7884
mp 7652 7765 7885
mp 7607 7646 7886
= 629 626
= 7417 1
imp 7889 7621
spec 110 629 1226
spec 7890 626 7891
= 1 7398
refl 626
law 7894
subst 7893 626 252 1226 7895
subst 7889 252 626 7896 1226
mp 7888 7892 7897
mp 7603 7887 7898
mp 7597 7598 7899
intro 7900
mp 186 7901 2335
intro 7902
dne 7903
intro 7904
intro 7905
intro 7906
gen 7907
gen 7908
gen 7909
gen 7910
gen 7911
gen 7912
mp 639 7591 7913
intro 7914
imp 2459 89
spec 210 1 1226
spec 209 5 7917
imp 345 337
spec 206 5 1226
spec 7919 1 7920
mp 200 7921 1226
mp 204 7918 7922
imp 3846 121
spec 110 5 1226
spec 7924 1 7925
subst 2459 1 5 1226 2461
mp 104 7926 7927
mp 108 1226 7928
intro 7929
mp 7916 7923 7930
intro 7931
gen 7932
gen 7933
mp 617 7915 7934
intro 7935
+ 5 243
= 7937 127
spec 6783 243 1226
* 5 485
+ 17 7940
= 7941 1
= 25 42
spec 15 5 1226
spec 7943 243 7944
subst 7942 244 127 7357 7945
mp 7938 7939 7946
intro 7947
mp 6785 1226 7948
intro 7949
gen 7950
mp 247 7352 7951
intro 7952
dne 7953
intro 7954
gen 7955
gen 7956
gen 7957
gen 7958
mp 614 7936 7959
intro 7960
= 7 127
imp 7962 89
all 7963
imp 7964 89
* 6 252
s 7966
* 7967 1
* 6633 17
s 7969
= 7968 7970
imp 7971 89
all 7972
imp 7973 89
imp 7965 7974
all 7975
imp 7976 89
all 7977
imp 204 425
imp 302 7979
all 7980
* 6 569
s 7982
* 7983 1
* 5259 17
s 7985
= 7984 7986
imp 7987 89
all 7988
imp 7989 89
imp 480 7990
all 7991
imp 7992 89
all 7993
imp 7994 89
imp 7981 7995
imp 417 7996
spec 499 17 1226
spec 7997 5 7998
mp 550 7999 1226
mp 557 8000 1226
+ 6638 112
= 5 8002
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
imp 7215 8007
imp 8008 89
imp 756 6296
imp 740 8010
all 8011
all 8012
imp 8013 89
imp 8009 8014
imp 8015 89
imp 8016 89
all 8017
imp 8018 89
s 7354
* 484 252
+ 8021 17
* 8020 8022
+ 252 8023
= 8024 519
imp 8025 89
all 8026
imp 8027 89
imp 8028 89
imp 517 8029
imp 8030 89
* 6664 112
s 8032
* 6663 576
+ 8034 127
* 8033 8035
+ 576 8036
= 8037 578
imp 8038 89
all 8039
imp 8040 89
imp 8041 89
imp 575 8042
imp 8043 89
imp 585 8044
imp 568 8045
all 8046
all 8047
imp 8048 89
imp 8031 8049
imp 8050 89
s 375
* 237 127
+ 8053 5
* 8052 8054
+ 127 8055
spec 8017 8056 1226
= 25 484
imp 8058 89
all 8059
imp 8060 89
imp 121 5492
spec 175 5 1226
spec 8062 237 8063
= 128 484
imp 8065 89
all 8066
imp 8067 89
= 25 127
imp 8069 89
all 8070
imp 8071 89
= 113 252
imp 8073 89
all 8074
imp 8075 89
imp 1942 121
imp 8076 8077
all 1934
spec 125 5 1226
spec 8079 112 8080
spec 8078 237 8081
mp 8072 8082 1226
+ 5157 1
= 8084 484
imp 8085 89
all 8086
imp 8087 89
= 128 5157
imp 8089 89
all 8090
imp 8091 89
* 51 252
= 1505 8093
imp 8094 89
all 8095
imp 8096 89
+ 8093 1
= 8098 5
imp 8099 89
all 8100
imp 8101 89
imp 8102 1942
imp 8097 8103
= 1556 17
imp 8105 89
all 8106
imp 8107 89
imp 108 6101
imp 8108 8109
all 8110
spec 125 112 1226
spec 8111 4642 8112
spec 8104 237 8113
= 112 4642
imp 4043 1942
spec 110 112 1226
spec 8116 4642 8117
= 1 5157
spec 56 112 1226
refl 4642
law 8121
subst 8119 4642 112 8120 8122
mp 8115 8118 8123
mp 8092 8114 8124
= 128 127
imp 8126 89
all 8127
imp 8128 89
= 289 356
imp 8130 89
all 8131
imp 8132 89
= 289 618
imp 8134 89
all 8135
imp 8136 89
= 8098 625
imp 8138 89
all 8139
imp 8140 89
imp 1942 8141
imp 8137 8142
= 289 620
imp 8144 89
all 8145
imp 8146 89
+ 4240 1
= 8148 996
imp 8149 89
all 8150
imp 8151 89
imp 108 8152
imp 8147 8153
all 8154
= 8148 148
imp 8156 89
all 8157
imp 8158 89
imp 108 8159
imp 550 8160
all 8161
all 8162
spec 157 51 1226
spec 8163 168 8164
spec 8155 112 8165
spec 8143 112 8166
spec 293 17 1226
mp 8133 8167 8168
spec 92 112 1226
mp 8129 8169 8170
mp 8088 8125 8171
mp 8068 8083 8172
mp 8061 8064 8173
mp 517 1226 8174
* 1 8054
+ 8176 127
* 8177 238
+ 8178 5
= 8056 8179
spec 8026 8177 1226
s 527
* 8182 8022
+ 252 8183
* 1 8022
+ 8185 252
* 8186 485
+ 8187 17
= 8184 8188
s 7216
* 6632 569
+ 8191 5
* 8190 8192
+ 569 8193
* 1 8192
+ 8195 569
* 8196 6633
+ 8197 5
= 8194 8198
all 8199
s 7239
* 6663 17
+ 8202 5
* 8201 8203
+ 17 8204
* 1 8203
+ 8206 17
* 8207 6664
+ 8208 5
= 8205 8209
all 8210
all 8211
spec 512 237 1226
spec 8212 127 8213
spec 8200 5 8214
spec 8189 1 8215
mp 8180 8181 8216
intro 8217
mp 8028 8175 8218
intro 8219
mp 8031 1226 8220
= 7294 8036
imp 8222 89
all 8223
imp 8224 89
* 5827 1
= 8226 5
imp 8227 89
all 8228
imp 8229 89
+ 747 5
= 8231 5864
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
imp 5863 8236
imp 8237 89
imp 8230 8238
imp 5871 8239
+ 8191 112
* 7970 8241
= 169 5873
imp 8243 89
all 8244
imp 8245 89
+ 5878 17
= 780 8247
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
imp 8246 8252
imp 8253 89
* 5873 1
= 8255 5
imp 8256 89
all 8257
imp 8258 89
+ 780 5
= 8260 8247
imp 8261 89
all 8262
imp 8263 89
imp 8264 89
imp 8246 8265
imp 8266 89
imp 8259 8267
imp 8254 8268
all 8269
= 169 6401
imp 8271 89
all 8272
imp 8273 89
+ 6406 17
= 1227 8275
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
imp 8274 8280
imp 8281 89
* 6401 1
= 8283 5
imp 8284 89
all 8285
imp 8286 89
+ 1227 5
= 8288 8275
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
imp 8274 8293
imp 8294 89
imp 8287 8295
imp 8282 8296
all 8297
all 8298
= 1273 519
imp 8300 89
all 8301
imp 8302 89
imp 8303 89
imp 517 8304
imp 8305 89
+ 1273 5
= 8307 519
imp 8308 89
all 8309
imp 8310 89
imp 8311 89
imp 517 8312
imp 8313 89
imp 531 8314
imp 8306 8315
all 8316
all 8317
all 8318
spec 545 569 1226
spec 8319 252 8320
spec 8299 5 8321
spec 8270 1 8322
spec 8240 8242 8323
mp 585 8324 1226
= 7294 8033
imp 8326 89
all 8327
imp 8328 89
* 846 576
s 8330
* 8331 127
s 8332
= 8226 8333
imp 8334 89
all 8335
imp 8336 89
* 8333 5
= 8226 8338
imp 8339 89
all 8340
imp 8341 89
imp 8337 8342
= 8255 17
imp 8344 89
all 8345
imp 8346 89
= 8255 69
imp 8348 89
all 8349
imp 8350 89
imp 8347 8351
all 8352
spec 322 7967 1226
spec 8353 7970 8354
spec 8343 8241 8355
= 7 569
imp 8357 89
all 8358
imp 8359 89
* 6 576
s 8361
* 8362 1
= 8363 8333
imp 8364 89
all 8365
imp 8366 89
imp 8360 8367
spec 8368 5 1226
mp 568 8369 1226
mp 8329 8356 8370
mp 8225 8325 8371
intro 8372
intro 8373
gen 8374
gen 8375
mp 8048 8221 8376
intro 8377
mp 8051 8057 8378
intro 8379
mp 8019 1226 8380
intro 8381
gen 8382
mp 7978 8001 8383
intro 8384
dne 8385
intro 8386
intro 8387
intro 8388
gen 8389
gen 8390
gen 8391
gen 8392
mp 609 7961 8393
intro 8394
mp 517 1226 1226
intro 8396
intro 8397
mp 525 1226 8398
intro 8399
dne 8400
mp 517 1226 8401
mp 523 1226 1226
intro 8403
intro 8404
mp 525 1226 8405
intro 8406
dne 8407
+ 569 17
= 8409 8002
imp 8410 89
all 8411
imp 8412 89
= 7216 17
imp 8414 89
all 8415
+ 576 112
+ 6669 127
= 8417 8418
imp 8419 89
all 8420
imp 8421 89
* 8 6633
+ 8423 112
= 8409 8424
spec 8420 8 1226
* 18 6664
+ 8427 127
= 3487 8428
* 5 6633
+ 8430 112
= 1 576
refl 569
law 8433
subst 8432 569 8431 1226 8434
* 17 6664
+ 8436 127
+ 8437 1
= 8438 8428
* 6664 5
= 1 8440
refl 7216
law 8442
subst 8441 7216 17 1226 8443
subst 2302 17 7216 8444 2311
+ 8437 8440
= 8446 1
* 127 252
* 1 8448
* 5 8448
+ 253 112
+ 8450 8451
+ 5 8452
+ 2588 8453
+ 8449 8454
+ 1 8455
= 1 8428
= 8428 1
+ 8450 253
+ 5 8459
+ 2588 8460
+ 8449 8461
+ 1 8462
+ 8463 112
* 252 569
* 5 8465
* 17 8465
+ 8467 4044
+ 17 8468
+ 902 8469
+ 8466 8470
+ 5 8471
+ 8472 127
= 8473 1
+ 8462 112
+ 1 8475
+ 8471 127
+ 5 8477
= 8478 8
= 8477 1
+ 8461 112
+ 8449 8481
+ 8470 127
+ 8466 8483
+ 8466 1
= 8484 8485
= 8483 1
+ 8460 112
+ 2588 8488
+ 8469 127
+ 902 8490
+ 902 1
= 8491 8492
= 8490 1
+ 8459 112
+ 5 8495
+ 8468 127
+ 17 8497
= 8498 25
+ 8468 1
+ 4044 1
+ 8467 8501
= 8500 8502
* 569 576
* 112 8504
+ 8505 5
+ 8506 1
+ 8505 8
= 8507 8508
all 8509
spec 23 8450 1226
spec 8510 253 8511
spec 8503 112 8512
refl 8496
law 8514
subst 8499 8495 8452 8513 8515
+ 8469 1
+ 17 8500
= 8517 8518
+ 112 8
= 159 8520
all 8521
spec 23 5 1226
spec 8522 8459 8523
spec 8519 112 8524
subst 8494 8496 8453 8516 8525
refl 8489
law 8527
subst 8493 8488 8453 8526 8528
+ 8470 1
+ 902 8517
= 8530 8531
* 17 576
+ 8533 5
+ 8534 1
+ 8533 8
= 8535 8536
all 8537
spec 23 2588 1226
spec 8538 8460 8539
spec 8532 112 8540
subst 8487 8489 8454 8529 8541
refl 8482
law 8543
subst 8486 8481 8454 8542 8544
+ 8471 1
+ 8466 8530
= 8546 8547
* 17 8504
+ 8549 5
+ 8550 1
+ 8549 8
= 8551 8552
all 8553
spec 23 8449 1226
spec 8554 8461 8555
spec 8548 112 8556
subst 8480 8482 8455 8545 8557
refl 8476
law 8559
subst 8479 8475 8455 8558 8560
+ 8472 1
+ 5 8546
= 8562 8563
spec 23 1 1226
spec 22 8462 8565
spec 8564 112 8566
subst 8474 8476 8456 8561 8567
= 8428 7387
= 8427 1
+ 8448 252
+ 51 8571
* 13 8572
+ 5 17
+ 8465 569
+ 51 8575
* 8574 8576
= 8577 1
+ 8449 2588
+ 1 8579
+ 8580 8460
+ 8466 902
+ 5 8582
+ 8583 8469
= 8584 1
+ 8579 8460
+ 1 8586
+ 8582 8469
+ 5 8588
= 8589 8
+ 8582 1
+ 8466 8492
= 8591 8592
spec 8554 2588 8555
spec 8593 8460 8594
refl 8587
law 8596
subst 8590 8586 8462 8595 8597
+ 8583 1
+ 5 8591
= 8599 8600
spec 22 8579 8565
spec 8601 8460 8602
subst 8585 8587 8463 8598 8603
* 1 8572
* 5 8572
+ 8605 8606
* 5 8576
* 17 8576
+ 8608 8609
= 8610 1
+ 8580 8606
+ 8583 8609
= 8613 8599
= 8609 1
* 5 51
* 5 8571
+ 8616 8617
* 17 51
* 17 8575
+ 8619 8620
= 8621 1
+ 5 8617
+ 17 8620
= 8624 25
+ 8465 1
* 17 8626
+ 8467 70
= 8627 8628
* 112 8
+ 148 311
= 8630 8631
all 8632
spec 74 5 1226
spec 8633 8448 8634
spec 8629 252 8635
refl 8623
law 8637
subst 8625 8617 8459 8636 8638
+ 1 8620
= 8621 8640
refl 8618
law 8642
subst 8641 8616 5 3199 8643
subst 8622 8623 8460 8639 8644
* 17 289
+ 8619 70
= 8646 8647
spec 8633 51 8634
spec 8648 8571 8649
subst 8615 8618 8460 8645 8650
refl 8612
law 8652
subst 8614 8606 8460 8651 8653
+ 1 8609
= 8610 8655
= 8608 1
* 1 8571
+ 52 8658
* 5 8575
+ 8616 8660
= 8661 1
+ 1 8658
+ 5 8660
= 8664 8
* 5 8626
+ 8466 59
= 8666 8667
spec 74 1 1226
spec 73 8448 8669
spec 8668 252 8670
refl 8663
law 8672
subst 8665 8658 8579 8671 8673
+ 1 8660
= 8661 8675
spec 53 1 1226
refl 8659
law 8678
subst 8676 52 1 8677 8679
subst 8662 8663 8580 8674 8680
* 5 289
+ 8616 59
= 8682 8683
spec 73 51 8669
spec 8684 8571 8685
subst 8657 8659 8580 8681 8686
refl 8607
law 8688
subst 8656 8605 8580 8687 8689
subst 8611 8612 8581 8654 8690
* 8574 1
+ 59 70
= 8692 8693
spec 80 1 1226
spec 79 5 8695
spec 8694 8572 8696
subst 8578 8607 8581 8691 8697
subst 8578 8581 8463 8604 8698
* 13 6633
* 8574 6664
= 8701 8692
= 6664 1
+ 8571 51
+ 8575 51
= 8705 1
+ 51 252
+ 8448 8707
+ 8465 289
+ 51 8626
= 8709 8710
+ 8504 8
+ 8504 1
+ 5 8713
= 8712 8714
all 8715
spec 34 8448 1226
spec 8716 51 8717
spec 8711 252 8718
+ 8448 3530
+ 569 51
+ 8465 8721
= 8722 8626
+ 1 569
= 1556 8724
spec 15 252 1226
spec 8725 51 8726
refl 8720
law 8728
subst 8723 3530 8707 8727 8729
+ 8575 1
+ 8465 1556
= 8731 8732
+ 8504 5
+ 8734 1
= 8735 8712
all 8736
spec 23 8448 1226
spec 8737 252 8738
spec 8733 51 8739
subst 8706 8720 8708 8730 8740
subst 8706 8708 8572 8719 8741
s 8571
= 1 8705
+ 8571 0
s 8745
+ 8575 0
s 8747
= 8748 193
add0 8571
law 8750
refl 8746
law 8752
subst 8749 8745 8571 8751 8753
addS 8571 0
law 8755
subst 8706 8746 8743 8754 8756
refl 8704
law 8758
subst 8744 8704 8743 8757 8759
= 6664 193
= 6663 1
* 3516 252
* 8707 569
= 8764 1
+ 252 8448
spec 8725 8448 8726
+ 8093 8448
* 51 569
+ 8769 8465
+ 1 8465
= 8770 8771
spec 56 252 1226
refl 8768
law 8774
subst 8772 8093 252 8773 8775
* 8707 1
+ 55 2646
= 8777 8778
+ 51 5
* 8780 1
+ 55 59
= 8781 8782
all 8783
spec 80 51 1226
spec 8784 127 8785
spec 8779 252 8786
subst 8765 8768 8766 8776 8787
subst 8765 8766 8571 8767 8788
= 6663 3258
= 620 1
= 1 3530
= 3530 1
+ 127 0
s 8794
= 3110 193
add0 127
law 8797
refl 8795
law 8799
subst 8796 8794 127 8798 8800
addS 127 0
law 8802
subst 8793 8795 618 8801 8803
refl 3528
law 8805
subst 8792 3528 618 8804 8806
subst 8791 3528 3516 3533 8807
refl 6632
law 8809
subst 8790 618 3516 8808 8810
subst 8762 8763 8571 8789 8811
refl 6633
law 8813
subst 8761 6632 8571 8812 8814
subst 8703 8743 8704 8760 8815
subst 8703 8704 8572 8742 8816
refl 8700
law 8818
subst 8702 6633 8572 8817 8819
= 8427 6669
spec 7943 1 7944
refl 8423
law 8823
subst 8821 8 13 8822 8824
subst 8570 8700 8573 8820 8825
subst 8570 8573 8463 8699 8826
refl 8424
law 8828
subst 8569 8423 8463 8827 8829
subst 8458 8464 8456 8568 8830
subst 8457 8424 8456 8831 8829
+ 8453 8580
+ 4044 127
+ 8467 8834
+ 17 8835
+ 8836 8583
= 8837 1
+ 2588 8452
+ 8449 8839
+ 1 8840
+ 5 8841
+ 902 8835
+ 8466 8843
+ 5 8844
+ 17 8845
= 8846 1
+ 5 8840
+ 1 8848
+ 17 8844
+ 5 8850
= 8851 8
= 8850 1
+ 5 8839
+ 8449 8854
+ 17 8843
+ 8466 8856
= 8857 8485
+ 17 8492
+ 902 25
= 8859 8860
+ 5 113
= 8520 8862
all 8863
spec 34 5 1226
spec 8864 2588 8865
spec 8861 8452 8866
refl 8855
law 8868
subst 8858 8854 8454 8867 8869
+ 17 8485
+ 8466 25
= 8871 8872
spec 8864 8449 8865
spec 8873 8839 8874
subst 8853 8855 8455 8870 8875
refl 8849
law 8877
subst 8852 8848 8455 8876 8878
spec 8864 1 8865
spec 32 8840 8880
subst 8847 8849 8456 8879 8881
+ 8452 8580
+ 5 8883
+ 8835 8583
+ 17 8885
= 8886 25
= 8885 1
+ 2588 8451
+ 8449 8889
+ 1 8890
+ 8450 8891
+ 902 8834
+ 8466 8893
+ 5 8894
+ 8467 8895
= 8896 1
+ 8450 8890
+ 1 8898
+ 8467 8894
+ 5 8900
= 8901 8
= 8900 1
+ 8450 8889
+ 8449 8904
+ 8467 8893
+ 8466 8906
= 8907 8485
+ 8467 8492
+ 8467 1
+ 902 8910
= 8909 8911
+ 8505 1
+ 5 8913
= 8508 8914
all 8915
spec 34 8450 1226
spec 8916 2588 8917
spec 8912 8451 8918
refl 8905
law 8920
subst 8908 8904 8839 8919 8921
+ 8467 8485
+ 8466 8910
= 8923 8924
spec 8916 8449 8917
spec 8925 8889 8926
subst 8903 8905 8840 8922 8927
refl 8899
law 8929
subst 8902 8898 8840 8928 8930
+ 8467 8
+ 5 8910
= 8932 8933
spec 8916 1 8917
spec 8934 8890 8935
subst 8897 8899 8841 8931 8936
+ 8451 8580
+ 8450 8938
+ 8834 8583
+ 8467 8940
= 8941 8910
= 8940 1
+ 2588 112
+ 8449 8944
+ 1 8945
+ 253 8946
+ 902 127
+ 8466 8948
+ 5 8949
+ 4044 8950
= 8951 1
+ 253 8945
+ 1 8953
+ 4044 8949
+ 5 8955
= 8956 8
= 8955 1
+ 253 8944
+ 8449 8959
+ 4044 8948
+ 8466 8961
= 8962 8485
+ 4044 8492
+ 902 8501
= 8964 8965
+ 4869 8
+ 4869 1
+ 5 8968
= 8967 8969
all 8970
spec 34 253 1226
spec 8971 2588 8972
spec 8966 112 8973
refl 8960
law 8975
subst 8963 8959 8889 8974 8976
+ 4044 8485
+ 8466 8501
= 8978 8979
spec 8971 8449 8972
spec 8980 8944 8981
subst 8958 8960 8890 8977 8982
refl 8954
law 8984
subst 8957 8953 8890 8983 8985
+ 4044 8
+ 5 8501
= 8987 8988
spec 8971 1 8972
spec 8989 8945 8990
subst 8952 8954 8891 8986 8991
+ 112 8580
+ 253 8993
+ 127 8583
+ 4044 8995
= 8996 8501
= 8995 1
+ 112 8579
+ 1 8999
+ 127 8582
+ 5 9001
= 9002 8
= 9001 1
+ 112 2588
+ 8449 9005
+ 127 902
+ 8466 9007
= 9008 8485
= 128 7387
spec 15 112 1226
spec 9010 2588 9011
refl 9006
law 9013
subst 9009 9005 8944 9012 9014
+ 127 8485
+ 8466 128
= 9016 9017
+ 252 8
+ 5 1505
= 9019 9020
all 9021
spec 34 112 1226
spec 9022 8449 9023
spec 9018 2588 9024
subst 9004 9006 8945 9015 9025
refl 9000
law 9027
subst 9003 8999 8945 9026 9028
spec 9022 1 9023
spec 3523 8579 9030
subst 8998 9000 8946 9029 9031
refl 8994
law 9033
subst 8997 8993 8946 9032 9034
+ 8834 1
+ 4044 128
= 9036 9037
+ 4869 5
+ 9039 1
= 9040 8967
all 9041
spec 23 253 1226
spec 9042 112 9043
spec 9038 8580 9044
subst 8943 8994 8947 9035 9045
subst 8943 8947 8891 8992 9046
refl 8939
law 9048
subst 8942 8938 8891 9047 9049
+ 8835 1
+ 8467 9036
= 9051 9052
spec 8510 8451 8511
spec 9053 8580 9054
subst 8888 8939 8892 9050 9055
subst 8888 8892 8841 8937 9056
refl 8884
law 9058
subst 8887 8883 8841 9057 9059
+ 8836 1
+ 17 9051
= 9061 9062
spec 8522 8452 8523
spec 9063 8580 9064
subst 8838 8884 8842 9060 9065
subst 8838 8842 8456 8882 9066
+ 8453 7216
+ 8836 8440
= 9069 9061
= 8440 1
* 8572 1
* 8576 5
= 9073 1
* 8571 1
+ 55 9075
* 8575 5
+ 218 9077
= 9078 1
+ 1 9075
+ 5 9077
= 9081 8
= 9077 1
* 8448 1
+ 9084 2646
* 8465 5
* 569 5
+ 9086 9087
= 9088 1
+ 8449 2646
+ 8466 9087
= 9091 8485
* 569 1
= 9093 3258
spec 66 252 1226
spec 9094 1 9095
refl 9090
law 9097
subst 9092 2646 2588 9096 9098
+ 1 9087
= 9088 9100
= 9086 1
* 127 2588
* 252 902
= 9104 1
* 2554 252
* 253 1
* 5 2646
= 9107 9108
spec 85 127 3389
spec 9109 252 9110
* 2641 252
* 3403 569
= 9113 3258
= 2646 2588
spec 66 127 1226
spec 9115 1 9116
refl 9112
law 9118
subst 9114 2641 2554 9117 9119
= 1 9113
* 9087 1
* 569 59
= 9122 9123
all 9124
spec 86 127 1226
spec 9125 1 9126
spec 3406 252 9127
subst 9121 9112 9103 9128 9119
subst 9105 9112 9106 9120 9129
subst 9105 9106 8449 9111 9130
* 127 2646
* 252 9087
= 9133 2646
refl 9132
law 9135
subst 9134 2646 2588 9096 9136
* 8465 1
* 252 9093
= 9138 9139
spec 9125 252 9126
spec 9140 1 9141
subst 9102 9132 9103 9137 9142
subst 9102 9103 8449 9131 9143
refl 9085
law 9145
subst 9101 9084 8449 9144 9146
subst 9089 9090 8579 9099 9147
* 8575 1
+ 9138 9093
= 9149 9150
* 8734 1
* 8504 1
+ 9153 59
= 9152 9154
all 9155
spec 80 8448 1226
spec 9156 252 9157
spec 9151 1 9158
subst 9083 9085 8579 9148 9159
refl 9080
law 9161
subst 9082 9075 8579 9160 9162
+ 1 9077
= 9078 9164
spec 56 1 1226
refl 9076
law 9167
subst 9165 55 1 9166 9168
subst 9079 9080 8580 9163 9169
* 8576 1
+ 55 9149
= 9171 9172
spec 8784 8571 8785
spec 9173 1 9174
subst 9074 9076 8580 9170 9175
= 8440 64
subst 9177 6633 8572 8817 8443
subst 9071 9072 8580 9176 9178
refl 9068
law 9180
subst 9070 7216 8580 9179 9181
+ 1 8440
= 8446 9183
= 8437 1
= 8437 7387
= 8436 1
= 8436 70
refl 8430
law 9189
subst 9188 6633 8572 8817 9190
subst 9187 8606 8460 8651 9191
refl 8431
law 9193
subst 9186 8430 8460 9192 9194
subst 9185 8488 8453 8526 9195
+ 8431 7216
refl 9197
law 9198
subst 9184 8431 8453 9196 9199
subst 8447 9068 8833 9182 9200
subst 8447 8833 8456 9067 9201
subst 8447 8456 8424 8832 9202
subst 8439 7216 17 8445 9203
subst 8429 8431 569 8435 9204
mp 8425 8426 9205
intro 9206
mp 8422 1226 9207
intro 9208
gen 9209
mp 8416 1226 9210
intro 9211
dne 9212
mp 8413 1226 9213
intro 9214
gen 9215
mp 522 8408 9216
intro 9217
dne 9218
mp 536 8402 9219
intro 9220
intro 9221
intro 9222
gen 9223
gen 9224
gen 9225
gen 9226
gen 9227
mp 546 8395 9228
intro 9229
+ 3106 17
* 723 9231
+ 112 9232
= 9233 1
* 5 112
* 1 9235
* 17 112
* 1 9237
* 112 112
* 17 9239
* 1 9240
+ 17 9237
+ 5 9242
+ 9241 9243
+ 9238 9244
+ 9236 9245
+ 64 9246
* 5 9231
+ 9248 112
* 9249 618
+ 9250 17
= 1 9251
= 9251 1
+ 9241 9242
+ 9238 9254
+ 9236 9255
+ 64 9256
+ 9257 5
* 5 17
* 5 5008
* 112 127
* 5 9261
* 127 127
* 112 9263
* 5 9264
+ 112 9261
+ 9265 9266
+ 9262 9267
+ 9260 9268
+ 9259 9269
+ 9270 17
= 9271 1
+ 9256 5
+ 64 9273
+ 9269 17
+ 9259 9275
+ 9259 1
= 9276 9277
= 9275 1
+ 9255 5
+ 9236 9280
+ 9268 17
+ 9260 9282
+ 9260 1
= 9283 9284
= 9282 1
+ 9254 5
+ 9238 9287
+ 9267 17
+ 9262 9289
+ 9262 1
= 9290 9291
= 9289 1
+ 9242 5
+ 9241 9294
+ 9266 17
+ 9265 9296
+ 9265 1
= 9297 9298
= 9296 1
+ 5 9237
+ 17 9301
+ 112 25
+ 17 113
= 9303 9304
spec 3524 5 3525
spec 9305 9237 9306
+ 9237 5
+ 17 9308
+ 9261 17
+ 112 9310
= 9311 113
+ 9261 1
+ 1 9261
= 9313 9314
spec 15 9237 1226
spec 9315 5 9316
refl 9309
law 9318
subst 9312 9308 9301 9317 9319
+ 9266 1
+ 112 9313
= 9321 9322
spec 3543 9237 3544
spec 9323 5 9324
subst 9300 9309 9302 9320 9325
subst 9300 9302 9243 9307 9326
refl 9295
law 9328
subst 9299 9294 9243 9327 9329
+ 9267 1
+ 9265 9321
= 9331 9332
* 252 252
* 127 9334
* 17 9335
+ 9336 5
+ 9337 1
+ 9336 8
= 9338 9339
all 9340
spec 23 9241 1226
spec 9341 9242 9342
spec 9333 5 9343
subst 9293 9295 9244 9330 9344
refl 9288
law 9346
subst 9292 9287 9244 9345 9347
+ 9268 1
+ 9262 9331
= 9349 9350
* 17 8448
+ 9352 5
+ 9353 1
+ 9352 8
= 9354 9355
all 9356
spec 23 9238 1226
spec 9357 9254 9358
spec 9351 5 9359
subst 9286 9288 9245 9348 9360
refl 9281
law 9362
subst 9285 9280 9245 9361 9363
+ 9269 1
+ 9260 9349
= 9365 9366
* 17 854
+ 9368 5
+ 9369 1
+ 9368 8
= 9370 9371
all 9372
spec 23 9236 1226
spec 9373 9255 9374
spec 9367 5 9375
subst 9279 9281 9246 9364 9376
refl 9274
law 9378
subst 9278 9273 9246 9377 9379
+ 9270 1
+ 9259 9365
= 9381 9382
+ 9308 1
+ 9237 8
= 9384 9385
all 9386
spec 23 64 1226
spec 9387 9256 9388
spec 9383 5 9389
subst 9272 9274 9247 9380 9390
= 9251 42
= 9250 1
+ 9238 17
+ 64 9394
* 9395 3460
+ 9262 112
+ 9259 9397
* 9398 3516
= 9399 1
+ 64 9236
+ 9401 9255
+ 9259 9260
+ 9403 1
+ 9259 9284
= 9404 9405
spec 9387 9236 9388
spec 9406 9255 9407
* 64 3460
* 9394 3460
+ 9409 9410
* 9259 3516
* 9397 3516
+ 9412 9413
= 9414 1
+ 9401 9410
+ 9403 9413
= 9417 9404
= 9413 1
+ 9238 9241
+ 9420 9242
+ 9262 9265
+ 9422 1
+ 9262 9298
= 9423 9424
spec 9357 9241 9358
spec 9425 9242 9426
* 9238 3460
* 17 3460
+ 9428 9429
* 9262 3516
* 112 3516
+ 9431 9432
= 9433 1
+ 9420 9429
+ 9422 9432
= 9436 9423
= 9432 1
+ 8619 9237
* 112 51
+ 9440 9261
= 9441 9314
spec 53 17 1226
refl 9439
law 9444
subst 9442 8619 17 9443 9445
* 112 289
+ 9440 311
= 9447 9448
* 127 8
+ 2716 2641
= 9450 9451
all 9452
spec 74 17 1226
spec 9453 51 9454
spec 9449 112 9455
subst 9438 9439 9242 9446 9456
refl 9435
law 9458
subst 9437 9429 9242 9457 9459
+ 1 9432
= 9433 9461
= 9431 1
* 9238 51
* 9238 112
+ 9464 9465
* 9262 51
* 9262 127
+ 9467 9468
= 9469 1
+ 9238 9465
+ 9262 9468
= 9472 9291
= 9468 1
* 9237 112
* 1 9475
* 9261 127
* 5 9477
= 9478 59
* 9261 1
* 112 2641
= 9480 9481
all 3402
spec 86 17 1226
spec 9483 112 9484
spec 9482 112 9485
refl 9476
law 9487
subst 9479 9475 9240 9486 9488
* 9262 1
* 5 9480
= 9490 9491
spec 85 9237 3389
spec 9492 112 9493
subst 9474 9476 9241 9489 9494
refl 9471
law 9496
subst 9473 9465 9241 9495 9497
+ 1 9468
= 9469 9499
spec 53 9238 1226
refl 9466
law 9502
subst 9500 9464 9238 9501 9503
subst 9470 9471 9420 9498 9504
* 9262 289
+ 9467 9490
= 9506 9507
* 9352 8
* 9352 5
* 9352 1
+ 9510 9511
= 9509 9512
all 9513
spec 74 9238 1226
spec 9514 51 9515
spec 9508 112 9516
subst 9463 9466 9420 9505 9517
refl 9430
law 9519
subst 9462 9428 9420 9518 9520
subst 9434 9435 9421 9460 9521
* 9397 1
+ 9490 311
= 9523 9524
* 9353 1
+ 9511 59
= 9526 9527
all 9528
spec 80 9238 1226
spec 9529 17 9530
spec 9525 3460 9531
subst 9419 9430 9421 9522 9532
subst 9419 9421 9255 9427 9533
refl 9416
law 9535
subst 9418 9410 9255 9534 9536
+ 1 9413
= 9414 9538
= 9412 1
* 64 51
* 64 112
+ 9541 9542
* 9259 51
* 9259 127
+ 9544 9545
= 9546 1
+ 64 9542
+ 9259 9545
= 9549 9277
* 9259 1
* 5 70
= 9551 9552
spec 85 5 3389
spec 9553 112 9554
refl 9548
law 9556
subst 9550 9542 9236 9555 9557
+ 1 9545
= 9546 9559
spec 53 64 1226
refl 9543
law 9562
subst 9560 9541 64 9561 9563
subst 9547 9548 9401 9558 9564
* 9259 289
+ 9544 9551
= 9566 9567
* 9237 8
* 9237 5
* 9237 1
+ 9570 9571
= 9569 9572
all 9573
spec 74 64 1226
spec 9574 51 9575
spec 9568 112 9576
subst 9540 9543 9401 9565 9577
refl 9411
law 9579
subst 9539 9409 9401 9578 9580
subst 9415 9416 9402 9537 9581
* 9398 1
+ 9551 9523
= 9583 9584
* 9308 1
+ 9571 59
= 9586 9587
all 9588
spec 80 64 1226
spec 9589 9394 9590
spec 9585 3460 9591
subst 9400 9411 9402 9582 9592
subst 9400 9402 9257 9408 9593
* 9395 356
* 9398 618
= 9596 9583
= 618 1
spec 9010 51 9011
= 1 3528
= 3528 1
= 8795 193
add0 112
law 9603
refl 3495
law 9605
subst 9602 3232 112 9604 9606
addS 112 0
law 9608
subst 9601 3495 356 9607 9609
refl 3491
law 9611
subst 9600 3491 356 9610 9612
subst 9598 3491 3460 9599 9613
refl 9595
law 9615
subst 9597 356 3460 9614 9616
* 1 618
= 9250 9618
= 9249 1
+ 64 9238
+ 9621 17
+ 9259 9262
+ 9623 1
+ 9259 9291
= 9624 9625
spec 9387 9238 9388
spec 9626 17 9627
= 9249 3487
= 9248 1
* 1 9301
* 5 25
+ 9259 59
= 9632 9633
spec 73 5 8669
spec 9634 9237 9635
= 9248 59
= 9231 1
= 9231 42
spec 3393 17 3394
refl 502
law 9641
subst 9639 406 9237 9640 9642
subst 9638 9308 9301 9317 9643
refl 505
law 9645
subst 9637 502 9301 9644 9646
subst 9630 9631 9621 9636 9647
refl 506
law 9649
subst 9629 505 9621 9648 9650
subst 9620 9622 9395 9628 9651
refl 507
law 9653
subst 9619 506 9395 9652 9654
subst 9393 9595 9396 9617 9655
subst 9393 9396 9257 9594 9656
refl 508
law 9658
subst 9392 507 9257 9657 9659
subst 9253 9258 9247 9391 9660
subst 9252 508 9247 9661 9659
+ 9241 9301
+ 9238 9663
+ 9236 9664
+ 64 9665
+ 17 9666
+ 17 9261
+ 9265 9668
+ 9262 9669
+ 9260 9670
+ 9259 9671
+ 112 9672
= 9673 1
+ 17 9665
+ 64 9675
+ 112 9671
+ 9259 9677
= 9678 9277
= 9677 1
+ 17 9664
+ 9236 9681
+ 112 9670
+ 9260 9683
= 9684 9284
= 9683 1
+ 17 9663
+ 9238 9687
+ 112 9669
+ 9262 9689
= 9690 9291
= 9689 1
+ 9241 9302
+ 112 9668
+ 9265 9694
= 9695 9298
refl 9693
law 9697
subst 9696 9302 9243 9307 9698
+ 112 9298
+ 9265 113
= 9700 9701
spec 3524 9241 3525
spec 9702 9301 9703
subst 9692 9693 9244 9699 9704
refl 9688
law 9706
subst 9691 9687 9244 9705 9707
+ 112 9291
+ 9262 113
= 9709 9710
spec 3524 9238 3525
spec 9711 9663 9712
subst 9686 9688 9245 9708 9713
refl 9682
law 9715
subst 9685 9681 9245 9714 9716
+ 112 9284
+ 9260 113
= 9718 9719
spec 3524 9236 3525
spec 9720 9664 9721
subst 9680 9682 9246 9717 9722
refl 9676
law 9724
subst 9679 9675 9246 9723 9725
+ 112 9277
+ 9259 113
= 9727 9728
spec 3524 64 3525
spec 9729 9665 9730
subst 9674 9676 9247 9726 9731
= 9233 113
= 9232 1
+ 1 1023
+ 51 9735
* 9736 9301
+ 5 3385
+ 51 9738
* 9739 9668
= 9740 1
+ 9236 9420
+ 64 9742
+ 9301 9743
+ 9260 9422
+ 9259 9745
+ 9668 9746
= 9747 1
+ 9241 9237
+ 9238 9749
+ 9236 9750
+ 64 9751
+ 5 9752
+ 9265 9261
+ 9262 9754
+ 9260 9755
+ 9259 9756
+ 17 9757
= 9758 1
+ 5 9751
+ 64 9760
+ 17 9756
+ 9259 9762
= 9763 9277
= 9762 1
+ 5 9750
+ 9236 9766
+ 17 9755
+ 9260 9768
= 9769 9284
= 9768 1
+ 5 9749
+ 9238 9772
+ 17 9754
+ 9262 9774
= 9775 9291
+ 17 9298
+ 9265 25
= 9777 9778
spec 8864 9241 8865
spec 9779 9237 9780
refl 9773
law 9782
subst 9776 9772 9663 9781 9783
+ 17 9291
+ 9262 25
= 9785 9786
spec 8864 9238 8865
spec 9787 9749 9788
subst 9771 9773 9664 9784 9789
refl 9767
law 9791
subst 9770 9766 9664 9790 9792
+ 17 9284
+ 9260 25
= 9794 9795
spec 8864 9236 8865
spec 9796 9750 9797
subst 9765 9767 9665 9793 9798
refl 9761
law 9800
subst 9764 9760 9665 9799 9801
+ 17 9277
+ 9259 25
= 9803 9804
spec 8864 64 8865
spec 9805 9751 9806
subst 9759 9761 9666 9802 9807
+ 9237 9743
+ 5 9809
+ 9261 9746
+ 17 9811
= 9812 25
= 9811 1
+ 9237 9742
+ 64 9815
+ 9261 9745
+ 9259 9817
= 9818 9277
= 9817 1
+ 9237 9420
+ 9236 9821
+ 9261 9422
+ 9260 9823
= 9824 9284
= 9823 1
+ 9237 9241
+ 9238 9827
+ 9261 9265
+ 9262 9829
= 9830 9291
spec 9315 9241 9316
refl 9828
law 9833
subst 9831 9827 9749 9832 9834
+ 9261 9291
+ 9262 9313
= 9836 9837
+ 8448 8
+ 8448 1
+ 5 9840
= 9839 9841
all 9842
spec 34 9237 1226
spec 9843 9238 9844
spec 9838 9241 9845
subst 9826 9828 9750 9835 9846
refl 9822
law 9848
subst 9825 9821 9750 9847 9849
+ 9261 9284
+ 9260 9313
= 9851 9852
spec 9843 9236 9844
spec 9853 9420 9854
subst 9820 9822 9751 9850 9855
refl 9816
law 9857
subst 9819 9815 9751 9856 9858
+ 9261 9277
+ 9259 9313
= 9860 9861
spec 9843 64 9844
spec 9862 9742 9863
subst 9814 9816 9752 9859 9864
refl 9810
law 9866
subst 9813 9809 9752 9865 9867
+ 9668 1
+ 17 9313
= 9869 9870
spec 8522 9237 8523
spec 9871 9743 9872
subst 9748 9810 9753 9868 9873
subst 9748 9753 9666 9808 9874
* 51 9301
* 9735 9301
+ 9876 9877
* 51 9668
* 9738 9668
+ 9879 9880
= 9881 1
+ 9301 9877
+ 9668 9880
= 9884 9869
= 9880 1
+ 9236 9241
+ 9621 9887
+ 9260 9265
+ 9623 9889
= 9890 1
+ 9238 9887
+ 64 9892
+ 9262 9889
+ 9259 9894
= 9895 9277
+ 9262 9284
+ 9260 9291
= 9897 9898
+ 9352 1
+ 5 9900
= 9355 9901
all 9902
spec 34 9238 1226
spec 9903 9236 9904
spec 9899 9241 9905
refl 9893
law 9907
subst 9896 9892 9742 9906 9908
spec 9626 9887 9627
subst 9891 9893 9743 9909 9910
* 1023 9301
+ 9631 9912
* 5 9668
* 3385 9668
+ 9914 9915
= 9916 1
+ 9621 9912
+ 9623 9915
= 9919 9624
= 9915 1
* 1023 5
* 1023 9237
+ 9922 9923
* 3385 17
* 3385 9261
+ 9925 9926
= 9927 1
+ 9236 9923
+ 9260 9926
= 9930 9284
= 9926 1
* 112 9237
* 1 9933
* 127 9261
* 5 9935
= 9936 59
= 9935 1
* 406 112
* 3106 127
= 9940 2554
refl 9939
law 9942
subst 9941 406 9237 9640 9943
= 1 9940
* 3106 1
* 127 311
= 9946 9947
spec 3407 17 3408
spec 9948 112 9949
subst 9945 9939 9933 9950 9943
subst 9938 9939 9475 9944 9951
subst 9938 9475 9240 9486 9952
refl 9934
law 9954
subst 9937 9933 9240 9953 9955
spec 3388 9237 3390
subst 9932 9934 9241 9956 9957
refl 9929
law 9959
subst 9931 9923 9241 9958 9960
+ 1 9926
= 9927 9962
= 9925 1
* 1 148
* 5 146
= 9966 59
spec 3393 5 3394
refl 9965
law 9969
subst 9967 148 9235 9968 9970
spec 3388 5 3390
subst 9964 9965 9236 9971 9972
refl 9924
law 9974
subst 9963 9922 9236 9973 9975
subst 9928 9929 9887 9961 9976
* 3385 25
+ 9925 3386
= 9978 9979
* 17 252
* 9981 8
* 9981 5
* 9981 1
+ 9983 9984
= 9982 9985
all 9986
spec 74 1023 1226
spec 9987 5 9988
spec 9980 9237 9989
subst 9921 9924 9887 9977 9990
refl 9918
law 9992
subst 9920 9912 9887 9991 9993
+ 1 9915
= 9916 9995
refl 9913
law 9997
subst 9996 9631 9621 9636 9998
subst 9917 9918 9888 9994 9999
* 9738 1
+ 59 3386
= 10001 10002
spec 79 1023 8695
spec 10003 9301 10004
subst 9886 9913 9888 10000 10005
subst 9886 9888 9743 9911 10006
refl 9883
law 10008
subst 9885 9877 9743 10007 10009
+ 1 9880
= 9881 10011
= 9879 1
* 51 9237
+ 218 10014
* 51 9261
+ 4240 10016
= 10017 1
+ 5 10014
+ 17 10016
= 10020 25
spec 56 9237 1226
refl 10019
law 10023
subst 10021 10014 9237 10022 10024
+ 1 10016
= 10017 10026
spec 56 5 1226
refl 10015
law 10029
subst 10027 218 5 10028 10030
subst 10018 10019 9301 10025 10031
* 51 25
+ 4240 55
= 10033 10034
* 51 8
+ 218 55
= 10036 10037
all 10038
spec 74 51 1226
spec 10039 5 10040
spec 10035 9237 10041
subst 10013 10015 9301 10032 10042
refl 9878
law 10044
subst 10012 9876 9301 10043 10045
subst 9882 9883 9744 10010 10046
* 9739 1
+ 55 10001
= 10048 10049
spec 8784 9735 8785
spec 10050 9301 10051
subst 9741 9878 9744 10047 10052
subst 9741 9744 9666 9875 10053
* 9736 502
* 9739 9231
= 10056 10048
refl 10055
law 10058
subst 10057 502 9301 9644 10059
* 1 9231
= 9232 10061
= 723 1
+ 9735 51
+ 9738 51
= 10065 1
+ 51 1023
+ 1 10067
+ 5 289
+ 51 8
= 10069 10070
spec 34 1 1226
spec 33 51 10072
spec 10071 1023 10073
+ 1023 51
+ 1 10075
+ 3385 51
+ 5 10077
= 10078 8
+ 3385 1
+ 1 3385
= 10080 10081
spec 15 1023 1226
spec 10082 51 10083
refl 10076
law 10085
subst 10079 10075 10067 10084 10086
+ 9738 1
+ 5 10080
= 10088 10089
spec 22 1023 8565
spec 10090 51 10091
subst 10066 10076 10068 10087 10092
subst 10066 10068 9736 10074 10093
s 9735
= 1 10065
+ 9735 0
s 10097
+ 9738 0
s 10099
= 10100 193
add0 9735
law 10102
refl 10098
law 10104
subst 10101 10097 9735 10103 10105
addS 9735 0
law 10107
subst 10066 10098 10095 10106 10108
refl 10064
law 10110
subst 10096 10064 10095 10109 10111
= 723 193
= 625 1
* 3460 1
* 3516 5
= 10116 1
+ 55 311
+ 218 2716
= 10119 1
+ 1 311
+ 5 2716
= 10122 8
refl 10121
law 10124
subst 10123 311 1023 3395 10125
+ 1 2716
= 10119 10127
refl 10118
law 10129
subst 10128 55 1 9166 10130
subst 10120 10121 9735 10126 10131
* 3516 1
+ 55 2641
= 10133 10134
spec 8784 112 8785
spec 10135 1 10136
subst 10117 10118 9735 10132 10137
= 625 64
refl 361
law 10140
subst 10139 356 3460 9614 10141
subst 10114 10115 9735 10138 10142
refl 501
law 10144
subst 10113 361 9735 10143 10145
subst 10063 10095 10064 10112 10146
subst 10063 10064 9736 10094 10147
refl 503
law 10149
subst 10062 501 9736 10148 10150
subst 9734 10055 9737 10060 10151
subst 9734 9737 9666 10054 10152
refl 504
law 10154
subst 9733 503 9666 10153 10155
subst 9234 9667 9247 9732 10156
subst 9234 9247 508 9662 10157
gen 10158
gen 10159
gen 10160
gen 10161
mp 513 9230 10162
intro 10163
imp 480 7974
all 10165
imp 10166 89
all 10167
imp 10168 89
imp 204 10169
all 10170
spec 10170 1 1226
spec 92 1 1226
mp 92 10172 10173
intro 10174
imp 360 7974
all 10176
imp 10177 89
all 10178
imp 10179 89
imp 436 10180
imp 10170 10181
all 10182
= 7 0
imp 10184 89
all 10185
imp 10186 89
imp 10187 491
all 10188
imp 10189 89
all 10190
imp 10191 89
imp 97 10192
ind 10170
* 6 112
s 10195
* 10196 1
* 238 0
s 10198
= 10197 10199
imp 10200 89
all 10201
imp 10202 89
imp 10187 10203
all 10204
spec 10190 0 1226
spec 181 1 1226
imp 97 186
imp 236 10208
= 722 17
imp 10210 89
all 10211
imp 10212 89
imp 108 1805
imp 10213 10214
all 10215
spec 125 193 1226
spec 10216 0 10217
spec 10209 1 10218
mp 10187 10219 1226
mp 97 10220 4778
mp 180 10207 10221
intro 10222
dne 10223
intro 10224
gen 10225
mp 10205 10206 10226
intro 10227
intro 10228
mp 10193 10194 10229
spec 7175 5 7176
mp 102 10231 7178
mp 436 10232 1226
mp 204 1226 10233
= 7 618
imp 10235 89
all 10236
imp 10237 89
* 6664 17
s 10239
= 7984 10240
imp 10241 89
all 10242
imp 10243 89
imp 10238 10244
all 10245
imp 10246 89
all 10247
imp 10248 89
* 441 5
= 10250 8190
imp 10251 89
all 10252
imp 10253 89
imp 10254 89
all 10255
= 113 112
imp 10257 89
all 10258
imp 10259 89
* 571 5
= 10261 8201
imp 10262 89
all 10263
imp 10264 89
imp 10265 89
all 10266
imp 10267 89
imp 7965 10268
imp 8129 10269
imp 6662 10270
imp 1206 10271
imp 1818 6708
imp 302 10273
all 10274
* 742 5
s 8226
= 10276 10277
imp 10278 89
all 10279
imp 10280 89
imp 10281 89
all 10282
imp 10283 89
imp 436 10284
imp 6785 10285
imp 10275 10286
imp 1500 10287
all 10288
= 59 747
imp 10290 89
all 10291
imp 10292 89
imp 421 10293
imp 302 10294
all 10295
* 775 5
* 5947 1
s 10298
= 10297 10299
imp 10300 89
all 10301
imp 10302 89
imp 10303 89
all 10304
imp 10305 89
imp 436 10306
imp 432 10307
imp 10296 10308
imp 1504 10309
all 10310
all 10311
spec 457 112 1226
spec 10312 17 10313
spec 10289 17 10314
spec 10272 5 10315
mp 417 10316 1226
mp 428 10317 1226
spec 92 17 1226
mp 10260 10318 10319
mp 797 10320 1226
= 7 620
imp 10322 89
all 10323
imp 10324 89
* 8331 17
s 10326
= 8363 10327
imp 10328 89
all 10329
imp 10330 89
imp 10325 10331
all 10332
imp 10333 89
all 10334
imp 10335 89
= 7 846
imp 10337 89
all 10338
imp 10339 89
* 6925 1
* 6956 17
s 10342
= 10341 10343
imp 10344 89
all 10345
imp 10346 89
imp 10340 10347
all 10348
imp 10349 89
all 10350
imp 10351 89
* 127 10327
+ 10353 17
* 8331 10354
s 10355
= 8363 10356
imp 10357 89
all 10358
imp 10359 89
imp 10325 10360
all 10361
* 17 8190
+ 10363 1
spec 10350 10364 1226
* 775 1
= 10366 5
imp 10367 89
all 10368
imp 10369 89
s 8440
* 8033 10371
* 112 10371
+ 10373 5
* 6664 10374
s 10375
= 1 10356
* 8331 1
s 10378
* 127 10379
+ 10380 1
* 8331 10381
s 10382
* 8333 10379
= 10383 10384
* 6956 1
s 10386
* 5 10387
+ 10388 1
* 6956 10389
s 10390
* 6956 5
s 10392
* 10393 10387
= 10391 10394
all 10395
spec 468 6664 1226
spec 10396 112 10397
spec 10385 5 10398
refl 10376
law 10400
subst 10377 10376 10372 10399 10401
= 1 127
imp 10403 89
* 8333 10327
= 8363 10405
imp 10406 89
all 10407
imp 10408 89
* 6956 252
s 10410
= 10366 10411
imp 10412 89
all 10413
imp 10414 89
* 10411 5
= 10366 10416
imp 10417 89
all 10418
imp 10419 89
imp 10415 10420
= 8283 17
imp 10422 89
all 10423
imp 10424 89
= 8283 69
imp 10426 89
all 10427
imp 10428 89
imp 10425 10429
all 10430
* 193 569
s 10432
spec 322 10433 1226
spec 10431 8033 10434
spec 10421 10371 10435
= 7 252
imp 10437 89
all 10438
imp 10439 89
= 10341 10411
imp 10441 89
all 10442
imp 10443 89
imp 8360 10444
spec 10445 1 1226
spec 209 127 7917
spec 325 1 1226
spec 324 127 10448
mp 10325 10449 1226
mp 6094 10447 10450
mp 10404 10451 1226
mp 10440 10446 10452
mp 8367 10436 10453
mp 10409 1226 10454
intro 10455
* 6956 112
s 10457
* 10411 10458
= 10341 10459
imp 10460 89
all 10461
imp 10462 89
subst 2459 1 127 1226 2461
* 846 747
s 10465
* 10466 1
= 10467 5
imp 10468 89
all 10469
imp 10470 89
* 10371 8033
= 1 10405
* 8333 1
* 1 8333
= 10474 10475
spec 66 8033 1226
spec 10476 10371 10477
refl 10372
law 10479
subst 10473 10372 10472 10478 10480
* 5917 1
= 10482 10327
imp 10483 89
all 10484
imp 10485 89
= 10467 10458
imp 10487 89
all 10488
imp 10489 89
* 10458 5
= 10467 10491
imp 10492 89
all 10493
imp 10494 89
imp 10490 10495
* 1329 780
s 10497
* 10498 1
= 10499 17
imp 10500 89
all 10501
imp 10502 89
= 10499 69
imp 10504 89
all 10505
imp 10506 89
imp 10503 10507
all 10508
spec 322 5888 1226
spec 10509 10371 10510
spec 10496 8033 10511
* 5888 17
= 10513 10371
spec 10484 17 1226
mp 10514 10515 1226
intro 10516
mp 10486 10512 10517
subst 10471 10472 10372 10481 10518
subst 10463 127 1 10464 10519
mp 10409 1226 10520
intro 10521
mp 10404 10456 10522
intro 10523
dne 10524
subst 10370 10372 10376 10402 10525
intro 10526
gen 10527
mp 10362 10365 10528
intro 10529
mp 10352 1226 10530
intro 10531
gen 10532
mp 10253 1226 10533
intro 10534
dne 10535
mp 10336 1226 10536
intro 10537
gen 10538
mp 10256 10321 10539
intro 10540
dne 10541
mp 10249 1226 10542
intro 10543
gen 10544
mp 10168 10234 10545
intro 10546
dne 10547
intro 10548
intro 10549
gen 10550
mp 10183 10230 10551
mp 10171 10175 10552
intro 10553
intro 10554
gen 10555
gen 10556
mp 500 10164 10557
intro 10558
s 148
* 17 10560
+ 10561 5
* 112 10562
s 10563
= 10564 1
* 17 17
* 5 10566
* 1 10567
+ 4839 9259
+ 10568 10569
+ 51 10570
s 406
* 10572 10560
= 1 10573
= 10573 1
+ 51 9259
+ 51 4839
* 10576 10577
+ 51 9237
+ 51 9235
* 10579 10580
= 10581 1
+ 10568 9259
+ 10577 10583
* 5 9240
+ 10585 9237
+ 10580 10586
= 10587 1
+ 4839 10583
+ 51 10589
+ 9235 10586
+ 51 10591
= 10592 289
+ 10585 1
+ 9235 10594
+ 9235 1
+ 10585 10596
= 10595 10597
+ 5008 8
+ 5008 1
+ 5 10600
= 10599 10601
all 10602
spec 34 4839 1226
spec 10603 10568 10604
spec 10598 9259 10605
refl 10590
law 10607
subst 10593 10589 10570 10606 10608
+ 10580 1
+ 51 10596
= 10610 10611
+ 8780 1
= 10613 10070
all 10614
spec 23 51 1226
spec 10615 4839 10616
spec 10612 10583 10617
subst 10588 10590 10571 10609 10618
* 51 10577
* 9259 10577
+ 10620 10621
* 51 10580
* 9237 10580
+ 10623 10624
= 10625 1
+ 10577 10621
+ 10580 10624
= 10628 10610
= 10624 1
+ 9259 10568
+ 9237 1
+ 1 9237
= 10632 10633
spec 15 9259 1226
spec 10634 10568 10635
* 9259 4839
+ 9544 10637
* 9237 51
* 9237 9235
+ 10639 10640
= 10641 1
+ 9259 10637
+ 9237 10640
= 10644 10632
= 10640 1
* 1 10566
* 5 10647
* 5 9239
* 17 10649
= 10650 1
* 64 10566
spec 9553 10566 9554
* 59 10566
* 69 9239
* 1 9239
= 10655 10656
= 70 4839
spec 66 5 1226
spec 10658 1 10659
refl 10654
law 10661
subst 10657 59 64 10660 10662
= 1 10655
* 148 1
* 112 59
= 10665 10666
all 10667
spec 86 5 1226
spec 10668 1 10669
spec 84 10566 10670
subst 10664 10654 10648 10671 10662
subst 10651 10654 10652 10663 10672
subst 10651 10652 10568 10653 10673
* 17 4839
* 5 10675
* 112 9235
* 17 10677
= 10678 70
= 10677 1
* 4839 17
* 9235 1
* 5 311
= 10682 10683
spec 85 17 3389
spec 10684 17 10685
* 70 17
* 148 112
= 10688 1023
= 311 1023
spec 66 17 1226
spec 10690 1 10691
refl 10687
law 10693
subst 10689 70 4839 10692 10694
= 1 10688
spec 9483 1 9484
spec 10667 17 10697
subst 10696 10687 10675 10698 10694
subst 10680 10687 10681 10695 10699
subst 10680 10681 10647 10686 10700
refl 10676
law 10702
subst 10679 10675 10647 10701 10703
* 17 311
= 9571 10705
spec 10668 17 10669
spec 10706 4839 10707
subst 10646 10676 10648 10704 10708
subst 10646 10648 10568 10674 10709
refl 10643
law 10711
subst 10645 10637 10568 10710 10712
+ 1 10640
= 10641 10714
spec 53 9259 1226
refl 10638
law 10717
subst 10715 9544 9259 10716 10718
subst 10642 10643 10631 10713 10719
* 9237 289
+ 10639 9571
= 10721 10722
* 9261 8
* 9261 5
+ 10725 9480
= 10724 10726
all 10727
spec 74 9259 1226
spec 10728 51 10729
spec 10723 4839 10730
subst 10630 10638 10631 10720 10731
subst 10630 10631 10583 10636 10732
refl 10627
law 10734
subst 10629 10621 10583 10733 10735
+ 1 10624
= 10625 10737
= 10623 1
* 51 51
* 51 4839
+ 10740 10741
* 51 9235
+ 10740 10743
= 10744 1
+ 51 10741
+ 51 10743
= 10747 289
spec 56 4839 1226
refl 10746
law 10750
subst 10748 10741 4839 10749 10751
+ 1 10743
= 10744 10753
spec 56 51 1226
refl 10742
law 10756
subst 10754 10740 51 10755 10757
subst 10745 10746 10577 10752 10758
* 51 289
+ 10740 55
= 10760 10761
spec 10039 51 10040
spec 10762 4839 10763
subst 10739 10742 10577 10759 10764
refl 10622
law 10766
subst 10738 10620 10577 10765 10767
subst 10626 10627 10584 10736 10768
* 10579 1
+ 55 9571
= 10770 10771
spec 8784 9259 8785
spec 10772 10577 10773
subst 10582 10622 10584 10769 10774
subst 10582 10584 10571 10619 10775
* 10576 459
* 10579 10560
= 10778 10770
= 10560 1
+ 4839 51
+ 1 9235
= 10596 10782
spec 15 4839 1226
spec 10783 51 10784
s 4839
+ 9235 51
= 1 10787
= 10787 1
+ 4839 0
s 10790
+ 9235 0
s 10792
= 10793 193
add0 4839
law 10795
refl 10791
law 10797
subst 10794 10790 4839 10796 10798
addS 4839 0
law 10800
subst 10789 10791 10786 10799 10801
refl 10781
law 10803
subst 10788 10781 10786 10802 10804
= 10560 193
refl 459
law 10807
subst 10806 70 4839 10692 10808
subst 10780 10786 10781 10805 10809
subst 10780 10781 10577 10785 10810
refl 10777
law 10812
subst 10779 459 10577 10811 10813
* 1 10560
= 10573 10815
= 10572 1
+ 9259 51
spec 10634 51 10635
s 9259
+ 9237 51
= 1 10821
= 10821 1
+ 9259 0
s 10824
+ 9237 0
s 10826
= 10827 193
add0 9259
law 10829
refl 10825
law 10831
subst 10828 10824 9259 10830 10832
addS 9259 0
law 10834
subst 10823 10825 10820 10833 10835
refl 10818
law 10837
subst 10822 10818 10820 10836 10838
= 10572 193
spec 10690 5 10691
refl 464
law 10842
subst 10840 69 9259 10841 10843
subst 10817 10820 10818 10839 10844
subst 10817 10818 10576 10819 10845
refl 465
law 10847
subst 10816 464 10576 10846 10848
subst 10575 10777 10578 10814 10849
subst 10575 10578 10571 10776 10850
subst 10574 465 10571 10851 10848
+ 10570 51
+ 9235 9237
+ 10585 10854
+ 10855 51
= 10856 1
+ 51 10569
+ 10568 10858
+ 10585 289
+ 51 10594
= 10860 10861
* 17 9264
+ 10863 8
+ 10863 1
+ 5 10865
= 10864 10866
all 10867
spec 34 10568 1226
spec 10868 51 10869
spec 10862 10569 10870
+ 10569 51
+ 10568 10872
+ 10854 51
+ 10585 10874
= 10875 10594
= 10874 1
+ 4839 10576
+ 9235 289
= 10879 10611
spec 10603 51 10604
spec 10880 9259 10881
+ 4839 10818
+ 9235 10821
= 10884 10596
refl 10883
law 10886
subst 10885 10818 10576 10819 10887
+ 10854 1
+ 9235 10632
= 10889 10890
+ 5008 5
+ 10892 1
= 10893 10599
all 10894
spec 23 4839 1226
spec 10895 9259 10896
spec 10891 51 10897
subst 10877 10883 10878 10888 10898
subst 10877 10878 10858 10882 10899
refl 10873
law 10901
subst 10876 10872 10858 10900 10902
+ 10855 1
+ 10585 10889
= 10904 10905
+ 10863 5
+ 10907 1
= 10908 10864
all 10909
spec 23 10568 1226
spec 10910 10569 10911
spec 10906 51 10912
subst 10857 10873 10859 10903 10913
subst 10857 10859 10571 10871 10914
s 10570
= 1 10856
+ 10570 0
s 10918
+ 10855 0
s 10920
= 10921 193
add0 10570
law 10923
refl 10919
law 10925
subst 10922 10918 10570 10924 10926
addS 10570 0
law 10928
subst 10857 10919 10916 10927 10929
refl 10853
law 10931
subst 10917 10853 10916 10930 10932
= 10564 193
= 10563 1
* 1 9259
+ 10936 5
+ 1 10937
* 17 10938
* 5 9237
+ 10940 17
+ 5 10941
* 112 10942
= 10943 1
* 17 10937
+ 70 10945
* 112 10941
+ 148 10947
= 10948 1
+ 4839 10945
+ 9235 10947
= 10951 10596
= 10947 1
* 17 10936
+ 10954 69
* 112 10940
+ 10956 406
= 10957 1
+ 10568 69
+ 10585 406
= 10960 10594
refl 10959
law 10962
subst 10961 69 9259 10841 10963
+ 1 406
= 10957 10965
= 10956 1
* 17 9259
* 1 10968
* 5 9933
= 10970 59
= 9933 1
* 9259 17
spec 10706 17 10707
* 69 17
= 9939 1023
refl 10975
law 10977
subst 10976 69 9259 10841 10978
= 1 9939
* 406 1
* 112 70
= 10981 10982
spec 9483 5 9484
spec 10983 17 10984
subst 10980 10975 10968 10985 10978
subst 10972 10975 10973 10979 10986
subst 10972 10973 10567 10974 10987
refl 10969
law 10989
subst 10971 10968 10567 10988 10990
* 4839 9259
spec 10684 9259 10685
* 70 9259
* 148 9237
= 10995 9238
refl 10994
law 10997
subst 10996 70 4839 10692 10998
= 1 10995
spec 10667 9259 10697
subst 11000 10994 10954 11001 10998
subst 10967 10994 10992 10999 11002
subst 10967 10992 10969 10993 11003
subst 10967 10969 10568 10991 11004
refl 10955
law 11006
subst 10966 10954 10568 11005 11007
subst 10958 10959 10583 10964 11008
+ 10940 1
* 112 11010
+ 10956 311
= 11011 11012
spec 9453 10936 9454
spec 11013 5 11014
subst 10953 10955 10583 11009 11015
refl 10950
law 11017
subst 10952 10945 10583 11016 11018
+ 1 10947
= 10948 11020
refl 10946
law 11022
subst 11021 70 4839 10692 11023
subst 10949 10950 10589 11019 11024
spec 9453 1 9454
spec 8632 10937 11026
subst 10944 10946 10589 11025 11027
subst 10944 10589 10570 10606 11028
= 10563 311
= 10562 1
+ 10937 1
+ 10941 5
= 11033 1
+ 10936 13
+ 10940 8
+ 5 11010
= 11036 11037
* 17 9261
+ 11039 8
+ 11039 1
+ 5 11041
= 11040 11042
all 11043
spec 34 10936 1226
spec 11044 1 11045
spec 11038 5 11046
+ 10936 8
+ 10940 18
= 11049 11010
refl 11048
law 11051
subst 11050 8 13 8822 11052
+ 10941 1
+ 10940 25
= 11054 11055
+ 11039 5
+ 11057 1
= 11058 11040
all 11059
spec 23 10936 1226
spec 11060 5 11061
spec 11056 1 11062
subst 11034 11048 11035 11053 11063
subst 11034 11035 10938 11047 11064
= 10562 13
= 10561 1
* 5 10577
* 17 10580
= 11069 1
+ 5 10936
spec 7943 10936 7944
* 5 4839
+ 8616 11073
* 17 9235
+ 8619 11075
= 11076 1
+ 5 11073
+ 17 11075
= 11079 25
= 11075 1
* 64 17
spec 9553 17 9554
* 59 17
* 69 112
= 11085 1023
refl 11084
law 11087
subst 11086 59 64 10660 11088
= 1 11085
spec 84 17 10670
subst 11090 11084 11073 11091 11088
subst 11081 11084 11082 11089 11092
subst 11081 11082 10936 11083 11093
refl 11078
law 11095
subst 11080 11073 10936 11094 11096
+ 1 11075
= 11076 11098
refl 11074
law 11100
subst 11099 8616 5 3199 11101
subst 11077 11078 11071 11097 11102
spec 8648 4839 8649
subst 11070 11074 11071 11103 11104
subst 11070 11071 10937 11072 11105
= 10561 70
refl 460
law 11108
subst 11107 459 10577 10811 11109
subst 11067 11068 10937 11106 11110
refl 461
law 11112
subst 11066 460 10937 11111 11113
subst 11031 11032 10938 11065 11114
refl 462
law 11116
subst 11030 461 10938 11115 11117
subst 10935 10939 10570 11029 11118
refl 463
law 11120
subst 10934 462 10570 11119 11121
subst 10565 10916 10853 10933 11122
subst 10565 10853 10571 10915 11123
subst 10565 10571 465 10852 11124
gen 11125
gen 11126
gen 11127
mp 469 10559 11128
intro 11129
* 5259 5
* 5888 1
s 11132
= 11131 11133
imp 11134 89
all 11135
imp 11136 89
imp 11137 89
all 11138
imp 11139 89
= 58 252
imp 11141 89
all 11142
spec 6661 193 1226
spec 293 1 1226
mp 293 11144 11145
= 113 127
imp 11147 89
all 11148
imp 11149 89
imp 692 186
imp 6513 11151
spec 10216 17 10217
spec 11152 112 11153
+ 193 5
= 11155 17
spec 478 5 1226
+ 6 17
= 11158 1
+ 51 13
+ 168 5
= 1 11161
= 11161 1
+ 3458 5
= 11164 1
+ 51 18
= 11166 289
refl 10070
law 11168
subst 11167 8 13 8822 11169
+ 3458 1
+ 51 25
= 11171 11172
spec 10615 5 10616
spec 11173 1 11174
subst 11165 10070 11160 11170 11175
= 11161 13
= 168 1
+ 5 51
spec 7943 51 7944
= 1 3486
= 3486 1
+ 5 0
s 11183
= 3494 193
add0 5
law 11186
refl 11184
law 11188
subst 11185 11183 5 11187 11189
addS 5 0
law 11191
subst 11182 11184 6 11190 11192
refl 11179
law 11194
subst 11181 11179 6 11193 11195
subst 11178 11179 8780 11180 11196
refl 7
law 11198
subst 11177 6 8780 11197 11199
subst 11163 10613 11160 11176 11200
subst 11162 7 11160 11201 11199
+ 289 5
spec 10615 1 10616
spec 10614 5 11204
= 11158 42
= 6 1
+ 1 51
spec 15 1 1226
spec 14 51 11209
= 1 11179
= 11179 1
+ 1 0
s 11213
= 11184 193
add0 1
law 11216
refl 11214
law 11218
subst 11215 11213 1 11217 11219
addS 1 0
law 11221
subst 11212 11214 193 11220 11222
refl 11208
law 11224
subst 11211 11208 193 11223 11225
subst 11207 11208 289 11210 11226
refl 11155
law 11228
subst 11206 193 289 11227 11229
subst 11159 11203 11160 11205 11230
subst 11159 11160 7 11202 11231
subst 11159 7 17 1226 11232
mp 11156 11157 11233
intro 11234
mp 480 11154 11235
mp 11150 11236 1226
mp 7965 11146 11237
* 6807 5
s 10482
= 11239 11240
imp 11241 89
all 11242
imp 11243 89
imp 11244 89
all 11245
imp 11246 89
* 5259 1
* 5258 5258
* 5258 11249
s 11250
= 11248 11251
imp 11252 89
all 11253
= 289 5258
imp 11255 89
all 11256
imp 11257 89
spec 404 437 1226
= 289 625
imp 11260 89
all 11261
imp 11262 89
imp 302 11263
imp 8137 11264
spec 309 168 1226
spec 11265 252 11266
mp 8133 11267 8168
mp 1500 11268 1226
mp 11258 11259 11269
* 620 747
s 11271
* 11272 5
s 10467
= 11273 11274
imp 11275 89
all 11276
imp 11277 89
imp 11278 89
all 11279
imp 11280 89
* 618 17
* 618 6806
* 11282 11283
+ 11284 5
* 6807 11285
= 11286 11240
imp 11287 89
all 11288
imp 11289 89
* 356 5258
* 2769 11291
+ 11292 1
spec 11279 11293 1226
* 5259 11293
* 5888 11292
s 11296
= 11295 11297
spec 11288 11292 1226
= 11286 1
* 5259 11292
+ 11301 11248
* 6807 11284
+ 11303 11239
= 11304 1
+ 11301 11251
* 6806 6806
* 6806 11307
s 11308
+ 11303 11309
= 11310 1
* 570 11292
s 11312
+ 11301 11313
* 5826 11284
s 11315
+ 11303 11316
= 11317 1
+ 5259 570
* 11319 11292
s 11320
+ 6807 5826
* 11322 11284
s 11323
* 1 11284
s 11325
= 11324 11326
= 1 5917
= 5917 1
+ 356 168
* 11330 569
s 11331
+ 618 356
* 11333 576
s 11334
= 11335 1
+ 5258 570
s 11337
= 1 11322
+ 6807 1
+ 6806 1
s 11341
= 11340 11342
spec 11 5258 1226
spec 11343 570 11344
refl 11319
law 11346
subst 11339 11319 11338 11345 11347
= 11335 193
* 11333 1
+ 628 361
= 11350 11351
+ 620 5
* 11353 1
+ 7401 59
= 11354 11355
all 11356
spec 80 356 1226
spec 11357 168 11358
spec 11352 569 11359
refl 11332
law 11361
subst 11349 11331 11337 11360 11362
subst 11336 11338 11319 11348 11363
s 3281
= 5917 11365
+ 356 17
s 11367
= 1 11333
addS 356 17
law 11370
refl 11330
law 11372
subst 11369 11330 11368 11371 11373
= 620 193
+ 618 112
= 1 11376
refl 11367
law 11378
subst 11377 11367 127 1226 11379
refl 618
law 11381
subst 11375 127 11367 11380 11382
subst 8791 11368 11330 11374 11383
refl 5888
law 11385
subst 11366 618 11330 11384 11386
subst 11329 11332 11319 11364 11387
subst 11328 5888 11319 11388 11386
refl 11321
law 11390
subst 11327 11319 5888 11389 11391
+ 11301 11312
s 11393
+ 11303 11315
s 11395
= 11396 193
= 1 11323
* 11322 1
* 6807 1
* 5826 1
+ 11400 11401
= 11399 11402
+ 11272 5
* 11404 1
* 11272 1
+ 11406 59
= 11405 11407
all 11408
spec 80 5259 1226
spec 11409 570 11410
spec 11403 11292 11411
refl 11320
law 11413
subst 11398 11320 11393 11412 11414
refl 11394
law 11416
subst 11397 11393 11320 11415 11417
addS 11301 11312
law 11419
subst 11318 11394 11321 11418 11420
subst 11318 11321 11297 11392 11421
+ 11303 193
= 11310 11423
= 1 11315
= 11315 1
* 168 2769
* 569 11291
* 11427 11428
* 576 11283
* 1 11430
= 11431 11308
* 356 11282
= 1 11433
= 11433 1
* 168 5
* 356 11436
* 356 17
* 618 11438
= 11439 628
refl 11437
law 11441
subst 11440 11436 569 1226 11442
+ 10940 9235
+ 9259 11444
+ 5 11445
= 1 11439
= 11439 1
+ 5 9259
* 3460 11449
* 3516 9242
= 11451 1
+ 11449 11444
+ 9242 1
+ 17 10632
= 11454 11455
spec 8522 9259 8523
spec 11456 11444 11457
* 51 11449
* 112 11449
+ 11459 11460
* 51 9242
* 127 9242
+ 11462 11463
= 11464 1
+ 11449 11460
+ 9242 11463
= 11467 11454
= 11463 1
+ 9235 10940
+ 1 5008
= 10600 11471
spec 15 9235 1226
spec 11472 10940 11473
* 112 9259
+ 148 11475
* 127 9237
+ 146 11477
= 11478 1
+ 9235 11475
+ 5008 11477
= 11481 10600
= 11477 1
* 5 406
* 17 3106
= 11485 70
refl 11484
law 11487
subst 11486 406 9237 9640 11488
* 9235 17
* 5008 1
* 17 2641
= 11491 11492
spec 10668 112 10669
spec 11493 17 11494
* 148 17
* 146 112
= 11497 1023
refl 11496
law 11499
subst 11498 148 9235 9968 11500
= 1 11497
* 146 1
* 127 70
= 11503 11504
spec 3407 5 3408
spec 11505 17 11506
subst 11502 11496 11475 11507 11500
subst 11483 11496 11490 11501 11508
subst 11483 11490 11484 11495 11509
subst 11483 11484 10940 11489 11510
refl 11480
law 11512
subst 11482 11475 10940 11511 11513
+ 1 11477
= 11478 11515
refl 11476
law 11517
subst 11516 148 9235 9968 11518
subst 11479 11480 11470 11514 11519
* 127 25
+ 146 2641
= 11521 11522
* 252 8
+ 3403 2646
= 11524 11525
all 11526
spec 74 112 1226
spec 11527 5 11528
spec 11523 9259 11529
subst 11469 11476 11470 11520 11530
subst 11469 11470 11444 11474 11531
refl 11466
law 11533
subst 11468 11460 11444 11532 11534
+ 1 11463
= 11464 11536
= 11462 1
* 51 9259
+ 218 11539
+ 4240 10014
= 11541 1
+ 5 11539
+ 17 10014
= 11544 25
spec 56 9259 1226
refl 11543
law 11547
subst 11545 11539 9259 11546 11548
+ 1 10014
= 11541 11550
refl 11540
law 11552
subst 11551 218 5 10028 11553
subst 11542 11543 11449 11549 11554
spec 10035 9259 10041
subst 11538 11540 11449 11555 11556
refl 11461
law 11558
subst 11537 11459 11449 11557 11559
subst 11465 11466 11453 11535 11560
spec 10135 11449 10136
subst 11452 11461 11453 11561 11562
subst 11452 11453 11446 11458 11563
* 3460 11436
* 3516 11438
= 11566 10133
= 11438 1
* 3458 5
* 3460 17
= 11570 1
+ 218 69
+ 4240 406
= 11573 1
+ 5 69
+ 17 406
= 11576 25
refl 11575
law 11578
subst 11577 69 9259 10841 11579
= 11573 10965
refl 11572
law 11582
subst 11581 218 5 10028 11583
subst 11574 11575 11449 11580 11584
= 10115 10118
spec 8784 17 8785
spec 11586 5 11587
subst 11571 11572 11449 11585 11588
= 11438 4839
refl 11436
law 11591
subst 11590 168 3458 3506 11592
subst 11568 11569 11449 11589 11593
refl 11565
law 11595
subst 11567 11436 11449 11594 11596
* 1 11438
= 11439 11598
subst 11599 356 3460 9614 11442
subst 11448 11565 11450 11597 11600
subst 11448 11450 11446 11564 11601
subst 11447 11437 11446 11602 11442
+ 5 9235
* 3458 11604
+ 17 5008
* 3460 11606
= 11607 1
+ 9259 10940
+ 11604 11609
+ 9237 11039
+ 11606 11611
= 11612 1
+ 9235 11609
+ 5 11614
+ 5008 11611
+ 17 11616
= 11617 25
= 11616 1
+ 9259 11470
+ 5008 11039
+ 9237 11621
= 11622 10632
refl 11620
law 11624
subst 11623 11470 11444 11474 11625
+ 5008 10632
+ 9237 10600
= 11627 11628
+ 854 8
+ 854 1
+ 5 11631
= 11630 11632
all 11633
spec 34 9235 1226
spec 11634 9259 11635
spec 11629 10940 11636
subst 11619 11620 11445 11626 11637
refl 11615
law 11639
subst 11618 11614 11445 11638 11640
+ 11606 1
+ 17 10600
= 11642 11643
spec 8522 9235 8523
spec 11644 11609 11645
subst 11613 11615 11446 11641 11646
* 51 11604
* 17 11604
+ 11648 11649
* 51 11606
* 112 11606
+ 11651 11652
= 11653 1
+ 11604 11649
+ 11606 11652
= 11656 11642
= 11652 1
+ 69 11075
* 112 5008
+ 406 11660
= 11661 1
+ 9259 11075
+ 9237 11660
= 11664 10632
= 11660 1
* 9259 112
spec 10706 112 10707
* 406 127
= 11669 2554
refl 11085
law 11671
subst 11670 69 9259 10841 11672
= 1 11669
spec 10983 112 10984
subst 11674 11085 11075 11675 11672
subst 11666 11085 11667 11673 11676
subst 11666 11667 10940 11668 11677
refl 11663
law 11679
subst 11665 11075 10940 11678 11680
+ 1 11660
= 11661 11682
refl 11659
law 11684
subst 11683 69 9259 10841 11685
subst 11662 11663 11609 11681 11686
* 112 25
+ 406 311
= 11688 11689
spec 9453 5 9454
spec 11690 9235 11691
subst 11658 11659 11609 11687 11692
refl 11655
law 11694
subst 11657 11649 11609 11693 11695
+ 1 11652
= 11653 11697
= 11651 1
+ 218 10743
* 51 5008
+ 4240 11701
= 11702 1
+ 5 10743
+ 17 11701
= 11705 25
spec 56 9235 1226
refl 11704
law 11708
subst 11706 10743 9235 11707 11709
+ 1 11701
= 11702 11711
refl 11700
law 11713
subst 11712 218 5 10028 11714
subst 11703 11704 11604 11710 11715
spec 10035 9235 10041
subst 11699 11700 11604 11716 11717
refl 11650
law 11719
subst 11698 11648 11604 11718 11720
subst 11654 11655 11610 11696 11721
spec 11586 11604 11587
subst 11608 11650 11610 11722 11723
subst 11608 11610 11446 11647 11724
* 3458 2769
* 3460 11282
= 11727 10115
= 11282 1
* 3460 5
* 3516 17
= 11731 1
+ 218 148
+ 4240 146
= 11734 1
+ 5 148
+ 17 146
= 11737 25
refl 11736
law 11739
subst 11738 148 9235 9968 11740
+ 1 146
= 11734 11742
refl 11733
law 11744
subst 11743 218 5 10028 11745
subst 11735 11736 11604 11741 11746
spec 10135 5 10136
subst 11732 11733 11604 11747 11748
= 11282 4839
refl 2769
law 11751
subst 11750 356 3460 9614 11752
subst 11729 11730 11604 11749 11753
refl 11726
law 11755
subst 11728 2769 11604 11754 11756
* 1 11282
= 11433 11758
refl 11427
law 11760
subst 11759 168 3458 3506 11761
subst 11435 11726 11605 11757 11762
subst 11435 11605 11446 11725 11763
subst 11435 11446 11437 11603 11764
subst 11435 11437 5258 11443 11765
subst 11434 11427 5258 11766 11761
* 6806 1
= 11768 11308
= 1 11430
= 11430 1
* 569 356
* 11772 5258
* 576 618
* 11774 6806
* 1 6806
= 11775 11776
* 576 1
= 11778 3281
spec 66 569 1226
spec 11779 356 11780
refl 11773
law 11782
subst 11777 11772 5258 11781 11783
= 1 11775
* 11774 1
* 576 628
= 11786 11787
* 747 5
* 11789 1
* 747 59
= 11790 11791
all 11792
spec 86 569 1226
spec 11793 356 11794
spec 11788 5258 11795
subst 11785 11773 11428 11796 11783
subst 11771 11773 11249 11784 11797
refl 11428
law 11799
subst 11770 11428 11249 11798 11800
refl 11250
law 11802
subst 11769 11249 11428 11801 11803
subst 11432 5258 11427 11767 11804
* 11282 1
* 5826 11806
* 11433 11778
= 11807 11808
* 5872 59
* 747 1
* 625 11811
= 11810 11812
all 11813
* 4154 59
* 996 70
= 11815 11816
all 11817
all 11818
spec 412 168 1226
spec 11819 569 11820
spec 11814 2769 11821
spec 11809 11291 11822
subst 11426 11429 11250 11805 11823
refl 11312
law 11825
subst 11425 11312 11250 11824 11826
refl 11306
law 11828
subst 11424 11250 11312 11827 11829
subst 11311 11314 11297 11422 11830
+ 11303 1
= 11304 11832
refl 11302
law 11834
subst 11833 11248 11251 1226 11835
subst 11305 11306 11297 11831 11836
+ 11284 1
* 6807 11838
+ 11303 11400
= 11839 11840
* 11272 8
+ 11273 11406
= 11842 11843
all 11844
spec 74 5259 1226
spec 11845 11292 11846
spec 11841 1 11847
subst 11300 11302 11297 11837 11848
mp 11298 11299 11849
intro 11850
mp 11290 11294 11851
intro 11852
mp 11281 1226 11853
intro 11854
gen 11855
mp 11254 11270 11856
intro 11857
dne 11858
mp 11247 1226 11859
intro 11860
gen 11861
mp 11143 11238 11862
intro 11863
dne 11864
mp 11140 1226 11865
intro 11866
gen 11867
mp 435 1226 11868
intro 11869
dne 11870
intro 11871
intro 11872
intro 11873
intro 11874
gen 11875
gen 11876
gen 11877
gen 11878
mp 458 11130 11879
intro 11880
* 3106 69
= 11882 1
* 112 83
* 112 69
* 127 11885
= 11886 1
* 112 9552
* 146 148
= 1 11889
spec 11505 70 11506
refl 408
law 11892
subst 11890 408 11888 11891 11893
= 11886 2641
= 11885 1
* 17 148
= 1 11897
= 11897 1
= 11897 70
refl 9552
law 11901
subst 11900 70 4839 10692 11902
subst 11899 11073 10936 11094 11903
subst 11898 9552 10936 11904 11902
* 17 64
= 11475 1
* 1 69
= 11484 59
refl 11908
law 11910
subst 11909 69 9259 10841 11911
* 4839 5
spec 10684 5 10685
* 70 5
= 11496 4839
refl 11915
law 11917
subst 11916 70 4839 10692 11918
= 1 11496
spec 10667 5 10697
subst 11920 11915 11906 11921 11918
subst 11907 11915 11913 11919 11922
subst 11907 11913 11908 11914 11923
subst 11907 11908 10936 11912 11924
= 11885 311
refl 83
law 11927
subst 11926 59 64 10660 11928
subst 11896 11906 10936 11925 11929
subst 11896 10936 9552 11905 11930
refl 11884
law 11932
subst 11895 83 9552 11931 11933
subst 11887 11888 408 11894 11934
spec 9948 59 9949
subst 11883 11884 408 11935 11936
gen 11937
gen 11938
gen 11939
gen 11940
mp 413 11881 11941
intro 11942
spec 395 1 1226
mp 302 11944 1226
* 168 1
* 17 10566
s 11947
= 11946 11948
imp 11949 89
all 11950
imp 11951 89
s 59
* 6 11953
= 11954 399
spec 11950 11953 1226
s 64
* 193 11957
* 1 1
* 1 11959
s 11960
= 11958 11961
subst 2602 5 193 1226 2610
* 6 5
s 11964
* 5505 11965
= 11966 1
+ 11959 11960
+ 11959 11968
+ 11959 11969
+ 1 11970
+ 1 11971
+ 1 11972
+ 51 11973
+ 51 11974
* 193 193
* 193 11976
s 11977
* 6 6
* 6 11979
s 11980
= 1 11981
= 11981 1
+ 11974 51
+ 397 398
+ 397 11985
+ 397 11986
+ 5 11987
+ 5 11988
+ 5 11989
+ 51 11990
+ 11991 51
= 11992 1
+ 11973 51
+ 51 11994
+ 11990 51
+ 51 11996
= 11997 289
= 11996 1
+ 51 11972
+ 1 12000
spec 10071 11972 10073
+ 11972 51
+ 1 12003
+ 11989 51
+ 5 12005
= 12006 8
= 12005 1
+ 51 11971
+ 1 12009
spec 10071 11971 10073
+ 11971 51
+ 1 12012
+ 11988 51
+ 5 12014
= 12015 8
= 12014 1
+ 51 11970
+ 1 12018
spec 10071 11970 10073
+ 11970 51
+ 1 12021
+ 11987 51
+ 5 12023
= 12024 8
= 12023 1
+ 51 11969
+ 11959 12027
+ 397 289
+ 397 1
+ 51 12030
= 12029 12031
+ 10566 8
+ 10566 1
+ 5 12034
= 12033 12035
all 12036
spec 34 11959 1226
spec 12037 51 12038
spec 12032 11969 12039
+ 11969 51
+ 11959 12041
+ 11986 51
+ 397 12043
= 12044 12030
= 12043 1
+ 51 11968
+ 11959 12047
spec 12032 11968 12039
+ 11968 51
+ 11959 12050
+ 11985 51
+ 397 12052
= 12053 12030
= 12052 1
+ 51 11960
+ 11959 12056
spec 12032 11960 12039
+ 11960 51
+ 11959 12059
+ 398 51
+ 397 12061
= 12062 12030
+ 398 1
+ 1 398
= 12064 12065
spec 15 11960 1226
spec 12066 51 12067
refl 12060
law 12069
subst 12063 12059 12056 12068 12070
+ 11985 1
+ 397 12064
= 12072 12073
+ 10566 5
+ 12075 1
= 12076 12033
all 12077
spec 23 11959 1226
spec 12078 11960 12079
spec 12074 51 12080
subst 12055 12060 12057 12071 12081
subst 12055 12057 12047 12058 12082
refl 12051
law 12084
subst 12054 12050 12047 12083 12085
+ 11986 1
+ 397 12072
= 12087 12088
spec 12078 11968 12079
spec 12089 51 12090
subst 12046 12051 12048 12086 12091
subst 12046 12048 12027 12049 12092
refl 12042
law 12094
subst 12045 12041 12027 12093 12095
+ 11987 1
+ 397 12087
= 12097 12098
spec 12078 11969 12079
spec 12099 51 12100
subst 12026 12042 12028 12096 12101
subst 12026 12028 12018 12040 12102
refl 12022
law 12104
subst 12025 12021 12018 12103 12105
+ 11988 1
+ 5 12097
= 12107 12108
spec 22 11970 8565
spec 12109 51 12110
subst 12017 12022 12019 12106 12111
subst 12017 12019 12009 12020 12112
refl 12013
law 12114
subst 12016 12012 12009 12113 12115
+ 11989 1
+ 5 12107
= 12117 12118
spec 22 11971 8565
spec 12119 51 12120
subst 12008 12013 12010 12116 12121
subst 12008 12010 12000 12011 12122
refl 12004
law 12124
subst 12007 12003 12000 12123 12125
+ 11990 1
+ 5 12117
= 12127 12128
spec 22 11972 8565
spec 12129 51 12130
subst 11999 12004 12001 12126 12131
subst 11999 12001 11974 12002 12132
refl 11995
law 12134
subst 11998 11994 11974 12133 12135
+ 11991 1
+ 51 12127
= 12137 12138
spec 10615 11973 10616
spec 12139 51 12140
subst 11993 11995 11975 12136 12141
s 11974
= 1 11992
+ 11974 0
s 12145
+ 11991 0
s 12147
= 12148 193
add0 11974
law 12150
refl 12146
law 12152
subst 12149 12145 11974 12151 12153
addS 11974 0
law 12155
subst 11993 12146 12143 12154 12156
refl 11984
law 12158
subst 12144 11984 12143 12157 12159
= 11981 193
= 11980 1
+ 1 11959
+ 1 12163
+ 51 12164
* 289 12165
+ 5 397
+ 5 12167
+ 51 12168
* 8780 12169
= 12170 1
+ 1 11969
+ 12165 12172
+ 5 11986
+ 12169 12174
= 12175 1
+ 12164 12172
+ 51 12177
+ 12168 12174
+ 51 12179
= 12180 289
= 12179 1
+ 12163 12172
+ 1 12183
+ 12167 12174
+ 5 12185
= 12186 8
= 12185 1
+ 11959 12172
+ 1 12189
+ 397 12174
+ 5 12191
= 12192 8
+ 397 8
+ 5 12030
= 12194 12195
spec 12037 1 12038
spec 12196 11969 12197
refl 12190
law 12199
subst 12193 12189 11971 12198 12200
+ 12167 1
= 12202 12195
spec 22 11959 8565
spec 12203 12172 12204
subst 12188 12190 11972 12201 12205
refl 12184
law 12207
subst 12187 12183 11972 12206 12208
+ 12168 1
+ 5 12202
= 12210 12211
spec 22 12163 8565
spec 12212 12172 12213
subst 12182 12184 11973 12209 12214
refl 12178
law 12216
subst 12181 12177 11973 12215 12217
+ 12169 1
+ 51 12210
= 12219 12220
spec 10615 12164 10616
spec 12221 12172 12222
subst 12176 12178 11974 12218 12223
* 51 12165
* 1 12165
+ 12225 12226
* 51 12169
* 5 12169
+ 12228 12229
= 12230 1
+ 12165 12226
+ 12169 12229
= 12233 12219
= 12229 1
* 1 12164
+ 52 12236
* 5 12168
+ 8616 12238
= 12239 1
+ 1 12236
+ 5 12238
= 12242 8
= 12238 1
* 1 12163
+ 11959 12245
* 5 12167
+ 397 12247
= 12248 12030
* 5 8
+ 397 59
= 12250 12251
spec 73 1 8669
spec 12252 11959 12253
refl 12246
law 12255
subst 12249 12245 11968 12254 12256
spec 12252 12163 12253
subst 12244 12246 11969 12257 12258
refl 12241
law 12260
subst 12243 12236 11969 12259 12261
+ 1 12238
= 12239 12263
refl 12237
law 12265
subst 12264 52 1 8677 12266
subst 12240 12241 12172 12262 12267
spec 8684 12164 8685
subst 12235 12237 12172 12268 12269
refl 12232
law 12271
subst 12234 12226 12172 12270 12272
+ 1 12229
= 12230 12274
= 12228 1
* 51 12164
+ 10740 12277
* 51 12168
+ 10740 12279
= 12280 1
+ 51 12277
+ 51 12279
= 12283 289
= 12279 1
* 51 12163
+ 55 12286
* 51 12167
+ 218 12288
= 12289 1
+ 1 12286
+ 5 12288
= 12292 8
= 12288 1
* 51 11959
+ 55 12295
* 51 397
+ 218 12297
= 12298 1
+ 1 12295
+ 5 12297
= 12301 8
spec 56 11959 1226
refl 12300
law 12304
subst 12302 12295 11959 12303 12305
+ 1 12297
= 12298 12307
refl 12296
law 12309
subst 12308 55 1 9166 12310
subst 12299 12300 12163 12306 12311
spec 10039 1 10040
spec 10038 11959 12313
subst 12294 12296 12163 12312 12314
refl 12291
law 12316
subst 12293 12286 12163 12315 12317
+ 1 12288
= 12289 12319
refl 12287
law 12321
subst 12320 55 1 9166 12322
subst 12290 12291 12164 12318 12323
spec 10038 12163 12313
subst 12285 12287 12164 12324 12325
refl 12282
law 12327
subst 12284 12277 12164 12326 12328
+ 1 12279
= 12280 12330
refl 12278
law 12332
subst 12331 10740 51 10755 12333
subst 12281 12282 12165 12329 12334
spec 10762 12164 10763
subst 12276 12278 12165 12335 12336
refl 12227
law 12338
subst 12275 12225 12165 12337 12339
subst 12231 12232 12173 12273 12340
spec 8784 1 8785
spec 8783 12165 12342
subst 12171 12227 12173 12341 12343
subst 12171 12173 11974 12224 12344
* 289 11976
* 8780 11979
= 12347 8781
= 11979 1
* 289 289
* 8780 8780
= 12351 1
+ 289 12163
spec 10614 12163 11204
* 1 289
+ 10760 12355
* 51 8780
* 5 8780
+ 12357 12358
= 12359 1
+ 289 12355
+ 8780 12358
= 12362 10613
= 12358 1
+ 52 11959
+ 8616 397
+ 1 397
= 12366 12367
refl 12365
law 12369
subst 12368 52 1 8677 12370
spec 8684 1 8685
subst 12364 12365 12163 12371 12372
refl 12361
law 12374
subst 12363 12355 12163 12373 12375
+ 1 12358
= 12359 12377
= 12357 1
+ 10740 218
= 12380 1
+ 51 55
+ 51 218
= 12383 289
refl 12382
law 12385
subst 12384 55 1 9166 12386
+ 1 218
= 12380 12388
refl 10761
law 12390
subst 12389 10740 51 10755 12391
subst 12381 12382 289 12387 12392
spec 10762 1 10763
subst 12379 10761 289 12393 12394
refl 12356
law 12396
subst 12378 10760 289 12395 12397
subst 12360 12361 12353 12376 12398
spec 8783 289 12342
subst 12352 12356 12353 12399 12400
subst 12352 12353 12165 12354 12401
* 289 193
* 8780 6
= 12404 8781
refl 12403
law 12406
subst 12405 193 289 11227 12407
* 1 6
= 11979 12409
refl 11976
law 12411
subst 12410 193 289 11227 12412
subst 12349 12403 12350 12408 12413
subst 12349 12350 12165 12402 12414
refl 12346
law 12416
subst 12348 11976 12165 12415 12417
* 1 11979
= 11980 12419
refl 11977
law 12421
subst 12420 193 289 11227 12422
subst 12162 12346 12166 12418 12423
subst 12162 12166 11974 12345 12424
refl 11978
law 12426
subst 12161 11977 11974 12425 12427
subst 11983 12143 11984 12160 12428
subst 11983 11984 11975 12142 12429
subst 11982 11978 11975 12430 12427
+ 51 289
+ 51 12163
* 12432 12433
+ 51 8780
+ 51 12167
* 12435 12436
= 12437 1
+ 1 12172
+ 51 12439
+ 12433 12440
+ 5 12174
+ 51 12442
+ 12436 12443
= 12444 1
+ 12163 12440
+ 51 12446
+ 12167 12443
+ 51 12448
= 12449 289
= 12448 1
+ 11959 12440
+ 1 12452
+ 397 12443
+ 5 12454
= 12455 8
= 12454 1
+ 11959 12439
+ 51 12458
+ 397 12442
+ 51 12460
= 12461 289
= 12460 1
spec 12196 12172 12197
subst 12463 12190 11972 12201 12464
refl 12459
law 12466
subst 12462 12458 11972 12465 12467
spec 12032 12439 12039
subst 12457 12459 12000 12468 12469
refl 12453
law 12471
subst 12456 12452 12000 12470 12472
spec 12203 12440 12204
subst 12451 12453 12001 12473 12474
subst 12451 12001 11974 12002 12475
refl 12447
law 12477
subst 12450 12446 11974 12476 12478
+ 12436 1
+ 51 12202
= 12480 12481
spec 10615 12163 10616
spec 12482 12440 12483
subst 12445 12447 11975 12479 12484
* 51 12433
* 289 12433
+ 12486 12487
* 51 12436
* 8780 12436
+ 12489 12490
= 12491 1
+ 12433 12487
+ 12436 12490
= 12494 12480
= 12490 1
+ 1 11968
+ 12433 12497
+ 5 11985
+ 12436 12499
= 12500 1
+ 12163 12497
+ 51 12502
+ 12167 12499
+ 51 12504
= 12505 289
= 12504 1
+ 11959 12497
+ 1 12508
+ 397 12499
+ 5 12510
= 12511 8
spec 12196 11968 12197
refl 12509
law 12514
subst 12512 12508 12172 12513 12515
spec 12203 12497 12204
subst 12507 12509 12439 12516 12517
refl 12503
law 12519
subst 12506 12502 12439 12518 12520
spec 12482 12497 12483
subst 12501 12503 12440 12521 12522
* 1 12433
+ 12486 12524
* 5 12436
+ 12489 12526
= 12527 1
+ 12433 12524
+ 12436 12526
= 12530 12480
= 12526 1
+ 52 12245
+ 8616 12247
= 12534 1
+ 1 12245
+ 5 12247
= 12537 8
refl 12536
law 12539
subst 12538 12245 11968 12254 12540
+ 1 12247
= 12534 12542
refl 12533
law 12544
subst 12543 52 1 8677 12545
subst 12535 12536 12497 12541 12546
spec 8684 12163 8685
subst 12532 12533 12497 12547 12548
refl 12529
law 12550
subst 12531 12524 12497 12549 12551
+ 1 12526
= 12527 12553
= 12489 1
+ 10740 12286
+ 10740 12288
= 12557 1
+ 51 12286
+ 51 12288
= 12560 289
refl 12559
law 12562
subst 12561 12286 12163 12315 12563
= 12557 12319
refl 12556
law 12566
subst 12565 10740 51 10755 12567
subst 12558 12559 12433 12564 12568
spec 10762 12163 10763
subst 12555 12556 12433 12569 12570
refl 12525
law 12572
subst 12554 12486 12433 12571 12573
subst 12528 12529 12498 12552 12574
spec 8783 12433 12342
subst 12496 12525 12498 12575 12576
subst 12496 12498 12440 12523 12577
refl 12493
law 12579
subst 12495 12487 12440 12578 12580
+ 1 12490
= 12491 12582
refl 12488
law 12584
subst 12583 12486 12433 12571 12585
subst 12492 12493 12441 12581 12586
* 12435 1
+ 55 8781
= 12588 12589
spec 8784 289 8785
spec 12590 12433 12591
subst 12438 12488 12441 12587 12592
subst 12438 12441 11975 12485 12593
* 193 1
s 12595
* 12432 12596
* 12435 11965
= 12598 12588
= 11965 1
+ 12163 51
+ 12167 51
= 12602 1
+ 51 11959
+ 1 12604
spec 10071 11959 10073
+ 11959 51
+ 1 12607
+ 397 51
+ 5 12609
= 12610 8
= 12030 12367
spec 15 11959 1226
spec 12612 51 12613
refl 12608
law 12615
subst 12611 12607 12604 12614 12616
spec 12203 51 12204
subst 12603 12608 12605 12617 12618
subst 12603 12605 12433 12606 12619
s 12163
= 1 12602
+ 12163 0
s 12623
+ 12167 0
s 12625
= 12626 193
add0 12163
law 12628
refl 12624
law 12630
subst 12627 12623 12163 12629 12631
addS 12163 0
law 12633
subst 12603 12624 12621 12632 12634
refl 12601
law 12636
subst 12622 12601 12621 12635 12637
= 11965 193
= 11964 1
* 289 1
* 8780 5
= 12642 1
+ 55 11959
+ 218 397
= 12645 12367
refl 12644
law 12647
subst 12646 55 1 9166 12648
spec 8783 1 12342
subst 12643 12644 12163 12649 12650
= 11964 64
refl 12595
law 12653
subst 12652 193 289 11227 12654
subst 12640 12641 12163 12651 12655
refl 12596
law 12657
subst 12639 12595 12163 12656 12658
subst 12600 12621 12601 12638 12659
subst 12600 12601 12433 12620 12660
refl 12597
law 12662
subst 12599 12596 12433 12661 12663
* 1 11965
= 11966 12665
s 193
= 5505 1
+ 289 51
+ 8780 51
= 12670 1
+ 51 11208
+ 51 11179
= 12673 289
refl 12672
law 12675
subst 12674 11208 289 11210 12676
spec 10614 51 11204
subst 12671 12672 12432 12677 12678
s 289
= 1 12670
+ 289 0
s 12682
+ 8780 0
s 12684
= 12685 193
add0 289
law 12687
refl 12683
law 12689
subst 12686 12682 289 12688 12690
addS 289 0
law 12692
subst 12671 12683 12680 12691 12693
refl 12669
law 12695
subst 12681 12669 12680 12694 12696
= 5505 193
refl 12667
law 12699
subst 12698 193 289 11227 12700
subst 12668 12680 12669 12697 12701
subst 12668 12669 12432 12679 12702
* 12667 12596
refl 12704
law 12705
subst 12666 12667 12432 12703 12706
subst 11967 12597 12434 12664 12707
subst 11967 12434 11975 12594 12708
subst 11967 11975 11978 12431 12709
subst 11962 193 5 11963 12710
mp 11955 11956 12711
intro 12712
mp 11952 1226 12713
intro 12714
gen 12715
mp 196 11945 12716
intro 12717
dne 12718
intro 12719
gen 12720
mp 405 11943 12721
intro 12722
spec 198 1 1226
mp 302 2449 1226
mp 2445 12725 2462
intro 12726
mp 192 12724 12727
intro 12728
gen 12729
mp 396 12723 12730
intro 12731
imp 383 89
all 12733
= 7196 17
imp 12735 89
all 12736
imp 12737 89
imp 12738 89
imp 673 12739
imp 12740 89
imp 12741 89
all 12742
imp 12743 89
* 193 5
spec 373 12745 1226
spec 12744 17 12746
imp 681 89
all 12748
imp 12749 89
spec 12748 1 1226
imp 7203 681
* 438 1
+ 12753 5
= 12754 569
imp 12755 89
all 12756
imp 12757 89
imp 12758 89
imp 4973 12759
imp 12760 89
imp 12761 4982
all 12762
= 376 576
imp 12764 89
all 12765
imp 12766 89
imp 12767 89
imp 242 12768
imp 12769 89
= 576 244
imp 12771 89
all 12772
imp 12773 89
imp 12774 89
imp 242 12775
imp 12776 89
imp 12770 12777
all 12778
all 12779
spec 387 112 1226
spec 12780 17 12781
spec 12763 5 12782
spec 12752 1 12783
mp 383 12784 1226
mp 251 12751 12785
intro 12786
mp 12750 1226 12787
intro 12788
gen 12789
mp 12734 12747 12790
intro 12791
dne 12792
gen 12793
gen 12794
gen 12795
mp 394 12732 12796
intro 12797
mp 382 1226 7342
intro 12799
dne 12800
mp 242 1226 12801
mp 380 1226 1226
intro 12803
intro 12804
mp 382 1226 12805
intro 12806
dne 12807
spec 521 1 1226
= 252 1
= 1 7355
subst 12811 376 127 1226 7363
subst 12810 376 244 7364 12812
mp 245 12809 12813
intro 12814
mp 523 1226 12815
intro 12816
gen 12817
mp 379 12808 12818
intro 12819
dne 12820
mp 248 12802 12821
intro 12822
intro 12823
gen 12824
gen 12825
gen 12826
gen 12827
mp 388 12798 12828
intro 12829
= 362 168
imp 12831 89
all 12832
imp 12833 89
imp 12834 89
imp 360 12835
imp 12836 89
imp 12837 89
all 12838
imp 12839 89
imp 372 12840
all 12841
= 7 168
imp 12843 89
all 12844
imp 12845 89
+ 11946 5
= 12847 0
imp 12848 89
all 12849
imp 12850 89
imp 12851 89
imp 12846 12852
imp 12853 89
imp 12854 89
all 12855
imp 12856 89
ind 372
+ 58 0
= 12859 0
imp 12860 89
all 12861
imp 12862 89
imp 12863 89
imp 293 12864
imp 12865 89
spec 12855 0 1226
mp 293 1226 11145
* 193 0
+ 12869 0
= 12870 0
spec 12861 0 1226
* 6 0
+ 12873 0
= 12874 1
mul0 193
law 12876
add0 12869
law 12878
subst 12875 12869 0 12877 12879
mp 12871 12872 12880
intro 12881
mp 12863 12868 12882
intro 12883
mp 12866 12867 12884
intro 12885
mp 12857 12858 12886
+ 628 5
= 12888 356
imp 12889 89
all 12890
imp 12891 89
imp 12892 89
imp 10238 12893
imp 12894 89
imp 12895 89
all 12896
imp 12897 89
mp 366 1226 1226
intro 12899
intro 12900
mp 368 1226 12901
intro 12902
dne 12903
+ 7401 5
= 12905 618
imp 12906 89
all 12907
imp 12908 89
imp 12909 89
imp 10325 12910
imp 12911 89
imp 12912 89
all 12913
imp 12914 89
= 6 356
imp 12916 89
= 5197 618
imp 12918 89
all 12919
imp 12920 89
+ 628 168
= 12922 356
imp 12923 89
all 12924
imp 12925 89
imp 12926 89
imp 12921 12927
imp 12928 89
spec 12913 6 1226
imp 11178 89
= 5202 5
imp 12932 89
all 12933
imp 12934 89
imp 12931 12935
imp 1805 12936
spec 210 6 1226
spec 12937 356 12938
mp 6534 12939 1226
mp 12917 12940 1226
mp 12921 1226 12941
+ 361 6
= 12943 168
spec 12924 1 1226
+ 625 168
= 12946 1
s 362
s 7385
= 12949 193
refl 12948
law 12951
subst 12950 362 17 1226 12952
addS 361 5
law 12954
subst 12947 12948 168 12953 12955
mp 12944 12945 12956
intro 12957
mp 12926 12942 12958
intro 12959
mp 12929 12930 12960
intro 12961
mp 12915 1226 12962
intro 12963
+ 628 0
= 12965 356
imp 12966 89
all 12967
imp 12968 89
imp 12969 89
imp 8137 12970
imp 12971 89
spec 12913 0 1226
spec 293 112 1226
mp 8137 1226 12974
* 356 193
+ 12976 0
= 12977 168
spec 12967 193 1226
+ 7824 0
= 12980 1
+ 361 356
= 7669 1
+ 64 1
+ 64 168
= 12984 12985
= 1 618
= 1 168
refl 6
law 12989
subst 12988 6 356 1226 12990
refl 356
law 12992
subst 12987 356 6 12991 12993
+ 58 6
refl 12995
law 12996
subst 12986 6 356 12994 12997
subst 12983 12943 168 12956 12998
mulS 356 1
law 13000
add0 12976
law 13002
subst 12981 12976 12982 13001 13003
subst 12981 12982 168 12999 13004
mp 12978 12979 13005
intro 13006
mp 12969 12975 13007
intro 13008
mp 12972 12973 13009
intro 13010
mp 12915 1226 13011
intro 13012
mp 12917 12964 13013
intro 13014
dne 13015
mp 12915 1226 13016
intro 13017
gen 13018
mp 365 12904 13019
intro 13020
dne 13021
intro 13022
mp 368 1226 7559
intro 13024
dne 13025
mp 360 13023 13026
mp 12898 1226 13027
intro 13028
gen 13029
mp 371 1226 13030
intro 13031
dne 13032
intro 13033
gen 13034
mp 12842 12887 13035
gen 13036
mp 374 12830 13037
intro 13038
= 8 356
imp 13040 89
all 13041
imp 13042 89
imp 13043 341
imp 302 13044
all 13045
imp 13046 345
imp 13047 89
imp 13048 89
imp 302 13049
imp 13050 89
imp 13051 89
all 13052
imp 13053 89
imp 353 13054
all 13055
= 8 0
imp 13057 89
all 13058
imp 13059 89
imp 13060 341
imp 302 13061
all 13062
imp 13063 200
imp 13064 89
imp 13065 89
imp 302 13066
imp 13067 89
imp 13068 89
all 13069
imp 13070 89
ind 353
= 59 168
imp 13073 89
all 13074
imp 13075 89
imp 13060 13076
imp 302 13077
all 13078
imp 102 89
imp 13079 13080
imp 13081 89
imp 13082 89
imp 293 13083
imp 13084 89
spec 13069 193 1226
= 289 0
imp 13087 89
all 13088
imp 13089 89
spec 181 0 1226
spec 1765 1 1766
spec 1764 0 13092
mp 302 13093 1226
mp 13060 13094 1226
mp 13090 13091 13095
intro 13096
dne 13097
intro 13098
intro 13099
gen 13100
mp 13079 1226 13101
mp 102 13102 7178
intro 13103
mp 13082 12868 13104
intro 13105
mp 13085 13086 13106
intro 13107
mp 13071 13072 13108
= 8 618
imp 13110 89
all 13111
imp 13112 89
imp 13113 341
imp 302 13114
all 13115
imp 692 89
imp 13116 13117
imp 13118 89
imp 13119 89
imp 302 13120
imp 13121 89
imp 13122 89
all 13123
imp 13124 89
* 5 168
= 289 13126
imp 13127 89
all 13128
imp 13129 89
* 17 356
= 59 13131
imp 13132 89
all 13133
imp 13134 89
imp 13043 13135
imp 302 13136
all 13137
= 113 13126
imp 13139 89
all 13140
imp 13141 89
imp 13142 89
imp 13138 13143
imp 13144 89
imp 13145 89
imp 13130 13146
imp 13147 89
spec 13123 12409 1226
= 289 168
imp 13150 89
all 13151
imp 13152 89
spec 308 6 2612
mp 302 13154 1226
spec 293 5 1226
mp 13153 13155 13156
mp 13130 1226 13157
imp 12988 89
= 70 112
imp 13160 89
all 13161
imp 13162 89
= 70 148
imp 13164 89
all 13165
imp 13166 89
imp 13163 13167
spec 322 1 1226
spec 321 5 13169
spec 13168 168 13170
imp 421 473
imp 302 13172
spec 13173 1 1226
mp 302 13174 1226
spec 324 17 10448
spec 209 168 7917
mp 13043 13177 1226
mp 13159 13178 1226
mp 360 13176 13179
mp 337 13175 13180
mp 341 13171 13181
mp 13135 1226 13182
intro 13183
= 64 13126
spec 13133 5 1226
= 4839 13131
subst 2459 1 168 1226 2461
* 1 356
= 361 13189
spec 66 168 1226
spec 13190 5 13191
subst 13187 168 1 13188 13192
mp 13185 13186 13193
intro 13194
mp 13135 1226 13195
intro 13196
mp 13159 13184 13197
intro 13198
dne 13199
intro 13200
intro 13201
gen 13202
mp 13138 1226 13203
= 8 13126
imp 13205 89
all 13206
imp 13207 89
spec 1934 12409 1947
mp 121 13209 1226
spec 332 1 1226
spec 331 6 13211
mp 13153 13212 13156
mp 13208 13210 13213
mp 13142 13204 13214
intro 13215
mp 13145 13158 13216
intro 13217
mp 13148 13149 13218
intro 13219
intro 13220
mp 121 1226 1226
intro 13222
intro 13223
mp 346 1226 13224
intro 13225
dne 13226
mp 121 13221 13227
intro 13228
mp 344 1226 1226
intro 13230
intro 13231
mp 346 1226 13232
intro 13233
dne 13234
mp 344 13229 13235
intro 13236
mp 347 1226 1226
intro 13238
intro 13239
mp 349 1226 13240
intro 13241
dne 13242
mp 347 13237 13243
intro 13244
mp 349 1226 6491
intro 13246
dne 13247
mp 302 13245 13248
intro 13249
mp 350 13250 1226
mp 13125 1226 13251
intro 13252
gen 13253
mp 352 1226 13254
intro 13255
dne 13256
intro 13257
gen 13258
mp 13056 13109 13259
gen 13260
mp 355 13039 13261
intro 13262
+ 8619 1
= 13264 69
imp 13265 89
all 13266
imp 13267 89
= 25 8619
imp 13269 89
all 13270
imp 13271 89
= 113 9440
imp 13273 89
all 13274
imp 13275 89
+ 9440 1
= 13277 5
imp 13278 89
all 13279
imp 13280 89
imp 13281 121
imp 13276 13282
spec 8079 8616 8080
spec 13283 59 13284
= 5 8616
spec 7924 8616 7925
= 1 8619
refl 8616
law 13289
subst 13288 8616 5 3199 13290
mp 13286 13287 13291
mp 13272 13285 13292
= 13277 148
imp 13294 89
all 13295
imp 13296 89
imp 302 13297
imp 10260 13298
= 147 2716
imp 13300 89
all 13301
imp 13302 89
imp 108 13303
imp 8129 13304
all 13305
* 252 17
+ 13307 1
= 13308 148
imp 13309 89
all 13310
imp 13311 89
imp 108 13312
imp 1976 13313
all 13314
all 13315
spec 157 5 1226
spec 13316 5 13317
spec 13306 51 13318
spec 13299 1 13319
mp 6526 13320 6528
mp 302 13321 1226
mp 13268 13293 13322
intro 13323
gen 13324
gen 13325
mp 333 13263 13326
intro 13327
+ 3486 1
= 13329 11179
imp 13330 89
all 13331
imp 13332 89
= 3541 18
imp 13334 89
all 13335
imp 13336 89
imp 13337 1932
all 13338
spec 166 5 1226
spec 13339 1 13340
spec 164 51 13341
= 169 11179
imp 13343 89
all 13344
imp 13345 89
= 13329 168
imp 13347 89
all 13348
imp 13349 89
+ 3491 1
= 13351 356
imp 13352 89
all 13353
imp 13354 89
= 13351 5
imp 13356 89
all 13357
imp 13358 89
imp 1805 13359
imp 13355 13360
+ 3528 1
= 13362 17
imp 13363 89
all 13364
imp 13365 89
= 13362 5
imp 13367 89
all 13368
imp 13369 89
imp 108 13370
imp 13366 13371
all 13372
spec 125 11179 1226
spec 13373 6 13374
spec 13361 11208 13375
= 11179 6
imp 11182 13359
spec 110 11179 1226
spec 13378 6 13379
subst 12988 6 8780 11197 12990
subst 11182 8780 6 13381 11180
mp 13377 13380 13382
mp 13350 13376 13383
= 7 11179
imp 13385 89
all 13386
imp 13387 89
= 722 168
imp 13389 89
all 13390
imp 13391 89
imp 186 1805
imp 13392 13393
spec 4357 193 4358
spec 13394 11208 13395
mp 173 13396 1226
= 193 11208
imp 11207 186
spec 110 193 1226
spec 13399 11208 13400
subst 11211 11208 289 11210 11225
subst 11207 289 11208 13402 11227
mp 13398 13401 13403
mp 13388 13397 13404
mp 13346 13384 13405
mp 13333 13342 13406
intro 13407
gen 13408
gen 13409
mp 326 13328 13410
intro 13411
= 2641 406
imp 13413 89
all 13414
imp 13415 89
* 112 64
= 13417 69
spec 13414 64 1226
* 127 9259
= 13420 1
* 311 5
* 2716 17
= 13423 4839
refl 13422
law 13425
subst 13424 311 17 1226 13426
= 1 13423
spec 3402 5 3409
subst 13428 13422 13417 13429 13426
subst 13421 13422 69 13427 13430
mp 13418 13419 13431
intro 13432
mp 13416 1226 13433
intro 13434
gen 13435
mp 314 1226 13436
intro 13437
dne 13438
intro 13439
gen 13440
gen 13441
gen 13442
mp 323 13412 13443
intro 13444
+ 10740 1
= 13446 69
imp 13447 89
all 13448
imp 13449 89
= 289 10740
imp 13451 89
all 13452
imp 13453 89
= 13446 5
imp 13455 89
all 13456
imp 13457 89
imp 13458 302
imp 13454 13459
spec 1765 10740 1766
spec 13460 59 13461
= 51 10740
= 51 1
imp 13464 302
spec 110 51 1226
spec 13465 10740 13466
= 1 10740
refl 10740
law 13469
subst 13468 10740 51 10755 13470
mp 13463 13467 13471
mp 13454 13462 13472
= 13446 148
imp 13474 89
all 13475
imp 13476 89
imp 302 13477
imp 550 13478
= 8148 2716
imp 13480 89
all 13481
imp 13482 89
imp 108 13483
imp 417 13484
all 13485
spec 8163 5 8164
spec 13486 51 13487
spec 13479 1 13488
mp 298 13489 1226
mp 302 13490 1226
mp 13450 13473 13491
intro 13492
intro 13493
gen 13494
gen 13495
mp 310 13445 13496
intro 13497
imp 97 293
spec 175 0 1226
spec 13499 1 13500
mp 97 13501 4778
gen 13502
mp 294 13498 13503
intro 13504
= 51 225
imp 13506 89
all 13507
imp 13508 89
imp 13509 89
imp 223 13510
imp 13511 89
= 51 244
imp 13513 89
all 13514
imp 13515 89
imp 13516 89
imp 242 13517
imp 13518 89
s 3385
+ 13520 1
= 13521 258
imp 13522 89
all 13523
imp 13524 89
+ 263 3385
= 51 13526
imp 13527 89
all 13528
imp 13529 89
imp 13530 89
imp 13525 13531
imp 13532 89
imp 13519 13533
imp 236 13534
all 13535
all 13536
imp 13512 89
imp 13537 13538
imp 13539 89
imp 13540 89
imp 13512 13541
imp 13542 89
imp 13543 89
all 13544
imp 13545 89
spec 285 51 1226
s 10740
= 217 13548
imp 13549 89
all 13550
imp 13551 89
* 1 13548
+ 13553 51
= 51 13554
imp 13555 89
all 13556
imp 13557 89
imp 13558 89
imp 13552 13559
imp 13560 89
* 168 51
s 13562
= 7 13563
imp 13564 89
all 13565
imp 13566 89
* 1 13563
+ 13568 5
= 51 13569
imp 13570 89
all 13571
imp 13572 89
imp 13573 89
imp 13567 13574
imp 13575 89
s 9235
+ 13577 1
* 256 51
s 13579
= 13578 13580
imp 13581 89
all 13582
imp 13583 89
* 1 13580
+ 13585 9235
= 51 13586
imp 13587 89
all 13588
imp 13589 89
imp 13590 89
imp 13584 13591
imp 13592 89
imp 13576 13593
imp 236 13594
all 13595
all 13596
imp 13561 89
imp 13597 13598
imp 13599 89
imp 13600 89
imp 13561 13601
imp 13602 89
spec 13544 51 1226
+ 216 0
= 13605 13548
spec 13550 0 1226
= 13605 1
+ 51 51
= 1 13548
= 13548 1
= 1 13609
= 13609 1
+ 51 0
s 13614
= 13615 193
add0 51
law 13617
refl 13615
law 13619
subst 13616 13614 51 13618 13620
addS 51 0
law 13622
subst 13613 13615 216 13621 13623
refl 13609
law 13625
subst 13612 13609 216 13624 13626
= 13548 193
refl 13548
law 13629
subst 13628 10740 51 10755 13630
subst 13611 216 13609 13627 13631
subst 13610 13548 13609 13632 13630
+ 13609 0
add0 13609
law 13635
= 13605 11213
refl 13605
law 13638
subst 13637 216 13609 13627 13639
subst 13608 13634 13609 13636 13640
subst 13608 13609 13548 13633 13641
mp 13606 13607 13642
intro 13643
mp 13552 1226 13644
* 0 13548
+ 13646 51
= 51 13647
spec 13556 0 1226
= 1 13647
= 13647 1
+ 0 51
spec 3 51 1226
= 13647 11208
= 13646 1
* 0 13609
spec 49 13609 1226
= 13646 48
refl 13646
law 13659
subst 13658 13548 13609 13632 13660
subst 13655 13656 0 13657 13661
refl 13647
law 13663
subst 13654 13646 0 13662 13664
subst 13651 13652 51 13653 13665
subst 13650 13647 51 13666 13664
mp 13648 13649 13667
intro 13668
mp 13558 13645 13669
intro 13670
mp 13561 1226 13671
mp 13597 1226 6589
mp 13561 13673 13671
intro 13674
mp 13600 13672 13675
intro 13676
mp 13603 13604 13677
intro 13678
mp 13546 13547 13679
intro 13680
gen 13681
mp 288 13505 13682
intro 13683
spec 4357 1 4358
spec 10215 5 13685
spec 5486 1 5487
mp 108 13687 1226
mp 187 13688 1226
mp 186 13686 13689
mp 204 13690 1226
mp 6571 6572 13691
intro 13692
dne 13693
intro 13694
intro 13695
gen 13696
gen 13697
mp 215 13684 13698
intro 13699
mp 192 12724 1226
= 619 112
imp 13702 89
all 13703
imp 13704 89
spec 13703 1 1226
+ 618 5
= 13707 1
= 1 133
refl 135
law 13710
subst 13709 135 17 1226 13711
subst 2302 17 135 13712 2311
= 13707 128
+ 51 3487
+ 112 193
+ 127 6
= 1 13717
= 13717 1
+ 127 8780
= 13720 1
+ 51 3540
= 13722 289
spec 9010 1 9011
refl 3519
law 13725
subst 13723 113 3487 13724 13726
+ 127 289
+ 51 128
= 13728 13729
spec 9022 51 9023
spec 13730 1 13731
subst 13721 3519 13715 13727 13732
= 13717 128
refl 13716
law 13735
subst 13734 193 289 11227 13736
subst 13719 3518 13715 13733 13737
subst 13718 13716 13715 13738 13736
+ 3460 1
+ 3516 5
= 13741 1
+ 3516 1
= 13743 13729
spec 10615 112 10616
spec 13744 1 13745
subst 13742 3519 13715 13727 13746
= 13707 13
refl 722
law 13749
subst 13748 356 3460 9614 13750
subst 13708 13740 13715 13747 13751
subst 13708 13715 13716 13739 13752
subst 13714 193 5 11963 13753
subst 13708 135 17 13713 13754
mp 10210 13706 13755
intro 13756
mp 13705 1226 13757
intro 13758
gen 13759
mp 196 13701 13760
intro 13761
dne 13762
mp 10213 1226 13763
intro 13764
= 112 113
subst 13766 0 1 2462 3238
subst 4639 25 5 1226 13767
mp 37 1226 13768
intro 13769
dne 13770
mp 10213 1226 13771
intro 13772
mp 192 13765 13773
intro 13774
dne 13775
mp 10213 1226 13776
intro 13777
gen 13778
mp 107 1226 13779
intro 13780
dne 13781
intro 13782
intro 13783
gen 13784
gen 13785
mp 211 13700 13786
intro 13787
= 8 168
imp 13789 89
all 13790
imp 13791 89
imp 1216 13792
all 13793
imp 206 13794
all 13795
imp 97 89
imp 13797 13060
all 13798
ind 206
mp 97 1226 4778
intro 13801
dne 13802
intro 13803
gen 13804
mp 13799 13800 13805
= 25 356
imp 13807 89
all 13808
imp 13809 89
spec 175 1 1226
spec 174 17 13811
imp 13117 421
spec 13813 1 1226
= 619 6
imp 13815 89
all 13816
imp 13817 89
imp 692 13818
spec 175 17 1226
spec 13819 1 13820
mp 121 13821 1226
subst 1223 193 5 11963 13822
mp 10213 1226 13823
intro 13824
mp 345 13814 13825
mp 337 13812 13826
subst 13113 193 5 11963 13827
mp 13810 1226 13828
intro 13829
gen 13830
mp 196 13701 13831
intro 13832
dne 13833
mp 13792 1226 13834
intro 13835
spec 97 6 1226
subst 13043 0 1 2462 13837
mp 13792 1226 13838
intro 13839
mp 192 13836 13840
intro 13841
dne 13842
intro 13843
gen 13844
intro 13845
gen 13846
mp 13796 13806 13847
mp 207 13788 13848
intro 13849
= 193 0
imp 13851 89
= 6 193
imp 13853 89
all 13854
imp 13855 89
imp 13852 13856
imp 198 13857
all 13858
= 0 0
imp 13860 89
= 0 193
imp 13862 89
all 13863
imp 13864 89
imp 13861 13865
ind 198
mp 13860 1226 4781
intro 13868
dne 13869
intro 13870
mp 13866 13867 13871
= 193 193
spec 13854 1 1226
refl 193
law 13875
mp 13873 13874 13876
intro 13877
intro 13878
intro 13879
gen 13880
mp 13859 13872 13881
mp 199 13850 13882
intro 13883
mp 186 13686 1226
spec 110 1 1226
spec 109 5 13886
subst 2602 5 1 1226 2610
mp 2459 13887 13888
mp 204 13885 13889
mp 6571 6572 13890
intro 13891
intro 13892
gen 13893
gen 13894
mp 190 13884 13895
intro 13896
nz 1
law 13898
+ 5 193
= 13900 11183
+ 1 6
= 13902 11213
= 6 0
imp 13903 13904
+ 1 168
= 13906 13
= 168 5
imp 13907 13908
all 13909
spec 46 193 1226
spec 13910 0 13911
spec 13905 5 13912
+ 17 6
= 13914 1
= 1 3231
refl 11183
law 13917
subst 13916 11183 5 11187 13918
subst 11163 5 11183 13919 1226
+ 17 8780
= 13921 1
+ 17 289
= 13923 11172
spec 8864 51 8865
spec 13924 1 13925
subst 13922 10070 11160 11170 13926
= 13914 25
refl 13900
law 13929
subst 13928 193 289 11227 13930
subst 13915 10069 11160 13927 13931
subst 13915 11160 7 11202 13932
subst 13915 7 11183 13920 13933
mp 13901 13913 13934
mp 13851 13899 13935
mp 89 1226 13936
intro 13937
gen 13938
mp 179 1226 13939
intro 13940
dne 13941
intro 13942
gen 13943
mp 182 13897 13944
intro 13945
spec 13390 1 1226
+ 356 5
= 13948 193
= 1 135
refl 25
law 13951
subst 13950 25 5 1226 13952
subst 2602 5 25 13953 2610
= 13948 1
+ 51 42
s 25
s 135
= 1 13958
= 13958 1
+ 42 51
+ 5 112
+ 13962 51
= 13963 1
+ 1 3458
spec 10071 17 10073
+ 1 3486
+ 5 3491
= 13968 8
refl 13967
law 13970
subst 13969 3486 3458 3490 13971
+ 13962 1
= 13973 8862
spec 22 17 8565
spec 13974 51 13975
subst 13964 13967 13965 13972 13976
subst 13964 13965 13956 13966 13977
s 42
= 1 13963
+ 42 0
s 13981
+ 13962 0
s 13983
= 13984 193
add0 42
law 13986
refl 13982
law 13988
subst 13985 13981 42 13987 13989
addS 42 0
law 13991
subst 13964 13982 13979 13990 13992
refl 13961
law 13994
subst 13980 13961 13979 13993 13995
= 13958 193
spec 3488 1 3489
refl 13957
law 13999
subst 13997 25 42 13998 14000
subst 13960 13979 13961 13996 14001
subst 13960 13961 13956 13978 14002
subst 13959 13957 13956 14003 14000
+ 3460 5
= 14005 1
+ 51 135
= 14007 289
refl 11172
law 14009
subst 14008 25 42 13998 14010
= 13740 3519
spec 10615 17 10616
spec 14012 1 14013
subst 14006 11172 13956 14011 14014
= 13948 13
refl 169
law 14017
subst 14016 168 3458 3506 14018
subst 13955 11171 13956 14015 14019
subst 13955 13956 13957 14004 14020
subst 13949 25 5 13954 14021
mp 170 13947 14022
intro 14023
mp 13392 1226 14024
intro 14025
gen 14026
mp 107 1226 14027
intro 14028
dne 14029
intro 14030
gen 14031
gen 14032
mp 176 13946 14033
intro 14034
spec 130 1 1226
+ 113 5
= 14037 18
= 3541 113
= 3540 112
imp 14039 14040
= 6042 8
= 6041 5
imp 14042 14043
all 14044
spec 40 113 1226
spec 14045 17 14046
spec 14041 5 14047
+ 3540 17
= 14049 1
+ 1 13962
+ 133 5
= 1 14052
= 14052 1
+ 3453 5
= 14055 1
+ 5 3487
spec 32 112 8880
+ 17 3540
= 14059 25
refl 8862
law 14061
subst 14060 113 3487 13724 14062
+ 3453 1
+ 17 128
= 14064 14065
spec 8522 112 8523
spec 14066 1 14067
subst 14056 8862 14057 14063 14068
subst 14056 14057 14051 14058 14069
= 14052 13
spec 9010 5 9011
refl 159
law 14073
subst 14071 135 13962 14072 14074
subst 14054 13973 14051 14070 14075
subst 14053 159 14051 14076 14074
+ 3487 5
+ 5 127
+ 14079 17
= 14080 1
+ 1 135
+ 5 133
= 14083 8
refl 14082
law 14085
subst 14084 135 13962 14072 14086
+ 14079 1
= 14088 3522
spec 22 112 8565
spec 14089 5 14090
subst 14081 14082 14051 14087 14091
= 14049 42
refl 14037
law 14094
subst 14093 113 3487 13724 14095
subst 14050 14078 14051 14092 14096
subst 14050 14051 159 14077 14097
subst 14050 159 18 1226 14098
mp 14038 14048 14099
mp 114 14036 14100
intro 14101
mp 132 1226 14102
intro 14103
gen 14104
mp 162 1226 14105
intro 14106
dne 14107
intro 14108
gen 14109
gen 14110
gen 14111
mp 167 14035 14112
intro 14113
+ 1103 1
= 14115 146
imp 14116 89
all 14117
imp 14118 89
+ 3303 1
= 14120 1103
imp 14121 89
all 14122
imp 14123 89
+ 9235 2641
+ 1103 14125
= 14126 146
spec 14122 14125 1226
+ 5008 64
+ 3303 14129
= 14130 1023
= 1 8409
refl 532
law 14133
subst 14132 532 127 1226 14134
subst 2277 127 532 14135 2279
* 8409 5
+ 5008 14137
+ 3303 14138
* 8409 1
= 14139 14140
= 1 3540
refl 113
law 14143
subst 14142 113 17 1226 14144
subst 2302 17 113 14145 2311
= 14139 1
+ 9235 854
+ 2588 14148
+ 64 14149
* 532 113
* 8409 3540
= 1 14152
= 14152 1
+ 5 252
* 14155 3487
+ 17 569
* 14157 14079
= 14158 1
+ 64 9235
+ 2588 854
+ 14160 14161
+ 9259 5008
+ 902 4916
+ 14163 14164
= 14165 1
+ 9235 14161
+ 64 14167
+ 5008 14164
+ 9259 14169
= 14170 9277
+ 5008 8492
+ 902 10600
= 14172 14173
spec 11634 2588 11635
spec 14174 854 14175
refl 14168
law 14177
subst 14171 14167 14149 14176 14178
+ 14163 1
+ 9259 10600
= 14180 14181
spec 9387 9235 9388
spec 14182 14161 14183
subst 14166 14168 14150 14179 14184
* 5 3487
* 252 3487
+ 14186 14187
* 17 14079
* 569 14079
+ 14189 14190
= 14191 1
+ 14160 14187
+ 14163 14190
= 14194 14180
= 14190 1
+ 2646 1103
+ 9087 3303
= 14198 1
+ 2588 1103
+ 902 3303
= 14201 8492
spec 9094 112 9095
refl 14200
law 14204
subst 14202 1103 854 14203 14205
+ 1 3303
= 14198 14207
refl 14197
law 14209
subst 14208 2646 2588 9096 14210
subst 14199 14200 14161 14206 14211
* 569 8
+ 9087 9093
= 14213 14214
* 576 8
* 576 5
+ 14217 11778
= 14216 14218
all 14219
spec 74 252 1226
spec 14220 1 14221
spec 14215 112 14222
subst 14196 14197 14161 14212 14223
refl 14193
law 14225
subst 14195 14187 14161 14224 14226
+ 1 14190
= 14191 14228
= 14189 1
+ 59 9235
+ 69 5008
= 14232 11471
refl 14231
law 14234
subst 14233 59 64 10660 14235
spec 8633 1 8634
spec 72 112 14237
subst 14230 14231 14160 14236 14238
refl 14188
law 14240
subst 14229 14186 14160 14239 14241
subst 14192 14193 14162 14227 14242
* 14157 1
+ 70 9093
= 14244 14245
* 135 1
+ 311 59
= 14247 14248
all 14249
spec 80 5 1226
spec 14250 252 14251
spec 14246 3487 14252
subst 14159 14188 14162 14243 14253
subst 14159 14162 14150 14185 14254
* 14155 113
* 14157 3540
= 14257 14244
refl 14256
law 14259
subst 14258 113 3487 13724 14260
* 1 3540
= 14152 14262
spec 8725 5 8726
refl 14151
law 14265
subst 14263 532 14155 14264 14266
subst 14154 14256 14156 14261 14267
subst 14154 14156 14150 14255 14268
subst 14153 14151 14150 14269 14266
+ 2588 9235
+ 64 14271
+ 854 14272
+ 902 5008
+ 9259 14274
+ 4916 14275
= 14276 1
+ 854 14271
+ 64 14278
+ 4916 14274
+ 9259 14280
= 14281 9277
= 14280 1
+ 854 9235
+ 2588 14284
+ 4916 5008
+ 902 14286
= 14287 8492
+ 4916 1
+ 1 4916
= 14289 14290
spec 15 854 1226
spec 14291 9235 14292
refl 14285
law 14294
subst 14288 14284 14148 14293 14295
+ 4916 8492
+ 902 14289
= 14297 14298
+ 4943 8
+ 4943 1
+ 5 14301
= 14300 14302
all 14303
spec 34 854 1226
spec 14304 2588 14305
spec 14299 9235 14306
subst 14283 14285 14149 14296 14307
refl 14279
law 14309
subst 14282 14278 14149 14308 14310
+ 4916 9277
+ 9259 14289
= 14312 14313
spec 14304 64 14305
spec 14314 14271 14315
subst 14277 14279 14150 14311 14316
* 532 1
+ 9235 14318
+ 854 14319
+ 4916 14138
= 14321 14289
= 14138 1
+ 64 2588
+ 9235 14324
+ 9259 902
+ 5008 14326
= 14327 1
+ 9235 2588
+ 64 14329
+ 5008 902
+ 9259 14331
= 14332 9277
spec 11472 2588 11473
refl 14330
law 14335
subst 14333 14329 14271 14334 14336
+ 5008 9277
= 14338 14181
spec 11634 64 11635
spec 14339 2588 14340
subst 14328 14330 14272 14337 14341
= 14138 10600
= 14137 1
* 14155 1
* 14157 5
= 14346 1
+ 59 2646
+ 69 9087
= 14349 1
+ 64 2646
+ 9259 9087
= 14352 9277
refl 14351
law 14354
subst 14353 2646 2588 9096 14355
= 14349 9100
refl 14348
law 14358
subst 14357 59 64 10660 14359
subst 14350 14351 14324 14356 14360
spec 14246 1 14252
subst 14347 14348 14324 14361 14362
= 14137 64
refl 14318
law 14365
subst 14364 532 14155 14264 14366
subst 14344 14345 14324 14363 14367
refl 14319
law 14369
subst 14343 14318 14324 14368 14370
subst 14323 14325 14272 14342 14371
refl 14320
law 14373
subst 14322 14319 14272 14372 14374
+ 1 14138
= 14139 14376
+ 1103 14319
refl 14378
law 14379
subst 14377 1103 854 14203 14380
subst 14147 14320 14273 14375 14381
subst 14147 14273 14150 14317 14382
subst 14147 14150 14151 14270 14383
subst 14141 113 17 14146 14384
subst 14131 532 127 14136 14385
mp 14127 14128 14386
intro 14387
mp 14124 1226 14388
intro 14389
gen 14390
mp 116 1226 14391
intro 14392
dne 14393
mp 14119 1226 14394
intro 14395
gen 14396
mp 131 1226 14397
intro 14398
dne 14399
intro 14400
intro 14401
gen 14402
gen 14403
gen 14404
gen 14405
mp 158 14114 14406
intro 14407
+ 3450 1
= 14409 133
imp 14410 89
all 14411
imp 14412 89
+ 1106 1
= 14414 3450
imp 14415 89
all 14416
imp 14417 89
+ 3450 8
= 14419 133
spec 14416 8 1226
+ 1106 18
= 14422 3487
+ 8409 1
= 14422 14424
= 14422 1
+ 5 3513
+ 1 14427
+ 532 113
+ 8409 3540
= 1 14430
= 14430 1
+ 14155 3487
+ 14157 14079
= 14434 1
+ 1 3513
+ 5 14436
spec 32 3513 8880
+ 252 3487
+ 5 14439
+ 569 14079
+ 17 14441
= 14442 25
= 14441 1
+ 1 3450
+ 5 1106
= 14446 8
spec 8725 112 8726
refl 14445
law 14449
subst 14447 3450 3513 14448 14450
+ 576 8
+ 5 1619
= 14452 14453
all 14454
spec 34 252 1226
spec 14455 1 14456
spec 3478 112 14457
subst 14444 14445 14436 14451 14458
refl 14440
law 14460
subst 14443 14439 14436 14459 14461
+ 14157 1
+ 17 1556
= 14463 14464
spec 8522 252 8523
spec 14465 3487 14466
subst 14435 14440 14437 14462 14467
subst 14435 14437 14428 14438 14468
+ 14155 113
+ 14157 3540
= 14471 14463
refl 14470
law 14473
subst 14472 113 3487 13724 14474
+ 1 3540
= 14430 14476
refl 14429
law 14478
subst 14477 532 14155 14264 14479
subst 14432 14470 14433 14475 14480
subst 14432 14433 14428 14469 14481
subst 14431 14429 14428 14482 14479
+ 3513 13
+ 127 569
+ 14485 8574
= 14486 1
+ 1 14155
+ 112 14488
+ 5 14157
+ 127 14490
= 14491 1
+ 112 14155
+ 1 14493
+ 127 14157
+ 5 14495
= 14496 8
+ 127 25
= 14498 14065
spec 9022 5 9023
spec 14499 252 14500
refl 14494
law 14502
subst 14497 14493 14427 14501 14503
spec 3523 14155 9030
subst 14492 14494 14428 14504 14505
+ 252 13
+ 112 14507
+ 569 8574
+ 127 14509
= 14510 128
= 14509 1
+ 1 532
+ 5 8409
= 14514 8
refl 14513
law 14516
subst 14515 532 14155 14264 14517
spec 3478 5 14457
subst 14512 14513 14488 14518 14519
refl 14508
law 14521
subst 14511 14507 14488 14520 14522
+ 14485 1
+ 127 1556
= 14524 14525
+ 532 1
= 14527 9019
all 14528
spec 23 112 1226
spec 14529 252 14530
spec 14526 13 14531
subst 14487 14508 14489 14523 14532
subst 14487 14489 14428 14506 14533
+ 3513 8
+ 14485 18
= 14536 14524
refl 14535
law 14538
subst 14537 8 13 8822 14539
+ 1 18
= 14422 14541
refl 14419
law 14543
subst 14542 3450 3513 14448 14544
subst 14426 14535 14484 14540 14545
subst 14426 14484 14428 14534 14546
subst 14426 14428 14429 14483 14547
subst 14425 113 17 14146 14548
subst 14423 532 127 14136 14549
mp 14420 14421 14550
intro 14551
mp 14418 1226 14552
intro 14553
gen 14554
mp 116 1226 14555
intro 14556
dne 14557
mp 14413 1226 14558
intro 14559
gen 14560
mp 131 1226 14561
intro 14562
dne 14563
intro 14564
intro 14565
gen 14566
gen 14567
gen 14568
gen 14569
mp 145 14408 14570
intro 14571
= 3521 17
spec 1974 8 1226
+ 252 18
= 14575 1
= 14575 13
= 1 6041
subst 14578 3540 112 1226 6175
refl 112
law 14580
subst 10403 112 3540 14579 14581
+ 1 14079
+ 6041 5
= 1 14584
= 14584 1
+ 6339 5
= 14587 1
+ 5 7387
spec 32 127 8880
+ 17 532
= 14591 25
spec 3467 1 3468
refl 3522
law 14594
subst 14592 128 7387 14593 14595
+ 6339 1
+ 17 1505
= 14597 14598
spec 8522 127 8523
spec 14599 1 14600
subst 14588 3522 14589 14596 14601
subst 14588 14589 14583 14590 14602
= 14584 13
spec 3467 5 3468
refl 3541
law 14606
subst 14604 3540 14079 14605 14607
subst 14586 14088 14583 14603 14608
subst 14585 3541 14583 14609 14607
+ 127 13
+ 252 8574
= 14612 1
+ 5 6041
= 14614 8
refl 14476
law 14616
subst 14615 3540 14079 14605 14617
spec 3479 1 3480
spec 9021 5 14619
subst 14613 14476 14583 14618 14620
= 14575 1505
refl 3521
law 14623
subst 14622 8 13 8822 14624
subst 14576 14611 14583 14621 14625
subst 14576 14583 3541 14610 14626
subst 14577 3540 112 14582 14627
subst 14576 113 17 14146 14628
mp 14573 14574 14629
intro 14630
mp 1976 1226 14631
intro 14632
gen 14633
mp 116 1226 14634
intro 14635
dne 14636
mp 1932 1226 14637
intro 14638
gen 14639
mp 116 1226 14640
intro 14641
dne 14642
intro 14643
intro 14644
gen 14645
gen 14646
gen 14647
mp 126 14572 14648
intro 14649
= 11183 1
spec 106 0 1226
= 3231 1
subst 14653 5 1 1226 11187
mp 14651 14652 14654
intro 14655
intro 14656
gen 14657
gen 14658
mp 111 14650 14659
intro 14660
= 11208 193
spec 100 51 1226
= 1 6
subst 14664 193 289 11227 13876
subst 11212 289 193 14665 11210
mp 14662 14663 14666
intro 14667
gen 14668
mp 103 14661 14669
intro 14670
spec 95 1 1226
spec 3 1 1226
mp 3 14672 14673
intro 14674
gen 14675
mp 98 14671 14676
intro 14677
= 11213 1
spec 90 0 1226
mp 14679 14680 11217
intro 14681
gen 14682
mp 93 14678 14683
intro 14684
* 69 193
* 5 193
* 17 14687
= 14686 14688
imp 84 14689
all 14690
* 59 0
* 1 0
* 5 14693
= 14692 14694
ind 84
* 69 0
= 14697 1
* 5 0
= 4796 70
= 1 14699
mul0 1
law 14702
refl 14693
law 14704
subst 14701 14693 0 14703 14705
refl 14699
law 14707
subst 14700 0 14693 14706 14708
= 1 4796
mul0 5
law 14711
subst 14710 14699 0 14712 14708
subst 2445 14699 14694 14709 14713
mul0 59
law 14715
subst 14698 0 14694 14714 14716
mp 14695 14696 14717
* 406 6
= 14719 1
+ 82 69
* 406 5
+ 14722 406
= 14723 1
+ 83 69
+ 11885 406
= 14726 1
+ 59 5
* 17 14728
+ 69 17
* 112 14730
= 14731 311
* 17 6
= 1 14733
mulS 5 1
law 14735
refl 14687
law 14737
subst 14734 14687 14728 14736 14738
refl 14729
law 14740
subst 14732 14728 14687 14739 14741
= 1 14731
+ 69 1
* 112 14744
+ 11885 311
= 14745 14746
spec 9453 59 9454
spec 14747 5 14748
subst 14743 14729 14725 14749 14741
subst 14727 14729 14688 14742 14750
= 14723 10965
refl 14721
law 14753
subst 14752 82 83 1226 14754
subst 14724 14725 14688 14751 14755
mulS 69 1
law 14757
subst 14720 14721 14688 14756 14758
intro 14759
gen 14760
mp 14691 14718 14761
gen 14762
gen 14763
mp 87 14685 14764
intro 14765
+ 112 17
* 14767 5
= 14768 1
* 1 18
* 5 14767
= 14771 1
+ 4839 64
+ 9235 9259
= 14774 1
+ 70 64
+ 148 9259
= 14777 4746
spec 66 1 1226
spec 65 5 14779
refl 14776
law 14781
subst 14778 64 59 14780 14782
+ 1 9259
= 14774 14784
spec 65 17 14779
refl 14773
law 14787
subst 14785 4839 70 14786 14788
subst 14775 14776 77 14783 14789
* 5 113
+ 9235 59
= 14791 14792
spec 73 17 8669
spec 14793 5 14794
subst 14772 14773 77 14790 14795
* 14767 1
* 1 14767
= 14797 14798
spec 66 18 1226
spec 14799 1 14800
subst 14769 14770 77 14796 14801
gen 14802
gen 14803
gen 14804
mp 81 14766 14805
intro 14806
* 17 13900
* 17 193
+ 69 14809
= 14808 14810
imp 72 14811
all 14812
* 5 11213
+ 59 14699
= 14814 14815
ind 72
* 17 11183
= 14818 1
= 69 1
+ 59 0
+ 69 0
= 14822 14744
refl 14821
law 14824
subst 14823 0 14699 14713 14825
= 1 14822
add0 59
law 14828
subst 14827 14821 59 14829 14825
subst 14820 14821 14815 14826 14830
= 14818 70
refl 14814
law 14833
subst 14832 11213 1 11217 14834
subst 14819 59 14815 14831 14835
mp 14816 14817 14836
* 112 13914
= 14838 1
* 17 9
s 18
* 112 14841
= 14842 1
+ 68 17
* 112 18
+ 14845 112
= 14846 1
+ 71 17
+ 406 148
+ 14849 112
= 14850 1
+ 70 17
+ 69 14852
+ 148 112
+ 406 14854
+ 406 1
= 14855 14856
* 112 6
= 1 14858
mulS 17 1
law 14860
refl 14809
law 14862
subst 14859 14809 14852 14861 14863
refl 14853
law 14865
subst 14857 14852 14809 14864 14866
+ 14849 1
+ 406 4746
= 14868 14869
+ 3106 5
+ 14871 1
+ 3106 8
= 14872 14873
all 14874
spec 23 69 1226
spec 14875 70 14876
spec 14870 17 14877
subst 14851 14853 14810 14867 14878
= 14846 3487
refl 14844
law 14881
subst 14880 68 71 1226 14882
subst 14847 14848 14810 14879 14883
mulS 17 8
law 14885
subst 14843 14844 14810 14884 14886
= 14838 311
addS 5 1
law 14889
refl 14808
law 14891
subst 14888 13900 9 14890 14892
subst 14839 14840 14810 14887 14893
intro 14894
gen 14895
mp 14813 14837 14896
gen 14897
gen 14898
mp 75 14807 14899
intro 14900
= 14687 12745
imp 65 14902
all 14903
= 14693 48
ind 65
= 14699 1
* 0 5
= 1 14908
spec 49 1 1226
refl 48
law 14911
subst 14909 48 0 14910 14912
subst 14907 0 48 14913 14703
mp 14905 14906 14914
= 14733 1
= 14730 1
+ 64 5
* 6 17
= 1 14919
spec 62 1 1226
spec 61 5 14921
refl 12745
law 14923
subst 14920 12745 14918 14922 14924
= 14730 42
refl 14728
law 14927
subst 14926 59 64 1226 14928
subst 14917 14918 12745 14925 14929
subst 14916 14728 12745 14930 14736
intro 14931
gen 14932
mp 14904 14915 14933
gen 14934
mp 67 14901 14935
intro 14936
* 6 193
+ 14687 193
= 14938 14939
imp 61 14940
all 14941
+ 14693 0
= 12869 14943
ind 61
= 12873 1
+ 14699 0
= 1 14947
add0 14693
law 14949
refl 14943
law 14951
subst 14948 14943 14693 14950 14952
subst 2445 14693 14943 14953 14706
subst 14946 0 14943 14954 12877
mp 14944 14945 14955
* 168 6
= 14957 1
+ 11436 168
= 14959 1
+ 60 6
+ 69 5
+ 14962 168
= 14963 1
+ 60 5
s 14965
+ 14962 17
s 14967
= 14968 1
+ 14728 1
s 14970
+ 14730 5
s 14972
= 14973 1
+ 14728 193
+ 14730 6
= 14976 13902
refl 14975
law 14978
subst 14977 14728 14687 14739 14979
= 1 14976
addS 14728 1
law 14982
subst 14981 14975 14971 14983 14979
subst 14974 14975 14939 14980 14984
= 14968 193
+ 14962 1
+ 14744 5
= 14987 14988
+ 502 1
+ 14856 5
= 14990 14991
all 14992
spec 29 59 1226
spec 14993 1 14994
spec 14989 5 14995
refl 14966
law 14997
subst 14986 14965 14970 14996 14998
subst 14969 14971 14939 14985 14999
addS 60 5
law 15001
subst 14964 14966 14939 15000 15002
= 14959 13906
subst 15004 58 60 1226 12997
subst 14960 14961 14939 15003 15005
mulS 6 1
law 15007
subst 14958 12995 14939 15006 15008
intro 15009
gen 15010
mp 14942 14956 15011
gen 15012
mp 63 14937 15013
intro 15014
* 51 193
= 15016 193
imp 56 15017
all 15018
* 51 0
= 15020 0
ind 56
mul0 51
law 15023
mp 15021 15022 15024
* 51 6
= 15026 1
+ 55 51
+ 218 51
= 15029 1
+ 55 0
s 15031
+ 218 0
s 15033
= 15034 1
s 55
= 219 193
refl 15036
law 15038
subst 15037 55 1 1226 15039
= 15034 193
add0 55
law 15042
refl 15032
law 15044
subst 15041 15031 55 15043 15045
subst 15035 15036 193 15040 15046
addS 55 0
law 15048
subst 15030 15032 193 15047 15049
mulS 51 1
law 15051
subst 15027 15028 193 15050 15052
intro 15053
gen 15054
mp 15019 15025 15055
mp 57 15015 15056
intro 15057
= 8616 1
+ 14693 1
+ 14699 5
= 15061 1
= 15061 13
refl 15060
law 15064
subst 15063 14693 0 14703 15065
subst 15062 2 1 14673 15066
mulS 1 0
law 15068
subst 15059 15060 1 15067 15069
gen 15070
mp 54 15058 15071
intro 15072
* 0 193
= 15074 0
imp 49 15075
all 15076
* 0 0
= 15078 0
ind 49
mul0 0
law 15081
mp 15079 15080 15082
* 0 6
= 15084 1
+ 48 0
+ 14908 0
= 15087 1
add0 48
law 15089
subst 15088 48 0 1226 15090
mulS 0 1
law 15092
subst 15085 15086 0 15091 15093
intro 15094
gen 15095
mp 15077 15083 15096
mp 50 15073 15097
intro 15098
= 113 25
imp 15100 4042
= 128 8
= 127 5
imp 15102 15103
all 15104
spec 40 17 1226
spec 15105 5 15106
spec 15101 1 15107
= 135 1
= 13962 1
spec 14 5 11209
subst 15110 13 8 15111 1226
subst 15109 42 8 15112 13998
mp 36 15108 15113
intro 15114
gen 15115
gen 15116
gen 15117
mp 47 15099 15118
intro 15119
+ 17 193
= 15121 13900
imp 15122 37
imp 38 15123
all 15124
= 11183 11213
imp 15126 104
ind 38
subst 14653 11213 1 11217 1226
subst 3846 11183 1 15129 13919
intro 15130
mp 15127 15128 15131
= 13957 9
inj 25 8
law 15134
+ 112 6
= 15136 1
subst 15137 13900 9 14890 1226
= 1 15136
addS 17 1
law 15140
refl 15121
law 15142
subst 15139 15121 13957 15141 15143
subst 13960 15121 9 15138 15144
mp 15133 15135 15145
mp 36 1226 15146
intro 15147
intro 15148
gen 15149
mp 15125 15132 15150
gen 15151
gen 15152
mp 41 15120 15153
intro 15154
+ 112 18
= 15156 1
+ 14767 5
= 15158 1
+ 8574 1
+ 17 112
+ 15161 1
= 15162 9304
spec 8522 17 8523
spec 15163 1 15164
= 15158 13
spec 3488 5 3489
refl 19
law 15168
subst 15166 18 8574 15167 15169
subst 15159 15160 31 15165 15170
= 1 15158
+ 14767 1
= 15173 9303
spec 3543 5 3544
spec 15174 1 15175
subst 15172 19 20 15176 15169
subst 15157 19 31 15171 15177
gen 15178
gen 15179
gen 15180
mp 35 15155 15181
intro 15182
+ 17 13
+ 135 17
= 1 15185
spec 3543 1 3544
spec 8521 5 15187
refl 26
law 15189
subst 15186 26 15184 15188 15190
= 15156 113
refl 20
law 15193
subst 15192 8 13 8822 15194
subst 15157 15184 26 15191 15195
subst 15159 20 26 15196 15176
gen 15197
gen 15198
gen 15199
mp 30 15183 15200
intro 15201
+ 18 193
+ 17 13900
= 15203 15204
imp 21 15205
all 15206
+ 8 0
+ 5 11213
= 15208 15209
ind 21
+ 18 0
= 15212 1
= 18 25
= 1 11183
refl 11213
law 15216
subst 15215 11213 1 11217 15217
refl 8
law 15219
subst 15214 1 11213 15218 15220
add0 8
law 15222
subst 15213 8 15209 15221 15223
mp 15210 15211 15224
+ 14767 6
= 15226 1
s 19
s 15158
= 15229 1
s 20
s 15156
= 15232 1
+ 17 9
+ 112 14841
= 15235 113
= 1 13914
subst 15237 13900 9 14890 13930
refl 15234
law 15239
subst 15236 9 13900 15238 15240
= 1 15235
addS 17 8
law 15243
subst 15242 15234 15231 15244 15240
subst 15233 15234 15204 15241 15245
= 15229 193
refl 15228
law 15248
subst 15247 19 20 1226 15249
subst 15230 15231 15204 15246 15250
addS 18 1
law 15252
subst 15227 15228 15204 15251 15253
intro 15254
gen 15255
mp 15207 15225 15256
gen 15257
gen 15258
mp 24 15202 15259
intro 15260
= 13900 11155
imp 14 15262
all 15263
= 11213 2
ind 14
+ 0 5
= 1 15267
refl 2
law 15269
subst 15268 2 1 14673 15270
subst 14651 1 2 15271 11217
mp 15265 15266 15272
= 14841 1
s 13
= 1 11158
spec 11 1 1226
spec 10 5 15277
subst 15276 11155 15275 15278 11229
= 14841 193
refl 9
law 15281
subst 15280 8 13 1226 15282
subst 15274 15275 11155 15279 15283
subst 13915 9 11155 15284 14890
intro 15285
gen 15286
mp 15264 15273 15287
gen 15288
mp 16 15261 15289
intro 15290
+ 6 193
s 13900
= 15292 15293
imp 10 15294
all 15295
+ 193 0
= 15297 11214
ind 10
+ 6 0
= 15300 1
subst 13853 1 11213 15218 13876
add0 193
law 15303
subst 15301 193 11214 15302 15304
mp 15298 15299 15305
+ 168 6
= 15307 1
s 7
s 11161
= 15310 1
s 9
s 14841
= 15313 193
refl 15312
law 15315
subst 15314 9 13900 15238 15316
= 15310 193
refl 15309
law 15319
subst 15318 7 9 1226 15320
subst 15311 15312 15293 15317 15321
addS 6 1
law 15323
subst 15308 15309 15293 15322 15324
intro 15325
gen 15326
mp 15296 15306 15327
gen 15328
mp 12 15291 15329
intro 15330
+ 0 193
= 15332 193
imp 3 15333
all 15334
+ 0 0
= 15336 0
ind 3
add0 0
law 15339
mp 15337 15338 15340
+ 0 6
= 15342 1
s 2
s 15267
= 15345 193
refl 15344
law 15347
subst 15346 2 1 1226 15348
addS 0 1
law 15350
subst 15343 15344 193 15349 15351
intro 15352
gen 15353
mp 15335 15341 15354
mp 4 15331 15355"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 4 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((((n0 = 0) → ((((n1 = 0) → (n2 = 0)) → ((((n1 = 0) → False) → (n2 = (Nat.succ 0))) → False)) → False)) → (((((n0 = (Nat.succ 0)) → (n2 = n1)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((((n1 = 0) → (n2 = 0)) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n5) → False)) → False))) → ((((n1 = 0) → False) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((Nat.succ n5) = n2) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((n6 + n7) = n1) → False)) → False))))) → False)) → False)) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n2 + n5) = n3) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n4) → False)) → False)) → ((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((n2 + n5) = n3) → False)) → False)) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((((n0 = 0) → (((n1 = 0) → (n2 = 0)) ∧ (((n1 = 0) → False) → (n2 = (Nat.succ 0))))) ∧ (((n0 = (Nat.succ 0)) → (n2 = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n1 = 0) → (n2 = 0)) ∧ ((∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) → (∃ n6 : Nat, (((Nat.succ n1) + n6) = n5)))) ∧ (((n1 = 0) → False) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) ∧ (∀ n5 : Nat, (∀ n6 : Nat, (((Nat.succ n5) = n2) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) → (∃ n7 : Nat, ((n6 + n7) = n1))))))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (((∃ n5 : Nat, ((n2 + n5) = n3)) → (∃ n5 : Nat, (((Nat.succ n1) + n5) = n4))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n4)) → (∃ n5 : Nat, ((n2 + n5) = n3)))))))))))) :=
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
