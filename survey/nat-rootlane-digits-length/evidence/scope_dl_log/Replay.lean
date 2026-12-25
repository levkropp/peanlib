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
v n4
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n2
= 11 0
imp 12 7
v n3
= 14 0
v n1
= 16 0
imp 12 17
= 16 1
imp 13 19
imp 20 7
imp 18 21
imp 22 7
imp 15 23
= 14 1
= 16 11
imp 25 26
* 1 16
s 28
= 4 29
imp 30 7
all 31
imp 32 7
* 3 29
+ 34 1
= 11 35
imp 36 7
all 37
imp 38 7
imp 39 7
imp 33 40
imp 41 7
s 11
+ 43 3
v n7
= 44 45
imp 46 7
all 47
imp 48 7
s 16
+ 50 3
* 43 14
s 52
= 51 53
imp 54 7
all 55
imp 56 7
* 3 53
+ 58 16
= 5 59
imp 60 7
all 61
imp 62 7
imp 63 7
imp 57 64
imp 65 7
v n9
* 16 67
s 68
+ 69 3
s 43
* 71 14
s 72
= 70 73
imp 74 7
all 75
imp 76 7
* 3 73
+ 78 68
= 5 79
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
s 14
+ 91 3
v n5
s 93
* 94 16
s 95
= 92 96
imp 97 7
all 98
imp 99 7
* 3 96
+ 101 14
= 11 102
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
s 5
+ 122 3
= 123 16
imp 124 7
all 125
imp 126 7
imp 121 127
all 128
+ 1 3
= 130 11
imp 131 7
all 132
imp 133 7
= 50 14
v n6
= 44 136
imp 137 7
all 138
imp 139 7
v n10
* 16 141
s 142
+ 143 3
= 144 73
imp 145 7
all 146
imp 147 7
+ 78 142
= 5 149
imp 150 7
all 151
imp 152 7
imp 153 7
imp 148 154
imp 155 7
imp 66 156
imp 140 157
all 158
all 159
* 122 16
s 161
= 92 162
imp 163 7
all 164
imp 165 7
* 3 162
+ 167 14
= 11 168
imp 169 7
all 170
imp 171 7
imp 172 7
imp 166 173
imp 174 7
imp 175 7
imp 160 176
imp 177 7
imp 178 7
imp 42 179
imp 180 7
imp 181 7
all 182
imp 183 7
imp 184 7
all 185
imp 186 7
+ 16 3
= 188 93
imp 189 7
all 190
imp 191 7
imp 187 192
imp 135 193
all 194
all 195
imp 196 7
imp 134 197
imp 198 7
imp 13 199
imp 200 7
imp 129 201
imp 202 7
imp 203 7
imp 18 204
imp 205 7
imp 10 206
imp 207 7
imp 27 208
imp 209 7
imp 210 7
imp 24 211
imp 212 7
+ 5 3
= 214 1
imp 215 7
all 216
imp 217 7
= 3 0
imp 218 219
imp 12 219
= 130 14
imp 222 7
all 223
imp 224 7
imp 140 87
all 226
all 227
imp 228 176
imp 229 7
imp 230 7
imp 42 231
imp 232 7
imp 233 7
all 234
imp 235 7
imp 236 7
all 237
imp 238 7
= 188 5
imp 240 7
all 241
imp 242 7
* 16 93
= 123 244
imp 245 7
all 246
imp 247 7
imp 248 7
imp 243 249
imp 250 7
imp 251 7
imp 239 252
imp 253 7
imp 254 7
all 255
imp 256 7
imp 225 257
imp 10 258
imp 259 7
imp 221 260
imp 261 7
imp 262 7
imp 220 263
imp 264 7
s 3
= 16 266
imp 265 267
imp 213 268
imp 13 269
imp 10 270
all 271
all 272
all 273
all 274"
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
= 217 112
imp 894 89
all 895
imp 896 89
= 113 51
imp 898 89
all 899
imp 900 89
imp 901 191
= 5 0
imp 903 191
* 5 747
s 905
+ 906 1
= 907 258
imp 908 89
all 909
imp 910 89
+ 263 905
= 127 912
imp 913 89
all 914
imp 915 89
imp 916 89
imp 911 917
imp 918 89
imp 251 919
imp 740 920
all 921
all 922
imp 923 834
imp 924 89
imp 925 89
imp 232 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 931 89
all 932
imp 933 89
* 5 127
= 722 935
imp 936 89
all 937
imp 938 89
imp 939 89
imp 337 940
imp 941 89
imp 942 89
imp 934 943
imp 944 89
imp 945 89
all 946
imp 947 89
imp 298 948
imp 897 949
imp 950 89
imp 904 951
imp 952 89
imp 953 89
imp 902 954
imp 955 89
imp 956 948
imp 298 957
imp 897 958
all 959
all 960
all 961
= 70 5
imp 963 89
all 964
imp 965 89
imp 192 108
imp 966 967
all 968
all 969
* 5 569
s 971
+ 972 1
= 973 258
imp 974 89
all 975
imp 976 89
+ 263 971
= 127 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 977 983
imp 984 89
imp 251 985
imp 236 986
all 987
all 988
= 722 219
imp 990 89
all 991
imp 992 89
+ 224 112
= 17 994
imp 995 89
all 996
imp 997 89
imp 998 89
imp 993 999
imp 1000 89
imp 1001 89
imp 989 1002
imp 1003 89
imp 1004 89
imp 232 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
= 1 51
imp 1013 1014
all 1015
all 1016
= 722 859
imp 1018 89
all 1019
imp 1020 89
+ 864 112
= 17 1022
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
imp 1021 1027
imp 1028 89
imp 1029 89
imp 853 1030
imp 1031 89
imp 1032 89
imp 232 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
= 169 576
imp 1042 89
all 1043
imp 1044 89
imp 1045 920
all 1046
all 1047
* 620 5
s 1049
= 722 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 112
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1048 1064
imp 1065 89
imp 1066 89
imp 232 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
* 1 112
= 5 1076
imp 1077 89
imp 1075 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
imp 1041 1083
all 1084
all 1085
all 1086
= 619 1050
imp 1088 89
all 1089
imp 1090 89
+ 1055 127
= 17 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1091 1097
imp 1098 89
imp 1099 89
imp 1048 1100
imp 1101 89
imp 1102 89
imp 232 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1075 104
imp 1111 1112
all 1113
all 1114
all 1115
all 1116
* 5 780
s 1118
+ 1119 1
= 1120 258
imp 1121 89
all 1122
imp 1123 89
+ 263 1118
= 127 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1124 1130
imp 1131 89
imp 251 1132
imp 740 1133
all 1134
all 1135
imp 1136 834
imp 1137 89
imp 1138 89
imp 232 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
+ 747 569
= 169 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 1133
all 1153
all 1154
* 252 112
s 1156
+ 1157 1
+ 569 127
s 1159
* 1160 5
s 1161
= 1158 1162
imp 1163 89
all 1164
imp 1165 89
* 1 1162
+ 1167 1156
= 17 1168
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
imp 1166 1173
imp 1174 89
imp 1175 89
imp 1155 1176
imp 1177 89
imp 1178 89
imp 232 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 1147 1187
all 1188
all 1189
imp 845 1190
all 1191
all 1192
all 1193
= 169 747
imp 1195 89
all 1196
imp 1197 89
imp 1198 1133
all 1199
all 1200
* 846 5
s 1202
= 619 1203
imp 1204 89
all 1205
imp 1206 89
* 1 1203
+ 1208 127
= 17 1209
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
imp 1207 1214
imp 1215 89
imp 1216 89
imp 1201 1217
imp 1218 89
imp 1219 89
imp 232 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1045 1133
all 1229
all 1230
imp 1231 1064
imp 1232 89
imp 1233 89
imp 232 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 966
imp 1228 1243
imp 132 1244
all 1245
all 1246
all 1247
all 1248
all 1249
imp 845 302
all 1251
all 1252
imp 302 1253
all 1254
= 289 252
imp 1256 89
all 1257
imp 1258 89
imp 1242 108
imp 1228 1260
imp 132 1261
imp 1259 1262
all 1263
all 1264
all 1265
all 1266
all 1267
= 217 252
imp 1269 89
all 1270
imp 1271 89
+ 252 1
= 1273 51
imp 1274 89
all 1275
imp 1276 89
= 17 0
imp 1277 1278
= 112 0
imp 1280 1278
v n10
* 5 1282
s 1283
+ 1284 1
= 1285 258
imp 1286 89
all 1287
imp 1288 89
+ 263 1283
= 127 1290
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
imp 1289 1295
imp 1296 89
imp 251 1297
imp 1198 1298
all 1299
all 1300
= 722 1203
imp 1302 89
all 1303
imp 1304 89
+ 1208 112
= 17 1306
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
imp 1305 1311
imp 1312 89
imp 1313 89
imp 1301 1314
imp 1315 89
imp 1316 89
imp 232 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
= 8 252
imp 1326 89
all 1327
imp 1328 89
+ 620 1
= 1330 971
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
imp 1329 1335
imp 1336 89
imp 1337 89
imp 1325 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
imp 417 1343
imp 1272 1344
imp 1345 89
imp 1281 1346
imp 1347 89
imp 1348 89
imp 1279 1349
imp 1350 89
imp 1147 421
imp 432 1352
imp 1351 1353
imp 417 1354
imp 1272 1355
all 1356
all 1357
all 1358
all 1359
all 1360
= 8 0
imp 1362 89
all 1363
imp 1364 89
imp 1365 191
all 1366
imp 956 191
imp 901 1368
all 1369
all 1370
all 1371
all 1355
all 1373
all 1374
all 1375
all 1376
= 619 5
imp 1378 89
all 1379
imp 1380 89
= 722 17
imp 1382 89
all 1383
imp 1384 89
imp 1381 1385
imp 1147 1386
imp 1351 1387
imp 417 1388
all 1389
all 1390
all 1391
all 1392
all 1393
imp 186 89
imp 1395 204
all 1396
all 1397
imp 1147 1381
imp 1385 1399
imp 1351 1400
imp 417 1401
imp 1272 1402
all 1403
all 1404
all 1405
all 1406
all 1407
imp 421 432
imp 1147 1409
imp 1351 1410
imp 1272 1411
all 1412
all 1413
all 1414
all 1415
all 1416
imp 1242 89
all 1418
imp 740 1298
all 1420
all 1421
imp 1422 834
imp 1423 89
imp 1424 89
imp 232 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
hyp
spec 892 112 1437
spec 1436 5 1438
= 17 6
= 112 193
imp 1441 89
all 1442
spec 395 17 1437
= 6 127
v n11
* 5 1446
s 1447
+ 1448 1
= 1449 258
imp 1450 89
all 1451
imp 1452 89
+ 263 1447
= 127 1454
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
imp 1453 1459
imp 1460 89
imp 251 1461
imp 740 1462
all 1463
all 1464
imp 1465 834
imp 1466 89
imp 1467 89
imp 232 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
= 8 569
imp 1477 89
all 1478
imp 1479 89
imp 1476 1480
imp 1445 1481
all 1482
all 1483
imp 1484 89
imp 550 1485
imp 1280 89
= 1330 5
imp 1488 89
all 1489
imp 1490 89
imp 1325 1491
all 1492
imp 1486 89
imp 1487 1494
imp 1495 89
imp 1493 1496
imp 1497 89
imp 1498 89
imp 1281 1499
= 127 51
= 17 112
imp 1501 1502
imp 1500 89
imp 1272 1504
imp 1505 89
imp 1503 1506
= 127 0
= 17 51
imp 1487 1509
imp 1510 89
imp 1281 1511
imp 1512 89
imp 1508 1513
imp 1507 89
imp 1515 89
imp 1514 1516
mp 1515 1437 1437
intro 1518
intro 1519
mp 1517 1437 1520
intro 1521
dne 1522
mp 1505 1437 1437
intro 1524
intro 1525
mp 1507 1523 1526
intro 1527
dne 1528
mp 1272 1529 1437
mp 1498 1437 1437
intro 1531
intro 1532
mp 1500 1530 1533
intro 1534
dne 1535
mp 1495 1437 1437
intro 1537
intro 1538
mp 1497 1536 1539
intro 1540
dne 1541
mp 1487 1542 1437
mp 550 1437 1437
intro 1544
intro 1545
mp 1486 1543 1546
intro 1547
dne 1548
mp 550 1444 1549
= 112 168
imp 1476 89
all 1552
v n12
* 5 1554
s 1555
+ 1556 1
= 1557 258
imp 1558 89
all 1559
imp 1560 89
+ 263 1555
= 127 1562
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 1561 1567
imp 1568 89
imp 251 1569
imp 740 1570
all 1571
all 1572
imp 1573 834
imp 1574 89
imp 1575 89
imp 232 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
spec 892 252 1437
spec 1587 1 1588
= 127 356
= 619 252
imp 1591 89
all 1592
imp 1593 89
= 1273 618
imp 1595 89
all 1596
imp 1597 89
+ 569 1
= 1599 5
imp 1600 89
all 1601
imp 1602 89
= 252 1
imp 1480 1604
imp 1603 1605
spec 214 127 1437
spec 1606 356 1607
= 8 620
imp 1609 89
all 1610
imp 1611 89
= 1 252
refl 127
law 1614
subst 1613 127 6 1437 1615
= 25 127
imp 1617 89
all 1618
imp 1619 89
= 722 6
imp 1621 89
all 1622
imp 1623 89
imp 121 1624
spec 175 5 1437
spec 1625 112 1626
+ 576 1
= 1628 51
imp 1629 89
all 1630
imp 1631 89
imp 1632 1280
= 252 0
imp 1634 1280
= 217 576
imp 1636 89
all 1637
imp 1638 89
= 289 569
imp 1640 89
all 1641
imp 1642 89
= 169 780
imp 1644 89
all 1645
imp 1646 89
imp 1647 1570
all 1648
all 1649
s 576
* 1651 5
s 1652
= 722 1653
imp 1654 89
all 1655
imp 1656 89
* 1 1653
+ 1658 112
= 17 1659
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
imp 1657 1664
imp 1665 89
imp 1666 89
imp 1650 1667
imp 1668 89
imp 1669 89
imp 232 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
= 8 576
imp 1679 89
all 1680
imp 1681 89
+ 1651 1
= 1683 905
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
imp 1682 1688
imp 1689 89
imp 1690 89
imp 1678 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 1643 1696
imp 1639 1697
imp 1698 89
imp 1635 1699
imp 1700 89
imp 1701 89
imp 1633 1702
imp 1703 89
= 217 747
imp 1705 89
all 1706
imp 1707 89
+ 747 1
= 1709 51
imp 1710 89
all 1711
imp 1712 89
imp 1713 1508
= 569 0
imp 1715 1508
= 289 576
imp 1717 89
all 1718
imp 1719 89
= 169 1282
imp 1721 89
all 1722
imp 1723 89
v n13
* 5 1725
s 1726
+ 1727 1
= 1728 258
imp 1729 89
all 1730
imp 1731 89
+ 263 1726
= 127 1733
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
imp 1732 1738
imp 1739 89
imp 251 1740
imp 1724 1741
all 1742
all 1743
s 747
* 1745 5
s 1746
= 722 1747
imp 1748 89
all 1749
imp 1750 89
* 1 1747
+ 1752 112
= 17 1753
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
imp 1751 1758
imp 1759 89
imp 1760 89
imp 1744 1761
imp 1762 89
imp 1763 89
imp 232 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
= 8 747
imp 1773 89
all 1774
imp 1775 89
+ 1745 1
= 1777 1118
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1776 1782
imp 1783 89
imp 1784 89
imp 1772 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 1720 1790
imp 1708 1791
imp 1792 89
imp 1716 1793
imp 1794 89
imp 1795 89
imp 1714 1796
imp 1797 89
imp 1045 1570
all 1799
all 1800
imp 1801 1064
imp 1802 89
imp 1803 89
imp 232 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
= 113 252
imp 1813 89
all 1814
imp 1815 89
imp 1682 1816
imp 1812 1817
imp 1798 1818
imp 1708 1819
= 217 780
imp 1821 89
all 1822
imp 1823 89
+ 780 1
= 1825 51
imp 1826 89
all 1827
imp 1828 89
imp 1829 1634
= 576 0
imp 1831 1634
= 289 747
imp 1833 89
all 1834
imp 1835 89
= 169 1446
imp 1837 89
all 1838
imp 1839 89
v n14
* 5 1841
s 1842
+ 1843 1
= 1844 258
imp 1845 89
all 1846
imp 1847 89
+ 263 1842
= 127 1849
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
imp 1848 1854
imp 1855 89
imp 251 1856
imp 1840 1857
all 1858
all 1859
s 780
* 1861 5
s 1862
= 722 1863
imp 1864 89
all 1865
imp 1866 89
* 1 1863
+ 1868 112
= 17 1869
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
imp 1867 1874
imp 1875 89
imp 1876 89
imp 1860 1877
imp 1878 89
imp 1879 89
imp 232 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
= 8 780
imp 1889 89
all 1890
imp 1891 89
+ 1861 1
= 1893 1283
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
imp 1892 1898
imp 1899 89
imp 1900 89
imp 1888 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1836 1906
imp 1824 1907
imp 1908 89
imp 1832 1909
imp 1910 89
imp 1911 89
imp 1830 1912
imp 1913 89
imp 740 1741
all 1915
all 1916
imp 1917 834
imp 1918 89
imp 1919 89
imp 232 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
all 1926
imp 1927 89
= 25 569
imp 1929 89
all 1930
imp 1931 89
imp 1776 1932
imp 1928 1933
imp 1914 1934
imp 1824 1935
all 1936
= 217 1282
imp 1938 89
all 1939
imp 1940 89
+ 1282 1
= 1942 51
imp 1943 89
all 1944
imp 1945 89
imp 1946 1278
= 747 0
imp 1948 1278
= 289 780
imp 1950 89
all 1951
imp 1952 89
v n15
* 5 1954
s 1955
+ 1956 1
= 1957 258
imp 1958 89
all 1959
imp 1960 89
+ 263 1955
= 127 1962
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
imp 1961 1967
imp 1968 89
imp 251 1969
imp 1198 1970
all 1971
all 1972
imp 1973 1314
imp 1974 89
imp 1975 89
imp 232 1976
imp 1977 89
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
= 8 1282
imp 1985 89
all 1986
imp 1987 89
s 1282
+ 1989 1
= 1990 1447
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
imp 1988 1995
imp 1996 89
imp 1997 89
imp 1984 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
imp 1953 2003
imp 1941 2004
imp 2005 89
imp 1949 2006
imp 2007 89
imp 2008 89
imp 1947 2009
imp 2010 89
imp 740 1857
all 2012
all 2013
imp 2014 834
imp 2015 89
imp 2016 89
imp 232 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 1892 432
imp 2025 2026
imp 2011 2027
imp 1941 2028
all 2029
all 2030
= 217 1446
imp 2032 89
all 2033
imp 2034 89
+ 1446 1
= 2036 51
imp 2037 89
all 2038
imp 2039 89
imp 2040 1278
v n16
* 5 2042
s 2043
+ 2044 1
= 2045 258
imp 2046 89
all 2047
imp 2048 89
+ 263 2043
= 127 2050
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
imp 2049 2055
imp 2056 89
imp 251 2057
imp 1198 2058
all 2059
all 2060
imp 2061 1314
imp 2062 89
imp 2063 89
imp 232 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
= 1330 1555
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
imp 1329 2077
imp 2078 89
imp 2079 89
imp 2072 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 417 2085
imp 2035 2086
imp 2087 89
imp 1281 2088
imp 2089 89
imp 2090 89
imp 2041 2091
imp 2092 89
imp 740 1970
all 2094
all 2095
imp 2096 834
imp 2097 89
imp 2098 89
imp 232 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2107 1409
imp 2093 2108
imp 2035 2109
all 2110
all 2111
all 2112
spec 1416 569 1437
spec 2113 252 2114
spec 2031 112 2115
spec 1937 5 2116
spec 1820 1 2117
mp 1639 2118 1437
mp 1704 2119 1437
mp 1476 2120 1437
= 168 252
imp 1812 1682
imp 2122 2123
= 6 569
imp 1928 1776
imp 2125 2126
all 2127
all 2128
imp 2129 89
imp 1259 2130
imp 1634 89
imp 1724 1570
all 2133
all 2134
imp 2135 1761
imp 2136 89
imp 2137 89
imp 232 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
= 1683 5
imp 2147 89
all 2148
imp 2149 89
imp 2146 2150
all 2151
imp 2131 89
imp 2132 2153
imp 2154 89
imp 2152 2155
imp 1634 1508
imp 2156 89
imp 2158 89
imp 2157 2159
= 569 51
= 127 252
imp 2161 2162
imp 2160 89
imp 1639 2164
imp 2165 89
imp 2163 2166
imp 2132 1501
imp 2168 89
imp 2157 2169
imp 2170 89
imp 1715 2171
imp 2167 89
imp 2173 89
imp 2172 2174
mp 2173 1437 1437
intro 2176
intro 2177
mp 2175 1437 2178
intro 2179
dne 2180
mp 2165 1437 1437
intro 2182
intro 2183
mp 2167 2181 2184
intro 2185
dne 2186
mp 1639 2187 1437
mp 2158 1437 1437
intro 2189
intro 2190
mp 2160 2188 2191
intro 2192
dne 2193
mp 2154 1437 1437
intro 2195
intro 2196
mp 2156 2194 2197
intro 2198
dne 2199
mp 2132 2200 1437
mp 2129 1437 1437
intro 2202
intro 2203
mp 2131 2201 2204
intro 2205
dne 2206
spec 2128 5 2207
spec 2124 1 2208
mp 1445 2209 1616
mp 1476 2210 1437
mp 1480 2121 2211
mp 1620 1627 2212
subst 1612 6 127 1616 2213
mp 1598 1608 2214
mp 1594 2215 1437
mp 1590 1437 2216
intro 2217
gen 2218
mp 1553 1589 2219
intro 2220
dne 2221
mp 1551 1437 2222
intro 2223
gen 2224
mp 1443 1550 2225
intro 2226
dne 2227
intro 2228
imp 1277 903
imp 1280 903
imp 1045 1298
all 2232
all 2233
imp 2234 1064
imp 2235 89
imp 2236 89
imp 232 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 2245 1338
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 417 2250
imp 1272 2251
imp 2252 89
imp 2231 2253
imp 2254 89
imp 2255 89
imp 2230 2256
imp 2257 89
= 1599 51
imp 2259 89
all 2260
imp 2261 89
imp 2262 1278
imp 1508 1278
= 217 569
imp 2265 89
all 2266
imp 2267 89
imp 1198 1462
all 2269
all 2270
imp 2271 1314
imp 2272 89
imp 2273 89
imp 232 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
+ 846 1
= 2283 815
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
imp 1480 2288
imp 2289 89
imp 2290 89
imp 2282 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 1259 2296
imp 2268 2297
imp 2298 89
imp 2264 2299
imp 2300 89
imp 2301 89
imp 2263 2302
imp 2303 89
= 722 127
imp 2305 89
all 2306
imp 2307 89
imp 1491 2308
imp 1325 2309
imp 2304 2310
imp 1259 2311
= 2283 5
imp 2313 89
all 2314
imp 2315 89
= 619 17
imp 2317 89
all 2318
imp 2319 89
imp 2316 2320
imp 1476 2321
imp 1704 2322
imp 1643 2323
all 2324
imp 1713 1278
imp 1715 1278
imp 1198 1741
all 2328
all 2329
imp 2330 1314
imp 2331 89
imp 2332 89
imp 232 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2341 1785
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 1720 2346
imp 1708 2347
imp 2348 89
imp 2327 2349
imp 2350 89
imp 2351 89
imp 2326 2352
imp 2353 89
imp 2150 1385
imp 1584 2355
imp 2354 2356
imp 1720 2357
all 2358
all 2359
imp 1829 1278
imp 1198 1857
all 2362
all 2363
imp 2364 1314
imp 2365 89
imp 2366 89
imp 232 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
= 1330 1283
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
imp 1329 2380
imp 2381 89
imp 2382 89
imp 2375 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 417 2388
imp 1824 2389
imp 2390 89
imp 1281 2391
imp 2392 89
imp 2393 89
imp 2361 2394
imp 2395 89
imp 1928 1386
imp 2396 2397
imp 417 2398
all 2399
all 2400
all 2401
spec 1393 127 1437
spec 2402 112 2403
spec 2360 5 2404
spec 2325 17 2405
spec 2312 1 2406
= 0 112
imp 2408 89
= 2 127
imp 2410 89
all 2411
imp 2412 89
= 0 1
imp 2414 89
imp 2415 302
imp 97 2416
spec 210 0 1437
spec 2417 112 2418
spec 97 112 1437
mp 2413 2419 2420
refl 0
law 2422
subst 191 0 112 1437 2423
mp 1280 1437 2424
intro 2425
mp 2409 2421 2426
mp 417 2407 2427
mp 2258 2428 1437
mp 1242 2429 1437
mp 1493 1437 1437
intro 2431
intro 2432
mp 1497 1536 2433
intro 2434
dne 2435
spec 1492 1 2436
mp 1242 2437 1437
mp 1381 2430 2438
mp 797 2229 2439
mp 1440 1437 2440
intro 2441
gen 2442
mp 1419 1439 2443
intro 2444
dne 2445
intro 2446
intro 2447
intro 2448
intro 2449
gen 2450
gen 2451
gen 2452
gen 2453
intro 2454
imp 1385 89
imp 1381 89
imp 2457 421
spec 1397 17 1437
spec 2458 5 2459
= 619 127
imp 2461 89
all 2462
imp 2463 89
spec 181 112 1437
= 1330 17
imp 2466 89
all 2467
imp 2468 89
imp 108 1491
imp 2469 2470
= 2283 17
imp 2472 89
all 2473
imp 2474 89
imp 108 2316
imp 2475 2476
all 2477
spec 125 356 1437
spec 2478 1 2479
spec 2471 112 2480
imp 2262 1280
imp 1508 1280
imp 1647 1462
all 2484
all 2485
imp 2486 1667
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
imp 2497 2291
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 1259 2502
imp 2268 2503
imp 2504 89
imp 2483 2505
imp 2506 89
imp 2507 89
imp 2482 2508
imp 2509 89
= 619 112
imp 2511 89
all 2512
imp 2513 89
imp 2245 1491
imp 2514 2515
imp 2510 2516
imp 1259 2517
imp 2268 2518
imp 1632 1508
imp 2146 1691
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 1643 2525
imp 1639 2526
imp 2527 89
imp 2157 2528
imp 2529 89
imp 2530 89
imp 2520 2531
imp 2532 89
imp 1476 2316
imp 2469 2534
imp 2533 2535
imp 1643 2536
imp 1639 2537
all 2538
imp 1584 2150
imp 1385 2540
imp 2354 2541
imp 1720 2542
imp 1708 2543
all 2544
all 2545
imp 1928 1381
imp 1385 2547
imp 2396 2548
imp 417 2549
imp 1824 2550
all 2551
all 2552
all 2553
spec 1407 127 1437
spec 2554 112 2555
spec 2546 17 2556
spec 2539 5 2557
spec 2519 1 2558
mp 1272 2559 1437
imp 108 302
imp 298 2561
all 2562
spec 125 51 1437
spec 2563 1 2564
spec 2562 112 2565
imp 2245 302
imp 1476 302
all 2568
spec 1254 127 1437
= 289 216
imp 2571 89
all 2572
imp 2573 89
= 217 5
imp 2575 89
all 2576
imp 2577 89
imp 2578 302
imp 2574 2579
spec 2563 216 2564
spec 2580 127 2581
spec 102 51 1437
mp 2574 2582 2583
mp 1272 2584 1437
mp 1259 2570 2585
spec 2569 5 2586
spec 2567 1 2587
mp 1147 2588 1437
mp 302 2566 2589
mp 421 2590 1437
mp 417 2560 2591
mp 1351 2592 1437
mp 1385 2593 1437
mp 1147 2594 1437
mp 1381 2481 2595
mp 421 2596 1437
mp 2464 2465 2597
intro 2598
mp 2456 2460 2599
intro 2600
intro 2601
intro 2602
intro 2603
gen 2604
gen 2605
gen 2606
gen 2607
gen 2608
mp 1417 2455 2609
intro 2610
imp 2262 191
imp 1508 191
imp 1476 2291
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 1259 2618
imp 2268 2619
imp 2620 89
imp 2613 2621
imp 2622 89
imp 2623 89
imp 2612 2624
imp 2625 89
imp 2626 2618
imp 1259 2627
imp 2268 2628
imp 1632 191
= 722 905
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
imp 337 2635
imp 2636 89
imp 2637 89
imp 1584 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 298 2643
imp 1639 2644
imp 2645 89
imp 904 2646
imp 2647 89
imp 2648 89
imp 2630 2649
imp 2650 89
imp 2651 2643
imp 298 2652
imp 1639 2653
all 2654
spec 961 127 1437
spec 2655 112 2656
spec 2629 17 2657
mp 1272 2658 1437
mp 417 2659 1437
mp 1351 2660 1437
+ 971 1
= 2662 17
imp 2663 89
all 2664
imp 2665 89
* 17 576
= 2283 2667
imp 2668 89
all 2669
imp 2670 89
+ 2667 1
= 2672 5
imp 2673 89
all 2674
imp 2675 89
imp 2676 2316
imp 2671 2677
= 1683 17
imp 2679 89
all 2680
imp 2681 89
imp 108 2150
imp 2682 2683
all 2684
* 1 252
spec 125 618 1437
spec 2685 2686 2687
spec 2678 5 2688
mp 1334 2689 1437
imp 2234 1100
imp 2691 89
imp 2692 89
imp 232 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
= 169 1745
imp 2702 89
all 2703
imp 2704 89
imp 2705 1298
all 2706
all 2707
* 112 747
s 2709
+ 2710 1
s 846
* 2712 5
s 2713
= 2711 2714
imp 2715 89
all 2716
imp 2717 89
* 1 2714
+ 2719 2709
= 17 2720
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
imp 2718 2725
imp 2726 89
imp 2727 89
imp 2708 2728
imp 2729 89
imp 2730 89
imp 232 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
= 1330 127
imp 2740 89
all 2741
imp 2742 89
= 169 1861
imp 2744 89
all 2745
imp 2746 89
imp 2747 1462
all 2748
all 2749
* 127 780
s 2751
+ 2752 1
s 1651
* 2754 5
s 2755
= 2753 2756
imp 2757 89
all 2758
imp 2759 89
* 1 2756
+ 2761 2751
= 17 2762
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
imp 2760 2767
imp 2768 89
imp 2769 89
imp 2750 2770
imp 2771 89
imp 2772 89
imp 232 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2282 2676
imp 2781 2782
imp 2743 2783
imp 1720 2784
= 2283 252
imp 2786 89
all 2787
imp 2788 89
= 169 1989
imp 2790 89
all 2791
imp 2792 89
imp 2793 1570
all 2794
all 2795
s 1745
* 2797 5
s 2798
= 619 2799
imp 2800 89
all 2801
imp 2802 89
* 1 2799
+ 2804 127
= 17 2805
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
imp 2803 2810
imp 2811 89
imp 2812 89
imp 2796 2813
imp 2814 89
imp 2815 89
imp 232 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 1678 108
imp 2824 2825
imp 2789 2826
imp 1836 2827
all 2828
= 1683 112
imp 2830 89
all 2831
imp 2832 89
s 1446
= 169 2834
imp 2835 89
all 2836
imp 2837 89
imp 2838 1741
all 2839
all 2840
s 1861
* 2842 5
s 2843
= 619 2844
imp 2845 89
all 2846
imp 2847 89
* 1 2844
+ 2849 127
= 17 2850
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
imp 2848 2855
imp 2856 89
imp 2857 89
imp 2841 2858
imp 2859 89
imp 2860 89
imp 232 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
imp 1045 1741
all 2870
all 2871
imp 2872 1064
imp 2873 89
imp 2874 89
imp 232 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 2883 108
imp 2869 2884
imp 2833 2885
imp 1953 2886
all 2887
all 2888
= 289 1282
imp 2890 89
all 2891
imp 2892 89
imp 2364 1217
imp 2894 89
imp 2895 89
imp 232 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 1045 1857
all 2905
all 2906
imp 2907 1064
imp 2908 89
imp 2909 89
imp 232 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 108
imp 2904 2919
imp 132 2920
imp 2893 2921
all 2922
all 2923
all 2924
spec 1267 252 1437
spec 2925 356 2926
spec 2889 17 2927
spec 2829 2686 2928
spec 2785 5 2929
spec 2580 252 2581
mp 2574 2931 2583
mp 2268 2932 1437
mp 1643 2930 2933
mp 2514 2934 1437
* 112 780
s 2936
+ 2937 1
= 2938 2756
imp 2939 89
all 2940
imp 2941 89
+ 2761 2936
= 17 2943
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
imp 2942 2948
imp 2949 89
imp 2950 89
imp 2750 2951
imp 2952 89
imp 2953 89
imp 232 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 2497 2962
imp 850 1570
all 2964
all 2965
* 112 1282
s 2967
+ 2968 1
= 2969 859
imp 2970 89
all 2971
imp 2972 89
+ 864 2967
= 17 2974
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
imp 2973 2979
imp 2980 89
imp 2981 89
imp 2966 2982
imp 2983 89
imp 2984 89
imp 232 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 1584 2993
all 2994
spec 887 252 1437
spec 2995 112 2996
spec 2963 1 2997
mp 1325 2998 1437
mp 2739 2935 2999
mp 2701 3000 1437
mp 2666 2690 3001
intro 3002
mp 1334 1437 1437
intro 3004
intro 3005
mp 1336 1437 3006
intro 3007
dne 3008
mp 1334 3003 3009
intro 3010
mp 1329 1437 1437
intro 3012
intro 3013
mp 1336 1437 3014
intro 3015
dne 3016
mp 1329 3011 3017
intro 3018
mp 1337 1437 1437
intro 3020
intro 3021
mp 1339 1437 3022
intro 3023
dne 3024
mp 1337 3019 3025
intro 3026
mp 1325 1437 1437
intro 3028
intro 3029
mp 1339 1437 3030
intro 3031
dne 3032
mp 1325 3027 3033
intro 3034
mp 1340 3035 1437
mp 2469 1437 3036
intro 3037
gen 3038
mp 1342 2661 3039
intro 3040
dne 3041
intro 3042
intro 3043
intro 3044
intro 3045
intro 3046
gen 3047
gen 3048
gen 3049
gen 3050
gen 3051
mp 1408 2611 3052
intro 3053
imp 204 89
spec 616 1 1437
spec 615 5 3056
mp 3055 3057 1437
mp 186 1437 3058
intro 3059
dne 3060
intro 3061
gen 3062
gen 3063
mp 1398 3054 3064
intro 3065
imp 432 89
imp 345 480
spec 616 5 1437
spec 3068 17 3069
mp 1381 2481 1437
= 113 127
imp 3072 89
all 3073
imp 3074 89
imp 2245 1329
imp 3075 3076
imp 2510 3077
imp 1259 3078
= 25 252
imp 3080 89
all 3081
imp 3082 89
imp 3083 1481
imp 2533 3084
imp 1643 3085
all 3086
imp 1584 1682
imp 432 3088
imp 2354 3089
imp 1720 3090
all 3091
all 3092
imp 1928 421
imp 432 3094
imp 2396 3095
imp 417 3096
all 3097
all 3098
all 3099
spec 1376 127 1437
spec 3100 112 3101
spec 3093 17 3102
spec 3087 5 3103
spec 3079 1 3104
mp 417 3105 1437
mp 1351 3106 1437
mp 432 3107 1437
mp 1147 3108 1437
mp 421 3071 3109
mp 2464 2465 3110
intro 3111
mp 3067 3070 3112
intro 3113
intro 3114
intro 3115
intro 3116
gen 3117
gen 3118
gen 3119
gen 3120
gen 3121
mp 1394 3066 3122
intro 3123
imp 1277 89
imp 2268 3079
imp 1639 3086
all 3127
imp 1708 3091
all 3129
all 3130
imp 1824 3097
all 3132
all 3133
all 3134
spec 1360 127 1437
spec 3135 112 3136
spec 3131 17 3137
spec 3128 5 3138
spec 3126 1 3139
imp 1603 89
= 7 569
imp 3142 89
all 3143
imp 3144 89
imp 3141 3145
spec 616 127 1437
spec 3146 51 3147
mp 3125 3148 1437
mp 1272 3140 3149
mp 417 3150 1437
mp 1351 3151 1437
mp 432 3152 1437
mp 1147 3153 1437
mp 421 1437 3154
intro 3155
= 1 5
imp 236 1133
all 3158
all 3159
imp 3160 1002
imp 3161 89
imp 3162 89
imp 232 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 236 1298
all 3172
all 3173
imp 3174 1002
imp 3175 89
imp 3176 89
imp 232 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 3185 1014
spec 1016 127 1437
spec 3186 1 3187
imp 568 1298
all 3189
all 3190
* 356 5
s 3192
= 619 3193
imp 3194 89
all 3195
imp 3196 89
* 1 3193
+ 3198 127
= 17 3199
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
imp 3197 3204
imp 3205 89
imp 3206 89
imp 3191 3207
imp 3208 89
imp 3209 89
imp 232 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
= 25 0
imp 3219 89
all 3220
imp 3221 89
spec 1366 5 1437
imp 2626 191
imp 2262 3224
imp 2651 191
imp 1632 3226
all 3227
spec 1371 127 1437
spec 3228 112 3229
spec 3225 17 3230
mp 1277 3231 1437
mp 1351 3232 1437
subst 121 17 0 3233 1437
mp 3222 3223 3234
subst 3218 5 0 3235 1437
mp 3171 3188 3236
refl 1
law 3238
subst 3157 1 51 3237 3239
subst 1329 51 1 3240 1437
mp 421 1437 3241
intro 3242
mp 3125 3156 3243
intro 3244
dne 3245
intro 3246
intro 3247
intro 3248
intro 3249
gen 3250
gen 3251
gen 3252
gen 3253
gen 3254
mp 1377 3124 3255
intro 3256
mp 902 1437 1437
intro 3258
intro 3259
mp 955 1437 3260
intro 3261
dne 3262
mp 901 3263 1437
intro 3264
intro 3265
gen 3266
gen 3267
gen 3268
mp 1372 3257 3269
intro 3270
spec 214 1 1437
spec 213 0 3272
mp 1365 3273 1437
spec 97 1 1437
mp 97 3274 3275
intro 3276
gen 3277
mp 1367 3271 3278
intro 3279
= 128 17
imp 3281 89
all 3282
imp 3283 89
imp 108 692
imp 3284 3285
all 3286
spec 125 5 1437
spec 3287 1 3288
spec 123 127 3289
= 128 252
imp 3291 89
all 3292
imp 3293 89
= 1330 1203
imp 3295 89
all 3296
imp 3297 89
+ 1208 252
= 17 3299
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
imp 3298 3304
imp 3305 89
imp 3306 89
imp 2271 3307
imp 3308 89
imp 3309 89
imp 232 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
imp 2497 121
imp 3318 3319
imp 3294 3320
imp 1720 3321
= 1273 569
imp 3323 89
all 3324
imp 3325 89
= 619 1653
imp 3327 89
all 3328
imp 3329 89
+ 1658 127
= 17 3331
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
imp 3330 3336
imp 3337 89
imp 3338 89
imp 1650 3339
imp 3340 89
imp 3341 89
imp 232 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 2146 108
imp 3350 3351
imp 3326 3352
imp 1836 3353
all 3354
= 1599 112
imp 3356 89
all 3357
imp 3358 89
= 619 1747
imp 3360 89
all 3361
imp 3362 89
+ 1752 127
= 17 3364
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
imp 3363 3369
imp 3370 89
imp 3371 89
imp 1744 3372
imp 3373 89
imp 3374 89
imp 232 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
imp 3383 2884
imp 3359 3384
imp 1953 3385
all 3386
all 3387
spec 2925 17 2926
spec 3388 112 3389
spec 3355 5 3390
spec 3322 1 3391
mp 1643 3392 2933
mp 3075 3393 1437
mp 2701 3394 1437
mp 1325 3395 1437
mp 108 3290 3396
mp 1329 3397 1437
intro 3398
mp 1334 3399 3009
intro 3400
mp 1329 3401 3017
intro 3402
mp 1337 3403 3025
intro 3404
mp 1325 3405 3033
intro 3406
mp 1340 3407 1437
mp 3083 1437 3408
intro 3409
gen 3410
mp 1342 2661 3411
intro 3412
dne 3413
intro 3414
intro 3415
intro 3416
intro 3417
intro 3418
gen 3419
gen 3420
gen 3421
gen 3422
gen 3423
mp 1361 3280 3424
intro 3425
= 311 5
imp 3427 89
all 3428
imp 3429 89
imp 192 121
imp 3430 3431
spec 969 5 1437
spec 3432 1 3433
= 1273 127
imp 3435 89
all 3436
imp 3437 89
imp 1647 1298
all 3439
all 3440
= 1330 1653
imp 3442 89
all 3443
imp 3444 89
+ 1658 252
= 17 3446
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
imp 3445 3451
imp 3452 89
imp 3453 89
imp 3441 3454
imp 3455 89
imp 3456 89
imp 232 3457
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 1325 3430
imp 3465 3466
imp 3438 3467
= 1599 252
imp 3469 89
all 3470
imp 3471 89
imp 1724 1462
all 3473
all 3474
imp 3475 3372
imp 3476 89
imp 3477 89
imp 232 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 2497 966
imp 3486 3487
imp 3472 3488
all 3489
= 1628 112
imp 3491 89
all 3492
imp 3493 89
imp 1840 1570
all 3495
all 3496
= 619 1863
imp 3498 89
all 3499
imp 3500 89
+ 1868 127
= 17 3502
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
imp 3501 3507
imp 3508 89
imp 3509 89
imp 3497 3510
imp 3511 89
imp 3512 89
imp 232 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 1812 966
imp 3521 3522
imp 3494 3523
all 3524
all 3525
imp 2330 1217
imp 3527 89
imp 3528 89
imp 232 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 2883 966
imp 3537 3538
imp 132 3539
all 3540
all 3541
all 3542
spec 1249 127 1437
spec 3543 112 3544
spec 3526 17 3545
spec 3490 5 3546
spec 3468 1 3547
mp 132 3548 1437
mp 1228 3549 1437
mp 1242 3550 1437
mp 966 3434 3551
imp 302 2415
spec 189 0 1437
spec 3553 1 3554
imp 1325 302
mp 1259 2570 1437
spec 2569 17 3557
spec 3556 1 3558
mp 1242 3559 1437
mp 302 3555 3560
subst 3157 1 0 1437 3239
mp 2414 3561 3562
intro 3563
mp 192 3552 3564
intro 3565
intro 3566
intro 3567
intro 3568
gen 3569
gen 3570
gen 3571
gen 3572
gen 3573
mp 1268 3426 3574
intro 3575
imp 1041 302
all 3577
imp 1252 3578
all 3579
imp 1013 302
all 3581
ind 1252
imp 236 830
all 3584
all 3585
imp 3586 1002
imp 3587 89
imp 3588 89
imp 232 3589
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3597 1014
spec 1016 5 1437
spec 3598 1 3599
mp 1013 3600 1437
subst 3157 1 51 3601 3239
spec 92 51 1437
subst 302 51 1 3602 3603
intro 3604
gen 3605
mp 3582 3583 3606
= 169 1651
imp 3608 89
all 3609
imp 3610 89
imp 3611 920
all 3612
all 3613
s 620
* 3615 5
s 3616
= 722 3617
imp 3618 89
all 3619
imp 3620 89
* 1 3617
+ 3622 112
= 17 3623
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
imp 3621 3628
imp 3629 89
imp 3630 89
imp 3614 3631
imp 3632 89
imp 3633 89
imp 232 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 1201 1314
imp 3643 89
imp 3644 89
imp 232 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
* 1 127
= 5 3654
imp 3655 89
imp 3653 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3642 3661
imp 850 1133
all 3663
all 3664
imp 3665 1030
imp 3666 89
imp 3667 89
imp 232 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
= 5 2686
imp 3677 89
imp 2245 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3676 3683
all 3684
spec 1086 17 1437
spec 3685 5 3686
spec 3662 1 3687
mp 1041 3688 1437
= 1 17
mp 1077 1437 1437
intro 3691
intro 3692
mp 1079 1437 3693
intro 3694
dne 3695
refl 5
law 3697
subst 3690 5 1076 3696 3698
spec 309 1 1437
spec 308 112 3700
imp 3653 302
spec 3702 1 1437
mp 1075 1437 1437
intro 3704
intro 3705
mp 1079 1437 3706
intro 3707
dne 3708
mp 1075 3703 3709
mp 302 3701 3710
mp 417 3711 1437
subst 302 1076 5 3699 3712
mp 298 1437 3713
intro 3714
gen 3715
mp 1082 3689 3716
intro 3717
dne 3718
intro 3719
gen 3720
intro 3721
gen 3722
mp 3580 3607 3723
intro 3724
gen 3725
mp 1255 3576 3726
intro 3727
* 127 1
= 3729 112
imp 3730 89
all 3731
imp 3732 89
* 252 1
= 3734 5
imp 3735 89
all 3736
imp 3737 89
imp 2486 3454
imp 3739 89
imp 3740 89
imp 232 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
* 569 112
s 3750
+ 3751 1
= 3752 1653
imp 3753 89
all 3754
imp 3755 89
+ 1658 3750
= 17 3757
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
imp 3756 3762
imp 3763 89
imp 3764 89
imp 2486 3765
imp 3766 89
imp 3767 89
imp 232 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
* 576 127
s 3777
+ 3778 1
= 3779 1747
imp 3780 89
all 3781
imp 3782 89
+ 1752 3777
= 17 3784
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
imp 3783 3789
imp 3790 89
imp 3791 89
imp 2135 3792
imp 3793 89
imp 3794 89
imp 232 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
* 127 5
= 3804 1
imp 2146 3805
imp 3803 3806
imp 1840 1741
all 3808
all 3809
imp 3810 3510
imp 3811 89
imp 3812 89
imp 232 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 3810 1877
imp 3822 89
imp 3823 89
imp 232 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 3832 104
imp 3821 3833
all 3834
imp 2907 1100
imp 3836 89
imp 3837 89
imp 232 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
imp 2918 104
imp 3846 3847
all 3848
all 3849
spec 1116 569 1437
spec 3850 127 3851
spec 3835 311 3852
spec 3807 17 3853
imp 568 1570
all 3855
all 3856
= 3779 3193
imp 3858 89
all 3859
imp 3860 89
+ 3198 3777
= 17 3862
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 3861 3867
imp 3868 89
imp 3869 89
imp 3857 3870
imp 3871 89
imp 3872 89
imp 232 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
+ 1446 576
= 169 3882
imp 3883 89
all 3884
imp 3885 89
imp 3886 1570
all 3887
all 3888
* 576 112
s 3890
+ 3891 1
+ 780 252
s 3893
* 3894 5
s 3895
= 3892 3896
imp 3897 89
all 3898
imp 3899 89
* 1 3896
+ 3901 3890
= 17 3902
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
imp 3900 3907
imp 3908 89
imp 3909 89
imp 3889 3910
imp 3911 89
imp 3912 89
imp 232 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 1812 3921
+ 1554 569
= 169 3923
imp 3924 89
all 3925
imp 3926 89
imp 3927 1741
all 3928
all 3929
* 747 112
s 3931
+ 3932 1
+ 1282 127
s 3934
* 3935 5
s 3936
= 3933 3937
imp 3938 89
all 3939
imp 3940 89
* 1 3937
+ 3942 3931
= 17 3943
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
imp 3941 3948
imp 3949 89
imp 3950 89
imp 3930 3951
imp 3952 89
imp 3953 89
imp 232 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 1928 3962
all 3963
= 2283 1747
imp 3965 89
all 3966
imp 3967 89
+ 1752 569
= 17 3969
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
imp 3968 3974
imp 3975 89
imp 3976 89
imp 3475 3977
imp 3978 89
imp 3979 89
imp 232 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 3497 1877
imp 3989 89
imp 3990 89
imp 232 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
+ 1725 569
= 169 4000
imp 4001 89
all 4002
imp 4003 89
imp 4004 1857
all 4005
all 4006
+ 1446 127
s 4008
* 4009 5
s 4010
= 1158 4011
imp 4012 89
all 4013
imp 4014 89
* 1 4011
+ 4016 1156
= 17 4017
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
imp 4015 4022
imp 4023 89
imp 4024 89
imp 4007 4025
imp 4026 89
imp 4027 89
imp 232 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
imp 2025 4036
all 4037
all 4038
imp 3999 4039
imp 1152 1970
all 4041
all 4042
imp 4043 1176
imp 4044 89
imp 4045 89
imp 232 4046
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
imp 2107 4054
all 4055
all 4056
imp 1928 4057
all 4058
spec 1193 569 1437
spec 4059 252 4060
spec 4040 112 4061
mp 3988 4062 1437
spec 3964 5 4063
spec 3922 1 4064
mp 1476 4065 1437
subst 3881 532 127 1437 4066
mp 3776 3854 4067
mp 3749 4068 1437
= 311 311
= 3729 3804
imp 4071 89
spec 4072 1 1437
refl 311
law 4074
mp 4070 4073 4075
intro 4076
subst 3738 311 17 4069 4077
mp 3733 1437 4078
intro 4079
gen 4080
mp 1553 1589 4081
intro 4082
dne 4083
mp 315 1437 4084
intro 4085
gen 4086
mp 131 1437 4087
intro 4088
dne 4089
intro 4090
intro 4091
intro 4092
gen 4093
gen 4094
gen 4095
gen 4096
gen 4097
mp 1250 3728 4098
intro 4099
+ 747 846
= 169 4101
imp 4102 89
all 4103
imp 4104 89
imp 4105 1133
all 4106
all 4107
+ 569 618
s 4109
* 4110 5
s 4111
= 1158 4112
imp 4113 89
all 4114
imp 4115 89
* 1 4112
+ 4117 1156
= 17 4118
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
imp 4116 4123
imp 4124 89
imp 4125 89
imp 4108 4126
imp 4127 89
imp 4128 89
imp 232 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 3676 4137
all 4138
imp 1189 4139
all 4140
imp 236 920
all 4142
all 4143
imp 4144 1002
imp 4145 89
imp 4146 89
imp 232 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
+ 576 0
= 169 4156
imp 4157 89
all 4158
imp 4159 89
imp 4160 920
all 4161
all 4162
* 127 112
s 4164
+ 4165 1
+ 252 0
s 4167
* 4168 5
s 4169
= 4166 4170
imp 4171 89
all 4172
imp 4173 89
* 1 4170
+ 4175 4164
= 17 4176
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
imp 4174 4181
imp 4182 89
imp 4183 89
imp 4163 4184
imp 4185 89
imp 4186 89
imp 232 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4155 4195
all 4196
ind 1189
+ 747 0
= 169 4199
imp 4200 89
all 4201
imp 4202 89
imp 4203 1133
all 4204
all 4205
+ 569 0
s 4207
* 4208 5
s 4209
= 722 4210
imp 4211 89
all 4212
imp 4213 89
* 1 4210
+ 4215 112
= 17 4216
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
imp 4214 4221
imp 4222 89
imp 4223 89
imp 4206 4224
imp 4225 89
imp 4226 89
imp 232 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
= 1 69
= 70 17
imp 3171 1014
spec 1016 112 1437
spec 4238 1 4239
mp 4155 4240 1437
subst 3157 1 51 4241 3239
spec 53 5 1437
subst 4237 51 1 4242 4243
refl 59
law 4245
subst 4236 59 5 4244 4246
imp 568 1133
all 4248
all 4249
= 1330 3193
imp 4251 89
all 4252
imp 4253 89
+ 3198 252
= 17 4255
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
imp 4254 4260
imp 4261 89
imp 4262 89
imp 4250 4263
imp 4264 89
imp 4265 89
imp 232 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
+ 17 0
+ 112 0
= 1 4276
add0 17
law 4278
refl 4275
law 4280
subst 4277 4275 17 4279 4281
subst 4274 17 4275 4282 1437
subst 4235 5 59 4247 4283
intro 4284
gen 4285
mp 4197 4198 4286
imp 3611 1298
all 4288
all 4289
imp 4290 3631
imp 4291 89
imp 4292 89
imp 232 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
* 1 569
= 5 4302
imp 4303 89
imp 2282 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 4301 4309
imp 850 1462
all 4311
all 4312
imp 4313 1030
imp 4314 89
imp 4315 89
imp 232 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
* 1 576
= 5 4325
imp 4326 89
imp 1812 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 4324 4332
all 4333
spec 1086 127 1437
spec 4334 5 4335
spec 4310 1 4336
mp 3676 4337 1437
+ 780 1651
= 169 4339
imp 4340 89
all 4341
imp 4342 89
imp 4343 1298
all 4344
all 4345
* 569 127
s 4347
+ 4348 1
+ 576 620
s 4350
* 4351 5
s 4352
= 4349 4353
imp 4354 89
all 4355
imp 4356 89
* 1 4353
+ 4358 4347
= 17 4359
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
imp 4357 4364
imp 4365 89
imp 4366 89
imp 4346 4367
imp 4368 89
imp 4369 89
imp 232 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
+ 1282 1745
= 169 4379
imp 4380 89
all 4381
imp 4382 89
imp 4383 1462
all 4384
all 4385
s 4101
* 4387 5
s 4388
= 722 4389
imp 4390 89
all 4391
imp 4392 89
* 1 4389
+ 4394 112
= 17 4395
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 4393 4400
imp 4401 89
imp 4402 89
imp 4386 4403
imp 4404 89
imp 4405 89
imp 232 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
* 311 252
* 3804 569
= 4416 1
* 112 2686
* 127 971
= 4419 3729
subst 3690 5 2686 1437 3698
refl 4418
law 4422
subst 4420 2686 5 4421 4423
* 1 854
= 1 4419
= 4419 1
* 1076 252
* 935 1
* 5 3729
= 4429 4430
spec 86 1 1437
spec 85 112 4432
spec 4431 252 4433
= 4416 4302
= 3729 3654
spec 66 112 1437
spec 4436 1 4437
refl 4415
law 4439
subst 4435 311 1076 4438 4440
= 1 4416
* 3804 1
* 127 59
= 4443 4444
* 252 5
* 4446 1
* 252 59
= 4447 4448
all 4449
spec 86 112 1437
spec 4450 1 4451
spec 4445 252 4452
subst 4442 4415 4418 4453 4440
subst 4427 4415 4428 4441 4454
subst 4427 4428 4425 4434 4455
subst 4426 4418 4425 4456 4423
subst 4417 4428 4425 4434 4441
subst 4417 4425 4418 4457 4458
subst 4417 4418 148 4424 4459
imp 568 1462
all 4461
all 4462
* 3777 780
s 4464
+ 4465 1
= 4466 3193
imp 4467 89
all 4468
imp 4469 89
+ 3198 4464
= 17 4471
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
imp 4470 4476
imp 4477 89
imp 4478 89
imp 4463 4479
imp 4480 89
imp 4481 89
imp 232 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
s 133
+ 127 168
+ 252 112
s 4493
= 4494 1
+ 17 127
+ 51 4496
+ 252 356
= 1 4498
= 4498 1
+ 51 17
+ 127 4501
+ 51 112
+ 252 4503
= 4504 1
+ 51 133
+ 51 4493
= 4507 289
+ 1 252
= 1273 4509
spec 15 127 1437
spec 4510 17 4511
refl 4506
law 4513
subst 4508 133 4496 4512 4514
+ 252 289
+ 51 1273
= 4516 4517
+ 569 8
+ 5 1599
= 4519 4520
all 4521
spec 34 127 1437
spec 4522 51 4523
spec 4518 17 4524
subst 4505 4506 4497 4515 4525
= 4498 1273
= 356 1
+ 17 51
+ 1 112
= 113 4530
spec 15 17 1437
spec 4531 51 4532
+ 112 51
= 1 4534
= 4534 1
s 4275
s 4276
= 4538 193
refl 4537
law 4540
subst 4539 4275 17 4279 4541
addS 17 0
law 4543
subst 4536 4537 168 4542 4544
refl 4529
law 4546
subst 4535 4529 168 4545 4547
subst 4528 4529 4501 4533 4548
refl 4492
law 4550
subst 4527 168 4501 4549 4551
subst 4500 4502 4497 4526 4552
subst 4499 4492 4497 4553 4551
+ 4496 51
+ 112 252
+ 4556 51
= 4557 1
+ 51 127
+ 17 4559
+ 112 289
+ 51 113
= 4561 4562
+ 127 8
+ 5 128
= 4564 4565
all 4566
spec 34 17 1437
spec 4567 51 4568
spec 4563 127 4569
+ 127 51
+ 17 4571
+ 252 51
+ 112 4573
= 4574 113
spec 4510 51 4511
refl 4572
law 4577
subst 4575 4571 4559 4576 4578
+ 4556 1
+ 112 1273
= 4580 4581
+ 127 5
+ 4583 1
= 4584 4564
all 4585
spec 23 17 1437
spec 4586 127 4587
spec 4582 51 4588
subst 4558 4572 4560 4579 4589
subst 4558 4560 4497 4570 4590
s 4496
= 1 4557
+ 4496 0
s 4594
+ 4556 0
s 4596
= 4597 193
add0 4496
law 4599
refl 4595
law 4601
subst 4598 4594 4496 4600 4602
addS 4496 0
law 4604
subst 4558 4595 4592 4603 4605
refl 4555
law 4607
subst 4593 4555 4592 4606 4608
= 4494 193
refl 4491
law 4611
subst 4610 133 4496 4512 4612
subst 4495 4592 4555 4609 4613
subst 4495 4555 4497 4591 4614
subst 4495 4497 4492 4554 4615
+ 780 576
= 169 4617
imp 4618 89
all 4619
imp 4620 89
imp 4621 1298
all 4622
all 4623
+ 576 252
s 4625
* 4626 5
s 4627
= 3752 4628
imp 4629 89
all 4630
imp 4631 89
* 1 4628
+ 4633 3750
= 17 4634
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
imp 4632 4639
imp 4640 89
imp 4641 89
imp 4624 4642
imp 4643 89
imp 4644 89
imp 232 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
+ 1282 747
= 169 4654
imp 4655 89
all 4656
imp 4657 89
imp 4658 1462
all 4659
all 4660
s 1148
* 4662 5
s 4663
= 722 4664
imp 4665 89
all 4666
imp 4667 89
* 1 4664
+ 4669 112
= 17 4670
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
imp 4668 4675
imp 4676 89
imp 4677 89
imp 4661 4678
imp 4679 89
imp 4680 89
imp 232 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
s 4654
= 169 4690
imp 4691 89
all 4692
imp 4693 89
imp 4694 1462
all 4695
all 4696
s 4662
* 4698 5
s 4699
= 2938 4700
imp 4701 89
all 4702
imp 4703 89
* 1 4700
+ 4705 2936
= 17 4706
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
imp 4704 4711
imp 4712 89
imp 4713 89
imp 4697 4714
imp 4715 89
imp 4716 89
imp 232 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4689 4725
spec 2995 133 2996
spec 4726 311 4727
= 3892 4664
imp 4729 89
all 4730
imp 4731 89
+ 4669 3890
= 17 4733
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
imp 4732 4738
imp 4739 89
imp 4740 89
imp 4661 4741
imp 4742 89
imp 4743 89
imp 232 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
imp 2282 4752
spec 4753 1 1437
mp 2245 4754 1437
mp 4653 4728 4755
subst 4490 4491 4492 4616 4756
subst 4414 4415 148 4460 4757
intro 4758
mp 3677 1437 1437
intro 4760
intro 4761
mp 3679 1437 4762
intro 4763
dne 4764
mp 3677 4759 4765
intro 4766
mp 2245 1437 1437
intro 4768
intro 4769
mp 3679 1437 4770
intro 4771
dne 4772
mp 2245 4767 4773
intro 4774
mp 3680 4775 1437
mp 4378 1437 4776
intro 4777
gen 4778
mp 3682 4338 4779
intro 4780
dne 4781
intro 4782
gen 4783
intro 4784
gen 4785
mp 4141 4287 4786
intro 4787
gen 4788
gen 4789
gen 4790
mp 1194 4100 4791
intro 4792
= 619 3617
imp 4794 89
all 4795
imp 4796 89
+ 3622 127
= 17 4798
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
imp 4797 4803
imp 4804 89
imp 4805 89
imp 3614 4806
imp 4807 89
imp 4808 89
imp 232 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
imp 3642 104
imp 4817 4818
all 4819
all 4820
imp 1115 4821
all 4822
= 619 219
imp 4824 89
all 4825
imp 4826 89
+ 224 127
= 17 4828
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
imp 4827 4833
imp 4834 89
imp 4835 89
imp 3586 4836
imp 4837 89
imp 4838 89
imp 232 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 3597 104
imp 4847 4848
all 4849
all 4850
ind 1115
= 17 1
imp 4155 1014
spec 1016 17 1437
spec 4854 1 4855
mp 3597 4856 1437
subst 3157 1 51 4857 3239
spec 4854 5 4855
mp 4847 4859 1437
subst 4853 51 1 4858 4860
intro 4861
intro 4862
gen 4863
gen 4864
mp 4851 4852 4865
= 17 3654
imp 4867 89
imp 3653 4868
imp 4869 89
imp 4870 89
all 4871
imp 2705 1133
all 4873
all 4874
= 722 2714
imp 4876 89
all 4877
imp 4878 89
+ 2719 112
= 17 4880
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
imp 4879 4885
imp 4886 89
imp 4887 89
imp 4875 4888
imp 4889 89
imp 4890 89
imp 232 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 3441 1667
imp 4900 89
imp 4901 89
imp 232 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
all 4908
imp 4909 89
imp 4910 3678
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
imp 4899 4915
imp 850 1298
all 4917
all 4918
imp 4919 1030
imp 4920 89
imp 4921 89
imp 232 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 1045 1462
all 4931
all 4932
imp 4933 1064
imp 4934 89
imp 4935 89
imp 232 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 4944 4304
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
imp 4930 4949
all 4950
spec 1086 112 1437
spec 4951 17 4952
spec 4916 5 4953
mp 4817 4954 1437
= 17 2686
imp 4956 89
imp 4910 4957
imp 4958 89
imp 4959 89
all 4960
= 619 2714
imp 4962 89
all 4963
imp 4964 89
+ 2719 127
= 17 4966
imp 4967 89
all 4968
imp 4969 89
imp 4970 89
imp 4965 4971
imp 4972 89
imp 4973 89
imp 4875 4974
imp 4975 89
imp 4976 89
imp 232 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 2747 1298
all 4986
all 4987
= 722 2756
imp 4989 89
all 4990
imp 4991 89
+ 2761 112
= 17 4993
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
imp 4992 4998
imp 4999 89
imp 5000 89
imp 4988 5001
imp 5002 89
imp 5003 89
imp 232 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
imp 3475 1761
imp 5013 89
imp 5014 89
imp 232 5015
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
all 5021
imp 5022 89
imp 5023 4304
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
imp 5012 5028
spec 4334 112 4335
spec 5029 5 5030
mp 4985 5031 1437
= 112 17
= 127 1
* 17 569
= 5035 1
= 1 112
mp 4956 1437 1437
intro 5038
intro 5039
mp 4958 1437 5040
intro 5041
dne 5042
refl 17
law 5044
subst 5037 17 2686 5043 5045
= 5035 4302
imp 3441 3339
imp 5048 89
imp 5049 89
imp 232 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
= 1330 1747
imp 5059 89
all 5060
imp 5061 89
+ 1752 252
= 17 5063
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
imp 5062 5068
imp 5069 89
imp 5070 89
imp 3475 5071
imp 5072 89
imp 5073 89
imp 232 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
imp 5023 4853
imp 5082 5083
imp 3999 104
imp 3521 5085
all 5086
spec 5087 5 1437
spec 5084 1 5088
= 112 253
imp 5090 89
imp 5058 5091
mp 5058 1437 1437
intro 5093
intro 5094
mp 5092 1437 5095
intro 5096
dne 5097
mp 5058 5089 5098
mp 4910 1437 1437
intro 5100
intro 5101
mp 4958 1437 5102
intro 5103
dne 5104
mp 4910 5099 5105
refl 253
law 5107
subst 5047 5 1 5106 5108
subst 5036 2686 17 5046 5109
mp 5090 1437 1437
intro 5111
intro 5112
mp 5092 1437 5113
intro 5114
dne 5115
subst 5034 253 17 5110 5116
mp 5033 1437 5117
intro 5118
gen 5119
mp 4961 5032 5120
intro 5121
dne 5122
mp 37 1437 5123
intro 5124
gen 5125
mp 4872 4955 5126
intro 5127
dne 5128
intro 5129
intro 5130
gen 5131
gen 5132
intro 5133
gen 5134
mp 4823 4866 5135
gen 5136
mp 1117 4793 5137
intro 5138
imp 4872 89
= 112 2686
imp 5141 89
imp 4910 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
* 620 17
s 5148
= 7 5149
imp 5150 89
all 5151
imp 5152 89
* 1 5149
+ 5154 5
= 112 5155
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
imp 5153 5160
imp 5161 89
imp 5162 89
all 5163
= 252 244
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
imp 242 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
all 5174
spec 393 5 1437
spec 5175 1 5176
spec 391 112 5177
= 127 4302
imp 5179 89
imp 5023 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
spec 5183 1 1437
= 127 225
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
imp 223 5191
imp 5192 89
= 569 244
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
imp 242 5198
imp 5199 89
= 569 1125
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
imp 1124 5205
imp 5206 89
imp 5200 5207
imp 1198 5208
all 5209
all 5210
= 169 1203
imp 5212 89
all 5213
imp 5214 89
+ 1208 17
= 127 5216
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
imp 5215 5221
imp 5222 89
imp 5223 89
imp 5211 5224
imp 5225 89
imp 5226 89
imp 5193 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
spec 4908 17 1437
* 51 17
s 5234
= 217 5235
imp 5236 89
all 5237
imp 5238 89
* 1 5235
+ 5240 51
= 112 5241
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
imp 5239 5246
imp 5247 89
* 256 127
s 5249
= 907 5250
imp 5251 89
all 5252
imp 5253 89
* 1 5250
+ 5255 905
= 252 5256
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
imp 5254 5261
imp 5262 89
imp 804 5263
imp 1045 5264
all 5265
all 5266
imp 5267 5163
imp 5268 89
imp 5269 89
imp 5248 5270
imp 5271 89
spec 5230 5 1437
mp 5248 1437 1437
= 722 1745
imp 5275 89
all 5276
imp 5277 89
= 7 441
imp 5279 89
all 5280
imp 5281 89
* 1 441
+ 5283 5
= 569 5284
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
imp 5282 5289
imp 5290 89
s 356
* 5292 252
s 5293
= 1120 5294
imp 5295 89
all 5296
imp 5297 89
* 1 5294
+ 5299 1118
= 569 5300
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
imp 5298 5305
imp 5306 89
imp 5291 5307
imp 5278 5308
* 256 569
s 5310
= 1285 5311
imp 5312 89
all 5313
imp 5314 89
* 1 5311
+ 5316 1283
= 576 5317
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
imp 5315 5322
imp 5323 89
imp 585 5324
imp 2747 5325
all 5326
spec 5327 5 1437
spec 5309 1 5328
= 1628 1651
imp 5330 89
all 5331
imp 5332 89
= 722 747
imp 5334 89
all 5335
imp 5336 89
= 1709 5
imp 5338 89
all 5339
imp 5340 89
= 722 5
imp 5342 89
all 5343
imp 5344 89
imp 5341 5345
imp 5337 5346
imp 108 1381
imp 2320 5348
all 5349
spec 125 6 1437
spec 5350 569 5351
spec 5347 846 5352
mp 1045 5353 1437
spec 102 569 1437
mp 5333 5354 5355
mp 3611 5329 5356
mp 804 5357 1437
intro 5358
intro 5359
gen 5360
gen 5361
mp 5267 1437 5362
mp 5162 5363 1437
intro 5364
mp 5269 5274 5365
intro 5366
mp 5272 5273 5367
intro 5368
mp 5232 5233 5369
intro 5370
mp 4910 1437 5371
* 3615 17
s 5373
= 973 5374
imp 5375 89
all 5376
imp 5377 89
* 1 5374
+ 5379 971
= 112 5380
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
imp 5378 5385
imp 5386 89
= 619 5374
imp 5388 89
all 5389
imp 5390 89
+ 5379 127
= 112 5392
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
imp 5391 5397
imp 5398 89
* 2712 112
s 5400
= 1330 5401
imp 5402 89
all 5403
imp 5404 89
* 1 5401
+ 5406 252
= 127 5407
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
imp 5405 5412
imp 5413 89
= 7 5401
imp 5415 89
all 5416
imp 5417 89
+ 5406 5
= 127 5419
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
imp 5418 5424
imp 5425 89
imp 5426 5034
imp 5414 5427
* 2754 127
s 5429
= 169 5430
imp 5431 89
all 5432
imp 5433 89
* 1 5430
+ 5435 17
= 252 5436
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
imp 5434 5441
imp 5442 89
= 7 5430
imp 5444 89
all 5445
imp 5446 89
+ 5435 5
= 252 5448
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
imp 5447 5453
imp 5454 89
imp 5455 104
imp 5443 5456
all 5457
= 169 441
imp 5459 89
all 5460
imp 5461 89
+ 5283 17
= 569 5463
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
imp 5462 5468
imp 5469 89
imp 5291 104
imp 5470 5471
all 5472
all 5473
= 576 519
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
imp 517 5479
imp 5480 89
= 576 674
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
imp 673 5486
imp 5487 89
imp 5488 104
imp 5481 5489
all 5490
all 5491
all 5492
spec 687 17 1437
spec 5493 5 5494
spec 5474 618 5495
spec 5458 112 5496
spec 5428 2686 5497
mp 5399 5498 1437
= 1330 620
imp 5500 89
all 5501
imp 5502 89
= 2283 846
imp 5504 89
all 5505
imp 5506 89
* 846 112
s 5508
= 7 5509
imp 5510 89
all 5511
imp 5512 89
* 1 5509
+ 5514 5
= 127 5515
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
imp 5513 5520
imp 5521 89
= 817 5401
imp 5523 89
all 5524
imp 5525 89
+ 5406 815
= 127 5527
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
imp 5526 5532
imp 5533 89
imp 5522 5534
imp 5507 5535
imp 3611 5264
all 5537
spec 5538 127 1437
spec 5536 1 5539
spec 92 618 1437
mp 5503 5540 5541
mp 5162 5542 1437
mp 5387 5499 5543
mp 5141 5372 5544
intro 5545
mp 5144 5186 5546
intro 5547
mp 5185 1437 5548
intro 5549
gen 5550
mp 5164 5178 5551
intro 5552
dne 5553
intro 5554
mp 1029 1437 1437
intro 5556
intro 5557
mp 1031 1437 5558
intro 5559
dne 5560
mp 1029 5555 5561
intro 5562
mp 853 1437 1437
intro 5564
intro 5565
mp 1031 1437 5566
intro 5567
dne 5568
mp 853 5563 5569
intro 5570
mp 1032 1437 1437
intro 5572
intro 5573
mp 1034 1437 5574
intro 5575
dne 5576
mp 1032 5571 5577
intro 5578
mp 232 1437 1437
intro 5580
intro 5581
mp 1034 1437 5582
intro 5583
dne 5584
mp 232 5579 5585
intro 5586
mp 1035 5587 1437
mp 5147 1437 5588
intro 5589
gen 5590
mp 1037 1437 5591
intro 5592
dne 5593
mp 5140 1437 5594
intro 5595
gen 5596
mp 1040 1437 5597
intro 5598
dne 5599
intro 5600
gen 5601
gen 5602
gen 5603
mp 1087 5139 5604
intro 5605
= 5 51
= 619 5235
imp 5608 89
all 5609
imp 5610 89
+ 5240 127
= 112 5612
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
imp 5611 5617
imp 5618 89
= 7 5235
imp 5620 89
all 5621
imp 5622 89
+ 5240 5
= 112 5624
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
imp 5623 5629
imp 5630 89
= 112 1
imp 5631 5632
imp 5619 5633
* 51 112
s 5635
= 169 5636
imp 5637 89
all 5638
imp 5639 89
* 1 5636
+ 5641 17
= 127 5642
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
imp 5640 5647
imp 5648 89
= 7 5636
imp 5650 89
all 5651
imp 5652 89
+ 5641 5
= 127 5654
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
imp 5653 5659
imp 5660 89
imp 5661 104
imp 5649 5662
all 5663
= 569 519
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
imp 517 5669
imp 5670 89
= 569 674
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
imp 673 5676
imp 5677 89
imp 5678 104
imp 5671 5679
all 5680
all 5681
all 5682
spec 687 5 1437
spec 5683 1 5684
spec 685 0 5685
spec 5664 17 5686
spec 5634 51 5687
mp 1001 5688 1437
mp 232 5689 1437
intro 5690
mp 1001 1437 1437
intro 5692
intro 5693
mp 1003 1437 5694
intro 5695
dne 5696
mp 1001 5691 5697
intro 5698
mp 989 1437 1437
intro 5700
intro 5701
mp 1003 1437 5702
intro 5703
dne 5704
mp 989 5699 5705
intro 5706
mp 1004 1437 1437
intro 5708
intro 5709
mp 1006 1437 5710
intro 5711
dne 5712
mp 1004 5707 5713
intro 5714
mp 1006 1437 5582
intro 5716
dne 5717
mp 232 5715 5718
intro 5719
mp 1007 5720 1437
mp 1509 1437 5721
intro 5722
gen 5723
mp 1009 1437 5724
intro 5725
dne 5726
mp 5607 1437 5727
intro 5728
gen 5729
mp 1012 1437 5730
intro 5731
dne 5732
intro 5733
gen 5734
gen 5735
mp 1017 5606 5736
intro 5737
+ 148 1
= 5739 17
imp 5740 89
all 5741
imp 5742 89
= 113 148
imp 5744 89
all 5745
imp 5746 89
= 128 146
imp 5748 89
all 5749
imp 5750 89
= 147 5
imp 5752 89
all 5753
imp 5754 89
imp 5755 692
imp 5751 5756
= 1273 17
imp 5758 89
all 5759
imp 5760 89
= 1273 5
imp 5762 89
all 5763
imp 5764 89
imp 108 5765
imp 5761 5766
all 5767
spec 125 17 1437
spec 5768 70 5769
spec 5757 5 5770
= 128 3804
imp 5772 89
all 5773
imp 5774 89
imp 302 5775
spec 332 17 1437
spec 5776 1 5777
spec 2417 1 2418
mp 97 5779 3275
subst 191 0 1 1437 2423
mp 191 1437 5781
intro 5782
mp 2415 5780 5783
mp 302 5778 5784
mp 5747 5771 5785
= 148 1
imp 5787 5755
spec 110 70 1437
spec 5788 5 5789
mp 963 5790 1437
mp 5743 5786 5791
intro 5792
* 17 0
mul0 17
law 5795
= 148 311
refl 70
law 5798
subst 5797 1 0 1437 5799
subst 5787 5794 0 5796 5800
= 1 148
subst 5802 70 5 1437 5799
subst 4853 70 0 5801 5803
mp 903 1437 5804
intro 5805
mp 192 5793 5806
mp 117 1437 5807
intro 5808
gen 5809
mp 965 1437 5810
intro 5811
dne 5812
intro 5813
intro 5814
gen 5815
gen 5816
mp 970 5738 5817
intro 5818
mp 953 1437 1437
intro 5820
intro 5821
mp 955 1437 5822
intro 5823
dne 5824
mp 950 1437 1437
intro 5826
intro 5827
mp 952 5825 5828
intro 5829
dne 5830
mp 897 5831 1437
mp 298 5832 1437
intro 5833
intro 5834
intro 5835
gen 5836
gen 5837
gen 5838
mp 962 5819 5839
intro 5840
imp 1041 89
all 5842
imp 5843 89
imp 891 5844
all 5845
imp 1013 89
all 5847
imp 5848 89
ind 891
spec 5847 51 1437
spec 287 1 1437
mp 287 5851 5852
intro 5853
mp 5849 5850 5854
imp 3642 89
all 5856
imp 5857 89
* 1 17
spec 5856 5859 1437
* 112 569
s 5861
+ 5862 1
= 5863 3617
imp 5864 89
all 5865
imp 5866 89
+ 3622 5861
= 17 5868
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
imp 5867 5873
imp 5874 89
imp 5875 89
imp 3614 5876
imp 5877 89
imp 5878 89
imp 232 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
imp 1075 5887
* 112 576
s 5889
+ 5890 1
= 5891 859
imp 5892 89
all 5893
imp 5894 89
+ 864 5889
= 17 5896
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
imp 5895 5901
imp 5902 89
imp 5903 89
imp 3665 5904
imp 5905 89
imp 5906 89
imp 232 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
imp 1147 5915
all 5916
spec 887 17 1437
spec 5917 5 5918
spec 5888 1 5919
mp 845 5920 1437
mp 884 5860 5921
intro 5922
mp 5858 1437 5923
intro 5924
gen 5925
mp 890 1437 5926
intro 5927
dne 5928
intro 5929
gen 5930
mp 5846 5855 5931
gen 5932
mp 893 5841 5933
intro 5934
* 127 569
s 5936
+ 5937 1
= 5938 3617
imp 5939 89
all 5940
imp 5941 89
+ 3622 5936
= 17 5943
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
imp 5942 5948
imp 5949 89
imp 5950 89
imp 3614 5951
imp 5952 89
imp 5953 89
imp 232 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
* 252 576
s 5963
+ 5964 1
= 5965 2714
imp 5966 89
all 5967
imp 5968 89
+ 2719 5963
= 17 5970
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
imp 5969 5975
imp 5976 89
imp 5977 89
imp 4875 5978
imp 5979 89
imp 5980 89
imp 232 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
= 7 438
imp 5990 89
all 5991
imp 5992 89
* 1 438
+ 5994 5
= 569 5995
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
imp 5993 6000
imp 6001 89
imp 6002 251
imp 2705 6003
all 6004
all 6005
imp 6006 89
imp 5977 6007
imp 6008 89
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
all 6013
imp 585 251
imp 2747 6015
all 6016
all 6017
imp 6018 89
imp 5000 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
* 17 127
= 780 749
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
imp 746 6033
imp 6034 89
imp 6035 251
imp 740 6036
all 6037
all 6038
imp 6039 89
imp 736 6040
imp 6041 89
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
all 6046
imp 6047 89
all 6048
all 6049
spec 772 5 1437
spec 6050 1 6051
spec 770 356 6052
spec 6027 6028 6053
* 569 747
s 6055
+ 6056 1
= 6057 2756
imp 6058 89
all 6059
imp 6060 89
+ 2761 6055
= 17 6062
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
imp 6061 6067
imp 6068 89
imp 6069 89
imp 4988 6070
imp 6071 89
imp 6072 89
imp 232 6073
imp 6074 89
imp 6075 89
all 6076
imp 6077 89
imp 6078 89
all 6079
imp 6080 89
imp 2793 1462
all 6082
all 6083
* 576 780
s 6085
+ 6086 1
= 6087 2799
imp 6088 89
all 6089
imp 6090 89
+ 2804 6085
= 17 6092
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
imp 6091 6097
imp 6098 89
imp 6099 89
imp 6084 6100
imp 6101 89
imp 6102 89
imp 232 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
= 112 225
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
imp 223 6116
imp 6117 89
= 252 1290
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
imp 1289 6123
imp 6124 89
imp 5171 6125
imp 2747 6126
all 6127
all 6128
= 112 6062
imp 6130 89
all 6131
imp 6132 89
imp 6133 89
imp 6061 6134
imp 6135 89
imp 6136 89
imp 6129 6137
imp 6138 89
imp 6139 89
imp 6118 6140
imp 6141 89
imp 6142 89
all 6143
imp 6144 89
spec 6109 5 1437
spec 6143 1 1437
= 217 5636
imp 6148 89
all 6149
imp 6150 89
+ 5641 51
= 127 6152
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
imp 6151 6157
imp 6158 89
= 289 846
imp 6160 89
all 6161
imp 6162 89
= 289 1651
imp 6164 89
all 6165
imp 6166 89
* 51 127
s 6168
= 7 6169
imp 6170 89
all 6171
imp 6172 89
* 1 6169
+ 6174 5
= 252 6175
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
imp 6173 6180
imp 6181 89
imp 6182 5631
imp 6167 6183
spec 6005 0 1437
spec 6184 51 6185
spec 293 252 1437
mp 6163 6186 6187
mp 6159 6188 1437
mp 232 1437 6189
= 5 576
imp 6191 89
* 256 252
s 6193
= 1120 6194
imp 6195 89
all 6196
imp 6197 89
* 1 6194
+ 6199 1118
= 569 6200
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
imp 6198 6205
imp 6206 89
+ 256 1
= 6208 1745
imp 6209 89
all 6210
imp 6211 89
+ 5292 1
= 6213 1861
imp 6214 89
all 6215
imp 6216 89
* 5292 569
s 6218
= 7 6219
imp 6220 89
all 6221
imp 6222 89
* 1 6219
+ 6224 5
= 576 6225
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
imp 6223 6230
imp 6231 89
* 5292 127
s 6233
= 7 6234
imp 6235 89
all 6236
imp 6237 89
* 1 6234
+ 6239 5
= 252 6240
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
imp 6238 6245
imp 6246 89
imp 6232 6247
imp 6217 6248
* 1 747
imp 756 6002
imp 2793 6251
all 6252
spec 6253 6 1437
spec 6249 6250 6254
= 6213 6
imp 6256 89
all 6257
imp 6258 89
imp 5345 6259
spec 175 6 1437
spec 6260 576 6261
mp 1198 6262 1437
mp 6212 6255 6263
= 722 780
imp 6265 89
all 6266
imp 6267 89
* 356 569
s 6269
= 7 6270
imp 6271 89
all 6272
imp 6273 89
* 1 6270
+ 6275 5
= 576 6276
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
imp 6274 6281
imp 6282 89
= 1285 6219
imp 6284 89
all 6285
imp 6286 89
+ 6224 1283
= 576 6288
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
imp 6287 6293
imp 6294 89
imp 6283 6295
imp 6268 6296
* 256 576
s 6298
= 1449 6299
imp 6300 89
all 6301
imp 6302 89
* 1 6299
+ 6304 1447
= 747 6305
imp 6306 89
all 6307
imp 6308 89
imp 6309 89
imp 6303 6310
imp 6311 89
imp 756 6312
imp 1724 6313
all 6314
spec 6315 5 1437
spec 6297 1 6316
mp 1198 6317 1437
all 6253
imp 2838 790
all 6320
all 6321
= 722 1861
imp 6323 89
all 6324
imp 6325 89
imp 681 6283
imp 6326 6327
imp 6322 6328
s 1554
= 169 6330
imp 6331 89
all 6332
imp 6333 89
* 168 780
s 6335
= 7 6336
imp 6337 89
all 6338
imp 6339 89
* 1 6336
+ 6341 5
= 1282 6342
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
imp 6340 6347
imp 6348 89
imp 6349 756
imp 6334 6350
all 6351
all 6352
imp 6002 756
imp 2793 6354
imp 6353 6355
all 6356
* 168 1282
s 6358
= 7 6359
imp 6360 89
all 6361
imp 6362 89
* 1 6359
+ 6364 5
= 1446 6365
imp 6366 89
all 6367
imp 6368 89
imp 6369 89
imp 6363 6370
imp 6371 89
imp 6372 789
imp 568 6373
all 6374
all 6375
imp 585 789
imp 797 6377
imp 6376 6378
all 6379
all 6380
* 168 1446
s 6382
= 7 6383
imp 6384 89
all 6385
imp 6386 89
* 1 6383
+ 6388 5
= 1554 6389
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
imp 6387 6394
imp 6395 89
= 1282 578
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
imp 575 6401
imp 6402 89
imp 6396 6403
imp 568 6404
all 6405
all 6406
= 747 700
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
imp 698 6412
imp 6413 89
imp 6414 6349
imp 797 6415
imp 6407 6416
all 6417
all 6418
all 6419
* 168 1554
s 6421
= 7 6422
imp 6423 89
all 6424
imp 6425 89
* 1 6422
+ 6427 5
= 1725 6428
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
imp 6426 6433
imp 6434 89
imp 6435 585
imp 568 6436
all 6437
all 6438
imp 804 6372
imp 797 6440
imp 6439 6441
all 6442
all 6443
all 6444
all 6445
= 1841 782
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
imp 779 6451
imp 6452 89
imp 6453 585
imp 568 6454
all 6455
all 6456
= 1554 578
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
imp 575 6462
imp 6463 89
imp 804 6464
imp 797 6465
imp 6457 6466
all 6467
all 6468
all 6469
all 6470
all 6471
spec 813 252 1437
spec 6472 127 6473
spec 6446 112 6474
spec 6420 17 6475
spec 6381 1651 6476
spec 6357 5 6477
spec 6329 1 6478
mp 6319 6479 1437
mp 2705 6480 1437
mp 251 6481 1437
mp 6002 6318 6482
mp 6207 6264 6483
intro 6484
= 25 747
imp 6486 89
all 6487
imp 6488 89
imp 4853 89
imp 6490 5345
imp 121 6491
spec 210 5 1437
spec 6492 576 6493
imp 1624 121
spec 325 5 1437
spec 6495 576 6496
mp 2705 6497 1437
mp 6489 6494 6498
mp 6192 6499 1437
mp 1198 6485 6500
mp 1132 1437 6501
intro 6502
* 17 1282
s 6504
+ 6505 1
s 6
* 6507 127
s 6508
= 6506 6509
imp 6510 89
all 6511
imp 6512 89
* 1 6509
+ 6514 6504
= 252 6515
imp 6516 89
all 6517
imp 6518 89
imp 6519 89
imp 6513 6520
imp 6521 89
subst 3690 5 576 1437 3698
* 2842 127
s 6524
= 1285 6525
imp 6526 89
all 6527
imp 6528 89
* 1 6525
+ 6530 1283
= 252 6531
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
imp 6529 6536
imp 6537 89
* 1745 112
s 6539
= 7 6540
imp 6541 89
all 6542
imp 6543 89
* 1 6540
+ 6545 5
= 127 6546
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
imp 6544 6551
imp 6552 89
= 1683 6540
imp 6554 89
all 6555
imp 6556 89
+ 6545 576
= 127 6558
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
imp 6557 6563
imp 6564 89
* 1861 127
s 6566
= 1777 6567
imp 6568 89
all 6569
imp 6570 89
* 1 6567
+ 6572 747
= 252 6573
imp 6574 89
all 6575
imp 6576 89
imp 6577 89
imp 6571 6578
imp 6579 89
= 7 6567
imp 6581 89
all 6582
imp 6583 89
+ 6572 5
= 252 6585
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
imp 6584 6590
imp 6591 89
= 576 1
imp 6592 6593
imp 6580 6594
* 1989 252
s 6596
= 169 6597
imp 6598 89
all 6599
imp 6600 89
* 1 6597
+ 6602 17
= 569 6603
imp 6604 89
all 6605
imp 6606 89
imp 6607 89
imp 6601 6608
imp 6609 89
= 7 6597
imp 6611 89
all 6612
imp 6613 89
+ 6602 5
= 569 6615
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
imp 6614 6620
imp 6621 89
imp 6622 104
imp 6610 6623
all 6624
= 169 6270
imp 6626 89
all 6627
imp 6628 89
+ 6275 17
= 576 6630
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
imp 6629 6635
imp 6636 89
imp 6283 104
imp 6637 6638
all 6639
all 6640
= 747 519
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
imp 517 6646
imp 6647 89
= 747 674
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
imp 673 6653
imp 6654 89
imp 6655 104
imp 6648 6656
all 6657
all 6658
all 6659
spec 687 112 1437
spec 6660 17 6661
spec 6641 576 6662
spec 6625 569 6663
spec 6595 1 6664
* 1745 252
s 6666
= 1683 6667
imp 6668 89
all 6669
imp 6670 89
* 1 6667
+ 6672 576
= 569 6673
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
imp 6671 6678
imp 6679 89
= 1777 1745
imp 6681 89
all 6682
imp 6683 89
= 1893 1861
imp 6685 89
all 6686
imp 6687 89
* 1861 569
s 6689
= 7 6690
imp 6691 89
all 6692
imp 6693 89
* 1 6690
+ 6695 5
= 576 6696
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
imp 6694 6701
imp 6702 89
imp 6703 6592
imp 6688 6704
spec 6253 576 1437
spec 6705 569 6706
spec 92 1651 1437
mp 6684 6707 6708
mp 6680 6709 1437
mp 6565 6665 6710
= 169 482
imp 6712 89
all 6713
imp 6714 89
* 1 482
+ 6716 17
= 252 6717
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
imp 6715 6722
imp 6723 89
subst 6724 5 576 1437 1437
mp 6553 6711 6725
subst 6538 569 1 6726 1437
subst 6522 576 5 6523 6727
mp 1132 1437 6728
intro 6729
mp 6192 6503 6730
intro 6731
dne 6732
intro 6733
intro 6734
gen 6735
gen 6736
mp 4875 1437 6737
mp 5977 6738 1437
intro 6739
mp 5980 6190 6740
intro 6741
mp 5983 6147 6742
intro 6743
mp 6145 6146 6744
intro 6745
intro 6746
mp 6006 1437 1437
intro 6748
intro 6749
mp 6008 1437 6750
intro 6751
dne 6752
mp 6006 6747 6753
intro 6754
mp 5977 1437 1437
intro 6756
intro 6757
mp 6008 1437 6758
intro 6759
dne 6760
mp 5977 6755 6761
intro 6762
mp 6009 6763 1437
mp 6111 1437 6764
intro 6765
gen 6766
mp 6011 1437 6767
intro 6768
dne 6769
mp 6081 1437 6770
intro 6771
gen 6772
mp 6014 6054 6773
intro 6774
dne 6775
intro 6776
mp 736 1437 1437
intro 6778
intro 6779
mp 835 1437 6780
intro 6781
dne 6782
mp 736 6777 6783
intro 6784
mp 833 1437 1437
intro 6786
intro 6787
mp 835 1437 6788
intro 6789
dne 6790
mp 833 6785 6791
intro 6792
mp 836 1437 1437
intro 6794
intro 6795
mp 838 1437 6796
intro 6797
dne 6798
mp 836 6793 6799
intro 6800
mp 838 1437 5582
intro 6802
dne 6803
mp 232 6801 6804
intro 6805
mp 839 6806 1437
mp 5989 1437 6807
intro 6808
gen 6809
mp 841 1437 6810
intro 6811
dne 6812
mp 5962 1437 6813
intro 6814
gen 6815
mp 844 1437 6816
intro 6817
dne 6818
intro 6819
gen 6820
gen 6821
gen 6822
mp 888 5935 6823
intro 6824
* 356 576
s 6826
= 7 6827
imp 6828 89
all 6829
imp 6830 89
* 1 6827
+ 6832 5
= 747 6833
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
imp 6831 6838
imp 6839 89
imp 6840 89
all 6841
imp 789 89
all 6843
imp 6844 89
= 1282 244
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
imp 242 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
all 6855
spec 393 569 1437
spec 6856 252 6857
spec 6845 5 6858
= 169 6827
imp 6860 89
all 6861
imp 6862 89
+ 6832 17
= 747 6864
imp 6865 89
all 6866
imp 6867 89
imp 6868 89
imp 6863 6869
imp 6870 89
* 618 747
s 6872
= 7 6873
imp 6874 89
all 6875
imp 6876 89
* 1 6873
+ 6878 5
= 780 6879
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
imp 6877 6884
imp 6885 89
* 618 569
s 6887
= 169 6888
imp 6889 89
all 6890
imp 6891 89
* 1 6888
+ 6893 17
= 576 6894
imp 6895 89
all 6896
imp 6897 89
imp 6898 89
imp 6892 6899
imp 6900 89
= 7 6888
imp 6902 89
all 6903
imp 6904 89
+ 6893 5
= 576 6906
imp 6907 89
all 6908
imp 6909 89
imp 6910 89
imp 6905 6911
imp 6912 89
imp 6913 104
imp 6901 6914
* 620 576
s 6916
= 169 6917
imp 6918 89
all 6919
imp 6920 89
* 1 6917
+ 6922 17
= 747 6923
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
imp 6921 6928
imp 6929 89
= 7 6917
imp 6931 89
all 6932
imp 6933 89
+ 6922 5
= 747 6935
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
imp 6934 6940
imp 6941 89
imp 6942 104
imp 6930 6943
all 6944
* 356 747
s 6946
= 169 6947
imp 6948 89
all 6949
imp 6950 89
* 1 6947
+ 6952 17
= 780 6953
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
imp 6951 6958
imp 6959 89
= 7 6947
imp 6961 89
all 6962
imp 6963 89
+ 6952 5
= 780 6965
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
imp 6964 6970
imp 6971 89
imp 6972 104
imp 6960 6973
all 6974
all 6975
= 1282 519
imp 6977 89
all 6978
imp 6979 89
imp 6980 89
imp 517 6981
imp 6982 89
= 1282 674
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
imp 673 6988
imp 6989 89
imp 6990 104
imp 6983 6991
all 6992
all 6993
all 6994
spec 687 252 1437
spec 6995 127 6996
spec 6976 17 6997
spec 6945 1 6998
spec 6915 5 6999
imp 6886 6913
imp 1594 7001
imp 740 6350
all 7003
spec 7004 17 1437
spec 7002 1 7005
mp 2308 7006 1437
mp 6840 7007 1437
mp 5291 7000 7008
mp 5470 7009 1437
subst 6886 1 5 7010 1437
mp 6871 1437 7011
intro 7012
gen 7013
mp 6842 6859 7014
intro 7015
dne 7016
intro 7017
intro 7018
intro 7019
gen 7020
gen 7021
gen 7022
gen 7023
gen 7024
gen 7025
gen 7026
mp 814 6825 7027
intro 7028
imp 421 341
imp 302 7030
all 7031
+ 252 17
+ 7033 1
= 7034 5
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
imp 7032 7039
imp 7040 89
imp 7041 89
imp 302 7042
imp 7043 89
imp 7044 89
all 7045
+ 569 112
+ 7047 1
= 7048 5
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
imp 344 7053
imp 7054 89
imp 7055 89
imp 302 7056
imp 7057 89
imp 7058 89
all 7059
imp 7060 89
spec 354 113 1437
spec 7061 5 7062
imp 789 251
imp 1045 7064
all 7065
all 7066
imp 7067 89
imp 1099 7068
imp 7069 89
imp 7070 89
all 7071
imp 7072 89
imp 7073 89
all 7074
imp 7075 89
imp 756 707
imp 740 7077
all 7078
all 7079
imp 7080 89
all 7081
imp 1329 341
imp 302 7083
all 7084
imp 789 707
imp 1045 7086
all 7087
all 7088
imp 7089 89
all 7090
imp 7091 89
imp 1603 7092
imp 7085 7093
imp 302 7094
= 1628 5
imp 7096 89
all 7097
imp 7098 89
imp 6349 707
imp 568 7100
all 7101
all 7102
imp 7103 89
all 7104
imp 7105 89
imp 7099 7106
imp 344 7107
imp 302 7108
all 7109
= 1446 578
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
imp 575 7115
imp 7116 89
imp 7117 707
imp 568 7118
all 7119
all 7120
imp 7121 89
all 7122
imp 7123 89
imp 5341 7124
imp 344 7125
imp 302 7126
all 7127
all 7128
spec 720 127 1437
spec 7129 112 7130
spec 7110 17 7131
spec 7095 1 7132
mp 302 7133 1437
mp 7032 7134 1437
= 1273 7033
imp 7136 89
all 7137
imp 7138 89
= 1599 7047
imp 7140 89
all 7141
imp 7142 89
imp 7052 1603
imp 7143 7144
= 1628 17
imp 7146 89
all 7147
imp 7148 89
imp 108 7099
imp 7149 7150
all 7151
spec 125 127 1437
spec 7152 4583 7153
spec 7145 1 7154
= 4583 4583
spec 7137 5 1437
refl 4583
law 7158
mp 7156 7157 7159
intro 7160
mp 7139 7155 7161
mp 7038 7162 1437
mp 5765 7135 7163
imp 6349 251
imp 1198 7165
all 7166
all 7167
imp 7168 89
imp 3306 7169
imp 7170 89
imp 7171 89
all 7172
imp 7173 89
imp 7174 89
all 7175
imp 7176 89
* 620 112
s 7178
= 619 7179
imp 7180 89
all 7181
imp 7182 89
* 1 7179
+ 7184 127
= 5 7185
imp 7186 89
all 7187
imp 7188 89
imp 7189 89
imp 7183 7190
imp 7191 89
= 127 5995
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
imp 5993 7197
imp 7198 89
= 112 5995
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
imp 5993 7204
imp 7205 89
imp 7199 7206
imp 1045 7207
all 7208
all 7209
imp 7210 89
imp 7192 7211
imp 7212 89
imp 7213 89
all 7214
imp 1329 473
imp 302 7216
all 7217
imp 1480 554
imp 302 7219
all 7220
* 846 127
s 7222
= 169 7223
imp 7224 89
all 7225
imp 7226 89
* 1 7223
+ 7228 17
= 5 7229
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
imp 7227 7234
imp 7235 89
= 252 578
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
imp 575 7241
imp 7242 89
imp 7243 592
imp 1198 7244
all 7245
all 7246
imp 7247 89
imp 7236 7248
imp 7249 89
imp 7250 89
all 7251
imp 7252 89
imp 337 7253
imp 7221 7254
imp 550 7255
imp 337 425
imp 302 7257
all 7258
= 5 5463
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
imp 5462 7264
imp 7265 89
= 569 749
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
imp 746 7271
imp 7272 89
= 112 749
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
imp 746 7278
imp 7279 89
imp 7273 7280
imp 568 7281
all 7282
all 7283
imp 7284 89
imp 7266 7285
imp 7286 89
imp 7287 89
all 7288
imp 7289 89
imp 421 7290
imp 7259 7291
imp 417 7292
all 7293
spec 608 1 1437
spec 607 5 7295
spec 7294 112 7296
spec 7256 17 7297
mp 298 7298 1437
mp 7218 7299 1437
= 7048 17
imp 7301 89
all 7302
imp 7303 89
= 113 7047
imp 7305 89
all 7306
imp 7307 89
+ 576 127
= 128 7309
imp 7310 89
all 7311
imp 7312 89
+ 7309 1
= 7314 5
imp 7315 89
all 7316
imp 7317 89
imp 7318 692
imp 7313 7319
spec 5768 7033 5769
spec 7320 5 7321
+ 17 252
= 7323 7033
spec 7306 252 1437
spec 4531 252 4532
mp 7324 7325 7326
intro 7327
mp 7308 7322 7328
mp 7304 7329 1437
mp 117 7300 7330
= 2283 1653
imp 7332 89
all 7333
imp 7334 89
+ 1658 569
= 17 7336
imp 7337 89
all 7338
imp 7339 89
imp 7340 89
imp 7335 7341
imp 7342 89
imp 6372 251
imp 1647 7344
all 7345
all 7346
imp 7347 89
imp 7343 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
all 7354
imp 7355 89
spec 7354 1 1437
imp 789 7206
imp 1045 7358
all 7359
all 7360
imp 7361 89
imp 7192 7362
imp 7363 89
spec 7172 17 1437
mp 7192 1437 1437
= 252 6276
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
imp 6274 7371
imp 7372 89
= 127 6276
imp 7374 89
all 7375
imp 7376 89
imp 7377 89
imp 6274 7378
imp 7379 89
imp 7373 7380
imp 5337 7381
= 252 749
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
imp 746 7387
imp 7388 89
imp 7273 7389
imp 1647 7390
all 7391
spec 7392 5 1437
spec 7382 1 7393
mp 1045 7394 1437
* 356 780
s 7396
= 7 7397
imp 7398 89
all 7399
imp 7400 89
* 1 7397
+ 7402 5
= 1282 7403
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
imp 7401 7408
imp 7409 89
imp 7410 7373
imp 5337 7411
imp 6372 7273
imp 1647 7413
all 7414
spec 7415 5 1437
spec 7412 1 7416
mp 1045 7417 1437
mp 789 7418 1437
mp 7199 7395 7419
intro 7420
intro 7421
gen 7422
gen 7423
mp 7361 7366 7424
intro 7425
mp 7364 7365 7426
intro 7427
mp 7174 7357 7428
intro 7429
intro 7430
mp 7210 1437 1437
intro 7432
intro 7433
mp 7212 1437 7434
intro 7435
dne 7436
mp 7210 7431 7437
intro 7438
intro 7366
intro 7440
mp 7212 1437 7441
intro 7442
dne 7443
mp 7192 7439 7444
intro 7445
mp 7213 7446 1437
mp 7356 1437 7447
intro 7448
gen 7449
mp 7215 7331 7450
intro 7451
dne 7452
mp 7177 1437 7453
intro 7454
gen 7455
mp 7082 7164 7456
intro 7457
dne 7458
intro 7459
mp 7038 1437 1437
intro 7461
intro 7462
mp 7040 1437 7463
intro 7464
dne 7465
mp 7038 7460 7466
intro 7467
mp 7032 1437 1437
intro 7469
intro 7470
mp 7040 1437 7471
intro 7472
dne 7473
mp 7032 7468 7474
intro 7475
mp 7041 1437 1437
intro 7477
intro 7478
mp 7043 1437 7479
intro 7480
dne 7481
mp 7041 7476 7482
intro 7483
mp 302 1437 1437
intro 7485
intro 7486
mp 7043 1437 7487
intro 7488
dne 7489
mp 302 7484 7490
intro 7491
mp 7044 7492 1437
mp 7076 1437 7493
intro 7494
gen 7495
mp 7046 7063 7496
intro 7497
dne 7498
gen 7499
gen 7500
gen 7501
gen 7502
mp 773 7029 7503
intro 7504
= 169 127
imp 7506 89
all 7507
imp 7508 89
imp 756 7206
imp 7509 7510
all 7511
all 7512
imp 7513 89
all 7514
imp 7515 89
imp 337 7516
all 7517
= 25 17
imp 7519 89
all 7520
imp 7521 89
spec 7517 5 1437
spec 92 5 1437
mp 7522 7523 7524
intro 7525
= 169 618
imp 7527 89
all 7528
imp 7529 89
imp 7530 7510
all 7531
all 7532
imp 7533 89
all 7534
imp 7535 89
imp 480 7536
imp 7517 7537
all 7538
= 2 17
imp 7540 89
all 7541
imp 7542 89
imp 236 708
all 7544
all 7545
imp 7546 89
all 7547
imp 7548 89
imp 7543 7549
ind 7517
= 0 244
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
imp 242 7556
imp 7557 89
imp 6002 7558
imp 236 7559
all 7560
all 7561
spec 7547 0 1437
= 169 17
imp 7564 89
all 7565
imp 7566 89
spec 181 5 1437
= 722 0
imp 7569 89
all 7570
imp 7571 89
imp 97 5345
imp 7572 7573
spec 5350 0 5351
spec 7574 5 7575
mp 236 7576 1437
spec 97 5 1437
mp 7543 7577 7578
mp 7567 7568 7579
intro 7580
dne 7581
intro 7582
intro 7583
gen 7584
gen 7585
mp 7562 7563 7586
intro 7587
intro 7588
mp 7550 7551 7589
mp 337 1437 1437
= 169 620
imp 7592 89
all 7593
imp 7594 89
imp 789 592
imp 7595 7596
all 7597
all 7598
imp 7599 89
all 7600
imp 7601 89
imp 6283 89
all 7603
imp 756 89
all 7605
imp 7606 89
= 780 244
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
imp 242 7612
imp 7613 89
imp 7614 89
all 7615
imp 7616 89
all 7617
spec 393 252 1437
spec 7618 127 7619
spec 7607 5 7620
imp 6349 7280
imp 850 7622
all 7623
all 7624
imp 7625 89
all 7626
imp 7627 89
* 618 252
s 7629
= 169 7630
imp 7631 89
all 7632
imp 7633 89
* 1 7630
+ 7635 17
= 5 7636
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
imp 7634 7641
imp 7642 89
imp 7389 7280
imp 740 7644
all 7645
all 7646
imp 7647 89
imp 7643 7648
imp 7649 89
imp 7650 89
all 7651
= 59 569
imp 7653 89
all 7654
imp 7655 89
imp 1329 7656
imp 302 7657
all 7658
* 620 569
s 7660
= 169 7661
imp 7662 89
all 7663
imp 7664 89
* 1 7661
+ 7666 17
= 5 7667
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
imp 7665 7672
imp 7673 89
= 569 782
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
imp 779 7679
imp 7680 89
= 112 782
imp 7682 89
all 7683
imp 7684 89
imp 7685 89
imp 779 7686
imp 7687 89
imp 7681 7688
imp 1045 7689
all 7690
all 7691
imp 7692 89
imp 7674 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
imp 1329 7698
imp 7659 7699
imp 1259 7700
= 59 576
imp 7702 89
all 7703
imp 7704 89
imp 337 7705
imp 302 7706
all 7707
= 5 6864
imp 7709 89
all 7710
imp 7711 89
imp 7712 89
imp 6863 7713
imp 7714 89
= 576 6342
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
imp 6340 7720
imp 7721 89
= 112 6342
imp 7723 89
all 7724
imp 7725 89
imp 7726 89
imp 6340 7727
imp 7728 89
imp 7722 7729
imp 568 7730
all 7731
all 7732
imp 7733 89
imp 7715 7734
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
imp 1480 7739
imp 7708 7740
imp 1643 7741
all 7742
= 747 578
imp 7744 89
all 7745
imp 7746 89
imp 7747 89
imp 575 7748
imp 7749 89
imp 7750 592
imp 568 7751
all 7752
all 7753
imp 7754 89
imp 564 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
imp 337 7760
imp 557 7761
imp 550 7762
all 7763
all 7764
spec 608 5 1437
spec 7765 112 7766
spec 7743 17 7767
spec 7701 1 7768
mp 417 7769 1437
imp 1682 7656
imp 302 7771
spec 7772 1 1437
mp 302 7773 1437
= 128 569
imp 7775 89
all 7776
imp 7777 89
imp 5765 108
imp 3083 7779
spec 125 1 1437
spec 124 112 7781
spec 7780 252 7782
mp 421 7783 1437
mp 7778 7784 1437
mp 1480 7774 7785
intro 7786
intro 7787
gen 7788
mp 428 7770 7789
= 1628 127
imp 7791 89
all 7792
imp 7793 89
imp 5341 108
imp 6489 7795
spec 124 569 7781
spec 7796 112 7797
* 618 576
s 7799
= 7 7800
imp 7801 89
all 7802
imp 7803 89
* 1 7800
+ 7805 5
= 747 7806
imp 7807 89
all 7808
imp 7809 89
imp 7810 89
imp 7804 7811
imp 7812 89
imp 7813 1776
imp 789 1892
all 7815
imp 6852 1988
all 7817
all 7818
spec 613 569 1437
spec 7819 252 7820
spec 7816 17 7821
spec 7814 1 7822
mp 6283 7823 1437
mp 1682 7798 7824
mp 7794 7825 1437
mp 421 7790 7826
imp 6372 7688
imp 3611 7828
all 7829
all 7830
imp 7831 89
all 7832
imp 7833 89
spec 7832 1 1437
= 5 252
imp 7836 89
= 722 576
imp 7838 89
all 7839
imp 7840 89
= 569 6965
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
imp 6964 7846
imp 7847 89
= 127 6965
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
imp 6964 7853
imp 7854 89
imp 7848 7855
imp 7841 7856
= 252 6342
imp 7858 89
all 7859
imp 7860 89
imp 7861 89
imp 6340 7862
imp 7863 89
imp 7722 7864
imp 1198 7865
all 7866
spec 7867 5 1437
spec 7857 1 7868
mp 740 7869 1437
* 356 1282
s 7871
= 7 7872
imp 7873 89
all 7874
imp 7875 89
* 1 7872
+ 7877 5
= 1446 7878
imp 7879 89
all 7880
imp 7881 89
imp 7882 89
imp 7876 7883
imp 7884 89
imp 7885 7848
imp 7841 7886
imp 6396 7722
imp 1198 7888
all 7889
spec 7890 5 1437
spec 7887 1 7891
mp 740 7892 1437
mp 6349 7893 1437
mp 7389 7870 7894
intro 7895
spec 6492 252 6493
spec 6495 252 6496
mp 850 7898 1437
mp 1932 7897 7899
mp 7837 7900 1437
mp 740 7896 7901
mp 7280 1437 7902
intro 7903
* 6 747
s 7905
= 169 7906
imp 7907 89
all 7908
imp 7909 89
* 1 7906
+ 7911 17
= 127 7912
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
imp 7910 7917
imp 7918 89
subst 3690 5 252 1437 3698
* 846 780
s 7921
= 7 7922
imp 7923 89
all 7924
imp 7925 89
* 1 7922
+ 7927 5
= 1282 7928
imp 7929 89
all 7930
imp 7931 89
imp 7932 89
imp 7926 7933
imp 7934 89
* 1651 747
s 7936
= 7 7937
imp 7938 89
all 7939
imp 7940 89
* 1 7937
+ 7942 5
= 127 7943
imp 7944 89
all 7945
imp 7946 89
imp 7947 89
imp 7941 7948
imp 7949 89
= 619 7922
imp 7951 89
all 7952
imp 7953 89
+ 7927 127
= 1282 7955
imp 7956 89
all 7957
imp 7958 89
imp 7959 89
imp 7954 7960
imp 7961 89
* 1651 1282
s 7963
= 1330 7964
imp 7965 89
all 7966
imp 7967 89
* 1 7964
+ 7969 252
= 1446 7970
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
imp 7968 7975
imp 7976 89
= 7 7964
imp 7978 89
all 7979
imp 7980 89
+ 7969 5
= 1446 7982
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
imp 7981 7987
imp 7988 89
imp 7989 5034
imp 7977 7990
* 1745 1446
s 7992
= 169 7993
imp 7994 89
all 7995
imp 7996 89
* 1 7993
+ 7998 17
= 1554 7999
imp 8000 89
all 8001
imp 8002 89
imp 8003 89
imp 7997 8004
imp 8005 89
= 7 7993
imp 8007 89
all 8008
imp 8009 89
+ 7998 5
= 1554 8011
imp 8012 89
all 8013
imp 8014 89
imp 8015 89
imp 8010 8016
imp 8017 89
imp 8018 104
imp 8006 8019
all 8020
* 356 1554
s 8022
= 169 8023
imp 8024 89
all 8025
imp 8026 89
* 1 8023
+ 8028 17
= 1725 8029
imp 8030 89
all 8031
imp 8032 89
imp 8033 89
imp 8027 8034
imp 8035 89
= 7 8023
imp 8037 89
all 8038
imp 8039 89
+ 8028 5
= 1725 8041
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
imp 8040 8046
imp 8047 89
imp 8048 104
imp 8036 8049
all 8050
all 8051
= 1841 519
imp 8053 89
all 8054
imp 8055 89
imp 8056 89
imp 517 8057
imp 8058 89
= 1841 674
imp 8060 89
all 8061
imp 8062 89
imp 8063 89
imp 673 8064
imp 8065 89
imp 8066 104
imp 8059 8067
all 8068
all 8069
all 8070
spec 687 780 1437
spec 8071 747 8072
spec 8052 252 8073
spec 8021 112 8074
spec 7991 1 8075
mp 7962 8076 1437
mp 7935 8077 1437
subst 7950 112 1 8078 1437
intro 8079
* 6 1282
s 8081
= 169 8082
imp 8083 89
all 8084
imp 8085 89
* 1 8082
+ 8087 17
= 1446 8088
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
imp 8086 8093
imp 8094 89
= 1 569
refl 252
law 8097
subst 8096 252 5 7920 8098
subst 8095 5 252 8099 1437
mp 7935 8080 8100
subst 7919 252 5 7920 8101
mp 7280 1437 8102
intro 8103
mp 7837 7904 8104
intro 8105
dne 8106
intro 8107
intro 8108
gen 8109
gen 8110
mp 7625 7835 8111
intro 8112
intro 8113
mp 7647 1437 1437
intro 8115
intro 8116
mp 7649 1437 8117
intro 8118
dne 8119
mp 7647 8114 8120
intro 8121
mp 7643 1437 1437
intro 8123
intro 8124
mp 7649 1437 8125
intro 8126
dne 8127
mp 7643 8122 8128
intro 8129
mp 7650 8130 1437
mp 7834 1437 8131
intro 8132
gen 8133
mp 7652 7827 8134
intro 8135
dne 8136
mp 7628 1437 8137
intro 8138
gen 8139
mp 7604 7621 8140
intro 8141
dne 8142
mp 7602 1437 8143
intro 8144
gen 8145
mp 7515 7591 8146
intro 8147
dne 8148
intro 8149
= 25 168
imp 8151 89
all 8152
imp 8153 89
imp 186 108
imp 8154 8155
spec 124 193 7781
spec 8156 17 8157
spec 102 1 1437
mp 102 8158 8159
mp 480 8160 1437
mp 337 8150 8161
intro 8162
intro 8163
gen 8164
mp 7539 7590 8165
mp 7518 7526 8166
intro 8167
intro 8168
intro 8169
gen 8170
gen 8171
gen 8172
gen 8173
mp 721 7505 8174
intro 8175
+ 527 5
= 8177 252
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
imp 673 8182
imp 8183 89
+ 527 17
= 8185 252
imp 8186 89
all 8187
imp 8188 89
imp 8189 89
imp 517 8190
imp 8191 89
= 722 7630
imp 8193 89
all 8194
imp 8195 89
* 7630 1
+ 8197 112
= 8198 569
imp 8199 89
all 8200
imp 8201 89
imp 8202 89
imp 8196 8203
imp 8204 89
= 7 7630
imp 8206 89
all 8207
imp 8208 89
+ 8197 5
= 8210 569
imp 8211 89
all 8212
imp 8213 89
imp 8214 89
imp 8209 8215
imp 8216 89
imp 8217 4853
imp 8205 8218
* 7661 1
+ 8220 17
= 8221 576
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
imp 7665 8226
imp 8227 89
= 7 7661
imp 8229 89
all 8230
imp 8231 89
+ 8220 5
= 8233 576
imp 8234 89
all 8235
imp 8236 89
imp 8237 89
imp 8232 8238
imp 8239 89
imp 8240 104
imp 8228 8241
all 8242
= 644 747
imp 8244 89
all 8245
imp 8246 89
imp 8247 89
imp 643 8248
imp 8249 89
= 362 747
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
imp 360 8255
imp 8256 89
imp 8257 104
imp 8250 8258
all 8259
all 8260
spec 663 127 1437
spec 8261 237 8262
spec 8243 5 8263
spec 8219 1 8264
+ 7635 5
= 569 8266
imp 8267 89
all 8268
imp 8269 89
imp 8270 89
imp 8209 8271
imp 8272 89
imp 8273 8217
* 571 1
+ 8275 5
= 8276 576
imp 8277 89
all 8278
imp 8279 89
imp 8280 89
imp 575 8281
imp 8282 89
imp 585 8283
all 8284
= 747 244
imp 8286 89
all 8287
imp 8288 89
imp 8289 89
imp 242 8290
imp 8291 89
= 376 747
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
imp 242 8297
imp 8298 89
imp 8292 8299
all 8300
all 8301
spec 668 127 1437
spec 8302 112 8303
spec 8285 17 8304
spec 8274 5 8305
mp 526 8306 1437
mp 8192 8265 8307
spec 8274 1 8305
mp 681 8309 1437
mp 8184 8308 8310
intro 8311
intro 8312
gen 8313
gen 8314
gen 8315
gen 8316
gen 8317
mp 688 8176 8318
intro 8319
mp 242 1437 1437
intro 8321
intro 8322
mp 250 1437 8323
intro 8324
dne 8325
mp 242 1437 8326
mp 248 1437 1437
intro 8328
intro 8329
mp 250 1437 8330
intro 8331
dne 8332
spec 8187 1 1437
* 485 5
+ 8335 17
= 8336 1
subst 1613 127 244 1437 1615
= 8336 42
= 527 518
spec 66 238 1437
spec 8340 1 8341
refl 376
law 8343
subst 8339 375 243 8342 8344
subst 8337 244 127 8338 8345
mp 377 8334 8346
intro 8347
mp 8189 1437 8348
intro 8349
gen 8350
mp 247 8333 8351
intro 8352
dne 8353
mp 380 8327 8354
intro 8355
intro 8356
gen 8357
gen 8358
gen 8359
gen 8360
mp 669 8320 8361
intro 8362
imp 630 89
all 8364
+ 625 17
= 626 8366
+ 1 127
= 8368 4530
= 127 112
imp 8369 8370
= 4509 13
= 252 5
imp 8372 8373
all 8374
spec 46 112 1437
spec 8375 17 8376
spec 8371 625 8377
+ 5148 127
= 8379 1
= 569 1
* 620 1
+ 8382 112
+ 5148 112
= 8383 8384
imp 337 4853
imp 121 8386
spec 214 5 1437
spec 8387 1 8388
= 722 620
imp 8390 89
all 8391
imp 8392 89
= 619 846
imp 8394 89
all 8395
imp 8396 89
+ 1049 112
= 8398 569
+ 8382 127
= 8400 569
imp 8401 204
imp 8399 8402
imp 8397 8403
= 1330 1651
imp 8405 89
all 8406
imp 8407 89
+ 1202 127
= 8409 576
* 846 1
+ 8411 252
= 8412 576
imp 8413 204
imp 8410 8414
imp 8408 8415
all 8416
= 2283 1745
imp 8418 89
all 8419
imp 8420 89
+ 1652 252
= 8422 747
* 1651 1
+ 8424 17
= 8425 747
imp 8426 204
imp 8423 8427
imp 8421 8428
all 8429
all 8430
= 619 1861
imp 8432 89
all 8433
imp 8434 89
+ 1746 112
= 8436 780
* 1745 1
+ 8438 17
= 8439 780
imp 8440 204
imp 8437 8441
imp 8435 8442
all 8443
all 8444
all 8445
= 626 1282
= 629 1282
imp 8448 204
imp 8447 8449
imp 624 8450
all 8451
all 8452
all 8453
all 8454
spec 638 252 1437
spec 8455 127 8456
spec 8446 17 8457
spec 8431 112 8458
spec 8417 1 8459
spec 8404 5 8460
mp 8393 8461 1437
mp 630 8462 1437
mp 627 8463 1437
mp 108 8389 8464
= 1330 846
imp 8466 89
all 8467
imp 8468 89
= 8379 569
= 8383 569
imp 8471 337
imp 8470 8472
imp 8469 8473
= 2283 1651
imp 8475 89
all 8476
imp 8477 89
+ 1202 252
= 8479 576
+ 8411 127
= 8481 576
imp 8482 204
imp 8480 8483
imp 8478 8484
all 8485
= 1683 1745
imp 8487 89
all 8488
imp 8489 89
+ 1652 569
= 8491 747
imp 8492 8427
imp 8490 8493
all 8494
all 8495
spec 8446 112 8457
spec 8496 17 8497
spec 8486 5 8498
spec 8474 1 8499
mp 624 8500 1437
mp 627 8501 1437
mp 630 8502 1437
mp 204 8465 8503
subst 3690 5 1 8504 3698
subst 3157 1 5 8505 3239
refl 8366
law 8507
subst 8385 5 1 8506 8508
= 1 8398
refl 629
law 8511
subst 8510 629 252 1437 8512
subst 8381 629 8366 8509 8513
subst 8380 252 8366 8514 1437
mp 8367 8378 8515
mp 5033 1437 8516
intro 8517
gen 8518
mp 8365 1437 8519
intro 8520
dne 8521
mp 37 1437 8522
intro 8523
gen 8524
mp 647 1437 8525
intro 8526
dne 8527
intro 8528
mp 655 1437 1437
intro 8530
intro 8531
mp 657 1437 8532
intro 8533
dne 8534
mp 655 8529 8535
intro 8536
mp 360 1437 1437
intro 8538
intro 8539
mp 657 1437 8540
intro 8541
dne 8542
mp 360 8537 8543
intro 8544
mp 658 8545 1437
intro 8546
mp 648 1437 1437
intro 8548
intro 8549
mp 650 1437 8550
intro 8551
dne 8552
mp 648 8547 8553
intro 8554
mp 643 1437 1437
intro 8556
intro 8557
mp 650 1437 8558
intro 8559
dne 8560
mp 643 8555 8561
intro 8562
mp 651 8563 1437
intro 8564
intro 8565
gen 8566
gen 8567
gen 8568
gen 8569
mp 664 8363 8570
intro 8571
s 8379
+ 8573 1
= 8574 8379
imp 8575 89
all 8576
imp 8577 89
spec 181 626 1437
+ 8398 1
= 8580 8379
imp 8581 89
all 8582
imp 8583 89
= 8574 8398
imp 8585 89
all 8586
imp 8587 89
+ 5508 252
s 8589
+ 8590 1
* 846 17
+ 8592 127
= 8591 8593
imp 8594 89
all 8595
imp 8596 89
+ 8593 1
= 8598 5
imp 8599 89
all 8600
imp 8601 89
= 8591 5
imp 8603 89
all 8604
imp 8605 89
imp 8602 8606
imp 8597 8607
* 1651 127
+ 8609 569
s 8610
+ 8611 1
= 8612 17
imp 8613 89
all 8614
imp 8615 89
= 8612 5
imp 8617 89
all 8618
imp 8619 89
imp 108 8620
imp 8616 8621
all 8622
s 626
spec 125 8624 1437
spec 8623 629 8625
spec 8608 626 8626
+ 5148 620
+ 8628 1
= 8629 8398
imp 8630 89
all 8631
imp 8632 89
= 8574 8628
imp 8634 89
all 8635
imp 8636 89
+ 5508 846
= 8591 8638
imp 8639 89
all 8640
imp 8641 89
+ 8638 1
= 8643 5
imp 8644 89
all 8645
imp 8646 89
imp 8647 8606
imp 8642 8648
+ 625 618
spec 8623 8650 8625
spec 8649 629 8651
+ 5148 618
+ 8653 1
= 8654 8628
imp 8655 89
all 8656
imp 8657 89
= 8574 8653
imp 8659 89
all 8660
imp 8661 89
+ 5508 620
= 8591 8663
imp 8664 89
all 8665
imp 8666 89
+ 8663 1
= 8668 5
imp 8669 89
all 8670
imp 8671 89
imp 8672 8606
imp 8667 8673
+ 625 356
spec 8623 8675 8625
spec 8674 8650 8676
= 8624 8675
= 8573 1
imp 8679 8606
spec 110 8624 1437
spec 8680 8675 8681
= 1 8653
addS 625 112
law 8684
refl 8675
law 8686
subst 8683 8675 8624 8685 8687
mp 8678 8682 8688
mp 8662 8677 8689
+ 5148 1
= 8691 5148
imp 8692 89
all 8693
imp 8694 89
+ 5508 1
= 8696 5508
imp 8697 89
all 8698
imp 8699 89
+ 5508 5
= 8668 8701
imp 8702 89
all 8703
imp 8704 89
imp 1491 8705
imp 8700 8706
+ 8609 1
= 8708 8609
imp 8709 89
all 8710
imp 8711 89
+ 8609 17
+ 8713 1
+ 8609 5
= 8714 8715
imp 8716 89
all 8717
imp 8718 89
imp 108 8719
imp 8712 8720
all 8721
+ 6666 1
= 8723 112
imp 8724 89
all 8725
imp 8726 89
+ 6666 17
+ 8728 1
= 8729 135
imp 8730 89
all 8731
imp 8732 89
imp 108 8733
imp 8727 8734
all 8735
all 8736
spec 144 625 1437
spec 8737 625 8738
spec 8722 356 8739
spec 8707 618 8740
spec 92 625 1437
mp 8695 8741 8742
mp 624 8743 1437
mp 8658 8690 8744
mp 8637 8652 8745
+ 1049 1
= 8747 8398
imp 8748 89
all 8749
imp 8750 89
= 8629 1049
imp 8752 89
all 8753
imp 8754 89
= 8643 8592
imp 8756 89
all 8757
imp 8758 89
+ 8592 1
= 8760 5
imp 8761 89
all 8762
imp 8763 89
imp 8764 8647
imp 8759 8765
+ 8609 1651
+ 8767 1
= 8768 17
imp 8769 89
all 8770
imp 8771 89
= 8768 5
imp 8773 89
all 8774
imp 8775 89
imp 108 8776
imp 8772 8777
all 8778
spec 125 8650 1437
spec 8779 628 8780
spec 8766 629 8781
* 620 168
+ 8783 1
= 8784 1049
imp 8785 89
all 8786
imp 8787 89
= 8629 8783
imp 8789 89
all 8790
imp 8791 89
* 846 356
= 8643 8793
imp 8794 89
all 8795
imp 8796 89
+ 8793 1
= 8798 5
imp 8799 89
all 8800
imp 8801 89
imp 8802 8647
imp 8797 8803
* 618 6
spec 8779 8805 8780
spec 8804 628 8806
= 8650 8805
= 8628 1
imp 8809 8647
spec 110 8650 1437
spec 8810 8805 8811
= 1 8783
mulS 618 5
law 8814
refl 8805
law 8816
subst 8813 8805 8650 8815 8817
mp 8808 8812 8818
mp 8792 8807 8819
= 8798 1202
imp 8821 89
all 8822
imp 8823 89
imp 5345 8824
imp 5507 8825
= 1683 1651
imp 8827 89
all 8828
imp 8829 89
* 1651 17
+ 8831 1
= 8832 1652
imp 8833 89
all 8834
imp 8835 89
imp 108 8836
imp 8830 8837
all 8838
= 1777 112
imp 8840 89
all 8841
imp 8842 89
* 1745 17
+ 8844 1
= 8845 148
imp 8846 89
all 8847
imp 8848 89
imp 108 8849
imp 8843 8850
all 8851
all 8852
spec 157 618 1437
spec 8853 618 8854
spec 8839 6 8855
spec 8826 1 8856
mp 5503 8857 5541
mp 186 8858 1437
mp 8788 8820 8859
mp 8755 8782 8860
= 629 629
spec 8749 17 1437
mp 8862 8863 8512
intro 8864
mp 8751 8861 8865
mp 8633 8746 8866
mp 8588 8627 8867
= 629 626
= 8398 1
imp 8870 8602
spec 110 629 1437
spec 8871 626 8872
= 1 8379
refl 626
law 8875
subst 8874 626 252 1437 8876
subst 8870 252 626 8877 1437
mp 8869 8873 8878
mp 8584 8868 8879
mp 8578 8579 8880
intro 8881
mp 186 8882 3058
intro 8883
dne 8884
intro 8885
intro 8886
intro 8887
gen 8888
gen 8889
gen 8890
gen 8891
gen 8892
gen 8893
mp 639 8572 8894
intro 8895
imp 3157 89
spec 210 1 1437
spec 209 5 8898
imp 345 337
spec 206 5 1437
spec 8900 1 8901
mp 200 8902 1437
mp 204 8899 8903
imp 4853 121
spec 110 5 1437
spec 8905 1 8906
subst 3157 1 5 1437 3239
mp 104 8907 8908
mp 108 1437 8909
intro 8910
mp 8897 8904 8911
intro 8912
gen 8913
gen 8914
mp 617 8896 8915
intro 8916
+ 5 243
= 8918 127
spec 3081 243 1437
* 5 485
+ 17 8921
= 8922 1
= 25 42
spec 15 5 1437
spec 8924 243 8925
subst 8923 244 127 8338 8926
mp 8919 8920 8927
intro 8928
mp 3083 1437 8929
intro 8930
gen 8931
mp 247 8333 8932
intro 8933
dne 8934
intro 8935
gen 8936
gen 8937
gen 8938
gen 8939
mp 614 8917 8940
intro 8941
= 7 127
imp 8943 89
all 8944
imp 8945 89
* 6 252
s 8947
* 8948 1
* 7630 17
s 8950
= 8949 8951
imp 8952 89
all 8953
imp 8954 89
imp 8946 8955
all 8956
imp 8957 89
all 8958
imp 204 425
imp 302 8960
all 8961
* 6 569
s 8963
* 8964 1
* 6270 17
s 8966
= 8965 8967
imp 8968 89
all 8969
imp 8970 89
imp 480 8971
all 8972
imp 8973 89
all 8974
imp 8975 89
imp 8962 8976
imp 417 8977
spec 499 17 1437
spec 8978 5 8979
mp 550 8980 1437
mp 557 8981 1437
+ 7635 112
= 5 8983
imp 8984 89
all 8985
imp 8986 89
imp 8987 89
imp 8196 8988
imp 8989 89
imp 756 7280
imp 740 8991
all 8992
all 8993
imp 8994 89
imp 8990 8995
imp 8996 89
imp 8997 89
all 8998
imp 8999 89
s 8335
* 484 252
+ 9002 17
* 9001 9003
+ 252 9004
= 9005 519
imp 9006 89
all 9007
imp 9008 89
imp 9009 89
imp 517 9010
imp 9011 89
* 7661 112
s 9013
* 7660 576
+ 9015 127
* 9014 9016
+ 576 9017
= 9018 578
imp 9019 89
all 9020
imp 9021 89
imp 9022 89
imp 575 9023
imp 9024 89
imp 585 9025
imp 568 9026
all 9027
all 9028
imp 9029 89
imp 9012 9030
imp 9031 89
s 375
* 237 127
+ 9034 5
* 9033 9035
+ 127 9036
spec 8998 9037 1437
= 25 484
imp 9039 89
all 9040
imp 9041 89
spec 1625 237 1626
= 128 484
imp 9044 89
all 9045
imp 9046 89
imp 5765 121
imp 1816 9048
spec 3287 112 3288
spec 9049 237 9050
mp 1620 9051 1437
+ 6168 1
= 9053 484
imp 9054 89
all 9055
imp 9056 89
= 128 6168
imp 9058 89
all 9059
imp 9060 89
* 51 252
= 1273 9062
imp 9063 89
all 9064
imp 9065 89
+ 9062 1
= 9067 5
imp 9068 89
all 9069
imp 9070 89
imp 9071 5765
imp 9066 9072
= 1599 17
imp 9074 89
all 9075
imp 9076 89
imp 108 1603
imp 9077 9078
all 9079
spec 125 112 1437
spec 9080 5635 9081
spec 9073 237 9082
= 112 5635
imp 5034 5765
spec 110 112 1437
spec 9085 5635 9086
= 1 6168
spec 56 112 1437
refl 5635
law 9090
subst 9088 5635 112 9089 9091
mp 9084 9087 9092
mp 9061 9083 9093
= 128 127
imp 9095 89
all 9096
imp 9097 89
= 289 356
imp 9099 89
all 9100
imp 9101 89
= 289 618
imp 9103 89
all 9104
imp 9105 89
= 9067 625
imp 9107 89
all 9108
imp 9109 89
imp 5765 9110
imp 9106 9111
= 289 620
imp 9113 89
all 9114
imp 9115 89
+ 5234 1
= 9117 1049
imp 9118 89
all 9119
imp 9120 89
imp 108 9121
imp 9116 9122
all 9123
= 9117 148
imp 9125 89
all 9126
imp 9127 89
imp 108 9128
imp 550 9129
all 9130
all 9131
spec 157 51 1437
spec 9132 168 9133
spec 9124 112 9134
spec 9112 112 9135
spec 293 17 1437
mp 9102 9136 9137
spec 92 112 1437
mp 9098 9138 9139
mp 9057 9094 9140
mp 9047 9052 9141
mp 9042 9043 9142
mp 517 1437 9143
* 1 9035
+ 9145 127
* 9146 238
+ 9147 5
= 9037 9148
spec 9007 9146 1437
s 527
* 9151 9003
+ 252 9152
* 1 9003
+ 9154 252
* 9155 485
+ 9156 17
= 9153 9157
s 8197
* 7629 569
+ 9160 5
* 9159 9161
+ 569 9162
* 1 9161
+ 9164 569
* 9165 7630
+ 9166 5
= 9163 9167
all 9168
s 8220
* 7660 17
+ 9171 5
* 9170 9172
+ 17 9173
* 1 9172
+ 9175 17
* 9176 7661
+ 9177 5
= 9174 9178
all 9179
all 9180
spec 512 237 1437
spec 9181 127 9182
spec 9169 5 9183
spec 9158 1 9184
mp 9149 9150 9185
intro 9186
mp 9009 9144 9187
intro 9188
mp 9012 1437 9189
= 8275 9017
imp 9191 89
all 9192
imp 9193 89
* 6827 1
= 9195 5
imp 9196 89
all 9197
imp 9198 89
+ 747 5
= 9200 6864
imp 9201 89
all 9202
imp 9203 89
imp 9204 89
imp 6863 9205
imp 9206 89
imp 9199 9207
imp 6871 9208
+ 9160 112
* 8951 9210
= 169 6873
imp 9212 89
all 9213
imp 9214 89
+ 6878 17
= 780 9216
imp 9217 89
all 9218
imp 9219 89
imp 9220 89
imp 9215 9221
imp 9222 89
* 6873 1
= 9224 5
imp 9225 89
all 9226
imp 9227 89
+ 780 5
= 9229 9216
imp 9230 89
all 9231
imp 9232 89
imp 9233 89
imp 9215 9234
imp 9235 89
imp 9228 9236
imp 9223 9237
all 9238
= 169 7397
imp 9240 89
all 9241
imp 9242 89
+ 7402 17
= 1282 9244
imp 9245 89
all 9246
imp 9247 89
imp 9248 89
imp 9243 9249
imp 9250 89
* 7397 1
= 9252 5
imp 9253 89
all 9254
imp 9255 89
+ 1282 5
= 9257 9244
imp 9258 89
all 9259
imp 9260 89
imp 9261 89
imp 9243 9262
imp 9263 89
imp 9256 9264
imp 9251 9265
all 9266
all 9267
= 1446 519
imp 9269 89
all 9270
imp 9271 89
imp 9272 89
imp 517 9273
imp 9274 89
+ 1446 5
= 9276 519
imp 9277 89
all 9278
imp 9279 89
imp 9280 89
imp 517 9281
imp 9282 89
imp 531 9283
imp 9275 9284
all 9285
all 9286
all 9287
spec 545 569 1437
spec 9288 252 9289
spec 9268 5 9290
spec 9239 1 9291
spec 9209 9211 9292
mp 585 9293 1437
= 8275 9014
imp 9295 89
all 9296
imp 9297 89
* 846 576
s 9299
* 9300 127
s 9301
= 9195 9302
imp 9303 89
all 9304
imp 9305 89
* 9302 5
= 9195 9307
imp 9308 89
all 9309
imp 9310 89
imp 9306 9311
= 9224 17
imp 9313 89
all 9314
imp 9315 89
= 9224 69
imp 9317 89
all 9318
imp 9319 89
imp 9316 9320
all 9321
spec 322 8948 1437
spec 9322 8951 9323
spec 9312 9210 9324
* 6 576
s 9326
* 9327 1
= 9328 9302
imp 9329 89
all 9330
imp 9331 89
imp 3145 9332
spec 9333 5 1437
mp 568 9334 1437
mp 9298 9325 9335
mp 9194 9294 9336
intro 9337
intro 9338
gen 9339
gen 9340
mp 9029 9190 9341
intro 9342
mp 9032 9038 9343
intro 9344
mp 9000 1437 9345
intro 9346
gen 9347
mp 8959 8982 9348
intro 9349
dne 9350
intro 9351
intro 9352
intro 9353
gen 9354
gen 9355
gen 9356
gen 9357
mp 609 8942 9358
intro 9359
mp 517 1437 1437
intro 9361
intro 9362
mp 525 1437 9363
intro 9364
dne 9365
mp 517 1437 9366
mp 523 1437 1437
intro 9368
intro 9369
mp 525 1437 9370
intro 9371
dne 9372
+ 569 17
= 9374 8983
imp 9375 89
all 9376
imp 9377 89
= 8197 17
imp 9379 89
all 9380
+ 576 112
+ 7666 127
= 9382 9383
imp 9384 89
all 9385
imp 9386 89
* 8 7630
+ 9388 112
= 9374 9389
spec 9385 8 1437
* 18 7661
+ 9392 127
= 4530 9393
* 5 7630
+ 9395 112
= 1 576
refl 569
law 9398
subst 9397 569 9396 1437 9399
* 17 7661
+ 9401 127
+ 9402 1
= 9403 9393
* 7661 5
= 1 9405
refl 8197
law 9407
subst 9406 8197 17 1437 9408
subst 5037 17 8197 9409 5045
+ 9402 9405
= 9411 1
* 127 252
* 1 9413
* 5 9413
+ 253 112
+ 9415 9416
+ 5 9417
+ 2686 9418
+ 9414 9419
+ 1 9420
= 1 9393
= 9393 1
+ 9415 253
+ 5 9424
+ 2686 9425
+ 9414 9426
+ 1 9427
+ 9428 112
* 252 569
* 5 9430
* 17 9430
+ 9432 5035
+ 17 9433
+ 971 9434
+ 9431 9435
+ 5 9436
+ 9437 127
= 9438 1
+ 9427 112
+ 1 9440
+ 9436 127
+ 5 9442
= 9443 8
= 9442 1
+ 9426 112
+ 9414 9446
+ 9435 127
+ 9431 9448
+ 9431 1
= 9449 9450
= 9448 1
+ 9425 112
+ 2686 9453
+ 9434 127
+ 971 9455
= 9456 2662
= 9455 1
+ 9424 112
+ 5 9459
+ 9433 127
+ 17 9461
= 9462 25
+ 9433 1
+ 5035 1
+ 9432 9465
= 9464 9466
* 569 576
* 112 9468
+ 9469 5
+ 9470 1
+ 9469 8
= 9471 9472
all 9473
spec 23 9415 1437
spec 9474 253 9475
spec 9467 112 9476
refl 9460
law 9478
subst 9463 9459 9417 9477 9479
+ 9434 1
+ 17 9464
= 9481 9482
+ 112 8
= 159 9484
all 9485
spec 23 5 1437
spec 9486 9424 9487
spec 9483 112 9488
subst 9458 9460 9418 9480 9489
refl 9454
law 9491
subst 9457 9453 9418 9490 9492
+ 9435 1
+ 971 9481
= 9494 9495
+ 2667 5
+ 9497 1
+ 2667 8
= 9498 9499
all 9500
spec 23 2686 1437
spec 9501 9425 9502
spec 9496 112 9503
subst 9452 9454 9419 9493 9504
refl 9447
law 9506
subst 9451 9446 9419 9505 9507
+ 9436 1
+ 9431 9494
= 9509 9510
* 17 9468
+ 9512 5
+ 9513 1
+ 9512 8
= 9514 9515
all 9516
spec 23 9414 1437
spec 9517 9426 9518
spec 9511 112 9519
subst 9445 9447 9420 9508 9520
refl 9441
law 9522
subst 9444 9440 9420 9521 9523
+ 9437 1
+ 5 9509
= 9525 9526
spec 23 1 1437
spec 22 9427 9528
spec 9527 112 9529
subst 9439 9441 9421 9524 9530
= 9393 8368
= 9392 1
+ 9413 252
+ 51 9534
* 13 9535
+ 5 17
+ 9430 569
+ 51 9538
* 9537 9539
= 9540 1
+ 9414 2686
+ 1 9542
+ 9543 9425
+ 9431 971
+ 5 9545
+ 9546 9434
= 9547 1
+ 9542 9425
+ 1 9549
+ 9545 9434
+ 5 9551
= 9552 8
+ 9545 1
+ 9431 2662
= 9554 9555
spec 9517 2686 9518
spec 9556 9425 9557
refl 9550
law 9559
subst 9553 9549 9427 9558 9560
+ 9546 1
+ 5 9554
= 9562 9563
spec 22 9542 9528
spec 9564 9425 9565
subst 9548 9550 9428 9561 9566
* 1 9535
* 5 9535
+ 9568 9569
* 5 9539
* 17 9539
+ 9571 9572
= 9573 1
+ 9543 9569
+ 9546 9572
= 9576 9562
= 9572 1
* 5 51
* 5 9534
+ 9579 9580
* 17 51
* 17 9538
+ 9582 9583
= 9584 1
+ 5 9580
+ 17 9583
= 9587 25
+ 9430 1
* 17 9589
+ 9432 70
= 9590 9591
* 112 8
+ 148 311
= 9593 9594
all 9595
spec 74 5 1437
spec 9596 9413 9597
spec 9592 252 9598
refl 9586
law 9600
subst 9588 9580 9424 9599 9601
+ 1 9583
= 9584 9603
refl 9581
law 9605
subst 9604 9579 5 4243 9606
subst 9585 9586 9425 9602 9607
* 17 289
+ 9582 70
= 9609 9610
spec 9596 51 9597
spec 9611 9534 9612
subst 9578 9581 9425 9608 9613
refl 9575
law 9615
subst 9577 9569 9425 9614 9616
+ 1 9572
= 9573 9618
= 9571 1
* 1 9534
+ 52 9621
* 5 9538
+ 9579 9623
= 9624 1
+ 1 9621
+ 5 9623
= 9627 8
* 5 9589
+ 9431 59
= 9629 9630
spec 74 1 1437
spec 73 9413 9632
spec 9631 252 9633
refl 9626
law 9635
subst 9628 9621 9542 9634 9636
+ 1 9623
= 9624 9638
spec 53 1 1437
refl 9622
law 9641
subst 9639 52 1 9640 9642
subst 9625 9626 9543 9637 9643
* 5 289
+ 9579 59
= 9645 9646
spec 73 51 9632
spec 9647 9534 9648
subst 9620 9622 9543 9644 9649
refl 9570
law 9651
subst 9619 9568 9543 9650 9652
subst 9574 9575 9544 9617 9653
* 9537 1
+ 59 70
= 9655 9656
spec 80 1 1437
spec 79 5 9658
spec 9657 9535 9659
subst 9541 9570 9544 9654 9660
subst 9541 9544 9428 9567 9661
* 13 7630
* 9537 7661
= 9664 9655
= 7661 1
+ 9534 51
+ 9538 51
= 9668 1
+ 51 252
+ 9413 9670
+ 9430 289
+ 51 9589
= 9672 9673
+ 9468 8
+ 9468 1
+ 5 9676
= 9675 9677
all 9678
spec 34 9413 1437
spec 9679 51 9680
spec 9674 252 9681
+ 9413 4573
+ 569 51
+ 9430 9684
= 9685 9589
+ 1 569
= 1599 9687
spec 15 252 1437
spec 9688 51 9689
refl 9683
law 9691
subst 9686 4573 9670 9690 9692
+ 9538 1
+ 9430 1599
= 9694 9695
+ 9468 5
+ 9697 1
= 9698 9675
all 9699
spec 23 9413 1437
spec 9700 252 9701
spec 9696 51 9702
subst 9669 9683 9671 9693 9703
subst 9669 9671 9535 9682 9704
s 9534
= 1 9668
+ 9534 0
s 9708
+ 9538 0
s 9710
= 9711 193
add0 9534
law 9713
refl 9709
law 9715
subst 9712 9708 9534 9714 9716
addS 9534 0
law 9718
subst 9669 9709 9706 9717 9719
refl 9667
law 9721
subst 9707 9667 9706 9720 9722
= 7661 193
= 7660 1
* 4559 252
* 9670 569
= 9727 1
+ 252 9413
spec 9688 9413 9689
+ 9062 9413
* 51 569
+ 9732 9430
+ 1 9430
= 9733 9734
spec 56 252 1437
refl 9731
law 9737
subst 9735 9062 252 9736 9738
* 9670 1
+ 55 3734
= 9740 9741
+ 51 5
* 9743 1
+ 55 59
= 9744 9745
all 9746
spec 80 51 1437
spec 9747 127 9748
spec 9742 252 9749
subst 9728 9731 9729 9739 9750
subst 9728 9729 9534 9730 9751
= 7660 4302
= 620 1
= 1 4573
= 4573 1
+ 127 0
s 9757
= 4168 193
add0 127
law 9760
refl 9758
law 9762
subst 9759 9757 127 9761 9763
addS 127 0
law 9765
subst 9756 9758 618 9764 9766
refl 4571
law 9768
subst 9755 4571 618 9767 9769
subst 9754 4571 4559 4576 9770
refl 7629
law 9772
subst 9753 618 4559 9771 9773
subst 9725 9726 9534 9752 9774
refl 7630
law 9776
subst 9724 7629 9534 9775 9777
subst 9666 9706 9667 9723 9778
subst 9666 9667 9535 9705 9779
refl 9663
law 9781
subst 9665 7630 9535 9780 9782
= 9392 7666
spec 8924 1 8925
refl 9388
law 9786
subst 9784 8 13 9785 9787
subst 9533 9663 9536 9783 9788
subst 9533 9536 9428 9662 9789
refl 9389
law 9791
subst 9532 9388 9428 9790 9792
subst 9423 9429 9421 9531 9793
subst 9422 9389 9421 9794 9792
+ 9418 9543
+ 5035 127
+ 9432 9797
+ 17 9798
+ 9799 9546
= 9800 1
+ 2686 9417
+ 9414 9802
+ 1 9803
+ 5 9804
+ 971 9798
+ 9431 9806
+ 5 9807
+ 17 9808
= 9809 1
+ 5 9803
+ 1 9811
+ 17 9807
+ 5 9813
= 9814 8
= 9813 1
+ 5 9802
+ 9414 9817
+ 17 9806
+ 9431 9819
= 9820 9450
+ 17 2662
+ 971 25
= 9822 9823
+ 5 113
= 9484 9825
all 9826
spec 34 5 1437
spec 9827 2686 9828
spec 9824 9417 9829
refl 9818
law 9831
subst 9821 9817 9419 9830 9832
+ 17 9450
+ 9431 25
= 9834 9835
spec 9827 9414 9828
spec 9836 9802 9837
subst 9816 9818 9420 9833 9838
refl 9812
law 9840
subst 9815 9811 9420 9839 9841
spec 9827 1 9828
spec 32 9803 9843
subst 9810 9812 9421 9842 9844
+ 9417 9543
+ 5 9846
+ 9798 9546
+ 17 9848
= 9849 25
= 9848 1
+ 2686 9416
+ 9414 9852
+ 1 9853
+ 9415 9854
+ 971 9797
+ 9431 9856
+ 5 9857
+ 9432 9858
= 9859 1
+ 9415 9853
+ 1 9861
+ 9432 9857
+ 5 9863
= 9864 8
= 9863 1
+ 9415 9852
+ 9414 9867
+ 9432 9856
+ 9431 9869
= 9870 9450
+ 9432 2662
+ 9432 1
+ 971 9873
= 9872 9874
+ 9469 1
+ 5 9876
= 9472 9877
all 9878
spec 34 9415 1437
spec 9879 2686 9880
spec 9875 9416 9881
refl 9868
law 9883
subst 9871 9867 9802 9882 9884
+ 9432 9450
+ 9431 9873
= 9886 9887
spec 9879 9414 9880
spec 9888 9852 9889
subst 9866 9868 9803 9885 9890
refl 9862
law 9892
subst 9865 9861 9803 9891 9893
+ 9432 8
+ 5 9873
= 9895 9896
spec 9879 1 9880
spec 9897 9853 9898
subst 9860 9862 9804 9894 9899
+ 9416 9543
+ 9415 9901
+ 9797 9546
+ 9432 9903
= 9904 9873
= 9903 1
+ 2686 112
+ 9414 9907
+ 1 9908
+ 253 9909
+ 971 127
+ 9431 9911
+ 5 9912
+ 5035 9913
= 9914 1
+ 253 9908
+ 1 9916
+ 5035 9912
+ 5 9918
= 9919 8
= 9918 1
+ 253 9907
+ 9414 9922
+ 5035 9911
+ 9431 9924
= 9925 9450
+ 5035 2662
+ 971 9465
= 9927 9928
+ 5889 8
+ 5889 1
+ 5 9931
= 9930 9932
all 9933
spec 34 253 1437
spec 9934 2686 9935
spec 9929 112 9936
refl 9923
law 9938
subst 9926 9922 9852 9937 9939
+ 5035 9450
+ 9431 9465
= 9941 9942
spec 9934 9414 9935
spec 9943 9907 9944
subst 9921 9923 9853 9940 9945
refl 9917
law 9947
subst 9920 9916 9853 9946 9948
+ 5035 8
+ 5 9465
= 9950 9951
spec 9934 1 9935
spec 9952 9908 9953
subst 9915 9917 9854 9949 9954
+ 112 9543
+ 253 9956
+ 127 9546
+ 5035 9958
= 9959 9465
= 9958 1
+ 112 9542
+ 1 9962
+ 127 9545
+ 5 9964
= 9965 8
= 9964 1
+ 112 2686
+ 9414 9968
+ 127 971
+ 9431 9970
= 9971 9450
= 128 8368
spec 15 112 1437
spec 9973 2686 9974
refl 9969
law 9976
subst 9972 9968 9907 9975 9977
+ 127 9450
+ 9431 128
= 9979 9980
+ 252 8
+ 5 1273
= 9982 9983
all 9984
spec 34 112 1437
spec 9985 9414 9986
spec 9981 2686 9987
subst 9967 9969 9908 9978 9988
refl 9963
law 9990
subst 9966 9962 9908 9989 9991
spec 9985 1 9986
spec 4566 9542 9993
subst 9961 9963 9909 9992 9994
refl 9957
law 9996
subst 9960 9956 9909 9995 9997
+ 9797 1
+ 5035 128
= 9999 10000
+ 5889 5
+ 10002 1
= 10003 9930
all 10004
spec 23 253 1437
spec 10005 112 10006
spec 10001 9543 10007
subst 9906 9957 9910 9998 10008
subst 9906 9910 9854 9955 10009
refl 9902
law 10011
subst 9905 9901 9854 10010 10012
+ 9798 1
+ 9432 9999
= 10014 10015
spec 9474 9416 9475
spec 10016 9543 10017
subst 9851 9902 9855 10013 10018
subst 9851 9855 9804 9900 10019
refl 9847
law 10021
subst 9850 9846 9804 10020 10022
+ 9799 1
+ 17 10014
= 10024 10025
spec 9486 9417 9487
spec 10026 9543 10027
subst 9801 9847 9805 10023 10028
subst 9801 9805 9421 9845 10029
+ 9418 8197
+ 9799 9405
= 10032 10024
= 9405 1
* 9535 1
* 9539 5
= 10036 1
* 9534 1
+ 55 10038
* 9538 5
+ 218 10040
= 10041 1
+ 1 10038
+ 5 10040
= 10044 8
= 10040 1
* 9413 1
+ 10047 3734
* 9430 5
* 569 5
+ 10049 10050
= 10051 1
+ 9414 3734
+ 9431 10050
= 10054 9450
* 569 1
= 10056 4302
spec 66 252 1437
spec 10057 1 10058
refl 10053
law 10060
subst 10055 3734 2686 10059 10061
+ 1 10050
= 10051 10063
= 10049 1
* 127 2686
* 252 971
= 10067 1
* 3654 252
* 253 1
* 5 3734
= 10070 10071
spec 85 127 4432
spec 10072 252 10073
* 3729 252
* 4446 569
= 10076 4302
= 3734 2686
spec 66 127 1437
spec 10078 1 10079
refl 10075
law 10081
subst 10077 3729 3654 10080 10082
= 1 10076
* 10050 1
* 569 59
= 10085 10086
all 10087
spec 86 127 1437
spec 10088 1 10089
spec 4449 252 10090
subst 10084 10075 10066 10091 10082
subst 10068 10075 10069 10083 10092
subst 10068 10069 9414 10074 10093
* 127 3734
* 252 10050
= 10096 3734
refl 10095
law 10098
subst 10097 3734 2686 10059 10099
* 9430 1
* 252 10056
= 10101 10102
spec 10088 252 10089
spec 10103 1 10104
subst 10065 10095 10066 10100 10105
subst 10065 10066 9414 10094 10106
refl 10048
law 10108
subst 10064 10047 9414 10107 10109
subst 10052 10053 9542 10062 10110
* 9538 1
+ 10101 10056
= 10112 10113
* 9697 1
* 9468 1
+ 10116 59
= 10115 10117
all 10118
spec 80 9413 1437
spec 10119 252 10120
spec 10114 1 10121
subst 10046 10048 9542 10111 10122
refl 10043
law 10124
subst 10045 10038 9542 10123 10125
+ 1 10040
= 10041 10127
spec 56 1 1437
refl 10039
law 10130
subst 10128 55 1 10129 10131
subst 10042 10043 9543 10126 10132
* 9539 1
+ 55 10112
= 10134 10135
spec 9747 9534 9748
spec 10136 1 10137
subst 10037 10039 9543 10133 10138
= 9405 64
subst 10140 7630 9535 9780 9408
subst 10034 10035 9543 10139 10141
refl 10031
law 10143
subst 10033 8197 9543 10142 10144
+ 1 9405
= 9411 10146
= 9402 1
= 9402 8368
= 9401 1
= 9401 70
refl 9395
law 10152
subst 10151 7630 9535 9780 10153
subst 10150 9569 9425 9614 10154
refl 9396
law 10156
subst 10149 9395 9425 10155 10157
subst 10148 9453 9418 9490 10158
+ 9396 8197
refl 10160
law 10161
subst 10147 9396 9418 10159 10162
subst 9412 10031 9796 10145 10163
subst 9412 9796 9421 10030 10164
subst 9412 9421 9389 9795 10165
subst 9404 8197 17 9410 10166
subst 9394 9396 569 9400 10167
mp 9390 9391 10168
intro 10169
mp 9387 1437 10170
intro 10171
gen 10172
mp 9381 1437 10173
intro 10174
dne 10175
mp 9378 1437 10176
intro 10177
gen 10178
mp 522 9373 10179
intro 10180
dne 10181
mp 536 9367 10182
intro 10183
intro 10184
intro 10185
gen 10186
gen 10187
gen 10188
gen 10189
gen 10190
mp 546 9360 10191
intro 10192
+ 4164 17
* 723 10194
+ 112 10195
= 10196 1
* 5 112
* 1 10198
* 17 112
* 1 10200
* 112 112
* 17 10202
* 1 10203
+ 17 10200
+ 5 10205
+ 10204 10206
+ 10201 10207
+ 10199 10208
+ 64 10209
* 5 10194
+ 10211 112
* 10212 618
+ 10213 17
= 1 10214
= 10214 1
+ 10204 10205
+ 10201 10217
+ 10199 10218
+ 64 10219
+ 10220 5
* 5 17
* 5 6028
* 112 127
* 5 10224
* 127 127
* 112 10226
* 5 10227
+ 112 10224
+ 10228 10229
+ 10225 10230
+ 10223 10231
+ 10222 10232
+ 10233 17
= 10234 1
+ 10219 5
+ 64 10236
+ 10232 17
+ 10222 10238
+ 10222 1
= 10239 10240
= 10238 1
+ 10218 5
+ 10199 10243
+ 10231 17
+ 10223 10245
+ 10223 1
= 10246 10247
= 10245 1
+ 10217 5
+ 10201 10250
+ 10230 17
+ 10225 10252
+ 10225 1
= 10253 10254
= 10252 1
+ 10205 5
+ 10204 10257
+ 10229 17
+ 10228 10259
+ 10228 1
= 10260 10261
= 10259 1
+ 5 10200
+ 17 10264
+ 112 25
+ 17 113
= 10266 10267
spec 4567 5 4568
spec 10268 10200 10269
+ 10200 5
+ 17 10271
+ 10224 17
+ 112 10273
= 10274 113
+ 10224 1
+ 1 10224
= 10276 10277
spec 15 10200 1437
spec 10278 5 10279
refl 10272
law 10281
subst 10275 10271 10264 10280 10282
+ 10229 1
+ 112 10276
= 10284 10285
spec 4586 10200 4587
spec 10286 5 10287
subst 10263 10272 10265 10283 10288
subst 10263 10265 10206 10270 10289
refl 10258
law 10291
subst 10262 10257 10206 10290 10292
+ 10230 1
+ 10228 10284
= 10294 10295
* 252 252
* 127 10297
* 17 10298
+ 10299 5
+ 10300 1
+ 10299 8
= 10301 10302
all 10303
spec 23 10204 1437
spec 10304 10205 10305
spec 10296 5 10306
subst 10256 10258 10207 10293 10307
refl 10251
law 10309
subst 10255 10250 10207 10308 10310
+ 10231 1
+ 10225 10294
= 10312 10313
* 17 9413
+ 10315 5
+ 10316 1
+ 10315 8
= 10317 10318
all 10319
spec 23 10201 1437
spec 10320 10217 10321
spec 10314 5 10322
subst 10249 10251 10208 10311 10323
refl 10244
law 10325
subst 10248 10243 10208 10324 10326
+ 10232 1
+ 10223 10312
= 10328 10329
* 17 854
+ 10331 5
+ 10332 1
+ 10331 8
= 10333 10334
all 10335
spec 23 10199 1437
spec 10336 10218 10337
spec 10330 5 10338
subst 10242 10244 10209 10327 10339
refl 10237
law 10341
subst 10241 10236 10209 10340 10342
+ 10233 1
+ 10222 10328
= 10344 10345
+ 10271 1
+ 10200 8
= 10347 10348
all 10349
spec 23 64 1437
spec 10350 10219 10351
spec 10346 5 10352
subst 10235 10237 10210 10343 10353
= 10214 42
= 10213 1
+ 10201 17
+ 64 10357
* 10358 4503
+ 10225 112
+ 10222 10360
* 10361 4559
= 10362 1
+ 64 10199
+ 10364 10218
+ 10222 10223
+ 10366 1
+ 10222 10247
= 10367 10368
spec 10350 10199 10351
spec 10369 10218 10370
* 64 4503
* 10357 4503
+ 10372 10373
* 10222 4559
* 10360 4559
+ 10375 10376
= 10377 1
+ 10364 10373
+ 10366 10376
= 10380 10367
= 10376 1
+ 10201 10204
+ 10383 10205
+ 10225 10228
+ 10385 1
+ 10225 10261
= 10386 10387
spec 10320 10204 10321
spec 10388 10205 10389
* 10201 4503
* 17 4503
+ 10391 10392
* 10225 4559
* 112 4559
+ 10394 10395
= 10396 1
+ 10383 10392
+ 10385 10395
= 10399 10386
= 10395 1
+ 9582 10200
* 112 51
+ 10403 10224
= 10404 10277
spec 53 17 1437
refl 10402
law 10407
subst 10405 9582 17 10406 10408
* 112 289
+ 10403 311
= 10410 10411
* 127 8
+ 3804 3729
= 10413 10414
all 10415
spec 74 17 1437
spec 10416 51 10417
spec 10412 112 10418
subst 10401 10402 10205 10409 10419
refl 10398
law 10421
subst 10400 10392 10205 10420 10422
+ 1 10395
= 10396 10424
= 10394 1
* 10201 51
* 10201 112
+ 10427 10428
* 10225 51
* 10225 127
+ 10430 10431
= 10432 1
+ 10201 10428
+ 10225 10431
= 10435 10254
= 10431 1
* 10200 112
* 1 10438
* 10224 127
* 5 10440
= 10441 59
* 10224 1
* 112 3729
= 10443 10444
all 4445
spec 86 17 1437
spec 10446 112 10447
spec 10445 112 10448
refl 10439
law 10450
subst 10442 10438 10203 10449 10451
* 10225 1
* 5 10443
= 10453 10454
spec 85 10200 4432
spec 10455 112 10456
subst 10437 10439 10204 10452 10457
refl 10434
law 10459
subst 10436 10428 10204 10458 10460
+ 1 10431
= 10432 10462
spec 53 10201 1437
refl 10429
law 10465
subst 10463 10427 10201 10464 10466
subst 10433 10434 10383 10461 10467
* 10225 289
+ 10430 10453
= 10469 10470
* 10315 8
* 10315 5
* 10315 1
+ 10473 10474
= 10472 10475
all 10476
spec 74 10201 1437
spec 10477 51 10478
spec 10471 112 10479
subst 10426 10429 10383 10468 10480
refl 10393
law 10482
subst 10425 10391 10383 10481 10483
subst 10397 10398 10384 10423 10484
* 10360 1
+ 10453 311
= 10486 10487
* 10316 1
+ 10474 59
= 10489 10490
all 10491
spec 80 10201 1437
spec 10492 17 10493
spec 10488 4503 10494
subst 10382 10393 10384 10485 10495
subst 10382 10384 10218 10390 10496
refl 10379
law 10498
subst 10381 10373 10218 10497 10499
+ 1 10376
= 10377 10501
= 10375 1
* 64 51
* 64 112
+ 10504 10505
* 10222 51
* 10222 127
+ 10507 10508
= 10509 1
+ 64 10505
+ 10222 10508
= 10512 10240
* 10222 1
* 5 70
= 10514 10515
spec 85 5 4432
spec 10516 112 10517
refl 10511
law 10519
subst 10513 10505 10199 10518 10520
+ 1 10508
= 10509 10522
spec 53 64 1437
refl 10506
law 10525
subst 10523 10504 64 10524 10526
subst 10510 10511 10364 10521 10527
* 10222 289
+ 10507 10514
= 10529 10530
* 10200 8
* 10200 5
* 10200 1
+ 10533 10534
= 10532 10535
all 10536
spec 74 64 1437
spec 10537 51 10538
spec 10531 112 10539
subst 10503 10506 10364 10528 10540
refl 10374
law 10542
subst 10502 10372 10364 10541 10543
subst 10378 10379 10365 10500 10544
* 10361 1
+ 10514 10486
= 10546 10547
* 10271 1
+ 10534 59
= 10549 10550
all 10551
spec 80 64 1437
spec 10552 10357 10553
spec 10548 4503 10554
subst 10363 10374 10365 10545 10555
subst 10363 10365 10220 10371 10556
* 10358 356
* 10361 618
= 10559 10546
= 618 1
spec 9973 51 9974
= 1 4571
= 4571 1
= 9758 193
add0 112
law 10566
refl 4538
law 10568
subst 10565 4276 112 10567 10569
addS 112 0
law 10571
subst 10564 4538 356 10570 10572
refl 4534
law 10574
subst 10563 4534 356 10573 10575
subst 10561 4534 4503 10562 10576
refl 10558
law 10578
subst 10560 356 4503 10577 10579
* 1 618
= 10213 10581
= 10212 1
+ 64 10201
+ 10584 17
+ 10222 10225
+ 10586 1
+ 10222 10254
= 10587 10588
spec 10350 10201 10351
spec 10589 17 10590
= 10212 4530
= 10211 1
* 1 10264
* 5 25
+ 10222 59
= 10595 10596
spec 73 5 9632
spec 10597 10200 10598
= 10211 59
= 10194 1
= 10194 42
spec 4436 17 4437
refl 502
law 10604
subst 10602 406 10200 10603 10605
subst 10601 10271 10264 10280 10606
refl 505
law 10608
subst 10600 502 10264 10607 10609
subst 10593 10594 10584 10599 10610
refl 506
law 10612
subst 10592 505 10584 10611 10613
subst 10583 10585 10358 10591 10614
refl 507
law 10616
subst 10582 506 10358 10615 10617
subst 10356 10558 10359 10580 10618
subst 10356 10359 10220 10557 10619
refl 508
law 10621
subst 10355 507 10220 10620 10622
subst 10216 10221 10210 10354 10623
subst 10215 508 10210 10624 10622
+ 10204 10264
+ 10201 10626
+ 10199 10627
+ 64 10628
+ 17 10629
+ 17 10224
+ 10228 10631
+ 10225 10632
+ 10223 10633
+ 10222 10634
+ 112 10635
= 10636 1
+ 17 10628
+ 64 10638
+ 112 10634
+ 10222 10640
= 10641 10240
= 10640 1
+ 17 10627
+ 10199 10644
+ 112 10633
+ 10223 10646
= 10647 10247
= 10646 1
+ 17 10626
+ 10201 10650
+ 112 10632
+ 10225 10652
= 10653 10254
= 10652 1
+ 10204 10265
+ 112 10631
+ 10228 10657
= 10658 10261
refl 10656
law 10660
subst 10659 10265 10206 10270 10661
+ 112 10261
+ 10228 113
= 10663 10664
spec 4567 10204 4568
spec 10665 10264 10666
subst 10655 10656 10207 10662 10667
refl 10651
law 10669
subst 10654 10650 10207 10668 10670
+ 112 10254
+ 10225 113
= 10672 10673
spec 4567 10201 4568
spec 10674 10626 10675
subst 10649 10651 10208 10671 10676
refl 10645
law 10678
subst 10648 10644 10208 10677 10679
+ 112 10247
+ 10223 113
= 10681 10682
spec 4567 10199 4568
spec 10683 10627 10684
subst 10643 10645 10209 10680 10685
refl 10639
law 10687
subst 10642 10638 10209 10686 10688
+ 112 10240
+ 10222 113
= 10690 10691
spec 4567 64 4568
spec 10692 10628 10693
subst 10637 10639 10210 10689 10694
= 10196 113
= 10195 1
+ 1 1076
+ 51 10698
* 10699 10264
+ 5 935
+ 51 10701
* 10702 10631
= 10703 1
+ 10199 10383
+ 64 10705
+ 10264 10706
+ 10223 10385
+ 10222 10708
+ 10631 10709
= 10710 1
+ 10204 10200
+ 10201 10712
+ 10199 10713
+ 64 10714
+ 5 10715
+ 10228 10224
+ 10225 10717
+ 10223 10718
+ 10222 10719
+ 17 10720
= 10721 1
+ 5 10714
+ 64 10723
+ 17 10719
+ 10222 10725
= 10726 10240
= 10725 1
+ 5 10713
+ 10199 10729
+ 17 10718
+ 10223 10731
= 10732 10247
= 10731 1
+ 5 10712
+ 10201 10735
+ 17 10717
+ 10225 10737
= 10738 10254
+ 17 10261
+ 10228 25
= 10740 10741
spec 9827 10204 9828
spec 10742 10200 10743
refl 10736
law 10745
subst 10739 10735 10626 10744 10746
+ 17 10254
+ 10225 25
= 10748 10749
spec 9827 10201 9828
spec 10750 10712 10751
subst 10734 10736 10627 10747 10752
refl 10730
law 10754
subst 10733 10729 10627 10753 10755
+ 17 10247
+ 10223 25
= 10757 10758
spec 9827 10199 9828
spec 10759 10713 10760
subst 10728 10730 10628 10756 10761
refl 10724
law 10763
subst 10727 10723 10628 10762 10764
+ 17 10240
+ 10222 25
= 10766 10767
spec 9827 64 9828
spec 10768 10714 10769
subst 10722 10724 10629 10765 10770
+ 10200 10706
+ 5 10772
+ 10224 10709
+ 17 10774
= 10775 25
= 10774 1
+ 10200 10705
+ 64 10778
+ 10224 10708
+ 10222 10780
= 10781 10240
= 10780 1
+ 10200 10383
+ 10199 10784
+ 10224 10385
+ 10223 10786
= 10787 10247
= 10786 1
+ 10200 10204
+ 10201 10790
+ 10224 10228
+ 10225 10792
= 10793 10254
spec 10278 10204 10279
refl 10791
law 10796
subst 10794 10790 10712 10795 10797
+ 10224 10254
+ 10225 10276
= 10799 10800
+ 9413 8
+ 9413 1
+ 5 10803
= 10802 10804
all 10805
spec 34 10200 1437
spec 10806 10201 10807
spec 10801 10204 10808
subst 10789 10791 10713 10798 10809
refl 10785
law 10811
subst 10788 10784 10713 10810 10812
+ 10224 10247
+ 10223 10276
= 10814 10815
spec 10806 10199 10807
spec 10816 10383 10817
subst 10783 10785 10714 10813 10818
refl 10779
law 10820
subst 10782 10778 10714 10819 10821
+ 10224 10240
+ 10222 10276
= 10823 10824
spec 10806 64 10807
spec 10825 10705 10826
subst 10777 10779 10715 10822 10827
refl 10773
law 10829
subst 10776 10772 10715 10828 10830
+ 10631 1
+ 17 10276
= 10832 10833
spec 9486 10200 9487
spec 10834 10706 10835
subst 10711 10773 10716 10831 10836
subst 10711 10716 10629 10771 10837
* 51 10264
* 10698 10264
+ 10839 10840
* 51 10631
* 10701 10631
+ 10842 10843
= 10844 1
+ 10264 10840
+ 10631 10843
= 10847 10832
= 10843 1
+ 10199 10204
+ 10584 10850
+ 10223 10228
+ 10586 10852
= 10853 1
+ 10201 10850
+ 64 10855
+ 10225 10852
+ 10222 10857
= 10858 10240
+ 10225 10247
+ 10223 10254
= 10860 10861
+ 10315 1
+ 5 10863
= 10318 10864
all 10865
spec 34 10201 1437
spec 10866 10199 10867
spec 10862 10204 10868
refl 10856
law 10870
subst 10859 10855 10705 10869 10871
spec 10589 10850 10590
subst 10854 10856 10706 10872 10873
* 1076 10264
+ 10594 10875
* 5 10631
* 935 10631
+ 10877 10878
= 10879 1
+ 10584 10875
+ 10586 10878
= 10882 10587
= 10878 1
* 1076 5
* 1076 10200
+ 10885 10886
* 935 17
* 935 10224
+ 10888 10889
= 10890 1
+ 10199 10886
+ 10223 10889
= 10893 10247
= 10889 1
* 112 10200
* 1 10896
* 127 10224
* 5 10898
= 10899 59
= 10898 1
* 406 112
* 4164 127
= 10903 3654
refl 10902
law 10905
subst 10904 406 10200 10603 10906
= 1 10903
* 4164 1
* 127 311
= 10909 10910
spec 4450 17 4451
spec 10911 112 10912
subst 10908 10902 10896 10913 10906
subst 10901 10902 10438 10907 10914
subst 10901 10438 10203 10449 10915
refl 10897
law 10917
subst 10900 10896 10203 10916 10918
spec 4431 10200 4433
subst 10895 10897 10204 10919 10920
refl 10892
law 10922
subst 10894 10886 10204 10921 10923
+ 1 10889
= 10890 10925
= 10888 1
* 1 148
* 5 146
= 10929 59
spec 4436 5 4437
refl 10928
law 10932
subst 10930 148 10198 10931 10933
spec 4431 5 4433
subst 10927 10928 10199 10934 10935
refl 10887
law 10937
subst 10926 10885 10199 10936 10938
subst 10891 10892 10850 10924 10939
* 935 25
+ 10888 4429
= 10941 10942
* 17 252
* 10944 8
* 10944 5
* 10944 1
+ 10946 10947
= 10945 10948
all 10949
spec 74 1076 1437
spec 10950 5 10951
spec 10943 10200 10952
subst 10884 10887 10850 10940 10953
refl 10881
law 10955
subst 10883 10875 10850 10954 10956
+ 1 10878
= 10879 10958
refl 10876
law 10960
subst 10959 10594 10584 10599 10961
subst 10880 10881 10851 10957 10962
* 10701 1
+ 59 4429
= 10964 10965
spec 79 1076 9658
spec 10966 10264 10967
subst 10849 10876 10851 10963 10968
subst 10849 10851 10706 10874 10969
refl 10846
law 10971
subst 10848 10840 10706 10970 10972
+ 1 10843
= 10844 10974
= 10842 1
* 51 10200
+ 218 10977
* 51 10224
+ 5234 10979
= 10980 1
+ 5 10977
+ 17 10979
= 10983 25
spec 56 10200 1437
refl 10982
law 10986
subst 10984 10977 10200 10985 10987
+ 1 10979
= 10980 10989
spec 56 5 1437
refl 10978
law 10992
subst 10990 218 5 10991 10993
subst 10981 10982 10264 10988 10994
* 51 25
+ 5234 55
= 10996 10997
* 51 8
+ 218 55
= 10999 11000
all 11001
spec 74 51 1437
spec 11002 5 11003
spec 10998 10200 11004
subst 10976 10978 10264 10995 11005
refl 10841
law 11007
subst 10975 10839 10264 11006 11008
subst 10845 10846 10707 10973 11009
* 10702 1
+ 55 10964
= 11011 11012
spec 9747 10698 9748
spec 11013 10264 11014
subst 10704 10841 10707 11010 11015
subst 10704 10707 10629 10838 11016
* 10699 502
* 10702 10194
= 11019 11011
refl 11018
law 11021
subst 11020 502 10264 10607 11022
* 1 10194
= 10195 11024
= 723 1
+ 10698 51
+ 10701 51
= 11028 1
+ 51 1076
+ 1 11030
+ 5 289
+ 51 8
= 11032 11033
spec 34 1 1437
spec 33 51 11035
spec 11034 1076 11036
+ 1076 51
+ 1 11038
+ 935 51
+ 5 11040
= 11041 8
+ 935 1
+ 1 935
= 11043 11044
spec 15 1076 1437
spec 11045 51 11046
refl 11039
law 11048
subst 11042 11038 11030 11047 11049
+ 10701 1
+ 5 11043
= 11051 11052
spec 22 1076 9528
spec 11053 51 11054
subst 11029 11039 11031 11050 11055
subst 11029 11031 10699 11037 11056
s 10698
= 1 11028
+ 10698 0
s 11060
+ 10701 0
s 11062
= 11063 193
add0 10698
law 11065
refl 11061
law 11067
subst 11064 11060 10698 11066 11068
addS 10698 0
law 11070
subst 11029 11061 11058 11069 11071
refl 11027
law 11073
subst 11059 11027 11058 11072 11074
= 723 193
= 625 1
* 4503 1
* 4559 5
= 11079 1
+ 55 311
+ 218 3804
= 11082 1
+ 1 311
+ 5 3804
= 11085 8
refl 11084
law 11087
subst 11086 311 1076 4438 11088
+ 1 3804
= 11082 11090
refl 11081
law 11092
subst 11091 55 1 10129 11093
subst 11083 11084 10698 11089 11094
* 4559 1
+ 55 3729
= 11096 11097
spec 9747 112 9748
spec 11098 1 11099
subst 11080 11081 10698 11095 11100
= 625 64
refl 361
law 11103
subst 11102 356 4503 10577 11104
subst 11077 11078 10698 11101 11105
refl 501
law 11107
subst 11076 361 10698 11106 11108
subst 11026 11058 11027 11075 11109
subst 11026 11027 10699 11057 11110
refl 503
law 11112
subst 11025 501 10699 11111 11113
subst 10697 11018 10700 11023 11114
subst 10697 10700 10629 11017 11115
refl 504
law 11117
subst 10696 503 10629 11116 11118
subst 10197 10630 10210 10695 11119
subst 10197 10210 508 10625 11120
gen 11121
gen 11122
gen 11123
gen 11124
mp 513 10193 11125
intro 11126
imp 480 8955
all 11128
imp 11129 89
all 11130
imp 11131 89
imp 204 11132
all 11133
spec 11133 1 1437
spec 92 1 1437
mp 92 11135 11136
intro 11137
imp 360 8955
all 11139
imp 11140 89
all 11141
imp 11142 89
imp 436 11143
imp 11133 11144
all 11145
= 7 0
imp 11147 89
all 11148
imp 11149 89
imp 11150 491
all 11151
imp 11152 89
all 11153
imp 11154 89
imp 97 11155
ind 11133
* 6 112
s 11158
* 11159 1
* 238 0
s 11161
= 11160 11162
imp 11163 89
all 11164
imp 11165 89
imp 11150 11166
all 11167
spec 11153 0 1437
spec 181 1 1437
imp 97 186
imp 236 11171
imp 108 5345
imp 1385 11173
all 11174
spec 125 193 1437
spec 11175 0 11176
spec 11172 1 11177
mp 11150 11178 1437
mp 97 11179 3275
mp 180 11170 11180
intro 11181
dne 11182
intro 11183
gen 11184
mp 11168 11169 11185
intro 11186
intro 11187
mp 11156 11157 11188
spec 8156 5 8157
mp 102 11190 8159
mp 436 11191 1437
mp 204 1437 11192
= 7 618
imp 11194 89
all 11195
imp 11196 89
* 7661 17
s 11198
= 8965 11199
imp 11200 89
all 11201
imp 11202 89
imp 11197 11203
all 11204
imp 11205 89
all 11206
imp 11207 89
* 441 5
= 11209 9159
imp 11210 89
all 11211
imp 11212 89
imp 11213 89
all 11214
= 113 112
imp 11216 89
all 11217
imp 11218 89
* 571 5
= 11220 9170
imp 11221 89
all 11222
imp 11223 89
imp 11224 89
all 11225
imp 11226 89
imp 8946 11227
imp 9098 11228
imp 7659 11229
imp 1259 11230
imp 1480 7705
imp 302 11232
all 11233
* 742 5
s 9195
= 11235 11236
imp 11237 89
all 11238
imp 11239 89
imp 11240 89
all 11241
imp 11242 89
imp 436 11243
imp 3083 11244
imp 11234 11245
imp 1643 11246
all 11247
= 59 747
imp 11249 89
all 11250
imp 11251 89
imp 421 11252
imp 302 11253
all 11254
* 775 5
* 6947 1
s 11257
= 11256 11258
imp 11259 89
all 11260
imp 11261 89
imp 11262 89
all 11263
imp 11264 89
imp 436 11265
imp 432 11266
imp 11255 11267
imp 1720 11268
all 11269
all 11270
spec 457 112 1437
spec 11271 17 11272
spec 11248 17 11273
spec 11231 5 11274
mp 417 11275 1437
mp 428 11276 1437
spec 92 17 1437
mp 11219 11277 11278
mp 797 11279 1437
= 7 620
imp 11281 89
all 11282
imp 11283 89
* 9300 17
s 11285
= 9328 11286
imp 11287 89
all 11288
imp 11289 89
imp 11284 11290
all 11291
imp 11292 89
all 11293
imp 11294 89
= 7 846
imp 11296 89
all 11297
imp 11298 89
* 7906 1
* 7937 17
s 11301
= 11300 11302
imp 11303 89
all 11304
imp 11305 89
imp 11299 11306
all 11307
imp 11308 89
all 11309
imp 11310 89
* 127 11286
+ 11312 17
* 9300 11313
s 11314
= 9328 11315
imp 11316 89
all 11317
imp 11318 89
imp 11284 11319
all 11320
* 17 9159
+ 11322 1
spec 11309 11323 1437
* 775 1
= 11325 5
imp 11326 89
all 11327
imp 11328 89
s 9405
* 9014 11330
* 112 11330
+ 11332 5
* 7661 11333
s 11334
= 1 11315
* 9300 1
s 11337
* 127 11338
+ 11339 1
* 9300 11340
s 11341
* 9302 11338
= 11342 11343
* 7937 1
s 11345
* 5 11346
+ 11347 1
* 7937 11348
s 11349
* 7937 5
s 11351
* 11352 11346
= 11350 11353
all 11354
spec 468 7661 1437
spec 11355 112 11356
spec 11344 5 11357
refl 11335
law 11359
subst 11336 11335 11331 11358 11360
= 1 127
imp 11362 89
* 9302 11286
= 9328 11364
imp 11365 89
all 11366
imp 11367 89
* 7937 252
s 11369
= 11325 11370
imp 11371 89
all 11372
imp 11373 89
* 11370 5
= 11325 11375
imp 11376 89
all 11377
imp 11378 89
imp 11374 11379
= 9252 17
imp 11381 89
all 11382
imp 11383 89
= 9252 69
imp 11385 89
all 11386
imp 11387 89
imp 11384 11388
all 11389
* 193 569
s 11391
spec 322 11392 1437
spec 11390 9014 11393
spec 11380 11330 11394
= 7 252
imp 11396 89
all 11397
imp 11398 89
= 11300 11370
imp 11400 89
all 11401
imp 11402 89
imp 3145 11403
spec 11404 1 1437
spec 209 127 8898
spec 325 1 1437
spec 324 127 11407
mp 11284 11408 1437
mp 1329 11406 11409
mp 11363 11410 1437
mp 11399 11405 11411
mp 9332 11395 11412
mp 11368 1437 11413
intro 11414
* 7937 112
s 11416
* 11370 11417
= 11300 11418
imp 11419 89
all 11420
imp 11421 89
subst 3157 1 127 1437 3239
* 846 747
s 11424
* 11425 1
= 11426 5
imp 11427 89
all 11428
imp 11429 89
* 11330 9014
= 1 11364
* 9302 1
* 1 9302
= 11433 11434
spec 66 9014 1437
spec 11435 11330 11436
refl 11331
law 11438
subst 11432 11331 11431 11437 11439
* 6917 1
= 11441 11286
imp 11442 89
all 11443
imp 11444 89
= 11426 11417
imp 11446 89
all 11447
imp 11448 89
* 11417 5
= 11426 11450
imp 11451 89
all 11452
imp 11453 89
imp 11449 11454
* 1651 780
s 11456
* 11457 1
= 11458 17
imp 11459 89
all 11460
imp 11461 89
= 11458 69
imp 11463 89
all 11464
imp 11465 89
imp 11462 11466
all 11467
spec 322 6888 1437
spec 11468 11330 11469
spec 11455 9014 11470
* 6888 17
= 11472 11330
spec 11443 17 1437
mp 11473 11474 1437
intro 11475
mp 11445 11471 11476
subst 11430 11431 11331 11440 11477
subst 11422 127 1 11423 11478
mp 11368 1437 11479
intro 11480
mp 11363 11415 11481
intro 11482
dne 11483
subst 11329 11331 11335 11361 11484
intro 11485
gen 11486
mp 11321 11324 11487
intro 11488
mp 11311 1437 11489
intro 11490
gen 11491
mp 11212 1437 11492
intro 11493
dne 11494
mp 11295 1437 11495
intro 11496
gen 11497
mp 11215 11280 11498
intro 11499
dne 11500
mp 11208 1437 11501
intro 11502
gen 11503
mp 11131 11193 11504
intro 11505
dne 11506
intro 11507
intro 11508
gen 11509
mp 11146 11189 11510
mp 11134 11138 11511
intro 11512
intro 11513
gen 11514
gen 11515
mp 500 11127 11516
intro 11517
s 148
* 17 11519
+ 11520 5
* 112 11521
s 11522
= 11523 1
* 17 17
* 5 11525
* 1 11526
+ 5859 10222
+ 11527 11528
+ 51 11529
s 406
* 11531 11519
= 1 11532
= 11532 1
+ 51 10222
+ 51 5859
* 11535 11536
+ 51 10200
+ 51 10198
* 11538 11539
= 11540 1
+ 11527 10222
+ 11536 11542
* 5 10203
+ 11544 10200
+ 11539 11545
= 11546 1
+ 5859 11542
+ 51 11548
+ 10198 11545
+ 51 11550
= 11551 289
+ 11544 1
+ 10198 11553
+ 10198 1
+ 11544 11555
= 11554 11556
+ 6028 8
+ 6028 1
+ 5 11559
= 11558 11560
all 11561
spec 34 5859 1437
spec 11562 11527 11563
spec 11557 10222 11564
refl 11549
law 11566
subst 11552 11548 11529 11565 11567
+ 11539 1
+ 51 11555
= 11569 11570
+ 9743 1
= 11572 11033
all 11573
spec 23 51 1437
spec 11574 5859 11575
spec 11571 11542 11576
subst 11547 11549 11530 11568 11577
* 51 11536
* 10222 11536
+ 11579 11580
* 51 11539
* 10200 11539
+ 11582 11583
= 11584 1
+ 11536 11580
+ 11539 11583
= 11587 11569
= 11583 1
+ 10222 11527
+ 10200 1
+ 1 10200
= 11591 11592
spec 15 10222 1437
spec 11593 11527 11594
* 10222 5859
+ 10507 11596
* 10200 51
* 10200 10198
+ 11598 11599
= 11600 1
+ 10222 11596
+ 10200 11599
= 11603 11591
= 11599 1
* 1 11525
* 5 11606
* 5 10202
* 17 11608
= 11609 1
* 64 11525
spec 10516 11525 10517
* 59 11525
* 69 10202
* 1 10202
= 11614 11615
= 70 5859
spec 66 5 1437
spec 11617 1 11618
refl 11613
law 11620
subst 11616 59 64 11619 11621
= 1 11614
* 148 1
* 112 59
= 11624 11625
all 11626
spec 86 5 1437
spec 11627 1 11628
spec 84 11525 11629
subst 11623 11613 11607 11630 11621
subst 11610 11613 11611 11622 11631
subst 11610 11611 11527 11612 11632
* 17 5859
* 5 11634
* 112 10198
* 17 11636
= 11637 70
= 11636 1
* 5859 17
* 10198 1
* 5 311
= 11641 11642
spec 85 17 4432
spec 11643 17 11644
* 70 17
* 148 112
= 11647 1076
= 311 1076
spec 66 17 1437
spec 11649 1 11650
refl 11646
law 11652
subst 11648 70 5859 11651 11653
= 1 11647
spec 10446 1 10447
spec 11626 17 11656
subst 11655 11646 11634 11657 11653
subst 11639 11646 11640 11654 11658
subst 11639 11640 11606 11645 11659
refl 11635
law 11661
subst 11638 11634 11606 11660 11662
* 17 311
= 10534 11664
spec 11627 17 11628
spec 11665 5859 11666
subst 11605 11635 11607 11663 11667
subst 11605 11607 11527 11633 11668
refl 11602
law 11670
subst 11604 11596 11527 11669 11671
+ 1 11599
= 11600 11673
spec 53 10222 1437
refl 11597
law 11676
subst 11674 10507 10222 11675 11677
subst 11601 11602 11590 11672 11678
* 10200 289
+ 11598 10534
= 11680 11681
* 10224 8
* 10224 5
+ 11684 10443
= 11683 11685
all 11686
spec 74 10222 1437
spec 11687 51 11688
spec 11682 5859 11689
subst 11589 11597 11590 11679 11690
subst 11589 11590 11542 11595 11691
refl 11586
law 11693
subst 11588 11580 11542 11692 11694
+ 1 11583
= 11584 11696
= 11582 1
* 51 51
* 51 5859
+ 11699 11700
* 51 10198
+ 11699 11702
= 11703 1
+ 51 11700
+ 51 11702
= 11706 289
spec 56 5859 1437
refl 11705
law 11709
subst 11707 11700 5859 11708 11710
+ 1 11702
= 11703 11712
spec 56 51 1437
refl 11701
law 11715
subst 11713 11699 51 11714 11716
subst 11704 11705 11536 11711 11717
* 51 289
+ 11699 55
= 11719 11720
spec 11002 51 11003
spec 11721 5859 11722
subst 11698 11701 11536 11718 11723
refl 11581
law 11725
subst 11697 11579 11536 11724 11726
subst 11585 11586 11543 11695 11727
* 11538 1
+ 55 10534
= 11729 11730
spec 9747 10222 9748
spec 11731 11536 11732
subst 11541 11581 11543 11728 11733
subst 11541 11543 11530 11578 11734
* 11535 459
* 11538 11519
= 11737 11729
= 11519 1
+ 5859 51
+ 1 10198
= 11555 11741
spec 15 5859 1437
spec 11742 51 11743
s 5859
+ 10198 51
= 1 11746
= 11746 1
+ 5859 0
s 11749
+ 10198 0
s 11751
= 11752 193
add0 5859
law 11754
refl 11750
law 11756
subst 11753 11749 5859 11755 11757
addS 5859 0
law 11759
subst 11748 11750 11745 11758 11760
refl 11740
law 11762
subst 11747 11740 11745 11761 11763
= 11519 193
refl 459
law 11766
subst 11765 70 5859 11651 11767
subst 11739 11745 11740 11764 11768
subst 11739 11740 11536 11744 11769
refl 11736
law 11771
subst 11738 459 11536 11770 11772
* 1 11519
= 11532 11774
= 11531 1
+ 10222 51
spec 11593 51 11594
s 10222
+ 10200 51
= 1 11780
= 11780 1
+ 10222 0
s 11783
+ 10200 0
s 11785
= 11786 193
add0 10222
law 11788
refl 11784
law 11790
subst 11787 11783 10222 11789 11791
addS 10222 0
law 11793
subst 11782 11784 11779 11792 11794
refl 11777
law 11796
subst 11781 11777 11779 11795 11797
= 11531 193
spec 11649 5 11650
refl 464
law 11801
subst 11799 69 10222 11800 11802
subst 11776 11779 11777 11798 11803
subst 11776 11777 11535 11778 11804
refl 465
law 11806
subst 11775 464 11535 11805 11807
subst 11534 11736 11537 11773 11808
subst 11534 11537 11530 11735 11809
subst 11533 465 11530 11810 11807
+ 11529 51
+ 10198 10200
+ 11544 11813
+ 11814 51
= 11815 1
+ 51 11528
+ 11527 11817
+ 11544 289
+ 51 11553
= 11819 11820
* 17 10227
+ 11822 8
+ 11822 1
+ 5 11824
= 11823 11825
all 11826
spec 34 11527 1437
spec 11827 51 11828
spec 11821 11528 11829
+ 11528 51
+ 11527 11831
+ 11813 51
+ 11544 11833
= 11834 11553
= 11833 1
+ 5859 11535
+ 10198 289
= 11838 11570
spec 11562 51 11563
spec 11839 10222 11840
+ 5859 11777
+ 10198 11780
= 11843 11555
refl 11842
law 11845
subst 11844 11777 11535 11778 11846
+ 11813 1
+ 10198 11591
= 11848 11849
+ 6028 5
+ 11851 1
= 11852 11558
all 11853
spec 23 5859 1437
spec 11854 10222 11855
spec 11850 51 11856
subst 11836 11842 11837 11847 11857
subst 11836 11837 11817 11841 11858
refl 11832
law 11860
subst 11835 11831 11817 11859 11861
+ 11814 1
+ 11544 11848
= 11863 11864
+ 11822 5
+ 11866 1
= 11867 11823
all 11868
spec 23 11527 1437
spec 11869 11528 11870
spec 11865 51 11871
subst 11816 11832 11818 11862 11872
subst 11816 11818 11530 11830 11873
s 11529
= 1 11815
+ 11529 0
s 11877
+ 11814 0
s 11879
= 11880 193
add0 11529
law 11882
refl 11878
law 11884
subst 11881 11877 11529 11883 11885
addS 11529 0
law 11887
subst 11816 11878 11875 11886 11888
refl 11812
law 11890
subst 11876 11812 11875 11889 11891
= 11523 193
= 11522 1
* 1 10222
+ 11895 5
+ 1 11896
* 17 11897
* 5 10200
+ 11899 17
+ 5 11900
* 112 11901
= 11902 1
* 17 11896
+ 70 11904
* 112 11900
+ 148 11906
= 11907 1
+ 5859 11904
+ 10198 11906
= 11910 11555
= 11906 1
* 17 11895
+ 11913 69
* 112 11899
+ 11915 406
= 11916 1
+ 11527 69
+ 11544 406
= 11919 11553
refl 11918
law 11921
subst 11920 69 10222 11800 11922
+ 1 406
= 11916 11924
= 11915 1
* 17 10222
* 1 11927
* 5 10896
= 11929 59
= 10896 1
* 10222 17
spec 11665 17 11666
* 69 17
= 10902 1076
refl 11934
law 11936
subst 11935 69 10222 11800 11937
= 1 10902
* 406 1
* 112 70
= 11940 11941
spec 10446 5 10447
spec 11942 17 11943
subst 11939 11934 11927 11944 11937
subst 11931 11934 11932 11938 11945
subst 11931 11932 11526 11933 11946
refl 11928
law 11948
subst 11930 11927 11526 11947 11949
* 5859 10222
spec 11643 10222 11644
* 70 10222
* 148 10200
= 11954 10201
refl 11953
law 11956
subst 11955 70 5859 11651 11957
= 1 11954
spec 11626 10222 11656
subst 11959 11953 11913 11960 11957
subst 11926 11953 11951 11958 11961
subst 11926 11951 11928 11952 11962
subst 11926 11928 11527 11950 11963
refl 11914
law 11965
subst 11925 11913 11527 11964 11966
subst 11917 11918 11542 11923 11967
+ 11899 1
* 112 11969
+ 11915 311
= 11970 11971
spec 10416 11895 10417
spec 11972 5 11973
subst 11912 11914 11542 11968 11974
refl 11909
law 11976
subst 11911 11904 11542 11975 11977
+ 1 11906
= 11907 11979
refl 11905
law 11981
subst 11980 70 5859 11651 11982
subst 11908 11909 11548 11978 11983
spec 10416 1 10417
spec 9595 11896 11985
subst 11903 11905 11548 11984 11986
subst 11903 11548 11529 11565 11987
= 11522 311
= 11521 1
+ 11896 1
+ 11900 5
= 11992 1
+ 11895 13
+ 11899 8
+ 5 11969
= 11995 11996
* 17 10224
+ 11998 8
+ 11998 1
+ 5 12000
= 11999 12001
all 12002
spec 34 11895 1437
spec 12003 1 12004
spec 11997 5 12005
+ 11895 8
+ 11899 18
= 12008 11969
refl 12007
law 12010
subst 12009 8 13 9785 12011
+ 11900 1
+ 11899 25
= 12013 12014
+ 11998 5
+ 12016 1
= 12017 11999
all 12018
spec 23 11895 1437
spec 12019 5 12020
spec 12015 1 12021
subst 11993 12007 11994 12012 12022
subst 11993 11994 11897 12006 12023
= 11521 13
= 11520 1
* 5 11536
* 17 11539
= 12028 1
+ 5 11895
spec 8924 11895 8925
* 5 5859
+ 9579 12032
* 17 10198
+ 9582 12034
= 12035 1
+ 5 12032
+ 17 12034
= 12038 25
= 12034 1
* 64 17
spec 10516 17 10517
* 59 17
* 69 112
= 12044 1076
refl 12043
law 12046
subst 12045 59 64 11619 12047
= 1 12044
spec 84 17 11629
subst 12049 12043 12032 12050 12047
subst 12040 12043 12041 12048 12051
subst 12040 12041 11895 12042 12052
refl 12037
law 12054
subst 12039 12032 11895 12053 12055
+ 1 12034
= 12035 12057
refl 12033
law 12059
subst 12058 9579 5 4243 12060
subst 12036 12037 12030 12056 12061
spec 9611 5859 9612
subst 12029 12033 12030 12062 12063
subst 12029 12030 11896 12031 12064
= 11520 70
refl 460
law 12067
subst 12066 459 11536 11770 12068
subst 12026 12027 11896 12065 12069
refl 461
law 12071
subst 12025 460 11896 12070 12072
subst 11990 11991 11897 12024 12073
refl 462
law 12075
subst 11989 461 11897 12074 12076
subst 11894 11898 11529 11988 12077
refl 463
law 12079
subst 11893 462 11529 12078 12080
subst 11524 11875 11812 11892 12081
subst 11524 11812 11530 11874 12082
subst 11524 11530 465 11811 12083
gen 12084
gen 12085
gen 12086
mp 469 11518 12087
intro 12088
* 6270 5
* 6888 1
s 12091
= 12090 12092
imp 12093 89
all 12094
imp 12095 89
imp 12096 89
all 12097
imp 12098 89
= 58 252
imp 12100 89
all 12101
spec 7658 193 1437
spec 293 1 1437
mp 293 12103 12104
imp 692 186
imp 7509 12106
spec 11175 17 11176
spec 12107 112 12108
+ 193 5
= 12110 17
spec 478 5 1437
+ 6 17
= 12113 1
+ 51 13
+ 168 5
= 1 12116
= 12116 1
+ 4501 5
= 12119 1
+ 51 18
= 12121 289
refl 11033
law 12123
subst 12122 8 13 9785 12124
+ 4501 1
+ 51 25
= 12126 12127
spec 11574 5 11575
spec 12128 1 12129
subst 12120 11033 12115 12125 12130
= 12116 13
= 168 1
+ 5 51
spec 8924 51 8925
= 1 4529
= 4529 1
+ 5 0
s 12138
= 4537 193
add0 5
law 12141
refl 12139
law 12143
subst 12140 12138 5 12142 12144
addS 5 0
law 12146
subst 12137 12139 6 12145 12147
refl 12134
law 12149
subst 12136 12134 6 12148 12150
subst 12133 12134 9743 12135 12151
refl 7
law 12153
subst 12132 6 9743 12152 12154
subst 12118 11572 12115 12131 12155
subst 12117 7 12115 12156 12154
+ 289 5
spec 11574 1 11575
spec 11573 5 12159
= 12113 42
= 6 1
+ 1 51
spec 15 1 1437
spec 14 51 12164
= 1 12134
= 12134 1
+ 1 0
s 12168
= 12139 193
add0 1
law 12171
refl 12169
law 12173
subst 12170 12168 1 12172 12174
addS 1 0
law 12176
subst 12167 12169 193 12175 12177
refl 12163
law 12179
subst 12166 12163 193 12178 12180
subst 12162 12163 289 12165 12181
refl 12110
law 12183
subst 12161 193 289 12182 12184
subst 12114 12158 12115 12160 12185
subst 12114 12115 7 12157 12186
subst 12114 7 17 1437 12187
mp 12111 12112 12188
intro 12189
mp 480 12109 12190
mp 3075 12191 1437
mp 8946 12105 12192
* 7800 5
s 11441
= 12194 12195
imp 12196 89
all 12197
imp 12198 89
imp 12199 89
all 12200
imp 12201 89
* 6270 1
* 6269 6269
* 6269 12204
s 12205
= 12203 12206
imp 12207 89
all 12208
= 289 6269
imp 12210 89
all 12211
imp 12212 89
spec 404 437 1437
= 289 625
imp 12215 89
all 12216
imp 12217 89
imp 302 12218
imp 9106 12219
spec 309 168 1437
spec 12220 252 12221
mp 9102 12222 9137
mp 1643 12223 1437
mp 12213 12214 12224
* 620 747
s 12226
* 12227 5
s 11426
= 12228 12229
imp 12230 89
all 12231
imp 12232 89
imp 12233 89
all 12234
imp 12235 89
* 618 17
* 618 7799
* 12237 12238
+ 12239 5
* 7800 12240
= 12241 12195
imp 12242 89
all 12243
imp 12244 89
* 356 6269
* 3192 12246
+ 12247 1
spec 12234 12248 1437
* 6270 12248
* 6888 12247
s 12251
= 12250 12252
spec 12243 12247 1437
= 12241 1
* 6270 12247
+ 12256 12203
* 7800 12239
+ 12258 12194
= 12259 1
+ 12256 12206
* 7799 7799
* 7799 12262
s 12263
+ 12258 12264
= 12265 1
* 570 12247
s 12267
+ 12256 12268
* 6826 12239
s 12270
+ 12258 12271
= 12272 1
+ 6270 570
* 12274 12247
s 12275
+ 7800 6826
* 12277 12239
s 12278
* 1 12239
s 12280
= 12279 12281
= 1 6917
= 6917 1
+ 356 168
* 12285 569
s 12286
+ 618 356
* 12288 576
s 12289
= 12290 1
+ 6269 570
s 12292
= 1 12277
+ 7800 1
+ 7799 1
s 12296
= 12295 12297
spec 11 6269 1437
spec 12298 570 12299
refl 12274
law 12301
subst 12294 12274 12293 12300 12302
= 12290 193
* 12288 1
+ 628 361
= 12305 12306
+ 620 5
* 12308 1
+ 8382 59
= 12309 12310
all 12311
spec 80 356 1437
spec 12312 168 12313
spec 12307 569 12314
refl 12287
law 12316
subst 12304 12286 12292 12315 12317
subst 12291 12293 12274 12303 12318
s 4325
= 6917 12320
+ 356 17
s 12322
= 1 12288
addS 356 17
law 12325
refl 12285
law 12327
subst 12324 12285 12323 12326 12328
= 620 193
+ 618 112
= 1 12331
refl 12322
law 12333
subst 12332 12322 127 1437 12334
refl 618
law 12336
subst 12330 127 12322 12335 12337
subst 9754 12323 12285 12329 12338
refl 6888
law 12340
subst 12321 618 12285 12339 12341
subst 12284 12287 12274 12319 12342
subst 12283 6888 12274 12343 12341
refl 12276
law 12345
subst 12282 12274 6888 12344 12346
+ 12256 12267
s 12348
+ 12258 12270
s 12350
= 12351 193
= 1 12278
* 12277 1
* 7800 1
* 6826 1
+ 12355 12356
= 12354 12357
+ 12227 5
* 12359 1
* 12227 1
+ 12361 59
= 12360 12362
all 12363
spec 80 6270 1437
spec 12364 570 12365
spec 12358 12247 12366
refl 12275
law 12368
subst 12353 12275 12348 12367 12369
refl 12349
law 12371
subst 12352 12348 12275 12370 12372
addS 12256 12267
law 12374
subst 12273 12349 12276 12373 12375
subst 12273 12276 12252 12347 12376
+ 12258 193
= 12265 12378
= 1 12270
= 12270 1
* 168 3192
* 569 12246
* 12382 12383
* 576 12238
* 1 12385
= 12386 12263
* 356 12237
= 1 12388
= 12388 1
* 168 5
* 356 12391
* 356 17
* 618 12393
= 12394 628
refl 12392
law 12396
subst 12395 12391 569 1437 12397
+ 11899 10198
+ 10222 12399
+ 5 12400
= 1 12394
= 12394 1
+ 5 10222
* 4503 12404
* 4559 10205
= 12406 1
+ 12404 12399
+ 10205 1
+ 17 11591
= 12409 12410
spec 9486 10222 9487
spec 12411 12399 12412
* 51 12404
* 112 12404
+ 12414 12415
* 51 10205
* 127 10205
+ 12417 12418
= 12419 1
+ 12404 12415
+ 10205 12418
= 12422 12409
= 12418 1
+ 10198 11899
+ 1 6028
= 11559 12426
spec 15 10198 1437
spec 12427 11899 12428
* 112 10222
+ 148 12430
* 127 10200
+ 146 12432
= 12433 1
+ 10198 12430
+ 6028 12432
= 12436 11559
= 12432 1
* 5 406
* 17 4164
= 12440 70
refl 12439
law 12442
subst 12441 406 10200 10603 12443
* 10198 17
* 6028 1
* 17 3729
= 12446 12447
spec 11627 112 11628
spec 12448 17 12449
* 148 17
* 146 112
= 12452 1076
refl 12451
law 12454
subst 12453 148 10198 10931 12455
= 1 12452
* 146 1
* 127 70
= 12458 12459
spec 4450 5 4451
spec 12460 17 12461
subst 12457 12451 12430 12462 12455
subst 12438 12451 12445 12456 12463
subst 12438 12445 12439 12450 12464
subst 12438 12439 11899 12444 12465
refl 12435
law 12467
subst 12437 12430 11899 12466 12468
+ 1 12432
= 12433 12470
refl 12431
law 12472
subst 12471 148 10198 10931 12473
subst 12434 12435 12425 12469 12474
* 127 25
+ 146 3729
= 12476 12477
* 252 8
+ 4446 3734
= 12479 12480
all 12481
spec 74 112 1437
spec 12482 5 12483
spec 12478 10222 12484
subst 12424 12431 12425 12475 12485
subst 12424 12425 12399 12429 12486
refl 12421
law 12488
subst 12423 12415 12399 12487 12489
+ 1 12418
= 12419 12491
= 12417 1
* 51 10222
+ 218 12494
+ 5234 10977
= 12496 1
+ 5 12494
+ 17 10977
= 12499 25
spec 56 10222 1437
refl 12498
law 12502
subst 12500 12494 10222 12501 12503
+ 1 10977
= 12496 12505
refl 12495
law 12507
subst 12506 218 5 10991 12508
subst 12497 12498 12404 12504 12509
spec 10998 10222 11004
subst 12493 12495 12404 12510 12511
refl 12416
law 12513
subst 12492 12414 12404 12512 12514
subst 12420 12421 12408 12490 12515
spec 11098 12404 11099
subst 12407 12416 12408 12516 12517
subst 12407 12408 12401 12413 12518
* 4503 12391
* 4559 12393
= 12521 11096
= 12393 1
* 4501 5
* 4503 17
= 12525 1
+ 218 69
+ 5234 406
= 12528 1
+ 5 69
+ 17 406
= 12531 25
refl 12530
law 12533
subst 12532 69 10222 11800 12534
= 12528 11924
refl 12527
law 12537
subst 12536 218 5 10991 12538
subst 12529 12530 12404 12535 12539
= 11078 11081
spec 9747 17 9748
spec 12541 5 12542
subst 12526 12527 12404 12540 12543
= 12393 5859
refl 12391
law 12546
subst 12545 168 4501 4549 12547
subst 12523 12524 12404 12544 12548
refl 12520
law 12550
subst 12522 12391 12404 12549 12551
* 1 12393
= 12394 12553
subst 12554 356 4503 10577 12397
subst 12403 12520 12405 12552 12555
subst 12403 12405 12401 12519 12556
subst 12402 12392 12401 12557 12397
+ 5 10198
* 4501 12559
+ 17 6028
* 4503 12561
= 12562 1
+ 10222 11899
+ 12559 12564
+ 10200 11998
+ 12561 12566
= 12567 1
+ 10198 12564
+ 5 12569
+ 6028 12566
+ 17 12571
= 12572 25
= 12571 1
+ 10222 12425
+ 6028 11998
+ 10200 12576
= 12577 11591
refl 12575
law 12579
subst 12578 12425 12399 12429 12580
+ 6028 11591
+ 10200 11559
= 12582 12583
+ 854 8
+ 854 1
+ 5 12586
= 12585 12587
all 12588
spec 34 10198 1437
spec 12589 10222 12590
spec 12584 11899 12591
subst 12574 12575 12400 12581 12592
refl 12570
law 12594
subst 12573 12569 12400 12593 12595
+ 12561 1
+ 17 11559
= 12597 12598
spec 9486 10198 9487
spec 12599 12564 12600
subst 12568 12570 12401 12596 12601
* 51 12559
* 17 12559
+ 12603 12604
* 51 12561
* 112 12561
+ 12606 12607
= 12608 1
+ 12559 12604
+ 12561 12607
= 12611 12597
= 12607 1
+ 69 12034
* 112 6028
+ 406 12615
= 12616 1
+ 10222 12034
+ 10200 12615
= 12619 11591
= 12615 1
* 10222 112
spec 11665 112 11666
* 406 127
= 12624 3654
refl 12044
law 12626
subst 12625 69 10222 11800 12627
= 1 12624
spec 11942 112 11943
subst 12629 12044 12034 12630 12627
subst 12621 12044 12622 12628 12631
subst 12621 12622 11899 12623 12632
refl 12618
law 12634
subst 12620 12034 11899 12633 12635
+ 1 12615
= 12616 12637
refl 12614
law 12639
subst 12638 69 10222 11800 12640
subst 12617 12618 12564 12636 12641
* 112 25
+ 406 311
= 12643 12644
spec 10416 5 10417
spec 12645 10198 12646
subst 12613 12614 12564 12642 12647
refl 12610
law 12649
subst 12612 12604 12564 12648 12650
+ 1 12607
= 12608 12652
= 12606 1
+ 218 11702
* 51 6028
+ 5234 12656
= 12657 1
+ 5 11702
+ 17 12656
= 12660 25
spec 56 10198 1437
refl 12659
law 12663
subst 12661 11702 10198 12662 12664
+ 1 12656
= 12657 12666
refl 12655
law 12668
subst 12667 218 5 10991 12669
subst 12658 12659 12559 12665 12670
spec 10998 10198 11004
subst 12654 12655 12559 12671 12672
refl 12605
law 12674
subst 12653 12603 12559 12673 12675
subst 12609 12610 12565 12651 12676
spec 12541 12559 12542
subst 12563 12605 12565 12677 12678
subst 12563 12565 12401 12602 12679
* 4501 3192
* 4503 12237
= 12682 11078
= 12237 1
* 4503 5
* 4559 17
= 12686 1
+ 218 148
+ 5234 146
= 12689 1
+ 5 148
+ 17 146
= 12692 25
refl 12691
law 12694
subst 12693 148 10198 10931 12695
+ 1 146
= 12689 12697
refl 12688
law 12699
subst 12698 218 5 10991 12700
subst 12690 12691 12559 12696 12701
spec 11098 5 11099
subst 12687 12688 12559 12702 12703
= 12237 5859
refl 3192
law 12706
subst 12705 356 4503 10577 12707
subst 12684 12685 12559 12704 12708
refl 12681
law 12710
subst 12683 3192 12559 12709 12711
* 1 12237
= 12388 12713
refl 12382
law 12715
subst 12714 168 4501 4549 12716
subst 12390 12681 12560 12712 12717
subst 12390 12560 12401 12680 12718
subst 12390 12401 12392 12558 12719
subst 12390 12392 6269 12398 12720
subst 12389 12382 6269 12721 12716
* 7799 1
= 12723 12263
= 1 12385
= 12385 1
* 569 356
* 12727 6269
* 576 618
* 12729 7799
* 1 7799
= 12730 12731
* 576 1
= 12733 4325
spec 66 569 1437
spec 12734 356 12735
refl 12728
law 12737
subst 12732 12727 6269 12736 12738
= 1 12730
* 12729 1
* 576 628
= 12741 12742
* 747 5
* 12744 1
* 747 59
= 12745 12746
all 12747
spec 86 569 1437
spec 12748 356 12749
spec 12743 6269 12750
subst 12740 12728 12383 12751 12738
subst 12726 12728 12204 12739 12752
refl 12383
law 12754
subst 12725 12383 12204 12753 12755
refl 12205
law 12757
subst 12724 12204 12383 12756 12758
subst 12387 6269 12382 12722 12759
* 12237 1
* 6826 12761
* 12388 12733
= 12762 12763
* 6872 59
* 747 1
* 625 12766
= 12765 12767
all 12768
* 5148 59
* 1049 70
= 12770 12771
all 12772
all 12773
spec 412 168 1437
spec 12774 569 12775
spec 12769 3192 12776
spec 12764 12246 12777
subst 12381 12384 12205 12760 12778
refl 12267
law 12780
subst 12380 12267 12205 12779 12781
refl 12261
law 12783
subst 12379 12205 12267 12782 12784
subst 12266 12269 12252 12377 12785
+ 12258 1
= 12259 12787
refl 12257
law 12789
subst 12788 12203 12206 1437 12790
subst 12260 12261 12252 12786 12791
+ 12239 1
* 7800 12793
+ 12258 12355
= 12794 12795
* 12227 8
+ 12228 12361
= 12797 12798
all 12799
spec 74 6270 1437
spec 12800 12247 12801
spec 12796 1 12802
subst 12255 12257 12252 12792 12803
mp 12253 12254 12804
intro 12805
mp 12245 12249 12806
intro 12807
mp 12236 1437 12808
intro 12809
gen 12810
mp 12209 12225 12811
intro 12812
dne 12813
mp 12202 1437 12814
intro 12815
gen 12816
mp 12102 12193 12817
intro 12818
dne 12819
mp 12099 1437 12820
intro 12821
gen 12822
mp 435 1437 12823
intro 12824
dne 12825
intro 12826
intro 12827
intro 12828
intro 12829
gen 12830
gen 12831
gen 12832
gen 12833
mp 458 12089 12834
intro 12835
* 4164 69
= 12837 1
* 112 83
* 112 69
* 127 12840
= 12841 1
* 112 10515
* 146 148
= 1 12844
spec 12460 70 12461
refl 408
law 12847
subst 12845 408 12843 12846 12848
= 12841 3729
= 12840 1
* 17 148
= 1 12852
= 12852 1
= 12852 70
refl 10515
law 12856
subst 12855 70 5859 11651 12857
subst 12854 12032 11895 12053 12858
subst 12853 10515 11895 12859 12857
* 17 64
= 12430 1
* 1 69
= 12439 59
refl 12863
law 12865
subst 12864 69 10222 11800 12866
* 5859 5
spec 11643 5 11644
* 70 5
= 12451 5859
refl 12870
law 12872
subst 12871 70 5859 11651 12873
= 1 12451
spec 11626 5 11656
subst 12875 12870 12861 12876 12873
subst 12862 12870 12868 12874 12877
subst 12862 12868 12863 12869 12878
subst 12862 12863 11895 12867 12879
= 12840 311
refl 83
law 12882
subst 12881 59 64 11619 12883
subst 12851 12861 11895 12880 12884
subst 12851 11895 10515 12860 12885
refl 12839
law 12887
subst 12850 83 10515 12886 12888
subst 12842 12843 408 12849 12889
spec 10911 59 10912
subst 12838 12839 408 12890 12891
gen 12892
gen 12893
gen 12894
gen 12895
mp 413 12836 12896
intro 12897
spec 395 1 1437
mp 302 12899 1437
* 168 1
* 17 11525
s 12902
= 12901 12903
imp 12904 89
all 12905
imp 12906 89
s 59
* 6 12908
= 12909 399
spec 12905 12908 1437
s 64
* 193 12912
* 1 1
* 1 12914
s 12915
= 12913 12916
subst 3690 5 193 1437 3698
* 6 5
s 12919
* 6507 12920
= 12921 1
+ 12914 12915
+ 12914 12923
+ 12914 12924
+ 1 12925
+ 1 12926
+ 1 12927
+ 51 12928
+ 51 12929
* 193 193
* 193 12931
s 12932
* 6 6
* 6 12934
s 12935
= 1 12936
= 12936 1
+ 12929 51
+ 397 398
+ 397 12940
+ 397 12941
+ 5 12942
+ 5 12943
+ 5 12944
+ 51 12945
+ 12946 51
= 12947 1
+ 12928 51
+ 51 12949
+ 12945 51
+ 51 12951
= 12952 289
= 12951 1
+ 51 12927
+ 1 12955
spec 11034 12927 11036
+ 12927 51
+ 1 12958
+ 12944 51
+ 5 12960
= 12961 8
= 12960 1
+ 51 12926
+ 1 12964
spec 11034 12926 11036
+ 12926 51
+ 1 12967
+ 12943 51
+ 5 12969
= 12970 8
= 12969 1
+ 51 12925
+ 1 12973
spec 11034 12925 11036
+ 12925 51
+ 1 12976
+ 12942 51
+ 5 12978
= 12979 8
= 12978 1
+ 51 12924
+ 12914 12982
+ 397 289
+ 397 1
+ 51 12985
= 12984 12986
+ 11525 8
+ 11525 1
+ 5 12989
= 12988 12990
all 12991
spec 34 12914 1437
spec 12992 51 12993
spec 12987 12924 12994
+ 12924 51
+ 12914 12996
+ 12941 51
+ 397 12998
= 12999 12985
= 12998 1
+ 51 12923
+ 12914 13002
spec 12987 12923 12994
+ 12923 51
+ 12914 13005
+ 12940 51
+ 397 13007
= 13008 12985
= 13007 1
+ 51 12915
+ 12914 13011
spec 12987 12915 12994
+ 12915 51
+ 12914 13014
+ 398 51
+ 397 13016
= 13017 12985
+ 398 1
+ 1 398
= 13019 13020
spec 15 12915 1437
spec 13021 51 13022
refl 13015
law 13024
subst 13018 13014 13011 13023 13025
+ 12940 1
+ 397 13019
= 13027 13028
+ 11525 5
+ 13030 1
= 13031 12988
all 13032
spec 23 12914 1437
spec 13033 12915 13034
spec 13029 51 13035
subst 13010 13015 13012 13026 13036
subst 13010 13012 13002 13013 13037
refl 13006
law 13039
subst 13009 13005 13002 13038 13040
+ 12941 1
+ 397 13027
= 13042 13043
spec 13033 12923 13034
spec 13044 51 13045
subst 13001 13006 13003 13041 13046
subst 13001 13003 12982 13004 13047
refl 12997
law 13049
subst 13000 12996 12982 13048 13050
+ 12942 1
+ 397 13042
= 13052 13053
spec 13033 12924 13034
spec 13054 51 13055
subst 12981 12997 12983 13051 13056
subst 12981 12983 12973 12995 13057
refl 12977
law 13059
subst 12980 12976 12973 13058 13060
+ 12943 1
+ 5 13052
= 13062 13063
spec 22 12925 9528
spec 13064 51 13065
subst 12972 12977 12974 13061 13066
subst 12972 12974 12964 12975 13067
refl 12968
law 13069
subst 12971 12967 12964 13068 13070
+ 12944 1
+ 5 13062
= 13072 13073
spec 22 12926 9528
spec 13074 51 13075
subst 12963 12968 12965 13071 13076
subst 12963 12965 12955 12966 13077
refl 12959
law 13079
subst 12962 12958 12955 13078 13080
+ 12945 1
+ 5 13072
= 13082 13083
spec 22 12927 9528
spec 13084 51 13085
subst 12954 12959 12956 13081 13086
subst 12954 12956 12929 12957 13087
refl 12950
law 13089
subst 12953 12949 12929 13088 13090
+ 12946 1
+ 51 13082
= 13092 13093
spec 11574 12928 11575
spec 13094 51 13095
subst 12948 12950 12930 13091 13096
s 12929
= 1 12947
+ 12929 0
s 13100
+ 12946 0
s 13102
= 13103 193
add0 12929
law 13105
refl 13101
law 13107
subst 13104 13100 12929 13106 13108
addS 12929 0
law 13110
subst 12948 13101 13098 13109 13111
refl 12939
law 13113
subst 13099 12939 13098 13112 13114
= 12936 193
= 12935 1
+ 1 12914
+ 1 13118
+ 51 13119
* 289 13120
+ 5 397
+ 5 13122
+ 51 13123
* 9743 13124
= 13125 1
+ 1 12924
+ 13120 13127
+ 5 12941
+ 13124 13129
= 13130 1
+ 13119 13127
+ 51 13132
+ 13123 13129
+ 51 13134
= 13135 289
= 13134 1
+ 13118 13127
+ 1 13138
+ 13122 13129
+ 5 13140
= 13141 8
= 13140 1
+ 12914 13127
+ 1 13144
+ 397 13129
+ 5 13146
= 13147 8
+ 397 8
+ 5 12985
= 13149 13150
spec 12992 1 12993
spec 13151 12924 13152
refl 13145
law 13154
subst 13148 13144 12926 13153 13155
+ 13122 1
= 13157 13150
spec 22 12914 9528
spec 13158 13127 13159
subst 13143 13145 12927 13156 13160
refl 13139
law 13162
subst 13142 13138 12927 13161 13163
+ 13123 1
+ 5 13157
= 13165 13166
spec 22 13118 9528
spec 13167 13127 13168
subst 13137 13139 12928 13164 13169
refl 13133
law 13171
subst 13136 13132 12928 13170 13172
+ 13124 1
+ 51 13165
= 13174 13175
spec 11574 13119 11575
spec 13176 13127 13177
subst 13131 13133 12929 13173 13178
* 51 13120
* 1 13120
+ 13180 13181
* 51 13124
* 5 13124
+ 13183 13184
= 13185 1
+ 13120 13181
+ 13124 13184
= 13188 13174
= 13184 1
* 1 13119
+ 52 13191
* 5 13123
+ 9579 13193
= 13194 1
+ 1 13191
+ 5 13193
= 13197 8
= 13193 1
* 1 13118
+ 12914 13200
* 5 13122
+ 397 13202
= 13203 12985
* 5 8
+ 397 59
= 13205 13206
spec 73 1 9632
spec 13207 12914 13208
refl 13201
law 13210
subst 13204 13200 12923 13209 13211
spec 13207 13118 13208
subst 13199 13201 12924 13212 13213
refl 13196
law 13215
subst 13198 13191 12924 13214 13216
+ 1 13193
= 13194 13218
refl 13192
law 13220
subst 13219 52 1 9640 13221
subst 13195 13196 13127 13217 13222
spec 9647 13119 9648
subst 13190 13192 13127 13223 13224
refl 13187
law 13226
subst 13189 13181 13127 13225 13227
+ 1 13184
= 13185 13229
= 13183 1
* 51 13119
+ 11699 13232
* 51 13123
+ 11699 13234
= 13235 1
+ 51 13232
+ 51 13234
= 13238 289
= 13234 1
* 51 13118
+ 55 13241
* 51 13122
+ 218 13243
= 13244 1
+ 1 13241
+ 5 13243
= 13247 8
= 13243 1
* 51 12914
+ 55 13250
* 51 397
+ 218 13252
= 13253 1
+ 1 13250
+ 5 13252
= 13256 8
spec 56 12914 1437
refl 13255
law 13259
subst 13257 13250 12914 13258 13260
+ 1 13252
= 13253 13262
refl 13251
law 13264
subst 13263 55 1 10129 13265
subst 13254 13255 13118 13261 13266
spec 11002 1 11003
spec 11001 12914 13268
subst 13249 13251 13118 13267 13269
refl 13246
law 13271
subst 13248 13241 13118 13270 13272
+ 1 13243
= 13244 13274
refl 13242
law 13276
subst 13275 55 1 10129 13277
subst 13245 13246 13119 13273 13278
spec 11001 13118 13268
subst 13240 13242 13119 13279 13280
refl 13237
law 13282
subst 13239 13232 13119 13281 13283
+ 1 13234
= 13235 13285
refl 13233
law 13287
subst 13286 11699 51 11714 13288
subst 13236 13237 13120 13284 13289
spec 11721 13119 11722
subst 13231 13233 13120 13290 13291
refl 13182
law 13293
subst 13230 13180 13120 13292 13294
subst 13186 13187 13128 13228 13295
spec 9747 1 9748
spec 9746 13120 13297
subst 13126 13182 13128 13296 13298
subst 13126 13128 12929 13179 13299
* 289 12931
* 9743 12934
= 13302 9744
= 12934 1
* 289 289
* 9743 9743
= 13306 1
+ 289 13118
spec 11573 13118 12159
* 1 289
+ 11719 13310
* 51 9743
* 5 9743
+ 13312 13313
= 13314 1
+ 289 13310
+ 9743 13313
= 13317 11572
= 13313 1
+ 52 12914
+ 9579 397
+ 1 397
= 13321 13322
refl 13320
law 13324
subst 13323 52 1 9640 13325
spec 9647 1 9648
subst 13319 13320 13118 13326 13327
refl 13316
law 13329
subst 13318 13310 13118 13328 13330
+ 1 13313
= 13314 13332
= 13312 1
+ 11699 218
= 13335 1
+ 51 55
+ 51 218
= 13338 289
refl 13337
law 13340
subst 13339 55 1 10129 13341
+ 1 218
= 13335 13343
refl 11720
law 13345
subst 13344 11699 51 11714 13346
subst 13336 13337 289 13342 13347
spec 11721 1 11722
subst 13334 11720 289 13348 13349
refl 13311
law 13351
subst 13333 11719 289 13350 13352
subst 13315 13316 13308 13331 13353
spec 9746 289 13297
subst 13307 13311 13308 13354 13355
subst 13307 13308 13120 13309 13356
* 289 193
* 9743 6
= 13359 9744
refl 13358
law 13361
subst 13360 193 289 12182 13362
* 1 6
= 12934 13364
refl 12931
law 13366
subst 13365 193 289 12182 13367
subst 13304 13358 13305 13363 13368
subst 13304 13305 13120 13357 13369
refl 13301
law 13371
subst 13303 12931 13120 13370 13372
* 1 12934
= 12935 13374
refl 12932
law 13376
subst 13375 193 289 12182 13377
subst 13117 13301 13121 13373 13378
subst 13117 13121 12929 13300 13379
refl 12933
law 13381
subst 13116 12932 12929 13380 13382
subst 12938 13098 12939 13115 13383
subst 12938 12939 12930 13097 13384
subst 12937 12933 12930 13385 13382
+ 51 289
+ 51 13118
* 13387 13388
+ 51 9743
+ 51 13122
* 13390 13391
= 13392 1
+ 1 13127
+ 51 13394
+ 13388 13395
+ 5 13129
+ 51 13397
+ 13391 13398
= 13399 1
+ 13118 13395
+ 51 13401
+ 13122 13398
+ 51 13403
= 13404 289
= 13403 1
+ 12914 13395
+ 1 13407
+ 397 13398
+ 5 13409
= 13410 8
= 13409 1
+ 12914 13394
+ 51 13413
+ 397 13397
+ 51 13415
= 13416 289
= 13415 1
spec 13151 13127 13152
subst 13418 13145 12927 13156 13419
refl 13414
law 13421
subst 13417 13413 12927 13420 13422
spec 12987 13394 12994
subst 13412 13414 12955 13423 13424
refl 13408
law 13426
subst 13411 13407 12955 13425 13427
spec 13158 13395 13159
subst 13406 13408 12956 13428 13429
subst 13406 12956 12929 12957 13430
refl 13402
law 13432
subst 13405 13401 12929 13431 13433
+ 13391 1
+ 51 13157
= 13435 13436
spec 11574 13118 11575
spec 13437 13395 13438
subst 13400 13402 12930 13434 13439
* 51 13388
* 289 13388
+ 13441 13442
* 51 13391
* 9743 13391
+ 13444 13445
= 13446 1
+ 13388 13442
+ 13391 13445
= 13449 13435
= 13445 1
+ 1 12923
+ 13388 13452
+ 5 12940
+ 13391 13454
= 13455 1
+ 13118 13452
+ 51 13457
+ 13122 13454
+ 51 13459
= 13460 289
= 13459 1
+ 12914 13452
+ 1 13463
+ 397 13454
+ 5 13465
= 13466 8
spec 13151 12923 13152
refl 13464
law 13469
subst 13467 13463 13127 13468 13470
spec 13158 13452 13159
subst 13462 13464 13394 13471 13472
refl 13458
law 13474
subst 13461 13457 13394 13473 13475
spec 13437 13452 13438
subst 13456 13458 13395 13476 13477
* 1 13388
+ 13441 13479
* 5 13391
+ 13444 13481
= 13482 1
+ 13388 13479
+ 13391 13481
= 13485 13435
= 13481 1
+ 52 13200
+ 9579 13202
= 13489 1
+ 1 13200
+ 5 13202
= 13492 8
refl 13491
law 13494
subst 13493 13200 12923 13209 13495
+ 1 13202
= 13489 13497
refl 13488
law 13499
subst 13498 52 1 9640 13500
subst 13490 13491 13452 13496 13501
spec 9647 13118 9648
subst 13487 13488 13452 13502 13503
refl 13484
law 13505
subst 13486 13479 13452 13504 13506
+ 1 13481
= 13482 13508
= 13444 1
+ 11699 13241
+ 11699 13243
= 13512 1
+ 51 13241
+ 51 13243
= 13515 289
refl 13514
law 13517
subst 13516 13241 13118 13270 13518
= 13512 13274
refl 13511
law 13521
subst 13520 11699 51 11714 13522
subst 13513 13514 13388 13519 13523
spec 11721 13118 11722
subst 13510 13511 13388 13524 13525
refl 13480
law 13527
subst 13509 13441 13388 13526 13528
subst 13483 13484 13453 13507 13529
spec 9746 13388 13297
subst 13451 13480 13453 13530 13531
subst 13451 13453 13395 13478 13532
refl 13448
law 13534
subst 13450 13442 13395 13533 13535
+ 1 13445
= 13446 13537
refl 13443
law 13539
subst 13538 13441 13388 13526 13540
subst 13447 13448 13396 13536 13541
* 13390 1
+ 55 9744
= 13543 13544
spec 9747 289 9748
spec 13545 13388 13546
subst 13393 13443 13396 13542 13547
subst 13393 13396 12930 13440 13548
* 193 1
s 13550
* 13387 13551
* 13390 12920
= 13553 13543
= 12920 1
+ 13118 51
+ 13122 51
= 13557 1
+ 51 12914
+ 1 13559
spec 11034 12914 11036
+ 12914 51
+ 1 13562
+ 397 51
+ 5 13564
= 13565 8
= 12985 13322
spec 15 12914 1437
spec 13567 51 13568
refl 13563
law 13570
subst 13566 13562 13559 13569 13571
spec 13158 51 13159
subst 13558 13563 13560 13572 13573
subst 13558 13560 13388 13561 13574
s 13118
= 1 13557
+ 13118 0
s 13578
+ 13122 0
s 13580
= 13581 193
add0 13118
law 13583
refl 13579
law 13585
subst 13582 13578 13118 13584 13586
addS 13118 0
law 13588
subst 13558 13579 13576 13587 13589
refl 13556
law 13591
subst 13577 13556 13576 13590 13592
= 12920 193
= 12919 1
* 289 1
* 9743 5
= 13597 1
+ 55 12914
+ 218 397
= 13600 13322
refl 13599
law 13602
subst 13601 55 1 10129 13603
spec 9746 1 13297
subst 13598 13599 13118 13604 13605
= 12919 64
refl 13550
law 13608
subst 13607 193 289 12182 13609
subst 13595 13596 13118 13606 13610
refl 13551
law 13612
subst 13594 13550 13118 13611 13613
subst 13555 13576 13556 13593 13614
subst 13555 13556 13388 13575 13615
refl 13552
law 13617
subst 13554 13551 13388 13616 13618
* 1 12920
= 12921 13620
s 193
= 6507 1
+ 289 51
+ 9743 51
= 13625 1
+ 51 12163
+ 51 12134
= 13628 289
refl 13627
law 13630
subst 13629 12163 289 12165 13631
spec 11573 51 12159
subst 13626 13627 13387 13632 13633
s 289
= 1 13625
+ 289 0
s 13637
+ 9743 0
s 13639
= 13640 193
add0 289
law 13642
refl 13638
law 13644
subst 13641 13637 289 13643 13645
addS 289 0
law 13647
subst 13626 13638 13635 13646 13648
refl 13624
law 13650
subst 13636 13624 13635 13649 13651
= 6507 193
refl 13622
law 13654
subst 13653 193 289 12182 13655
subst 13623 13635 13624 13652 13656
subst 13623 13624 13387 13634 13657
* 13622 13551
refl 13659
law 13660
subst 13621 13622 13387 13658 13661
subst 12922 13552 13389 13619 13662
subst 12922 13389 12930 13549 13663
subst 12922 12930 12933 13386 13664
subst 12917 193 5 12918 13665
mp 12910 12911 13666
intro 13667
mp 12907 1437 13668
intro 13669
gen 13670
mp 196 12900 13671
intro 13672
dne 13673
intro 13674
gen 13675
mp 405 12898 13676
intro 13677
spec 198 1 1437
mp 302 3555 1437
mp 2414 13680 3562
intro 13681
mp 192 13679 13682
intro 13683
gen 13684
mp 396 13678 13685
intro 13686
imp 383 89
all 13688
= 8177 17
imp 13690 89
all 13691
imp 13692 89
imp 13693 89
imp 673 13694
imp 13695 89
imp 13696 89
all 13697
imp 13698 89
* 193 5
spec 373 13700 1437
spec 13699 17 13701
imp 681 89
all 13703
imp 13704 89
spec 13703 1 1437
imp 8184 681
* 438 1
+ 13708 5
= 13709 569
imp 13710 89
all 13711
imp 13712 89
imp 13713 89
imp 5993 13714
imp 13715 89
imp 13716 6002
all 13717
= 376 576
imp 13719 89
all 13720
imp 13721 89
imp 13722 89
imp 242 13723
imp 13724 89
= 576 244
imp 13726 89
all 13727
imp 13728 89
imp 13729 89
imp 242 13730
imp 13731 89
imp 13725 13732
all 13733
all 13734
spec 387 112 1437
spec 13735 17 13736
spec 13718 5 13737
spec 13707 1 13738
mp 383 13739 1437
mp 251 13706 13740
intro 13741
mp 13705 1437 13742
intro 13743
gen 13744
mp 13689 13702 13745
intro 13746
dne 13747
gen 13748
gen 13749
gen 13750
mp 394 13687 13751
intro 13752
mp 382 1437 8323
intro 13754
dne 13755
mp 242 1437 13756
mp 380 1437 1437
intro 13758
intro 13759
mp 382 1437 13760
intro 13761
dne 13762
spec 521 1 1437
= 1 8336
subst 13765 376 127 1437 8344
subst 1604 376 244 8345 13766
mp 245 13764 13767
intro 13768
mp 523 1437 13769
intro 13770
gen 13771
mp 379 13763 13772
intro 13773
dne 13774
mp 248 13757 13775
intro 13776
intro 13777
gen 13778
gen 13779
gen 13780
gen 13781
mp 388 13753 13782
intro 13783
= 362 168
imp 13785 89
all 13786
imp 13787 89
imp 13788 89
imp 360 13789
imp 13790 89
imp 13791 89
all 13792
imp 13793 89
imp 372 13794
all 13795
= 7 168
imp 13797 89
all 13798
imp 13799 89
+ 12901 5
= 13801 0
imp 13802 89
all 13803
imp 13804 89
imp 13805 89
imp 13800 13806
imp 13807 89
imp 13808 89
all 13809
imp 13810 89
ind 372
+ 58 0
= 13813 0
imp 13814 89
all 13815
imp 13816 89
imp 13817 89
imp 293 13818
imp 13819 89
spec 13809 0 1437
mp 293 1437 12104
* 193 0
+ 13823 0
= 13824 0
spec 13815 0 1437
* 6 0
+ 13827 0
= 13828 1
mul0 193
law 13830
add0 13823
law 13832
subst 13829 13823 0 13831 13833
mp 13825 13826 13834
intro 13835
mp 13817 13822 13836
intro 13837
mp 13820 13821 13838
intro 13839
mp 13811 13812 13840
+ 628 5
= 13842 356
imp 13843 89
all 13844
imp 13845 89
imp 13846 89
imp 11197 13847
imp 13848 89
imp 13849 89
all 13850
imp 13851 89
mp 366 1437 1437
intro 13853
intro 13854
mp 368 1437 13855
intro 13856
dne 13857
+ 8382 5
= 13859 618
imp 13860 89
all 13861
imp 13862 89
imp 13863 89
imp 11284 13864
imp 13865 89
imp 13866 89
all 13867
imp 13868 89
= 6 356
imp 13870 89
= 6208 618
imp 13872 89
all 13873
imp 13874 89
+ 628 168
= 13876 356
imp 13877 89
all 13878
imp 13879 89
imp 13880 89
imp 13875 13881
imp 13882 89
spec 13867 6 1437
imp 12133 89
= 6213 5
imp 13886 89
all 13887
imp 13888 89
imp 13885 13889
imp 5345 13890
spec 210 6 1437
spec 13891 356 13892
mp 7530 13893 1437
mp 13871 13894 1437
mp 13875 1437 13895
+ 361 6
= 13897 168
spec 13878 1 1437
+ 625 168
= 13900 1
s 362
s 8366
= 13903 193
refl 13902
law 13905
subst 13904 362 17 1437 13906
addS 361 5
law 13908
subst 13901 13902 168 13907 13909
mp 13898 13899 13910
intro 13911
mp 13880 13896 13912
intro 13913
mp 13883 13884 13914
intro 13915
mp 13869 1437 13916
intro 13917
+ 628 0
= 13919 356
imp 13920 89
all 13921
imp 13922 89
imp 13923 89
imp 9106 13924
imp 13925 89
spec 13867 0 1437
spec 293 112 1437
mp 9106 1437 13928
* 356 193
+ 13930 0
= 13931 168
spec 13921 193 1437
+ 8805 0
= 13934 1
+ 361 356
= 8650 1
+ 64 1
+ 64 168
= 13938 13939
= 1 618
= 1 168
refl 6
law 13943
subst 13942 6 356 1437 13944
refl 356
law 13946
subst 13941 356 6 13945 13947
+ 58 6
refl 13949
law 13950
subst 13940 6 356 13948 13951
subst 13937 13897 168 13910 13952
mulS 356 1
law 13954
add0 13930
law 13956
subst 13935 13930 13936 13955 13957
subst 13935 13936 168 13953 13958
mp 13932 13933 13959
intro 13960
mp 13923 13929 13961
intro 13962
mp 13926 13927 13963
intro 13964
mp 13869 1437 13965
intro 13966
mp 13871 13918 13967
intro 13968
dne 13969
mp 13869 1437 13970
intro 13971
gen 13972
mp 365 13858 13973
intro 13974
dne 13975
intro 13976
mp 368 1437 8540
intro 13978
dne 13979
mp 360 13977 13980
mp 13852 1437 13981
intro 13982
gen 13983
mp 371 1437 13984
intro 13985
dne 13986
intro 13987
gen 13988
mp 13796 13841 13989
gen 13990
mp 374 13784 13991
intro 13992
= 8 356
imp 13994 89
all 13995
imp 13996 89
imp 13997 341
imp 302 13998
all 13999
imp 14000 345
imp 14001 89
imp 14002 89
imp 302 14003
imp 14004 89
imp 14005 89
all 14006
imp 14007 89
imp 353 14008
all 14009
imp 1365 341
imp 302 14011
all 14012
imp 14013 200
imp 14014 89
imp 14015 89
imp 302 14016
imp 14017 89
imp 14018 89
all 14019
imp 14020 89
ind 353
= 59 168
imp 14023 89
all 14024
imp 14025 89
imp 1365 14026
imp 302 14027
all 14028
imp 102 89
imp 14029 14030
imp 14031 89
imp 14032 89
imp 293 14033
imp 14034 89
spec 14019 193 1437
= 289 0
imp 14037 89
all 14038
imp 14039 89
spec 181 0 1437
spec 2562 0 2565
mp 302 14042 1437
mp 1365 14043 1437
mp 14040 14041 14044
intro 14045
dne 14046
intro 14047
intro 14048
gen 14049
mp 14029 1437 14050
mp 102 14051 8159
intro 14052
mp 14032 13822 14053
intro 14054
mp 14035 14036 14055
intro 14056
mp 14021 14022 14057
= 8 618
imp 14059 89
all 14060
imp 14061 89
imp 14062 341
imp 302 14063
all 14064
imp 692 89
imp 14065 14066
imp 14067 89
imp 14068 89
imp 302 14069
imp 14070 89
imp 14071 89
all 14072
imp 14073 89
* 5 168
= 289 14075
imp 14076 89
all 14077
imp 14078 89
* 17 356
= 59 14080
imp 14081 89
all 14082
imp 14083 89
imp 13997 14084
imp 302 14085
all 14086
= 113 14075
imp 14088 89
all 14089
imp 14090 89
imp 14091 89
imp 14087 14092
imp 14093 89
imp 14094 89
imp 14079 14095
imp 14096 89
spec 14072 13364 1437
= 289 168
imp 14099 89
all 14100
imp 14101 89
spec 308 6 3700
mp 302 14103 1437
spec 293 5 1437
mp 14102 14104 14105
mp 14079 1437 14106
imp 13942 89
= 70 112
imp 14109 89
all 14110
imp 14111 89
= 70 148
imp 14113 89
all 14114
imp 14115 89
imp 14112 14116
spec 322 1 1437
spec 321 5 14118
spec 14117 168 14119
imp 421 473
imp 302 14121
spec 14122 1 1437
mp 302 14123 1437
spec 324 17 11407
spec 209 168 8898
mp 13997 14126 1437
mp 14108 14127 1437
mp 360 14125 14128
mp 337 14124 14129
mp 341 14120 14130
mp 14084 1437 14131
intro 14132
= 64 14075
spec 14082 5 1437
= 5859 14080
subst 3157 1 168 1437 3239
* 1 356
= 361 14138
spec 66 168 1437
spec 14139 5 14140
subst 14136 168 1 14137 14141
mp 14134 14135 14142
intro 14143
mp 14084 1437 14144
intro 14145
mp 14108 14133 14146
intro 14147
dne 14148
intro 14149
intro 14150
gen 14151
mp 14087 1437 14152
= 8 14075
imp 14154 89
all 14155
imp 14156 89
spec 5768 1 5769
spec 3286 13364 14158
mp 121 14159 1437
spec 332 1 1437
spec 331 6 14161
mp 14102 14162 14105
mp 14157 14160 14163
mp 14091 14153 14164
intro 14165
mp 14094 14107 14166
intro 14167
mp 14097 14098 14168
intro 14169
intro 14170
mp 121 1437 1437
intro 14172
intro 14173
mp 346 1437 14174
intro 14175
dne 14176
mp 121 14171 14177
intro 14178
mp 344 1437 1437
intro 14180
intro 14181
mp 346 1437 14182
intro 14183
dne 14184
mp 344 14179 14185
intro 14186
mp 347 1437 1437
intro 14188
intro 14189
mp 349 1437 14190
intro 14191
dne 14192
mp 347 14187 14193
intro 14194
mp 349 1437 7487
intro 14196
dne 14197
mp 302 14195 14198
intro 14199
mp 350 14200 1437
mp 14074 1437 14201
intro 14202
gen 14203
mp 352 1437 14204
intro 14205
dne 14206
intro 14207
gen 14208
mp 14010 14058 14209
gen 14210
mp 355 13993 14211
intro 14212
+ 9582 1
= 14214 69
imp 14215 89
all 14216
imp 14217 89
= 25 9582
imp 14219 89
all 14220
imp 14221 89
= 113 10403
imp 14223 89
all 14224
imp 14225 89
+ 10403 1
= 14227 5
imp 14228 89
all 14229
imp 14230 89
imp 14231 121
imp 14226 14232
spec 3287 9579 3288
spec 14233 59 14234
= 5 9579
spec 8905 9579 8906
= 1 9582
refl 9579
law 14239
subst 14238 9579 5 4243 14240
mp 14236 14237 14241
mp 14222 14235 14242
= 14227 148
imp 14244 89
all 14245
imp 14246 89
imp 302 14247
imp 11219 14248
= 147 3804
imp 14250 89
all 14251
imp 14252 89
imp 108 14253
imp 9098 14254
all 14255
= 1273 112
imp 14257 89
all 14258
imp 14259 89
* 252 17
+ 14261 1
= 14262 148
imp 14263 89
all 14264
imp 14265 89
imp 108 14266
imp 14260 14267
all 14268
all 14269
spec 157 5 1437
spec 14270 5 14271
spec 14256 51 14272
spec 14249 1 14273
mp 7522 14274 7524
mp 302 14275 1437
mp 14218 14243 14276
intro 14277
gen 14278
gen 14279
mp 333 14213 14280
intro 14281
+ 4529 1
= 14283 12134
imp 14284 89
all 14285
imp 14286 89
= 4584 18
imp 14288 89
all 14289
imp 14290 89
imp 14291 3284
all 14292
spec 166 5 1437
spec 14293 1 14294
spec 164 51 14295
= 169 12134
imp 14297 89
all 14298
imp 14299 89
= 14283 168
imp 14301 89
all 14302
imp 14303 89
+ 4534 1
= 14305 356
imp 14306 89
all 14307
imp 14308 89
= 14305 5
imp 14310 89
all 14311
imp 14312 89
imp 5345 14313
imp 14309 14314
+ 4571 1
= 14316 17
imp 14317 89
all 14318
imp 14319 89
= 14316 5
imp 14321 89
all 14322
imp 14323 89
imp 108 14324
imp 14320 14325
all 14326
spec 125 12134 1437
spec 14327 6 14328
spec 14315 12163 14329
= 12134 6
imp 12137 14313
spec 110 12134 1437
spec 14332 6 14333
subst 13942 6 9743 12152 13944
subst 12137 9743 6 14335 12135
mp 14331 14334 14336
mp 14304 14330 14337
= 7 12134
imp 14339 89
all 14340
imp 14341 89
= 722 168
imp 14343 89
all 14344
imp 14345 89
imp 186 5345
imp 14346 14347
spec 5350 193 5351
spec 14348 12163 14349
mp 173 14350 1437
= 193 12163
imp 12162 186
spec 110 193 1437
spec 14353 12163 14354
subst 12166 12163 289 12165 12180
subst 12162 289 12163 14356 12182
mp 14352 14355 14357
mp 14342 14351 14358
mp 14300 14338 14359
mp 14287 14296 14360
intro 14361
gen 14362
gen 14363
mp 326 14282 14364
intro 14365
= 3729 406
imp 14367 89
all 14368
imp 14369 89
* 112 64
= 14371 69
spec 14368 64 1437
* 127 10222
= 14374 1
* 311 5
* 3804 17
= 14377 5859
refl 14376
law 14379
subst 14378 311 17 1437 14380
= 1 14377
spec 4445 5 4452
subst 14382 14376 14371 14383 14380
subst 14375 14376 69 14381 14384
mp 14372 14373 14385
intro 14386
mp 14370 1437 14387
intro 14388
gen 14389
mp 314 1437 14390
intro 14391
dne 14392
intro 14393
gen 14394
gen 14395
gen 14396
mp 323 14366 14397
intro 14398
+ 11699 1
= 14400 69
imp 14401 89
all 14402
imp 14403 89
= 289 11699
imp 14405 89
all 14406
imp 14407 89
= 14400 5
imp 14409 89
all 14410
imp 14411 89
imp 14412 302
imp 14408 14413
spec 2563 11699 2564
spec 14414 59 14415
= 51 11699
= 51 1
imp 14418 302
spec 110 51 1437
spec 14419 11699 14420
= 1 11699
refl 11699
law 14423
subst 14422 11699 51 11714 14424
mp 14417 14421 14425
mp 14408 14416 14426
= 14400 148
imp 14428 89
all 14429
imp 14430 89
imp 302 14431
imp 550 14432
= 9117 3804
imp 14434 89
all 14435
imp 14436 89
imp 108 14437
imp 417 14438
all 14439
spec 9132 5 9133
spec 14440 51 14441
spec 14433 1 14442
mp 298 14443 1437
mp 302 14444 1437
mp 14404 14427 14445
intro 14446
intro 14447
gen 14448
gen 14449
mp 310 14399 14450
intro 14451
imp 97 293
spec 175 0 1437
spec 14453 1 14454
mp 97 14455 3275
gen 14456
mp 294 14452 14457
intro 14458
= 51 225
imp 14460 89
all 14461
imp 14462 89
imp 14463 89
imp 223 14464
imp 14465 89
= 51 244
imp 14467 89
all 14468
imp 14469 89
imp 14470 89
imp 242 14471
imp 14472 89
s 935
+ 14474 1
= 14475 258
imp 14476 89
all 14477
imp 14478 89
+ 263 935
= 51 14480
imp 14481 89
all 14482
imp 14483 89
imp 14484 89
imp 14479 14485
imp 14486 89
imp 14473 14487
imp 236 14488
all 14489
all 14490
imp 14466 89
imp 14491 14492
imp 14493 89
imp 14494 89
imp 14466 14495
imp 14496 89
imp 14497 89
all 14498
imp 14499 89
spec 285 51 1437
s 11699
= 217 14502
imp 14503 89
all 14504
imp 14505 89
* 1 14502
+ 14507 51
= 51 14508
imp 14509 89
all 14510
imp 14511 89
imp 14512 89
imp 14506 14513
imp 14514 89
* 168 51
s 14516
= 7 14517
imp 14518 89
all 14519
imp 14520 89
* 1 14517
+ 14522 5
= 51 14523
imp 14524 89
all 14525
imp 14526 89
imp 14527 89
imp 14521 14528
imp 14529 89
s 10198
+ 14531 1
* 256 51
s 14533
= 14532 14534
imp 14535 89
all 14536
imp 14537 89
* 1 14534
+ 14539 10198
= 51 14540
imp 14541 89
all 14542
imp 14543 89
imp 14544 89
imp 14538 14545
imp 14546 89
imp 14530 14547
imp 236 14548
all 14549
all 14550
imp 14515 89
imp 14551 14552
imp 14553 89
imp 14554 89
imp 14515 14555
imp 14556 89
spec 14498 51 1437
+ 216 0
= 14559 14502
spec 14504 0 1437
= 14559 1
+ 51 51
= 1 14502
= 14502 1
= 1 14563
= 14563 1
+ 51 0
s 14568
= 14569 193
add0 51
law 14571
refl 14569
law 14573
subst 14570 14568 51 14572 14574
addS 51 0
law 14576
subst 14567 14569 216 14575 14577
refl 14563
law 14579
subst 14566 14563 216 14578 14580
= 14502 193
refl 14502
law 14583
subst 14582 11699 51 11714 14584
subst 14565 216 14563 14581 14585
subst 14564 14502 14563 14586 14584
+ 14563 0
add0 14563
law 14589
= 14559 12168
refl 14559
law 14592
subst 14591 216 14563 14581 14593
subst 14562 14588 14563 14590 14594
subst 14562 14563 14502 14587 14595
mp 14560 14561 14596
intro 14597
mp 14506 1437 14598
* 0 14502
+ 14600 51
= 51 14601
spec 14510 0 1437
= 1 14601
= 14601 1
+ 0 51
spec 3 51 1437
= 14601 12163
= 14600 1
* 0 14563
spec 49 14563 1437
= 14600 48
refl 14600
law 14613
subst 14612 14502 14563 14586 14614
subst 14609 14610 0 14611 14615
refl 14601
law 14617
subst 14608 14600 0 14616 14618
subst 14605 14606 51 14607 14619
subst 14604 14601 51 14620 14618
mp 14602 14603 14621
intro 14622
mp 14512 14599 14623
intro 14624
mp 14515 1437 14625
mp 14551 1437 7586
mp 14515 14627 14625
intro 14628
mp 14554 14626 14629
intro 14630
mp 14557 14558 14631
intro 14632
mp 14500 14501 14633
intro 14634
gen 14635
mp 288 14459 14636
intro 14637
spec 5350 1 5351
spec 11174 5 14639
spec 6492 1 6493
mp 108 14641 1437
mp 187 14642 1437
mp 186 14640 14643
mp 204 14644 1437
mp 7567 7568 14645
intro 14646
dne 14647
intro 14648
intro 14649
gen 14650
gen 14651
mp 215 14638 14652
intro 14653
mp 192 13679 1437
spec 2512 1 1437
+ 618 5
= 14657 1
= 1 133
refl 135
law 14660
subst 14659 135 17 1437 14661
subst 5037 17 135 14662 5045
= 14657 128
+ 51 4530
+ 112 193
+ 127 6
= 1 14667
= 14667 1
+ 127 9743
= 14670 1
+ 51 4583
= 14672 289
spec 9973 1 9974
refl 4562
law 14675
subst 14673 113 4530 14674 14676
+ 127 289
+ 51 128
= 14678 14679
spec 9985 51 9986
spec 14680 1 14681
subst 14671 4562 14665 14677 14682
= 14667 128
refl 14666
law 14685
subst 14684 193 289 12182 14686
subst 14669 4561 14665 14683 14687
subst 14668 14666 14665 14688 14686
+ 4503 1
+ 4559 5
= 14691 1
+ 4559 1
= 14693 14679
spec 11574 112 11575
spec 14694 1 14695
subst 14692 4562 14665 14677 14696
= 14657 13
refl 722
law 14699
subst 14698 356 4503 10577 14700
subst 14658 14690 14665 14697 14701
subst 14658 14665 14666 14689 14702
subst 14664 193 5 12918 14703
subst 14658 135 17 14663 14704
mp 1382 14656 14705
intro 14706
mp 2514 1437 14707
intro 14708
gen 14709
mp 196 14655 14710
intro 14711
dne 14712
mp 1385 1437 14713
intro 14714
= 112 113
subst 14716 0 1 3562 4282
subst 5632 25 5 1437 14717
mp 37 1437 14718
intro 14719
dne 14720
mp 1385 1437 14721
intro 14722
mp 192 14715 14723
intro 14724
dne 14725
mp 1385 1437 14726
intro 14727
gen 14728
mp 107 1437 14729
intro 14730
dne 14731
intro 14732
intro 14733
gen 14734
gen 14735
mp 211 14654 14736
intro 14737
= 8 168
imp 14739 89
all 14740
imp 14741 89
imp 1395 14742
all 14743
imp 206 14744
all 14745
imp 97 89
imp 14747 1365
all 14748
ind 206
mp 97 1437 3275
intro 14751
dne 14752
intro 14753
gen 14754
mp 14749 14750 14755
= 25 356
imp 14757 89
all 14758
imp 14759 89
spec 175 1 1437
spec 174 17 14761
imp 14066 421
spec 14763 1 1437
= 619 6
imp 14765 89
all 14766
imp 14767 89
imp 692 14768
spec 175 17 1437
spec 14769 1 14770
mp 121 14771 1437
subst 1381 193 5 12918 14772
mp 1385 1437 14773
intro 14774
mp 345 14764 14775
mp 337 14762 14776
subst 14062 193 5 12918 14777
mp 14760 1437 14778
intro 14779
gen 14780
mp 196 14655 14781
intro 14782
dne 14783
mp 14742 1437 14784
intro 14785
spec 97 6 1437
subst 13997 0 1 3562 14787
mp 14742 1437 14788
intro 14789
mp 192 14786 14790
intro 14791
dne 14792
intro 14793
gen 14794
intro 14795
gen 14796
mp 14746 14756 14797
mp 207 14738 14798
intro 14799
= 193 0
imp 14801 89
= 6 193
imp 14803 89
all 14804
imp 14805 89
imp 14802 14806
imp 198 14807
all 14808
= 0 0
imp 14810 89
= 0 193
imp 14812 89
all 14813
imp 14814 89
imp 14811 14815
ind 198
mp 14810 1437 2423
intro 14818
dne 14819
intro 14820
mp 14816 14817 14821
= 193 193
spec 14804 1 1437
refl 193
law 14825
mp 14823 14824 14826
intro 14827
intro 14828
intro 14829
gen 14830
mp 14809 14822 14831
mp 199 14800 14832
intro 14833
mp 186 14640 1437
spec 110 1 1437
spec 109 5 14836
subst 3690 5 1 1437 3698
mp 3157 14837 14838
mp 204 14835 14839
mp 7567 7568 14840
intro 14841
intro 14842
gen 14843
gen 14844
mp 190 14834 14845
intro 14846
nz 1
law 14848
+ 5 193
= 14850 12138
+ 1 6
= 14852 12168
= 6 0
imp 14853 14854
+ 1 168
= 14856 13
= 168 5
imp 14857 14858
all 14859
spec 46 193 1437
spec 14860 0 14861
spec 14855 5 14862
+ 17 6
= 14864 1
= 1 4275
refl 12138
law 14867
subst 14866 12138 5 12142 14868
subst 12118 5 12138 14869 1437
+ 17 9743
= 14871 1
+ 17 289
= 14873 12127
spec 9827 51 9828
spec 14874 1 14875
subst 14872 11033 12115 12125 14876
= 14864 25
refl 14850
law 14879
subst 14878 193 289 12182 14880
subst 14865 11032 12115 14877 14881
subst 14865 12115 7 12157 14882
subst 14865 7 12138 14870 14883
mp 14851 14863 14884
mp 14801 14849 14885
mp 89 1437 14886
intro 14887
gen 14888
mp 179 1437 14889
intro 14890
dne 14891
intro 14892
gen 14893
mp 182 14847 14894
intro 14895
spec 14344 1 1437
+ 356 5
= 14898 193
= 1 135
refl 25
law 14901
subst 14900 25 5 1437 14902
subst 3690 5 25 14903 3698
= 14898 1
+ 51 42
s 25
s 135
= 1 14908
= 14908 1
+ 42 51
+ 5 112
+ 14912 51
= 14913 1
+ 1 4501
spec 11034 17 11036
+ 1 4529
+ 5 4534
= 14918 8
refl 14917
law 14920
subst 14919 4529 4501 4533 14921
+ 14912 1
= 14923 9825
spec 22 17 9528
spec 14924 51 14925
subst 14914 14917 14915 14922 14926
subst 14914 14915 14906 14916 14927
s 42
= 1 14913
+ 42 0
s 14931
+ 14912 0
s 14933
= 14934 193
add0 42
law 14936
refl 14932
law 14938
subst 14935 14931 42 14937 14939
addS 42 0
law 14941
subst 14914 14932 14929 14940 14942
refl 14911
law 14944
subst 14930 14911 14929 14943 14945
= 14908 193
spec 4531 1 4532
refl 14907
law 14949
subst 14947 25 42 14948 14950
subst 14910 14929 14911 14946 14951
subst 14910 14911 14906 14928 14952
subst 14909 14907 14906 14953 14950
+ 4503 5
= 14955 1
+ 51 135
= 14957 289
refl 12127
law 14959
subst 14958 25 42 14948 14960
= 14690 4562
spec 11574 17 11575
spec 14962 1 14963
subst 14956 12127 14906 14961 14964
= 14898 13
refl 169
law 14967
subst 14966 168 4501 4549 14968
subst 14905 12126 14906 14965 14969
subst 14905 14906 14907 14954 14970
subst 14899 25 5 14904 14971
mp 170 14897 14972
intro 14973
mp 14346 1437 14974
intro 14975
gen 14976
mp 107 1437 14977
intro 14978
dne 14979
intro 14980
gen 14981
gen 14982
mp 176 14896 14983
intro 14984
spec 130 1 1437
+ 113 5
= 14987 18
= 4584 113
= 4583 112
imp 14989 14990
= 7034 8
= 7033 5
imp 14992 14993
all 14994
spec 40 113 1437
spec 14995 17 14996
spec 14991 5 14997
+ 4583 17
= 14999 1
+ 1 14912
+ 133 5
= 1 15002
= 15002 1
+ 4496 5
= 15005 1
+ 5 4530
spec 32 112 9843
+ 17 4583
= 15009 25
refl 9825
law 15011
subst 15010 113 4530 14674 15012
+ 4496 1
+ 17 128
= 15014 15015
spec 9486 112 9487
spec 15016 1 15017
subst 15006 9825 15007 15013 15018
subst 15006 15007 15001 15008 15019
= 15002 13
spec 9973 5 9974
refl 159
law 15023
subst 15021 135 14912 15022 15024
subst 15004 14923 15001 15020 15025
subst 15003 159 15001 15026 15024
+ 4530 5
+ 5 127
+ 15029 17
= 15030 1
+ 1 135
+ 5 133
= 15033 8
refl 15032
law 15035
subst 15034 135 14912 15022 15036
+ 15029 1
= 15038 4565
spec 22 112 9528
spec 15039 5 15040
subst 15031 15032 15001 15037 15041
= 14999 42
refl 14987
law 15044
subst 15043 113 4530 14674 15045
subst 15000 15028 15001 15042 15046
subst 15000 15001 159 15027 15047
subst 15000 159 18 1437 15048
mp 14988 14998 15049
mp 114 14986 15050
intro 15051
mp 132 1437 15052
intro 15053
gen 15054
mp 162 1437 15055
intro 15056
dne 15057
intro 15058
gen 15059
gen 15060
gen 15061
mp 167 14985 15062
intro 15063
+ 1156 1
= 15065 146
imp 15066 89
all 15067
imp 15068 89
+ 4347 1
= 15070 1156
imp 15071 89
all 15072
imp 15073 89
+ 10198 3729
+ 1156 15075
= 15076 146
spec 15072 15075 1437
+ 6028 64
+ 4347 15079
= 15080 1076
= 1 9374
refl 532
law 15083
subst 15082 532 127 1437 15084
subst 1613 127 532 15085 1615
* 9374 5
+ 6028 15087
+ 4347 15088
* 9374 1
= 15089 15090
= 1 4583
refl 113
law 15093
subst 15092 113 17 1437 15094
subst 5037 17 113 15095 5045
= 15089 1
+ 10198 854
+ 2686 15098
+ 64 15099
* 532 113
* 9374 4583
= 1 15102
= 15102 1
+ 5 252
* 15105 4530
+ 17 569
* 15107 15029
= 15108 1
+ 64 10198
+ 2686 854
+ 15110 15111
+ 10222 6028
+ 971 5936
+ 15113 15114
= 15115 1
+ 10198 15111
+ 64 15117
+ 6028 15114
+ 10222 15119
= 15120 10240
+ 6028 2662
+ 971 11559
= 15122 15123
spec 12589 2686 12590
spec 15124 854 15125
refl 15118
law 15127
subst 15121 15117 15099 15126 15128
+ 15113 1
+ 10222 11559
= 15130 15131
spec 10350 10198 10351
spec 15132 15111 15133
subst 15116 15118 15100 15129 15134
* 5 4530
* 252 4530
+ 15136 15137
* 17 15029
* 569 15029
+ 15139 15140
= 15141 1
+ 15110 15137
+ 15113 15140
= 15144 15130
= 15140 1
+ 3734 1156
+ 10050 4347
= 15148 1
+ 2686 1156
+ 971 4347
= 15151 2662
spec 10057 112 10058
refl 15150
law 15154
subst 15152 1156 854 15153 15155
+ 1 4347
= 15148 15157
refl 15147
law 15159
subst 15158 3734 2686 10059 15160
subst 15149 15150 15111 15156 15161
* 569 8
+ 10050 10056
= 15163 15164
* 576 8
* 576 5
+ 15167 12733
= 15166 15168
all 15169
spec 74 252 1437
spec 15170 1 15171
spec 15165 112 15172
subst 15146 15147 15111 15162 15173
refl 15143
law 15175
subst 15145 15137 15111 15174 15176
+ 1 15140
= 15141 15178
= 15139 1
+ 59 10198
+ 69 6028
= 15182 12426
refl 15181
law 15184
subst 15183 59 64 11619 15185
spec 9596 1 9597
spec 72 112 15187
subst 15180 15181 15110 15186 15188
refl 15138
law 15190
subst 15179 15136 15110 15189 15191
subst 15142 15143 15112 15177 15192
* 15107 1
+ 70 10056
= 15194 15195
* 135 1
+ 311 59
= 15197 15198
all 15199
spec 80 5 1437
spec 15200 252 15201
spec 15196 4530 15202
subst 15109 15138 15112 15193 15203
subst 15109 15112 15100 15135 15204
* 15105 113
* 15107 4583
= 15207 15194
refl 15206
law 15209
subst 15208 113 4530 14674 15210
* 1 4583
= 15102 15212
spec 9688 5 9689
refl 15101
law 15215
subst 15213 532 15105 15214 15216
subst 15104 15206 15106 15211 15217
subst 15104 15106 15100 15205 15218
subst 15103 15101 15100 15219 15216
+ 2686 10198
+ 64 15221
+ 854 15222
+ 971 6028
+ 10222 15224
+ 5936 15225
= 15226 1
+ 854 15221
+ 64 15228
+ 5936 15224
+ 10222 15230
= 15231 10240
= 15230 1
+ 854 10198
+ 2686 15234
+ 5936 6028
+ 971 15236
= 15237 2662
+ 5936 1
+ 1 5936
= 15239 15240
spec 15 854 1437
spec 15241 10198 15242
refl 15235
law 15244
subst 15238 15234 15098 15243 15245
+ 5936 2662
+ 971 15239
= 15247 15248
+ 5963 8
+ 5963 1
+ 5 15251
= 15250 15252
all 15253
spec 34 854 1437
spec 15254 2686 15255
spec 15249 10198 15256
subst 15233 15235 15099 15246 15257
refl 15229
law 15259
subst 15232 15228 15099 15258 15260
+ 5936 10240
+ 10222 15239
= 15262 15263
spec 15254 64 15255
spec 15264 15221 15265
subst 15227 15229 15100 15261 15266
* 532 1
+ 10198 15268
+ 854 15269
+ 5936 15088
= 15271 15239
= 15088 1
+ 64 2686
+ 10198 15274
+ 10222 971
+ 6028 15276
= 15277 1
+ 10198 2686
+ 64 15279
+ 6028 971
+ 10222 15281
= 15282 10240
spec 12427 2686 12428
refl 15280
law 15285
subst 15283 15279 15221 15284 15286
+ 6028 10240
= 15288 15131
spec 12589 64 12590
spec 15289 2686 15290
subst 15278 15280 15222 15287 15291
= 15088 11559
= 15087 1
* 15105 1
* 15107 5
= 15296 1
+ 59 3734
+ 69 10050
= 15299 1
+ 64 3734
+ 10222 10050
= 15302 10240
refl 15301
law 15304
subst 15303 3734 2686 10059 15305
= 15299 10063
refl 15298
law 15308
subst 15307 59 64 11619 15309
subst 15300 15301 15274 15306 15310
spec 15196 1 15202
subst 15297 15298 15274 15311 15312
= 15087 64
refl 15268
law 15315
subst 15314 532 15105 15214 15316
subst 15294 15295 15274 15313 15317
refl 15269
law 15319
subst 15293 15268 15274 15318 15320
subst 15273 15275 15222 15292 15321
refl 15270
law 15323
subst 15272 15269 15222 15322 15324
+ 1 15088
= 15089 15326
+ 1156 15269
refl 15328
law 15329
subst 15327 1156 854 15153 15330
subst 15097 15270 15223 15325 15331
subst 15097 15223 15100 15267 15332
subst 15097 15100 15101 15220 15333
subst 15091 113 17 15096 15334
subst 15081 532 127 15086 15335
mp 15077 15078 15336
intro 15337
mp 15074 1437 15338
intro 15339
gen 15340
mp 116 1437 15341
intro 15342
dne 15343
mp 15069 1437 15344
intro 15345
gen 15346
mp 131 1437 15347
intro 15348
dne 15349
intro 15350
intro 15351
gen 15352
gen 15353
gen 15354
gen 15355
mp 158 15064 15356
intro 15357
+ 4493 1
= 15359 133
imp 15360 89
all 15361
imp 15362 89
+ 1159 1
= 15364 4493
imp 15365 89
all 15366
imp 15367 89
+ 4493 8
= 15369 133
spec 15366 8 1437
+ 1159 18
= 15372 4530
+ 9374 1
= 15372 15374
= 15372 1
+ 5 4556
+ 1 15377
+ 532 113
+ 9374 4583
= 1 15380
= 15380 1
+ 15105 4530
+ 15107 15029
= 15384 1
+ 1 4556
+ 5 15386
spec 32 4556 9843
+ 252 4530
+ 5 15389
+ 569 15029
+ 17 15391
= 15392 25
= 15391 1
+ 1 4493
+ 5 1159
= 15396 8
spec 9688 112 9689
refl 15395
law 15399
subst 15397 4493 4556 15398 15400
+ 576 8
+ 5 1628
= 15402 15403
all 15404
spec 34 252 1437
spec 15405 1 15406
spec 4521 112 15407
subst 15394 15395 15386 15401 15408
refl 15390
law 15410
subst 15393 15389 15386 15409 15411
+ 15107 1
+ 17 1599
= 15413 15414
spec 9486 252 9487
spec 15415 4530 15416
subst 15385 15390 15387 15412 15417
subst 15385 15387 15378 15388 15418
+ 15105 113
+ 15107 4583
= 15421 15413
refl 15420
law 15423
subst 15422 113 4530 14674 15424
+ 1 4583
= 15380 15426
refl 15379
law 15428
subst 15427 532 15105 15214 15429
subst 15382 15420 15383 15425 15430
subst 15382 15383 15378 15419 15431
subst 15381 15379 15378 15432 15429
+ 4556 13
+ 127 569
+ 15435 9537
= 15436 1
+ 1 15105
+ 112 15438
+ 5 15107
+ 127 15440
= 15441 1
+ 112 15105
+ 1 15443
+ 127 15107
+ 5 15445
= 15446 8
+ 127 25
= 15448 15015
spec 9985 5 9986
spec 15449 252 15450
refl 15444
law 15452
subst 15447 15443 15377 15451 15453
spec 4566 15105 9993
subst 15442 15444 15378 15454 15455
+ 252 13
+ 112 15457
+ 569 9537
+ 127 15459
= 15460 128
= 15459 1
+ 1 532
+ 5 9374
= 15464 8
refl 15463
law 15466
subst 15465 532 15105 15214 15467
spec 4521 5 15407
subst 15462 15463 15438 15468 15469
refl 15458
law 15471
subst 15461 15457 15438 15470 15472
+ 15435 1
+ 127 1599
= 15474 15475
+ 532 1
= 15477 9982
all 15478
spec 23 112 1437
spec 15479 252 15480
spec 15476 13 15481
subst 15437 15458 15439 15473 15482
subst 15437 15439 15378 15456 15483
+ 4556 8
+ 15435 18
= 15486 15474
refl 15485
law 15488
subst 15487 8 13 9785 15489
+ 1 18
= 15372 15491
refl 15369
law 15493
subst 15492 4493 4556 15398 15494
subst 15376 15485 15434 15490 15495
subst 15376 15434 15378 15484 15496
subst 15376 15378 15379 15433 15497
subst 15375 113 17 15096 15498
subst 15373 532 127 15086 15499
mp 15370 15371 15500
intro 15501
mp 15368 1437 15502
intro 15503
gen 15504
mp 116 1437 15505
intro 15506
dne 15507
mp 15363 1437 15508
intro 15509
gen 15510
mp 131 1437 15511
intro 15512
dne 15513
intro 15514
intro 15515
gen 15516
gen 15517
gen 15518
gen 15519
mp 145 15358 15520
intro 15521
= 4564 17
spec 14258 8 1437
+ 252 18
= 15525 1
= 15525 13
= 1 7033
subst 15528 4583 112 1437 7159
refl 112
law 15530
subst 11362 112 4583 15529 15531
+ 1 15029
+ 7033 5
= 1 15534
= 15534 1
+ 7323 5
= 15537 1
+ 5 8368
spec 32 127 9843
+ 17 532
= 15541 25
spec 4510 1 4511
refl 4565
law 15544
subst 15542 128 8368 15543 15545
+ 7323 1
+ 17 1273
= 15547 15548
spec 9486 127 9487
spec 15549 1 15550
subst 15538 4565 15539 15546 15551
subst 15538 15539 15533 15540 15552
= 15534 13
spec 4510 5 4511
refl 4584
law 15556
subst 15554 4583 15029 15555 15557
subst 15536 15038 15533 15553 15558
subst 15535 4584 15533 15559 15557
+ 127 13
+ 252 9537
= 15562 1
+ 5 7033
= 15564 8
refl 15426
law 15566
subst 15565 4583 15029 15555 15567
spec 4522 1 4523
spec 9984 5 15569
subst 15563 15426 15533 15568 15570
= 15525 1273
refl 4564
law 15573
subst 15572 8 13 9785 15574
subst 15526 15561 15533 15571 15575
subst 15526 15533 4584 15560 15576
subst 15527 4583 112 15532 15577
subst 15526 113 17 15096 15578
mp 15523 15524 15579
intro 15580
mp 14260 1437 15581
intro 15582
gen 15583
mp 116 1437 15584
intro 15585
dne 15586
mp 3284 1437 15587
intro 15588
gen 15589
mp 116 1437 15590
intro 15591
dne 15592
intro 15593
intro 15594
gen 15595
gen 15596
gen 15597
mp 126 15522 15598
intro 15599
= 12138 1
spec 106 0 1437
= 4275 1
subst 15603 5 1 1437 12142
mp 15601 15602 15604
intro 15605
intro 15606
gen 15607
gen 15608
mp 111 15600 15609
intro 15610
= 12163 193
spec 100 51 1437
= 1 6
subst 15614 193 289 12182 14826
subst 12167 289 193 15615 12165
mp 15612 15613 15616
intro 15617
gen 15618
mp 103 15611 15619
intro 15620
spec 95 1 1437
spec 3 1 1437
mp 3 15622 15623
intro 15624
gen 15625
mp 98 15621 15626
intro 15627
= 12168 1
spec 90 0 1437
mp 15629 15630 12172
intro 15631
gen 15632
mp 93 15628 15633
intro 15634
* 69 193
* 5 193
* 17 15637
= 15636 15638
imp 84 15639
all 15640
* 59 0
* 1 0
* 5 15643
= 15642 15644
ind 84
* 69 0
= 15647 1
* 5 0
= 5794 70
= 1 15649
mul0 1
law 15652
refl 15643
law 15654
subst 15651 15643 0 15653 15655
refl 15649
law 15657
subst 15650 0 15643 15656 15658
= 1 5794
mul0 5
law 15661
subst 15660 15649 0 15662 15658
subst 2414 15649 15644 15659 15663
mul0 59
law 15665
subst 15648 0 15644 15664 15666
mp 15645 15646 15667
* 406 6
= 15669 1
+ 82 69
* 406 5
+ 15672 406
= 15673 1
+ 83 69
+ 12840 406
= 15676 1
+ 59 5
* 17 15678
+ 69 17
* 112 15680
= 15681 311
* 17 6
= 1 15683
mulS 5 1
law 15685
refl 15637
law 15687
subst 15684 15637 15678 15686 15688
refl 15679
law 15690
subst 15682 15678 15637 15689 15691
= 1 15681
+ 69 1
* 112 15694
+ 12840 311
= 15695 15696
spec 10416 59 10417
spec 15697 5 15698
subst 15693 15679 15675 15699 15691
subst 15677 15679 15638 15692 15700
= 15673 11924
refl 15671
law 15703
subst 15702 82 83 1437 15704
subst 15674 15675 15638 15701 15705
mulS 69 1
law 15707
subst 15670 15671 15638 15706 15708
intro 15709
gen 15710
mp 15641 15668 15711
gen 15712
gen 15713
mp 87 15635 15714
intro 15715
+ 112 17
* 15717 5
= 15718 1
* 1 18
* 5 15717
= 15721 1
+ 5859 64
+ 10198 10222
= 15724 1
+ 70 64
+ 148 10222
= 15727 5739
spec 66 1 1437
spec 65 5 15729
refl 15726
law 15731
subst 15728 64 59 15730 15732
+ 1 10222
= 15724 15734
spec 65 17 15729
refl 15723
law 15737
subst 15735 5859 70 15736 15738
subst 15725 15726 77 15733 15739
* 5 113
+ 10198 59
= 15741 15742
spec 73 17 9632
spec 15743 5 15744
subst 15722 15723 77 15740 15745
* 15717 1
* 1 15717
= 15747 15748
spec 66 18 1437
spec 15749 1 15750
subst 15719 15720 77 15746 15751
gen 15752
gen 15753
gen 15754
mp 81 15716 15755
intro 15756
* 17 14850
* 17 193
+ 69 15759
= 15758 15760
imp 72 15761
all 15762
* 5 12168
+ 59 15649
= 15764 15765
ind 72
* 17 12138
= 15768 1
= 69 1
+ 59 0
+ 69 0
= 15772 15694
refl 15771
law 15774
subst 15773 0 15649 15663 15775
= 1 15772
add0 59
law 15778
subst 15777 15771 59 15779 15775
subst 15770 15771 15765 15776 15780
= 15768 70
refl 15764
law 15783
subst 15782 12168 1 12172 15784
subst 15769 59 15765 15781 15785
mp 15766 15767 15786
* 112 14864
= 15788 1
* 17 9
s 18
* 112 15791
= 15792 1
+ 68 17
* 112 18
+ 15795 112
= 15796 1
+ 71 17
+ 406 148
+ 15799 112
= 15800 1
+ 70 17
+ 69 15802
+ 148 112
+ 406 15804
+ 406 1
= 15805 15806
* 112 6
= 1 15808
mulS 17 1
law 15810
refl 15759
law 15812
subst 15809 15759 15802 15811 15813
refl 15803
law 15815
subst 15807 15802 15759 15814 15816
+ 15799 1
+ 406 5739
= 15818 15819
+ 4164 5
+ 15821 1
+ 4164 8
= 15822 15823
all 15824
spec 23 69 1437
spec 15825 70 15826
spec 15820 17 15827
subst 15801 15803 15760 15817 15828
= 15796 4530
refl 15794
law 15831
subst 15830 68 71 1437 15832
subst 15797 15798 15760 15829 15833
mulS 17 8
law 15835
subst 15793 15794 15760 15834 15836
= 15788 311
addS 5 1
law 15839
refl 15758
law 15841
subst 15838 14850 9 15840 15842
subst 15789 15790 15760 15837 15843
intro 15844
gen 15845
mp 15763 15787 15846
gen 15847
gen 15848
mp 75 15757 15849
intro 15850
= 15637 13700
imp 65 15852
all 15853
= 15643 48
ind 65
= 15649 1
* 0 5
= 1 15858
spec 49 1 1437
refl 48
law 15861
subst 15859 48 0 15860 15862
subst 15857 0 48 15863 15653
mp 15855 15856 15864
= 15683 1
= 15680 1
+ 64 5
* 6 17
= 1 15869
spec 62 1 1437
spec 61 5 15871
refl 13700
law 15873
subst 15870 13700 15868 15872 15874
= 15680 42
refl 15678
law 15877
subst 15876 59 64 1437 15878
subst 15867 15868 13700 15875 15879
subst 15866 15678 13700 15880 15686
intro 15881
gen 15882
mp 15854 15865 15883
gen 15884
mp 67 15851 15885
intro 15886
* 6 193
+ 15637 193
= 15888 15889
imp 61 15890
all 15891
+ 15643 0
= 13823 15893
ind 61
= 13827 1
+ 15649 0
= 1 15897
add0 15643
law 15899
refl 15893
law 15901
subst 15898 15893 15643 15900 15902
subst 2414 15643 15893 15903 15656
subst 15896 0 15893 15904 13831
mp 15894 15895 15905
* 168 6
= 15907 1
+ 12391 168
= 15909 1
+ 60 6
+ 69 5
+ 15912 168
= 15913 1
+ 60 5
s 15915
+ 15912 17
s 15917
= 15918 1
+ 15678 1
s 15920
+ 15680 5
s 15922
= 15923 1
+ 15678 193
+ 15680 6
= 15926 14852
refl 15925
law 15928
subst 15927 15678 15637 15689 15929
= 1 15926
addS 15678 1
law 15932
subst 15931 15925 15921 15933 15929
subst 15924 15925 15889 15930 15934
= 15918 193
+ 15912 1
+ 15694 5
= 15937 15938
+ 502 1
+ 15806 5
= 15940 15941
all 15942
spec 29 59 1437
spec 15943 1 15944
spec 15939 5 15945
refl 15916
law 15947
subst 15936 15915 15920 15946 15948
subst 15919 15921 15889 15935 15949
addS 60 5
law 15951
subst 15914 15916 15889 15950 15952
= 15909 14856
subst 15954 58 60 1437 13951
subst 15910 15911 15889 15953 15955
mulS 6 1
law 15957
subst 15908 13949 15889 15956 15958
intro 15959
gen 15960
mp 15892 15906 15961
gen 15962
mp 63 15887 15963
intro 15964
* 51 193
= 15966 193
imp 56 15967
all 15968
* 51 0
= 15970 0
ind 56
mul0 51
law 15973
mp 15971 15972 15974
* 51 6
= 15976 1
+ 55 51
+ 218 51
= 15979 1
+ 55 0
s 15981
+ 218 0
s 15983
= 15984 1
s 55
= 219 193
refl 15986
law 15988
subst 15987 55 1 1437 15989
= 15984 193
add0 55
law 15992
refl 15982
law 15994
subst 15991 15981 55 15993 15995
subst 15985 15986 193 15990 15996
addS 55 0
law 15998
subst 15980 15982 193 15997 15999
mulS 51 1
law 16001
subst 15977 15978 193 16000 16002
intro 16003
gen 16004
mp 15969 15975 16005
mp 57 15965 16006
intro 16007
= 9579 1
+ 15643 1
+ 15649 5
= 16011 1
= 16011 13
refl 16010
law 16014
subst 16013 15643 0 15653 16015
subst 16012 2 1 15623 16016
mulS 1 0
law 16018
subst 16009 16010 1 16017 16019
gen 16020
mp 54 16008 16021
intro 16022
* 0 193
= 16024 0
imp 49 16025
all 16026
* 0 0
= 16028 0
ind 49
mul0 0
law 16031
mp 16029 16030 16032
* 0 6
= 16034 1
+ 48 0
+ 15858 0
= 16037 1
add0 48
law 16039
subst 16038 48 0 1437 16040
mulS 0 1
law 16042
subst 16035 16036 0 16041 16043
intro 16044
gen 16045
mp 16027 16033 16046
mp 50 16023 16047
intro 16048
= 113 25
imp 16050 5033
= 128 8
= 127 5
imp 16052 16053
all 16054
spec 40 17 1437
spec 16055 5 16056
spec 16051 1 16057
= 135 1
= 14912 1
spec 14 5 12164
subst 16060 13 8 16061 1437
subst 16059 42 8 16062 14948
mp 36 16058 16063
intro 16064
gen 16065
gen 16066
gen 16067
mp 47 16049 16068
intro 16069
+ 17 193
= 16071 14850
imp 16072 37
imp 38 16073
all 16074
= 12138 12168
imp 16076 104
ind 38
subst 15603 12168 1 12172 1437
subst 4853 12138 1 16079 14869
intro 16080
mp 16077 16078 16081
= 14907 9
inj 25 8
law 16084
+ 112 6
= 16086 1
subst 16087 14850 9 15840 1437
= 1 16086
addS 17 1
law 16090
refl 16071
law 16092
subst 16089 16071 14907 16091 16093
subst 14910 16071 9 16088 16094
mp 16083 16085 16095
mp 36 1437 16096
intro 16097
intro 16098
gen 16099
mp 16075 16082 16100
gen 16101
gen 16102
mp 41 16070 16103
intro 16104
+ 112 18
= 16106 1
+ 15717 5
= 16108 1
+ 9537 1
+ 17 112
+ 16111 1
= 16112 10267
spec 9486 17 9487
spec 16113 1 16114
= 16108 13
spec 4531 5 4532
refl 19
law 16118
subst 16116 18 9537 16117 16119
subst 16109 16110 31 16115 16120
= 1 16108
+ 15717 1
= 16123 10266
spec 4586 5 4587
spec 16124 1 16125
subst 16122 19 20 16126 16119
subst 16107 19 31 16121 16127
gen 16128
gen 16129
gen 16130
mp 35 16105 16131
intro 16132
+ 17 13
+ 135 17
= 1 16135
spec 4586 1 4587
spec 9485 5 16137
refl 26
law 16139
subst 16136 26 16134 16138 16140
= 16106 113
refl 20
law 16143
subst 16142 8 13 9785 16144
subst 16107 16134 26 16141 16145
subst 16109 20 26 16146 16126
gen 16147
gen 16148
gen 16149
mp 30 16133 16150
intro 16151
+ 18 193
+ 17 14850
= 16153 16154
imp 21 16155
all 16156
+ 8 0
+ 5 12168
= 16158 16159
ind 21
+ 18 0
= 16162 1
= 18 25
= 1 12138
refl 12168
law 16166
subst 16165 12168 1 12172 16167
refl 8
law 16169
subst 16164 1 12168 16168 16170
add0 8
law 16172
subst 16163 8 16159 16171 16173
mp 16160 16161 16174
+ 15717 6
= 16176 1
s 19
s 16108
= 16179 1
s 20
s 16106
= 16182 1
+ 17 9
+ 112 15791
= 16185 113
= 1 14864
subst 16187 14850 9 15840 14880
refl 16184
law 16189
subst 16186 9 14850 16188 16190
= 1 16185
addS 17 8
law 16193
subst 16192 16184 16181 16194 16190
subst 16183 16184 16154 16191 16195
= 16179 193
refl 16178
law 16198
subst 16197 19 20 1437 16199
subst 16180 16181 16154 16196 16200
addS 18 1
law 16202
subst 16177 16178 16154 16201 16203
intro 16204
gen 16205
mp 16157 16175 16206
gen 16207
gen 16208
mp 24 16152 16209
intro 16210
= 14850 12110
imp 14 16212
all 16213
= 12168 2
ind 14
+ 0 5
= 1 16217
refl 2
law 16219
subst 16218 2 1 15623 16220
subst 15601 1 2 16221 12172
mp 16215 16216 16222
= 15791 1
s 13
= 1 12113
spec 11 1 1437
spec 10 5 16227
subst 16226 12110 16225 16228 12184
= 15791 193
refl 9
law 16231
subst 16230 8 13 1437 16232
subst 16224 16225 12110 16229 16233
subst 14865 9 12110 16234 15840
intro 16235
gen 16236
mp 16214 16223 16237
gen 16238
mp 16 16211 16239
intro 16240
+ 6 193
s 14850
= 16242 16243
imp 10 16244
all 16245
+ 193 0
= 16247 12169
ind 10
+ 6 0
= 16250 1
subst 14803 1 12168 16168 14826
add0 193
law 16253
subst 16251 193 12169 16252 16254
mp 16248 16249 16255
+ 168 6
= 16257 1
s 7
s 12116
= 16260 1
s 9
s 15791
= 16263 193
refl 16262
law 16265
subst 16264 9 14850 16188 16266
= 16260 193
refl 16259
law 16269
subst 16268 7 9 1437 16270
subst 16261 16262 16243 16267 16271
addS 6 1
law 16273
subst 16258 16259 16243 16272 16274
intro 16275
gen 16276
mp 16246 16256 16277
gen 16278
mp 12 16241 16279
intro 16280
+ 0 193
= 16282 193
imp 3 16283
all 16284
+ 0 0
= 16286 0
ind 3
add0 0
law 16289
mp 16287 16288 16290
+ 0 6
= 16292 1
s 2
s 16217
= 16295 193
refl 16294
law 16297
subst 16296 2 1 1437 16298
addS 0 1
law 16300
subst 16293 16294 193 16299 16301
intro 16302
gen 16303
mp 16285 16291 16304
mp 4 16281 16305"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 12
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
    (link Peanis.Theory.pa target part8.rest 12 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((n1 = 0) → False) → (((((n0 = 0) → ((((n1 = 0) → (n2 = 0)) → ((((n1 = 0) → False) → (n2 = (Nat.succ 0))) → False)) → False)) → (((((n0 = (Nat.succ 0)) → (n2 = n1)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((((n1 = 0) → (n2 = 0)) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n4) → False)) → False))) → ((((n1 = 0) → False) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (((Nat.succ n4) = n2) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n5 + n6) = n1) → False)) → False))))) → False)) → False)) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n1 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n2 = (Nat.succ n3)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → (((n1 = 0) → False) → ((((n0 = 0) → (((n1 = 0) → (n2 = 0)) ∧ (((n1 = 0) → False) → (n2 = (Nat.succ 0))))) ∧ (((n0 = (Nat.succ 0)) → (n2 = n1)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → (((n1 = 0) → (n2 = 0)) ∧ ((∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, (((Nat.succ n1) + n5) = n4)))) ∧ (((n1 = 0) → False) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) ∧ (∀ n4 : Nat, (∀ n5 : Nat, (((Nat.succ n4) = n2) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) → (∃ n6 : Nat, ((n5 + n6) = n1))))))))))))) → ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n1 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n1)) ∧ (∃ n5 : Nat, (((Nat.succ n1) + n5) = (n4 * n0)))))))))) → (n2 = (Nat.succ n3)))))))))) :=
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
