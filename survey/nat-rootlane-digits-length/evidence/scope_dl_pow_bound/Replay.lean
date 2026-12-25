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
v n8
* 16 214
s 215
+ 216 3
= 217 73
imp 218 7
all 219
imp 220 7
+ 78 215
= 5 222
imp 223 7
all 224
imp 225 7
imp 226 7
imp 221 227
imp 228 7
imp 66 229
imp 140 230
all 231
all 232
imp 233 176
imp 234 7
imp 235 7
imp 42 236
imp 237 7
imp 238 7
all 239
imp 240 7
imp 241 7
all 242
imp 243 7
* 5 14
= 188 245
imp 246 7
all 247
imp 248 7
imp 244 249
imp 213 250
imp 13 251
imp 10 252
all 253
all 254
all 255
all 256"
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
+ 51 1
= 216 5
imp 217 89
all 218
imp 219 89
imp 220 197
all 221
s 51
+ 223 1
* 51 5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 1 226
+ 231 51
= 17 232
imp 233 89
all 234
imp 235 89
imp 236 89
imp 230 237
imp 238 89
= 169 0
imp 240 89
all 241
imp 242 89
* 168 112
s 244
= 7 245
imp 246 89
all 247
imp 248 89
* 1 245
+ 250 5
= 127 251
imp 252 89
all 253
imp 254 89
imp 255 89
imp 249 256
imp 257 89
v n5
* 5 259
s 260
+ 261 1
s 168
* 263 112
s 264
= 262 265
imp 266 89
all 267
imp 268 89
* 1 265
+ 270 260
= 127 271
imp 272 89
all 273
imp 274 89
imp 275 89
imp 269 276
imp 277 89
imp 258 278
imp 243 279
all 280
all 281
imp 239 89
imp 282 283
imp 284 89
imp 285 89
imp 239 286
imp 287 89
imp 288 89
all 289
imp 290 89
imp 291 89
all 292
imp 293 89
all 294
= 216 6
imp 296 89
all 297
imp 298 89
all 299
= 216 17
imp 301 89
all 302
imp 303 89
= 216 69
imp 305 89
all 306
imp 307 89
imp 220 308
imp 304 309
all 310
all 311
* 112 1
= 313 17
imp 314 89
all 315
imp 316 89
= 313 69
imp 318 89
all 319
imp 320 89
imp 317 321
all 322
all 323
all 324
imp 173 108
all 326
all 327
= 25 69
imp 329 89
all 330
imp 331 89
imp 220 332
all 333
all 334
= 8 112
imp 336 89
all 337
imp 338 89
= 59 17
imp 340 89
all 341
imp 342 89
imp 339 343
imp 220 344
all 345
imp 121 89
imp 346 347
imp 348 89
imp 349 89
imp 220 350
imp 351 89
imp 352 89
all 353
imp 354 89
all 355
all 356
s 112
= 7 358
imp 359 89
all 360
imp 361 89
* 358 1
+ 363 5
= 364 17
imp 365 89
all 366
imp 367 89
imp 368 89
imp 362 369
imp 370 89
imp 371 89
all 372
imp 373 89
all 374
all 375
* 245 1
+ 377 5
= 378 127
imp 379 89
all 380
imp 381 89
imp 382 89
imp 249 383
imp 384 89
imp 385 258
all 386
all 387
all 388
all 389
imp 258 89
all 391
imp 392 89
all 393
all 394
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 220 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 216 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 259
imp 422 89
all 423
imp 424 89
imp 421 425
imp 220 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 259
s 437
* 438 5
* 358 259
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
imp 220 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 358 127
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
imp 304 497
all 498
all 499
s 363
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 358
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
= 259 519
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
+ 259 5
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
= 216 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 339 554
imp 220 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 259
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
imp 339 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 258 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 259
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 259
* 618 1
+ 628 17
= 629 259
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 358
imp 640 89
all 641
imp 642 89
+ 363 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 364 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 362 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 258 385
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 259 674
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
imp 346 715
imp 220 716
all 717
all 718
all 719
all 720
+ 358 1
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
imp 756 258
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
= 259 700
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
= 817 265
imp 818 89
all 819
imp 820 89
+ 270 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 258 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 239 837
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
* 112 259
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
imp 239 876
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
* 5 569
s 894
+ 895 1
= 896 265
imp 897 89
all 898
imp 899 89
+ 270 894
= 127 901
imp 902 89
all 903
imp 904 89
imp 905 89
imp 900 906
imp 907 89
imp 258 908
imp 243 909
all 910
all 911
= 722 226
imp 913 89
all 914
imp 915 89
+ 231 112
= 17 917
imp 918 89
all 919
imp 920 89
imp 921 89
imp 916 922
imp 923 89
imp 924 89
imp 912 925
imp 926 89
imp 927 89
imp 239 928
imp 929 89
imp 930 89
all 931
imp 932 89
imp 933 89
all 934
imp 935 89
= 1 51
imp 936 937
all 938
all 939
= 722 859
imp 941 89
all 942
imp 943 89
+ 864 112
= 17 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 944 950
imp 951 89
imp 952 89
imp 853 953
imp 954 89
imp 955 89
imp 239 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 961 89
all 962
imp 963 89
= 169 576
imp 965 89
all 966
imp 967 89
* 5 747
s 969
+ 970 1
= 971 265
imp 972 89
all 973
imp 974 89
+ 270 969
= 127 976
imp 977 89
all 978
imp 979 89
imp 980 89
imp 975 981
imp 982 89
imp 258 983
imp 968 984
all 985
all 986
* 620 5
s 988
= 722 989
imp 990 89
all 991
imp 992 89
* 1 989
+ 994 112
= 17 995
imp 996 89
all 997
imp 998 89
imp 999 89
imp 993 1000
imp 1001 89
imp 1002 89
imp 987 1003
imp 1004 89
imp 1005 89
imp 239 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
* 1 112
= 5 1015
imp 1016 89
imp 1014 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 964 1022
all 1023
all 1024
all 1025
= 619 989
imp 1027 89
all 1028
imp 1029 89
+ 994 127
= 17 1031
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
imp 1030 1036
imp 1037 89
imp 1038 89
imp 987 1039
imp 1040 89
imp 1041 89
imp 239 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
imp 1014 104
imp 1050 1051
all 1052
all 1053
all 1054
all 1055
s 576
= 169 1057
imp 1058 89
all 1059
imp 1060 89
imp 1061 984
all 1062
all 1063
s 620
* 1065 5
s 1066
= 722 1067
imp 1068 89
all 1069
imp 1070 89
* 1 1067
+ 1072 112
= 17 1073
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
imp 1071 1078
imp 1079 89
imp 1080 89
imp 1064 1081
imp 1082 89
imp 1083 89
imp 239 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
* 5 112
= 1 1093
imp 1092 1094
imp 1050 1095
all 1096
all 1097
all 1098
all 1099
= 17 193
imp 1101 89
all 1102
hyp
spec 221 5 1104
= 6 112
v n10
* 5 1107
s 1108
+ 1109 1
= 1110 265
imp 1111 89
all 1112
imp 1113 89
+ 270 1108
= 127 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
imp 1114 1120
imp 1121 89
imp 258 1122
imp 740 1123
all 1124
all 1125
imp 1126 834
imp 1127 89
imp 1128 89
imp 239 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
all 1135
imp 1136 89
= 8 259
imp 1138 89
all 1139
imp 1140 89
imp 1137 1141
imp 1106 1142
all 1143
all 1144
imp 1145 89
imp 304 1146
= 17 0
imp 1148 89
* 5 780
s 1150
+ 1151 1
= 1152 265
imp 1153 89
all 1154
imp 1155 89
+ 270 1150
= 127 1157
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
imp 1156 1162
imp 1163 89
imp 258 1164
imp 968 1165
all 1166
all 1167
imp 1168 1003
imp 1169 89
imp 1170 89
imp 239 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
= 619 5
imp 1180 89
all 1181
imp 1182 89
imp 1179 1183
all 1184
imp 1147 89
imp 1149 1186
imp 1187 89
imp 1185 1188
= 5 0
imp 1148 1190
imp 1189 89
imp 1192 89
imp 1191 1193
= 224 127
imp 1195 89
all 1196
imp 1197 89
= 112 51
= 5 17
imp 1199 1200
imp 1194 89
imp 1198 1202
imp 1203 89
imp 1201 1204
= 112 0
= 5 51
imp 1149 1207
imp 1208 89
imp 1191 1209
imp 1210 89
imp 1206 1211
imp 1205 89
imp 1213 89
imp 1212 1214
mp 1213 1104 1104
intro 1216
intro 1217
mp 1215 1104 1218
intro 1219
dne 1220
mp 1203 1104 1104
intro 1222
intro 1223
mp 1205 1221 1224
intro 1225
dne 1226
mp 1198 1227 1104
mp 1192 1104 1104
intro 1229
intro 1230
mp 1194 1228 1231
intro 1232
dne 1233
mp 1187 1104 1104
intro 1235
intro 1236
mp 1189 1234 1237
intro 1238
dne 1239
mp 1149 1240 1104
mp 304 1104 1104
intro 1242
intro 1243
mp 1147 1241 1244
intro 1245
dne 1246
mp 304 1105 1247
* 259 127
= 25 1249
imp 1250 89
all 1251
imp 1252 89
imp 1137 89
all 1254
v n11
* 5 1256
s 1257
+ 1258 1
= 1259 265
imp 1260 89
all 1261
imp 1262 89
+ 270 1257
= 127 1264
imp 1265 89
all 1266
imp 1267 89
imp 1268 89
imp 1263 1269
imp 1270 89
imp 258 1271
imp 740 1272
all 1273
all 1274
imp 1275 834
imp 1276 89
imp 1277 89
imp 239 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
spec 892 127 1104
spec 1289 1 1290
* 569 259
= 113 1292
imp 1293 89
all 1294
imp 1295 89
* 576 569
= 8 1297
imp 1298 89
all 1299
imp 1300 89
* 1 259
= 1 112
imp 850 1123
all 1304
all 1305
+ 620 1
= 1307 859
imp 1308 89
all 1309
imp 1310 89
+ 864 259
= 17 1312
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
imp 1311 1317
imp 1318 89
imp 1319 89
imp 1306 1320
imp 1321 89
imp 1322 89
imp 239 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
all 1329
imp 1330 89
imp 968 1272
all 1332
all 1333
imp 1334 1039
imp 1335 89
imp 1336 89
imp 239 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1061 1272
all 1346
all 1347
imp 1348 1081
imp 1349 89
imp 1350 89
imp 239 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1356 89
all 1357
imp 1358 89
= 1 894
imp 1359 1360
imp 1345 1361
= 169 747
imp 1363 89
all 1364
imp 1365 89
v n12
* 5 1367
s 1368
+ 1369 1
= 1370 265
imp 1371 89
all 1372
imp 1373 89
+ 270 1368
= 127 1375
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
imp 1374 1380
imp 1381 89
imp 258 1382
imp 1366 1383
all 1384
all 1385
* 846 5
s 1387
= 619 1388
imp 1389 89
all 1390
imp 1391 89
* 1 1388
+ 1393 127
= 17 1394
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
imp 1392 1399
imp 1400 89
imp 1401 89
imp 1386 1402
imp 1403 89
imp 1404 89
imp 239 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
s 747
= 169 1414
imp 1415 89
all 1416
imp 1417 89
imp 1418 1383
all 1419
all 1420
s 846
* 1422 5
s 1423
= 722 1424
imp 1425 89
all 1426
imp 1427 89
* 1 1424
+ 1429 112
= 17 1430
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
imp 1428 1435
imp 1436 89
imp 1437 89
imp 1421 1438
imp 1439 89
imp 1440 89
imp 239 1441
imp 1442 89
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
= 1 815
imp 1449 1450
imp 1413 1451
all 1452
v n13
* 5 1454
s 1455
+ 1456 1
= 1457 265
imp 1458 89
all 1459
imp 1460 89
+ 270 1455
= 127 1462
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
imp 1461 1467
imp 1468 89
imp 258 1469
imp 968 1470
all 1471
all 1472
imp 1473 1039
imp 1474 89
imp 1475 89
imp 239 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1061 1470
all 1485
all 1486
imp 1487 1081
imp 1488 89
imp 1489 89
imp 239 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
all 1496
imp 1497 89
= 1 969
imp 1498 1499
imp 1484 1500
all 1501
all 1502
spec 1099 259 1104
spec 1503 5 1504
spec 1453 1 1505
spec 1362 17 1506
mp 1137 1507 1104
imp 568 1272
all 1509
all 1510
+ 846 1
* 358 5
s 1513
= 1512 1514
imp 1515 89
all 1516
imp 1517 89
* 1 1514
+ 1519 569
= 17 1520
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
imp 1518 1525
imp 1526 89
imp 1527 89
imp 1511 1528
imp 1529 89
imp 1530 89
imp 239 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
subst 1539 112 6 1104 1104
mp 1331 1508 1540
refl 17
law 1542
subst 1303 17 1302 1541 1543
+ 894 1
= 1545 1292
imp 1546 89
all 1547
imp 1548 89
= 1545 894
imp 1550 89
all 1551
imp 1552 89
* 17 576
+ 1554 1
= 1555 1554
imp 1556 89
all 1557
imp 1558 89
= 1555 5
imp 1560 89
all 1561
imp 1562 89
imp 1563 1563
imp 1559 1564
* 112 747
+ 1566 1
= 1567 17
imp 1568 89
all 1569
imp 1570 89
= 1567 5
imp 1572 89
all 1573
imp 1574 89
imp 108 1575
imp 1571 1576
all 1577
spec 125 1302 1104
spec 1578 1302 1579
spec 1565 1249 1580
= 1302 1302
= 894 1
imp 1583 1563
spec 110 1302 1104
spec 1584 1302 1585
refl 1302
law 1587
mp 1582 1586 1588
mp 1553 1581 1589
* 259 569
+ 1591 1
= 1592 1292
imp 1593 89
all 1594
imp 1595 89
= 1545 1591
imp 1597 89
all 1598
imp 1599 89
* 569 576
= 1555 1601
imp 1602 89
all 1603
imp 1604 89
+ 1601 1
= 1606 5
imp 1607 89
all 1608
imp 1609 89
imp 1610 1563
imp 1605 1611
* 127 259
spec 1578 1613 1579
spec 1612 1249 1614
+ 569 1
= 1616 569
imp 1617 89
all 1618
imp 1619 89
= 25 569
imp 1621 89
all 1622
imp 1623 89
+ 576 1
= 1625 5
imp 1626 89
all 1627
imp 1628 89
* 569 5
= 1555 1630
imp 1631 89
all 1632
imp 1633 89
imp 1629 1634
imp 1624 1635
= 113 576
imp 1637 89
all 1638
imp 1639 89
+ 406 1
* 576 5
= 1641 1642
imp 1643 89
all 1644
imp 1645 89
imp 108 1646
imp 1640 1647
all 1648
spec 157 1 1104
spec 156 127 1650
spec 1649 259 1651
spec 1636 259 1652
= 168 127
imp 1334 1003
imp 1655 89
imp 1656 89
imp 239 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
= 8 569
imp 1666 89
all 1667
imp 1668 89
imp 1665 1669
imp 1654 1670
= 6 259
imp 740 1383
all 1673
all 1674
imp 1675 834
imp 1676 89
imp 1677 89
imp 239 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
= 8 576
imp 1687 89
all 1688
imp 1689 89
imp 1686 1690
imp 1672 1691
all 1692
all 1693
imp 1694 89
imp 417 1695
= 127 0
imp 1697 89
= 169 780
imp 1699 89
all 1700
imp 1701 89
imp 1702 1272
all 1703
all 1704
* 1057 5
s 1706
= 722 1707
imp 1708 89
all 1709
imp 1710 89
* 1 1707
+ 1712 112
= 17 1713
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
imp 1711 1718
imp 1719 89
imp 1720 89
imp 1705 1721
imp 1722 89
imp 1723 89
imp 239 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
= 1512 5
imp 1733 89
all 1734
imp 1735 89
imp 1732 1736
all 1737
imp 1696 89
imp 1698 1739
imp 1740 89
imp 1738 1741
imp 1697 1206
imp 1742 89
imp 1744 89
imp 1743 1745
= 224 569
imp 1747 89
all 1748
imp 1749 89
= 259 51
= 112 127
imp 1751 1752
imp 1746 89
imp 1750 1754
imp 1755 89
imp 1753 1756
= 259 0
imp 1698 1199
imp 1759 89
imp 1743 1760
imp 1761 89
imp 1758 1762
imp 1757 89
imp 1764 89
imp 1763 1765
mp 1764 1104 1104
intro 1767
intro 1768
mp 1766 1104 1769
intro 1770
dne 1771
mp 1755 1104 1104
intro 1773
intro 1774
mp 1757 1772 1775
intro 1776
dne 1777
mp 1750 1778 1104
mp 1744 1104 1104
intro 1780
intro 1781
mp 1746 1779 1782
intro 1783
dne 1784
mp 1740 1104 1104
intro 1786
intro 1787
mp 1742 1785 1788
intro 1789
dne 1790
mp 1698 1791 1104
mp 1694 1104 1104
intro 1793
intro 1794
mp 1696 1792 1795
intro 1796
dne 1797
spec 1693 5 1798
spec 1671 1 1799
= 1 127
refl 112
law 1802
subst 1801 112 6 1104 1803
mp 1106 1800 1804
mp 1137 1805 1104
mp 1141 1653 1806
spec 92 259 1104
mp 1620 1807 1808
mp 1600 1615 1809
= 1613 1249
= 1591 1
imp 1812 1610
spec 110 1613 1104
spec 1813 1249 1814
= 1 1292
* 569 1
* 1 569
= 1817 1818
spec 66 259 1104
spec 1819 127 1820
refl 1249
law 1822
subst 1816 1249 1613 1821 1823
mp 1811 1815 1824
mp 1596 1810 1825
mp 1549 1590 1826
subst 1301 1302 17 1544 1827
mp 1296 1104 1828
intro 1829
gen 1830
mp 1255 1291 1831
intro 1832
dne 1833
mp 1253 1104 1834
intro 1835
gen 1836
mp 1103 1248 1837
intro 1838
dne 1839
intro 1840
intro 1841
intro 1842
intro 1843
gen 1844
gen 1845
gen 1846
gen 1847
intro 1848
* 127 569
s 1850
+ 1851 1
= 1852 1067
imp 1853 89
all 1854
imp 1855 89
+ 1072 1850
= 17 1857
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
imp 1856 1862
imp 1863 89
imp 1864 89
imp 1064 1865
imp 1866 89
imp 1867 89
imp 239 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1418 1165
all 1877
all 1878
= 619 1424
imp 1880 89
all 1881
imp 1882 89
+ 1429 127
= 17 1884
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
imp 1883 1889
imp 1890 89
imp 1891 89
imp 1879 1892
imp 1893 89
imp 1894 89
imp 239 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1879 1438
imp 1904 89
imp 1905 89
imp 239 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
imp 1914 104
imp 1903 1915
s 780
= 169 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 1123
all 1922
all 1923
s 1057
* 1925 5
s 1926
= 619 1927
imp 1928 89
all 1929
imp 1930 89
* 1 1927
+ 1932 127
= 17 1933
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
imp 1931 1938
imp 1939 89
imp 1940 89
imp 1924 1941
imp 1942 89
imp 1943 89
imp 239 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
all 1950
imp 1951 89
= 722 1927
imp 1953 89
all 1954
imp 1955 89
+ 1932 112
= 17 1957
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
imp 1956 1962
imp 1963 89
imp 1964 89
imp 1924 1965
imp 1966 89
imp 1967 89
imp 239 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1976 104
imp 1952 1977
all 1978
imp 1665 104
imp 1345 1980
all 1981
all 1982
spec 1055 112 1104
spec 1983 168 1984
spec 1979 1 1985
spec 1916 1093 1986
mp 1092 1987 1104
imp 1366 1165
all 1989
all 1990
= 722 1388
imp 1992 89
all 1993
imp 1994 89
+ 1393 112
= 17 1996
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
imp 1995 2001
imp 2002 89
imp 2003 89
imp 1991 2004
imp 2005 89
imp 2006 89
imp 239 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
* 112 576
s 2016
+ 2017 1
= 2018 1424
imp 2019 89
all 2020
imp 2021 89
+ 1429 2016
= 17 2023
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
imp 2022 2028
imp 2029 89
imp 2030 89
imp 1879 2031
imp 2032 89
imp 2033 89
imp 239 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 2015 2042
s 1566
+ 2044 1
= 2045 859
imp 2046 89
all 2047
imp 2048 89
+ 864 1566
= 17 2050
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
imp 2049 2055
imp 2056 89
imp 2057 89
imp 1306 2058
imp 2059 89
imp 2060 89
imp 239 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 1137 2069
all 2070
spec 887 112 1104
spec 2071 17 2072
spec 2043 5 2073
mp 1050 2074 1104
mp 1876 1988 2075
intro 2076
intro 2077
gen 2078
gen 2079
gen 2080
gen 2081
mp 1100 1849 2082
intro 2083
= 619 1067
imp 2085 89
all 2086
imp 2087 89
+ 1072 127
= 17 2089
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
imp 2088 2094
imp 2095 89
imp 2096 89
imp 1064 2097
imp 2098 89
imp 2099 89
imp 239 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 1092 104
imp 2108 2109
all 2110
all 2111
imp 1054 2112
all 2113
imp 243 830
all 2115
all 2116
= 619 226
imp 2118 89
all 2119
imp 2120 89
+ 231 127
= 17 2122
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
imp 2121 2127
imp 2128 89
imp 2129 89
imp 2117 2130
imp 2131 89
imp 2132 89
imp 239 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 2117 925
imp 2142 89
imp 2143 89
imp 239 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 2152 104
imp 2141 2153
all 2154
all 2155
ind 1054
= 17 1
= 1 5
imp 243 984
all 2160
all 2161
imp 2162 925
imp 2163 89
imp 2164 89
imp 239 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 937
spec 939 17 1104
spec 2174 1 2175
mp 2152 2176 1104
refl 1
law 2178
subst 2159 1 51 2177 2179
spec 2174 5 2175
mp 2141 2181 1104
subst 2158 51 1 2180 2182
intro 2183
intro 2184
gen 2185
gen 2186
mp 2156 2157 2187
* 1 127
= 17 2189
imp 2190 89
imp 2015 2191
imp 2192 89
imp 2193 89
all 2194
imp 1702 1123
all 2196
all 2197
imp 2198 1721
imp 2199 89
imp 2200 89
imp 239 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
= 5 1302
imp 2210 89
imp 2209 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 1914 2216
imp 1306 953
imp 2218 89
imp 2219 89
imp 239 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
= 5 1818
imp 2229 89
imp 1665 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2228 2235
all 2236
spec 1025 112 1104
spec 2237 17 2238
spec 2217 5 2239
mp 2108 2240 1104
= 17 1302
imp 2242 89
imp 2209 2243
imp 2244 89
imp 2245 89
all 2246
= 169 1107
imp 2248 89
all 2249
imp 2250 89
imp 2251 1272
all 2252
all 2253
* 1414 5
s 2255
= 722 2256
imp 2257 89
all 2258
imp 2259 89
* 1 2256
+ 2261 112
= 17 2262
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
imp 2260 2267
imp 2268 89
imp 2269 89
imp 2254 2270
imp 2271 89
imp 2272 89
imp 239 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2281 2230
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 1976 2286
imp 850 1272
all 2288
all 2289
imp 2290 953
imp 2291 89
imp 2292 89
imp 239 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
imp 968 1383
all 2302
all 2303
imp 2304 1003
imp 2305 89
imp 2306 89
imp 239 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
* 1 576
= 5 2316
imp 2317 89
imp 2315 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2301 2323
all 2324
spec 1025 127 1104
spec 2325 112 2326
spec 2287 5 2327
mp 1903 2328 1104
= 112 17
= 127 1
* 17 569
= 2332 1
mp 2242 1104 1104
intro 2334
intro 2335
mp 2244 1104 2336
intro 2337
dne 2338
subst 1303 17 1302 2339 1543
= 2332 1818
= 619 1707
imp 2342 89
all 2343
imp 2344 89
+ 1712 127
= 17 2346
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
imp 2345 2351
imp 2352 89
imp 2353 89
imp 2198 2354
imp 2355 89
imp 2356 89
imp 239 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
= 1307 2256
imp 2366 89
all 2367
imp 2368 89
+ 2261 259
= 17 2370
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
imp 2369 2375
imp 2376 89
imp 2377 89
imp 2254 2378
imp 2379 89
imp 2380 89
imp 239 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 2281 2158
imp 2389 2390
= 169 1256
imp 2392 89
all 2393
imp 2394 89
imp 2395 1383
all 2396
all 2397
* 1917 5
s 2399
= 619 2400
imp 2401 89
all 2402
imp 2403 89
* 1 2400
+ 2405 127
= 17 2406
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
imp 2404 2411
imp 2412 89
imp 2413 89
imp 2398 2414
imp 2415 89
imp 2416 89
imp 239 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
= 722 2400
imp 2426 89
all 2427
imp 2428 89
+ 2405 112
= 17 2430
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
imp 2429 2435
imp 2436 89
imp 2437 89
imp 2398 2438
imp 2439 89
imp 2440 89
imp 239 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2449 104
imp 2425 2450
all 2451
spec 2452 5 1104
spec 2391 1 2453
= 112 260
imp 2455 89
imp 2365 2456
mp 2365 1104 1104
intro 2458
intro 2459
mp 2457 1104 2460
intro 2461
dne 2462
mp 2365 2454 2463
mp 2209 1104 1104
intro 2465
intro 2466
mp 2244 1104 2467
intro 2468
dne 2469
mp 2209 2464 2470
refl 260
law 2472
subst 2341 5 1 2471 2473
subst 2333 1302 17 2340 2474
mp 2455 1104 1104
intro 2476
intro 2477
mp 2457 1104 2478
intro 2479
dne 2480
subst 2331 260 17 2475 2481
mp 2330 1104 2482
intro 2483
gen 2484
mp 2247 2329 2485
intro 2486
dne 2487
mp 37 1104 2488
intro 2489
gen 2490
mp 2195 2241 2491
intro 2492
dne 2493
intro 2494
intro 2495
gen 2496
gen 2497
intro 2498
gen 2499
mp 2114 2188 2500
gen 2501
mp 1056 2084 2502
intro 2503
imp 2195 89
= 112 1302
imp 2506 89
imp 2209 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
* 620 17
s 2513
= 7 2514
imp 2515 89
all 2516
imp 2517 89
* 1 2514
+ 2519 5
= 112 2520
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
imp 2518 2525
imp 2526 89
imp 2527 89
all 2528
= 259 251
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
imp 249 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
all 2539
spec 395 5 1104
spec 2540 1 2541
spec 393 112 2542
= 127 1818
imp 2544 89
imp 2281 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
spec 2548 1 1104
= 127 232
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 230 2556
imp 2557 89
= 569 251
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
imp 249 2563
imp 2564 89
= 569 1157
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
imp 1156 2570
imp 2571 89
imp 2565 2572
imp 1366 2573
all 2574
all 2575
= 169 1388
imp 2577 89
all 2578
imp 2579 89
+ 1393 17
= 127 2581
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
imp 2580 2586
imp 2587 89
imp 2588 89
imp 2576 2589
imp 2590 89
imp 2591 89
imp 2558 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
spec 2207 17 1104
* 51 17
s 2599
= 224 2600
imp 2601 89
all 2602
imp 2603 89
* 1 2600
+ 2605 51
= 112 2606
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
imp 2604 2611
imp 2612 89
* 263 127
s 2614
= 971 2615
imp 2616 89
all 2617
imp 2618 89
* 1 2615
+ 2620 969
= 259 2621
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
imp 2619 2626
imp 2627 89
imp 804 2628
imp 968 2629
all 2630
all 2631
imp 2632 2528
imp 2633 89
imp 2634 89
imp 2613 2635
imp 2636 89
spec 2595 5 1104
mp 2613 1104 1104
= 722 1414
imp 2640 89
all 2641
imp 2642 89
= 7 441
imp 2644 89
all 2645
imp 2646 89
* 1 441
+ 2648 5
= 569 2649
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
imp 2647 2654
imp 2655 89
s 358
* 2657 259
s 2658
= 1152 2659
imp 2660 89
all 2661
imp 2662 89
* 1 2659
+ 2664 1150
= 569 2665
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
imp 2663 2670
imp 2671 89
imp 2656 2672
imp 2643 2673
* 263 569
s 2675
= 1110 2676
imp 2677 89
all 2678
imp 2679 89
* 1 2676
+ 2681 1108
= 576 2682
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
imp 2680 2687
imp 2688 89
imp 585 2689
imp 1921 2690
all 2691
spec 2692 5 1104
spec 2674 1 2693
= 1625 1057
imp 2695 89
all 2696
imp 2697 89
= 722 747
imp 2699 89
all 2700
imp 2701 89
+ 747 1
= 2703 5
imp 2704 89
all 2705
imp 2706 89
= 722 5
imp 2708 89
all 2709
imp 2710 89
imp 2707 2711
imp 2702 2712
= 619 17
imp 2714 89
all 2715
imp 2716 89
imp 108 1183
imp 2717 2718
all 2719
spec 125 6 1104
spec 2720 569 2721
spec 2713 846 2722
mp 968 2723 1104
spec 102 569 1104
mp 2698 2724 2725
mp 1061 2694 2726
mp 804 2727 1104
intro 2728
intro 2729
gen 2730
gen 2731
mp 2632 1104 2732
mp 2527 2733 1104
intro 2734
mp 2634 2639 2735
intro 2736
mp 2637 2638 2737
intro 2738
mp 2597 2598 2739
intro 2740
mp 2209 1104 2741
* 1065 17
s 2743
= 896 2744
imp 2745 89
all 2746
imp 2747 89
* 1 2744
+ 2749 894
= 112 2750
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
imp 2748 2755
imp 2756 89
= 619 2744
imp 2758 89
all 2759
imp 2760 89
+ 2749 127
= 112 2762
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
imp 2761 2767
imp 2768 89
* 1422 112
s 2770
= 1307 2771
imp 2772 89
all 2773
imp 2774 89
* 1 2771
+ 2776 259
= 127 2777
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
imp 2775 2782
imp 2783 89
= 7 2771
imp 2785 89
all 2786
imp 2787 89
+ 2776 5
= 127 2789
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
imp 2788 2794
imp 2795 89
imp 2796 2331
imp 2784 2797
* 1925 127
s 2799
= 169 2800
imp 2801 89
all 2802
imp 2803 89
* 1 2800
+ 2805 17
= 259 2806
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
imp 2804 2811
imp 2812 89
= 7 2800
imp 2814 89
all 2815
imp 2816 89
+ 2805 5
= 259 2818
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
imp 2817 2823
imp 2824 89
imp 2825 104
imp 2813 2826
all 2827
= 169 441
imp 2829 89
all 2830
imp 2831 89
+ 2648 17
= 569 2833
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
imp 2832 2838
imp 2839 89
imp 2656 104
imp 2840 2841
all 2842
all 2843
= 576 519
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
imp 517 2849
imp 2850 89
= 576 674
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 673 2856
imp 2857 89
imp 2858 104
imp 2851 2859
all 2860
all 2861
all 2862
spec 687 17 1104
spec 2863 5 2864
spec 2844 618 2865
spec 2828 112 2866
spec 2798 1302 2867
mp 2769 2868 1104
= 1307 620
imp 2870 89
all 2871
imp 2872 89
= 1512 846
imp 2874 89
all 2875
imp 2876 89
* 846 112
s 2878
= 7 2879
imp 2880 89
all 2881
imp 2882 89
* 1 2879
+ 2884 5
= 127 2885
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
imp 2883 2890
imp 2891 89
= 817 2771
imp 2893 89
all 2894
imp 2895 89
+ 2776 815
= 127 2897
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
imp 2896 2902
imp 2903 89
imp 2892 2904
imp 2877 2905
imp 1061 2629
all 2907
spec 2908 127 1104
spec 2906 1 2909
spec 92 618 1104
mp 2873 2910 2911
mp 2527 2912 1104
mp 2757 2869 2913
mp 2506 2742 2914
intro 2915
mp 2509 2551 2916
intro 2917
mp 2550 1104 2918
intro 2919
gen 2920
mp 2529 2543 2921
intro 2922
dne 2923
intro 2924
mp 952 1104 1104
intro 2926
intro 2927
mp 954 1104 2928
intro 2929
dne 2930
mp 952 2925 2931
intro 2932
mp 853 1104 1104
intro 2934
intro 2935
mp 954 1104 2936
intro 2937
dne 2938
mp 853 2933 2939
intro 2940
mp 955 1104 1104
intro 2942
intro 2943
mp 957 1104 2944
intro 2945
dne 2946
mp 955 2941 2947
intro 2948
mp 239 1104 1104
intro 2950
intro 2951
mp 957 1104 2952
intro 2953
dne 2954
mp 239 2949 2955
intro 2956
mp 958 2957 1104
mp 2512 1104 2958
intro 2959
gen 2960
mp 960 1104 2961
intro 2962
dne 2963
mp 2505 1104 2964
intro 2965
gen 2966
mp 963 1104 2967
intro 2968
dne 2969
intro 2970
gen 2971
gen 2972
gen 2973
mp 1026 2504 2974
intro 2975
= 17 51
= 619 2600
imp 2978 89
all 2979
imp 2980 89
+ 2605 127
= 112 2982
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
imp 2981 2987
imp 2988 89
= 7 2600
imp 2990 89
all 2991
imp 2992 89
+ 2605 5
= 112 2994
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
imp 2993 2999
imp 3000 89
= 112 1
imp 3001 3002
imp 2989 3003
* 51 112
s 3005
= 169 3006
imp 3007 89
all 3008
imp 3009 89
* 1 3006
+ 3011 17
= 127 3012
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
imp 3010 3017
imp 3018 89
= 7 3006
imp 3020 89
all 3021
imp 3022 89
+ 3011 5
= 127 3024
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
imp 3023 3029
imp 3030 89
imp 3031 104
imp 3019 3032
all 3033
= 569 519
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
imp 517 3039
imp 3040 89
= 569 674
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
imp 673 3046
imp 3047 89
imp 3048 104
imp 3041 3049
all 3050
all 3051
all 3052
spec 687 5 1104
spec 3053 1 3054
spec 685 0 3055
spec 3034 17 3056
spec 3004 51 3057
mp 924 3058 1104
mp 239 3059 1104
intro 3060
mp 924 1104 1104
intro 3062
intro 3063
mp 926 1104 3064
intro 3065
dne 3066
mp 924 3061 3067
intro 3068
mp 912 1104 1104
intro 3070
intro 3071
mp 926 1104 3072
intro 3073
dne 3074
mp 912 3069 3075
intro 3076
mp 927 1104 1104
intro 3078
intro 3079
mp 929 1104 3080
intro 3081
dne 3082
mp 927 3077 3083
intro 3084
mp 929 1104 2952
intro 3086
dne 3087
mp 239 3085 3088
intro 3089
mp 930 3090 1104
mp 2977 1104 3091
intro 3092
gen 3093
mp 932 1104 3094
intro 3095
dne 3096
mp 1207 1104 3097
intro 3098
gen 3099
mp 935 1104 3100
intro 3101
dne 3102
intro 3103
gen 3104
gen 3105
mp 940 2976 3106
intro 3107
imp 964 89
all 3109
imp 3110 89
imp 891 3111
all 3112
imp 936 89
all 3114
imp 3115 89
ind 891
spec 3114 51 1104
spec 294 1 1104
mp 294 3118 3119
intro 3120
mp 3116 3117 3121
imp 1092 89
all 3123
imp 3124 89
* 1 17
spec 3123 3126 1104
* 112 569
s 3128
+ 3129 1
= 3130 1067
imp 3131 89
all 3132
imp 3133 89
+ 1072 3128
= 17 3135
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
imp 3134 3140
imp 3141 89
imp 3142 89
imp 1064 3143
imp 3144 89
imp 3145 89
imp 239 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 1014 3154
imp 740 1165
all 3156
all 3157
imp 3158 834
imp 3159 89
imp 3160 89
imp 239 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 850 1165
all 3170
all 3171
= 2018 859
imp 3173 89
all 3174
imp 3175 89
+ 864 2016
= 17 3177
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
imp 3176 3182
imp 3183 89
imp 3184 89
imp 3172 3185
imp 3186 89
imp 3187 89
imp 239 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3169 3196
all 3197
spec 887 17 1104
spec 3198 5 3199
spec 3155 1 3200
mp 845 3201 1104
mp 884 3127 3202
intro 3203
mp 3125 1104 3204
intro 3205
gen 3206
mp 890 1104 3207
intro 3208
dne 3209
intro 3210
gen 3211
mp 3113 3122 3212
gen 3213
mp 893 3108 3214
intro 3215
* 259 576
s 3217
+ 3218 1
= 3219 1424
imp 3220 89
all 3221
imp 3222 89
+ 1429 3217
= 17 3224
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
imp 3223 3229
imp 3230 89
imp 3231 89
imp 1879 3232
imp 3233 89
imp 3234 89
imp 239 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
= 7 438
imp 3244 89
all 3245
imp 3246 89
* 1 438
+ 3248 5
= 569 3249
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
imp 3247 3254
imp 3255 89
imp 3256 258
imp 1418 3257
all 3258
all 3259
imp 3260 89
imp 3231 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
all 3267
imp 585 258
imp 1921 3269
all 3270
all 3271
imp 3272 89
imp 1964 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
* 17 127
= 780 749
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
imp 746 3287
imp 3288 89
imp 3289 258
imp 740 3290
all 3291
all 3292
imp 3293 89
imp 736 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
all 3302
all 3303
spec 772 5 1104
spec 3304 1 3305
spec 770 358 3306
spec 3281 3282 3307
* 569 747
s 3309
+ 3310 1
= 3311 1927
imp 3312 89
all 3313
imp 3314 89
+ 1932 3309
= 17 3316
imp 3317 89
all 3318
imp 3319 89
imp 3320 89
imp 3315 3321
imp 3322 89
imp 3323 89
imp 1924 3324
imp 3325 89
imp 3326 89
imp 239 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
s 1107
= 169 3336
imp 3337 89
all 3338
imp 3339 89
imp 3340 1272
all 3341
all 3342
* 576 780
s 3344
+ 3345 1
s 1414
* 3347 5
s 3348
= 3346 3349
imp 3350 89
all 3351
imp 3352 89
* 1 3349
+ 3354 3344
= 17 3355
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
imp 3353 3360
imp 3361 89
imp 3362 89
imp 3343 3363
imp 3364 89
imp 3365 89
imp 239 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
= 112 232
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
imp 230 3379
imp 3380 89
= 259 1115
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
imp 1114 3386
imp 3387 89
imp 2536 3388
imp 1921 3389
all 3390
all 3391
= 112 3316
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
imp 3315 3397
imp 3398 89
imp 3399 89
imp 3392 3400
imp 3401 89
imp 3402 89
imp 3381 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
spec 3372 5 1104
spec 3406 1 1104
= 224 3006
imp 3411 89
all 3412
imp 3413 89
+ 3011 51
= 127 3415
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
imp 3414 3420
imp 3421 89
= 216 846
imp 3423 89
all 3424
imp 3425 89
= 216 1057
imp 3427 89
all 3428
imp 3429 89
* 51 127
s 3431
= 7 3432
imp 3433 89
all 3434
imp 3435 89
* 1 3432
+ 3437 5
= 259 3438
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
imp 3436 3443
imp 3444 89
imp 3445 3001
imp 3430 3446
spec 3259 0 1104
spec 3447 51 3448
spec 299 259 1104
mp 3426 3449 3450
mp 3422 3451 1104
mp 239 1104 3452
= 5 576
imp 3454 89
* 263 259
s 3456
= 1152 3457
imp 3458 89
all 3459
imp 3460 89
* 1 3457
+ 3462 1150
= 569 3463
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
imp 3461 3468
imp 3469 89
+ 263 1
= 3471 1414
imp 3472 89
all 3473
imp 3474 89
+ 2657 1
= 3476 1917
imp 3477 89
all 3478
imp 3479 89
* 2657 569
s 3481
= 7 3482
imp 3483 89
all 3484
imp 3485 89
* 1 3482
+ 3487 5
= 576 3488
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
imp 3486 3493
imp 3494 89
* 2657 127
s 3496
= 7 3497
imp 3498 89
all 3499
imp 3500 89
* 1 3497
+ 3502 5
= 259 3503
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
imp 3501 3508
imp 3509 89
imp 3495 3510
imp 3480 3511
* 1 747
imp 756 3256
imp 3340 3514
all 3515
spec 3516 6 1104
spec 3512 3513 3517
= 3476 6
imp 3519 89
all 3520
imp 3521 89
imp 2711 3522
spec 175 6 1104
spec 3523 576 3524
mp 1366 3525 1104
mp 3475 3518 3526
= 722 780
imp 3528 89
all 3529
imp 3530 89
* 358 569
s 3532
= 7 3533
imp 3534 89
all 3535
imp 3536 89
* 1 3533
+ 3538 5
= 576 3539
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
imp 3537 3544
imp 3545 89
= 1110 3482
imp 3547 89
all 3548
imp 3549 89
+ 3487 1108
= 576 3551
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
imp 3550 3556
imp 3557 89
imp 3546 3558
imp 3531 3559
* 263 576
s 3561
= 1259 3562
imp 3563 89
all 3564
imp 3565 89
* 1 3562
+ 3567 1257
= 747 3568
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
imp 3566 3573
imp 3574 89
imp 756 3575
imp 2251 3576
all 3577
spec 3578 5 1104
spec 3560 1 3579
mp 1366 3580 1104
all 3516
s 1256
= 169 3583
imp 3584 89
all 3585
imp 3586 89
imp 3587 790
all 3588
all 3589
= 722 1917
imp 3591 89
all 3592
imp 3593 89
imp 681 3546
imp 3594 3595
imp 3590 3596
s 1367
= 169 3598
imp 3599 89
all 3600
imp 3601 89
* 168 780
s 3603
= 7 3604
imp 3605 89
all 3606
imp 3607 89
* 1 3604
+ 3609 5
= 1107 3610
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 3608 3615
imp 3616 89
imp 3617 756
imp 3602 3618
all 3619
all 3620
imp 3256 756
imp 3340 3622
imp 3621 3623
all 3624
* 168 1107
s 3626
= 7 3627
imp 3628 89
all 3629
imp 3630 89
* 1 3627
+ 3632 5
= 1256 3633
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
imp 3631 3638
imp 3639 89
imp 3640 789
imp 568 3641
all 3642
all 3643
imp 585 789
imp 797 3645
imp 3644 3646
all 3647
all 3648
* 168 1256
s 3650
= 7 3651
imp 3652 89
all 3653
imp 3654 89
* 1 3651
+ 3656 5
= 1367 3657
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
imp 3655 3662
imp 3663 89
= 1107 578
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
imp 575 3669
imp 3670 89
imp 3664 3671
imp 568 3672
all 3673
all 3674
= 747 700
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
imp 698 3680
imp 3681 89
imp 3682 3617
imp 797 3683
imp 3675 3684
all 3685
all 3686
all 3687
* 168 1367
s 3689
= 7 3690
imp 3691 89
all 3692
imp 3693 89
* 1 3690
+ 3695 5
= 1454 3696
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
imp 3694 3701
imp 3702 89
imp 3703 585
imp 568 3704
all 3705
all 3706
imp 804 3640
imp 797 3708
imp 3707 3709
all 3710
all 3711
all 3712
all 3713
v n14
= 3715 782
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
imp 779 3720
imp 3721 89
imp 3722 585
imp 568 3723
all 3724
all 3725
= 1367 578
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
imp 575 3731
imp 3732 89
imp 804 3733
imp 797 3734
imp 3726 3735
all 3736
all 3737
all 3738
all 3739
all 3740
spec 813 259 1104
spec 3741 127 3742
spec 3714 112 3743
spec 3688 17 3744
spec 3649 1057 3745
spec 3625 5 3746
spec 3597 1 3747
mp 3582 3748 1104
mp 1418 3749 1104
mp 258 3750 1104
mp 3256 3581 3751
mp 3470 3527 3752
intro 3753
= 25 747
imp 3755 89
all 3756
imp 3757 89
imp 2158 89
imp 3759 2711
imp 121 3760
spec 210 5 1104
spec 3761 576 3762
= 722 6
imp 3764 89
all 3765
imp 3766 89
imp 3767 121
spec 327 5 1104
spec 3768 576 3769
mp 1418 3770 1104
mp 3758 3763 3771
mp 3455 3772 1104
mp 1366 3754 3773
mp 1164 1104 3774
intro 3775
* 17 1107
s 3777
+ 3778 1
s 6
* 3780 127
s 3781
= 3779 3782
imp 3783 89
all 3784
imp 3785 89
* 1 3782
+ 3787 3777
= 259 3788
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
imp 3786 3793
imp 3794 89
= 1 17
refl 5
law 3797
subst 3796 5 576 1104 3798
s 1917
* 3800 127
s 3801
= 1110 3802
imp 3803 89
all 3804
imp 3805 89
* 1 3802
+ 3807 1108
= 259 3808
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
imp 3806 3813
imp 3814 89
* 1414 112
s 3816
= 7 3817
imp 3818 89
all 3819
imp 3820 89
* 1 3817
+ 3822 5
= 127 3823
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
imp 3821 3828
imp 3829 89
+ 1057 1
= 3831 3817
imp 3832 89
all 3833
imp 3834 89
+ 3822 576
= 127 3836
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
imp 3835 3841
imp 3842 89
+ 1414 1
* 1917 127
s 3845
= 3844 3846
imp 3847 89
all 3848
imp 3849 89
* 1 3846
+ 3851 747
= 259 3852
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
imp 3850 3857
imp 3858 89
= 7 3846
imp 3860 89
all 3861
imp 3862 89
+ 3851 5
= 259 3864
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
imp 3863 3869
imp 3870 89
= 576 1
imp 3871 3872
imp 3859 3873
* 3336 259
s 3875
= 169 3876
imp 3877 89
all 3878
imp 3879 89
* 1 3876
+ 3881 17
= 569 3882
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
imp 3880 3887
imp 3888 89
= 7 3876
imp 3890 89
all 3891
imp 3892 89
+ 3881 5
= 569 3894
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
imp 3893 3899
imp 3900 89
imp 3901 104
imp 3889 3902
all 3903
= 169 3533
imp 3905 89
all 3906
imp 3907 89
+ 3538 17
= 576 3909
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
imp 3908 3914
imp 3915 89
imp 3546 104
imp 3916 3917
all 3918
all 3919
= 747 519
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
imp 517 3925
imp 3926 89
= 747 674
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
imp 673 3932
imp 3933 89
imp 3934 104
imp 3927 3935
all 3936
all 3937
all 3938
spec 687 112 1104
spec 3939 17 3940
spec 3920 576 3941
spec 3904 569 3942
spec 3874 1 3943
* 1414 259
s 3945
= 3831 3946
imp 3947 89
all 3948
imp 3949 89
* 1 3946
+ 3951 576
= 569 3952
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
imp 3950 3957
imp 3958 89
= 3844 1414
imp 3960 89
all 3961
imp 3962 89
+ 1917 1
= 3964 1917
imp 3965 89
all 3966
imp 3967 89
* 1917 569
s 3969
= 7 3970
imp 3971 89
all 3972
imp 3973 89
* 1 3970
+ 3975 5
= 576 3976
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
imp 3974 3981
imp 3982 89
imp 3983 3871
imp 3968 3984
spec 3516 576 1104
spec 3985 569 3986
spec 92 1057 1104
mp 3963 3987 3988
mp 3959 3989 1104
mp 3843 3944 3990
= 169 482
imp 3992 89
all 3993
imp 3994 89
* 1 482
+ 3996 17
= 259 3997
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
imp 3995 4002
imp 4003 89
subst 4004 5 576 1104 1104
mp 3830 3991 4005
subst 3815 569 1 4006 1104
subst 3795 576 5 3799 4007
mp 1164 1104 4008
intro 4009
mp 3455 3776 4010
intro 4011
dne 4012
intro 4013
intro 4014
gen 4015
gen 4016
mp 1879 1104 4017
mp 3231 4018 1104
intro 4019
mp 3234 3453 4020
intro 4021
mp 3237 3410 4022
intro 4023
mp 3408 3409 4024
intro 4025
intro 4026
mp 3260 1104 1104
intro 4028
intro 4029
mp 3262 1104 4030
intro 4031
dne 4032
mp 3260 4027 4033
intro 4034
mp 3231 1104 1104
intro 4036
intro 4037
mp 3262 1104 4038
intro 4039
dne 4040
mp 3231 4035 4041
intro 4042
mp 3263 4043 1104
mp 3374 1104 4044
intro 4045
gen 4046
mp 3265 1104 4047
intro 4048
dne 4049
mp 3335 1104 4050
intro 4051
gen 4052
mp 3268 3308 4053
intro 4054
dne 4055
intro 4056
mp 736 1104 1104
intro 4058
intro 4059
mp 835 1104 4060
intro 4061
dne 4062
mp 736 4057 4063
intro 4064
mp 833 1104 1104
intro 4066
intro 4067
mp 835 1104 4068
intro 4069
dne 4070
mp 833 4065 4071
intro 4072
mp 836 1104 1104
intro 4074
intro 4075
mp 838 1104 4076
intro 4077
dne 4078
mp 836 4073 4079
intro 4080
mp 838 1104 2952
intro 4082
dne 4083
mp 239 4081 4084
intro 4085
mp 839 4086 1104
mp 3243 1104 4087
intro 4088
gen 4089
mp 841 1104 4090
intro 4091
dne 4092
mp 1876 1104 4093
intro 4094
gen 4095
mp 844 1104 4096
intro 4097
dne 4098
intro 4099
gen 4100
gen 4101
gen 4102
mp 888 3216 4103
intro 4104
* 358 576
s 4106
= 7 4107
imp 4108 89
all 4109
imp 4110 89
* 1 4107
+ 4112 5
= 747 4113
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
imp 4111 4118
imp 4119 89
imp 4120 89
all 4121
imp 789 89
all 4123
imp 4124 89
= 1107 251
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
imp 249 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
all 4135
spec 395 569 1104
spec 4136 259 4137
spec 4125 5 4138
= 169 4107
imp 4140 89
all 4141
imp 4142 89
+ 4112 17
= 747 4144
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
imp 4143 4149
imp 4150 89
* 618 747
s 4152
= 7 4153
imp 4154 89
all 4155
imp 4156 89
* 1 4153
+ 4158 5
= 780 4159
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
imp 4157 4164
imp 4165 89
* 618 569
s 4167
= 169 4168
imp 4169 89
all 4170
imp 4171 89
* 1 4168
+ 4173 17
= 576 4174
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
imp 4172 4179
imp 4180 89
= 7 4168
imp 4182 89
all 4183
imp 4184 89
+ 4173 5
= 576 4186
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
imp 4185 4191
imp 4192 89
imp 4193 104
imp 4181 4194
* 620 576
s 4196
= 169 4197
imp 4198 89
all 4199
imp 4200 89
* 1 4197
+ 4202 17
= 747 4203
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
imp 4201 4208
imp 4209 89
= 7 4197
imp 4211 89
all 4212
imp 4213 89
+ 4202 5
= 747 4215
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
imp 4214 4220
imp 4221 89
imp 4222 104
imp 4210 4223
all 4224
* 358 747
s 4226
= 169 4227
imp 4228 89
all 4229
imp 4230 89
* 1 4227
+ 4232 17
= 780 4233
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
imp 4231 4238
imp 4239 89
= 7 4227
imp 4241 89
all 4242
imp 4243 89
+ 4232 5
= 780 4245
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
imp 4244 4250
imp 4251 89
imp 4252 104
imp 4240 4253
all 4254
all 4255
= 1107 519
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
imp 517 4261
imp 4262 89
= 1107 674
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
imp 673 4268
imp 4269 89
imp 4270 104
imp 4263 4271
all 4272
all 4273
all 4274
spec 687 259 1104
spec 4275 127 4276
spec 4256 17 4277
spec 4225 1 4278
spec 4195 5 4279
= 722 127
imp 4281 89
all 4282
imp 4283 89
= 619 259
imp 4285 89
all 4286
imp 4287 89
imp 4166 4193
imp 4288 4289
imp 740 3618
all 4291
spec 4292 17 1104
spec 4290 1 4293
mp 4284 4294 1104
mp 4120 4295 1104
mp 2656 4280 4296
mp 2840 4297 1104
subst 4166 1 5 4298 1104
mp 4151 1104 4299
intro 4300
gen 4301
mp 4122 4139 4302
intro 4303
dne 4304
intro 4305
intro 4306
intro 4307
gen 4308
gen 4309
gen 4310
gen 4311
gen 4312
gen 4313
gen 4314
mp 814 4105 4315
intro 4316
imp 421 343
imp 220 4318
all 4319
+ 259 17
+ 4321 1
= 4322 5
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
imp 4320 4327
imp 4328 89
imp 4329 89
imp 220 4330
imp 4331 89
imp 4332 89
all 4333
+ 569 112
+ 4335 1
= 4336 5
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
imp 346 4341
imp 4342 89
imp 4343 89
imp 220 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
spec 356 113 1104
spec 4349 5 4350
imp 789 258
imp 968 4352
all 4353
all 4354
imp 4355 89
imp 1038 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 756 707
imp 740 4365
all 4366
all 4367
imp 4368 89
all 4369
+ 259 1
= 4371 5
imp 4372 89
all 4373
imp 4374 89
imp 1141 343
imp 220 4376
all 4377
= 1616 5
imp 4379 89
all 4380
imp 4381 89
imp 789 707
imp 968 4383
all 4384
all 4385
imp 4386 89
all 4387
imp 4388 89
imp 4382 4389
imp 4378 4390
imp 220 4391
imp 3617 707
imp 568 4393
all 4394
all 4395
imp 4396 89
all 4397
imp 4398 89
imp 1629 4399
imp 346 4400
imp 220 4401
all 4402
= 1256 578
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
imp 575 4408
imp 4409 89
imp 4410 707
imp 568 4411
all 4412
all 4413
imp 4414 89
all 4415
imp 4416 89
imp 2707 4417
imp 346 4418
imp 220 4419
all 4420
all 4421
spec 720 127 1104
spec 4422 112 4423
spec 4403 17 4424
spec 4392 1 4425
mp 220 4426 1104
mp 4320 4427 1104
= 4371 4321
imp 4429 89
all 4430
imp 4431 89
= 1616 4335
imp 4433 89
all 4434
imp 4435 89
imp 4340 4382
imp 4436 4437
= 1625 17
imp 4439 89
all 4440
imp 4441 89
imp 108 1629
imp 4442 4443
all 4444
+ 127 5
spec 125 127 1104
spec 4445 4446 4447
spec 4438 1 4448
= 4446 4446
spec 4430 5 1104
refl 4446
law 4452
mp 4450 4451 4453
intro 4454
mp 4432 4449 4455
mp 4326 4456 1104
mp 4375 4428 4457
= 1307 1388
imp 4459 89
all 4460
imp 4461 89
+ 1393 259
= 17 4463
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
imp 4462 4468
imp 4469 89
imp 3617 258
imp 1366 4471
all 4472
all 4473
imp 4474 89
imp 4470 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
all 4481
imp 4482 89
* 620 112
s 4484
= 619 4485
imp 4486 89
all 4487
imp 4488 89
* 1 4485
+ 4490 127
= 5 4491
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
imp 4489 4496
imp 4497 89
= 127 3249
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
imp 3247 4503
imp 4504 89
= 112 3249
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
imp 3247 4510
imp 4511 89
imp 4505 4512
imp 968 4513
all 4514
all 4515
imp 4516 89
imp 4498 4517
imp 4518 89
imp 4519 89
all 4520
imp 1141 473
imp 220 4522
all 4523
imp 1669 554
imp 220 4525
all 4526
* 846 127
s 4528
= 169 4529
imp 4530 89
all 4531
imp 4532 89
* 1 4529
+ 4534 17
= 5 4535
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
imp 4533 4540
imp 4541 89
= 259 578
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
imp 575 4547
imp 4548 89
imp 4549 592
imp 1366 4550
all 4551
all 4552
imp 4553 89
imp 4542 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
imp 339 4559
imp 4527 4560
imp 550 4561
imp 339 425
imp 220 4563
all 4564
= 5 2833
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
imp 2832 4570
imp 4571 89
= 569 749
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
imp 746 4577
imp 4578 89
= 112 749
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
imp 746 4584
imp 4585 89
imp 4579 4586
imp 568 4587
all 4588
all 4589
imp 4590 89
imp 4572 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 421 4596
imp 4565 4597
imp 417 4598
all 4599
spec 608 1 1104
spec 607 5 4601
spec 4600 112 4602
spec 4562 17 4603
mp 304 4604 1104
mp 4524 4605 1104
= 4336 17
imp 4607 89
all 4608
imp 4609 89
= 113 4335
imp 4611 89
all 4612
imp 4613 89
+ 576 127
= 128 4615
imp 4616 89
all 4617
imp 4618 89
+ 4615 1
= 4620 5
imp 4621 89
all 4622
imp 4623 89
imp 4624 692
imp 4619 4625
= 4371 17
imp 4627 89
all 4628
imp 4629 89
imp 108 4375
imp 4630 4631
all 4632
spec 125 17 1104
spec 4633 4321 4634
spec 4626 5 4635
+ 17 259
= 4637 4321
spec 4612 259 1104
+ 1 112
= 113 4640
spec 15 17 1104
spec 4641 259 4642
mp 4638 4639 4643
intro 4644
mp 4614 4636 4645
mp 4610 4646 1104
mp 117 4606 4647
= 1512 1707
imp 4649 89
all 4650
imp 4651 89
+ 1712 569
= 17 4653
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
imp 4652 4658
imp 4659 89
imp 3640 258
imp 1702 4661
all 4662
all 4663
imp 4664 89
imp 4660 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
spec 4671 1 1104
imp 789 4512
imp 968 4675
all 4676
all 4677
imp 4678 89
imp 4498 4679
imp 4680 89
spec 4478 17 1104
mp 4498 1104 1104
= 259 3539
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
imp 3537 4688
imp 4689 89
= 127 3539
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
imp 3537 4695
imp 4696 89
imp 4690 4697
imp 2702 4698
= 259 749
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
imp 746 4704
imp 4705 89
imp 4579 4706
imp 1702 4707
all 4708
spec 4709 5 1104
spec 4699 1 4710
mp 968 4711 1104
* 358 780
s 4713
= 7 4714
imp 4715 89
all 4716
imp 4717 89
* 1 4714
+ 4719 5
= 1107 4720
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
imp 4718 4725
imp 4726 89
imp 4727 4690
imp 2702 4728
imp 3640 4579
imp 1702 4730
all 4731
spec 4732 5 1104
spec 4729 1 4733
mp 968 4734 1104
mp 789 4735 1104
mp 4505 4712 4736
intro 4737
intro 4738
gen 4739
gen 4740
mp 4678 4683 4741
intro 4742
mp 4681 4682 4743
intro 4744
mp 4480 4674 4745
intro 4746
intro 4747
mp 4516 1104 1104
intro 4749
intro 4750
mp 4518 1104 4751
intro 4752
dne 4753
mp 4516 4748 4754
intro 4755
intro 4683
intro 4757
mp 4518 1104 4758
intro 4759
dne 4760
mp 4498 4756 4761
intro 4762
mp 4519 4763 1104
mp 4673 1104 4764
intro 4765
gen 4766
mp 4521 4648 4767
intro 4768
dne 4769
mp 4483 1104 4770
intro 4771
gen 4772
mp 4370 4458 4773
intro 4774
dne 4775
intro 4776
mp 4326 1104 1104
intro 4778
intro 4779
mp 4328 1104 4780
intro 4781
dne 4782
mp 4326 4777 4783
intro 4784
mp 4320 1104 1104
intro 4786
intro 4787
mp 4328 1104 4788
intro 4789
dne 4790
mp 4320 4785 4791
intro 4792
mp 4329 1104 1104
intro 4794
intro 4795
mp 4331 1104 4796
intro 4797
dne 4798
mp 4329 4793 4799
intro 4800
mp 220 1104 1104
intro 4802
intro 4803
mp 4331 1104 4804
intro 4805
dne 4806
mp 220 4801 4807
intro 4808
mp 4332 4809 1104
mp 4364 1104 4810
intro 4811
gen 4812
mp 4334 4351 4813
intro 4814
dne 4815
gen 4816
gen 4817
gen 4818
gen 4819
mp 773 4317 4820
intro 4821
= 169 127
imp 4823 89
all 4824
imp 4825 89
imp 756 4512
imp 4826 4827
all 4828
all 4829
imp 4830 89
all 4831
imp 4832 89
imp 339 4833
all 4834
= 25 17
imp 4836 89
all 4837
imp 4838 89
spec 4834 5 1104
spec 92 5 1104
mp 4839 4840 4841
intro 4842
= 169 618
imp 4844 89
all 4845
imp 4846 89
imp 4847 4827
all 4848
all 4849
imp 4850 89
all 4851
imp 4852 89
imp 480 4853
imp 4834 4854
all 4855
= 2 17
imp 4857 89
all 4858
imp 4859 89
imp 243 708
all 4861
all 4862
imp 4863 89
all 4864
imp 4865 89
imp 4860 4866
ind 4834
= 0 251
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
imp 249 4873
imp 4874 89
imp 3256 4875
imp 243 4876
all 4877
all 4878
spec 4864 0 1104
= 169 17
imp 4881 89
all 4882
imp 4883 89
spec 181 5 1104
= 722 0
imp 4886 89
all 4887
imp 4888 89
imp 97 2711
imp 4889 4890
spec 2720 0 2721
spec 4891 5 4892
mp 243 4893 1104
spec 97 5 1104
mp 4860 4894 4895
mp 4884 4885 4896
intro 4897
dne 4898
intro 4899
intro 4900
gen 4901
gen 4902
mp 4879 4880 4903
intro 4904
intro 4905
mp 4867 4868 4906
mp 339 1104 1104
= 169 620
imp 4909 89
all 4910
imp 4911 89
imp 789 592
imp 4912 4913
all 4914
all 4915
imp 4916 89
all 4917
imp 4918 89
imp 3546 89
all 4920
imp 756 89
all 4922
imp 4923 89
= 780 251
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
imp 249 4929
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
all 4934
spec 395 259 1104
spec 4935 127 4936
spec 4924 5 4937
imp 3617 4586
imp 850 4939
all 4940
all 4941
imp 4942 89
all 4943
imp 4944 89
* 618 259
s 4946
= 169 4947
imp 4948 89
all 4949
imp 4950 89
* 1 4947
+ 4952 17
= 5 4953
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
imp 4951 4958
imp 4959 89
imp 4706 4586
imp 740 4961
all 4962
all 4963
imp 4964 89
imp 4960 4965
imp 4966 89
imp 4967 89
all 4968
= 216 259
imp 4970 89
all 4971
imp 4972 89
= 59 569
imp 4974 89
all 4975
imp 4976 89
imp 1141 4977
imp 220 4978
all 4979
* 620 569
s 4981
= 169 4982
imp 4983 89
all 4984
imp 4985 89
* 1 4982
+ 4987 17
= 5 4988
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
imp 4986 4993
imp 4994 89
= 569 782
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
imp 779 5000
imp 5001 89
= 112 782
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
imp 779 5007
imp 5008 89
imp 5002 5009
imp 968 5010
all 5011
all 5012
imp 5013 89
imp 4995 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 1141 5019
imp 4980 5020
imp 4973 5021
= 216 569
imp 5023 89
all 5024
imp 5025 89
= 59 576
imp 5027 89
all 5028
imp 5029 89
imp 339 5030
imp 220 5031
all 5032
= 5 4144
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
imp 4143 5038
imp 5039 89
= 576 3610
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
imp 3608 5045
imp 5046 89
= 112 3610
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
imp 3608 5052
imp 5053 89
imp 5047 5054
imp 568 5055
all 5056
all 5057
imp 5058 89
imp 5040 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 1669 5064
imp 5033 5065
imp 5026 5066
all 5067
= 747 578
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
imp 575 5073
imp 5074 89
imp 5075 592
imp 568 5076
all 5077
all 5078
imp 5079 89
imp 564 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
imp 339 5085
imp 557 5086
imp 550 5087
all 5088
all 5089
spec 608 5 1104
spec 5090 112 5091
spec 5068 17 5092
spec 5022 1 5093
mp 417 5094 1104
imp 1690 4977
imp 220 5096
spec 5097 1 1104
mp 220 5098 1104
= 128 569
imp 5100 89
all 5101
imp 5102 89
= 25 259
imp 5104 89
all 5105
imp 5106 89
imp 4375 108
imp 5107 5108
spec 125 1 1104
spec 124 112 5110
spec 5109 259 5111
mp 421 5112 1104
mp 5103 5113 1104
mp 1669 5099 5114
intro 5115
intro 5116
gen 5117
mp 428 5095 5118
= 1625 127
imp 5120 89
all 5121
imp 5122 89
imp 2707 108
imp 3758 5124
spec 124 569 5110
spec 5125 112 5126
* 618 576
s 5128
= 7 5129
imp 5130 89
all 5131
imp 5132 89
* 1 5129
+ 5134 5
= 747 5135
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
imp 5133 5140
imp 5141 89
= 8 747
imp 5143 89
all 5144
imp 5145 89
imp 5142 5146
= 8 780
imp 5148 89
all 5149
imp 5150 89
imp 789 5151
all 5152
= 8 1107
imp 5154 89
all 5155
imp 5156 89
imp 4132 5157
all 5158
all 5159
spec 613 569 1104
spec 5160 259 5161
spec 5153 17 5162
spec 5147 1 5163
mp 3546 5164 1104
mp 1690 5127 5165
mp 5123 5166 1104
mp 421 5119 5167
imp 3640 5009
imp 1061 5169
all 5170
all 5171
imp 5172 89
all 5173
imp 5174 89
spec 5173 1 1104
= 5 259
imp 5177 89
= 722 576
imp 5179 89
all 5180
imp 5181 89
= 569 4245
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
imp 4244 5187
imp 5188 89
= 127 4245
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
imp 4244 5194
imp 5195 89
imp 5189 5196
imp 5182 5197
= 259 3610
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
imp 3608 5203
imp 5204 89
imp 5047 5205
imp 1366 5206
all 5207
spec 5208 5 1104
spec 5198 1 5209
mp 740 5210 1104
* 358 1107
s 5212
= 7 5213
imp 5214 89
all 5215
imp 5216 89
* 1 5213
+ 5218 5
= 1256 5219
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
imp 5217 5224
imp 5225 89
imp 5226 5189
imp 5182 5227
imp 3664 5047
imp 1366 5229
all 5230
spec 5231 5 1104
spec 5228 1 5232
mp 740 5233 1104
mp 3617 5234 1104
mp 4706 5211 5235
intro 5236
spec 3761 259 3762
spec 3768 259 3769
mp 850 5239 1104
mp 1624 5238 5240
mp 5178 5241 1104
mp 740 5237 5242
mp 4586 1104 5243
intro 5244
* 6 747
s 5246
= 169 5247
imp 5248 89
all 5249
imp 5250 89
* 1 5247
+ 5252 17
= 127 5253
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
imp 5251 5258
imp 5259 89
subst 3796 5 259 1104 3798
* 846 780
s 5262
= 7 5263
imp 5264 89
all 5265
imp 5266 89
* 1 5263
+ 5268 5
= 1107 5269
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
imp 5267 5274
imp 5275 89
* 1057 747
s 5277
= 7 5278
imp 5279 89
all 5280
imp 5281 89
* 1 5278
+ 5283 5
= 127 5284
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
imp 5282 5289
imp 5290 89
= 619 5263
imp 5292 89
all 5293
imp 5294 89
+ 5268 127
= 1107 5296
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
imp 5295 5301
imp 5302 89
* 1057 1107
s 5304
= 1307 5305
imp 5306 89
all 5307
imp 5308 89
* 1 5305
+ 5310 259
= 1256 5311
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
imp 5309 5316
imp 5317 89
= 7 5305
imp 5319 89
all 5320
imp 5321 89
+ 5310 5
= 1256 5323
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
imp 5322 5328
imp 5329 89
imp 5330 2331
imp 5318 5331
* 1414 1256
s 5333
= 169 5334
imp 5335 89
all 5336
imp 5337 89
* 1 5334
+ 5339 17
= 1367 5340
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
imp 5338 5345
imp 5346 89
= 7 5334
imp 5348 89
all 5349
imp 5350 89
+ 5339 5
= 1367 5352
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
imp 5351 5357
imp 5358 89
imp 5359 104
imp 5347 5360
all 5361
* 358 1367
s 5363
= 169 5364
imp 5365 89
all 5366
imp 5367 89
* 1 5364
+ 5369 17
= 1454 5370
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
imp 5368 5375
imp 5376 89
= 7 5364
imp 5378 89
all 5379
imp 5380 89
+ 5369 5
= 1454 5382
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
imp 5381 5387
imp 5388 89
imp 5389 104
imp 5377 5390
all 5391
all 5392
= 3715 519
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
imp 517 5398
imp 5399 89
= 3715 674
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
imp 673 5405
imp 5406 89
imp 5407 104
imp 5400 5408
all 5409
all 5410
all 5411
spec 687 780 1104
spec 5412 747 5413
spec 5393 259 5414
spec 5362 112 5415
spec 5332 1 5416
mp 5303 5417 1104
mp 5276 5418 1104
subst 5291 112 1 5419 1104
intro 5420
* 6 1107
s 5422
= 169 5423
imp 5424 89
all 5425
imp 5426 89
* 1 5423
+ 5428 17
= 1256 5429
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
imp 5427 5434
imp 5435 89
= 1 569
refl 259
law 5438
subst 5437 259 5 5261 5439
subst 5436 5 259 5440 1104
mp 5276 5421 5441
subst 5260 259 5 5261 5442
mp 4586 1104 5443
intro 5444
mp 5178 5245 5445
intro 5446
dne 5447
intro 5448
intro 5449
gen 5450
gen 5451
mp 4942 5176 5452
intro 5453
intro 5454
mp 4964 1104 1104
intro 5456
intro 5457
mp 4966 1104 5458
intro 5459
dne 5460
mp 4964 5455 5461
intro 5462
mp 4960 1104 1104
intro 5464
intro 5465
mp 4966 1104 5466
intro 5467
dne 5468
mp 4960 5463 5469
intro 5470
mp 4967 5471 1104
mp 5175 1104 5472
intro 5473
gen 5474
mp 4969 5168 5475
intro 5476
dne 5477
mp 4945 1104 5478
intro 5479
gen 5480
mp 4921 4938 5481
intro 5482
dne 5483
mp 4919 1104 5484
intro 5485
gen 5486
mp 4832 4908 5487
intro 5488
dne 5489
intro 5490
= 25 168
imp 5492 89
all 5493
imp 5494 89
imp 186 108
imp 5495 5496
spec 124 193 5110
spec 5497 17 5498
spec 102 1 1104
mp 102 5499 5500
mp 480 5501 1104
mp 339 5491 5502
intro 5503
intro 5504
gen 5505
mp 4856 4907 5506
mp 4835 4843 5507
intro 5508
intro 5509
intro 5510
gen 5511
gen 5512
gen 5513
gen 5514
mp 721 4822 5515
intro 5516
+ 527 5
= 5518 259
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
imp 673 5523
imp 5524 89
+ 527 17
= 5526 259
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
imp 517 5531
imp 5532 89
= 722 4947
imp 5534 89
all 5535
imp 5536 89
* 4947 1
+ 5538 112
= 5539 569
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
imp 5537 5544
imp 5545 89
= 7 4947
imp 5547 89
all 5548
imp 5549 89
+ 5538 5
= 5551 569
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
imp 5550 5556
imp 5557 89
imp 5558 2158
imp 5546 5559
* 4982 1
+ 5561 17
= 5562 576
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
imp 4986 5567
imp 5568 89
= 7 4982
imp 5570 89
all 5571
imp 5572 89
+ 5561 5
= 5574 576
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
imp 5573 5579
imp 5580 89
imp 5581 104
imp 5569 5582
all 5583
= 644 747
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
imp 643 5589
imp 5590 89
= 364 747
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
imp 362 5596
imp 5597 89
imp 5598 104
imp 5591 5599
all 5600
all 5601
spec 663 127 1104
spec 5602 244 5603
spec 5584 5 5604
spec 5560 1 5605
+ 4952 5
= 569 5607
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
imp 5550 5612
imp 5613 89
imp 5614 5558
* 571 1
+ 5616 5
= 5617 576
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
imp 575 5622
imp 5623 89
imp 585 5624
all 5625
= 747 251
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
imp 249 5631
imp 5632 89
= 378 747
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
imp 249 5638
imp 5639 89
imp 5633 5640
all 5641
all 5642
spec 668 127 1104
spec 5643 112 5644
spec 5626 17 5645
spec 5615 5 5646
mp 526 5647 1104
mp 5533 5606 5648
spec 5615 1 5646
mp 681 5650 1104
mp 5525 5649 5651
intro 5652
intro 5653
gen 5654
gen 5655
gen 5656
gen 5657
gen 5658
mp 688 5517 5659
intro 5660
mp 249 1104 1104
intro 5662
intro 5663
mp 257 1104 5664
intro 5665
dne 5666
mp 249 1104 5667
mp 255 1104 1104
intro 5669
intro 5670
mp 257 1104 5671
intro 5672
dne 5673
spec 5528 1 1104
* 485 5
+ 5676 17
= 5677 1
= 1 259
refl 127
law 5680
subst 5679 127 251 1104 5681
= 5677 42
= 527 518
spec 66 245 1104
spec 5684 1 5685
refl 378
law 5687
subst 5683 377 250 5686 5688
subst 5678 251 127 5682 5689
mp 379 5675 5690
intro 5691
mp 5530 1104 5692
intro 5693
gen 5694
mp 254 5674 5695
intro 5696
dne 5697
mp 382 5668 5698
intro 5699
intro 5700
gen 5701
gen 5702
gen 5703
gen 5704
mp 669 5661 5705
intro 5706
imp 630 89
all 5708
+ 625 17
= 626 5710
+ 1 127
= 5712 4640
= 127 112
imp 5713 5714
+ 1 259
= 5716 13
= 259 5
imp 5717 5718
all 5719
spec 46 112 1104
spec 5720 17 5721
spec 5715 625 5722
+ 2513 127
= 5724 1
= 569 1
* 620 1
+ 5727 112
+ 2513 112
= 5728 5729
imp 339 2158
imp 121 5731
spec 214 5 1104
spec 5732 1 5733
= 722 620
imp 5735 89
all 5736
imp 5737 89
= 619 846
imp 5739 89
all 5740
imp 5741 89
+ 988 112
= 5743 569
+ 5727 127
= 5745 569
imp 5746 204
imp 5744 5747
imp 5742 5748
= 1307 1057
imp 5750 89
all 5751
imp 5752 89
+ 1387 127
= 5754 576
* 846 1
+ 5756 259
= 5757 576
imp 5758 204
imp 5755 5759
imp 5753 5760
all 5761
= 1512 1414
imp 5763 89
all 5764
imp 5765 89
+ 1706 259
= 5767 747
* 1057 1
+ 5769 17
= 5770 747
imp 5771 204
imp 5768 5772
imp 5766 5773
all 5774
all 5775
= 619 1917
imp 5777 89
all 5778
imp 5779 89
+ 2255 112
= 5781 780
* 1414 1
+ 5783 17
= 5784 780
imp 5785 204
imp 5782 5786
imp 5780 5787
all 5788
all 5789
all 5790
= 626 1107
= 629 1107
imp 5793 204
imp 5792 5794
imp 624 5795
all 5796
all 5797
all 5798
all 5799
spec 638 259 1104
spec 5800 127 5801
spec 5791 17 5802
spec 5776 112 5803
spec 5762 1 5804
spec 5749 5 5805
mp 5738 5806 1104
mp 630 5807 1104
mp 627 5808 1104
mp 108 5734 5809
= 1307 846
imp 5811 89
all 5812
imp 5813 89
= 5724 569
= 5728 569
imp 5816 339
imp 5815 5817
imp 5814 5818
= 1512 1057
imp 5820 89
all 5821
imp 5822 89
+ 1387 259
= 5824 576
+ 5756 127
= 5826 576
imp 5827 204
imp 5825 5828
imp 5823 5829
all 5830
= 3831 1414
imp 5832 89
all 5833
imp 5834 89
+ 1706 569
= 5836 747
imp 5837 5772
imp 5835 5838
all 5839
all 5840
spec 5791 112 5802
spec 5841 17 5842
spec 5831 5 5843
spec 5819 1 5844
mp 624 5845 1104
mp 627 5846 1104
mp 630 5847 1104
mp 204 5810 5848
subst 3796 5 1 5849 3798
subst 2159 1 5 5850 2179
refl 5710
law 5852
subst 5730 5 1 5851 5853
= 1 5743
refl 629
law 5856
subst 5855 629 259 1104 5857
subst 5726 629 5710 5854 5858
subst 5725 259 5710 5859 1104
mp 5711 5723 5860
mp 2330 1104 5861
intro 5862
gen 5863
mp 5709 1104 5864
intro 5865
dne 5866
mp 37 1104 5867
intro 5868
gen 5869
mp 647 1104 5870
intro 5871
dne 5872
intro 5873
mp 655 1104 1104
intro 5875
intro 5876
mp 657 1104 5877
intro 5878
dne 5879
mp 655 5874 5880
intro 5881
mp 362 1104 1104
intro 5883
intro 5884
mp 657 1104 5885
intro 5886
dne 5887
mp 362 5882 5888
intro 5889
mp 658 5890 1104
intro 5891
mp 648 1104 1104
intro 5893
intro 5894
mp 650 1104 5895
intro 5896
dne 5897
mp 648 5892 5898
intro 5899
mp 643 1104 1104
intro 5901
intro 5902
mp 650 1104 5903
intro 5904
dne 5905
mp 643 5900 5906
intro 5907
mp 651 5908 1104
intro 5909
intro 5910
gen 5911
gen 5912
gen 5913
gen 5914
mp 664 5707 5915
intro 5916
s 5724
+ 5918 1
= 5919 5724
imp 5920 89
all 5921
imp 5922 89
spec 181 626 1104
+ 5743 1
= 5925 5724
imp 5926 89
all 5927
imp 5928 89
= 5919 5743
imp 5930 89
all 5931
imp 5932 89
+ 2878 259
s 5934
+ 5935 1
* 846 17
+ 5937 127
= 5936 5938
imp 5939 89
all 5940
imp 5941 89
+ 5938 1
= 5943 5
imp 5944 89
all 5945
imp 5946 89
= 5936 5
imp 5948 89
all 5949
imp 5950 89
imp 5947 5951
imp 5942 5952
* 1057 127
+ 5954 569
s 5955
+ 5956 1
= 5957 17
imp 5958 89
all 5959
imp 5960 89
= 5957 5
imp 5962 89
all 5963
imp 5964 89
imp 108 5965
imp 5961 5966
all 5967
s 626
spec 125 5969 1104
spec 5968 629 5970
spec 5953 626 5971
+ 2513 620
+ 5973 1
= 5974 5743
imp 5975 89
all 5976
imp 5977 89
= 5919 5973
imp 5979 89
all 5980
imp 5981 89
+ 2878 846
= 5936 5983
imp 5984 89
all 5985
imp 5986 89
+ 5983 1
= 5988 5
imp 5989 89
all 5990
imp 5991 89
imp 5992 5951
imp 5987 5993
+ 625 618
spec 5968 5995 5970
spec 5994 629 5996
+ 2513 618
+ 5998 1
= 5999 5973
imp 6000 89
all 6001
imp 6002 89
= 5919 5998
imp 6004 89
all 6005
imp 6006 89
+ 2878 620
= 5936 6008
imp 6009 89
all 6010
imp 6011 89
+ 6008 1
= 6013 5
imp 6014 89
all 6015
imp 6016 89
imp 6017 5951
imp 6012 6018
+ 625 358
spec 5968 6020 5970
spec 6019 5995 6021
= 5969 6020
= 5918 1
imp 6024 5951
spec 110 5969 1104
spec 6025 6020 6026
= 1 5998
addS 625 112
law 6029
refl 6020
law 6031
subst 6028 6020 5969 6030 6032
mp 6023 6027 6033
mp 6007 6022 6034
+ 2513 1
= 6036 2513
imp 6037 89
all 6038
imp 6039 89
+ 2878 1
= 6041 2878
imp 6042 89
all 6043
imp 6044 89
= 1307 5
imp 6046 89
all 6047
imp 6048 89
+ 2878 5
= 6013 6050
imp 6051 89
all 6052
imp 6053 89
imp 6049 6054
imp 6045 6055
+ 5954 1
= 6057 5954
imp 6058 89
all 6059
imp 6060 89
+ 5954 17
+ 6062 1
+ 5954 5
= 6063 6064
imp 6065 89
all 6066
imp 6067 89
imp 108 6068
imp 6061 6069
all 6070
+ 3945 1
= 6072 112
imp 6073 89
all 6074
imp 6075 89
+ 3945 17
+ 6077 1
= 6078 135
imp 6079 89
all 6080
imp 6081 89
imp 108 6082
imp 6076 6083
all 6084
all 6085
spec 144 625 1104
spec 6086 625 6087
spec 6071 358 6088
spec 6056 618 6089
spec 92 625 1104
mp 6040 6090 6091
mp 624 6092 1104
mp 6003 6035 6093
mp 5982 5997 6094
+ 988 1
= 6096 5743
imp 6097 89
all 6098
imp 6099 89
= 5974 988
imp 6101 89
all 6102
imp 6103 89
= 5988 5937
imp 6105 89
all 6106
imp 6107 89
+ 5937 1
= 6109 5
imp 6110 89
all 6111
imp 6112 89
imp 6113 5992
imp 6108 6114
+ 5954 1057
+ 6116 1
= 6117 17
imp 6118 89
all 6119
imp 6120 89
= 6117 5
imp 6122 89
all 6123
imp 6124 89
imp 108 6125
imp 6121 6126
all 6127
spec 125 5995 1104
spec 6128 628 6129
spec 6115 629 6130
* 620 168
+ 6132 1
= 6133 988
imp 6134 89
all 6135
imp 6136 89
= 5974 6132
imp 6138 89
all 6139
imp 6140 89
* 846 358
= 5988 6142
imp 6143 89
all 6144
imp 6145 89
+ 6142 1
= 6147 5
imp 6148 89
all 6149
imp 6150 89
imp 6151 5992
imp 6146 6152
* 618 6
spec 6128 6154 6129
spec 6153 628 6155
= 5995 6154
= 5973 1
imp 6158 5992
spec 110 5995 1104
spec 6159 6154 6160
= 1 6132
mulS 618 5
law 6163
refl 6154
law 6165
subst 6162 6154 5995 6164 6166
mp 6157 6161 6167
mp 6141 6156 6168
= 6147 1387
imp 6170 89
all 6171
imp 6172 89
imp 2711 6173
imp 2877 6174
= 3831 1057
imp 6176 89
all 6177
imp 6178 89
* 1057 17
+ 6180 1
= 6181 1706
imp 6182 89
all 6183
imp 6184 89
imp 108 6185
imp 6179 6186
all 6187
= 3844 112
imp 6189 89
all 6190
imp 6191 89
* 1414 17
+ 6193 1
= 6194 148
imp 6195 89
all 6196
imp 6197 89
imp 108 6198
imp 6192 6199
all 6200
all 6201
spec 157 618 1104
spec 6202 618 6203
spec 6188 6 6204
spec 6175 1 6205
mp 2873 6206 2911
mp 186 6207 1104
mp 6137 6169 6208
mp 6104 6131 6209
= 629 629
spec 6098 17 1104
mp 6211 6212 5857
intro 6213
mp 6100 6210 6214
mp 5978 6095 6215
mp 5933 5972 6216
= 629 626
= 5743 1
imp 6219 5947
spec 110 629 1104
spec 6220 626 6221
= 1 5724
refl 626
law 6224
subst 6223 626 259 1104 6225
subst 6219 259 626 6226 1104
mp 6218 6222 6227
mp 5929 6217 6228
mp 5923 5924 6229
intro 6230
imp 204 89
spec 616 1 1104
spec 615 5 6233
mp 6232 6234 1104
mp 186 6231 6235
intro 6236
dne 6237
intro 6238
intro 6239
intro 6240
gen 6241
gen 6242
gen 6243
gen 6244
gen 6245
gen 6246
mp 639 5917 6247
intro 6248
imp 2159 89
spec 210 1 1104
spec 209 5 6251
imp 347 339
spec 206 5 1104
spec 6253 1 6254
mp 200 6255 1104
mp 204 6252 6256
imp 2158 121
spec 110 5 1104
spec 6258 1 6259
subst 2159 1 5 1104 2179
mp 104 6260 6261
mp 108 1104 6262
intro 6263
mp 6250 6257 6264
intro 6265
gen 6266
gen 6267
mp 617 6249 6268
intro 6269
+ 5 250
= 6271 127
spec 5105 250 1104
* 5 485
+ 17 6274
= 6275 1
= 25 42
spec 15 5 1104
spec 6277 250 6278
subst 6276 251 127 5682 6279
mp 6272 6273 6280
intro 6281
mp 5107 1104 6282
intro 6283
gen 6284
mp 254 5674 6285
intro 6286
dne 6287
intro 6288
gen 6289
gen 6290
gen 6291
gen 6292
mp 614 6270 6293
intro 6294
= 7 127
imp 6296 89
all 6297
imp 6298 89
* 6 259
s 6300
* 6301 1
* 4947 17
s 6303
= 6302 6304
imp 6305 89
all 6306
imp 6307 89
imp 6299 6308
all 6309
imp 6310 89
all 6311
imp 204 425
imp 220 6313
all 6314
* 6 569
s 6316
* 6317 1
* 3533 17
s 6319
= 6318 6320
imp 6321 89
all 6322
imp 6323 89
imp 480 6324
all 6325
imp 6326 89
all 6327
imp 6328 89
imp 6315 6329
imp 417 6330
spec 499 17 1104
spec 6331 5 6332
mp 550 6333 1104
mp 557 6334 1104
+ 4952 112
= 5 6336
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
imp 5537 6341
imp 6342 89
imp 756 4586
imp 740 6344
all 6345
all 6346
imp 6347 89
imp 6343 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
s 5676
* 484 259
+ 6355 17
* 6354 6356
+ 259 6357
= 6358 519
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
imp 517 6363
imp 6364 89
* 4982 112
s 6366
* 4981 576
+ 6368 127
* 6367 6369
+ 576 6370
= 6371 578
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
imp 575 6376
imp 6377 89
imp 585 6378
imp 568 6379
all 6380
all 6381
imp 6382 89
imp 6365 6383
imp 6384 89
s 377
* 244 127
+ 6387 5
* 6386 6388
+ 127 6389
spec 6351 6390 1104
= 25 484
imp 6392 89
all 6393
imp 6394 89
imp 121 3767
spec 175 5 1104
spec 6396 244 6397
= 128 484
imp 6399 89
all 6400
imp 6401 89
= 25 127
imp 6403 89
all 6404
imp 6405 89
= 113 259
imp 6407 89
all 6408
imp 6409 89
imp 4375 121
imp 6410 6411
= 128 17
imp 6413 89
all 6414
imp 6415 89
imp 108 692
imp 6416 6417
all 6418
spec 125 5 1104
spec 6419 112 6420
spec 6412 244 6421
mp 6406 6422 1104
+ 3431 1
= 6424 484
imp 6425 89
all 6426
imp 6427 89
= 128 3431
imp 6429 89
all 6430
imp 6431 89
* 51 259
= 4371 6433
imp 6434 89
all 6435
imp 6436 89
+ 6433 1
= 6438 5
imp 6439 89
all 6440
imp 6441 89
imp 6442 4375
imp 6437 6443
= 1616 17
imp 6445 89
all 6446
imp 6447 89
imp 108 4382
imp 6448 6449
all 6450
spec 125 112 1104
spec 6451 3005 6452
spec 6444 244 6453
= 112 3005
imp 2331 4375
spec 110 112 1104
spec 6456 3005 6457
= 1 3431
spec 56 112 1104
refl 3005
law 6461
subst 6459 3005 112 6460 6462
mp 6455 6458 6463
mp 6432 6454 6464
= 128 127
imp 6466 89
all 6467
imp 6468 89
= 216 358
imp 6470 89
all 6471
imp 6472 89
= 216 618
imp 6474 89
all 6475
imp 6476 89
= 6438 625
imp 6478 89
all 6479
imp 6480 89
imp 4375 6481
imp 6477 6482
= 216 620
imp 6484 89
all 6485
imp 6486 89
+ 2599 1
= 6488 988
imp 6489 89
all 6490
imp 6491 89
imp 108 6492
imp 6487 6493
all 6494
= 6488 148
imp 6496 89
all 6497
imp 6498 89
imp 108 6499
imp 550 6500
all 6501
all 6502
spec 157 51 1104
spec 6503 168 6504
spec 6495 112 6505
spec 6483 112 6506
spec 299 17 1104
mp 6473 6507 6508
spec 92 112 1104
mp 6469 6509 6510
mp 6428 6465 6511
mp 6402 6423 6512
mp 6395 6398 6513
mp 517 1104 6514
* 1 6388
+ 6516 127
* 6517 245
+ 6518 5
= 6390 6519
spec 6360 6517 1104
s 527
* 6522 6356
+ 259 6523
* 1 6356
+ 6525 259
* 6526 485
+ 6527 17
= 6524 6528
s 5538
* 4946 569
+ 6531 5
* 6530 6532
+ 569 6533
* 1 6532
+ 6535 569
* 6536 4947
+ 6537 5
= 6534 6538
all 6539
s 5561
* 4981 17
+ 6542 5
* 6541 6543
+ 17 6544
* 1 6543
+ 6546 17
* 6547 4982
+ 6548 5
= 6545 6549
all 6550
all 6551
spec 512 244 1104
spec 6552 127 6553
spec 6540 5 6554
spec 6529 1 6555
mp 6520 6521 6556
intro 6557
mp 6362 6515 6558
intro 6559
mp 6365 1104 6560
= 5616 6370
imp 6562 89
all 6563
imp 6564 89
* 4107 1
= 6566 5
imp 6567 89
all 6568
imp 6569 89
+ 747 5
= 6571 4144
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
imp 4143 6576
imp 6577 89
imp 6570 6578
imp 4151 6579
+ 6531 112
* 6304 6581
= 169 4153
imp 6583 89
all 6584
imp 6585 89
+ 4158 17
= 780 6587
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
imp 6586 6592
imp 6593 89
* 4153 1
= 6595 5
imp 6596 89
all 6597
imp 6598 89
+ 780 5
= 6600 6587
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
imp 6586 6605
imp 6606 89
imp 6599 6607
imp 6594 6608
all 6609
= 169 4714
imp 6611 89
all 6612
imp 6613 89
+ 4719 17
= 1107 6615
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
imp 6614 6620
imp 6621 89
* 4714 1
= 6623 5
imp 6624 89
all 6625
imp 6626 89
+ 1107 5
= 6628 6615
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
imp 6614 6633
imp 6634 89
imp 6627 6635
imp 6622 6636
all 6637
all 6638
= 1256 519
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
imp 517 6644
imp 6645 89
+ 1256 5
= 6647 519
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
imp 517 6652
imp 6653 89
imp 531 6654
imp 6646 6655
all 6656
all 6657
all 6658
spec 545 569 1104
spec 6659 259 6660
spec 6639 5 6661
spec 6610 1 6662
spec 6580 6582 6663
mp 585 6664 1104
= 5616 6367
imp 6666 89
all 6667
imp 6668 89
* 846 576
s 6670
* 6671 127
s 6672
= 6566 6673
imp 6674 89
all 6675
imp 6676 89
* 6673 5
= 6566 6678
imp 6679 89
all 6680
imp 6681 89
imp 6677 6682
= 6595 17
imp 6684 89
all 6685
imp 6686 89
= 6595 69
imp 6688 89
all 6689
imp 6690 89
imp 6687 6691
all 6692
spec 324 6301 1104
spec 6693 6304 6694
spec 6683 6581 6695
= 7 569
imp 6697 89
all 6698
imp 6699 89
* 6 576
s 6701
* 6702 1
= 6703 6673
imp 6704 89
all 6705
imp 6706 89
imp 6700 6707
spec 6708 5 1104
mp 568 6709 1104
mp 6669 6696 6710
mp 6565 6665 6711
intro 6712
intro 6713
gen 6714
gen 6715
mp 6382 6561 6716
intro 6717
mp 6385 6391 6718
intro 6719
mp 6353 1104 6720
intro 6721
gen 6722
mp 6312 6335 6723
intro 6724
dne 6725
intro 6726
intro 6727
intro 6728
gen 6729
gen 6730
gen 6731
gen 6732
mp 609 6295 6733
intro 6734
mp 517 1104 1104
intro 6736
intro 6737
mp 525 1104 6738
intro 6739
dne 6740
mp 517 1104 6741
mp 523 1104 1104
intro 6743
intro 6744
mp 525 1104 6745
intro 6746
dne 6747
+ 569 17
= 6749 6336
imp 6750 89
all 6751
imp 6752 89
= 5538 17
imp 6754 89
all 6755
+ 576 112
+ 4987 127
= 6757 6758
imp 6759 89
all 6760
imp 6761 89
* 8 4947
+ 6763 112
= 6749 6764
spec 6760 8 1104
* 18 4982
+ 6767 127
= 4640 6768
* 5 4947
+ 6770 112
= 1 576
refl 569
law 6773
subst 6772 569 6771 1104 6774
* 17 4982
+ 6776 127
+ 6777 1
= 6778 6768
* 4982 5
= 1 6780
refl 5538
law 6782
subst 6781 5538 17 1104 6783
subst 1303 17 5538 6784 1543
+ 6777 6780
= 6786 1
* 1 1613
* 5 1613
+ 260 112
+ 6789 6790
+ 5 6791
+ 1302 6792
+ 6788 6793
+ 1 6794
= 1 6768
= 6768 1
+ 6789 260
+ 5 6798
+ 1302 6799
+ 6788 6800
+ 1 6801
+ 6802 112
* 5 1591
* 17 1591
+ 6805 2332
+ 17 6806
+ 894 6807
+ 6804 6808
+ 5 6809
+ 6810 127
= 6811 1
+ 6801 112
+ 1 6813
+ 6809 127
+ 5 6815
= 6816 8
= 6815 1
+ 6800 112
+ 6788 6819
+ 6808 127
+ 6804 6821
+ 6804 1
= 6822 6823
= 6821 1
+ 6799 112
+ 1302 6826
+ 6807 127
+ 894 6828
= 6829 1545
= 6828 1
+ 6798 112
+ 5 6832
+ 6806 127
+ 17 6834
= 6835 25
+ 6806 1
+ 2332 1
+ 6805 6838
= 6837 6839
* 112 1601
+ 6841 5
+ 6842 1
+ 6841 8
= 6843 6844
all 6845
spec 23 6789 1104
spec 6846 260 6847
spec 6840 112 6848
refl 6833
law 6850
subst 6836 6832 6791 6849 6851
+ 6807 1
+ 17 6837
= 6853 6854
+ 112 8
= 159 6856
all 6857
spec 23 5 1104
spec 6858 6798 6859
spec 6855 112 6860
subst 6831 6833 6792 6852 6861
refl 6827
law 6863
subst 6830 6826 6792 6862 6864
+ 6808 1
+ 894 6853
= 6866 6867
+ 1554 5
+ 6869 1
+ 1554 8
= 6870 6871
all 6872
spec 23 1302 1104
spec 6873 6799 6874
spec 6868 112 6875
subst 6825 6827 6793 6865 6876
refl 6820
law 6878
subst 6824 6819 6793 6877 6879
+ 6809 1
+ 6804 6866
= 6881 6882
* 17 1601
+ 6884 5
+ 6885 1
+ 6884 8
= 6886 6887
all 6888
spec 23 6788 1104
spec 6889 6800 6890
spec 6883 112 6891
subst 6818 6820 6794 6880 6892
refl 6814
law 6894
subst 6817 6813 6794 6893 6895
+ 6810 1
+ 5 6881
= 6897 6898
spec 23 1 1104
spec 22 6801 6900
spec 6899 112 6901
subst 6812 6814 6795 6896 6902
= 6768 5712
= 6767 1
+ 1613 259
+ 51 6906
* 13 6907
+ 5 17
+ 1591 569
+ 51 6910
* 6909 6911
= 6912 1
+ 6788 1302
+ 1 6914
+ 6915 6799
+ 6804 894
+ 5 6917
+ 6918 6807
= 6919 1
+ 6914 6799
+ 1 6921
+ 6917 6807
+ 5 6923
= 6924 8
+ 6917 1
+ 6804 1545
= 6926 6927
spec 6889 1302 6890
spec 6928 6799 6929
refl 6922
law 6931
subst 6925 6921 6801 6930 6932
+ 6918 1
+ 5 6926
= 6934 6935
spec 22 6914 6900
spec 6936 6799 6937
subst 6920 6922 6802 6933 6938
* 1 6907
* 5 6907
+ 6940 6941
* 5 6911
* 17 6911
+ 6943 6944
= 6945 1
+ 6915 6941
+ 6918 6944
= 6948 6934
= 6944 1
* 5 51
* 5 6906
+ 6951 6952
* 17 51
* 17 6910
+ 6954 6955
= 6956 1
+ 5 6952
+ 17 6955
= 6959 25
* 17 1592
+ 6805 70
= 6961 6962
* 112 8
+ 148 313
= 6964 6965
all 6966
spec 74 5 1104
spec 6967 1613 6968
spec 6963 259 6969
refl 6958
law 6971
subst 6960 6952 6798 6970 6972
+ 1 6955
= 6956 6974
spec 53 5 1104
refl 6953
law 6977
subst 6975 6951 5 6976 6978
subst 6957 6958 6799 6973 6979
* 17 216
+ 6954 70
= 6981 6982
spec 6967 51 6968
spec 6983 6906 6984
subst 6950 6953 6799 6980 6985
refl 6947
law 6987
subst 6949 6941 6799 6986 6988
+ 1 6944
= 6945 6990
= 6943 1
* 1 6906
+ 52 6993
* 5 6910
+ 6951 6995
= 6996 1
+ 1 6993
+ 5 6995
= 6999 8
* 5 1592
+ 6804 59
= 7001 7002
spec 74 1 1104
spec 73 1613 7004
spec 7003 259 7005
refl 6998
law 7007
subst 7000 6993 6914 7006 7008
+ 1 6995
= 6996 7010
spec 53 1 1104
refl 6994
law 7013
subst 7011 52 1 7012 7014
subst 6997 6998 6915 7009 7015
* 5 216
+ 6951 59
= 7017 7018
spec 73 51 7004
spec 7019 6906 7020
subst 6992 6994 6915 7016 7021
refl 6942
law 7023
subst 6991 6940 6915 7022 7024
subst 6946 6947 6916 6989 7025
* 6909 1
+ 59 70
= 7027 7028
spec 80 1 1104
spec 79 5 7030
spec 7029 6907 7031
subst 6913 6942 6916 7026 7032
subst 6913 6916 6802 6939 7033
* 13 4947
* 6909 4982
= 7036 7027
= 4982 1
+ 6906 51
+ 6910 51
= 7040 1
+ 51 259
+ 1613 7042
+ 1591 216
+ 51 1592
= 7044 7045
+ 1601 8
+ 5 1606
= 7047 7048
all 7049
spec 34 1613 1104
spec 7050 51 7051
spec 7046 259 7052
+ 259 51
+ 1613 7054
+ 569 51
+ 1591 7056
= 7057 1592
+ 1 569
= 1616 7059
spec 15 259 1104
spec 7060 51 7061
refl 7055
law 7063
subst 7058 7054 7042 7062 7064
+ 6910 1
+ 1591 1616
= 7066 7067
+ 1601 5
+ 7069 1
= 7070 7047
all 7071
spec 23 1613 1104
spec 7072 259 7073
spec 7068 51 7074
subst 7041 7055 7043 7065 7075
subst 7041 7043 6907 7053 7076
s 6906
= 1 7040
+ 6906 0
s 7080
+ 6910 0
s 7082
= 7083 193
add0 6906
law 7085
refl 7081
law 7087
subst 7084 7080 6906 7086 7088
addS 6906 0
law 7090
subst 7041 7081 7078 7089 7091
refl 7039
law 7093
subst 7079 7039 7078 7092 7094
= 4982 193
= 4981 1
+ 51 127
* 7098 259
* 7042 569
= 7100 1
+ 259 1613
spec 7060 1613 7061
+ 6433 1613
* 51 569
+ 7105 1591
+ 1 1591
= 7106 7107
spec 56 259 1104
refl 7104
law 7110
subst 7108 6433 259 7109 7111
* 7042 1
* 259 1
+ 55 7114
= 7113 7115
+ 51 5
* 7117 1
+ 55 59
= 7118 7119
all 7120
spec 80 51 1104
spec 7121 127 7122
spec 7116 259 7123
subst 7101 7104 7102 7112 7124
subst 7101 7102 6906 7103 7125
= 4981 1818
= 620 1
+ 127 51
= 4371 5716
spec 15 127 1104
spec 7130 51 7131
= 1 7054
= 7054 1
+ 127 0
s 7135
+ 259 0
s 7137
= 7138 193
add0 127
law 7140
refl 7136
law 7142
subst 7139 7135 127 7141 7143
addS 127 0
law 7145
subst 7134 7136 618 7144 7146
refl 7129
law 7148
subst 7133 7129 618 7147 7149
subst 7128 7129 7098 7132 7150
refl 4946
law 7152
subst 7127 618 7098 7151 7153
subst 7097 7099 6906 7126 7154
refl 4947
law 7156
subst 7096 4946 6906 7155 7157
subst 7038 7078 7039 7095 7158
subst 7038 7039 6907 7077 7159
refl 7035
law 7161
subst 7037 4947 6907 7160 7162
= 6767 4987
spec 6277 1 6278
refl 6763
law 7166
subst 7164 8 13 7165 7167
subst 6905 7035 6908 7163 7168
subst 6905 6908 6802 7034 7169
refl 6764
law 7171
subst 6904 6763 6802 7170 7172
subst 6797 6803 6795 6903 7173
subst 6796 6764 6795 7174 7172
+ 6792 6915
+ 2332 127
+ 6805 7177
+ 17 7178
+ 7179 6918
= 7180 1
+ 1302 6791
+ 6788 7182
+ 1 7183
+ 5 7184
+ 894 7178
+ 6804 7186
+ 5 7187
+ 17 7188
= 7189 1
+ 5 7183
+ 1 7191
+ 17 7187
+ 5 7193
= 7194 8
= 7193 1
+ 5 7182
+ 6788 7197
+ 17 7186
+ 6804 7199
= 7200 6823
+ 17 1545
+ 894 25
= 7202 7203
+ 5 113
= 6856 7205
all 7206
spec 34 5 1104
spec 7207 1302 7208
spec 7204 6791 7209
refl 7198
law 7211
subst 7201 7197 6793 7210 7212
+ 17 6823
+ 6804 25
= 7214 7215
spec 7207 6788 7208
spec 7216 7182 7217
subst 7196 7198 6794 7213 7218
refl 7192
law 7220
subst 7195 7191 6794 7219 7221
spec 7207 1 7208
spec 32 7183 7223
subst 7190 7192 6795 7222 7224
+ 6791 6915
+ 5 7226
+ 7178 6918
+ 17 7228
= 7229 25
= 7228 1
+ 1302 6790
+ 6788 7232
+ 1 7233
+ 6789 7234
+ 894 7177
+ 6804 7236
+ 5 7237
+ 6805 7238
= 7239 1
+ 6789 7233
+ 1 7241
+ 6805 7237
+ 5 7243
= 7244 8
= 7243 1
+ 6789 7232
+ 6788 7247
+ 6805 7236
+ 6804 7249
= 7250 6823
+ 6805 1545
+ 6805 1
+ 894 7253
= 7252 7254
+ 6841 1
+ 5 7256
= 6844 7257
all 7258
spec 34 6789 1104
spec 7259 1302 7260
spec 7255 6790 7261
refl 7248
law 7263
subst 7251 7247 7182 7262 7264
+ 6805 6823
+ 6804 7253
= 7266 7267
spec 7259 6788 7260
spec 7268 7232 7269
subst 7246 7248 7183 7265 7270
refl 7242
law 7272
subst 7245 7241 7183 7271 7273
+ 6805 8
+ 5 7253
= 7275 7276
spec 7259 1 7260
spec 7277 7233 7278
subst 7240 7242 7184 7274 7279
+ 6790 6915
+ 6789 7281
+ 7177 6918
+ 6805 7283
= 7284 7253
= 7283 1
+ 1302 112
+ 6788 7287
+ 1 7288
+ 260 7289
+ 894 127
+ 6804 7291
+ 5 7292
+ 2332 7293
= 7294 1
+ 260 7288
+ 1 7296
+ 2332 7292
+ 5 7298
= 7299 8
= 7298 1
+ 260 7287
+ 6788 7302
+ 2332 7291
+ 6804 7304
= 7305 6823
+ 2332 1545
+ 894 6838
= 7307 7308
+ 2016 8
+ 2016 1
+ 5 7311
= 7310 7312
all 7313
spec 34 260 1104
spec 7314 1302 7315
spec 7309 112 7316
refl 7303
law 7318
subst 7306 7302 7232 7317 7319
+ 2332 6823
+ 6804 6838
= 7321 7322
spec 7314 6788 7315
spec 7323 7287 7324
subst 7301 7303 7233 7320 7325
refl 7297
law 7327
subst 7300 7296 7233 7326 7328
+ 2332 8
+ 5 6838
= 7330 7331
spec 7314 1 7315
spec 7332 7288 7333
subst 7295 7297 7234 7329 7334
+ 112 6915
+ 260 7336
+ 127 6918
+ 2332 7338
= 7339 6838
= 7338 1
+ 112 6914
+ 1 7342
+ 127 6917
+ 5 7344
= 7345 8
= 7344 1
+ 112 1302
+ 6788 7348
+ 127 894
+ 6804 7350
= 7351 6823
= 128 5712
spec 15 112 1104
spec 7353 1302 7354
refl 7349
law 7356
subst 7352 7348 7287 7355 7357
+ 127 6823
+ 6804 128
= 7359 7360
+ 259 8
+ 5 4371
= 7362 7363
all 7364
spec 34 112 1104
spec 7365 6788 7366
spec 7361 1302 7367
subst 7347 7349 7288 7358 7368
refl 7343
law 7370
subst 7346 7342 7288 7369 7371
+ 127 8
+ 5 128
= 7373 7374
spec 7365 1 7366
spec 7375 6914 7376
subst 7341 7343 7289 7372 7377
refl 7337
law 7379
subst 7340 7336 7289 7378 7380
+ 7177 1
+ 2332 128
= 7382 7383
+ 2016 5
+ 7385 1
= 7386 7310
all 7387
spec 23 260 1104
spec 7388 112 7389
spec 7384 6915 7390
subst 7286 7337 7290 7381 7391
subst 7286 7290 7234 7335 7392
refl 7282
law 7394
subst 7285 7281 7234 7393 7395
+ 7178 1
+ 6805 7382
= 7397 7398
spec 6846 6790 6847
spec 7399 6915 7400
subst 7231 7282 7235 7396 7401
subst 7231 7235 7184 7280 7402
refl 7227
law 7404
subst 7230 7226 7184 7403 7405
+ 7179 1
+ 17 7397
= 7407 7408
spec 6858 6791 6859
spec 7409 6915 7410
subst 7181 7227 7185 7406 7411
subst 7181 7185 6795 7225 7412
+ 6792 5538
+ 7179 6780
= 7415 7407
= 6780 1
* 6907 1
* 6911 5
= 7419 1
* 6906 1
+ 55 7421
* 6910 5
+ 225 7423
= 7424 1
+ 1 7421
+ 5 7423
= 7427 8
= 7423 1
* 1613 1
+ 7430 7114
* 1591 5
+ 7432 1630
= 7433 1
+ 6788 7114
+ 6804 1630
= 7436 6823
spec 1819 1 1820
refl 7435
law 7439
subst 7437 7114 1302 7438 7440
+ 1 1630
= 7433 7442
= 7432 1
* 127 1302
* 259 894
= 7446 1
* 2189 259
* 260 1
* 5 7114
= 7449 7450
spec 86 1 1104
spec 85 127 7452
spec 7451 259 7453
* 127 1
* 7455 259
* 259 5
* 7457 569
= 7458 1818
= 7114 1302
spec 66 127 1104
spec 7460 1 7461
refl 7456
law 7463
subst 7459 7455 2189 7462 7464
= 1 7458
* 7457 1
* 259 59
= 7467 7468
* 1630 1
* 569 59
= 7470 7471
all 7472
spec 86 127 1104
spec 7473 1 7474
spec 7469 259 7475
subst 7466 7456 7445 7476 7464
subst 7447 7456 7448 7465 7477
subst 7447 7448 6788 7454 7478
* 127 7114
* 259 1630
= 7481 7114
refl 7480
law 7483
subst 7482 7114 1302 7438 7484
* 1591 1
* 259 1817
= 7486 7487
spec 7473 259 7474
spec 7488 1 7489
subst 7444 7480 7445 7485 7490
subst 7444 7445 6788 7479 7491
refl 7431
law 7493
subst 7443 7430 6788 7492 7494
subst 7434 7435 6914 7441 7495
* 6910 1
+ 7486 1817
= 7497 7498
* 7069 1
* 1601 1
+ 7501 59
= 7500 7502
all 7503
spec 80 1613 1104
spec 7504 259 7505
spec 7499 1 7506
subst 7429 7431 6914 7496 7507
refl 7426
law 7509
subst 7428 7421 6914 7508 7510
+ 1 7423
= 7424 7512
spec 56 1 1104
refl 7422
law 7515
subst 7513 55 1 7514 7516
subst 7425 7426 6915 7511 7517
* 6911 1
+ 55 7497
= 7519 7520
spec 7121 6906 7122
spec 7521 1 7522
subst 7420 7422 6915 7518 7523
= 6780 64
subst 7525 4947 6907 7160 6783
subst 7417 7418 6915 7524 7526
refl 7414
law 7528
subst 7416 5538 6915 7527 7529
+ 1 6780
= 6786 7531
= 6777 1
= 6777 5712
= 6776 1
= 6776 70
refl 6770
law 7537
subst 7536 4947 6907 7160 7538
subst 7535 6941 6799 6986 7539
refl 6771
law 7541
subst 7534 6770 6799 7540 7542
subst 7533 6826 6792 6862 7543
+ 6771 5538
refl 7545
law 7546
subst 7532 6771 6792 7544 7547
subst 6787 7414 7176 7530 7548
subst 6787 7176 6795 7413 7549
subst 6787 6795 6764 7175 7550
subst 6779 5538 17 6785 7551
subst 6769 6771 569 6775 7552
mp 6765 6766 7553
intro 7554
mp 6762 1104 7555
intro 7556
gen 7557
mp 6756 1104 7558
intro 7559
dne 7560
mp 6753 1104 7561
intro 7562
gen 7563
mp 522 6748 7564
intro 7565
dne 7566
mp 536 6742 7567
intro 7568
intro 7569
intro 7570
gen 7571
gen 7572
gen 7573
gen 7574
gen 7575
mp 546 6735 7576
intro 7577
* 127 112
+ 7579 17
* 723 7580
+ 112 7581
= 7582 1
* 1 1093
* 17 112
* 1 7585
* 112 112
* 17 7587
* 1 7588
+ 17 7585
+ 5 7590
+ 7589 7591
+ 7586 7592
+ 7584 7593
+ 64 7594
* 5 7580
+ 7596 112
* 7597 618
+ 7598 17
= 1 7599
= 7599 1
+ 7589 7590
+ 7586 7602
+ 7584 7603
+ 64 7604
+ 7605 5
* 5 17
* 5 3282
* 112 127
* 5 7609
* 127 127
* 112 7611
* 5 7612
+ 112 7609
+ 7613 7614
+ 7610 7615
+ 7608 7616
+ 7607 7617
+ 7618 17
= 7619 1
+ 7604 5
+ 64 7621
+ 7617 17
+ 7607 7623
+ 7607 1
= 7624 7625
= 7623 1
+ 7603 5
+ 7584 7628
+ 7616 17
+ 7608 7630
+ 7608 1
= 7631 7632
= 7630 1
+ 7602 5
+ 7586 7635
+ 7615 17
+ 7610 7637
+ 7610 1
= 7638 7639
= 7637 1
+ 7590 5
+ 7589 7642
+ 7614 17
+ 7613 7644
+ 7613 1
= 7645 7646
= 7644 1
+ 5 7585
+ 17 7649
+ 112 25
+ 17 113
= 7651 7652
all 7375
spec 34 17 1104
spec 7654 5 7655
spec 7653 7585 7656
+ 7585 5
+ 17 7658
+ 7609 17
+ 112 7660
= 7661 113
+ 7609 1
+ 1 7609
= 7663 7664
spec 15 7585 1104
spec 7665 5 7666
refl 7659
law 7668
subst 7662 7658 7649 7667 7669
+ 7614 1
+ 112 7663
= 7671 7672
+ 4446 1
= 7674 7373
all 7675
spec 23 17 1104
spec 7676 7585 7677
spec 7673 5 7678
subst 7648 7659 7650 7670 7679
subst 7648 7650 7591 7657 7680
refl 7643
law 7682
subst 7647 7642 7591 7681 7683
+ 7615 1
+ 7613 7671
= 7685 7686
* 259 259
* 127 7688
* 17 7689
+ 7690 5
+ 7691 1
+ 7690 8
= 7692 7693
all 7694
spec 23 7589 1104
spec 7695 7590 7696
spec 7687 5 7697
subst 7641 7643 7592 7684 7698
refl 7636
law 7700
subst 7640 7635 7592 7699 7701
+ 7616 1
+ 7610 7685
= 7703 7704
* 17 1613
+ 7706 5
+ 7707 1
+ 7706 8
= 7708 7709
all 7710
spec 23 7586 1104
spec 7711 7602 7712
spec 7705 5 7713
subst 7634 7636 7593 7702 7714
refl 7629
law 7716
subst 7633 7628 7593 7715 7717
+ 7617 1
+ 7608 7703
= 7719 7720
* 17 854
+ 7722 5
+ 7723 1
+ 7722 8
= 7724 7725
all 7726
spec 23 7584 1104
spec 7727 7603 7728
spec 7721 5 7729
subst 7627 7629 7594 7718 7730
refl 7622
law 7732
subst 7626 7621 7594 7731 7733
+ 7618 1
+ 7607 7719
= 7735 7736
+ 7658 1
+ 7585 8
= 7738 7739
all 7740
spec 23 64 1104
spec 7741 7604 7742
spec 7737 5 7743
subst 7620 7622 7595 7734 7744
= 7599 42
= 7598 1
+ 7586 17
+ 64 7748
+ 51 112
* 7749 7750
+ 7610 112
+ 7607 7752
* 7753 7098
= 7754 1
+ 64 7584
+ 7756 7603
+ 7607 7608
+ 7758 1
+ 7607 7632
= 7759 7760
spec 7741 7584 7742
spec 7761 7603 7762
* 64 7750
* 7748 7750
+ 7764 7765
* 7607 7098
* 7752 7098
+ 7767 7768
= 7769 1
+ 7756 7765
+ 7758 7768
= 7772 7759
= 7768 1
+ 7586 7589
+ 7775 7590
+ 7610 7613
+ 7777 1
+ 7610 7646
= 7778 7779
spec 7711 7589 7712
spec 7780 7590 7781
* 7586 7750
* 17 7750
+ 7783 7784
* 7610 7098
* 112 7098
+ 7786 7787
= 7788 1
+ 7775 7784
+ 7777 7787
= 7791 7778
= 7787 1
+ 6954 7585
* 112 51
+ 7795 7609
= 7796 7664
spec 53 17 1104
refl 7794
law 7799
subst 7797 6954 17 7798 7800
* 112 216
+ 7795 313
= 7802 7803
* 127 8
* 127 5
+ 7806 7455
= 7805 7807
all 7808
spec 74 17 1104
spec 7809 51 7810
spec 7804 112 7811
subst 7793 7794 7590 7801 7812
refl 7790
law 7814
subst 7792 7784 7590 7813 7815
+ 1 7787
= 7788 7817
= 7786 1
* 7586 51
* 7586 112
+ 7820 7821
* 7610 51
* 7610 127
+ 7823 7824
= 7825 1
+ 7586 7821
+ 7610 7824
= 7828 7639
= 7824 1
* 7585 112
* 1 7831
* 7609 127
* 5 7833
= 7834 59
* 7609 1
* 112 7455
= 7836 7837
* 7806 1
* 127 59
= 7839 7840
all 7841
spec 86 17 1104
spec 7842 112 7843
spec 7838 112 7844
refl 7832
law 7846
subst 7835 7831 7588 7845 7847
* 7610 1
* 5 7836
= 7849 7850
spec 85 7585 7452
spec 7851 112 7852
subst 7830 7832 7589 7848 7853
refl 7827
law 7855
subst 7829 7821 7589 7854 7856
+ 1 7824
= 7825 7858
spec 53 7586 1104
refl 7822
law 7861
subst 7859 7820 7586 7860 7862
subst 7826 7827 7775 7857 7863
* 7610 216
+ 7823 7849
= 7865 7866
* 7706 8
* 7706 5
* 7706 1
+ 7869 7870
= 7868 7871
all 7872
spec 74 7586 1104
spec 7873 51 7874
spec 7867 112 7875
subst 7819 7822 7775 7864 7876
refl 7785
law 7878
subst 7818 7783 7775 7877 7879
subst 7789 7790 7776 7816 7880
* 7752 1
+ 7849 313
= 7882 7883
* 7707 1
+ 7870 59
= 7885 7886
all 7887
spec 80 7586 1104
spec 7888 17 7889
spec 7884 7750 7890
subst 7774 7785 7776 7881 7891
subst 7774 7776 7603 7782 7892
refl 7771
law 7894
subst 7773 7765 7603 7893 7895
+ 1 7768
= 7769 7897
= 7767 1
* 64 51
* 64 112
+ 7900 7901
* 7607 51
* 7607 127
+ 7903 7904
= 7905 1
+ 64 7901
+ 7607 7904
= 7908 7625
* 7607 1
* 5 70
= 7910 7911
spec 85 5 7452
spec 7912 112 7913
refl 7907
law 7915
subst 7909 7901 7584 7914 7916
+ 1 7904
= 7905 7918
spec 53 64 1104
refl 7902
law 7921
subst 7919 7900 64 7920 7922
subst 7906 7907 7756 7917 7923
* 7607 216
+ 7903 7910
= 7925 7926
* 7585 8
* 7585 5
* 7585 1
+ 7929 7930
= 7928 7931
all 7932
spec 74 64 1104
spec 7933 51 7934
spec 7927 112 7935
subst 7899 7902 7756 7924 7936
refl 7766
law 7938
subst 7898 7764 7756 7937 7939
subst 7770 7771 7757 7896 7940
* 7753 1
+ 7910 7882
= 7942 7943
* 7658 1
+ 7930 59
= 7945 7946
all 7947
spec 80 64 1104
spec 7948 7748 7949
spec 7944 7750 7950
subst 7755 7766 7757 7941 7951
subst 7755 7757 7605 7763 7952
* 7749 358
* 7753 618
= 7955 7942
= 618 1
+ 112 51
spec 7353 51 7354
= 1 7129
= 7129 1
+ 112 0
s 7962
= 7136 193
add0 112
law 7965
refl 7963
law 7967
subst 7964 7962 112 7966 7968
addS 112 0
law 7970
subst 7961 7963 358 7969 7971
refl 7958
law 7973
subst 7960 7958 358 7972 7974
subst 7957 7958 7750 7959 7975
refl 7954
law 7977
subst 7956 358 7750 7976 7978
* 1 618
= 7598 7980
= 7597 1
+ 64 7586
+ 7983 17
+ 7607 7610
+ 7985 1
+ 7607 7639
= 7986 7987
spec 7741 7586 7742
spec 7988 17 7989
= 7597 4640
= 7596 1
* 1 7649
* 5 25
+ 7607 59
= 7994 7995
spec 73 5 7004
spec 7996 7585 7997
= 7596 59
= 7580 1
= 7580 42
= 7455 2189
spec 66 112 1104
spec 8002 17 8003
refl 502
law 8005
subst 8001 406 7585 8004 8006
subst 8000 7658 7649 7667 8007
refl 505
law 8009
subst 7999 502 7649 8008 8010
subst 7992 7993 7983 7998 8011
refl 506
law 8013
subst 7991 505 7983 8012 8014
subst 7982 7984 7749 7990 8015
refl 507
law 8017
subst 7981 506 7749 8016 8018
subst 7747 7954 7751 7979 8019
subst 7747 7751 7605 7953 8020
refl 508
law 8022
subst 7746 507 7605 8021 8023
subst 7601 7606 7595 7745 8024
subst 7600 508 7595 8025 8023
+ 7589 7649
+ 7586 8027
+ 7584 8028
+ 64 8029
+ 17 8030
+ 17 7609
+ 7613 8032
+ 7610 8033
+ 7608 8034
+ 7607 8035
+ 112 8036
= 8037 1
+ 17 8029
+ 64 8039
+ 112 8035
+ 7607 8041
= 8042 7625
= 8041 1
+ 17 8028
+ 7584 8045
+ 112 8034
+ 7608 8047
= 8048 7632
= 8047 1
+ 17 8027
+ 7586 8051
+ 112 8033
+ 7610 8053
= 8054 7639
= 8053 1
+ 7589 7650
+ 112 8032
+ 7613 8058
= 8059 7646
refl 8057
law 8061
subst 8060 7650 7591 7657 8062
+ 112 7646
+ 7613 113
= 8064 8065
spec 7654 7589 7655
spec 8066 7649 8067
subst 8056 8057 7592 8063 8068
refl 8052
law 8070
subst 8055 8051 7592 8069 8071
+ 112 7639
+ 7610 113
= 8073 8074
spec 7654 7586 7655
spec 8075 8027 8076
subst 8050 8052 7593 8072 8077
refl 8046
law 8079
subst 8049 8045 7593 8078 8080
+ 112 7632
+ 7608 113
= 8082 8083
spec 7654 7584 7655
spec 8084 8028 8085
subst 8044 8046 7594 8081 8086
refl 8040
law 8088
subst 8043 8039 7594 8087 8089
+ 112 7625
+ 7607 113
= 8091 8092
spec 7654 64 7655
spec 8093 8029 8094
subst 8038 8040 7595 8090 8095
= 7582 113
= 7581 1
+ 1 1015
+ 51 8099
* 8100 7649
* 5 127
+ 5 8102
+ 51 8103
* 8104 8032
= 8105 1
+ 7584 7775
+ 64 8107
+ 7649 8108
+ 7608 7777
+ 7607 8110
+ 8032 8111
= 8112 1
+ 7589 7585
+ 7586 8114
+ 7584 8115
+ 64 8116
+ 5 8117
+ 7613 7609
+ 7610 8119
+ 7608 8120
+ 7607 8121
+ 17 8122
= 8123 1
+ 5 8116
+ 64 8125
+ 17 8121
+ 7607 8127
= 8128 7625
= 8127 1
+ 5 8115
+ 7584 8131
+ 17 8120
+ 7608 8133
= 8134 7632
= 8133 1
+ 5 8114
+ 7586 8137
+ 17 8119
+ 7610 8139
= 8140 7639
+ 17 7646
+ 7613 25
= 8142 8143
spec 7207 7589 7208
spec 8144 7585 8145
refl 8138
law 8147
subst 8141 8137 8027 8146 8148
+ 17 7639
+ 7610 25
= 8150 8151
spec 7207 7586 7208
spec 8152 8114 8153
subst 8136 8138 8028 8149 8154
refl 8132
law 8156
subst 8135 8131 8028 8155 8157
+ 17 7632
+ 7608 25
= 8159 8160
spec 7207 7584 7208
spec 8161 8115 8162
subst 8130 8132 8029 8158 8163
refl 8126
law 8165
subst 8129 8125 8029 8164 8166
+ 17 7625
+ 7607 25
= 8168 8169
spec 7207 64 7208
spec 8170 8116 8171
subst 8124 8126 8030 8167 8172
+ 7585 8108
+ 5 8174
+ 7609 8111
+ 17 8176
= 8177 25
= 8176 1
+ 7585 8107
+ 64 8180
+ 7609 8110
+ 7607 8182
= 8183 7625
= 8182 1
+ 7585 7775
+ 7584 8186
+ 7609 7777
+ 7608 8188
= 8189 7632
= 8188 1
+ 7585 7589
+ 7586 8192
+ 7609 7613
+ 7610 8194
= 8195 7639
spec 7665 7589 7666
refl 8193
law 8198
subst 8196 8192 8114 8197 8199
+ 7609 7639
+ 7610 7663
= 8201 8202
+ 1613 8
+ 1613 1
+ 5 8205
= 8204 8206
all 8207
spec 34 7585 1104
spec 8208 7586 8209
spec 8203 7589 8210
subst 8191 8193 8115 8200 8211
refl 8187
law 8213
subst 8190 8186 8115 8212 8214
+ 7609 7632
+ 7608 7663
= 8216 8217
spec 8208 7584 8209
spec 8218 7775 8219
subst 8185 8187 8116 8215 8220
refl 8181
law 8222
subst 8184 8180 8116 8221 8223
+ 7609 7625
+ 7607 7663
= 8225 8226
spec 8208 64 8209
spec 8227 8107 8228
subst 8179 8181 8117 8224 8229
refl 8175
law 8231
subst 8178 8174 8117 8230 8232
+ 8032 1
+ 17 7663
= 8234 8235
spec 6858 7585 6859
spec 8236 8108 8237
subst 8113 8175 8118 8233 8238
subst 8113 8118 8030 8173 8239
* 51 7649
* 8099 7649
+ 8241 8242
* 51 8032
* 8103 8032
+ 8244 8245
= 8246 1
+ 7649 8242
+ 8032 8245
= 8249 8234
= 8245 1
+ 7584 7589
+ 7983 8252
+ 7608 7613
+ 7985 8254
= 8255 1
+ 7586 8252
+ 64 8257
+ 7610 8254
+ 7607 8259
= 8260 7625
+ 7610 7632
+ 7608 7639
= 8262 8263
+ 7706 1
+ 5 8265
= 7709 8266
all 8267
spec 34 7586 1104
spec 8268 7584 8269
spec 8264 7589 8270
refl 8258
law 8272
subst 8261 8257 8107 8271 8273
spec 7988 8252 7989
subst 8256 8258 8108 8274 8275
* 1015 7649
+ 7993 8277
* 5 8032
* 8102 8032
+ 8279 8280
= 8281 1
+ 7983 8277
+ 7985 8280
= 8284 7986
= 8280 1
* 1015 5
* 1015 7585
+ 8287 8288
* 8102 17
* 8102 7609
+ 8290 8291
= 8292 1
+ 7584 8288
+ 7608 8291
= 8295 7632
= 8291 1
* 112 7585
* 1 8298
* 127 7609
* 5 8300
= 8301 59
= 8300 1
* 406 112
* 7579 127
= 8305 2189
refl 8304
law 8307
subst 8306 406 7585 8004 8308
= 1 8305
* 7579 1
* 127 313
= 8311 8312
all 7469
spec 86 112 1104
spec 8314 17 8315
spec 8313 112 8316
subst 8310 8304 8298 8317 8308
subst 8303 8304 7831 8309 8318
subst 8303 7831 7588 7845 8319
refl 8299
law 8321
subst 8302 8298 7588 8320 8322
* 8102 1
* 5 7455
= 8324 8325
spec 85 112 7452
spec 8326 7585 8327
subst 8297 8299 7589 8323 8328
refl 8294
law 8330
subst 8296 8288 7589 8329 8331
+ 1 8291
= 8292 8333
= 8290 1
* 1 148
* 5 146
= 8337 59
spec 8002 5 8003
refl 8336
law 8340
subst 8338 148 1093 8339 8341
spec 8326 5 8327
subst 8335 8336 7584 8342 8343
refl 8289
law 8345
subst 8334 8287 7584 8344 8346
subst 8293 8294 8252 8332 8347
* 8102 25
+ 8290 8324
= 8349 8350
* 17 259
* 8352 8
* 8352 5
* 8352 1
+ 8354 8355
= 8353 8356
all 8357
spec 74 1015 1104
spec 8358 5 8359
spec 8351 7585 8360
subst 8286 8289 8252 8348 8361
refl 8283
law 8363
subst 8285 8277 8252 8362 8364
+ 1 8280
= 8281 8366
refl 8278
law 8368
subst 8367 7993 7983 7998 8369
subst 8282 8283 8253 8365 8370
* 8103 1
+ 59 8324
= 8372 8373
spec 79 1015 7030
spec 8374 7649 8375
subst 8251 8278 8253 8371 8376
subst 8251 8253 8108 8276 8377
refl 8248
law 8379
subst 8250 8242 8108 8378 8380
+ 1 8245
= 8246 8382
= 8244 1
* 51 7585
+ 225 8385
* 51 7609
+ 2599 8387
= 8388 1
+ 5 8385
+ 17 8387
= 8391 25
spec 56 7585 1104
refl 8390
law 8394
subst 8392 8385 7585 8393 8395
+ 1 8387
= 8388 8397
spec 56 5 1104
refl 8386
law 8400
subst 8398 225 5 8399 8401
subst 8389 8390 7649 8396 8402
* 51 25
+ 2599 55
= 8404 8405
* 51 8
+ 225 55
= 8407 8408
all 8409
spec 74 51 1104
spec 8410 5 8411
spec 8406 7585 8412
subst 8384 8386 7649 8403 8413
refl 8243
law 8415
subst 8383 8241 7649 8414 8416
subst 8247 8248 8109 8381 8417
* 8104 1
+ 55 8372
= 8419 8420
spec 7121 8099 7122
spec 8421 7649 8422
subst 8106 8243 8109 8418 8423
subst 8106 8109 8030 8240 8424
* 8100 502
* 8104 7580
= 8427 8419
refl 8426
law 8429
subst 8428 502 7649 8008 8430
* 1 7580
= 7581 8432
= 723 1
+ 8099 51
+ 8103 51
= 8436 1
+ 51 1015
+ 1 8438
+ 5 216
+ 51 8
= 8440 8441
spec 34 1 1104
spec 33 51 8443
spec 8442 1015 8444
+ 1015 51
+ 1 8446
+ 8102 51
+ 5 8448
= 8449 8
+ 8102 1
+ 1 8102
= 8451 8452
spec 15 1015 1104
spec 8453 51 8454
refl 8447
law 8456
subst 8450 8446 8438 8455 8457
+ 8103 1
+ 5 8451
= 8459 8460
spec 22 1015 6900
spec 8461 51 8462
subst 8437 8447 8439 8458 8463
subst 8437 8439 8100 8445 8464
s 8099
= 1 8436
+ 8099 0
s 8468
+ 8103 0
s 8470
= 8471 193
add0 8099
law 8473
refl 8469
law 8475
subst 8472 8468 8099 8474 8476
addS 8099 0
law 8478
subst 8437 8469 8466 8477 8479
refl 8435
law 8481
subst 8467 8435 8466 8480 8482
= 723 193
= 625 1
* 7750 1
* 7098 5
= 8487 1
+ 55 313
+ 225 7806
= 8490 1
+ 1 313
+ 5 7806
= 8493 8
spec 8002 1 8003
refl 8492
law 8496
subst 8494 313 1015 8495 8497
+ 1 7806
= 8490 8499
refl 8489
law 8501
subst 8500 55 1 7514 8502
subst 8491 8492 8099 8498 8503
* 7098 1
+ 55 7455
= 8505 8506
spec 7121 112 7122
spec 8507 1 8508
subst 8488 8489 8099 8504 8509
= 625 64
refl 363
law 8512
subst 8511 358 7750 7976 8513
subst 8485 8486 8099 8510 8514
refl 501
law 8516
subst 8484 363 8099 8515 8517
subst 8434 8466 8435 8483 8518
subst 8434 8435 8100 8465 8519
refl 503
law 8521
subst 8433 501 8100 8520 8522
subst 8098 8426 8101 8431 8523
subst 8098 8101 8030 8425 8524
refl 504
law 8526
subst 8097 503 8030 8525 8527
subst 7583 8031 7595 8096 8528
subst 7583 7595 508 8026 8529
gen 8530
gen 8531
gen 8532
gen 8533
mp 513 7578 8534
intro 8535
imp 480 6308
all 8537
imp 8538 89
all 8539
imp 8540 89
imp 204 8541
all 8542
spec 8542 1 1104
spec 92 1 1104
mp 92 8544 8545
intro 8546
imp 362 6308
all 8548
imp 8549 89
all 8550
imp 8551 89
imp 436 8552
imp 8542 8553
all 8554
= 7 0
imp 8556 89
all 8557
imp 8558 89
imp 8559 491
all 8560
imp 8561 89
all 8562
imp 8563 89
imp 97 8564
ind 8542
* 6 112
s 8567
* 8568 1
* 245 0
s 8570
= 8569 8571
imp 8572 89
all 8573
imp 8574 89
imp 8559 8575
all 8576
spec 8562 0 1104
spec 181 1 1104
imp 97 186
imp 243 8580
= 722 17
imp 8582 89
all 8583
imp 8584 89
imp 108 2711
imp 8585 8586
all 8587
spec 125 193 1104
spec 8588 0 8589
spec 8581 1 8590
mp 8559 8591 1104
spec 97 1 1104
mp 97 8592 8593
mp 180 8579 8594
intro 8595
dne 8596
intro 8597
gen 8598
mp 8577 8578 8599
intro 8600
intro 8601
mp 8565 8566 8602
spec 5497 5 5498
mp 102 8604 5500
mp 436 8605 1104
mp 204 1104 8606
= 7 618
imp 8608 89
all 8609
imp 8610 89
* 4982 17
s 8612
= 6318 8613
imp 8614 89
all 8615
imp 8616 89
imp 8611 8617
all 8618
imp 8619 89
all 8620
imp 8621 89
* 441 5
= 8623 6530
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
all 8628
= 113 112
imp 8630 89
all 8631
imp 8632 89
* 571 5
= 8634 6541
imp 8635 89
all 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
imp 6299 8641
imp 6469 8642
imp 4980 8643
imp 4973 8644
imp 1669 5030
imp 220 8646
all 8647
* 742 5
s 6566
= 8649 8650
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
all 8655
imp 8656 89
imp 436 8657
imp 5107 8658
imp 8648 8659
imp 5026 8660
all 8661
= 216 576
imp 8663 89
all 8664
imp 8665 89
= 59 747
imp 8667 89
all 8668
imp 8669 89
imp 421 8670
imp 220 8671
all 8672
* 775 5
* 4227 1
s 8675
= 8674 8676
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
all 8681
imp 8682 89
imp 436 8683
imp 432 8684
imp 8673 8685
imp 8666 8686
all 8687
all 8688
spec 457 112 1104
spec 8689 17 8690
spec 8662 17 8691
spec 8645 5 8692
mp 417 8693 1104
mp 428 8694 1104
spec 92 17 1104
mp 8633 8695 8696
mp 797 8697 1104
= 7 620
imp 8699 89
all 8700
imp 8701 89
* 6671 17
s 8703
= 6703 8704
imp 8705 89
all 8706
imp 8707 89
imp 8702 8708
all 8709
imp 8710 89
all 8711
imp 8712 89
= 7 846
imp 8714 89
all 8715
imp 8716 89
* 5247 1
* 5278 17
s 8719
= 8718 8720
imp 8721 89
all 8722
imp 8723 89
imp 8717 8724
all 8725
imp 8726 89
all 8727
imp 8728 89
* 127 8704
+ 8730 17
* 6671 8731
s 8732
= 6703 8733
imp 8734 89
all 8735
imp 8736 89
imp 8702 8737
all 8738
* 17 6530
+ 8740 1
spec 8727 8741 1104
* 775 1
= 8743 5
imp 8744 89
all 8745
imp 8746 89
s 6780
* 6367 8748
* 112 8748
+ 8750 5
* 4982 8751
s 8752
= 1 8733
* 6671 1
s 8755
* 127 8756
+ 8757 1
* 6671 8758
s 8759
* 6673 8756
= 8760 8761
* 5278 1
s 8763
* 5 8764
+ 8765 1
* 5278 8766
s 8767
* 5278 5
s 8769
* 8770 8764
= 8768 8771
all 8772
spec 468 4982 1104
spec 8773 112 8774
spec 8762 5 8775
refl 8753
law 8777
subst 8754 8753 8749 8776 8778
imp 1801 89
* 6673 8704
= 6703 8781
imp 8782 89
all 8783
imp 8784 89
* 5278 259
s 8786
= 8743 8787
imp 8788 89
all 8789
imp 8790 89
* 8787 5
= 8743 8792
imp 8793 89
all 8794
imp 8795 89
imp 8791 8796
= 6623 17
imp 8798 89
all 8799
imp 8800 89
= 6623 69
imp 8802 89
all 8803
imp 8804 89
imp 8801 8805
all 8806
* 193 569
s 8808
spec 324 8809 1104
spec 8807 6367 8810
spec 8797 8748 8811
= 7 259
imp 8813 89
all 8814
imp 8815 89
= 8718 8787
imp 8817 89
all 8818
imp 8819 89
imp 6700 8820
spec 8821 1 1104
spec 209 127 6251
spec 327 1 1104
spec 326 127 8824
mp 8702 8825 1104
mp 1141 8823 8826
mp 8780 8827 1104
mp 8816 8822 8828
mp 6707 8812 8829
mp 8785 1104 8830
intro 8831
* 5278 112
s 8833
* 8787 8834
= 8718 8835
imp 8836 89
all 8837
imp 8838 89
subst 2159 1 127 1104 2179
* 846 747
s 8841
* 8842 1
= 8843 5
imp 8844 89
all 8845
imp 8846 89
* 8748 6367
= 1 8781
* 6673 1
* 1 6673
= 8850 8851
spec 66 6367 1104
spec 8852 8748 8853
refl 8749
law 8855
subst 8849 8749 8848 8854 8856
* 4197 1
= 8858 8704
imp 8859 89
all 8860
imp 8861 89
= 8843 8834
imp 8863 89
all 8864
imp 8865 89
* 8834 5
= 8843 8867
imp 8868 89
all 8869
imp 8870 89
imp 8866 8871
* 1057 780
s 8873
* 8874 1
= 8875 17
imp 8876 89
all 8877
imp 8878 89
= 8875 69
imp 8880 89
all 8881
imp 8882 89
imp 8879 8883
all 8884
spec 324 4168 1104
spec 8885 8748 8886
spec 8872 6367 8887
* 4168 17
= 8889 8748
spec 8860 17 1104
mp 8890 8891 1104
intro 8892
mp 8862 8888 8893
subst 8847 8848 8749 8857 8894
subst 8839 127 1 8840 8895
mp 8785 1104 8896
intro 8897
mp 8780 8832 8898
intro 8899
dne 8900
subst 8747 8749 8753 8779 8901
intro 8902
gen 8903
mp 8739 8742 8904
intro 8905
mp 8729 1104 8906
intro 8907
gen 8908
mp 8626 1104 8909
intro 8910
dne 8911
mp 8713 1104 8912
intro 8913
gen 8914
mp 8629 8698 8915
intro 8916
dne 8917
mp 8622 1104 8918
intro 8919
gen 8920
mp 8540 8607 8921
intro 8922
dne 8923
intro 8924
intro 8925
gen 8926
mp 8555 8603 8927
mp 8543 8547 8928
intro 8929
intro 8930
gen 8931
gen 8932
mp 500 8536 8933
intro 8934
s 148
* 17 8936
+ 8937 5
* 112 8938
s 8939
= 8940 1
* 17 17
* 5 8942
* 1 8943
+ 3126 7607
+ 8944 8945
+ 51 8946
s 406
* 8948 8936
= 1 8949
= 8949 1
+ 51 7607
+ 51 3126
* 8952 8953
+ 51 7585
+ 51 1093
* 8955 8956
= 8957 1
+ 8944 7607
+ 8953 8959
* 5 7588
+ 8961 7585
+ 8956 8962
= 8963 1
+ 3126 8959
+ 51 8965
+ 1093 8962
+ 51 8967
= 8968 216
+ 8961 1
+ 1093 8970
+ 1093 1
+ 8961 8972
= 8971 8973
+ 3282 8
+ 3282 1
+ 5 8976
= 8975 8977
all 8978
spec 34 3126 1104
spec 8979 8944 8980
spec 8974 7607 8981
refl 8966
law 8983
subst 8969 8965 8946 8982 8984
+ 8956 1
+ 51 8972
= 8986 8987
+ 7117 1
= 8989 8441
all 8990
spec 23 51 1104
spec 8991 3126 8992
spec 8988 8959 8993
subst 8964 8966 8947 8985 8994
* 51 8953
* 7607 8953
+ 8996 8997
* 51 8956
* 7585 8956
+ 8999 9000
= 9001 1
+ 8953 8997
+ 8956 9000
= 9004 8986
= 9000 1
+ 7607 8944
+ 7585 1
+ 1 7585
= 9008 9009
spec 15 7607 1104
spec 9010 8944 9011
* 7607 3126
+ 7903 9013
* 7585 51
* 7585 1093
+ 9015 9016
= 9017 1
+ 7607 9013
+ 7585 9016
= 9020 9008
= 9016 1
* 1 8942
* 5 9023
* 5 7587
* 17 9025
= 9026 1
* 64 8942
spec 7912 8942 7913
* 59 8942
* 69 7587
* 1 7587
= 9031 9032
= 70 3126
spec 66 5 1104
spec 9034 1 9035
refl 9030
law 9037
subst 9033 59 64 9036 9038
= 1 9031
* 148 1
* 112 59
= 9041 9042
all 9043
spec 86 5 1104
spec 9044 1 9045
spec 84 8942 9046
subst 9040 9030 9024 9047 9038
subst 9027 9030 9028 9039 9048
subst 9027 9028 8944 9029 9049
* 17 3126
* 5 9051
* 112 1093
* 17 9053
= 9054 70
= 9053 1
* 3126 17
* 1093 1
* 5 313
= 9058 9059
spec 85 17 7452
spec 9060 17 9061
* 70 17
* 148 112
= 9064 1015
= 313 1015
spec 66 17 1104
spec 9066 1 9067
refl 9063
law 9069
subst 9065 70 3126 9068 9070
= 1 9064
spec 7842 1 7843
spec 9043 17 9073
subst 9072 9063 9051 9074 9070
subst 9056 9063 9057 9071 9075
subst 9056 9057 9023 9062 9076
refl 9052
law 9078
subst 9055 9051 9023 9077 9079
* 17 313
= 7930 9081
spec 9044 17 9045
spec 9082 3126 9083
subst 9022 9052 9024 9080 9084
subst 9022 9024 8944 9050 9085
refl 9019
law 9087
subst 9021 9013 8944 9086 9088
+ 1 9016
= 9017 9090
spec 53 7607 1104
refl 9014
law 9093
subst 9091 7903 7607 9092 9094
subst 9018 9019 9007 9089 9095
* 7585 216
+ 9015 7930
= 9097 9098
* 7609 8
* 7609 5
+ 9101 7836
= 9100 9102
all 9103
spec 74 7607 1104
spec 9104 51 9105
spec 9099 3126 9106
subst 9006 9014 9007 9096 9107
subst 9006 9007 8959 9012 9108
refl 9003
law 9110
subst 9005 8997 8959 9109 9111
+ 1 9000
= 9001 9113
= 8999 1
* 51 51
* 51 3126
+ 9116 9117
* 51 1093
+ 9116 9119
= 9120 1
+ 51 9117
+ 51 9119
= 9123 216
spec 56 3126 1104
refl 9122
law 9126
subst 9124 9117 3126 9125 9127
+ 1 9119
= 9120 9129
spec 56 51 1104
refl 9118
law 9132
subst 9130 9116 51 9131 9133
subst 9121 9122 8953 9128 9134
* 51 216
+ 9116 55
= 9136 9137
spec 8410 51 8411
spec 9138 3126 9139
subst 9115 9118 8953 9135 9140
refl 8998
law 9142
subst 9114 8996 8953 9141 9143
subst 9002 9003 8960 9112 9144
* 8955 1
+ 55 7930
= 9146 9147
spec 7121 7607 7122
spec 9148 8953 9149
subst 8958 8998 8960 9145 9150
subst 8958 8960 8947 8995 9151
* 8952 459
* 8955 8936
= 9154 9146
= 8936 1
+ 3126 51
+ 1 1093
= 8972 9158
spec 15 3126 1104
spec 9159 51 9160
s 3126
+ 1093 51
= 1 9163
= 9163 1
+ 3126 0
s 9166
+ 1093 0
s 9168
= 9169 193
add0 3126
law 9171
refl 9167
law 9173
subst 9170 9166 3126 9172 9174
addS 3126 0
law 9176
subst 9165 9167 9162 9175 9177
refl 9157
law 9179
subst 9164 9157 9162 9178 9180
= 8936 193
refl 459
law 9183
subst 9182 70 3126 9068 9184
subst 9156 9162 9157 9181 9185
subst 9156 9157 8953 9161 9186
refl 9153
law 9188
subst 9155 459 8953 9187 9189
* 1 8936
= 8949 9191
= 8948 1
+ 7607 51
spec 9010 51 9011
s 7607
+ 7585 51
= 1 9197
= 9197 1
+ 7607 0
s 9200
+ 7585 0
s 9202
= 9203 193
add0 7607
law 9205
refl 9201
law 9207
subst 9204 9200 7607 9206 9208
addS 7607 0
law 9210
subst 9199 9201 9196 9209 9211
refl 9194
law 9213
subst 9198 9194 9196 9212 9214
= 8948 193
spec 9066 5 9067
refl 464
law 9218
subst 9216 69 7607 9217 9219
subst 9193 9196 9194 9215 9220
subst 9193 9194 8952 9195 9221
refl 465
law 9223
subst 9192 464 8952 9222 9224
subst 8951 9153 8954 9190 9225
subst 8951 8954 8947 9152 9226
subst 8950 465 8947 9227 9224
+ 8946 51
+ 1093 7585
+ 8961 9230
+ 9231 51
= 9232 1
+ 51 8945
+ 8944 9234
+ 8961 216
+ 51 8970
= 9236 9237
* 17 7612
+ 9239 8
+ 9239 1
+ 5 9241
= 9240 9242
all 9243
spec 34 8944 1104
spec 9244 51 9245
spec 9238 8945 9246
+ 8945 51
+ 8944 9248
+ 9230 51
+ 8961 9250
= 9251 8970
= 9250 1
+ 3126 8952
+ 1093 216
= 9255 8987
spec 8979 51 8980
spec 9256 7607 9257
+ 3126 9194
+ 1093 9197
= 9260 8972
refl 9259
law 9262
subst 9261 9194 8952 9195 9263
+ 9230 1
+ 1093 9008
= 9265 9266
+ 3282 5
+ 9268 1
= 9269 8975
all 9270
spec 23 3126 1104
spec 9271 7607 9272
spec 9267 51 9273
subst 9253 9259 9254 9264 9274
subst 9253 9254 9234 9258 9275
refl 9249
law 9277
subst 9252 9248 9234 9276 9278
+ 9231 1
+ 8961 9265
= 9280 9281
+ 9239 5
+ 9283 1
= 9284 9240
all 9285
spec 23 8944 1104
spec 9286 8945 9287
spec 9282 51 9288
subst 9233 9249 9235 9279 9289
subst 9233 9235 8947 9247 9290
s 8946
= 1 9232
+ 8946 0
s 9294
+ 9231 0
s 9296
= 9297 193
add0 8946
law 9299
refl 9295
law 9301
subst 9298 9294 8946 9300 9302
addS 8946 0
law 9304
subst 9233 9295 9292 9303 9305
refl 9229
law 9307
subst 9293 9229 9292 9306 9308
= 8940 193
= 8939 1
* 1 7607
+ 9312 5
+ 1 9313
* 17 9314
* 5 7585
+ 9316 17
+ 5 9317
* 112 9318
= 9319 1
* 17 9313
+ 70 9321
* 112 9317
+ 148 9323
= 9324 1
+ 3126 9321
+ 1093 9323
= 9327 8972
= 9323 1
* 17 9312
+ 9330 69
* 112 9316
+ 9332 406
= 9333 1
+ 8944 69
+ 8961 406
= 9336 8970
refl 9335
law 9338
subst 9337 69 7607 9217 9339
+ 1 406
= 9333 9341
= 9332 1
* 17 7607
* 1 9344
* 5 8298
= 9346 59
= 8298 1
* 7607 17
spec 9082 17 9083
* 69 17
= 8304 1015
refl 9351
law 9353
subst 9352 69 7607 9217 9354
= 1 8304
* 406 1
* 112 70
= 9357 9358
spec 7842 5 7843
spec 9359 17 9360
subst 9356 9351 9344 9361 9354
subst 9348 9351 9349 9355 9362
subst 9348 9349 8943 9350 9363
refl 9345
law 9365
subst 9347 9344 8943 9364 9366
* 3126 7607
spec 9060 7607 9061
* 70 7607
* 148 7585
= 9371 7586
refl 9370
law 9373
subst 9372 70 3126 9068 9374
= 1 9371
spec 9043 7607 9073
subst 9376 9370 9330 9377 9374
subst 9343 9370 9368 9375 9378
subst 9343 9368 9345 9369 9379
subst 9343 9345 8944 9367 9380
refl 9331
law 9382
subst 9342 9330 8944 9381 9383
subst 9334 9335 8959 9340 9384
+ 9316 1
* 112 9386
+ 9332 313
= 9387 9388
spec 7809 9312 7810
spec 9389 5 9390
subst 9329 9331 8959 9385 9391
refl 9326
law 9393
subst 9328 9321 8959 9392 9394
+ 1 9323
= 9324 9396
refl 9322
law 9398
subst 9397 70 3126 9068 9399
subst 9325 9326 8965 9395 9400
spec 7809 1 7810
spec 6966 9313 9402
subst 9320 9322 8965 9401 9403
subst 9320 8965 8946 8982 9404
= 8939 313
= 8938 1
+ 9313 1
+ 9317 5
= 9409 1
+ 9312 13
+ 9316 8
+ 5 9386
= 9412 9413
* 17 7609
+ 9415 8
+ 9415 1
+ 5 9417
= 9416 9418
all 9419
spec 34 9312 1104
spec 9420 1 9421
spec 9414 5 9422
+ 9312 8
+ 9316 18
= 9425 9386
refl 9424
law 9427
subst 9426 8 13 7165 9428
+ 9317 1
+ 9316 25
= 9430 9431
+ 9415 5
+ 9433 1
= 9434 9416
all 9435
spec 23 9312 1104
spec 9436 5 9437
spec 9432 1 9438
subst 9410 9424 9411 9429 9439
subst 9410 9411 9314 9423 9440
= 8938 13
= 8937 1
* 5 8953
* 17 8956
= 9445 1
+ 5 9312
spec 6277 9312 6278
* 5 3126
+ 6951 9449
* 17 1093
+ 6954 9451
= 9452 1
+ 5 9449
+ 17 9451
= 9455 25
= 9451 1
* 64 17
spec 7912 17 7913
* 59 17
* 69 112
= 9461 1015
refl 9460
law 9463
subst 9462 59 64 9036 9464
= 1 9461
spec 84 17 9046
subst 9466 9460 9449 9467 9464
subst 9457 9460 9458 9465 9468
subst 9457 9458 9312 9459 9469
refl 9454
law 9471
subst 9456 9449 9312 9470 9472
+ 1 9451
= 9452 9474
refl 9450
law 9476
subst 9475 6951 5 6976 9477
subst 9453 9454 9447 9473 9478
spec 6983 3126 6984
subst 9446 9450 9447 9479 9480
subst 9446 9447 9313 9448 9481
= 8937 70
refl 460
law 9484
subst 9483 459 8953 9187 9485
subst 9443 9444 9313 9482 9486
refl 461
law 9488
subst 9442 460 9313 9487 9489
subst 9407 9408 9314 9441 9490
refl 462
law 9492
subst 9406 461 9314 9491 9493
subst 9311 9315 8946 9405 9494
refl 463
law 9496
subst 9310 462 8946 9495 9497
subst 8941 9292 9229 9309 9498
subst 8941 9229 8947 9291 9499
subst 8941 8947 465 9228 9500
gen 9501
gen 9502
gen 9503
mp 469 8935 9504
intro 9505
* 3533 5
* 4168 1
s 9508
= 9507 9509
imp 9510 89
all 9511
imp 9512 89
imp 9513 89
all 9514
imp 9515 89
= 58 259
imp 9517 89
all 9518
spec 4979 193 1104
spec 299 1 1104
mp 299 9520 9521
= 113 127
imp 9523 89
all 9524
imp 9525 89
imp 692 186
imp 4826 9527
spec 8588 17 8589
spec 9528 112 9529
+ 193 5
= 9531 17
spec 478 5 1104
+ 6 17
= 9534 1
+ 51 13
+ 168 5
= 1 9537
= 9537 1
+ 51 17
+ 9540 5
= 9541 1
+ 51 18
= 9543 216
refl 8441
law 9545
subst 9544 8 13 7165 9546
+ 9540 1
+ 51 25
= 9548 9549
spec 8991 5 8992
spec 9550 1 9551
subst 9542 8441 9536 9547 9552
= 9537 13
= 168 1
+ 5 51
spec 6277 51 6278
+ 17 51
= 1 9558
= 9558 1
+ 5 0
s 9561
+ 17 0
s 9563
= 9564 193
add0 5
law 9566
refl 9562
law 9568
subst 9565 9561 5 9567 9569
addS 5 0
law 9571
subst 9560 9562 6 9570 9572
refl 9556
law 9574
subst 9559 9556 6 9573 9575
subst 9555 9556 7117 9557 9576
refl 7
law 9578
subst 9554 6 7117 9577 9579
subst 9539 8989 9536 9553 9580
subst 9538 7 9536 9581 9579
+ 216 5
spec 8991 1 8992
spec 8990 5 9584
= 9534 42
= 6 1
+ 1 51
spec 15 1 1104
spec 14 51 9589
= 1 9556
= 9556 1
+ 1 0
s 9593
= 9562 193
add0 1
law 9596
refl 9594
law 9598
subst 9595 9593 1 9597 9599
addS 1 0
law 9601
subst 9592 9594 193 9600 9602
refl 9588
law 9604
subst 9591 9588 193 9603 9605
subst 9587 9588 216 9590 9606
refl 9531
law 9608
subst 9586 193 216 9607 9609
subst 9535 9583 9536 9585 9610
subst 9535 9536 7 9582 9611
subst 9535 7 17 1104 9612
mp 9532 9533 9613
intro 9614
mp 480 9530 9615
mp 9526 9616 1104
mp 6299 9522 9617
* 5129 5
s 8858
= 9619 9620
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
all 9625
imp 9626 89
* 3533 1
* 3532 3532
* 3532 9629
s 9630
= 9628 9631
imp 9632 89
all 9633
= 216 3532
imp 9635 89
all 9636
imp 9637 89
spec 404 437 1104
= 216 625
imp 9640 89
all 9641
imp 9642 89
imp 220 9643
imp 6477 9644
spec 311 168 1104
spec 9645 259 9646
mp 6473 9647 6508
mp 5026 9648 1104
mp 9638 9639 9649
* 620 747
s 9651
* 9652 5
s 8843
= 9653 9654
imp 9655 89
all 9656
imp 9657 89
imp 9658 89
all 9659
imp 9660 89
* 618 17
* 618 5128
* 9662 9663
+ 9664 5
* 5129 9665
= 9666 9620
imp 9667 89
all 9668
imp 9669 89
* 358 3532
* 1513 9671
+ 9672 1
spec 9659 9673 1104
* 3533 9673
* 4168 9672
s 9676
= 9675 9677
spec 9668 9672 1104
= 9666 1
* 3533 9672
+ 9681 9628
* 5129 9664
+ 9683 9619
= 9684 1
+ 9681 9631
* 5128 5128
* 5128 9687
s 9688
+ 9683 9689
= 9690 1
* 570 9672
s 9692
+ 9681 9693
* 4106 9664
s 9695
+ 9683 9696
= 9697 1
+ 3533 570
* 9699 9672
s 9700
+ 5129 4106
* 9702 9664
s 9703
* 1 9664
s 9705
= 9704 9706
= 1 4197
= 4197 1
+ 358 168
* 9710 569
s 9711
+ 618 358
* 9713 576
s 9714
= 9715 1
+ 3532 570
s 9717
= 1 9702
+ 5129 1
+ 5128 1
s 9721
= 9720 9722
spec 11 3532 1104
spec 9723 570 9724
refl 9699
law 9726
subst 9719 9699 9718 9725 9727
= 9715 193
* 9713 1
+ 628 363
= 9730 9731
+ 620 5
* 9733 1
+ 5727 59
= 9734 9735
all 9736
spec 80 358 1104
spec 9737 168 9738
spec 9732 569 9739
refl 9712
law 9741
subst 9729 9711 9717 9740 9742
subst 9716 9718 9699 9728 9743
s 2316
= 4197 9745
+ 358 17
s 9747
= 1 9713
addS 358 17
law 9750
refl 9710
law 9752
subst 9749 9710 9748 9751 9753
= 620 193
+ 618 112
= 1 9756
refl 9747
law 9758
subst 9757 9747 127 1104 9759
refl 618
law 9761
subst 9755 127 9747 9760 9762
subst 7128 9748 9710 9754 9763
refl 4168
law 9765
subst 9746 618 9710 9764 9766
subst 9709 9712 9699 9744 9767
subst 9708 4168 9699 9768 9766
refl 9701
law 9770
subst 9707 9699 4168 9769 9771
+ 9681 9692
s 9773
+ 9683 9695
s 9775
= 9776 193
= 1 9703
* 9702 1
* 5129 1
* 4106 1
+ 9780 9781
= 9779 9782
+ 9652 5
* 9784 1
* 9652 1
+ 9786 59
= 9785 9787
all 9788
spec 80 3533 1104
spec 9789 570 9790
spec 9783 9672 9791
refl 9700
law 9793
subst 9778 9700 9773 9792 9794
refl 9774
law 9796
subst 9777 9773 9700 9795 9797
addS 9681 9692
law 9799
subst 9698 9774 9701 9798 9800
subst 9698 9701 9677 9772 9801
+ 9683 193
= 9690 9803
= 1 9695
= 9695 1
* 168 1513
* 569 9671
* 9807 9808
* 576 9663
* 1 9810
= 9811 9688
* 358 9662
= 1 9813
= 9813 1
* 168 5
* 358 9816
* 358 17
* 618 9818
= 9819 628
refl 9817
law 9821
subst 9820 9816 569 1104 9822
+ 9316 1093
+ 7607 9824
+ 5 9825
= 1 9819
= 9819 1
+ 5 7607
* 7750 9829
* 7098 7590
= 9831 1
+ 9829 9824
+ 7590 1
+ 17 9008
= 9834 9835
spec 6858 7607 6859
spec 9836 9824 9837
* 51 9829
* 112 9829
+ 9839 9840
* 51 7590
* 127 7590
+ 9842 9843
= 9844 1
+ 9829 9840
+ 7590 9843
= 9847 9834
= 9843 1
+ 1093 9316
+ 1 3282
= 8976 9851
spec 15 1093 1104
spec 9852 9316 9853
* 112 7607
+ 148 9855
* 127 7585
+ 146 9857
= 9858 1
+ 1093 9855
+ 3282 9857
= 9861 8976
= 9857 1
* 5 406
* 17 7579
= 9865 70
refl 9864
law 9867
subst 9866 406 7585 8004 9868
* 1093 17
* 3282 1
* 17 7455
= 9871 9872
spec 9044 112 9045
spec 9873 17 9874
* 148 17
* 146 112
= 9877 1015
refl 9876
law 9879
subst 9878 148 1093 8339 9880
= 1 9877
* 146 1
* 127 70
= 9883 9884
spec 8314 5 8315
spec 9885 17 9886
subst 9882 9876 9855 9887 9880
subst 9863 9876 9870 9881 9888
subst 9863 9870 9864 9875 9889
subst 9863 9864 9316 9869 9890
refl 9860
law 9892
subst 9862 9855 9316 9891 9893
+ 1 9857
= 9858 9895
refl 9856
law 9897
subst 9896 148 1093 8339 9898
subst 9859 9860 9850 9894 9899
* 127 25
+ 146 7455
= 9901 9902
* 259 8
+ 7457 7114
= 9904 9905
all 9906
spec 74 112 1104
spec 9907 5 9908
spec 9903 7607 9909
subst 9849 9856 9850 9900 9910
subst 9849 9850 9824 9854 9911
refl 9846
law 9913
subst 9848 9840 9824 9912 9914
+ 1 9843
= 9844 9916
= 9842 1
* 51 7607
+ 225 9919
+ 2599 8385
= 9921 1
+ 5 9919
+ 17 8385
= 9924 25
spec 56 7607 1104
refl 9923
law 9927
subst 9925 9919 7607 9926 9928
+ 1 8385
= 9921 9930
refl 9920
law 9932
subst 9931 225 5 8399 9933
subst 9922 9923 9829 9929 9934
spec 8406 7607 8412
subst 9918 9920 9829 9935 9936
refl 9841
law 9938
subst 9917 9839 9829 9937 9939
subst 9845 9846 9833 9915 9940
spec 8507 9829 8508
subst 9832 9841 9833 9941 9942
subst 9832 9833 9826 9838 9943
* 7750 9816
* 7098 9818
= 9946 8505
= 9818 1
* 9540 5
* 7750 17
= 9950 1
+ 225 69
+ 2599 406
= 9953 1
+ 5 69
+ 17 406
= 9956 25
refl 9955
law 9958
subst 9957 69 7607 9217 9959
= 9953 9341
refl 9952
law 9962
subst 9961 225 5 8399 9963
subst 9954 9955 9829 9960 9964
= 8486 8489
spec 7121 17 7122
spec 9966 5 9967
subst 9951 9952 9829 9965 9968
= 9818 3126
= 358 1
spec 4641 51 4642
= 1 7958
= 7958 1
= 7963 193
add0 17
law 9976
refl 9564
law 9978
subst 9975 9563 17 9977 9979
addS 17 0
law 9981
subst 9974 9564 168 9980 9982
refl 9558
law 9984
subst 9973 9558 168 9983 9985
subst 9971 9558 9540 9972 9986
refl 9816
law 9988
subst 9970 168 9540 9987 9989
subst 9948 9949 9829 9969 9990
refl 9945
law 9992
subst 9947 9816 9829 9991 9993
* 1 9818
= 9819 9995
subst 9996 358 7750 7976 9822
subst 9828 9945 9830 9994 9997
subst 9828 9830 9826 9944 9998
subst 9827 9817 9826 9999 9822
+ 5 1093
* 9540 10001
+ 17 3282
* 7750 10003
= 10004 1
+ 7607 9316
+ 10001 10006
+ 7585 9415
+ 10003 10008
= 10009 1
+ 1093 10006
+ 5 10011
+ 3282 10008
+ 17 10013
= 10014 25
= 10013 1
+ 7607 9850
+ 3282 9415
+ 7585 10018
= 10019 9008
refl 10017
law 10021
subst 10020 9850 9824 9854 10022
+ 3282 9008
+ 7585 8976
= 10024 10025
+ 854 8
+ 854 1
+ 5 10028
= 10027 10029
all 10030
spec 34 1093 1104
spec 10031 7607 10032
spec 10026 9316 10033
subst 10016 10017 9825 10023 10034
refl 10012
law 10036
subst 10015 10011 9825 10035 10037
+ 10003 1
+ 17 8976
= 10039 10040
spec 6858 1093 6859
spec 10041 10006 10042
subst 10010 10012 9826 10038 10043
* 51 10001
* 17 10001
+ 10045 10046
* 51 10003
* 112 10003
+ 10048 10049
= 10050 1
+ 10001 10046
+ 10003 10049
= 10053 10039
= 10049 1
+ 69 9451
* 112 3282
+ 406 10057
= 10058 1
+ 7607 9451
+ 7585 10057
= 10061 9008
= 10057 1
* 7607 112
spec 9082 112 9083
* 406 127
= 10066 2189
refl 9461
law 10068
subst 10067 69 7607 9217 10069
= 1 10066
spec 9359 112 9360
subst 10071 9461 9451 10072 10069
subst 10063 9461 10064 10070 10073
subst 10063 10064 9316 10065 10074
refl 10060
law 10076
subst 10062 9451 9316 10075 10077
+ 1 10057
= 10058 10079
refl 10056
law 10081
subst 10080 69 7607 9217 10082
subst 10059 10060 10006 10078 10083
* 112 25
+ 406 313
= 10085 10086
spec 7809 5 7810
spec 10087 1093 10088
subst 10055 10056 10006 10084 10089
refl 10052
law 10091
subst 10054 10046 10006 10090 10092
+ 1 10049
= 10050 10094
= 10048 1
+ 225 9119
* 51 3282
+ 2599 10098
= 10099 1
+ 5 9119
+ 17 10098
= 10102 25
spec 56 1093 1104
refl 10101
law 10105
subst 10103 9119 1093 10104 10106
+ 1 10098
= 10099 10108
refl 10097
law 10110
subst 10109 225 5 8399 10111
subst 10100 10101 10001 10107 10112
spec 8406 1093 8412
subst 10096 10097 10001 10113 10114
refl 10047
law 10116
subst 10095 10045 10001 10115 10117
subst 10051 10052 10007 10093 10118
spec 9966 10001 9967
subst 10005 10047 10007 10119 10120
subst 10005 10007 9826 10044 10121
* 9540 1513
* 7750 9662
= 10124 8486
= 9662 1
* 7750 5
* 7098 17
= 10128 1
+ 225 148
+ 2599 146
= 10131 1
+ 5 148
+ 17 146
= 10134 25
refl 10133
law 10136
subst 10135 148 1093 8339 10137
+ 1 146
= 10131 10139
refl 10130
law 10141
subst 10140 225 5 8399 10142
subst 10132 10133 10001 10138 10143
spec 8507 5 8508
subst 10129 10130 10001 10144 10145
= 9662 3126
refl 1513
law 10148
subst 10147 358 7750 7976 10149
subst 10126 10127 10001 10146 10150
refl 10123
law 10152
subst 10125 1513 10001 10151 10153
* 1 9662
= 9813 10155
refl 9807
law 10157
subst 10156 168 9540 9987 10158
subst 9815 10123 10002 10154 10159
subst 9815 10002 9826 10122 10160
subst 9815 9826 9817 10000 10161
subst 9815 9817 3532 9823 10162
subst 9814 9807 3532 10163 10158
* 5128 1
= 10165 9688
= 1 9810
= 9810 1
* 569 358
* 10169 3532
* 576 618
* 10171 5128
* 1 5128
= 10172 10173
* 576 1
= 10175 2316
spec 66 569 1104
spec 10176 358 10177
refl 10170
law 10179
subst 10174 10169 3532 10178 10180
= 1 10172
* 10171 1
* 576 628
= 10183 10184
* 747 5
* 10186 1
* 747 59
= 10187 10188
all 10189
spec 86 569 1104
spec 10190 358 10191
spec 10185 3532 10192
subst 10182 10170 9808 10193 10180
subst 10168 10170 9629 10181 10194
refl 9808
law 10196
subst 10167 9808 9629 10195 10197
refl 9630
law 10199
subst 10166 9629 9808 10198 10200
subst 9812 3532 9807 10164 10201
* 9662 1
* 4106 10203
* 9813 10175
= 10204 10205
* 4152 59
* 747 1
* 625 10208
= 10207 10209
all 10210
* 2513 59
* 988 70
= 10212 10213
all 10214
all 10215
spec 412 168 1104
spec 10216 569 10217
spec 10211 1513 10218
spec 10206 9671 10219
subst 9806 9809 9630 10202 10220
refl 9692
law 10222
subst 9805 9692 9630 10221 10223
refl 9686
law 10225
subst 9804 9630 9692 10224 10226
subst 9691 9694 9677 9802 10227
+ 9683 1
= 9684 10229
refl 9682
law 10231
subst 10230 9628 9631 1104 10232
subst 9685 9686 9677 10228 10233
+ 9664 1
* 5129 10235
+ 9683 9780
= 10236 10237
* 9652 8
+ 9653 9786
= 10239 10240
all 10241
spec 74 3533 1104
spec 10242 9672 10243
spec 10238 1 10244
subst 9680 9682 9677 10234 10245
mp 9678 9679 10246
intro 10247
mp 9670 9674 10248
intro 10249
mp 9661 1104 10250
intro 10251
gen 10252
mp 9634 9650 10253
intro 10254
dne 10255
mp 9627 1104 10256
intro 10257
gen 10258
mp 9519 9618 10259
intro 10260
dne 10261
mp 9516 1104 10262
intro 10263
gen 10264
mp 435 1104 10265
intro 10266
dne 10267
intro 10268
intro 10269
intro 10270
intro 10271
gen 10272
gen 10273
gen 10274
gen 10275
mp 458 9506 10276
intro 10277
* 7579 69
= 10279 1
* 112 83
* 112 69
* 127 10282
= 10283 1
* 112 7911
* 146 148
= 1 10286
spec 9885 70 9886
refl 408
law 10289
subst 10287 408 10285 10288 10290
= 10283 7455
= 10282 1
* 17 148
= 1 10294
= 10294 1
= 10294 70
refl 7911
law 10298
subst 10297 70 3126 9068 10299
subst 10296 9449 9312 9470 10300
subst 10295 7911 9312 10301 10299
* 17 64
= 9855 1
* 1 69
= 9864 59
refl 10305
law 10307
subst 10306 69 7607 9217 10308
* 3126 5
spec 9060 5 9061
* 70 5
= 9876 3126
refl 10312
law 10314
subst 10313 70 3126 9068 10315
= 1 9876
spec 9043 5 9073
subst 10317 10312 10303 10318 10315
subst 10304 10312 10310 10316 10319
subst 10304 10310 10305 10311 10320
subst 10304 10305 9312 10309 10321
= 10282 313
refl 83
law 10324
subst 10323 59 64 9036 10325
subst 10293 10303 9312 10322 10326
subst 10293 9312 7911 10302 10327
refl 10281
law 10329
subst 10292 83 7911 10328 10330
subst 10284 10285 408 10291 10331
spec 8313 59 8316
subst 10280 10281 408 10332 10333
gen 10334
gen 10335
gen 10336
gen 10337
mp 413 10278 10338
intro 10339
spec 221 1 1104
mp 220 10341 1104
* 168 1
* 17 8942
s 10344
= 10343 10345
imp 10346 89
all 10347
imp 10348 89
s 59
* 6 10350
= 10351 399
spec 10347 10350 1104
s 64
* 193 10354
* 1 1
* 1 10356
s 10357
= 10355 10358
subst 3796 5 193 1104 3798
* 6 5
s 10361
* 3780 10362
= 10363 1
+ 10356 10357
+ 10356 10365
+ 10356 10366
+ 1 10367
+ 1 10368
+ 1 10369
+ 51 10370
+ 51 10371
* 193 193
* 193 10373
s 10374
* 6 6
* 6 10376
s 10377
= 1 10378
= 10378 1
+ 10371 51
+ 397 398
+ 397 10382
+ 397 10383
+ 5 10384
+ 5 10385
+ 5 10386
+ 51 10387
+ 10388 51
= 10389 1
+ 10370 51
+ 51 10391
+ 10387 51
+ 51 10393
= 10394 216
= 10393 1
+ 51 10369
+ 1 10397
spec 8442 10369 8444
+ 10369 51
+ 1 10400
+ 10386 51
+ 5 10402
= 10403 8
= 10402 1
+ 51 10368
+ 1 10406
spec 8442 10368 8444
+ 10368 51
+ 1 10409
+ 10385 51
+ 5 10411
= 10412 8
= 10411 1
+ 51 10367
+ 1 10415
spec 8442 10367 8444
+ 10367 51
+ 1 10418
+ 10384 51
+ 5 10420
= 10421 8
= 10420 1
+ 51 10366
+ 10356 10424
+ 397 216
+ 397 1
+ 51 10427
= 10426 10428
+ 8942 8
+ 8942 1
+ 5 10431
= 10430 10432
all 10433
spec 34 10356 1104
spec 10434 51 10435
spec 10429 10366 10436
+ 10366 51
+ 10356 10438
+ 10383 51
+ 397 10440
= 10441 10427
= 10440 1
+ 51 10365
+ 10356 10444
spec 10429 10365 10436
+ 10365 51
+ 10356 10447
+ 10382 51
+ 397 10449
= 10450 10427
= 10449 1
+ 51 10357
+ 10356 10453
spec 10429 10357 10436
+ 10357 51
+ 10356 10456
+ 398 51
+ 397 10458
= 10459 10427
+ 398 1
+ 1 398
= 10461 10462
spec 15 10357 1104
spec 10463 51 10464
refl 10457
law 10466
subst 10460 10456 10453 10465 10467
+ 10382 1
+ 397 10461
= 10469 10470
+ 8942 5
+ 10472 1
= 10473 10430
all 10474
spec 23 10356 1104
spec 10475 10357 10476
spec 10471 51 10477
subst 10452 10457 10454 10468 10478
subst 10452 10454 10444 10455 10479
refl 10448
law 10481
subst 10451 10447 10444 10480 10482
+ 10383 1
+ 397 10469
= 10484 10485
spec 10475 10365 10476
spec 10486 51 10487
subst 10443 10448 10445 10483 10488
subst 10443 10445 10424 10446 10489
refl 10439
law 10491
subst 10442 10438 10424 10490 10492
+ 10384 1
+ 397 10484
= 10494 10495
spec 10475 10366 10476
spec 10496 51 10497
subst 10423 10439 10425 10493 10498
subst 10423 10425 10415 10437 10499
refl 10419
law 10501
subst 10422 10418 10415 10500 10502
+ 10385 1
+ 5 10494
= 10504 10505
spec 22 10367 6900
spec 10506 51 10507
subst 10414 10419 10416 10503 10508
subst 10414 10416 10406 10417 10509
refl 10410
law 10511
subst 10413 10409 10406 10510 10512
+ 10386 1
+ 5 10504
= 10514 10515
spec 22 10368 6900
spec 10516 51 10517
subst 10405 10410 10407 10513 10518
subst 10405 10407 10397 10408 10519
refl 10401
law 10521
subst 10404 10400 10397 10520 10522
+ 10387 1
+ 5 10514
= 10524 10525
spec 22 10369 6900
spec 10526 51 10527
subst 10396 10401 10398 10523 10528
subst 10396 10398 10371 10399 10529
refl 10392
law 10531
subst 10395 10391 10371 10530 10532
+ 10388 1
+ 51 10524
= 10534 10535
spec 8991 10370 8992
spec 10536 51 10537
subst 10390 10392 10372 10533 10538
s 10371
= 1 10389
+ 10371 0
s 10542
+ 10388 0
s 10544
= 10545 193
add0 10371
law 10547
refl 10543
law 10549
subst 10546 10542 10371 10548 10550
addS 10371 0
law 10552
subst 10390 10543 10540 10551 10553
refl 10381
law 10555
subst 10541 10381 10540 10554 10556
= 10378 193
= 10377 1
+ 1 10356
+ 1 10560
+ 51 10561
* 216 10562
+ 5 397
+ 5 10564
+ 51 10565
* 7117 10566
= 10567 1
+ 1 10366
+ 10562 10569
+ 5 10383
+ 10566 10571
= 10572 1
+ 10561 10569
+ 51 10574
+ 10565 10571
+ 51 10576
= 10577 216
= 10576 1
+ 10560 10569
+ 1 10580
+ 10564 10571
+ 5 10582
= 10583 8
= 10582 1
+ 10356 10569
+ 1 10586
+ 397 10571
+ 5 10588
= 10589 8
+ 397 8
+ 5 10427
= 10591 10592
spec 10434 1 10435
spec 10593 10366 10594
refl 10587
law 10596
subst 10590 10586 10368 10595 10597
+ 10564 1
= 10599 10592
spec 22 10356 6900
spec 10600 10569 10601
subst 10585 10587 10369 10598 10602
refl 10581
law 10604
subst 10584 10580 10369 10603 10605
+ 10565 1
+ 5 10599
= 10607 10608
spec 22 10560 6900
spec 10609 10569 10610
subst 10579 10581 10370 10606 10611
refl 10575
law 10613
subst 10578 10574 10370 10612 10614
+ 10566 1
+ 51 10607
= 10616 10617
spec 8991 10561 8992
spec 10618 10569 10619
subst 10573 10575 10371 10615 10620
* 51 10562
* 1 10562
+ 10622 10623
* 51 10566
* 5 10566
+ 10625 10626
= 10627 1
+ 10562 10623
+ 10566 10626
= 10630 10616
= 10626 1
* 1 10561
+ 52 10633
* 5 10565
+ 6951 10635
= 10636 1
+ 1 10633
+ 5 10635
= 10639 8
= 10635 1
* 1 10560
+ 10356 10642
* 5 10564
+ 397 10644
= 10645 10427
* 5 8
+ 397 59
= 10647 10648
spec 73 1 7004
spec 10649 10356 10650
refl 10643
law 10652
subst 10646 10642 10365 10651 10653
spec 10649 10560 10650
subst 10641 10643 10366 10654 10655
refl 10638
law 10657
subst 10640 10633 10366 10656 10658
+ 1 10635
= 10636 10660
refl 10634
law 10662
subst 10661 52 1 7012 10663
subst 10637 10638 10569 10659 10664
spec 7019 10561 7020
subst 10632 10634 10569 10665 10666
refl 10629
law 10668
subst 10631 10623 10569 10667 10669
+ 1 10626
= 10627 10671
= 10625 1
* 51 10561
+ 9116 10674
* 51 10565
+ 9116 10676
= 10677 1
+ 51 10674
+ 51 10676
= 10680 216
= 10676 1
* 51 10560
+ 55 10683
* 51 10564
+ 225 10685
= 10686 1
+ 1 10683
+ 5 10685
= 10689 8
= 10685 1
* 51 10356
+ 55 10692
* 51 397
+ 225 10694
= 10695 1
+ 1 10692
+ 5 10694
= 10698 8
spec 56 10356 1104
refl 10697
law 10701
subst 10699 10692 10356 10700 10702
+ 1 10694
= 10695 10704
refl 10693
law 10706
subst 10705 55 1 7514 10707
subst 10696 10697 10560 10703 10708
spec 8410 1 8411
spec 8409 10356 10710
subst 10691 10693 10560 10709 10711
refl 10688
law 10713
subst 10690 10683 10560 10712 10714
+ 1 10685
= 10686 10716
refl 10684
law 10718
subst 10717 55 1 7514 10719
subst 10687 10688 10561 10715 10720
spec 8409 10560 10710
subst 10682 10684 10561 10721 10722
refl 10679
law 10724
subst 10681 10674 10561 10723 10725
+ 1 10676
= 10677 10727
refl 10675
law 10729
subst 10728 9116 51 9131 10730
subst 10678 10679 10562 10726 10731
spec 9138 10561 9139
subst 10673 10675 10562 10732 10733
refl 10624
law 10735
subst 10672 10622 10562 10734 10736
subst 10628 10629 10570 10670 10737
spec 7121 1 7122
spec 7120 10562 10739
subst 10568 10624 10570 10738 10740
subst 10568 10570 10371 10621 10741
* 216 10373
* 7117 10376
= 10744 7118
= 10376 1
* 216 216
* 7117 7117
= 10748 1
+ 216 10560
spec 8990 10560 9584
* 1 216
+ 9136 10752
* 51 7117
* 5 7117
+ 10754 10755
= 10756 1
+ 216 10752
+ 7117 10755
= 10759 8989
= 10755 1
+ 52 10356
+ 6951 397
+ 1 397
= 10763 10764
refl 10762
law 10766
subst 10765 52 1 7012 10767
spec 7019 1 7020
subst 10761 10762 10560 10768 10769
refl 10758
law 10771
subst 10760 10752 10560 10770 10772
+ 1 10755
= 10756 10774
= 10754 1
+ 9116 225
= 10777 1
+ 51 55
+ 51 225
= 10780 216
refl 10779
law 10782
subst 10781 55 1 7514 10783
+ 1 225
= 10777 10785
refl 9137
law 10787
subst 10786 9116 51 9131 10788
subst 10778 10779 216 10784 10789
spec 9138 1 9139
subst 10776 9137 216 10790 10791
refl 10753
law 10793
subst 10775 9136 216 10792 10794
subst 10757 10758 10750 10773 10795
spec 7120 216 10739
subst 10749 10753 10750 10796 10797
subst 10749 10750 10562 10751 10798
* 216 193
* 7117 6
= 10801 7118
refl 10800
law 10803
subst 10802 193 216 9607 10804
* 1 6
= 10376 10806
refl 10373
law 10808
subst 10807 193 216 9607 10809
subst 10746 10800 10747 10805 10810
subst 10746 10747 10562 10799 10811
refl 10743
law 10813
subst 10745 10373 10562 10812 10814
* 1 10376
= 10377 10816
refl 10374
law 10818
subst 10817 193 216 9607 10819
subst 10559 10743 10563 10815 10820
subst 10559 10563 10371 10742 10821
refl 10375
law 10823
subst 10558 10374 10371 10822 10824
subst 10380 10540 10381 10557 10825
subst 10380 10381 10372 10539 10826
subst 10379 10375 10372 10827 10824
+ 51 216
+ 51 10560
* 10829 10830
+ 51 7117
+ 51 10564
* 10832 10833
= 10834 1
+ 1 10569
+ 51 10836
+ 10830 10837
+ 5 10571
+ 51 10839
+ 10833 10840
= 10841 1
+ 10560 10837
+ 51 10843
+ 10564 10840
+ 51 10845
= 10846 216
= 10845 1
+ 10356 10837
+ 1 10849
+ 397 10840
+ 5 10851
= 10852 8
= 10851 1
+ 10356 10836
+ 51 10855
+ 397 10839
+ 51 10857
= 10858 216
= 10857 1
spec 10593 10569 10594
subst 10860 10587 10369 10598 10861
refl 10856
law 10863
subst 10859 10855 10369 10862 10864
spec 10429 10836 10436
subst 10854 10856 10397 10865 10866
refl 10850
law 10868
subst 10853 10849 10397 10867 10869
spec 10600 10837 10601
subst 10848 10850 10398 10870 10871
subst 10848 10398 10371 10399 10872
refl 10844
law 10874
subst 10847 10843 10371 10873 10875
+ 10833 1
+ 51 10599
= 10877 10878
spec 8991 10560 8992
spec 10879 10837 10880
subst 10842 10844 10372 10876 10881
* 51 10830
* 216 10830
+ 10883 10884
* 51 10833
* 7117 10833
+ 10886 10887
= 10888 1
+ 10830 10884
+ 10833 10887
= 10891 10877
= 10887 1
+ 1 10365
+ 10830 10894
+ 5 10382
+ 10833 10896
= 10897 1
+ 10560 10894
+ 51 10899
+ 10564 10896
+ 51 10901
= 10902 216
= 10901 1
+ 10356 10894
+ 1 10905
+ 397 10896
+ 5 10907
= 10908 8
spec 10593 10365 10594
refl 10906
law 10911
subst 10909 10905 10569 10910 10912
spec 10600 10894 10601
subst 10904 10906 10836 10913 10914
refl 10900
law 10916
subst 10903 10899 10836 10915 10917
spec 10879 10894 10880
subst 10898 10900 10837 10918 10919
* 1 10830
+ 10883 10921
* 5 10833
+ 10886 10923
= 10924 1
+ 10830 10921
+ 10833 10923
= 10927 10877
= 10923 1
+ 52 10642
+ 6951 10644
= 10931 1
+ 1 10642
+ 5 10644
= 10934 8
refl 10933
law 10936
subst 10935 10642 10365 10651 10937
+ 1 10644
= 10931 10939
refl 10930
law 10941
subst 10940 52 1 7012 10942
subst 10932 10933 10894 10938 10943
spec 7019 10560 7020
subst 10929 10930 10894 10944 10945
refl 10926
law 10947
subst 10928 10921 10894 10946 10948
+ 1 10923
= 10924 10950
= 10886 1
+ 9116 10683
+ 9116 10685
= 10954 1
+ 51 10683
+ 51 10685
= 10957 216
refl 10956
law 10959
subst 10958 10683 10560 10712 10960
= 10954 10716
refl 10953
law 10963
subst 10962 9116 51 9131 10964
subst 10955 10956 10830 10961 10965
spec 9138 10560 9139
subst 10952 10953 10830 10966 10967
refl 10922
law 10969
subst 10951 10883 10830 10968 10970
subst 10925 10926 10895 10949 10971
spec 7120 10830 10739
subst 10893 10922 10895 10972 10973
subst 10893 10895 10837 10920 10974
refl 10890
law 10976
subst 10892 10884 10837 10975 10977
+ 1 10887
= 10888 10979
refl 10885
law 10981
subst 10980 10883 10830 10968 10982
subst 10889 10890 10838 10978 10983
* 10832 1
+ 55 7118
= 10985 10986
spec 7121 216 7122
spec 10987 10830 10988
subst 10835 10885 10838 10984 10989
subst 10835 10838 10372 10882 10990
* 193 1
s 10992
* 10829 10993
* 10832 10362
= 10995 10985
= 10362 1
+ 10560 51
+ 10564 51
= 10999 1
+ 51 10356
+ 1 11001
spec 8442 10356 8444
+ 10356 51
+ 1 11004
+ 397 51
+ 5 11006
= 11007 8
= 10427 10764
spec 15 10356 1104
spec 11009 51 11010
refl 11005
law 11012
subst 11008 11004 11001 11011 11013
spec 10600 51 10601
subst 11000 11005 11002 11014 11015
subst 11000 11002 10830 11003 11016
s 10560
= 1 10999
+ 10560 0
s 11020
+ 10564 0
s 11022
= 11023 193
add0 10560
law 11025
refl 11021
law 11027
subst 11024 11020 10560 11026 11028
addS 10560 0
law 11030
subst 11000 11021 11018 11029 11031
refl 10998
law 11033
subst 11019 10998 11018 11032 11034
= 10362 193
= 10361 1
* 216 1
* 7117 5
= 11039 1
+ 55 10356
+ 225 397
= 11042 10764
refl 11041
law 11044
subst 11043 55 1 7514 11045
spec 7120 1 10739
subst 11040 11041 10560 11046 11047
= 10361 64
refl 10992
law 11050
subst 11049 193 216 9607 11051
subst 11037 11038 10560 11048 11052
refl 10993
law 11054
subst 11036 10992 10560 11053 11055
subst 10997 11018 10998 11035 11056
subst 10997 10998 10830 11017 11057
refl 10994
law 11059
subst 10996 10993 10830 11058 11060
* 1 10362
= 10363 11062
s 193
= 3780 1
+ 216 51
+ 7117 51
= 11067 1
+ 51 9588
+ 51 9556
= 11070 216
refl 11069
law 11072
subst 11071 9588 216 9590 11073
spec 8990 51 9584
subst 11068 11069 10829 11074 11075
s 216
= 1 11067
+ 216 0
s 11079
+ 7117 0
s 11081
= 11082 193
add0 216
law 11084
refl 11080
law 11086
subst 11083 11079 216 11085 11087
addS 216 0
law 11089
subst 11068 11080 11077 11088 11090
refl 11066
law 11092
subst 11078 11066 11077 11091 11093
= 3780 193
refl 11064
law 11096
subst 11095 193 216 9607 11097
subst 11065 11077 11066 11094 11098
subst 11065 11066 10829 11076 11099
* 11064 10993
refl 11101
law 11102
subst 11063 11064 10829 11100 11103
subst 10364 10994 10831 11061 11104
subst 10364 10831 10372 10991 11105
subst 10364 10372 10375 10828 11106
subst 10359 193 5 10360 11107
mp 10352 10353 11108
intro 11109
mp 10349 1104 11110
intro 11111
gen 11112
mp 196 10342 11113
intro 11114
dne 11115
intro 11116
gen 11117
mp 405 10340 11118
intro 11119
imp 385 89
all 11121
= 5518 17
imp 11123 89
all 11124
imp 11125 89
imp 11126 89
imp 673 11127
imp 11128 89
imp 11129 89
all 11130
imp 11131 89
* 193 5
spec 375 11133 1104
spec 11132 17 11134
imp 681 89
all 11136
imp 11137 89
spec 11136 1 1104
imp 5525 681
* 438 1
+ 11141 5
= 11142 569
imp 11143 89
all 11144
imp 11145 89
imp 11146 89
imp 3247 11147
imp 11148 89
imp 11149 3256
all 11150
= 378 576
imp 11152 89
all 11153
imp 11154 89
imp 11155 89
imp 249 11156
imp 11157 89
= 576 251
imp 11159 89
all 11160
imp 11161 89
imp 11162 89
imp 249 11163
imp 11164 89
imp 11158 11165
all 11166
all 11167
spec 389 112 1104
spec 11168 17 11169
spec 11151 5 11170
spec 11140 1 11171
mp 385 11172 1104
mp 258 11139 11173
intro 11174
mp 11138 1104 11175
intro 11176
gen 11177
mp 11122 11135 11178
intro 11179
dne 11180
gen 11181
gen 11182
gen 11183
mp 396 11120 11184
intro 11185
mp 384 1104 5664
intro 11187
dne 11188
mp 249 1104 11189
mp 382 1104 1104
intro 11191
intro 11192
mp 384 1104 11193
intro 11194
dne 11195
spec 521 1 1104
= 259 1
= 1 5677
subst 11199 378 127 1104 5688
subst 11198 378 251 5689 11200
mp 252 11197 11201
intro 11202
mp 523 1104 11203
intro 11204
gen 11205
mp 381 11196 11206
intro 11207
dne 11208
mp 255 11190 11209
intro 11210
intro 11211
gen 11212
gen 11213
gen 11214
gen 11215
mp 390 11186 11216
intro 11217
= 364 168
imp 11219 89
all 11220
imp 11221 89
imp 11222 89
imp 362 11223
imp 11224 89
imp 11225 89
all 11226
imp 11227 89
imp 374 11228
all 11229
= 7 168
imp 11231 89
all 11232
imp 11233 89
+ 10343 5
= 11235 0
imp 11236 89
all 11237
imp 11238 89
imp 11239 89
imp 11234 11240
imp 11241 89
imp 11242 89
all 11243
imp 11244 89
ind 374
+ 58 0
= 11247 0
imp 11248 89
all 11249
imp 11250 89
imp 11251 89
imp 299 11252
imp 11253 89
spec 11243 0 1104
mp 299 1104 9521
* 193 0
+ 11257 0
= 11258 0
spec 11249 0 1104
* 6 0
+ 11261 0
= 11262 1
mul0 193
law 11264
add0 11257
law 11266
subst 11263 11257 0 11265 11267
mp 11259 11260 11268
intro 11269
mp 11251 11256 11270
intro 11271
mp 11254 11255 11272
intro 11273
mp 11245 11246 11274
+ 628 5
= 11276 358
imp 11277 89
all 11278
imp 11279 89
imp 11280 89
imp 8611 11281
imp 11282 89
imp 11283 89
all 11284
imp 11285 89
mp 368 1104 1104
intro 11287
intro 11288
mp 370 1104 11289
intro 11290
dne 11291
+ 5727 5
= 11293 618
imp 11294 89
all 11295
imp 11296 89
imp 11297 89
imp 8702 11298
imp 11299 89
imp 11300 89
all 11301
imp 11302 89
= 6 358
imp 11304 89
= 3471 618
imp 11306 89
all 11307
imp 11308 89
+ 628 168
= 11310 358
imp 11311 89
all 11312
imp 11313 89
imp 11314 89
imp 11309 11315
imp 11316 89
spec 11301 6 1104
imp 9555 89
= 3476 5
imp 11320 89
all 11321
imp 11322 89
imp 11319 11323
imp 2711 11324
spec 210 6 1104
spec 11325 358 11326
mp 4847 11327 1104
mp 11305 11328 1104
mp 11309 1104 11329
+ 363 6
= 11331 168
spec 11312 1 1104
+ 625 168
= 11334 1
s 364
s 5710
= 11337 193
refl 11336
law 11339
subst 11338 364 17 1104 11340
addS 363 5
law 11342
subst 11335 11336 168 11341 11343
mp 11332 11333 11344
intro 11345
mp 11314 11330 11346
intro 11347
mp 11317 11318 11348
intro 11349
mp 11303 1104 11350
intro 11351
+ 628 0
= 11353 358
imp 11354 89
all 11355
imp 11356 89
imp 11357 89
imp 6477 11358
imp 11359 89
spec 11301 0 1104
spec 299 112 1104
mp 6477 1104 11362
* 358 193
+ 11364 0
= 11365 168
spec 11355 193 1104
+ 6154 0
= 11368 1
+ 363 358
= 5995 1
+ 64 1
+ 64 168
= 11372 11373
= 1 618
= 1 168
refl 6
law 11377
subst 11376 6 358 1104 11378
refl 358
law 11380
subst 11375 358 6 11379 11381
+ 58 6
refl 11383
law 11384
subst 11374 6 358 11382 11385
subst 11371 11331 168 11344 11386
mulS 358 1
law 11388
add0 11364
law 11390
subst 11369 11364 11370 11389 11391
subst 11369 11370 168 11387 11392
mp 11366 11367 11393
intro 11394
mp 11357 11363 11395
intro 11396
mp 11360 11361 11397
intro 11398
mp 11303 1104 11399
intro 11400
mp 11305 11352 11401
intro 11402
dne 11403
mp 11303 1104 11404
intro 11405
gen 11406
mp 367 11292 11407
intro 11408
dne 11409
intro 11410
mp 370 1104 5885
intro 11412
dne 11413
mp 362 11411 11414
mp 11286 1104 11415
intro 11416
gen 11417
mp 373 1104 11418
intro 11419
dne 11420
intro 11421
gen 11422
mp 11230 11275 11423
gen 11424
mp 376 11218 11425
intro 11426
= 8 358
imp 11428 89
all 11429
imp 11430 89
imp 11431 343
imp 220 11432
all 11433
imp 11434 347
imp 11435 89
imp 11436 89
imp 220 11437
imp 11438 89
imp 11439 89
all 11440
imp 11441 89
imp 355 11442
all 11443
= 8 0
imp 11445 89
all 11446
imp 11447 89
imp 11448 343
imp 220 11449
all 11450
imp 11451 200
imp 11452 89
imp 11453 89
imp 220 11454
imp 11455 89
imp 11456 89
all 11457
imp 11458 89
ind 355
= 59 168
imp 11461 89
all 11462
imp 11463 89
imp 11448 11464
imp 220 11465
all 11466
imp 102 89
imp 11467 11468
imp 11469 89
imp 11470 89
imp 299 11471
imp 11472 89
spec 11457 193 1104
= 216 0
imp 11475 89
all 11476
imp 11477 89
spec 181 0 1104
imp 108 220
imp 304 11480
all 11481
spec 125 51 1104
spec 11482 1 11483
spec 11481 0 11484
mp 220 11485 1104
mp 11448 11486 1104
mp 11478 11479 11487
intro 11488
dne 11489
intro 11490
intro 11491
gen 11492
mp 11467 1104 11493
mp 102 11494 5500
intro 11495
mp 11470 11256 11496
intro 11497
mp 11473 11474 11498
intro 11499
mp 11459 11460 11500
= 8 618
imp 11502 89
all 11503
imp 11504 89
imp 11505 343
imp 220 11506
all 11507
imp 692 89
imp 11508 11509
imp 11510 89
imp 11511 89
imp 220 11512
imp 11513 89
imp 11514 89
all 11515
imp 11516 89
* 5 168
= 216 11518
imp 11519 89
all 11520
imp 11521 89
* 17 358
= 59 11523
imp 11524 89
all 11525
imp 11526 89
imp 11431 11527
imp 220 11528
all 11529
= 113 11518
imp 11531 89
all 11532
imp 11533 89
imp 11534 89
imp 11530 11535
imp 11536 89
imp 11537 89
imp 11522 11538
imp 11539 89
spec 11515 10806 1104
= 216 168
imp 11542 89
all 11543
imp 11544 89
spec 311 1 1104
spec 310 6 11546
mp 220 11547 1104
spec 299 5 1104
mp 11545 11548 11549
mp 11522 1104 11550
imp 11376 89
= 70 112
imp 11553 89
all 11554
imp 11555 89
= 70 148
imp 11557 89
all 11558
imp 11559 89
imp 11556 11560
spec 324 1 1104
spec 323 5 11562
spec 11561 168 11563
imp 421 473
imp 220 11565
spec 11566 1 1104
mp 220 11567 1104
spec 326 17 8824
spec 209 168 6251
mp 11431 11570 1104
mp 11552 11571 1104
mp 362 11569 11572
mp 339 11568 11573
mp 343 11564 11574
mp 11527 1104 11575
intro 11576
= 64 11518
spec 11525 5 1104
= 3126 11523
subst 2159 1 168 1104 2179
* 1 358
= 363 11582
spec 66 168 1104
spec 11583 5 11584
subst 11580 168 1 11581 11585
mp 11578 11579 11586
intro 11587
mp 11527 1104 11588
intro 11589
mp 11552 11577 11590
intro 11591
dne 11592
intro 11593
intro 11594
gen 11595
mp 11530 1104 11596
= 8 11518
imp 11598 89
all 11599
imp 11600 89
spec 4633 1 4634
spec 6418 10806 11602
mp 121 11603 1104
spec 334 1 1104
spec 333 6 11605
mp 11545 11606 11549
mp 11601 11604 11607
mp 11534 11597 11608
intro 11609
mp 11537 11551 11610
intro 11611
mp 11540 11541 11612
intro 11613
intro 11614
mp 121 1104 1104
intro 11616
intro 11617
mp 348 1104 11618
intro 11619
dne 11620
mp 121 11615 11621
intro 11622
mp 346 1104 1104
intro 11624
intro 11625
mp 348 1104 11626
intro 11627
dne 11628
mp 346 11623 11629
intro 11630
mp 349 1104 1104
intro 11632
intro 11633
mp 351 1104 11634
intro 11635
dne 11636
mp 349 11631 11637
intro 11638
mp 351 1104 4804
intro 11640
dne 11641
mp 220 11639 11642
intro 11643
mp 352 11644 1104
mp 11517 1104 11645
intro 11646
gen 11647
mp 354 1104 11648
intro 11649
dne 11650
intro 11651
gen 11652
mp 11444 11501 11653
gen 11654
mp 357 11427 11655
intro 11656
+ 6954 1
= 11658 69
imp 11659 89
all 11660
imp 11661 89
= 25 6954
imp 11663 89
all 11664
imp 11665 89
= 113 7795
imp 11667 89
all 11668
imp 11669 89
+ 7795 1
= 11671 5
imp 11672 89
all 11673
imp 11674 89
imp 11675 121
imp 11670 11676
spec 6419 6951 6420
spec 11677 59 11678
= 5 6951
spec 6258 6951 6259
= 1 6954
refl 6951
law 11683
subst 11682 6951 5 6976 11684
mp 11680 11681 11685
mp 11666 11679 11686
= 11671 148
imp 11688 89
all 11689
imp 11690 89
imp 220 11691
imp 8633 11692
= 147 7806
imp 11694 89
all 11695
imp 11696 89
imp 108 11697
imp 6469 11698
all 11699
= 4371 112
imp 11701 89
all 11702
imp 11703 89
* 259 17
+ 11705 1
= 11706 148
imp 11707 89
all 11708
imp 11709 89
imp 108 11710
imp 11704 11711
all 11712
all 11713
spec 157 5 1104
spec 11714 5 11715
spec 11700 51 11716
spec 11693 1 11717
mp 4839 11718 4841
mp 220 11719 1104
mp 11662 11687 11720
intro 11721
gen 11722
gen 11723
mp 335 11657 11724
intro 11725
+ 9558 1
= 11727 9556
imp 11728 89
all 11729
imp 11730 89
= 7674 18
imp 11732 89
all 11733
imp 11734 89
imp 11735 6416
all 11736
spec 166 5 1104
spec 11737 1 11738
spec 164 51 11739
= 169 9556
imp 11741 89
all 11742
imp 11743 89
= 11727 168
imp 11745 89
all 11746
imp 11747 89
+ 7958 1
= 11749 358
imp 11750 89
all 11751
imp 11752 89
= 11749 5
imp 11754 89
all 11755
imp 11756 89
imp 2711 11757
imp 11753 11758
+ 7129 1
= 11760 17
imp 11761 89
all 11762
imp 11763 89
= 11760 5
imp 11765 89
all 11766
imp 11767 89
imp 108 11768
imp 11764 11769
all 11770
spec 125 9556 1104
spec 11771 6 11772
spec 11759 9588 11773
= 9556 6
imp 9560 11757
spec 110 9556 1104
spec 11776 6 11777
subst 11376 6 7117 9577 11378
subst 9560 7117 6 11779 9557
mp 11775 11778 11780
mp 11748 11774 11781
= 7 9556
imp 11783 89
all 11784
imp 11785 89
= 722 168
imp 11787 89
all 11788
imp 11789 89
imp 186 2711
imp 11790 11791
spec 2720 193 2721
spec 11792 9588 11793
mp 173 11794 1104
= 193 9588
imp 9587 186
spec 110 193 1104
spec 11797 9588 11798
subst 9591 9588 216 9590 9605
subst 9587 216 9588 11800 9607
mp 11796 11799 11801
mp 11786 11795 11802
mp 11744 11782 11803
mp 11731 11740 11804
intro 11805
gen 11806
gen 11807
mp 328 11726 11808
intro 11809
= 7455 406
imp 11811 89
all 11812
imp 11813 89
* 112 64
= 11815 69
spec 11812 64 1104
* 127 7607
= 11818 1
* 313 5
* 7806 17
= 11821 3126
refl 11820
law 11823
subst 11822 313 17 1104 11824
= 1 11821
spec 8314 1 8315
spec 7841 5 11827
subst 11826 11820 11815 11828 11824
subst 11819 11820 69 11825 11829
mp 11816 11817 11830
intro 11831
mp 11814 1104 11832
intro 11833
gen 11834
mp 316 1104 11835
intro 11836
dne 11837
intro 11838
gen 11839
gen 11840
gen 11841
mp 325 11810 11842
intro 11843
+ 9116 1
= 11845 69
imp 11846 89
all 11847
imp 11848 89
= 216 9116
imp 11850 89
all 11851
imp 11852 89
= 11845 5
imp 11854 89
all 11855
imp 11856 89
imp 11857 220
imp 11853 11858
spec 11482 9116 11483
spec 11859 59 11860
= 51 9116
= 51 1
imp 11863 220
spec 110 51 1104
spec 11864 9116 11865
= 1 9116
refl 9116
law 11868
subst 11867 9116 51 9131 11869
mp 11862 11866 11870
mp 11853 11861 11871
= 11845 148
imp 11873 89
all 11874
imp 11875 89
imp 220 11876
imp 550 11877
= 6488 7806
imp 11879 89
all 11880
imp 11881 89
imp 108 11882
imp 417 11883
all 11884
spec 6503 5 6504
spec 11885 51 11886
spec 11878 1 11887
mp 304 11888 1104
mp 220 11889 1104
mp 11849 11872 11890
intro 11891
intro 11892
gen 11893
gen 11894
mp 312 11844 11895
intro 11896
imp 97 299
spec 175 0 1104
spec 11898 1 11899
mp 97 11900 8593
gen 11901
mp 300 11897 11902
intro 11903
= 51 232
imp 11905 89
all 11906
imp 11907 89
imp 11908 89
imp 230 11909
imp 11910 89
= 51 251
imp 11912 89
all 11913
imp 11914 89
imp 11915 89
imp 249 11916
imp 11917 89
s 8102
+ 11919 1
= 11920 265
imp 11921 89
all 11922
imp 11923 89
+ 270 8102
= 51 11925
imp 11926 89
all 11927
imp 11928 89
imp 11929 89
imp 11924 11930
imp 11931 89
imp 11918 11932
imp 243 11933
all 11934
all 11935
imp 11911 89
imp 11936 11937
imp 11938 89
imp 11939 89
imp 11911 11940
imp 11941 89
imp 11942 89
all 11943
imp 11944 89
spec 292 51 1104
s 9116
= 224 11947
imp 11948 89
all 11949
imp 11950 89
* 1 11947
+ 11952 51
= 51 11953
imp 11954 89
all 11955
imp 11956 89
imp 11957 89
imp 11951 11958
imp 11959 89
* 168 51
s 11961
= 7 11962
imp 11963 89
all 11964
imp 11965 89
* 1 11962
+ 11967 5
= 51 11968
imp 11969 89
all 11970
imp 11971 89
imp 11972 89
imp 11966 11973
imp 11974 89
s 1093
+ 11976 1
* 263 51
s 11978
= 11977 11979
imp 11980 89
all 11981
imp 11982 89
* 1 11979
+ 11984 1093
= 51 11985
imp 11986 89
all 11987
imp 11988 89
imp 11989 89
imp 11983 11990
imp 11991 89
imp 11975 11992
imp 243 11993
all 11994
all 11995
imp 11960 89
imp 11996 11997
imp 11998 89
imp 11999 89
imp 11960 12000
imp 12001 89
spec 11943 51 1104
+ 223 0
= 12004 11947
spec 11949 0 1104
= 12004 1
+ 51 51
= 1 11947
= 11947 1
= 1 12008
= 12008 1
+ 51 0
s 12013
= 12014 193
add0 51
law 12016
refl 12014
law 12018
subst 12015 12013 51 12017 12019
addS 51 0
law 12021
subst 12012 12014 223 12020 12022
refl 12008
law 12024
subst 12011 12008 223 12023 12025
= 11947 193
refl 11947
law 12028
subst 12027 9116 51 9131 12029
subst 12010 223 12008 12026 12030
subst 12009 11947 12008 12031 12029
+ 12008 0
add0 12008
law 12034
= 12004 9593
refl 12004
law 12037
subst 12036 223 12008 12026 12038
subst 12007 12033 12008 12035 12039
subst 12007 12008 11947 12032 12040
mp 12005 12006 12041
intro 12042
mp 11951 1104 12043
* 0 11947
+ 12045 51
= 51 12046
spec 11955 0 1104
= 1 12046
= 12046 1
+ 0 51
spec 3 51 1104
= 12046 9588
= 12045 1
* 0 12008
spec 49 12008 1104
= 12045 48
refl 12045
law 12058
subst 12057 11947 12008 12031 12059
subst 12054 12055 0 12056 12060
refl 12046
law 12062
subst 12053 12045 0 12061 12063
subst 12050 12051 51 12052 12064
subst 12049 12046 51 12065 12063
mp 12047 12048 12066
intro 12067
mp 11957 12044 12068
intro 12069
mp 11960 1104 12070
mp 11996 1104 4903
mp 11960 12072 12070
intro 12073
mp 11999 12071 12074
intro 12075
mp 12002 12003 12076
intro 12077
mp 11945 11946 12078
intro 12079
gen 12080
mp 295 11904 12081
intro 12082
spec 198 1 1104
= 0 1
imp 12085 89
imp 220 12086
spec 189 0 1104
spec 12087 1 12088
mp 220 12089 1104
subst 2159 1 0 1104 2179
mp 12085 12090 12091
intro 12092
mp 192 12084 12093
intro 12094
gen 12095
mp 222 12083 12096
intro 12097
spec 2720 1 2721
spec 8587 5 12099
spec 3761 1 3762
mp 108 12101 1104
mp 187 12102 1104
mp 186 12100 12103
mp 204 12104 1104
mp 4884 4885 12105
intro 12106
dne 12107
intro 12108
intro 12109
gen 12110
gen 12111
mp 215 12098 12112
intro 12113
mp 192 12084 1104
= 619 112
imp 12116 89
all 12117
imp 12118 89
spec 12117 1 1104
+ 618 5
= 12121 1
= 1 133
refl 135
law 12124
subst 12123 135 17 1104 12125
subst 1303 17 135 12126 1543
= 12121 128
+ 51 4640
+ 112 193
+ 127 6
= 1 12131
= 12131 1
+ 112 216
+ 127 7117
= 12135 1
+ 51 113
+ 51 4446
= 12138 216
spec 7353 1 7354
refl 12137
law 12141
subst 12139 113 4640 12140 12142
+ 127 216
+ 51 128
= 12144 12145
spec 7365 51 7366
spec 12146 1 12147
subst 12136 12137 12129 12143 12148
= 12131 128
refl 12130
law 12151
subst 12150 193 216 9607 12152
subst 12133 12134 12129 12149 12153
subst 12132 12130 12129 12154 12152
+ 7750 1
+ 7098 5
= 12157 1
+ 7098 1
= 12159 12145
spec 8991 112 8992
spec 12160 1 12161
subst 12158 12137 12129 12143 12162
= 12121 13
refl 722
law 12165
subst 12164 358 7750 7976 12166
subst 12122 12156 12129 12163 12167
subst 12122 12129 12130 12155 12168
subst 12128 193 5 10360 12169
subst 12122 135 17 12127 12170
mp 8582 12120 12171
intro 12172
mp 12119 1104 12173
intro 12174
gen 12175
mp 196 12115 12176
intro 12177
dne 12178
mp 8585 1104 12179
intro 12180
= 112 113
= 1 7962
refl 9563
law 12184
subst 12183 9563 17 9977 12185
subst 12182 0 1 12091 12186
subst 3002 25 5 1104 12187
mp 37 1104 12188
intro 12189
dne 12190
mp 8585 1104 12191
intro 12192
mp 192 12181 12193
intro 12194
dne 12195
mp 8585 1104 12196
intro 12197
gen 12198
mp 107 1104 12199
intro 12200
dne 12201
intro 12202
intro 12203
gen 12204
gen 12205
mp 211 12114 12206
intro 12207
imp 186 89
= 8 168
imp 12210 89
all 12211
imp 12212 89
imp 12209 12213
all 12214
imp 206 12215
all 12216
imp 97 89
imp 12218 11448
all 12219
ind 206
mp 97 1104 8593
intro 12222
dne 12223
intro 12224
gen 12225
mp 12220 12221 12226
= 25 358
imp 12228 89
all 12229
imp 12230 89
spec 175 1 1104
spec 174 17 12232
imp 11509 421
spec 12234 1 1104
= 619 6
imp 12236 89
all 12237
imp 12238 89
imp 692 12239
spec 175 17 1104
spec 12240 1 12241
mp 121 12242 1104
subst 1183 193 5 10360 12243
mp 8585 1104 12244
intro 12245
mp 347 12235 12246
mp 339 12233 12247
subst 11505 193 5 10360 12248
mp 12231 1104 12249
intro 12250
gen 12251
mp 196 12115 12252
intro 12253
dne 12254
mp 12213 1104 12255
intro 12256
spec 97 6 1104
subst 11431 0 1 12091 12258
mp 12213 1104 12259
intro 12260
mp 192 12257 12261
intro 12262
dne 12263
intro 12264
gen 12265
intro 12266
gen 12267
mp 12217 12227 12268
mp 207 12208 12269
intro 12270
= 193 0
imp 12272 89
= 6 193
imp 12274 89
all 12275
imp 12276 89
imp 12273 12277
imp 198 12278
all 12279
= 0 0
imp 12281 89
= 0 193
imp 12283 89
all 12284
imp 12285 89
imp 12282 12286
ind 198
refl 0
law 12289
mp 12281 1104 12290
intro 12291
dne 12292
intro 12293
mp 12287 12288 12294
= 193 193
spec 12275 1 1104
refl 193
law 12298
mp 12296 12297 12299
intro 12300
intro 12301
intro 12302
gen 12303
mp 12280 12295 12304
mp 199 12271 12305
intro 12306
mp 186 12100 1104
spec 110 1 1104
spec 109 5 12309
subst 3796 5 1 1104 3798
mp 2159 12310 12311
mp 204 12308 12312
mp 4884 4885 12313
intro 12314
intro 12315
gen 12316
gen 12317
mp 190 12307 12318
intro 12319
nz 1
law 12321
+ 5 193
= 12323 9561
+ 1 6
= 12325 9593
= 6 0
imp 12326 12327
+ 1 168
= 12329 13
= 168 5
imp 12330 12331
all 12332
spec 46 193 1104
spec 12333 0 12334
spec 12328 5 12335
+ 17 6
= 12337 1
= 1 9563
refl 9561
law 12340
subst 12339 9561 5 9567 12341
subst 9539 5 9561 12342 1104
+ 17 7117
= 12344 1
+ 17 216
= 12346 9549
spec 7207 51 7208
spec 12347 1 12348
subst 12345 8441 9536 9547 12349
= 12337 25
refl 12323
law 12352
subst 12351 193 216 9607 12353
subst 12338 8440 9536 12350 12354
subst 12338 9536 7 9582 12355
subst 12338 7 9561 12343 12356
mp 12324 12336 12357
mp 12272 12322 12358
mp 89 1104 12359
intro 12360
gen 12361
mp 179 1104 12362
intro 12363
dne 12364
intro 12365
gen 12366
mp 182 12320 12367
intro 12368
spec 11788 1 1104
+ 358 5
= 12371 193
= 1 135
refl 25
law 12374
subst 12373 25 5 1104 12375
subst 3796 5 25 12376 3798
= 12371 1
+ 51 42
s 25
s 135
= 1 12381
= 12381 1
+ 42 51
+ 5 112
+ 12385 51
= 12386 1
+ 1 9540
spec 8442 17 8444
+ 1 9558
+ 5 7958
= 12391 8
refl 12390
law 12393
subst 12392 9558 9540 9972 12394
+ 12385 1
= 12396 7205
spec 22 17 6900
spec 12397 51 12398
subst 12387 12390 12388 12395 12399
subst 12387 12388 12379 12389 12400
s 42
= 1 12386
+ 42 0
s 12404
+ 12385 0
s 12406
= 12407 193
add0 42
law 12409
refl 12405
law 12411
subst 12408 12404 42 12410 12412
addS 42 0
law 12414
subst 12387 12405 12402 12413 12415
refl 12384
law 12417
subst 12403 12384 12402 12416 12418
= 12381 193
spec 4641 1 4642
refl 12380
law 12422
subst 12420 25 42 12421 12423
subst 12383 12402 12384 12419 12424
subst 12383 12384 12379 12401 12425
subst 12382 12380 12379 12426 12423
+ 7750 5
= 12428 1
+ 51 135
= 12430 216
refl 9549
law 12432
subst 12431 25 42 12421 12433
= 12156 12137
spec 8991 17 8992
spec 12435 1 12436
subst 12429 9549 12379 12434 12437
= 12371 13
refl 169
law 12440
subst 12439 168 9540 9987 12441
subst 12378 9548 12379 12438 12442
subst 12378 12379 12380 12427 12443
subst 12372 25 5 12377 12444
mp 170 12370 12445
intro 12446
mp 11790 1104 12447
intro 12448
gen 12449
mp 107 1104 12450
intro 12451
dne 12452
intro 12453
gen 12454
gen 12455
mp 176 12369 12456
intro 12457
spec 130 1 1104
+ 113 5
= 12460 18
= 7674 113
= 4446 112
imp 12462 12463
= 4322 8
= 4321 5
imp 12465 12466
all 12467
spec 40 113 1104
spec 12468 17 12469
spec 12464 5 12470
+ 4446 17
= 12472 1
+ 1 12385
+ 133 5
= 1 12475
= 12475 1
+ 17 127
+ 12478 5
= 12479 1
+ 5 4640
spec 32 112 7223
+ 17 4446
= 12483 25
refl 7205
law 12485
subst 12484 113 4640 12140 12486
+ 12478 1
+ 17 128
= 12488 12489
spec 6858 112 6859
spec 12490 1 12491
subst 12480 7205 12481 12487 12492
subst 12480 12481 12474 12482 12493
= 12475 13
spec 7353 5 7354
refl 159
law 12497
subst 12495 135 12385 12496 12498
subst 12477 12396 12474 12494 12499
subst 12476 159 12474 12500 12498
+ 4640 5
+ 5 127
+ 12503 17
= 12504 1
+ 1 135
+ 5 133
= 12507 8
refl 12506
law 12509
subst 12508 135 12385 12496 12510
+ 12503 1
= 12512 7374
spec 22 112 6900
spec 12513 5 12514
subst 12505 12506 12474 12511 12515
= 12472 42
refl 12460
law 12518
subst 12517 113 4640 12140 12519
subst 12473 12502 12474 12516 12520
subst 12473 12474 159 12501 12521
subst 12473 159 18 1104 12522
mp 12461 12471 12523
mp 114 12459 12524
intro 12525
mp 132 1104 12526
intro 12527
gen 12528
mp 162 1104 12529
intro 12530
dne 12531
intro 12532
gen 12533
gen 12534
gen 12535
mp 167 12458 12536
intro 12537
* 259 112
+ 12539 1
= 12540 146
imp 12541 89
all 12542
imp 12543 89
* 569 127
+ 12545 1
= 12546 12539
imp 12547 89
all 12548
imp 12549 89
+ 1093 7455
+ 12539 12551
= 12552 146
spec 12548 12551 1104
+ 3282 64
+ 12545 12555
= 12556 1015
= 1 6749
refl 532
law 12559
subst 12558 532 127 1104 12560
subst 5679 127 532 12561 5681
* 6749 5
+ 3282 12563
+ 12545 12564
* 6749 1
= 12565 12566
= 1 4446
refl 113
law 12569
subst 12568 113 17 1104 12570
subst 1303 17 113 12571 1543
= 12565 1
+ 1093 854
+ 1302 12574
+ 64 12575
* 532 113
* 6749 4446
= 1 12578
= 12578 1
+ 5 259
* 12581 4640
+ 17 569
* 12583 12503
= 12584 1
+ 64 1093
+ 1302 854
+ 12586 12587
+ 7607 3282
+ 894 1850
+ 12589 12590
= 12591 1
+ 1093 12587
+ 64 12593
+ 3282 12590
+ 7607 12595
= 12596 7625
+ 3282 1545
+ 894 8976
= 12598 12599
spec 10031 1302 10032
spec 12600 854 12601
refl 12594
law 12603
subst 12597 12593 12575 12602 12604
+ 12589 1
+ 7607 8976
= 12606 12607
spec 7741 1093 7742
spec 12608 12587 12609
subst 12592 12594 12576 12605 12610
* 5 4640
* 259 4640
+ 12612 12613
* 17 12503
* 569 12503
+ 12615 12616
= 12617 1
+ 12586 12613
+ 12589 12616
= 12620 12606
= 12616 1
+ 7114 12539
+ 1630 12545
= 12624 1
+ 1302 12539
+ 894 12545
= 12627 1545
spec 1819 112 1820
refl 12626
law 12630
subst 12628 12539 854 12629 12631
+ 1 12545
= 12624 12633
refl 12623
law 12635
subst 12634 7114 1302 7438 12636
subst 12625 12626 12587 12632 12637
* 569 8
+ 1630 1817
= 12639 12640
* 576 8
+ 1642 10175
= 12642 12643
all 12644
spec 74 259 1104
spec 12645 1 12646
spec 12641 112 12647
subst 12622 12623 12587 12638 12648
refl 12619
law 12650
subst 12621 12613 12587 12649 12651
+ 1 12616
= 12617 12653
= 12615 1
+ 59 1093
+ 69 3282
= 12657 9851
refl 12656
law 12659
subst 12658 59 64 9036 12660
spec 6967 1 6968
spec 72 112 12662
subst 12655 12656 12586 12661 12663
refl 12614
law 12665
subst 12654 12612 12586 12664 12666
subst 12618 12619 12588 12652 12667
* 12583 1
+ 70 1817
= 12669 12670
* 135 1
+ 313 59
= 12672 12673
all 12674
spec 80 5 1104
spec 12675 259 12676
spec 12671 4640 12677
subst 12585 12614 12588 12668 12678
subst 12585 12588 12576 12611 12679
* 12581 113
* 12583 4446
= 12682 12669
refl 12681
law 12684
subst 12683 113 4640 12140 12685
* 1 4446
= 12578 12687
spec 7060 5 7061
refl 12577
law 12690
subst 12688 532 12581 12689 12691
subst 12580 12681 12582 12686 12692
subst 12580 12582 12576 12680 12693
subst 12579 12577 12576 12694 12691
+ 1302 1093
+ 64 12696
+ 854 12697
+ 894 3282
+ 7607 12699
+ 1850 12700
= 12701 1
+ 854 12696
+ 64 12703
+ 1850 12699
+ 7607 12705
= 12706 7625
= 12705 1
+ 854 1093
+ 1302 12709
+ 1850 3282
+ 894 12711
= 12712 1545
+ 1850 1
+ 1 1850
= 12714 12715
spec 15 854 1104
spec 12716 1093 12717
refl 12710
law 12719
subst 12713 12709 12574 12718 12720
+ 1850 1545
+ 894 12714
= 12722 12723
+ 3217 8
+ 3217 1
+ 5 12726
= 12725 12727
all 12728
spec 34 854 1104
spec 12729 1302 12730
spec 12724 1093 12731
subst 12708 12710 12575 12721 12732
refl 12704
law 12734
subst 12707 12703 12575 12733 12735
+ 1850 7625
+ 7607 12714
= 12737 12738
spec 12729 64 12730
spec 12739 12696 12740
subst 12702 12704 12576 12736 12741
* 532 1
+ 1093 12743
+ 854 12744
+ 1850 12564
= 12746 12714
= 12564 1
+ 64 1302
+ 1093 12749
+ 7607 894
+ 3282 12751
= 12752 1
+ 1093 1302
+ 64 12754
+ 3282 894
+ 7607 12756
= 12757 7625
spec 9852 1302 9853
refl 12755
law 12760
subst 12758 12754 12696 12759 12761
+ 3282 7625
= 12763 12607
spec 10031 64 10032
spec 12764 1302 12765
subst 12753 12755 12697 12762 12766
= 12564 8976
= 12563 1
* 12581 1
* 12583 5
= 12771 1
+ 59 7114
+ 69 1630
= 12774 1
+ 64 7114
+ 7607 1630
= 12777 7625
refl 12776
law 12779
subst 12778 7114 1302 7438 12780
= 12774 7442
refl 12773
law 12783
subst 12782 59 64 9036 12784
subst 12775 12776 12749 12781 12785
spec 12671 1 12677
subst 12772 12773 12749 12786 12787
= 12563 64
refl 12743
law 12790
subst 12789 532 12581 12689 12791
subst 12769 12770 12749 12788 12792
refl 12744
law 12794
subst 12768 12743 12749 12793 12795
subst 12748 12750 12697 12767 12796
refl 12745
law 12798
subst 12747 12744 12697 12797 12799
+ 1 12564
= 12565 12801
+ 12539 12744
refl 12803
law 12804
subst 12802 12539 854 12629 12805
subst 12573 12745 12698 12800 12806
subst 12573 12698 12576 12742 12807
subst 12573 12576 12577 12695 12808
subst 12567 113 17 12572 12809
subst 12557 532 127 12562 12810
mp 12553 12554 12811
intro 12812
mp 12550 1104 12813
intro 12814
gen 12815
mp 116 1104 12816
intro 12817
dne 12818
mp 12544 1104 12819
intro 12820
gen 12821
mp 131 1104 12822
intro 12823
dne 12824
intro 12825
intro 12826
gen 12827
gen 12828
gen 12829
gen 12830
mp 158 12538 12831
intro 12832
+ 259 112
+ 12834 1
= 12835 133
imp 12836 89
all 12837
imp 12838 89
+ 569 127
+ 12840 1
= 12841 12834
imp 12842 89
all 12843
imp 12844 89
+ 12834 8
= 12846 133
spec 12843 8 1104
+ 12840 18
= 12849 4640
+ 6749 1
= 12849 12851
= 12849 1
+ 112 259
+ 5 12854
+ 1 12855
+ 532 113
+ 6749 4446
= 1 12858
= 12858 1
+ 12581 4640
+ 12583 12503
= 12862 1
+ 1 12854
+ 5 12864
spec 32 12854 7223
+ 259 4640
+ 5 12867
+ 569 12503
+ 17 12869
= 12870 25
= 12869 1
+ 1 12834
+ 5 12840
= 12874 8
spec 7060 112 7061
refl 12873
law 12877
subst 12875 12834 12854 12876 12878
+ 569 8
+ 5 1616
= 12880 12881
+ 576 8
+ 5 1625
= 12883 12884
all 12885
spec 34 259 1104
spec 12886 1 12887
spec 12882 112 12888
subst 12872 12873 12864 12879 12889
refl 12868
law 12891
subst 12871 12867 12864 12890 12892
+ 12583 1
+ 17 1616
= 12894 12895
spec 6858 259 6859
spec 12896 4640 12897
subst 12863 12868 12865 12893 12898
subst 12863 12865 12856 12866 12899
+ 12581 113
+ 12583 4446
= 12902 12894
refl 12901
law 12904
subst 12903 113 4640 12140 12905
+ 1 4446
= 12858 12907
refl 12857
law 12909
subst 12908 532 12581 12689 12910
subst 12860 12901 12861 12906 12911
subst 12860 12861 12856 12900 12912
subst 12859 12857 12856 12913 12910
+ 12854 13
+ 127 569
+ 12916 6909
= 12917 1
+ 1 12581
+ 112 12919
+ 5 12583
+ 127 12921
= 12922 1
+ 112 12581
+ 1 12924
+ 127 12583
+ 5 12926
= 12927 8
+ 127 25
= 12929 12489
spec 7365 5 7366
spec 12930 259 12931
refl 12925
law 12933
subst 12928 12924 12855 12932 12934
spec 7375 12581 7376
subst 12923 12925 12856 12935 12936
+ 259 13
+ 112 12938
+ 569 6909
+ 127 12940
= 12941 128
= 12940 1
+ 1 532
+ 5 6749
= 12945 8
refl 12944
law 12947
subst 12946 532 12581 12689 12948
spec 12882 5 12888
subst 12943 12944 12919 12949 12950
refl 12939
law 12952
subst 12942 12938 12919 12951 12953
+ 12916 1
+ 127 1616
= 12955 12956
+ 532 1
= 12958 7362
all 12959
spec 23 112 1104
spec 12960 259 12961
spec 12957 13 12962
subst 12918 12939 12920 12954 12963
subst 12918 12920 12856 12937 12964
+ 12854 8
+ 12916 18
= 12967 12955
refl 12966
law 12969
subst 12968 8 13 7165 12970
+ 1 18
= 12849 12972
refl 12846
law 12974
subst 12973 12834 12854 12876 12975
subst 12853 12966 12915 12971 12976
subst 12853 12915 12856 12965 12977
subst 12853 12856 12857 12914 12978
subst 12852 113 17 12572 12979
subst 12850 532 127 12562 12980
mp 12847 12848 12981
intro 12982
mp 12845 1104 12983
intro 12984
gen 12985
mp 116 1104 12986
intro 12987
dne 12988
mp 12839 1104 12989
intro 12990
gen 12991
mp 131 1104 12992
intro 12993
dne 12994
intro 12995
intro 12996
gen 12997
gen 12998
gen 12999
gen 13000
mp 145 12833 13001
intro 13002
= 7373 17
spec 11702 8 1104
+ 259 18
= 13006 1
= 13006 13
= 1 4321
subst 13009 4446 112 1104 4453
subst 1801 112 4446 13010 1803
+ 1 12503
+ 4321 5
= 1 13013
= 13013 1
+ 4637 5
= 13016 1
+ 5 5712
spec 32 127 7223
+ 17 532
= 13020 25
spec 7130 1 7131
refl 7374
law 13023
subst 13021 128 5712 13022 13024
+ 4637 1
+ 17 4371
= 13026 13027
spec 6858 127 6859
spec 13028 1 13029
subst 13017 7374 13018 13025 13030
subst 13017 13018 13012 13019 13031
= 13013 13
spec 7130 5 7131
refl 7674
law 13035
subst 13033 4446 12503 13034 13036
subst 13015 12512 13012 13032 13037
subst 13014 7674 13012 13038 13036
+ 127 13
+ 259 6909
= 13041 1
+ 5 4321
= 13043 8
refl 12907
law 13045
subst 13044 4446 12503 13034 13046
all 12882
spec 34 127 1104
spec 13048 1 13049
spec 7364 5 13050
subst 13042 12907 13012 13047 13051
= 13006 4371
refl 7373
law 13054
subst 13053 8 13 7165 13055
subst 13007 13040 13012 13052 13056
subst 13007 13012 7674 13039 13057
subst 13008 4446 112 13011 13058
subst 13007 113 17 12572 13059
mp 13004 13005 13060
intro 13061
mp 11704 1104 13062
intro 13063
gen 13064
mp 116 1104 13065
intro 13066
dne 13067
mp 6416 1104 13068
intro 13069
gen 13070
mp 116 1104 13071
intro 13072
dne 13073
intro 13074
intro 13075
gen 13076
gen 13077
gen 13078
mp 126 13003 13079
intro 13080
= 9561 1
spec 106 0 1104
= 9563 1
subst 13084 5 1 1104 9567
mp 13082 13083 13085
intro 13086
intro 13087
gen 13088
gen 13089
mp 111 13081 13090
intro 13091
= 9588 193
spec 100 51 1104
= 1 6
subst 13095 193 216 9607 12299
subst 9592 216 193 13096 9590
mp 13093 13094 13097
intro 13098
gen 13099
mp 103 13092 13100
intro 13101
spec 95 1 1104
spec 3 1 1104
mp 3 13103 13104
intro 13105
gen 13106
mp 98 13102 13107
intro 13108
= 9593 1
spec 90 0 1104
mp 13110 13111 9597
intro 13112
gen 13113
mp 93 13109 13114
intro 13115
* 69 193
* 5 193
* 17 13118
= 13117 13119
imp 84 13120
all 13121
* 59 0
* 1 0
* 5 13124
= 13123 13125
ind 84
* 69 0
= 13128 1
* 5 0
* 17 0
= 13131 70
= 1 13130
mul0 1
law 13134
refl 13124
law 13136
subst 13133 13124 0 13135 13137
refl 13130
law 13139
subst 13132 0 13124 13138 13140
= 1 13131
mul0 5
law 13143
subst 13142 13130 0 13144 13140
subst 12085 13130 13125 13141 13145
mul0 59
law 13147
subst 13129 0 13125 13146 13148
mp 13126 13127 13149
* 406 6
= 13151 1
+ 82 69
* 406 5
+ 13154 406
= 13155 1
+ 83 69
+ 10282 406
= 13158 1
+ 59 5
* 17 13160
+ 69 17
* 112 13162
= 13163 313
* 17 6
= 1 13165
mulS 5 1
law 13167
refl 13118
law 13169
subst 13166 13118 13160 13168 13170
refl 13161
law 13172
subst 13164 13160 13118 13171 13173
= 1 13163
+ 69 1
* 112 13176
+ 10282 313
= 13177 13178
spec 7809 59 7810
spec 13179 5 13180
subst 13175 13161 13157 13181 13173
subst 13159 13161 13119 13174 13182
= 13155 9341
refl 13153
law 13185
subst 13184 82 83 1104 13186
subst 13156 13157 13119 13183 13187
mulS 69 1
law 13189
subst 13152 13153 13119 13188 13190
intro 13191
gen 13192
mp 13122 13150 13193
gen 13194
gen 13195
mp 87 13116 13196
intro 13197
+ 112 17
* 13199 5
= 13200 1
* 1 18
* 5 13199
= 13203 1
+ 3126 64
+ 1093 7607
= 13206 1
+ 70 64
+ 148 7607
+ 148 1
= 13209 13210
spec 66 1 1104
spec 65 5 13212
refl 13208
law 13214
subst 13211 64 59 13213 13215
+ 1 7607
= 13206 13217
spec 65 17 13212
refl 13205
law 13220
subst 13218 3126 70 13219 13221
subst 13207 13208 77 13216 13222
* 5 113
+ 1093 59
= 13224 13225
spec 73 17 7004
spec 13226 5 13227
subst 13204 13205 77 13223 13228
* 13199 1
* 1 13199
= 13230 13231
spec 66 18 1104
spec 13232 1 13233
subst 13201 13202 77 13229 13234
gen 13235
gen 13236
gen 13237
mp 81 13198 13238
intro 13239
* 17 12323
* 17 193
+ 69 13242
= 13241 13243
imp 72 13244
all 13245
* 5 9593
+ 59 13130
= 13247 13248
ind 72
* 17 9561
= 13251 1
= 69 1
+ 59 0
+ 69 0
= 13255 13176
refl 13254
law 13257
subst 13256 0 13130 13145 13258
= 1 13255
add0 59
law 13261
subst 13260 13254 59 13262 13258
subst 13253 13254 13248 13259 13263
= 13251 70
refl 13247
law 13266
subst 13265 9593 1 9597 13267
subst 13252 59 13248 13264 13268
mp 13249 13250 13269
* 112 12337
= 13271 1
* 17 9
s 18
* 112 13274
= 13275 1
+ 68 17
* 112 18
+ 13278 112
= 13279 1
+ 71 17
+ 406 148
+ 13282 112
= 13283 1
+ 70 17
+ 69 13285
+ 148 112
+ 406 13287
= 13288 1641
* 112 6
= 1 13290
mulS 17 1
law 13292
refl 13242
law 13294
subst 13291 13242 13285 13293 13295
refl 13286
law 13297
subst 13289 13285 13242 13296 13298
+ 13282 1
+ 406 13210
= 13300 13301
+ 7579 5
+ 13303 1
+ 7579 8
= 13304 13305
all 13306
spec 23 69 1104
spec 13307 70 13308
spec 13302 17 13309
subst 13284 13286 13243 13299 13310
= 13279 4640
refl 13277
law 13313
subst 13312 68 71 1104 13314
subst 13280 13281 13243 13311 13315
mulS 17 8
law 13317
subst 13276 13277 13243 13316 13318
= 13271 313
addS 5 1
law 13321
refl 13241
law 13323
subst 13320 12323 9 13322 13324
subst 13272 13273 13243 13319 13325
intro 13326
gen 13327
mp 13246 13270 13328
gen 13329
gen 13330
mp 75 13240 13331
intro 13332
= 13118 11133
imp 65 13334
all 13335
= 13124 48
ind 65
= 13130 1
* 0 5
= 1 13340
spec 49 1 1104
refl 48
law 13343
subst 13341 48 0 13342 13344
subst 13339 0 48 13345 13135
mp 13337 13338 13346
= 13165 1
= 13162 1
+ 64 5
* 6 17
= 1 13351
spec 62 1 1104
spec 61 5 13353
refl 11133
law 13355
subst 13352 11133 13350 13354 13356
= 13162 42
refl 13160
law 13359
subst 13358 59 64 1104 13360
subst 13349 13350 11133 13357 13361
subst 13348 13160 11133 13362 13168
intro 13363
gen 13364
mp 13336 13347 13365
gen 13366
mp 67 13333 13367
intro 13368
* 6 193
+ 13118 193
= 13370 13371
imp 61 13372
all 13373
+ 13124 0
= 11257 13375
ind 61
= 11261 1
+ 13130 0
= 1 13379
add0 13124
law 13381
refl 13375
law 13383
subst 13380 13375 13124 13382 13384
subst 12085 13124 13375 13385 13138
subst 13378 0 13375 13386 11265
mp 13376 13377 13387
* 168 6
= 13389 1
+ 9816 168
= 13391 1
+ 60 6
+ 69 5
+ 13394 168
= 13395 1
+ 60 5
s 13397
+ 13394 17
s 13399
= 13400 1
+ 13160 1
s 13402
+ 13162 5
s 13404
= 13405 1
+ 13160 193
+ 13162 6
= 13408 12325
refl 13407
law 13410
subst 13409 13160 13118 13171 13411
= 1 13408
addS 13160 1
law 13414
subst 13413 13407 13403 13415 13411
subst 13406 13407 13371 13412 13416
= 13400 193
+ 13394 1
+ 13176 5
= 13419 13420
+ 502 1
+ 1641 5
= 13422 13423
all 13424
spec 29 59 1104
spec 13425 1 13426
spec 13421 5 13427
refl 13398
law 13429
subst 13418 13397 13402 13428 13430
subst 13401 13403 13371 13417 13431
addS 60 5
law 13433
subst 13396 13398 13371 13432 13434
= 13391 12329
subst 13436 58 60 1104 11385
subst 13392 13393 13371 13435 13437
mulS 6 1
law 13439
subst 13390 11383 13371 13438 13440
intro 13441
gen 13442
mp 13374 13388 13443
gen 13444
mp 63 13369 13445
intro 13446
* 51 193
= 13448 193
imp 56 13449
all 13450
* 51 0
= 13452 0
ind 56
mul0 51
law 13455
mp 13453 13454 13456
* 51 6
= 13458 1
+ 55 51
+ 225 51
= 13461 1
+ 55 0
s 13463
+ 225 0
s 13465
= 13466 1
s 55
= 226 193
refl 13468
law 13470
subst 13469 55 1 1104 13471
= 13466 193
add0 55
law 13474
refl 13464
law 13476
subst 13473 13463 55 13475 13477
subst 13467 13468 193 13472 13478
addS 55 0
law 13480
subst 13462 13464 193 13479 13481
mulS 51 1
law 13483
subst 13459 13460 193 13482 13484
intro 13485
gen 13486
mp 13451 13457 13487
mp 57 13447 13488
intro 13489
= 6951 1
+ 13124 1
+ 13130 5
= 13493 1
= 13493 13
refl 13492
law 13496
subst 13495 13124 0 13135 13497
subst 13494 2 1 13104 13498
mulS 1 0
law 13500
subst 13491 13492 1 13499 13501
gen 13502
mp 54 13490 13503
intro 13504
* 0 193
= 13506 0
imp 49 13507
all 13508
* 0 0
= 13510 0
ind 49
mul0 0
law 13513
mp 13511 13512 13514
* 0 6
= 13516 1
+ 48 0
+ 13340 0
= 13519 1
add0 48
law 13521
subst 13520 48 0 1104 13522
mulS 0 1
law 13524
subst 13517 13518 0 13523 13525
intro 13526
gen 13527
mp 13509 13515 13528
mp 50 13505 13529
intro 13530
= 113 25
imp 13532 2330
= 128 8
= 127 5
imp 13534 13535
all 13536
spec 40 17 1104
spec 13537 5 13538
spec 13533 1 13539
= 135 1
= 12385 1
spec 14 5 9589
subst 13542 13 8 13543 1104
subst 13541 42 8 13544 12421
mp 36 13540 13545
intro 13546
gen 13547
gen 13548
gen 13549
mp 47 13531 13550
intro 13551
+ 17 193
= 13553 12323
imp 13554 37
imp 38 13555
all 13556
= 9561 9593
imp 13558 104
ind 38
subst 13084 9593 1 9597 1104
subst 2158 9561 1 13561 12342
intro 13562
mp 13559 13560 13563
= 12380 9
inj 25 8
law 13566
+ 112 6
= 13568 1
subst 13569 12323 9 13322 1104
= 1 13568
addS 17 1
law 13572
refl 13553
law 13574
subst 13571 13553 12380 13573 13575
subst 12383 13553 9 13570 13576
mp 13565 13567 13577
mp 36 1104 13578
intro 13579
intro 13580
gen 13581
mp 13557 13564 13582
gen 13583
gen 13584
mp 41 13552 13585
intro 13586
+ 112 18
= 13588 1
+ 13199 5
= 13590 1
+ 6909 1
+ 17 112
+ 13593 1
= 13594 7652
spec 6858 17 6859
spec 13595 1 13596
= 13590 13
spec 4641 5 4642
refl 19
law 13600
subst 13598 18 6909 13599 13601
subst 13591 13592 31 13597 13602
= 1 13590
+ 13199 1
= 13605 7651
spec 7676 5 7677
spec 13606 1 13607
subst 13604 19 20 13608 13601
subst 13589 19 31 13603 13609
gen 13610
gen 13611
gen 13612
mp 35 13587 13613
intro 13614
+ 17 13
+ 135 17
= 1 13617
spec 7676 1 7677
spec 6857 5 13619
refl 26
law 13621
subst 13618 26 13616 13620 13622
= 13588 113
refl 20
law 13625
subst 13624 8 13 7165 13626
subst 13589 13616 26 13623 13627
subst 13591 20 26 13628 13608
gen 13629
gen 13630
gen 13631
mp 30 13615 13632
intro 13633
+ 18 193
+ 17 12323
= 13635 13636
imp 21 13637
all 13638
+ 8 0
+ 5 9593
= 13640 13641
ind 21
+ 18 0
= 13644 1
= 18 25
= 1 9561
refl 9593
law 13648
subst 13647 9593 1 9597 13649
refl 8
law 13651
subst 13646 1 9593 13650 13652
add0 8
law 13654
subst 13645 8 13641 13653 13655
mp 13642 13643 13656
+ 13199 6
= 13658 1
s 19
s 13590
= 13661 1
s 20
s 13588
= 13664 1
+ 17 9
+ 112 13274
= 13667 113
= 1 12337
subst 13669 12323 9 13322 12353
refl 13666
law 13671
subst 13668 9 12323 13670 13672
= 1 13667
addS 17 8
law 13675
subst 13674 13666 13663 13676 13672
subst 13665 13666 13636 13673 13677
= 13661 193
refl 13660
law 13680
subst 13679 19 20 1104 13681
subst 13662 13663 13636 13678 13682
addS 18 1
law 13684
subst 13659 13660 13636 13683 13685
intro 13686
gen 13687
mp 13639 13657 13688
gen 13689
gen 13690
mp 24 13634 13691
intro 13692
= 12323 9531
imp 14 13694
all 13695
= 9593 2
ind 14
+ 0 5
= 1 13699
refl 2
law 13701
subst 13700 2 1 13104 13702
subst 13082 1 2 13703 9597
mp 13697 13698 13704
= 13274 1
s 13
= 1 9534
spec 11 1 1104
spec 10 5 13709
subst 13708 9531 13707 13710 9609
= 13274 193
refl 9
law 13713
subst 13712 8 13 1104 13714
subst 13706 13707 9531 13711 13715
subst 12338 9 9531 13716 13322
intro 13717
gen 13718
mp 13696 13705 13719
gen 13720
mp 16 13693 13721
intro 13722
+ 6 193
s 12323
= 13724 13725
imp 10 13726
all 13727
+ 193 0
= 13729 9594
ind 10
+ 6 0
= 13732 1
subst 12274 1 9593 13650 12299
add0 193
law 13735
subst 13733 193 9594 13734 13736
mp 13730 13731 13737
+ 168 6
= 13739 1
s 7
s 9537
= 13742 1
s 9
s 13274
= 13745 193
refl 13744
law 13747
subst 13746 9 12323 13670 13748
= 13742 193
refl 13741
law 13751
subst 13750 7 9 1104 13752
subst 13743 13744 13725 13749 13753
addS 6 1
law 13755
subst 13740 13741 13725 13754 13756
intro 13757
gen 13758
mp 13728 13738 13759
gen 13760
mp 12 13723 13761
intro 13762
+ 0 193
= 13764 193
imp 3 13765
all 13766
+ 0 0
= 13768 0
ind 3
add0 0
law 13771
mp 13769 13770 13772
+ 0 6
= 13774 1
s 2
s 13699
= 13777 193
refl 13776
law 13779
subst 13778 2 1 1104 13780
addS 0 1
law 13782
subst 13775 13776 193 13781 13783
intro 13784
gen 13785
mp 13767 13773 13786
mp 4 13763 13787"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 4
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 4 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 6 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((n1 = 0) → False) → (((((n0 = 0) → ((((n1 = 0) → (n2 = 0)) → ((((n1 = 0) → False) → (n2 = (Nat.succ 0))) → False)) → False)) → (((((n0 = (Nat.succ 0)) → (n2 = n1)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((((n1 = 0) → (n2 = 0)) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n4) → False)) → False))) → ((((n1 = 0) → False) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (((Nat.succ n4) = n2) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n5 + n6) = n1) → False)) → False))))) → False)) → False)) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 + n4) = (n0 * n1)) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → (((n1 = 0) → False) → ((((n0 = 0) → (((n1 = 0) → (n2 = 0)) ∧ (((n1 = 0) → False) → (n2 = (Nat.succ 0))))) ∧ (((n0 = (Nat.succ 0)) → (n2 = n1)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → (((n1 = 0) → (n2 = 0)) ∧ ((∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, (((Nat.succ n1) + n5) = n4)))) ∧ (((n1 = 0) → False) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) ∧ (∀ n4 : Nat, (∀ n5 : Nat, (((Nat.succ n4) = n2) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) → (∃ n6 : Nat, ((n5 + n6) = n1))))))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 + n4) = (n0 * n1))))))))))) :=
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
