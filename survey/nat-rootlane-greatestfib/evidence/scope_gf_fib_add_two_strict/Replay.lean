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
  peanis_table% "v n4
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
z
s 10
+ 11 2
v n1
* 11 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n2
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
s 11
+ 30 2
* 30 13
s 32
= 31 33
imp 34 6
all 35
imp 36 6
* 2 33
+ 38 11
= 20 39
imp 40 6
all 41
imp 42 6
imp 43 6
imp 37 44
imp 45 6
s 4
s 47
+ 48 2
v n9
+ 50 30
= 49 51
imp 52 6
all 53
imp 54 6
s 20
+ 56 2
* 47 0
s 58
= 57 59
imp 60 6
all 61
imp 62 6
v n5
* 2 59
+ 65 20
= 64 66
imp 67 6
all 68
imp 69 6
imp 70 6
imp 63 71
imp 72 6
s 13
+ 74 2
* 48 0
s 76
= 75 77
imp 78 6
all 79
imp 80 6
* 2 77
+ 82 13
= 64 83
imp 84 6
all 85
imp 86 6
imp 87 6
imp 81 88
imp 89 6
+ 20 13
s 91
+ 92 2
s 48
* 94 0
s 95
= 93 96
imp 97 6
all 98
imp 99 6
* 2 96
+ 101 91
= 64 102
imp 103 6
all 104
imp 105 6
imp 106 6
imp 100 107
imp 108 6
imp 90 109
imp 73 110
imp 55 111
all 112
all 113
all 114
v n6
+ 116 30
s 117
* 118 13
s 119
= 3 120
imp 121 6
all 122
imp 123 6
* 2 120
+ 125 0
= 20 126
imp 127 6
all 128
imp 129 6
imp 130 6
imp 124 131
imp 132 6
imp 133 6
imp 115 134
imp 135 6
imp 136 6
imp 46 137
imp 138 6
imp 139 6
imp 29 140
imp 141 6
imp 142 6
all 143
imp 144 6
imp 145 6
all 146
imp 147 6
v n8
+ 149 30
= 49 150
imp 151 6
all 152
imp 153 6
imp 154 111
all 155
all 156
all 157
+ 47 2
+ 64 30
s 160
* 161 13
s 162
= 159 163
imp 164 6
all 165
imp 166 6
* 2 163
+ 168 4
= 20 169
imp 170 6
all 171
imp 172 6
imp 173 6
imp 167 174
imp 175 6
imp 176 6
imp 158 177
imp 178 6
imp 179 6
imp 46 180
imp 181 6
imp 182 6
imp 29 183
imp 184 6
imp 185 6
all 186
imp 187 6
imp 188 6
all 189
imp 190 6
= 57 13
imp 192 6
all 193
imp 194 6
imp 191 195
imp 148 196
imp 9 197
all 198
all 199
all 200
all 201"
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
* 51 5
s 217
= 216 218
imp 219 89
all 220
imp 221 89
* 1 218
+ 223 0
= 17 224
imp 225 89
all 226
imp 227 89
imp 228 89
imp 222 229
imp 230 89
s 51
+ 232 1
* 232 5
s 234
= 233 235
imp 236 89
all 237
imp 238 89
* 1 235
+ 240 51
= 17 241
imp 242 89
all 243
imp 244 89
imp 245 89
imp 239 246
imp 247 89
s 112
s 249
+ 250 1
= 251 0
imp 252 89
all 253
imp 254 89
* 249 127
s 256
= 169 257
imp 258 89
all 259
imp 260 89
v n5
* 1 257
+ 263 17
= 262 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 261 269
imp 270 89
* 250 127
s 272
= 7 273
imp 274 89
all 275
imp 276 89
* 1 273
+ 278 5
= 262 279
imp 280 89
all 281
imp 282 89
imp 283 89
imp 277 284
imp 285 89
s 18
+ 287 1
s 250
* 289 127
s 290
= 288 291
imp 292 89
all 293
imp 294 89
* 1 291
+ 296 18
= 262 297
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
imp 286 304
imp 271 305
imp 255 306
all 307
all 308
all 309
imp 231 89
imp 310 311
imp 312 89
imp 313 89
imp 248 314
imp 315 89
imp 316 89
imp 231 317
imp 318 89
imp 319 89
all 320
imp 321 89
imp 322 89
all 323
imp 324 89
= 216 6
imp 326 89
all 327
imp 328 89
all 329
= 251 51
imp 331 89
all 332
imp 333 89
imp 334 306
all 335
all 336
all 337
imp 248 89
imp 338 339
imp 340 89
imp 341 89
imp 248 342
imp 343 89
imp 344 89
imp 231 345
imp 346 89
imp 347 89
all 348
imp 349 89
imp 350 89
all 351
imp 352 89
= 7 249
imp 354 89
all 355
imp 356 89
* 249 1
+ 358 5
= 359 17
imp 360 89
all 361
imp 362 89
imp 363 89
imp 357 364
imp 365 89
imp 366 89
all 367
imp 368 89
all 369
all 370
* 168 112
s 372
= 7 373
imp 374 89
all 375
imp 376 89
* 373 1
+ 378 5
= 379 127
imp 380 89
all 381
imp 382 89
imp 383 89
imp 377 384
imp 385 89
* 1 373
+ 387 5
= 127 388
imp 389 89
all 390
imp 391 89
imp 392 89
imp 377 393
imp 394 89
imp 386 395
all 396
all 397
all 398
all 399
imp 395 89
all 401
imp 402 89
all 403
all 404
all 405
= 216 17
imp 407 89
all 408
imp 409 89
= 216 5
imp 411 89
all 412
imp 413 89
= 216 69
imp 415 89
all 416
imp 417 89
imp 414 418
imp 410 419
all 420
all 421
* 112 1
= 423 17
imp 424 89
all 425
imp 426 89
= 423 69
imp 428 89
all 429
imp 430 89
imp 427 431
all 432
all 433
all 434
imp 173 108
all 436
all 437
= 25 69
imp 439 89
all 440
imp 441 89
imp 414 442
all 443
all 444
= 8 112
imp 446 89
all 447
imp 448 89
= 59 17
imp 450 89
all 451
imp 452 89
imp 449 453
imp 414 454
all 455
imp 121 89
imp 456 457
imp 458 89
imp 459 89
imp 414 460
imp 461 89
imp 462 89
all 463
imp 464 89
all 465
all 466
imp 414 197
all 468
* 5 5
* 5 470
s 471
= 58 472
imp 473 89
all 474
imp 475 89
imp 414 476
all 477
* 112 17
* 479 59
* 148 70
= 480 481
all 482
all 483
all 484
all 485
= 216 127
imp 487 89
all 488
imp 489 89
= 8 127
imp 491 89
all 492
imp 493 89
= 59 262
imp 495 89
all 496
imp 497 89
imp 494 498
imp 414 499
all 500
= 25 112
imp 502 89
all 503
imp 504 89
= 7 17
imp 506 89
all 507
imp 508 89
* 168 262
s 510
* 511 5
* 249 262
s 513
* 514 1
s 515
= 512 516
imp 517 89
all 518
imp 519 89
imp 520 89
all 521
imp 522 89
imp 509 523
imp 505 524
imp 501 525
imp 490 526
all 527
all 528
all 529
all 530
s 70
* 5 532
+ 533 1
* 17 534
s 535
s 69
* 537 532
= 536 538
all 539
all 540
all 541
= 59 112
imp 543 89
all 544
imp 545 89
imp 204 546
imp 414 547
all 548
= 7 112
imp 550 89
all 551
imp 552 89
* 6 127
s 554
* 555 1
* 257 17
s 557
= 556 558
imp 559 89
all 560
imp 561 89
imp 553 562
all 563
imp 564 89
all 565
imp 566 89
imp 549 567
imp 410 568
all 569
all 570
s 358
+ 479 5
* 572 573
+ 17 574
* 1 573
+ 576 17
* 577 249
+ 578 5
= 575 579
all 580
all 581
all 582
all 583
* 257 1
= 585 5
imp 586 89
all 587
imp 588 89
+ 262 5
= 590 264
imp 591 89
all 592
imp 593 89
imp 594 89
imp 261 595
imp 596 89
imp 589 597
imp 271 598
all 599
all 600
all 601
all 602
all 603
= 216 112
imp 605 89
all 606
imp 607 89
= 59 127
imp 609 89
all 610
imp 611 89
imp 449 612
imp 414 613
all 614
= 5 264
imp 616 89
all 617
imp 618 89
imp 619 89
imp 261 620
imp 621 89
= 169 262
imp 623 89
all 624
imp 625 89
v n6
* 168 627
s 628
= 7 629
imp 630 89
all 631
imp 632 89
v n7
* 1 629
+ 635 5
= 634 636
imp 637 89
all 638
imp 639 89
imp 640 89
imp 633 641
imp 642 89
= 112 636
imp 644 89
all 645
imp 646 89
imp 647 89
imp 633 648
imp 649 89
imp 643 650
imp 626 651
all 652
all 653
imp 654 89
imp 622 655
imp 656 89
imp 657 89
all 658
imp 659 89
imp 449 660
imp 615 661
imp 608 662
all 663
all 664
all 665
all 666
imp 395 494
all 668
all 669
all 670
all 671
imp 200 509
all 673
all 674
s 127
+ 676 1
s 262
= 677 678
imp 679 89
all 680
imp 681 89
* 676 5
+ 683 112
= 684 262
* 676 1
+ 686 17
= 687 262
imp 688 204
imp 685 689
imp 682 690
all 691
all 692
all 693
all 694
all 695
all 696
= 169 249
imp 698 89
all 699
imp 700 89
+ 358 17
= 702 127
imp 703 89
all 704
imp 705 89
imp 706 89
imp 701 707
imp 708 89
= 359 127
imp 710 89
all 711
imp 712 89
imp 713 89
imp 357 714
imp 715 89
imp 716 104
imp 709 717
all 718
all 719
all 720
all 721
imp 395 386
all 723
all 724
all 725
all 726
= 7 257
imp 728 89
all 729
imp 730 89
+ 263 5
= 262 732
imp 733 89
all 734
imp 735 89
imp 736 89
imp 731 737
imp 738 89
imp 739 104
imp 271 740
all 741
all 742
all 743
all 744
all 745
= 128 5
imp 747 89
all 748
imp 749 89
* 168 127
s 751
= 7 752
imp 753 89
all 754
imp 755 89
* 1 752
+ 757 5
= 112 758
imp 759 89
all 760
imp 761 89
imp 762 89
imp 756 763
imp 764 89
imp 643 765
imp 626 766
all 767
all 768
imp 769 89
all 770
imp 771 89
imp 750 772
imp 456 773
imp 414 774
all 775
all 776
all 777
all 778
+ 249 1
s 683
= 780 781
imp 782 89
all 783
imp 784 89
* 1 781
+ 786 112
= 17 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 785 792
imp 793 89
= 169 627
imp 795 89
all 796
imp 797 89
* 168 634
s 799
= 7 800
imp 801 89
all 802
imp 803 89
v n8
* 1 800
+ 806 5
= 805 807
imp 808 89
all 809
imp 810 89
imp 811 89
imp 804 812
imp 813 89
imp 814 395
imp 798 815
all 816
all 817
imp 818 89
imp 794 819
imp 820 89
imp 821 89
all 822
imp 823 89
imp 824 89
all 825
imp 826 89
all 827
all 828
all 829
all 830
* 168 805
s 832
= 7 833
imp 834 89
all 835
imp 836 89
v n9
* 1 833
+ 839 5
= 838 840
imp 841 89
all 842
imp 843 89
imp 844 89
imp 837 845
imp 846 89
imp 847 643
imp 626 848
all 849
all 850
= 169 112
imp 852 89
all 853
imp 854 89
= 262 758
imp 856 89
all 857
imp 858 89
imp 859 89
imp 756 860
imp 861 89
imp 862 643
imp 855 863
imp 851 864
all 865
all 866
all 867
all 868
all 869
all 870
all 871
s 634
= 251 873
imp 874 89
all 875
imp 876 89
imp 877 306
all 878
all 879
all 880
s 676
* 882 5
s 883
= 780 884
imp 885 89
all 886
imp 887 89
* 1 884
+ 889 112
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
imp 248 901
imp 902 89
imp 903 89
imp 231 904
imp 905 89
imp 906 89
all 907
imp 908 89
imp 909 89
all 910
imp 911 89
= 251 805
imp 913 89
all 914
imp 915 89
imp 916 306
all 917
all 918
all 919
* 678 5
s 921
= 780 922
imp 923 89
all 924
imp 925 89
* 1 922
+ 927 112
= 17 928
imp 929 89
all 930
imp 931 89
imp 932 89
imp 926 933
imp 934 89
imp 935 89
imp 920 936
imp 937 89
imp 938 89
imp 248 939
imp 940 89
imp 941 89
imp 231 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 947 89
all 948
imp 949 89
s 805
s 951
= 251 952
imp 953 89
all 954
imp 955 89
imp 956 306
all 957
all 958
all 959
+ 112 127
s 961
+ 962 1
s 678
s 964
* 965 5
s 966
= 963 967
imp 968 89
all 969
imp 970 89
* 1 967
+ 972 961
= 17 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 971 978
imp 979 89
imp 980 89
imp 960 981
imp 982 89
imp 983 89
imp 248 984
imp 985 89
imp 986 89
imp 231 987
imp 988 89
imp 989 89
all 990
imp 991 89
imp 992 89
all 993
imp 994 89
imp 995 89
imp 950 996
imp 997 89
imp 998 89
all 999
imp 1000 89
imp 912 1001
all 1002
all 1003
imp 912 89
all 1005
imp 1006 89
all 1007
= 251 634
imp 1009 89
all 1010
imp 1011 89
imp 1012 306
all 1013
all 1014
all 1015
imp 794 89
imp 1016 1017
imp 1018 89
imp 1019 89
imp 248 1020
imp 1021 89
imp 1022 89
imp 231 1023
imp 1024 89
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
all 1034
= 677 112
imp 1036 89
all 1037
imp 1038 89
s 133
+ 1040 1
= 1041 135
imp 1042 89
all 1043
imp 1044 89
imp 108 1045
imp 1039 1046
all 1047
all 1048
all 1049
all 1050
= 780 235
imp 1052 89
all 1053
imp 1054 89
+ 240 112
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1055 1061
imp 1062 89
imp 1063 89
imp 338 1064
imp 1065 89
imp 1066 89
imp 248 1067
imp 1068 89
imp 1069 89
imp 231 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
= 1 51
imp 1078 1079
all 1080
= 780 218
imp 1082 89
all 1083
imp 1084 89
+ 223 112
= 17 1086
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
imp 1085 1091
imp 1092 89
imp 1093 89
imp 310 1094
imp 1095 89
imp 1096 89
imp 248 1097
imp 1098 89
imp 1099 89
imp 231 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 1108 191
all 1109
s 873
= 251 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 306
all 1116
all 1117
all 1118
s 882
* 1120 5
s 1121
= 780 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 112
= 17 1128
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
imp 1126 1133
imp 1134 89
imp 1135 89
imp 1119 1136
imp 1137 89
imp 1138 89
imp 248 1139
imp 1140 89
imp 1141 89
imp 231 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
= 251 838
imp 1151 89
all 1152
imp 1153 89
imp 1154 306
all 1155
all 1156
all 1157
s 627
* 1159 5
s 1160
= 677 1161
imp 1162 89
all 1163
imp 1164 89
* 1 1161
+ 1166 127
= 17 1167
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
imp 1165 1172
imp 1173 89
imp 1174 89
imp 1158 1175
imp 1176 89
imp 1177 89
imp 248 1178
imp 1179 89
imp 1180 89
imp 231 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
s 838
= 251 1190
imp 1191 89
all 1192
imp 1193 89
imp 1194 306
all 1195
all 1196
all 1197
s 1159
* 1199 5
s 1200
= 780 1201
imp 1202 89
all 1203
imp 1204 89
* 1 1201
+ 1206 112
= 17 1207
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
imp 1205 1212
imp 1213 89
imp 1214 89
imp 1198 1215
imp 1216 89
imp 1217 89
imp 248 1218
imp 1219 89
imp 1220 89
imp 231 1221
imp 1222 89
imp 1223 89
all 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
= 17 8
imp 1230 89
imp 1229 1231
imp 1232 89
imp 1233 89
imp 1189 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1150 1242
all 1243
all 1244
= 677 922
imp 1246 89
all 1247
imp 1248 89
+ 927 127
= 17 1250
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
imp 1249 1255
imp 1256 89
imp 1257 89
imp 920 1258
imp 1259 89
imp 1260 89
imp 248 1261
imp 1262 89
imp 1263 89
imp 231 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
all 1270
imp 1271 89
imp 950 104
imp 1272 1273
all 1274
all 1275
= 251 951
imp 1277 89
all 1278
imp 1279 89
imp 1280 306
all 1281
all 1282
all 1283
* 964 5
s 1285
= 677 1286
imp 1287 89
all 1288
imp 1289 89
* 1 1286
+ 1291 127
= 17 1292
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
imp 1290 1297
imp 1298 89
imp 1299 89
imp 1284 1300
imp 1301 89
imp 1302 89
imp 248 1303
imp 1304 89
imp 1305 89
imp 231 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
= 780 1286
imp 1315 89
all 1316
imp 1317 89
+ 1291 112
= 17 1319
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
imp 1318 1324
imp 1325 89
imp 1326 89
imp 1284 1327
imp 1328 89
imp 1329 89
imp 248 1330
imp 1331 89
imp 1332 89
imp 231 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
imp 1341 104
imp 1314 1342
all 1343
all 1344
imp 1345 89
imp 1276 1346
imp 1347 89
all 1348
all 1276
+ 127 112
s 1351
+ 1352 1
= 1353 967
imp 1354 89
all 1355
imp 1356 89
+ 972 1351
= 17 1358
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
imp 1357 1363
imp 1364 89
imp 1365 89
imp 960 1366
imp 1367 89
imp 1368 89
imp 248 1369
imp 1370 89
imp 1371 89
imp 231 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 1341 1380
imp 1272 1381
all 1382
all 1383
all 1384
+ 678 1
= 1386 1161
imp 1387 89
all 1388
imp 1389 89
+ 1166 262
= 17 1391
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
imp 1390 1396
imp 1397 89
imp 1398 89
imp 1158 1399
imp 1400 89
imp 1401 89
imp 248 1402
imp 1403 89
imp 1404 89
imp 231 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
= 677 1201
imp 1414 89
all 1415
imp 1416 89
+ 1206 127
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 1425 89
imp 1198 1426
imp 1427 89
imp 1428 89
imp 248 1429
imp 1430 89
imp 1431 89
imp 231 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
s 1190
= 251 1441
imp 1442 89
all 1443
imp 1444 89
imp 1445 306
all 1446
all 1447
all 1448
s 1199
* 1450 5
s 1451
= 780 1452
imp 1453 89
all 1454
imp 1455 89
* 1 1452
+ 1457 112
= 17 1458
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
imp 1456 1463
imp 1464 89
imp 1465 89
imp 1449 1466
imp 1467 89
imp 1468 89
imp 248 1469
imp 1470 89
imp 1471 89
imp 231 1472
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
all 1478
imp 1479 89
= 1 18
imp 1480 1481
imp 1440 1482
imp 1413 1483
all 1484
all 1485
all 1486
all 1487
imp 1341 108
imp 1272 1489
all 1490
all 1491
all 1492
imp 912 414
all 1494
all 1495
imp 1031 414
imp 410 1497
all 1498
all 1499
= 233 112
imp 1501 89
all 1502
imp 1503 89
imp 1341 186
imp 1272 1505
imp 1504 1506
all 1507
all 1508
all 1509
+ 838 634
= 251 1511
imp 1512 89
all 1513
imp 1514 89
imp 1515 306
all 1516
all 1517
all 1518
+ 627 127
s 1520
* 1521 5
s 1522
= 780 1523
imp 1524 89
all 1525
imp 1526 89
* 1 1523
+ 1528 112
= 17 1529
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
imp 1527 1534
imp 1535 89
imp 1536 89
imp 1519 1537
imp 1538 89
imp 1539 89
imp 248 1540
imp 1541 89
imp 1542 89
imp 231 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 1551 121
all 1552
all 1553
imp 1031 1554
all 1555
all 1556
imp 950 108
imp 1189 1558
imp 132 1559
all 1560
all 1561
all 1562
all 1563
= 233 127
imp 1565 89
all 1566
imp 1567 89
imp 950 186
imp 1189 1569
imp 1039 1570
imp 1568 1571
all 1572
all 1573
all 1574
all 1575
+ 805 232
= 251 1577
imp 1578 89
all 1579
imp 1580 89
imp 1581 306
all 1582
all 1583
all 1584
+ 262 232
s 1586
* 1587 5
s 1588
= 780 1589
imp 1590 89
all 1591
imp 1592 89
* 1 1589
+ 1594 112
= 17 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1593 1600
imp 1601 89
imp 1602 89
imp 1585 1603
imp 1604 89
imp 1605 89
imp 248 1606
imp 1607 89
imp 1608 89
imp 231 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
+ 838 232
= 251 1618
imp 1619 89
all 1620
imp 1621 89
imp 1622 306
all 1623
all 1624
all 1625
+ 627 232
s 1627
* 1628 5
s 1629
= 677 1630
imp 1631 89
all 1632
imp 1633 89
* 1 1630
+ 1635 127
= 17 1636
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
imp 1634 1641
imp 1642 89
imp 1643 89
imp 1626 1644
imp 1645 89
imp 1646 89
imp 248 1647
imp 1648 89
imp 1649 89
imp 231 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
+ 127 232
s 1659
+ 1660 1
+ 112 232
= 1661 1662
imp 1663 89
all 1664
imp 1665 89
= 233 1659
imp 1667 89
all 1668
imp 1669 89
= 233 1586
imp 1671 89
all 1672
imp 1673 89
+ 1587 1
= 1675 1659
imp 1676 89
all 1677
imp 1678 89
v n10
+ 1680 232
= 251 1681
imp 1682 89
all 1683
imp 1684 89
imp 1685 306
all 1686
all 1687
all 1688
+ 634 232
s 1690
* 1691 5
s 1692
= 1386 1693
imp 1694 89
all 1695
imp 1696 89
* 1 1693
+ 1698 262
= 17 1699
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
imp 1697 1704
imp 1705 89
imp 1706 89
imp 1689 1707
imp 1708 89
imp 1709 89
imp 248 1710
imp 1711 89
imp 1712 89
imp 231 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
= 780 1630
imp 1722 89
all 1723
imp 1724 89
+ 1635 112
= 17 1726
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
imp 1725 1731
imp 1732 89
imp 1733 89
imp 1626 1734
imp 1735 89
imp 1736 89
imp 248 1737
imp 1738 89
imp 1739 89
imp 231 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
= 780 5
imp 1749 89
all 1750
imp 1751 89
imp 1748 1752
imp 1721 1753
imp 1679 1754
imp 1674 1755
= 233 1627
imp 1757 89
all 1758
imp 1759 89
+ 1628 1
= 1761 1586
imp 1762 89
all 1763
imp 1764 89
v n11
+ 1766 232
= 251 1767
imp 1768 89
all 1769
imp 1770 89
imp 1771 306
all 1772
all 1773
all 1774
s 1577
* 1776 5
s 1777
= 677 1778
imp 1779 89
all 1780
imp 1781 89
* 1 1778
+ 1783 127
= 17 1784
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
imp 1782 1789
imp 1790 89
imp 1791 89
imp 1775 1792
imp 1793 89
imp 1794 89
imp 248 1795
imp 1796 89
imp 1797 89
imp 231 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
= 780 1693
imp 1807 89
all 1808
imp 1809 89
+ 1698 112
= 17 1811
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
imp 1810 1816
imp 1817 89
imp 1818 89
imp 1689 1819
imp 1820 89
imp 1821 89
imp 248 1822
imp 1823 89
imp 1824 89
imp 231 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1833 186
imp 1806 1834
imp 1765 1835
imp 1760 1836
all 1837
= 233 1690
imp 1839 89
all 1840
imp 1841 89
+ 1691 1
= 1843 112
imp 1844 89
all 1845
imp 1846 89
v n12
+ 1848 232
= 251 1849
imp 1850 89
all 1851
imp 1852 89
imp 1853 306
all 1854
all 1855
all 1856
s 1618
* 1858 5
s 1859
= 677 1860
imp 1861 89
all 1862
imp 1863 89
* 1 1860
+ 1865 127
= 17 1866
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
imp 1864 1871
imp 1872 89
imp 1873 89
imp 1857 1874
imp 1875 89
imp 1876 89
imp 248 1877
imp 1878 89
imp 1879 89
imp 231 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 1569
imp 1847 1889
imp 1842 1890
all 1891
all 1892
+ 17 232
hyp
spec 1575 1662 1895
spec 1893 1894 1896
spec 1838 5 1897
spec 1756 1 1898
+ 232 112
= 1900 1662
spec 1668 112 1895
+ 232 127
= 1903 1
+ 51 112
+ 51 1905
= 1 1659
= 1659 1
+ 51 51
+ 112 1909
+ 127 1909
= 1911 1
+ 112 51
+ 51 1913
+ 127 51
+ 51 1915
= 1916 216
+ 1 127
= 128 1918
spec 15 112 1895
spec 1919 51 1920
refl 1914
law 1922
subst 1917 1913 1905 1921 1923
+ 127 216
+ 51 128
= 1925 1926
+ 262 8
+ 262 1
+ 5 1929
= 1928 1930
all 1931
spec 34 112 1895
spec 1932 51 1933
spec 1927 51 1934
subst 1912 1914 1906 1924 1935
= 1659 128
= 1 1909
= 1909 1
+ 51 0
s 1940
= 1941 193
add0 51
law 1943
refl 1941
law 1945
subst 1942 1940 51 1944 1946
addS 51 0
law 1948
subst 1939 1941 232 1947 1949
refl 1909
law 1951
subst 1938 1909 232 1950 1952
refl 1662
law 1954
subst 1937 232 1909 1953 1955
subst 1908 1910 1906 1936 1956
subst 1907 1662 1906 1957 1955
+ 1909 112
+ 1909 1
+ 51 216
= 1960 1961
+ 51 5
+ 1963 1
+ 51 8
= 1964 1965
all 1966
spec 23 51 1895
spec 1967 51 1968
spec 1962 112 1969
= 1903 1918
refl 1900
law 1972
subst 1971 232 1909 1953 1973
subst 1904 1959 1906 1970 1974
subst 1904 1906 1662 1958 1975
mp 1901 1902 1976
intro 1977
mp 1670 1899 1978
+ 676 232
+ 1980 1
= 1981 1662
imp 1982 89
all 1983
imp 1984 89
= 1661 1980
imp 1986 89
all 1987
imp 1988 89
+ 678 232
= 1675 1990
imp 1991 89
all 1992
imp 1993 89
+ 1990 1
= 1995 5
imp 1996 89
all 1997
imp 1998 89
= 1675 5
imp 2000 89
all 2001
imp 2002 89
imp 1999 2003
imp 1994 2004
= 1761 17
imp 2006 89
all 2007
imp 2008 89
= 1761 5
imp 2010 89
all 2011
imp 2012 89
imp 108 2013
imp 2009 2014
all 2015
+ 249 232
s 1662
spec 125 2018 1895
spec 2016 2017 2019
spec 2005 1894 2020
= 2018 2017
= 1660 1
imp 2023 2003
spec 110 2018 1895
spec 2024 2017 2025
+ 51 1906
= 1 1980
= 1980 1
+ 1905 1909
+ 51 127
+ 2031 1909
= 2032 1
+ 51 1910
+ 51 1911
= 2035 216
refl 2034
law 2037
subst 2036 1910 1906 1936 2038
+ 2031 1
= 2040 1926
spec 1967 112 1968
spec 2041 1909 2042
subst 2033 2034 2027 2039 2043
+ 1905 232
+ 2031 232
= 2046 2040
refl 2045
law 2048
subst 2047 232 1909 1953 2049
+ 1 232
= 1980 2051
= 676 1
= 1 1915
= 1915 1
+ 112 0
s 2056
+ 127 0
s 2058
= 2059 193
add0 112
law 2061
refl 2057
law 2063
subst 2060 2056 112 2062 2064
addS 112 0
law 2066
subst 2055 2057 249 2065 2067
refl 1913
law 2069
subst 2054 1913 249 2068 2070
subst 2053 1913 1905 1921 2071
refl 2017
law 2073
subst 2052 249 1905 2072 2074
subst 2029 2045 2030 2050 2075
subst 2029 2030 2027 2044 2076
subst 2028 2017 2027 2077 2074
+ 1906 51
+ 51 2031
+ 2080 51
= 2081 1
+ 1905 51
+ 51 2083
+ 2031 51
+ 51 2085
= 2086 216
= 2085 1
spec 2041 51 2042
subst 2088 1914 1906 1924 2089
refl 2084
law 2091
subst 2087 2083 1906 2090 2092
+ 2080 1
+ 51 2040
= 2094 2095
spec 1967 1905 1968
spec 2096 51 2097
subst 2082 2084 2027 2093 2098
s 1906
= 1 2081
+ 1906 0
s 2102
+ 2080 0
s 2104
= 2105 193
add0 1906
law 2107
refl 2103
law 2109
subst 2106 2102 1906 2108 2110
addS 1906 0
law 2112
subst 2082 2103 2100 2111 2113
refl 2079
law 2115
subst 2101 2079 2100 2114 2116
= 1660 193
refl 2018
law 2119
subst 2118 1662 1906 1957 2120
subst 2023 2100 2079 2117 2121
subst 2023 2079 2027 2099 2122
subst 2023 2027 2017 2078 2123
mp 2022 2026 2124
mp 1989 2021 2125
+ 1662 1
= 2127 1662
imp 2128 89
all 2129
imp 2130 89
= 1995 1659
imp 2132 89
all 2133
imp 2134 89
+ 1659 1
= 2136 5
imp 2137 89
all 2138
imp 2139 89
imp 2140 1999
imp 2135 2141
+ 1159 232
+ 2143 1
= 2144 17
imp 2145 89
all 2146
imp 2147 89
= 2144 5
imp 2149 89
all 2150
imp 2151 89
imp 108 2152
imp 2148 2153
all 2154
spec 125 2017 1895
spec 2155 1894 2156
spec 2142 1894 2157
= 233 232
imp 2159 89
all 2160
imp 2161 89
= 1386 127
imp 2163 89
all 2164
imp 2165 89
= 233 5
imp 2167 89
all 2168
imp 2169 89
+ 127 5
= 1995 2171
imp 2172 89
all 2173
imp 2174 89
imp 2170 2175
imp 2166 2176
+ 1159 1
= 2178 262
imp 2179 89
all 2180
imp 2181 89
+ 1159 17
+ 2183 1
= 2184 590
imp 2185 89
all 2186
imp 2187 89
imp 108 2188
imp 2182 2189
all 2190
+ 873 1
= 2192 112
imp 2193 89
all 2194
imp 2195 89
+ 873 17
+ 2197 1
= 2198 135
imp 2199 89
all 2200
imp 2201 89
imp 108 2202
imp 2196 2203
all 2204
all 2205
spec 144 249 1895
spec 2206 17 2207
spec 2191 232 2208
spec 2177 232 2209
mp 1039 2210 1895
spec 92 232 1895
mp 2162 2211 2212
mp 1985 2158 2213
= 1894 1894
= 1662 1
imp 2216 2140
spec 110 1894 1895
spec 2217 1894 2218
refl 1894
law 2220
mp 2215 2219 2221
mp 2131 2214 2222
mp 1985 2126 2223
mp 1666 1979 2224
mp 1658 2225 1895
mp 1617 2226 1895
intro 2227
intro 2228
intro 2229
gen 2230
gen 2231
gen 2232
gen 2233
intro 2234
s 1680
= 251 2236
imp 2237 89
all 2238
imp 2239 89
imp 2240 306
all 2241
all 2242
all 2243
* 1111 5
s 2245
= 780 2246
imp 2247 89
all 2248
imp 2249 89
* 1 2246
+ 2251 112
= 17 2252
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
imp 2250 2257
imp 2258 89
imp 2259 89
imp 2244 2260
imp 2261 89
imp 2262 89
imp 248 2263
imp 2264 89
imp 2265 89
imp 231 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
all 2275
spec 1034 249 1895
= 780 17
imp 2278 89
all 2279
imp 2280 89
= 677 17
imp 2282 89
all 2283
imp 2284 89
= 677 5
imp 2286 89
all 2287
imp 2288 89
imp 108 2289
imp 2285 2290
= 1386 17
imp 2292 89
all 2293
imp 2294 89
= 1386 5
imp 2296 89
all 2297
imp 2298 89
imp 108 2299
imp 2295 2300
all 2301
spec 125 168 1895
spec 2302 1 2303
spec 2291 5 2304
= 251 1680
imp 2306 89
all 2307
imp 2308 89
imp 2309 306
all 2310
all 2311
all 2312
* 873 5
s 2314
= 1386 2315
imp 2316 89
all 2317
imp 2318 89
* 1 2315
+ 2320 262
= 17 2321
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
imp 2319 2326
imp 2327 89
imp 2328 89
imp 2313 2329
imp 2330 89
imp 2331 89
imp 248 2332
imp 2333 89
imp 2334 89
imp 231 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
= 233 262
imp 2344 89
all 2345
imp 2346 89
= 233 627
imp 2348 89
all 2349
imp 2350 89
= 251 1766
imp 2352 89
all 2353
imp 2354 89
imp 2355 306
all 2356
all 2357
all 2358
* 951 5
s 2360
= 2178 2361
imp 2362 89
all 2363
imp 2364 89
* 1 2361
+ 2366 627
= 17 2367
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
imp 2365 2372
imp 2373 89
imp 2374 89
imp 2359 2375
imp 2376 89
imp 2377 89
imp 248 2378
imp 2379 89
imp 2380 89
imp 231 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
s 1766
= 251 2390
imp 2391 89
all 2392
imp 2393 89
imp 2394 306
all 2395
all 2396
all 2397
* 952 5
s 2399
= 780 2400
imp 2401 89
all 2402
imp 2403 89
* 1 2400
+ 2405 112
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
imp 248 2417
imp 2418 89
imp 2419 89
imp 231 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 2428 2289
imp 2389 2429
imp 2351 2430
= 233 634
imp 2432 89
all 2433
imp 2434 89
= 251 1848
imp 2436 89
all 2437
imp 2438 89
imp 2439 306
all 2440
all 2441
all 2442
* 1190 5
s 2444
= 677 2445
imp 2446 89
all 2447
imp 2448 89
* 1 2445
+ 2450 127
= 17 2451
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
imp 2449 2456
imp 2457 89
imp 2458 89
imp 2443 2459
imp 2460 89
imp 2461 89
imp 248 2462
imp 2463 89
imp 2464 89
imp 231 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
s 1848
= 251 2474
imp 2475 89
all 2476
imp 2477 89
imp 2478 306
all 2479
all 2480
all 2481
* 1441 5
s 2483
= 780 2484
imp 2485 89
all 2486
imp 2487 89
* 1 2484
+ 2489 112
= 17 2490
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
imp 2488 2495
imp 2496 89
imp 2497 89
imp 2482 2498
imp 2499 89
imp 2500 89
imp 248 2501
imp 2502 89
imp 2503 89
imp 231 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 2512 186
imp 2473 2513
imp 2435 2514
all 2515
spec 1509 127 1895
spec 2516 17 2517
spec 2431 1 2518
mp 2347 2519 1895
mp 2343 2520 1895
mp 2274 2521 1895
mp 1752 2305 2522
= 677 2400
imp 2524 89
all 2525
imp 2526 89
+ 2405 127
= 17 2528
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
imp 2527 2533
imp 2534 89
imp 2535 89
imp 2398 2536
imp 2537 89
imp 2538 89
imp 248 2539
imp 2540 89
imp 2541 89
imp 231 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
= 780 2315
imp 2551 89
all 2552
imp 2553 89
+ 2320 112
= 17 2555
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
imp 2554 2560
imp 2561 89
imp 2562 89
imp 2313 2563
imp 2564 89
imp 2565 89
imp 248 2566
imp 2567 89
imp 2568 89
imp 231 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 2577 108
imp 2550 2578
imp 2182 2579
= 2192 627
imp 2581 89
all 2582
imp 2583 89
= 677 2484
imp 2585 89
all 2586
imp 2587 89
+ 2489 127
= 17 2589
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
imp 2588 2594
imp 2595 89
imp 2596 89
imp 2482 2597
imp 2598 89
imp 2599 89
imp 248 2600
imp 2601 89
imp 2602 89
imp 231 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
= 780 2361
imp 2612 89
all 2613
imp 2614 89
+ 2366 112
= 17 2616
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
imp 2615 2621
imp 2622 89
imp 2623 89
imp 2359 2624
imp 2625 89
imp 2626 89
imp 248 2627
imp 2628 89
imp 2629 89
imp 231 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 108
imp 2611 2639
imp 2584 2640
all 2641
+ 951 1
= 2643 112
imp 2644 89
all 2645
imp 2646 89
v n13
s 2648
= 251 2649
imp 2650 89
all 2651
imp 2652 89
imp 2653 306
all 2654
all 2655
all 2656
s 2236
* 2658 5
s 2659
= 677 2660
imp 2661 89
all 2662
imp 2663 89
* 1 2660
+ 2665 127
= 17 2666
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
imp 2664 2671
imp 2672 89
imp 2673 89
imp 2657 2674
imp 2675 89
imp 2676 89
imp 248 2677
imp 2678 89
imp 2679 89
imp 231 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2688 1558
imp 2647 2689
all 2690
all 2691
spec 1563 676 1895
spec 2692 112 2693
spec 2642 1 2694
spec 2580 5 2695
mp 2166 2696 1895
mp 2274 2697 1895
mp 1189 2698 1895
mp 204 2523 2699
mp 2281 1895 2700
intro 2701
gen 2702
mp 2276 2277 2703
intro 2704
dne 2705
intro 2706
intro 2707
intro 2708
intro 2709
gen 2710
gen 2711
gen 2712
gen 2713
mp 1576 2235 2714
intro 2715
+ 1680 627
= 251 2717
imp 2718 89
all 2719
imp 2720 89
imp 2721 306
all 2722
all 2723
all 2724
+ 634 112
s 2726
* 2727 5
s 2728
= 677 2729
imp 2730 89
all 2731
imp 2732 89
* 1 2729
+ 2734 127
= 17 2735
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
imp 2733 2740
imp 2741 89
imp 2742 89
imp 2725 2743
imp 2744 89
imp 2745 89
imp 248 2746
imp 2747 89
imp 2748 89
imp 231 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
+ 1766 634
= 251 2758
imp 2759 89
all 2760
imp 2761 89
imp 2762 306
all 2763
all 2764
all 2765
+ 805 127
s 2767
* 2768 5
s 2769
= 780 2770
imp 2771 89
all 2772
imp 2773 89
* 1 2770
+ 2775 112
= 17 2776
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
imp 2774 2781
imp 2782 89
imp 2783 89
imp 2766 2784
imp 2785 89
imp 2786 89
imp 248 2787
imp 2788 89
imp 2789 89
imp 231 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2798 750
+ 1848 634
= 251 2800
imp 2801 89
all 2802
imp 2803 89
imp 2804 306
all 2805
all 2806
all 2807
+ 838 127
s 2809
* 2810 5
s 2811
= 780 2812
imp 2813 89
all 2814
imp 2815 89
* 1 2812
+ 2817 112
= 17 2818
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
imp 2816 2823
imp 2824 89
imp 2825 89
imp 2808 2826
imp 2827 89
imp 2828 89
imp 248 2829
imp 2830 89
imp 2831 89
imp 231 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
= 1929 5
imp 2841 89
all 2842
imp 2843 89
imp 2840 2844
all 2845
+ 2648 634
= 251 2847
imp 2848 89
all 2849
imp 2850 89
imp 2851 306
all 2852
all 2853
all 2854
+ 1680 127
s 2856
* 2857 5
s 2858
= 780 2859
imp 2860 89
all 2861
imp 2862 89
* 1 2859
+ 2864 112
= 17 2865
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
imp 2863 2870
imp 2871 89
imp 2872 89
imp 2855 2873
imp 2874 89
imp 2875 89
imp 248 2876
imp 2877 89
imp 2878 89
imp 231 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2887 121
all 2888
all 2889
imp 2638 2890
spec 1556 127 1895
spec 2891 17 2892
mp 2343 2893 1895
spec 2846 1 2894
spec 2799 5 2895
= 251 627
imp 2897 89
all 2898
imp 2899 89
imp 2900 306
all 2901
all 2902
all 2903
* 249 5
s 2905
= 1386 2906
imp 2907 89
all 2908
imp 2909 89
* 1 2906
+ 2911 262
= 17 2912
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
imp 2910 2917
imp 2918 89
imp 2919 89
imp 2904 2920
imp 2921 89
imp 2922 89
imp 248 2923
imp 2924 89
imp 2925 89
imp 231 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
= 1 590
refl 128
law 2936
subst 2935 128 112 1895 2937
subst 2934 112 128 2938 1895
mp 2757 2896 2939
mp 117 1895 2940
intro 2941
gen 2942
mp 131 1895 2943
intro 2944
dne 2945
intro 2946
intro 2947
intro 2948
gen 2949
gen 2950
gen 2951
gen 2952
mp 1564 2716 2953
intro 2954
+ 838 873
= 251 2956
imp 2957 89
all 2958
imp 2959 89
imp 2960 306
all 2961
all 2962
all 2963
+ 627 676
s 2965
* 2966 5
s 2967
= 780 2968
imp 2969 89
all 2970
imp 2971 89
* 1 2968
+ 2973 112
= 17 2974
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
imp 2972 2979
imp 2980 89
imp 2981 89
imp 2964 2982
imp 2983 89
imp 2984 89
imp 248 2985
imp 2986 89
imp 2987 89
imp 231 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 2996 121
all 2997
imp 1553 2998
all 2999
+ 805 0
= 251 3001
imp 3002 89
all 3003
imp 3004 89
imp 3005 306
all 3006
all 3007
all 3008
+ 262 0
s 3010
* 3011 5
s 3012
= 780 3013
imp 3014 89
all 3015
imp 3016 89
* 1 3013
+ 3018 112
= 17 3019
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
imp 3017 3024
imp 3025 89
imp 3026 89
imp 3009 3027
imp 3028 89
imp 3029 89
imp 248 3030
imp 3031 89
imp 3032 89
imp 231 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 3041 108
all 3042
ind 1553
= 17 1
imp 3045 121
spec 110 5 1895
spec 3046 1 3047
= 780 1161
imp 3049 89
all 3050
imp 3051 89
+ 1166 112
= 17 3053
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
imp 3052 3058
imp 3059 89
imp 3060 89
imp 1158 3061
imp 3062 89
imp 3063 89
imp 248 3064
imp 3065 89
imp 3066 89
imp 231 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 3075 3045
imp 1413 3076
= 677 2315
imp 3078 89
all 3079
imp 3080 89
+ 2320 127
= 17 3082
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
imp 3081 3087
imp 3088 89
imp 3089 89
imp 2313 3090
imp 3091 89
imp 3092 89
imp 248 3093
imp 3094 89
imp 3095 89
imp 231 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
imp 2577 104
imp 3104 3105
all 3106
spec 1276 17 1895
spec 3107 5 3108
spec 3077 1 3109
mp 1272 3110 1895
= 677 2906
imp 3112 89
all 3113
imp 3114 89
+ 2911 127
= 17 3116
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
imp 3115 3121
imp 3122 89
imp 3123 89
imp 2904 3124
imp 3125 89
imp 3126 89
imp 248 3127
imp 3128 89
imp 3129 89
imp 231 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
+ 17 0
add0 17
law 3140
subst 3138 3139 17 3141 1895
mp 950 3111 3142
mp 104 3048 3143
intro 3144
gen 3145
mp 3043 3044 3146
+ 1680 805
= 251 3148
imp 3149 89
all 3150
imp 3151 89
imp 3152 306
all 3153
all 3154
all 3155
+ 634 262
s 3157
* 3158 5
s 3159
= 780 3160
imp 3161 89
all 3162
imp 3163 89
* 1 3160
+ 3165 112
= 17 3166
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
imp 3164 3171
imp 3172 89
imp 3173 89
imp 3156 3174
imp 3175 89
imp 3176 89
imp 248 3177
imp 3178 89
imp 3179 89
imp 231 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
all 3189
spec 1034 135 1895
= 128 17
imp 3192 89
all 3193
imp 3194 89
= 1929 17
imp 3196 89
all 3197
imp 3198 89
imp 108 2844
imp 3199 3200
+ 627 1
= 3202 17
imp 3203 89
all 3204
imp 3205 89
= 3202 5
imp 3207 89
all 3208
imp 3209 89
imp 108 3210
imp 3206 3211
all 3212
spec 125 112 1895
spec 3213 1 3214
spec 3201 5 3215
+ 1766 838
= 251 3217
imp 3218 89
all 3219
imp 3220 89
imp 3221 306
all 3222
all 3223
all 3224
+ 805 627
s 3226
* 3227 5
s 3228
= 780 3229
imp 3230 89
all 3231
imp 3232 89
* 1 3229
+ 3234 112
= 17 3235
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
imp 3233 3240
imp 3241 89
imp 3242 89
imp 3225 3243
imp 3244 89
imp 3245 89
imp 248 3246
imp 3247 89
imp 3248 89
imp 231 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
imp 3257 2844
spec 3258 1 1895
mp 3188 3259 1895
mp 750 3216 3260
s 3148
= 251 3262
imp 3263 89
all 3264
imp 3265 89
imp 3266 306
all 3267
all 3268
all 3269
s 3158
* 3271 5
s 3272
= 677 3273
imp 3274 89
all 3275
imp 3276 89
* 1 3273
+ 3278 127
= 17 3279
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
imp 3277 3284
imp 3285 89
imp 3286 89
imp 3270 3287
imp 3288 89
imp 3289 89
imp 248 3290
imp 3291 89
imp 3292 89
imp 231 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
= 677 3229
imp 3302 89
all 3303
imp 3304 89
+ 3234 127
= 17 3306
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
imp 3305 3311
imp 3312 89
imp 3313 89
imp 3225 3314
imp 3315 89
imp 3316 89
imp 248 3317
imp 3318 89
imp 3319 89
imp 231 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
s 3217
= 251 3329
imp 3330 89
all 3331
imp 3332 89
imp 3333 306
all 3334
all 3335
all 3336
s 3227
* 3338 5
s 3339
= 780 3340
imp 3341 89
all 3342
imp 3343 89
* 1 3340
+ 3345 112
= 17 3346
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
imp 3344 3351
imp 3352 89
imp 3353 89
imp 3337 3354
imp 3355 89
imp 3356 89
imp 248 3357
imp 3358 89
imp 3359 89
imp 231 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
imp 3368 108
imp 3328 3369
+ 1848 1680
= 251 3371
imp 3372 89
all 3373
imp 3374 89
imp 3375 306
all 3376
all 3377
all 3378
s 1511
* 3380 5
s 3381
= 677 3382
imp 3383 89
all 3384
imp 3385 89
* 1 3382
+ 3387 127
= 17 3388
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
imp 3386 3393
imp 3394 89
imp 3395 89
imp 3379 3396
imp 3397 89
imp 3398 89
imp 248 3399
imp 3400 89
imp 3401 89
imp 231 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
s 3371
= 251 3411
imp 3412 89
all 3413
imp 3414 89
imp 3415 306
all 3416
all 3417
all 3418
s 3380
* 3420 5
s 3421
= 780 3422
imp 3423 89
all 3424
imp 3425 89
* 1 3422
+ 3427 112
= 17 3428
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
imp 3426 3433
imp 3434 89
imp 3435 89
imp 3419 3436
imp 3437 89
imp 3438 89
imp 248 3439
imp 3440 89
imp 3441 89
imp 231 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 108
imp 3410 3451
all 3452
spec 1492 133 1895
spec 3453 1 3454
spec 3370 5 3455
mp 3188 3456 1895
+ 127 168
+ 262 249
= 3459 1
+ 17 127
+ 51 3461
+ 262 112
s 3463
= 1 3464
= 3464 1
+ 3461 51
+ 112 262
+ 3468 51
= 3469 1
+ 17 2031
+ 112 216
+ 51 113
= 3472 3473
+ 127 8
+ 5 128
= 3475 3476
all 3477
spec 34 17 1895
spec 3478 51 3479
spec 3474 127 3480
+ 17 1915
+ 262 51
+ 112 3483
= 3484 113
+ 1 262
= 1929 3486
spec 15 127 1895
spec 3487 51 3488
refl 3482
law 3490
subst 3485 1915 2031 3489 3491
+ 3468 1
+ 112 1929
= 3493 3494
+ 2171 1
= 3496 3475
all 3497
spec 23 17 1895
spec 3498 127 3499
spec 3495 51 3500
subst 3470 3482 3471 3492 3501
subst 3470 3471 3462 3481 3502
s 3461
= 1 3469
+ 3461 0
s 3506
+ 3468 0
s 3508
= 3509 193
add0 3461
law 3511
refl 3507
law 3513
subst 3510 3506 3461 3512 3514
addS 3461 0
law 3516
subst 3470 3507 3504 3515 3517
refl 3467
law 3519
subst 3505 3467 3504 3518 3520
= 3464 193
spec 3487 17 3488
refl 1040
law 3524
subst 3522 133 3461 3523 3525
subst 3466 3504 3467 3521 3526
subst 3466 3467 3462 3503 3527
subst 3465 1040 3462 3528 3525
+ 51 17
+ 127 3530
+ 262 1905
= 3532 1
+ 51 133
+ 51 3463
= 3535 216
refl 3534
law 3537
subst 3536 133 3461 3523 3538
+ 262 216
+ 51 1929
= 3540 3541
+ 627 8
+ 5 3202
= 3543 3544
all 3545
spec 34 127 1895
spec 3546 51 3547
spec 3542 17 3548
subst 3533 3534 3462 3539 3549
= 3459 1929
= 249 1
+ 17 51
+ 1 112
= 113 3554
spec 15 17 1895
spec 3555 51 3556
= 1 1913
= 1913 1
s 3139
= 2057 193
refl 3560
law 3562
subst 3561 3139 17 3141 3563
addS 17 0
law 3565
subst 3559 3560 168 3564 3566
refl 3553
law 3568
subst 3558 3553 168 3567 3569
subst 3552 3553 3530 3557 3570
refl 3458
law 3572
subst 3551 168 3530 3571 3573
subst 3460 3531 3462 3550 3574
subst 3460 3462 1040 3529 3575
subst 2934 3458 1040 3576 1895
mp 3301 3457 3577
mp 204 3261 3578
mp 3195 1895 3579
intro 3580
gen 3581
mp 3190 3191 3582
intro 3583
dne 3584
intro 3585
gen 3586
intro 3587
gen 3588
mp 3000 3147 3589
intro 3590
gen 3591
gen 3592
mp 1557 2955 3593
intro 3594
= 112 193
imp 3596 89
all 3597
spec 468 17 1895
= 216 232
imp 3600 89
all 3601
imp 3602 89
imp 2170 414
imp 3603 3604
imp 108 414
imp 410 3606
all 3607
spec 125 51 1895
spec 3608 232 3609
spec 3605 17 3610
spec 102 51 1895
mp 3603 3611 3612
mp 1504 3613 1895
mp 608 3599 3614
spec 1034 1 1895
+ 0 127
s 3617
+ 3618 1
= 3619 112
imp 3620 89
all 3621
imp 3622 89
= 677 3618
imp 3624 89
all 3625
imp 3626 89
+ 0 262
s 3628
= 1386 3629
imp 3630 89
all 3631
imp 3632 89
+ 3629 1
= 3634 5
imp 3635 89
all 3636
imp 3637 89
imp 3638 2299
imp 3633 3639
= 2178 17
imp 3641 89
all 3642
imp 3643 89
= 2178 5
imp 3645 89
all 3646
imp 3647 89
imp 108 3648
imp 3644 3649
all 3650
+ 0 112
s 3652
spec 125 249 1895
spec 3651 3653 3654
spec 3640 17 3655
= 249 3653
imp 2053 2299
spec 110 249 1895
spec 3658 3653 3659
= 1 3618
= 3618 1
= 3618 193
spec 3 112 1895
refl 3653
law 3665
subst 3663 3652 112 3664 3666
subst 3662 249 1913 2071 3667
subst 3662 1913 1905 1921 3668
subst 3661 3653 1905 3669 3666
subst 2053 1905 3653 3670 2072
mp 3657 3660 3671
mp 3627 3656 3672
+ 5 127
+ 3674 1
= 3675 112
imp 3676 89
all 3677
imp 3678 89
= 3619 3674
imp 3680 89
all 3681
imp 3682 89
+ 17 262
= 3634 3684
imp 3685 89
all 3686
imp 3687 89
+ 3684 1
= 3689 5
imp 3690 89
all 3691
imp 3692 89
imp 3693 3638
imp 3688 3694
+ 0 627
s 3696
+ 3697 1
= 3698 17
imp 3699 89
all 3700
imp 3701 89
= 3698 5
imp 3703 89
all 3704
imp 3705 89
imp 108 3706
imp 3702 3707
all 3708
spec 125 3653 1895
spec 3709 3554 3710
spec 3695 17 3711
= 128 127
imp 3713 89
all 3714
imp 3715 89
= 3634 18
imp 3717 89
all 3718
imp 3719 89
imp 2844 3720
imp 410 3721
+ 0 17
s 3723
+ 3724 1
= 3725 135
imp 3726 89
all 3727
imp 3728 89
imp 108 3729
imp 608 3730
all 3731
all 3732
spec 1050 0 1895
spec 3733 1 3734
spec 3732 112 3735
spec 3722 112 3736
imp 950 414
imp 608 3738
spec 1499 5 1895
spec 3739 1 3740
= 233 168
imp 3742 89
all 3743
imp 3744 89
= 233 6
imp 3746 89
all 3747
imp 3748 89
imp 3749 414
spec 437 51 1895
spec 3750 5 3751
subst 2170 127 6 1895 1895
mp 3745 3752 3753
mp 410 3741 3754
mp 1031 3755 1895
mp 414 3737 3756
spec 92 112 1895
mp 3716 3757 3758
mp 3683 3712 3759
= 3554 17
= 3674 1
imp 3762 3693
spec 110 3554 1895
spec 3763 17 3764
= 1 112
= 1386 1122
imp 3767 89
all 3768
imp 3769 89
+ 1127 262
= 17 3771
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
imp 3770 3776
imp 3777 89
imp 3778 89
imp 1119 3779
imp 3780 89
imp 3781 89
imp 248 3782
imp 3783 89
imp 3784 89
imp 231 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
= 2178 884
imp 3794 89
all 3795
imp 3796 89
+ 889 627
= 17 3798
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
imp 3797 3803
imp 3804 89
imp 3805 89
imp 881 3806
imp 3807 89
imp 3808 89
imp 248 3809
imp 3810 89
imp 3811 89
imp 231 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
= 2192 1286
imp 3821 89
all 3822
imp 3823 89
+ 1291 634
= 17 3825
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
imp 3824 3830
imp 3831 89
imp 3832 89
imp 1284 3833
imp 3834 89
imp 3835 89
imp 248 3836
imp 3837 89
imp 3838 89
imp 231 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
= 780 967
imp 3848 89
all 3849
imp 3850 89
+ 972 112
= 17 3852
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
imp 3851 3857
imp 3858 89
imp 3859 89
imp 960 3860
imp 3861 89
imp 3862 89
imp 248 3863
imp 3864 89
imp 3865 89
imp 231 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
= 1 3674
imp 3874 3875
imp 3847 3876
imp 1272 3877
= 677 2246
imp 3879 89
all 3880
imp 3881 89
+ 2251 127
= 17 3883
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
imp 3882 3888
imp 3889 89
imp 3890 89
imp 2244 3891
imp 3892 89
imp 3893 89
imp 248 3894
imp 3895 89
imp 3896 89
imp 231 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
= 251 2658
imp 3906 89
all 3907
imp 3908 89
imp 3909 306
all 3910
all 3911
all 3912
s 1111
* 3914 5
s 3915
= 780 3916
imp 3917 89
all 3918
imp 3919 89
* 1 3916
+ 3921 112
= 17 3922
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
imp 3920 3927
imp 3928 89
imp 3929 89
imp 3913 3930
imp 3931 89
imp 3932 89
imp 248 3933
imp 3934 89
imp 3935 89
imp 231 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
imp 3944 1481
imp 3905 3945
imp 2343 3946
all 3947
all 3948
spec 1487 5 1895
spec 3949 1 3950
spec 1485 112 3951
spec 3878 17 3952
mp 1031 3953 1895
= 2192 2906
imp 3955 89
all 3956
imp 3957 89
+ 2911 634
= 17 3959
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
imp 3958 3964
imp 3965 89
imp 3966 89
imp 2904 3967
imp 3968 89
imp 3969 89
imp 248 3970
imp 3971 89
imp 3972 89
imp 231 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
subst 3981 127 6 1895 1895
mp 3820 3954 3982
= 2178 2906
imp 3984 89
all 3985
imp 3986 89
+ 2911 627
= 17 3988
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
imp 3987 3993
imp 3994 89
imp 3995 89
imp 2904 3996
imp 3997 89
imp 3998 89
imp 248 3999
imp 4000 89
imp 4001 89
imp 231 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
s 6
= 678 193
refl 676
law 4013
subst 4012 127 6 1895 4014
subst 4010 676 4011 4015 1895
mp 3793 3983 4016
refl 17
law 4018
subst 3766 17 3554 4017 4019
mp 3761 3765 4020
mp 3679 3760 4021
mp 3623 3673 4022
mp 1039 1895 4023
intro 4024
gen 4025
mp 1033 3616 4026
intro 4027
dne 4028
mp 2281 1895 4029
intro 4030
gen 4031
mp 3598 3615 4032
intro 4033
dne 4034
intro 4035
intro 4036
intro 4037
gen 4038
gen 4039
gen 4040
mp 1510 3595 4041
intro 4042
= 17 193
imp 4044 89
all 4045
spec 468 5 1895
mp 410 4047 1895
= 251 1159
imp 4049 89
all 4050
imp 4051 89
imp 4052 306
all 4053
all 4054
all 4055
* 250 5
s 4057
= 677 4058
imp 4059 89
all 4060
imp 4061 89
* 1 4058
+ 4063 127
= 17 4064
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
imp 4062 4069
imp 4070 89
imp 4071 89
imp 4056 4072
imp 4073 89
imp 4074 89
imp 248 4075
imp 4076 89
imp 4077 89
imp 231 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
spec 1495 1 1895
spec 1494 5 4087
subst 2934 17 193 1895 1895
mp 4086 4088 4089
mp 410 1895 4090
intro 4091
gen 4092
mp 4046 4048 4093
intro 4094
dne 4095
intro 4096
intro 4097
gen 4098
gen 4099
mp 1500 4043 4100
intro 4101
imp 1150 414
all 4103
imp 1495 4104
all 4105
imp 1078 414
all 4107
ind 1495
= 1 5
spec 1080 1 1895
mp 1078 4111 1895
refl 1
law 4113
subst 4110 1 51 4112 4114
spec 92 51 1895
subst 414 51 1 4115 4116
intro 4117
gen 4118
mp 4108 4109 4119
imp 1341 89
all 4121
spec 1034 6 1895
spec 3608 1 3609
spec 3607 5 4124
imp 1229 414
spec 4126 1 1895
mp 1341 4127 1895
mp 414 4125 4128
= 677 967
imp 4130 89
all 4131
imp 4132 89
+ 972 127
= 17 4134
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
imp 4133 4139
imp 4140 89
imp 4141 89
imp 960 4142
imp 4143 89
imp 4144 89
imp 248 4145
imp 4146 89
imp 4147 89
imp 231 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
imp 1480 108
imp 1440 4157
imp 3944 108
imp 3905 4159
all 4160
spec 1492 168 1895
spec 4161 1 4162
spec 4158 5 4163
mp 1341 4164 1895
mp 4156 4165 1895
mp 204 4129 4166
mp 410 1895 4167
intro 4168
gen 4169
mp 4122 4123 4170
intro 4171
dne 4172
intro 4173
gen 4174
intro 4175
gen 4176
mp 4106 4120 4177
mp 1496 4102 4178
intro 4179
= 17 0
imp 4181 89
spec 198 17 1895
mp 4182 4183 1895
spec 130 1 1895
= 2171 1
spec 1919 1 1920
subst 4186 3554 17 4020 4187
mp 114 4185 4188
intro 4189
mp 132 1895 4190
intro 4191
gen 4192
mp 1033 3616 4193
intro 4194
dne 4195
mp 117 1895 4196
intro 4197
gen 4198
mp 3598 4184 4199
intro 4200
dne 4201
mp 108 1895 4202
intro 4203
= 1 17
= 677 218
imp 4206 89
all 4207
imp 4208 89
+ 223 127
= 17 4210
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
imp 4209 4215
imp 4216 89
imp 4217 89
imp 310 4218
imp 4219 89
imp 4220 89
imp 248 4221
imp 4222 89
imp 4223 89
imp 231 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
spec 1109 5 1895
subst 2934 17 0 1895 1895
mp 4232 4233 4234
refl 5
law 4236
subst 4205 5 0 4235 4237
spec 97 1 1895
subst 204 0 5 4238 4239
mp 108 1895 4240
intro 4241
mp 4182 4204 4242
intro 4243
dne 4244
intro 4245
intro 4246
gen 4247
gen 4248
gen 4249
mp 1493 4180 4250
intro 4251
+ 262 127
s 4253
+ 4254 1
= 4255 1452
imp 4256 89
all 4257
imp 4258 89
+ 1457 4253
= 17 4260
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
imp 4259 4265
imp 4266 89
imp 4267 89
imp 1449 4268
imp 4269 89
imp 4270 89
imp 248 4271
imp 4272 89
imp 4273 89
imp 231 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
= 677 3916
imp 4283 89
all 4284
imp 4285 89
+ 3921 127
= 17 4287
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
imp 4286 4292
imp 4293 89
imp 4294 89
imp 3913 4295
imp 4296 89
imp 4297 89
imp 248 4298
imp 4299 89
imp 4300 89
imp 231 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 3944 104
imp 4309 4310
s 2390
= 251 4312
imp 4313 89
all 4314
imp 4315 89
imp 4316 306
all 4317
all 4318
all 4319
s 952
* 4321 5
s 4322
= 677 4323
imp 4324 89
all 4325
imp 4326 89
* 1 4323
+ 4328 127
= 17 4329
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
imp 4327 4334
imp 4335 89
imp 4336 89
imp 4320 4337
imp 4338 89
imp 4339 89
imp 248 4340
imp 4341 89
imp 4342 89
imp 231 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
= 780 4323
imp 4352 89
all 4353
imp 4354 89
+ 4328 112
= 17 4356
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
imp 4355 4361
imp 4362 89
imp 4363 89
imp 4320 4364
imp 4365 89
imp 4366 89
imp 248 4367
imp 4368 89
imp 4369 89
imp 231 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 4378 104
imp 4351 4379
all 4380
spec 1276 250 1895
spec 4381 1 4382
spec 4311 18 4383
mp 1480 4384 1895
= 2178 2315
imp 4386 89
all 4387
imp 4388 89
+ 2320 627
= 17 4390
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
imp 4389 4395
imp 4396 89
imp 4397 89
imp 2313 4398
imp 4399 89
imp 4400 89
imp 248 4401
imp 4402 89
imp 4403 89
imp 231 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
+ 627 112
s 4413
+ 4414 1
= 4415 3916
imp 4416 89
all 4417
imp 4418 89
+ 3921 4413
= 17 4420
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
imp 4419 4425
imp 4426 89
imp 4427 89
imp 3913 4428
imp 4429 89
imp 4430 89
imp 248 4431
imp 4432 89
imp 4433 89
imp 231 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 2274 4442
imp 4412 4443
= 677 2361
imp 4445 89
all 4446
imp 4447 89
+ 2366 127
= 17 4449
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
imp 4448 4454
imp 4455 89
imp 4456 89
imp 2359 4457
imp 4458 89
imp 4459 89
imp 248 4460
imp 4461 89
imp 4462 89
imp 231 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
= 1353 4323
imp 4472 89
all 4473
imp 4474 89
+ 4328 1351
= 17 4476
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
imp 4475 4481
imp 4482 89
imp 4483 89
imp 4320 4484
imp 4485 89
imp 4486 89
imp 248 4487
imp 4488 89
imp 4489 89
imp 231 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
imp 2428 4498
imp 4471 4499
all 4500
spec 1384 112 1895
spec 4501 17 4502
spec 4444 5 4503
mp 1413 4504 1895
mp 1440 4505 1895
mp 4282 4385 4506
intro 4507
intro 4508
intro 4509
gen 4510
gen 4511
gen 4512
gen 4513
mp 1488 4252 4514
intro 4515
= 963 1452
imp 4517 89
all 4518
imp 4519 89
+ 1457 961
= 17 4521
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
imp 4520 4526
imp 4527 89
imp 4528 89
imp 1449 4529
imp 4530 89
imp 4531 89
imp 248 4532
imp 4533 89
imp 4534 89
imp 231 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
imp 3075 4544
imp 4545 89
imp 4546 89
all 4547
= 963 3916
imp 4549 89
all 4550
imp 4551 89
+ 3921 961
= 17 4553
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
imp 4552 4558
imp 4559 89
imp 4560 89
imp 3913 4561
imp 4562 89
imp 4563 89
imp 248 4564
imp 4565 89
imp 4566 89
imp 231 4567
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
imp 2577 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 1229 4581
spec 1003 17 1895
spec 4582 1 4583
mp 1341 4584 1895
s 3468
+ 4586 1
= 4587 3916
imp 4588 89
all 4589
imp 4590 89
+ 3921 3468
= 17 4592
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
imp 4591 4597
imp 4598 89
imp 4599 89
imp 3913 4600
imp 4601 89
imp 4602 89
imp 248 4603
imp 4604 89
imp 4605 89
imp 231 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 2638 104
imp 4471 4615
all 4616
spec 1276 112 1895
spec 4617 1 4618
spec 3106 17 4619
mp 3075 1895 1895
intro 4621
intro 4622
mp 4545 1895 4623
intro 4624
dne 4625
mp 3075 4620 4626
mp 1413 4627 1895
mp 4543 1895 1895
intro 4629
intro 4630
mp 4545 1895 4631
intro 4632
dne 4633
subst 4614 1 17 4628 4634
mp 4282 1895 4635
intro 4636
gen 4637
mp 4548 4585 4638
intro 4639
dne 4640
intro 4641
intro 4642
gen 4643
gen 4644
gen 4645
mp 1385 4516 4646
intro 4647
spec 1348 1 1895
mp 1276 1895 1895
intro 4650
intro 4651
mp 1347 4649 4652
intro 4653
dne 4654
gen 4655
mp 1350 4648 4656
intro 4657
imp 3874 104
imp 4156 4659
all 4660
all 4661
imp 4662 89
imp 1345 4663
imp 4664 89
imp 1348 4665
all 4666
imp 1108 104
imp 4232 4668
all 4669
all 4670
= 677 235
imp 4672 89
all 4673
imp 4674 89
+ 240 127
= 17 4676
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
imp 4675 4681
imp 4682 89
imp 4683 89
imp 338 4684
imp 4685 89
imp 4686 89
imp 248 4687
imp 4688 89
imp 4689 89
imp 231 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 1078 104
imp 4698 4699
all 4700
all 4701
imp 4702 89
imp 4671 4703
imp 4704 89
ind 1348
spec 1109 1 1895
mp 1108 4707 1895
subst 4110 1 0 4708 4114
mp 4232 4233 1895
subst 3045 0 1 4709 4710
intro 4711
intro 4712
gen 4713
gen 4714
mp 4671 1895 4715
spec 1080 5 1895
mp 4698 4717 1895
subst 3045 51 1 4115 4718
intro 4719
intro 4720
gen 4721
gen 4722
mp 4702 4716 4723
intro 4724
mp 4705 4706 4725
mp 1345 1895 1895
intro 4727
intro 4728
mp 1347 1895 4729
intro 4730
dne 4731
mp 1345 1895 4732
= 112 8
imp 4734 89
imp 2274 4735
imp 4736 89
imp 4737 89
imp 3104 4738
imp 4739 89
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
all 4744
imp 2428 1231
imp 4746 89
imp 4747 89
imp 4471 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 1480 4756
spec 1244 17 1895
spec 4757 5 4758
mp 4156 4759 1895
= 112 17
= 127 8
imp 4762 89
imp 2512 4763
imp 4764 89
imp 4765 89
imp 2473 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
all 4772
= 1386 3916
imp 4774 89
all 4775
imp 4776 89
+ 3921 262
= 17 4778
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
imp 4777 4783
imp 4784 89
imp 4785 89
imp 3913 4786
imp 4787 89
imp 4788 89
imp 248 4789
imp 4790 89
imp 4791 89
imp 231 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
= 251 2648
imp 4801 89
all 4802
imp 4803 89
imp 4804 306
all 4805
all 4806
all 4807
* 2236 5
s 4809
= 677 4810
imp 4811 89
all 4812
imp 4813 89
* 1 4810
+ 4815 127
= 17 4816
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
imp 4814 4821
imp 4822 89
imp 4823 89
imp 4808 4824
imp 4825 89
imp 4826 89
imp 248 4827
imp 4828 89
imp 4829 89
imp 231 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
= 780 2660
imp 4839 89
all 4840
imp 4841 89
+ 2665 112
= 17 4843
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
imp 4842 4848
imp 4849 89
imp 4850 89
imp 2657 4851
imp 4852 89
imp 4853 89
imp 248 4854
imp 4855 89
imp 4856 89
imp 231 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
imp 4865 1231
imp 4866 89
imp 4867 89
imp 4838 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 4378 4876
spec 1244 127 1895
spec 4877 17 4878
mp 4800 4879 1895
= 127 112
= 262 127
= 627 1
+ 112 17
= 1351 1
= 1 262
refl 127
law 4887
subst 4886 127 8 1895 4888
= 3554 18
= 1 127
= 2178 2445
imp 4892 89
all 4893
imp 4894 89
+ 2450 627
= 17 4896
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
imp 4895 4901
imp 4902 89
imp 4903 89
imp 2443 4904
imp 4905 89
imp 4906 89
imp 248 4907
imp 4908 89
imp 4909 89
imp 231 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
= 2192 4810
imp 4919 89
all 4920
imp 4921 89
+ 4815 634
= 17 4923
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
imp 4922 4928
imp 4929 89
imp 4930 89
imp 4808 4931
imp 4932 89
imp 4933 89
imp 248 4934
imp 4935 89
imp 4936 89
imp 231 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
= 780 4810
imp 4946 89
all 4947
imp 4948 89
+ 4815 112
= 17 4950
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
imp 4949 4955
imp 4956 89
imp 4957 89
imp 4808 4958
imp 4959 89
imp 4960 89
imp 248 4961
imp 4962 89
imp 4963 89
imp 231 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
= 127 1
imp 4972 4973
imp 4945 4974
v n14
= 251 4976
imp 4977 89
all 4978
imp 4979 89
imp 4980 306
all 4981
all 4982
all 4983
* 2390 5
s 4985
= 677 4986
imp 4987 89
all 4988
imp 4989 89
* 1 4986
+ 4991 127
= 17 4992
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
imp 4990 4997
imp 4998 89
imp 4999 89
imp 4984 5000
imp 5001 89
imp 5002 89
imp 248 5003
imp 5004 89
imp 5005 89
imp 231 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
= 780 4986
imp 5015 89
all 5016
imp 5017 89
+ 4991 112
= 17 5019
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
imp 5018 5024
imp 5025 89
imp 5026 89
imp 4984 5027
imp 5028 89
imp 5029 89
imp 248 5030
imp 5031 89
imp 5032 89
imp 231 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
imp 5041 104
imp 5014 5042
all 5043
all 5044
s 4976
= 251 5046
imp 5047 89
all 5048
imp 5049 89
imp 5050 306
all 5051
all 5052
all 5053
* 4312 5
s 5055
= 677 5056
imp 5057 89
all 5058
imp 5059 89
* 1 5056
+ 5061 127
= 17 5062
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
imp 5060 5067
imp 5068 89
imp 5069 89
imp 5054 5070
imp 5071 89
imp 5072 89
imp 248 5073
imp 5074 89
imp 5075 89
imp 231 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
= 780 5056
imp 5085 89
all 5086
imp 5087 89
+ 5061 112
= 17 5089
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
imp 5088 5094
imp 5095 89
imp 5096 89
imp 5054 5097
imp 5098 89
imp 5099 89
imp 248 5100
imp 5101 89
imp 5102 89
imp 231 5103
imp 5104 89
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
all 5109
imp 5110 89
imp 5111 104
imp 5084 5112
all 5113
all 5114
imp 5115 89
imp 5045 5116
mp 5045 1895 1895
intro 5118
intro 5119
mp 5117 1895 5120
intro 5121
dne 5122
spec 5044 112 5123
spec 4975 5 5124
mp 4918 5125 1895
mp 2473 5126 1895
refl 112
law 5128
subst 4891 112 5 5127 5129
= 25 18
= 1386 2484
imp 5132 89
all 5133
imp 5134 89
+ 2489 262
= 17 5136
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
imp 5135 5141
imp 5142 89
imp 5143 89
imp 2482 5144
imp 5145 89
imp 5146 89
imp 248 5147
imp 5148 89
imp 5149 89
imp 231 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
= 2178 2660
imp 5159 89
all 5160
imp 5161 89
+ 2665 627
= 17 5163
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
imp 5162 5168
imp 5169 89
imp 5170 89
imp 2657 5171
imp 5172 89
imp 5173 89
imp 248 5174
imp 5175 89
imp 5176 89
imp 231 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
= 112 1
imp 4865 5186
imp 5185 5187
mp 5115 1895 1895
intro 5189
intro 5190
mp 5117 1895 5191
intro 5192
dne 5193
spec 5114 17 5194
spec 5188 1 5195
mp 5158 5196 1895
mp 2512 5197 1895
subst 3766 17 1 5198 4019
refl 8
law 5200
subst 5131 1 17 5199 5201
subst 4890 5 112 5130 5202
subst 4885 8 127 4889 5203
subst 4883 4884 127 5204 1895
intro 5205
mp 4762 1895 1895
intro 5207
intro 5208
mp 4764 1895 5209
intro 5210
dne 5211
mp 4762 5206 5212
intro 5213
mp 2512 1895 1895
intro 5215
intro 5216
mp 4764 1895 5217
intro 5218
dne 5219
mp 2512 5214 5220
intro 5221
mp 4765 1895 1895
intro 5223
intro 5224
mp 4767 1895 5225
intro 5226
dne 5227
mp 4765 5222 5228
intro 5229
mp 2473 1895 1895
intro 5231
intro 5232
mp 4767 1895 5233
intro 5234
dne 5235
mp 2473 5230 5236
intro 5237
mp 4768 5238 1895
mp 4882 1895 5239
intro 5240
gen 5241
mp 4770 1895 5242
intro 5243
dne 5244
mp 4881 1895 5245
intro 5246
gen 5247
mp 4773 4880 5248
intro 5249
dne 5250
intro 5251
mp 4734 1895 1895
intro 5253
intro 5254
mp 4736 1895 5255
intro 5256
dne 5257
mp 4734 5252 5258
intro 5259
mp 2274 1895 1895
intro 5261
intro 5262
mp 4736 1895 5263
intro 5264
dne 5265
mp 2274 5260 5266
intro 5267
mp 4737 1895 1895
intro 5269
intro 5270
mp 4739 1895 5271
intro 5272
dne 5273
mp 4737 5268 5274
intro 5275
mp 3104 1895 1895
intro 5277
intro 5278
mp 4739 1895 5279
intro 5280
dne 5281
mp 3104 5276 5282
intro 5283
mp 4740 5284 1895
mp 4761 1895 5285
intro 5286
gen 5287
mp 4742 1895 5288
intro 5289
dne 5290
mp 37 1895 5291
intro 5292
gen 5293
mp 4745 4760 5294
intro 5295
dne 5296
intro 5297
intro 5298
gen 5299
gen 5300
mp 4662 4733 5301
intro 5302
intro 5303
gen 5304
mp 4667 4726 5305
mp 1349 4658 5306
intro 5307
imp 4745 89
imp 2428 4763
imp 5310 89
imp 5311 89
imp 4471 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
* 678 17
s 5321
= 7 5322
imp 5323 89
all 5324
imp 5325 89
* 1 5322
+ 5327 5
= 112 5328
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
imp 5326 5333
imp 5334 89
imp 5335 89
all 5336
= 262 388
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
imp 377 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
all 5347
spec 405 5 1895
spec 5348 1 5349
spec 403 112 5350
= 262 8
imp 5352 89
imp 2512 5353
imp 5354 89
imp 5355 89
imp 2473 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
* 1199 112
s 5365
= 7 5366
imp 5367 89
all 5368
imp 5369 89
* 1 5366
+ 5371 5
= 127 5372
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
imp 5370 5377
imp 5378 89
imp 5379 89
all 5380
imp 862 89
all 5382
imp 5383 89
= 627 388
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
imp 377 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
all 5394
spec 405 17 1895
spec 5395 5 5396
spec 5384 676 5397
= 627 8
imp 5399 89
imp 4865 5400
imp 5401 89
imp 5402 89
imp 4838 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
= 1386 2445
imp 5412 89
all 5413
imp 5414 89
+ 2450 262
= 17 5416
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
imp 5415 5421
imp 5422 89
imp 5423 89
imp 2443 5424
imp 5425 89
imp 5426 89
imp 248 5427
imp 5428 89
imp 5429 89
imp 231 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
= 262 25
imp 5439 89
imp 2512 5440
imp 5441 89
imp 5442 89
imp 5438 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
spec 5409 5 1895
spec 5446 1 1895
= 262 224
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
imp 222 5455
imp 5456 89
= 262 241
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
imp 239 5462
imp 5463 89
= 805 264
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
imp 261 5469
imp 5470 89
= 805 279
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
imp 277 5476
imp 5477 89
= 805 297
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
imp 295 5483
imp 5484 89
imp 5478 5485
imp 5471 5486
imp 2309 5487
all 5488
all 5489
all 5490
= 262 2555
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
imp 2554 5496
imp 5497 89
imp 5498 89
imp 5491 5499
imp 5500 89
imp 5501 89
imp 5464 5502
imp 5503 89
imp 5504 89
imp 5457 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
spec 4469 112 1895
* 51 112
s 5512
= 216 5513
imp 5514 89
all 5515
imp 5516 89
* 1 5513
+ 5518 0
= 127 5519
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
imp 5517 5524
imp 5525 89
* 232 112
s 5527
= 233 5528
imp 5529 89
all 5530
imp 5531 89
* 1 5528
+ 5533 51
= 127 5534
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
imp 5532 5539
imp 5540 89
* 249 627
s 5542
= 169 5543
imp 5544 89
all 5545
imp 5546 89
* 1 5543
+ 5548 17
= 634 5549
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
imp 5547 5554
imp 5555 89
* 250 627
s 5557
= 7 5558
imp 5559 89
all 5560
imp 5561 89
* 1 5558
+ 5563 5
= 634 5564
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
imp 5562 5569
imp 5570 89
* 289 627
s 5572
= 288 5573
imp 5574 89
all 5575
imp 5576 89
* 1 5573
+ 5578 18
= 634 5579
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
imp 5577 5584
imp 5585 89
imp 5571 5586
imp 5556 5587
imp 1154 5588
all 5589
all 5590
all 5591
* 1159 112
s 5593
= 169 5594
imp 5595 89
all 5596
imp 5597 89
* 1 5594
+ 5599 17
= 127 5600
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
imp 5598 5605
imp 5606 89
imp 5607 89
imp 5592 5608
imp 5609 89
imp 5610 89
imp 5541 5611
imp 5612 89
imp 5613 89
imp 5526 5614
imp 5615 89
spec 5508 17 1895
mp 5526 1895 1895
mp 5541 1895 1895
+ 882 1
= 5620 2658
imp 5621 89
all 5622
imp 5623 89
* 676 634
s 5625
= 780 5626
imp 5627 89
all 5628
imp 5629 89
* 1 5626
+ 5631 112
= 805 5632
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
imp 5630 5637
imp 5638 89
* 882 634
s 5640
= 7 5641
imp 5642 89
all 5643
imp 5644 89
* 1 5641
+ 5646 5
= 805 5647
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
imp 5645 5652
imp 5653 89
s 135
+ 5655 1
* 1120 634
s 5657
= 5656 5658
imp 5659 89
all 5660
imp 5661 89
* 1 5658
+ 5663 135
= 805 5664
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
imp 5662 5669
imp 5670 89
imp 5654 5671
imp 5639 5672
imp 5624 5673
+ 964 1
= 5675 4312
imp 5676 89
all 5677
imp 5678 89
* 678 805
s 5680
= 169 5681
imp 5682 89
all 5683
imp 5684 89
* 1 5681
+ 5686 17
= 838 5687
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
imp 5685 5692
imp 5693 89
* 964 805
s 5695
= 7 5696
imp 5697 89
all 5698
imp 5699 89
* 1 5696
+ 5701 5
= 838 5702
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
imp 5700 5707
imp 5708 89
* 965 805
s 5710
= 288 5711
imp 5712 89
all 5713
imp 5714 89
* 1 5711
+ 5716 18
= 838 5717
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
imp 5715 5722
imp 5723 89
imp 5709 5724
imp 5694 5725
imp 5679 5726
all 5727
s 2474
= 251 5729
imp 5730 89
all 5731
imp 5732 89
* 249 838
s 5734
= 169 5735
imp 5736 89
all 5737
imp 5738 89
* 1 5735
+ 5740 17
= 1680 5741
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
imp 5739 5746
imp 5747 89
* 250 838
s 5749
= 7 5750
imp 5751 89
all 5752
imp 5753 89
* 1 5750
+ 5755 5
= 1680 5756
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
imp 5754 5761
imp 5762 89
* 289 838
s 5764
= 288 5765
imp 5766 89
all 5767
imp 5768 89
* 1 5765
+ 5770 18
= 1680 5771
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
imp 5769 5776
imp 5777 89
imp 5763 5778
imp 5748 5779
imp 5733 5780
all 5781
all 5782
spec 5783 17 1895
spec 5728 5 5784
spec 5674 1 5785
+ 838 1
= 5787 1441
imp 5788 89
all 5789
imp 5790 89
= 5620 1680
imp 5792 89
all 5793
imp 5794 89
+ 1680 1
= 5796 5
imp 5797 89
all 5798
imp 5799 89
= 5620 5
imp 5801 89
all 5802
imp 5803 89
imp 5800 5804
imp 5795 5805
= 5675 17
imp 5807 89
all 5808
imp 5809 89
= 5675 5
imp 5811 89
all 5812
imp 5813 89
imp 108 5814
imp 5810 5815
all 5816
s 168
spec 125 5818 1895
spec 5817 805 5819
spec 5806 952 5820
mp 1154 5821 1895
+ 1190 1
= 5823 1441
imp 5824 89
all 5825
imp 5826 89
= 5787 1190
imp 5828 89
all 5829
imp 5830 89
= 5796 2236
imp 5832 89
all 5833
imp 5834 89
+ 2236 1
= 5836 5
imp 5837 89
all 5838
imp 5839 89
imp 5840 5800
imp 5835 5841
+ 1766 1
= 5843 17
imp 5844 89
all 5845
imp 5846 89
= 5843 5
imp 5848 89
all 5849
imp 5850 89
imp 108 5851
imp 5847 5852
all 5853
spec 125 805 1895
spec 5854 951 5855
spec 5842 952 5856
spec 102 805 1895
mp 5831 5857 5858
= 5823 1190
imp 5860 89
all 5861
imp 5862 89
= 5836 2236
imp 5864 89
all 5865
imp 5866 89
imp 5840 5840
imp 5867 5868
+ 2390 1
= 5870 17
imp 5871 89
all 5872
imp 5873 89
= 5870 5
imp 5875 89
all 5876
imp 5877 89
imp 108 5878
imp 5874 5879
all 5880
spec 125 951 1895
spec 5881 951 5882
spec 5869 952 5883
spec 92 951 1895
mp 5863 5884 5885
spec 102 951 1895
mp 5827 5886 5887
mp 5827 5859 5888
mp 5791 5822 5889
mp 1445 5786 5890
mp 5556 5891 1895
mp 5571 5892 1895
intro 5893
intro 5894
intro 5895
gen 5896
gen 5897
gen 5898
mp 5592 1895 5899
mp 5607 5900 1895
intro 5901
mp 5610 5619 5902
intro 5903
mp 5613 5618 5904
intro 5905
mp 5616 5617 5906
intro 5907
mp 5510 5511 5908
intro 5909
mp 4471 1895 5910
imp 2240 5487
all 5912
all 5913
all 5914
= 169 2246
imp 5916 89
all 5917
imp 5918 89
+ 2251 17
= 262 5920
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
imp 5919 5925
imp 5926 89
imp 5927 89
imp 5915 5928
imp 5929 89
imp 5930 89
imp 5464 5931
imp 5932 89
imp 5933 89
imp 5457 5934
imp 5935 89
imp 5936 89
all 5937
imp 5938 89
spec 2426 112 1895
imp 1194 5588
all 5941
all 5942
all 5943
imp 5944 5380
imp 5945 89
imp 5946 89
imp 5541 5947
imp 5948 89
imp 5949 89
imp 5526 5950
imp 5951 89
spec 5937 17 1895
= 5620 2236
imp 5954 89
all 5955
imp 5956 89
imp 5840 5804
imp 5957 5958
spec 5817 951 5819
spec 5959 952 5960
mp 1194 5961 1895
mp 5827 5962 5887
mp 1445 5786 5963
mp 5556 5964 1895
mp 5571 5965 1895
intro 5966
intro 5967
intro 5968
gen 5969
gen 5970
gen 5971
mp 5944 1895 5972
mp 5379 5973 1895
intro 5974
mp 5946 5619 5975
intro 5976
mp 5949 5618 5977
intro 5978
mp 5952 5953 5979
intro 5980
mp 5939 5940 5981
intro 5982
mp 2428 1895 5983
* 1450 112
s 5985
= 288 5986
imp 5987 89
all 5988
imp 5989 89
* 1 5986
+ 5991 18
= 127 5992
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
imp 5990 5997
imp 5998 89
= 1386 5986
imp 6000 89
all 6001
imp 6002 89
+ 5991 262
= 127 6004
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
imp 6003 6009
imp 6010 89
* 3914 127
s 6012
= 2178 6013
imp 6014 89
all 6015
imp 6016 89
* 1 6013
+ 6018 627
= 262 6019
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
imp 6017 6024
imp 6025 89
= 7 6013
imp 6027 89
all 6028
imp 6029 89
+ 6018 5
= 262 6031
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
imp 6030 6036
imp 6037 89
= 262 1
imp 6038 6039
imp 6026 6040
* 4321 262
s 6042
= 169 6043
imp 6044 89
all 6045
imp 6046 89
* 1 6043
+ 6048 17
= 627 6049
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
imp 6047 6054
imp 6055 89
= 7 6043
imp 6057 89
all 6058
imp 6059 89
+ 6048 5
= 627 6061
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
imp 6060 6066
imp 6067 89
imp 6068 104
imp 6056 6069
all 6070
= 7 5543
imp 6072 89
all 6073
imp 6074 89
+ 5548 5
= 634 6076
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
imp 6075 6081
imp 6082 89
imp 6083 104
imp 5556 6084
all 6085
all 6086
= 805 732
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
imp 731 6092
imp 6093 89
imp 6094 104
imp 5471 6095
all 6096
all 6097
all 6098
spec 745 112 1895
spec 6099 17 6100
spec 6087 964 6101
spec 6071 127 6102
spec 6041 8 6103
mp 6011 6104 1895
+ 1199 1
= 6106 1199
imp 6107 89
all 6108
imp 6109 89
+ 1111 1
= 6111 1111
imp 6112 89
all 6113
imp 6114 89
* 873 127
s 6116
= 780 6117
imp 6118 89
all 6119
imp 6120 89
* 1 6117
+ 6122 112
= 262 6123
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
imp 6121 6128
imp 6129 89
* 1111 127
s 6131
= 7 6132
imp 6133 89
all 6134
imp 6135 89
* 1 6132
+ 6137 5
= 262 6138
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
imp 6136 6143
imp 6144 89
= 5656 6013
imp 6146 89
all 6147
imp 6148 89
+ 6018 135
= 262 6150
imp 6151 89
all 6152
imp 6153 89
imp 6154 89
imp 6149 6155
imp 6156 89
imp 6145 6157
imp 6130 6158
imp 6115 6159
+ 952 1
= 6161 952
imp 6162 89
all 6163
imp 6164 89
* 951 262
s 6166
= 169 6167
imp 6168 89
all 6169
imp 6170 89
* 1 6167
+ 6172 17
= 627 6173
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
imp 6171 6178
imp 6179 89
* 952 262
s 6181
= 7 6182
imp 6183 89
all 6184
imp 6185 89
* 1 6182
+ 6187 5
= 627 6188
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
imp 6186 6193
imp 6194 89
= 288 6043
imp 6196 89
all 6197
imp 6198 89
+ 6048 18
= 627 6200
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
imp 6199 6205
imp 6206 89
imp 6195 6207
imp 6180 6208
imp 6165 6209
all 6210
imp 1445 5588
all 6212
all 6213
spec 6214 262 1895
spec 6211 5 6215
spec 6160 1 6216
spec 92 964 1895
mp 6110 6217 6218
mp 5607 6219 1895
mp 5379 6220 1895
mp 5999 6105 6221
mp 4762 5984 6222
intro 6223
mp 5311 5911 6224
intro 6225
mp 5314 5450 6226
intro 6227
mp 5448 5449 6228
intro 6229
mp 5411 1895 6230
intro 6231
gen 6232
mp 5381 5398 6233
intro 6234
dne 6235
mp 5364 1895 6236
intro 6237
gen 6238
mp 5337 5351 6239
intro 6240
dne 6241
intro 6242
mp 1135 1895 1895
intro 6244
intro 6245
mp 1137 1895 6246
intro 6247
dne 6248
mp 1135 6243 6249
intro 6250
mp 1119 1895 1895
intro 6252
intro 6253
mp 1137 1895 6254
intro 6255
dne 6256
mp 1119 6251 6257
intro 6258
mp 1138 1895 1895
intro 6260
intro 6261
mp 1140 1895 6262
intro 6263
dne 6264
mp 1138 6259 6265
intro 6266
mp 248 1895 1895
intro 6268
intro 6269
mp 1140 1895 6270
intro 6271
dne 6272
mp 248 6267 6273
intro 6274
mp 1141 1895 1895
intro 6276
intro 6277
mp 1143 1895 6278
intro 6279
dne 6280
mp 1141 6275 6281
intro 6282
mp 231 1895 1895
intro 6284
intro 6285
mp 1143 1895 6286
intro 6287
dne 6288
mp 231 6283 6289
intro 6290
mp 1144 6291 1895
mp 5320 1895 6292
intro 6293
gen 6294
mp 1146 1895 6295
intro 6296
dne 6297
mp 5309 1895 6298
intro 6299
gen 6300
mp 1149 1895 6301
intro 6302
dne 6303
intro 6304
gen 6305
gen 6306
mp 1245 5308 6307
intro 6308
= 5 0
* 51 17
s 6311
= 677 6312
imp 6313 89
all 6314
imp 6315 89
* 1 6312
+ 6317 127
= 112 6318
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
imp 6316 6323
imp 6324 89
= 7 6312
imp 6326 89
all 6327
imp 6328 89
+ 6317 5
= 112 6330
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
imp 6329 6335
imp 6336 89
imp 6337 5186
imp 6325 6338
= 169 5513
imp 6340 89
all 6341
imp 6342 89
+ 5518 17
= 127 6344
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
imp 6343 6349
imp 6350 89
= 7 5513
imp 6352 89
all 6353
imp 6354 89
+ 5518 5
= 127 6356
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
imp 6355 6361
imp 6362 89
imp 6363 104
imp 6351 6364
all 6365
= 627 264
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
imp 261 6371
imp 6372 89
= 627 732
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
imp 731 6378
imp 6379 89
imp 6380 104
imp 6373 6381
all 6382
all 6383
all 6384
spec 745 5 1895
spec 6385 1 6386
spec 743 0 6387
spec 6366 17 6388
spec 6339 0 6389
mp 1093 6390 1895
mp 231 6391 1895
intro 6392
mp 1093 1895 1895
intro 6394
intro 6395
mp 1095 1895 6396
intro 6397
dne 6398
mp 1093 6393 6399
intro 6400
mp 310 1895 1895
intro 6402
intro 6403
mp 1095 1895 6404
intro 6405
dne 6406
mp 310 6401 6407
intro 6408
mp 1096 1895 1895
intro 6410
intro 6411
mp 1098 1895 6412
intro 6413
dne 6414
mp 1096 6409 6415
intro 6416
mp 1098 1895 6270
intro 6418
dne 6419
mp 248 6417 6420
intro 6421
mp 1099 1895 1895
intro 6423
intro 6424
mp 1101 1895 6425
intro 6426
dne 6427
mp 1099 6422 6428
intro 6429
mp 1101 1895 6286
intro 6431
dne 6432
mp 231 6430 6433
intro 6434
mp 1102 6435 1895
mp 4181 1895 6436
intro 6437
gen 6438
mp 1104 1895 6439
intro 6440
dne 6441
mp 6310 1895 6442
intro 6443
gen 6444
mp 1107 1895 6445
intro 6446
dne 6447
intro 6448
gen 6449
mp 1110 6309 6450
intro 6451
= 5 51
= 17 51
* 232 17
s 6455
= 677 6456
imp 6457 89
all 6458
imp 6459 89
* 1 6456
+ 6461 127
= 112 6462
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
imp 6460 6467
imp 6468 89
= 7 6456
imp 6470 89
all 6471
imp 6472 89
+ 6461 5
= 112 6474
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
imp 6473 6479
imp 6480 89
imp 6481 5186
imp 6469 6482
= 169 5528
imp 6484 89
all 6485
imp 6486 89
+ 5533 17
= 127 6488
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
imp 6487 6493
imp 6494 89
= 7 5528
imp 6496 89
all 6497
imp 6498 89
+ 5533 5
= 127 6500
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
imp 6499 6505
imp 6506 89
imp 6507 104
imp 6495 6508
all 6509
spec 743 51 6387
spec 6510 17 6511
spec 6483 51 6512
mp 1063 6513 1895
mp 248 6514 1895
intro 6515
mp 1063 1895 1895
intro 6517
intro 6518
mp 1065 1895 6519
intro 6520
dne 6521
mp 1063 6516 6522
intro 6523
mp 338 1895 1895
intro 6525
intro 6526
mp 1065 1895 6527
intro 6528
dne 6529
mp 338 6524 6530
intro 6531
mp 1066 1895 1895
intro 6533
intro 6534
mp 1068 1895 6535
intro 6536
dne 6537
mp 1066 6532 6538
intro 6539
mp 1068 1895 6270
intro 6541
dne 6542
mp 248 6540 6543
intro 6544
mp 1069 1895 1895
intro 6546
intro 6547
mp 1071 1895 6548
intro 6549
dne 6550
mp 1069 6545 6551
intro 6552
mp 1071 1895 6286
intro 6554
dne 6555
mp 231 6553 6556
intro 6557
mp 1072 6558 1895
mp 6454 1895 6559
intro 6560
gen 6561
mp 1074 1895 6562
intro 6563
dne 6564
mp 6453 1895 6565
intro 6566
gen 6567
mp 1077 1895 6568
intro 6569
dne 6570
intro 6571
gen 6572
mp 1081 6452 6573
intro 6574
+ 676 17
+ 6576 1
= 6577 135
imp 6578 89
all 6579
imp 6580 89
= 1041 6576
imp 6582 89
all 6583
imp 6584 89
+ 3464 1
+ 678 112
= 6586 6587
imp 6588 89
all 6589
imp 6590 89
+ 6587 1
= 6592 5
imp 6593 89
all 6594
imp 6595 89
= 6586 5
imp 6597 89
all 6598
imp 6599 89
imp 6596 6600
imp 6591 6601
+ 1521 1
= 6603 17
imp 6604 89
all 6605
imp 6606 89
= 6603 5
imp 6608 89
all 6609
imp 6610 89
imp 108 6611
imp 6607 6612
all 6613
+ 249 5
spec 125 5655 1895
spec 6614 6615 6616
spec 6602 25 6617
= 5655 6615
= 1040 1
imp 6620 6600
spec 110 5655 1895
spec 6621 6615 6622
= 1 6576
s 128
= 677 6625
spec 11 112 1895
spec 6626 5 6627
refl 6615
law 6629
subst 6624 6615 5655 6628 6630
mp 6619 6623 6631
mp 6585 6618 6632
= 6592 2171
imp 6634 89
all 6635
imp 6636 89
imp 121 6637
imp 2166 6638
spec 2191 5 2208
spec 6639 1 6640
mp 1039 6641 1895
mp 108 6642 1895
mp 6581 6633 6643
intro 6644
intro 6645
gen 6646
gen 6647
gen 6648
gen 6649
mp 1051 6575 6650
intro 6651
imp 1034 1007
all 6653
imp 1108 89
all 6655
imp 6656 89
ind 1034
spec 6655 0 1895
mp 325 6659 1895
intro 6660
mp 6657 6658 6661
spec 1007 1 1895
intro 6663
gen 6664
mp 6654 6662 6665
mp 1035 6652 6666
intro 6667
imp 1150 89
all 6669
imp 6670 89
imp 1007 6671
all 6672
imp 1078 89
all 6674
imp 6675 89
ind 1007
spec 6674 51 1895
mp 353 6678 1895
intro 6679
mp 6676 6677 6680
imp 3874 89
all 6682
imp 6683 89
imp 4548 89
imp 1341 6685
spec 1003 5 1895
spec 6686 1 6687
mp 912 6688 1895
imp 1480 89
all 6690
imp 6691 89
spec 6690 13 1895
mp 995 1895 1895
intro 6694
intro 6695
mp 997 1895 6696
intro 6697
dne 6698
mp 995 6693 6699
intro 6700
mp 6692 1895 6701
intro 6702
gen 6703
mp 1000 6689 6704
intro 6705
dne 6706
mp 6684 1895 6707
intro 6708
gen 6709
mp 1006 1895 6710
intro 6711
dne 6712
intro 6713
gen 6714
mp 6673 6681 6715
mp 1008 6668 6716
intro 6717
= 4587 1452
imp 6719 89
all 6720
imp 6721 89
+ 1457 3468
= 17 6723
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
imp 6722 6728
imp 6729 89
imp 6730 89
imp 1449 6731
imp 6732 89
imp 6733 89
imp 248 6734
imp 6735 89
imp 6736 89
imp 231 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
imp 3075 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
+ 112 627
s 6752
+ 6753 1
= 6754 3916
imp 6755 89
all 6756
imp 6757 89
+ 3921 6752
= 17 6759
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
imp 6758 6764
imp 6765 89
imp 6766 89
imp 3913 6767
imp 6768 89
imp 6769 89
imp 248 6770
imp 6771 89
imp 6772 89
imp 231 6773
imp 6774 89
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
imp 2577 6782
imp 6783 89
imp 6784 89
all 6785
imp 6786 89
+ 112 634
s 6788
+ 6789 1
= 6790 4323
imp 6791 89
all 6792
imp 6793 89
+ 4328 6788
= 17 6795
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
imp 6794 6800
imp 6801 89
imp 6802 89
imp 4320 6803
imp 6804 89
imp 6805 89
imp 248 6806
imp 6807 89
imp 6808 89
imp 231 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
imp 2638 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
spec 6821 1 1895
= 127 224
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
imp 222 6829
imp 6830 89
= 127 241
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
imp 239 6836
imp 6837 89
= 634 264
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
imp 261 6843
imp 6844 89
= 634 279
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
imp 277 6850
imp 6851 89
= 634 297
imp 6853 89
all 6854
imp 6855 89
imp 6856 89
imp 295 6857
imp 6858 89
imp 6852 6859
imp 6845 6860
imp 1154 6861
all 6862
all 6863
all 6864
= 169 1161
imp 6866 89
all 6867
imp 6868 89
+ 1166 17
= 127 6870
imp 6871 89
all 6872
imp 6873 89
imp 6874 89
imp 6869 6875
imp 6876 89
imp 6877 89
imp 6865 6878
imp 6879 89
imp 6880 89
imp 6838 6881
imp 6882 89
imp 6883 89
imp 6831 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
spec 2575 17 1895
= 216 6312
imp 6891 89
all 6892
imp 6893 89
+ 6317 0
= 112 6895
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
imp 6894 6900
imp 6901 89
= 233 6456
imp 6903 89
all 6904
imp 6905 89
+ 6461 51
= 112 6907
imp 6908 89
all 6909
imp 6910 89
imp 6911 89
imp 6906 6912
imp 6913 89
= 169 514
imp 6915 89
all 6916
imp 6917 89
* 1 514
+ 6919 17
= 627 6920
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
imp 6918 6925
imp 6926 89
* 250 262
s 6928
= 7 6929
imp 6930 89
all 6931
imp 6932 89
* 1 6929
+ 6934 5
= 627 6935
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
imp 6933 6940
imp 6941 89
* 289 262
s 6943
= 288 6944
imp 6945 89
all 6946
imp 6947 89
* 1 6944
+ 6949 18
= 627 6950
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
imp 6948 6955
imp 6956 89
imp 6942 6957
imp 6927 6958
imp 916 6959
all 6960
all 6961
all 6962
imp 6963 5336
imp 6964 89
imp 6965 89
imp 6914 6966
imp 6967 89
imp 6968 89
imp 6902 6969
imp 6970 89
spec 6887 5 1895
mp 6902 1895 1895
mp 6914 1895 1895
= 5620 1190
imp 6975 89
all 6976
imp 6977 89
* 676 627
s 6979
= 780 6980
imp 6981 89
all 6982
imp 6983 89
* 1 6980
+ 6985 112
= 634 6986
imp 6987 89
all 6988
imp 6989 89
imp 6990 89
imp 6984 6991
imp 6992 89
* 882 627
s 6994
= 7 6995
imp 6996 89
all 6997
imp 6998 89
* 1 6995
+ 7000 5
= 634 7001
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
imp 6999 7006
imp 7007 89
* 1120 627
s 7009
= 5656 7010
imp 7011 89
all 7012
imp 7013 89
* 1 7010
+ 7015 135
= 634 7016
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
imp 7014 7021
imp 7022 89
imp 7008 7023
imp 6993 7024
imp 6978 7025
= 5675 2236
imp 7027 89
all 7028
imp 7029 89
* 678 634
s 7031
= 169 7032
imp 7033 89
all 7034
imp 7035 89
* 1 7032
+ 7037 17
= 805 7038
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
imp 7036 7043
imp 7044 89
* 964 634
s 7046
= 7 7047
imp 7048 89
all 7049
imp 7050 89
* 1 7047
+ 7052 5
= 805 7053
imp 7054 89
all 7055
imp 7056 89
imp 7057 89
imp 7051 7058
imp 7059 89
* 965 634
s 7061
= 288 7062
imp 7063 89
all 7064
imp 7065 89
* 1 7062
+ 7067 18
= 805 7068
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
imp 7066 7073
imp 7074 89
imp 7060 7075
imp 7045 7076
imp 7030 7077
all 7078
* 249 805
s 7080
= 169 7081
imp 7082 89
all 7083
imp 7084 89
* 1 7081
+ 7086 17
= 838 7087
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
imp 7085 7092
imp 7093 89
* 250 805
s 7095
= 7 7096
imp 7097 89
all 7098
imp 7099 89
* 1 7096
+ 7101 5
= 838 7102
imp 7103 89
all 7104
imp 7105 89
imp 7106 89
imp 7100 7107
imp 7108 89
* 289 805
s 7110
= 288 7111
imp 7112 89
all 7113
imp 7114 89
* 1 7111
+ 7116 18
= 838 7117
imp 7118 89
all 7119
imp 7120 89
imp 7121 89
imp 7115 7122
imp 7123 89
imp 7109 7124
imp 7094 7125
imp 2394 7126
all 7127
all 7128
spec 7129 17 1895
spec 7079 5 7130
spec 7026 1 7131
+ 805 1
= 7133 951
imp 7134 89
all 7135
imp 7136 89
= 5620 838
imp 7138 89
all 7139
imp 7140 89
= 5787 5
imp 7142 89
all 7143
imp 7144 89
imp 7145 5804
imp 7141 7146
spec 5817 634 5819
spec 7147 873 7148
mp 916 7149 1895
spec 102 634 1895
mp 7137 7150 7151
mp 1280 7132 7152
mp 6927 7153 1895
mp 6942 7154 1895
intro 7155
intro 7156
intro 7157
gen 7158
gen 7159
gen 7160
mp 6963 1895 7161
mp 5335 7162 1895
intro 7163
mp 6965 6974 7164
intro 7165
mp 6968 6973 7166
intro 7167
mp 6971 6972 7168
intro 7169
mp 6889 6890 7170
intro 7171
mp 2577 1895 7172
= 169 1441
imp 7174 89
all 7175
imp 7176 89
imp 643 395
imp 7177 7178
all 7179
all 7180
imp 7181 89
imp 6766 7182
imp 7183 89
imp 7184 89
all 7185
imp 7186 89
imp 7187 89
all 7188
= 169 2658
imp 7190 89
all 7191
imp 7192 89
imp 7193 815
all 7194
all 7195
imp 7196 89
imp 4363 7197
imp 7198 89
imp 7199 89
all 7200
imp 7201 89
imp 7202 89
all 7203
imp 7204 89
imp 847 395
imp 798 7206
all 7207
all 7208
imp 7209 89
imp 794 7210
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
all 7218
= 1680 807
imp 7220 89
all 7221
imp 7222 89
imp 7223 89
imp 804 7224
imp 7225 89
imp 7226 395
imp 798 7227
all 7228
all 7229
imp 7230 89
imp 794 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
all 7239
all 7240
spec 830 17 1895
spec 7241 5 7242
spec 7219 882 7243
spec 7205 3554 7244
+ 127 634
s 7246
+ 7247 1
= 7248 4323
imp 7249 89
all 7250
imp 7251 89
+ 4328 7246
= 17 7253
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
imp 7252 7258
imp 7259 89
imp 7260 89
imp 4320 7261
imp 7262 89
imp 7263 89
imp 248 7264
imp 7265 89
imp 7266 89
imp 231 7267
imp 7268 89
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
imp 5733 306
all 7276
all 7277
all 7278
+ 262 805
s 7280
+ 7281 1
s 1441
* 7283 5
s 7284
= 7282 7285
imp 7286 89
all 7287
imp 7288 89
* 1 7285
+ 7290 7280
= 17 7291
imp 7292 89
all 7293
imp 7294 89
imp 7295 89
imp 7289 7296
imp 7297 89
imp 7298 89
imp 7279 7299
imp 7300 89
imp 7301 89
imp 248 7302
imp 7303 89
imp 7304 89
imp 231 7305
imp 7306 89
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
all 7311
imp 7312 89
= 112 224
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
imp 222 7318
imp 7319 89
= 112 241
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
imp 239 7325
imp 7326 89
= 627 279
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
imp 277 7332
imp 7333 89
= 627 297
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
imp 295 7339
imp 7340 89
imp 7334 7341
imp 6373 7342
imp 4316 7343
all 7344
all 7345
all 7346
= 112 7253
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
imp 7252 7352
imp 7353 89
imp 7354 89
imp 7347 7355
imp 7356 89
imp 7357 89
imp 7327 7358
imp 7359 89
imp 7360 89
imp 7320 7361
imp 7362 89
imp 7363 89
all 7364
imp 7365 89
spec 7311 5 1895
spec 7364 1 1895
* 51 127
s 7369
= 216 7370
imp 7371 89
all 7372
imp 7373 89
* 1 7370
+ 7375 0
= 262 7376
imp 7377 89
all 7378
imp 7379 89
imp 7380 89
imp 7374 7381
imp 7382 89
= 216 1111
imp 7384 89
all 7385
imp 7386 89
= 216 952
imp 7388 89
all 7389
imp 7390 89
* 51 262
s 7392
= 7 7393
imp 7394 89
all 7395
imp 7396 89
* 1 7393
+ 7398 5
= 627 7399
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
imp 7397 7404
imp 7405 89
imp 7406 6337
imp 7391 7407
spec 7180 0 1895
spec 7408 0 7409
spec 329 1159 1895
mp 7387 7410 7411
mp 7383 7412 1895
mp 231 1895 7413
* 232 127
s 7415
= 233 7416
imp 7417 89
all 7418
imp 7419 89
* 1 7416
+ 7421 51
= 262 7422
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
imp 7420 7427
imp 7428 89
= 233 1111
imp 7430 89
all 7431
imp 7432 89
= 233 952
imp 7434 89
all 7435
imp 7436 89
* 232 262
s 7438
= 7 7439
imp 7440 89
all 7441
imp 7442 89
* 1 7439
+ 7444 5
= 627 7445
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
imp 7443 7450
imp 7451 89
imp 7452 6481
imp 7437 7453
spec 7180 51 1895
spec 7454 51 7455
= 216 873
imp 7457 89
all 7458
imp 7459 89
imp 414 3749
spec 175 51 1895
spec 7461 1159 7462
spec 329 627 1895
mp 7460 7463 7464
mp 7433 7456 7465
mp 7429 7466 1895
mp 248 1895 7467
= 17 838
imp 7469 89
* 289 634
s 7471
= 288 7472
imp 7473 89
all 7474
imp 7475 89
* 1 7472
+ 7477 18
= 805 7478
imp 7479 89
all 7480
imp 7481 89
imp 7482 89
imp 7476 7483
imp 7484 89
+ 289 1
= 7486 2658
imp 7487 89
all 7488
imp 7489 89
+ 1120 1
= 7491 4312
imp 7492 89
all 7493
imp 7494 89
* 1120 805
s 7496
= 7 7497
imp 7498 89
all 7499
imp 7500 89
* 1 7497
+ 7502 5
= 838 7503
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
imp 7501 7508
imp 7509 89
* 1120 262
s 7511
= 7 7512
imp 7513 89
all 7514
imp 7515 89
* 1 7512
+ 7517 5
= 627 7518
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
imp 7516 7523
imp 7524 89
imp 7510 7525
imp 7495 7526
= 169 5729
imp 7528 89
all 7529
imp 7530 89
* 168 838
s 7532
= 7 7533
imp 7534 89
all 7535
imp 7536 89
* 1 7533
+ 7538 5
= 1680 7539
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
imp 7537 7544
imp 7545 89
imp 7546 643
imp 7531 7547
all 7548
spec 7549 5818 1895
spec 7527 8 7550
= 7491 6
imp 7552 89
all 7553
imp 7554 89
imp 5804 7555
spec 175 5818 1895
spec 7556 1190 7557
mp 2240 7558 1895
mp 7490 7551 7559
* 250 634
s 7561
= 7 7562
imp 7563 89
all 7564
imp 7565 89
* 1 7562
+ 7567 5
= 805 7568
imp 7569 89
all 7570
imp 7571 89
imp 7572 89
imp 7566 7573
imp 7574 89
* 249 634
s 7576
= 169 7577
imp 7578 89
all 7579
imp 7580 89
* 1 7577
+ 7582 17
= 805 7583
imp 7584 89
all 7585
imp 7586 89
imp 7587 89
imp 7581 7588
imp 7589 89
= 5620 2390
imp 7591 89
all 7592
imp 7593 89
* 676 805
s 7595
= 780 7596
imp 7597 89
all 7598
imp 7599 89
* 1 7596
+ 7601 112
= 838 7602
imp 7603 89
all 7604
imp 7605 89
imp 7606 89
imp 7600 7607
imp 7608 89
* 882 805
s 7610
= 7 7611
imp 7612 89
all 7613
imp 7614 89
* 1 7611
+ 7616 5
= 838 7617
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
imp 7615 7622
imp 7623 89
= 5656 7497
imp 7625 89
all 7626
imp 7627 89
+ 7502 135
= 838 7629
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
imp 7628 7634
imp 7635 89
imp 7624 7636
imp 7609 7637
imp 7594 7638
= 5675 2474
imp 7640 89
all 7641
imp 7642 89
* 678 838
s 7644
= 169 7645
imp 7646 89
all 7647
imp 7648 89
* 1 7645
+ 7650 17
= 1680 7651
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
imp 7649 7656
imp 7657 89
* 964 838
s 7659
= 7 7660
imp 7661 89
all 7662
imp 7663 89
* 1 7660
+ 7665 5
= 1680 7666
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
imp 7664 7671
imp 7672 89
* 965 838
s 7674
= 288 7675
imp 7676 89
all 7677
imp 7678 89
* 1 7675
+ 7680 18
= 1680 7681
imp 7682 89
all 7683
imp 7684 89
imp 7685 89
imp 7679 7686
imp 7687 89
imp 7673 7688
imp 7658 7689
imp 7643 7690
all 7691
* 249 1680
s 7693
= 169 7694
imp 7695 89
all 7696
imp 7697 89
* 1 7694
+ 7699 17
= 1766 7700
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
imp 7698 7705
imp 7706 89
* 250 1680
s 7708
= 7 7709
imp 7710 89
all 7711
imp 7712 89
* 1 7709
+ 7714 5
= 1766 7715
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
imp 7713 7720
imp 7721 89
* 289 1680
s 7723
= 288 7724
imp 7725 89
all 7726
imp 7727 89
* 1 7724
+ 7729 18
= 1766 7730
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
imp 7728 7735
imp 7736 89
imp 7722 7737
imp 7707 7738
imp 2653 7739
all 7740
all 7741
spec 7742 17 1895
spec 7692 5 7743
spec 7639 1 7744
mp 2240 7745 1895
= 780 2658
imp 7747 89
all 7748
imp 7749 89
all 7549
s 2649
= 169 7752
imp 7753 89
all 7754
imp 7755 89
* 168 1680
s 7757
= 7 7758
imp 7759 89
all 7760
imp 7761 89
* 1 7758
+ 7763 5
= 1766 7764
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
imp 7762 7769
imp 7770 89
imp 7771 814
imp 7756 7772
all 7773
all 7774
= 677 4312
imp 7776 89
all 7777
imp 7778 89
* 676 262
s 7780
= 7 7781
imp 7782 89
all 7783
imp 7784 89
* 1 7781
+ 7786 5
= 627 7787
imp 7788 89
all 7789
imp 7790 89
imp 7791 89
imp 7785 7792
imp 7793 89
= 7 7596
imp 7795 89
all 7796
imp 7797 89
+ 7601 5
= 838 7799
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
imp 7798 7804
imp 7805 89
imp 7794 7806
imp 7779 7807
imp 7775 7808
s 5046
= 169 7810
imp 7811 89
all 7812
imp 7813 89
* 168 1766
s 7815
= 7 7816
imp 7817 89
all 7818
imp 7819 89
* 1 7816
+ 7821 5
= 1848 7822
imp 7823 89
all 7824
imp 7825 89
imp 7826 89
imp 7820 7827
imp 7828 89
imp 7829 847
imp 7814 7830
all 7831
all 7832
imp 643 7546
imp 7531 7834
imp 7833 7835
all 7836
* 168 1848
s 7838
= 7 7839
imp 7840 89
all 7841
imp 7842 89
* 1 7839
+ 7844 5
= 2648 7845
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
imp 7843 7850
imp 7851 89
imp 7852 7546
imp 626 7853
all 7854
all 7855
imp 814 7771
imp 855 7857
imp 7856 7858
all 7859
all 7860
* 168 2648
s 7862
= 7 7863
imp 7864 89
all 7865
imp 7866 89
* 1 7863
+ 7868 5
= 4976 7869
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
imp 7867 7874
imp 7875 89
= 1766 636
imp 7877 89
all 7878
imp 7879 89
imp 7880 89
imp 633 7881
imp 7882 89
imp 7876 7883
imp 626 7884
all 7885
all 7886
= 838 758
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
imp 756 7892
imp 7893 89
imp 7894 7829
imp 855 7895
imp 7887 7896
all 7897
all 7898
all 7899
* 168 4976
s 7901
= 7 7902
imp 7903 89
all 7904
imp 7905 89
v n15
* 1 7902
+ 7908 5
= 7907 7909
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
imp 7906 7914
imp 7915 89
imp 7916 643
imp 626 7917
all 7918
all 7919
imp 862 7852
imp 855 7921
imp 7920 7922
all 7923
all 7924
all 7925
all 7926
v n16
= 7928 840
imp 7929 89
all 7930
imp 7931 89
imp 7932 89
imp 837 7933
imp 7934 89
imp 7935 643
imp 626 7936
all 7937
all 7938
= 4976 636
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
imp 633 7944
imp 7945 89
imp 862 7946
imp 855 7947
imp 7939 7948
all 7949
all 7950
all 7951
all 7952
all 7953
spec 871 634 1895
spec 7954 627 7955
spec 7927 127 7956
spec 7900 112 7957
spec 7861 1441 7958
spec 7837 17 7959
spec 7809 5 7960
mp 7751 7961 1895
= 780 250
imp 7963 89
all 7964
imp 7965 89
= 677 882
imp 7967 89
all 7968
imp 7969 89
imp 5804 2289
imp 7970 7971
spec 2302 5818 2303
spec 7972 1441 7973
spec 102 168 1895
mp 7966 7974 7975
mp 3909 7976 1895
mp 7750 7962 7977
mp 271 7978 1895
mp 7590 7746 7979
= 5620 4312
imp 7981 89
all 7982
imp 7983 89
* 882 262
s 7985
= 7 7986
imp 7987 89
all 7988
imp 7989 89
* 1 7986
+ 7991 5
= 627 7992
imp 7993 89
all 7994
imp 7995 89
imp 7996 89
imp 7990 7997
imp 7998 89
imp 7999 7624
imp 7984 8000
imp 7775 8001
spec 7837 168 7959
spec 8002 1 8003
mp 7751 8004 1895
mp 3909 8005 1895
mp 286 8006 1895
mp 7575 7980 8007
mp 7485 7560 8008
intro 8009
= 780 1680
imp 8011 89
all 8012
imp 8013 89
= 5620 6
imp 8015 89
all 8016
imp 8017 89
imp 2289 8018
spec 175 168 1895
spec 8019 838 8020
= 113 1680
imp 8022 89
all 8023
imp 8024 89
imp 5186 89
imp 8026 2289
imp 750 8027
spec 210 17 1895
spec 8028 838 8029
= 780 2236
imp 8031 89
all 8032
imp 8033 89
= 677 6
imp 8035 89
all 8036
imp 8037 89
imp 8038 750
spec 437 17 1895
spec 8039 838 8040
imp 8018 2289
spec 437 168 1895
spec 8042 1190 8043
mp 3909 8044 1895
mp 8034 8041 8045
mp 8025 8030 8046
mp 7470 8047 1895
mp 8014 8021 8048
mp 2240 8010 8049
mp 304 1895 8050
intro 8051
s 4884
+ 8053 1
s 4011
* 8055 262
s 8056
= 8054 8057
imp 8058 89
all 8059
imp 8060 89
* 1 8057
+ 8062 4884
= 627 8063
imp 8064 89
all 8065
imp 8066 89
imp 8067 89
imp 8061 8068
imp 8069 89
subst 3766 17 838 1895 4019
+ 5 17
s 8072
+ 8073 1
s 4312
* 8075 262
s 8076
= 8074 8077
imp 8078 89
all 8079
imp 8080 89
* 1 8077
+ 8082 8072
= 627 8083
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
imp 8081 8088
imp 8089 89
* 2236 127
s 8091
= 169 8092
imp 8093 89
all 8094
imp 8095 89
* 1 8092
+ 8097 17
= 262 8098
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
imp 8096 8103
imp 8104 89
= 2178 8092
imp 8106 89
all 8107
imp 8108 89
+ 8097 627
= 262 8110
imp 8111 89
all 8112
imp 8113 89
imp 8114 89
imp 8109 8115
imp 8116 89
* 2390 262
s 8118
= 2192 8119
imp 8120 89
all 8121
imp 8122 89
* 1 8119
+ 8124 634
= 627 8125
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
imp 8123 8130
imp 8131 89
= 7 8119
imp 8133 89
all 8134
imp 8135 89
+ 8124 5
= 627 8137
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
imp 8136 8142
imp 8143 89
imp 8144 4883
imp 8132 8145
* 2474 627
s 8147
= 169 8148
imp 8149 89
all 8150
imp 8151 89
* 1 8148
+ 8153 17
= 634 8154
imp 8155 89
all 8156
imp 8157 89
imp 8158 89
imp 8152 8159
imp 8160 89
= 7 8148
imp 8162 89
all 8163
imp 8164 89
+ 8153 5
= 634 8166
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
imp 8165 8171
imp 8172 89
imp 8173 104
imp 8161 8174
all 8175
= 7 7577
imp 8177 89
all 8178
imp 8179 89
+ 7582 5
= 805 8181
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
imp 8180 8186
imp 8187 89
imp 8188 104
imp 7590 8189
all 8190
all 8191
= 838 264
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
imp 261 8197
imp 8198 89
= 838 732
imp 8200 89
all 8201
imp 8202 89
imp 8203 89
imp 731 8204
imp 8205 89
imp 8206 104
imp 8199 8207
all 8208
all 8209
all 8210
spec 745 127 1895
spec 8211 112 8212
spec 8192 838 8213
spec 8176 262 8214
spec 8146 5 8215
* 2236 634
s 8217
= 2178 8218
imp 8219 89
all 8220
imp 8221 89
* 1 8218
+ 8223 627
= 805 8224
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
imp 8222 8229
imp 8230 89
= 5836 2658
imp 8232 89
all 8233
imp 8234 89
= 5870 4312
imp 8236 89
all 8237
imp 8238 89
* 2390 805
s 8240
= 7 8241
imp 8242 89
all 8243
imp 8244 89
* 1 8241
+ 8246 5
= 838 8247
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
imp 8245 8252
imp 8253 89
imp 8254 8144
imp 8239 8255
spec 7549 838 1895
spec 8256 262 8257
= 5870 2390
imp 8259 89
all 8260
imp 8261 89
imp 5878 5878
imp 8262 8263
+ 2474 1
= 8265 17
imp 8266 89
all 8267
imp 8268 89
= 8265 5
imp 8270 89
all 8271
imp 8272 89
imp 108 8273
imp 8269 8274
all 8275
spec 125 1190 1895
spec 8276 1190 8277
spec 8264 1441 8278
spec 92 1190 1895
mp 5867 8279 8280
spec 102 1190 1895
mp 8235 8281 8282
mp 8235 8258 8283
mp 8231 8284 1895
mp 8117 8216 8285
* 6 262
s 8287
= 780 8288
imp 8289 89
all 8290
imp 8291 89
* 1 8288
+ 8293 112
= 627 8294
imp 8295 89
all 8296
imp 8297 89
imp 8298 89
imp 8292 8299
imp 8300 89
subst 8301 17 838 1895 1895
mp 8105 8286 8302
+ 634 5
s 8304
+ 8305 1
= 8306 8077
imp 8307 89
all 8308
imp 8309 89
+ 8082 8304
= 627 8311
imp 8312 89
all 8313
imp 8314 89
imp 8315 89
imp 8310 8316
imp 8317 89
* 2658 127
s 8319
= 7 8320
imp 8321 89
all 8322
imp 8323 89
* 1 8320
+ 8325 5
= 262 8326
imp 8327 89
all 8328
imp 8329 89
imp 8330 89
imp 8324 8331
imp 8332 89
= 5823 8320
imp 8334 89
all 8335
imp 8336 89
+ 8325 838
= 262 8338
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
imp 8337 8343
imp 8344 89
* 4312 262
s 8346
= 5836 8347
imp 8348 89
all 8349
imp 8350 89
* 1 8347
+ 8352 1680
= 627 8353
imp 8354 89
all 8355
imp 8356 89
imp 8357 89
imp 8351 8358
imp 8359 89
= 7 8347
imp 8361 89
all 8362
imp 8363 89
+ 8352 5
= 627 8365
imp 8366 89
all 8367
imp 8368 89
imp 8369 89
imp 8364 8370
imp 8371 89
= 838 1
imp 8372 8373
imp 8360 8374
* 5729 627
s 8376
= 169 8377
imp 8378 89
all 8379
imp 8380 89
* 1 8377
+ 8382 17
= 634 8383
imp 8384 89
all 8385
imp 8386 89
imp 8387 89
imp 8381 8388
imp 8389 89
= 7 8377
imp 8391 89
all 8392
imp 8393 89
+ 8382 5
= 634 8395
imp 8396 89
all 8397
imp 8398 89
imp 8399 89
imp 8394 8400
imp 8401 89
imp 8402 104
imp 8390 8403
all 8404
spec 8192 1190 8213
spec 8405 805 8406
spec 8375 1 8407
* 2658 634
s 8409
= 5823 8410
imp 8411 89
all 8412
imp 8413 89
* 1 8410
+ 8415 838
= 805 8416
imp 8417 89
all 8418
imp 8419 89
imp 8420 89
imp 8414 8421
imp 8422 89
+ 2658 1
= 8424 2658
imp 8425 89
all 8426
imp 8427 89
+ 4312 1
= 8429 4312
imp 8430 89
all 8431
imp 8432 89
* 4312 805
s 8434
= 7 8435
imp 8436 89
all 8437
imp 8438 89
* 1 8435
+ 8440 5
= 838 8441
imp 8442 89
all 8443
imp 8444 89
imp 8445 89
imp 8439 8446
imp 8447 89
imp 8448 8372
imp 8433 8449
spec 7549 1190 1895
spec 8450 805 8451
spec 92 1441 1895
mp 8428 8452 8453
mp 8423 8454 1895
mp 8345 8408 8455
* 4011 262
s 8457
= 169 8458
imp 8459 89
all 8460
imp 8461 89
* 1 8458
+ 8463 17
= 627 8464
imp 8465 89
all 8466
imp 8467 89
imp 8468 89
imp 8462 8469
imp 8470 89
subst 8471 17 838 1895 1895
mp 8333 8456 8472
subst 8318 805 1 8473 1895
subst 8090 262 5 8303 8474
subst 8070 838 17 8071 8475
mp 304 1895 8476
intro 8477
mp 7470 8052 8478
intro 8479
dne 8480
intro 8481
intro 8482
intro 8483
gen 8484
gen 8485
gen 8486
mp 3913 1895 8487
mp 6766 8488 1895
intro 8489
mp 6769 7468 8490
intro 8491
mp 6772 7414 8492
intro 8493
mp 6775 7368 8494
intro 8495
mp 7366 7367 8496
intro 8497
intro 8498
mp 7181 1895 1895
intro 8500
intro 8501
mp 7183 1895 8502
intro 8503
dne 8504
mp 7181 8499 8505
intro 8506
mp 6766 1895 1895
intro 8508
intro 8509
mp 7183 1895 8510
intro 8511
dne 8512
mp 6766 8507 8513
intro 8514
mp 7184 8515 1895
mp 7313 1895 8516
intro 8517
gen 8518
mp 7186 1895 8519
intro 8520
dne 8521
mp 7275 1895 8522
intro 8523
gen 8524
mp 7189 7245 8525
intro 8526
dne 8527
mp 6781 7173 8528
intro 8529
mp 6784 6824 8530
intro 8531
mp 6823 1895 8532
intro 8533
gen 8534
mp 5337 5351 8535
intro 8536
dne 8537
intro 8538
mp 897 1895 1895
intro 8540
intro 8541
mp 899 1895 8542
intro 8543
dne 8544
mp 897 8539 8545
intro 8546
mp 881 1895 1895
intro 8548
intro 8549
mp 899 1895 8550
intro 8551
dne 8552
mp 881 8547 8553
intro 8554
mp 900 1895 1895
intro 8556
intro 8557
mp 902 1895 8558
intro 8559
dne 8560
mp 900 8555 8561
intro 8562
mp 902 1895 6270
intro 8564
dne 8565
mp 248 8563 8566
intro 8567
mp 903 1895 1895
intro 8569
intro 8570
mp 905 1895 8571
intro 8572
dne 8573
mp 903 8568 8574
intro 8575
mp 905 1895 6286
intro 8577
dne 8578
mp 231 8576 8579
intro 8580
mp 906 8581 1895
mp 6787 1895 8582
intro 8583
gen 8584
mp 908 1895 8585
intro 8586
dne 8587
mp 6751 1895 8588
intro 8589
gen 8590
mp 911 1895 8591
intro 8592
dne 8593
intro 8594
gen 8595
gen 8596
mp 1004 6718 8597
intro 8598
imp 8188 89
all 8600
imp 847 89
all 8602
imp 8603 89
= 1680 388
imp 8605 89
all 8606
imp 8607 89
imp 8608 89
imp 377 8609
imp 8610 89
imp 8611 89
all 8612
imp 8613 89
all 8614
spec 405 627 1895
spec 8615 262 8616
spec 8604 5 8617
= 7 514
imp 8619 89
all 8620
imp 8621 89
+ 6919 5
= 627 8623
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
imp 8622 8628
imp 8629 89
= 169 6980
imp 8631 89
all 8632
imp 8633 89
+ 6985 17
= 634 8635
imp 8636 89
all 8637
imp 8638 89
imp 8639 89
imp 8634 8640
imp 8641 89
= 7 6980
imp 8643 89
all 8644
imp 8645 89
+ 6985 5
= 634 8647
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
imp 8646 8652
imp 8653 89
imp 8654 104
imp 8642 8655
= 7 7032
imp 8657 89
all 8658
imp 8659 89
+ 7037 5
= 805 8661
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
imp 8660 8666
imp 8667 89
imp 8668 104
imp 7045 8669
all 8670
= 7 7081
imp 8672 89
all 8673
imp 8674 89
+ 7086 5
= 838 8676
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
imp 8675 8681
imp 8682 89
imp 8683 104
imp 7094 8684
all 8685
all 8686
= 1680 264
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
imp 261 8692
imp 8693 89
= 1680 732
imp 8695 89
all 8696
imp 8697 89
imp 8698 89
imp 731 8699
imp 8700 89
imp 8701 104
imp 8694 8702
all 8703
all 8704
all 8705
spec 745 262 1895
spec 8706 127 8707
spec 8687 17 8708
spec 8671 1 8709
spec 8656 5 8710
= 780 127
imp 8712 89
all 8713
imp 8714 89
= 677 262
imp 8716 89
all 8717
imp 8718 89
imp 7806 8654
imp 8719 8720
imp 7546 814
imp 798 8722
all 8723
spec 8724 17 1895
spec 8721 1 8725
mp 8715 8726 1895
mp 8188 8727 1895
mp 8630 8711 8728
mp 6927 8729 1895
subst 7806 1 5 8730 1895
mp 7590 1895 8731
intro 8732
gen 8733
mp 8601 8618 8734
intro 8735
dne 8736
intro 8737
intro 8738
intro 8739
gen 8740
gen 8741
gen 8742
gen 8743
gen 8744
gen 8745
gen 8746
mp 872 8599 8747
intro 8748
imp 494 453
imp 414 8750
all 8751
+ 262 17
+ 8753 1
= 8754 5
imp 8755 89
all 8756
imp 8757 89
imp 8758 89
imp 8752 8759
imp 8760 89
imp 8761 89
imp 414 8762
imp 8763 89
imp 8764 89
all 8765
+ 4413 1
= 8767 5
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
imp 456 8772
imp 8773 89
imp 8774 89
imp 414 8775
imp 8776 89
imp 8777 89
all 8778
imp 8779 89
spec 466 113 1895
spec 8780 5 8781
= 169 634
imp 8783 89
all 8784
imp 8785 89
imp 8786 7206
all 8787
all 8788
imp 8789 89
imp 1257 8790
imp 8791 89
imp 8792 89
all 8793
imp 8794 89
imp 8795 89
all 8796
imp 8797 89
imp 814 765
imp 798 8799
all 8800
all 8801
imp 8802 89
all 8803
= 8 262
imp 8805 89
all 8806
imp 8807 89
imp 8808 453
imp 414 8809
all 8810
imp 847 765
imp 8786 8812
all 8813
all 8814
imp 8815 89
all 8816
imp 8817 89
imp 3210 8818
imp 8811 8819
imp 414 8820
+ 634 1
= 8822 5
imp 8823 89
all 8824
imp 8825 89
imp 7546 765
imp 626 8827
all 8828
all 8829
imp 8830 89
all 8831
imp 8832 89
imp 8826 8833
imp 456 8834
imp 414 8835
all 8836
= 7133 5
imp 8838 89
all 8839
imp 8840 89
imp 7883 765
imp 626 8842
all 8843
all 8844
imp 8845 89
all 8846
imp 8847 89
imp 8841 8848
imp 456 8849
imp 414 8850
all 8851
all 8852
spec 778 127 1895
spec 8853 112 8854
spec 8837 17 8855
spec 8821 1 8856
mp 414 8857 1895
mp 8752 8858 1895
= 1929 8753
imp 8860 89
all 8861
imp 8862 89
= 3202 4413
imp 8864 89
all 8865
imp 8866 89
imp 8771 3210
imp 8867 8868
= 8822 17
imp 8870 89
all 8871
imp 8872 89
imp 108 8826
imp 8873 8874
all 8875
spec 125 127 1895
spec 8876 2171 8877
spec 8869 1 8878
= 2171 2171
spec 8861 5 1895
refl 2171
law 8882
mp 8880 8881 8883
intro 8884
mp 8863 8879 8885
mp 8758 8886 1895
mp 2844 8859 8887
= 169 805
imp 8889 89
all 8890
imp 8891 89
imp 7546 395
imp 8892 8893
all 8894
all 8895
imp 8896 89
imp 1398 8897
imp 8898 89
imp 8899 89
all 8900
imp 8901 89
imp 8902 89
all 8903
imp 8904 89
* 678 112
s 8906
= 677 8907
imp 8908 89
all 8909
imp 8910 89
* 1 8907
+ 8912 127
= 5 8913
imp 8914 89
all 8915
imp 8916 89
imp 8917 89
imp 8911 8918
imp 8919 89
= 7 511
imp 8921 89
all 8922
imp 8923 89
* 1 511
+ 8925 5
= 127 8926
imp 8927 89
all 8928
imp 8929 89
imp 8930 89
imp 8924 8931
imp 8932 89
= 112 8926
imp 8934 89
all 8935
imp 8936 89
imp 8937 89
imp 8924 8938
imp 8939 89
imp 8933 8940
imp 8786 8941
all 8942
all 8943
imp 8944 89
imp 8920 8945
imp 8946 89
imp 8947 89
all 8948
imp 8808 546
imp 414 8950
all 8951
= 8 627
imp 8953 89
all 8954
imp 8955 89
imp 8956 612
imp 414 8957
all 8958
* 1159 127
s 8960
= 169 8961
imp 8962 89
all 8963
imp 8964 89
* 1 8961
+ 8966 17
= 5 8967
imp 8968 89
all 8969
imp 8970 89
imp 8971 89
imp 8965 8972
imp 8973 89
= 262 636
imp 8975 89
all 8976
imp 8977 89
imp 8978 89
imp 633 8979
imp 8980 89
imp 8981 650
imp 8892 8982
all 8983
all 8984
imp 8985 89
imp 8974 8986
imp 8987 89
imp 8988 89
all 8989
imp 8990 89
imp 449 8991
imp 8959 8992
imp 608 8993
imp 449 498
imp 414 8995
all 8996
= 5 6920
imp 8998 89
all 8999
imp 9000 89
imp 9001 89
imp 6918 9002
imp 9003 89
= 627 807
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
imp 804 9009
imp 9010 89
= 112 807
imp 9012 89
all 9013
imp 9014 89
imp 9015 89
imp 804 9016
imp 9017 89
imp 9011 9018
imp 626 9019
all 9020
all 9021
imp 9022 89
imp 9004 9023
imp 9024 89
imp 9025 89
all 9026
imp 9027 89
imp 494 9028
imp 8997 9029
imp 490 9030
all 9031
spec 666 1 1895
spec 665 5 9033
spec 9032 112 9034
spec 8994 17 9035
mp 410 9036 1895
mp 8952 9037 1895
= 8767 17
imp 9039 89
all 9040
imp 9041 89
= 113 4413
imp 9043 89
all 9044
imp 9045 89
+ 634 127
= 128 9047
imp 9048 89
all 9049
imp 9050 89
+ 9047 1
= 9052 5
imp 9053 89
all 9054
imp 9055 89
imp 9056 750
imp 9051 9057
all 3201
spec 125 17 1895
spec 9059 8753 9060
spec 9058 5 9061
= 3684 8753
spec 9044 262 1895
spec 3555 262 3556
mp 9063 9064 9065
intro 9066
mp 9046 9062 9067
mp 9042 9068 1895
mp 117 9038 9069
= 169 838
imp 9071 89
all 9072
imp 9073 89
imp 7771 395
imp 9074 9075
all 9076
all 9077
imp 9078 89
imp 4397 9079
imp 9080 89
imp 9081 89
all 9082
imp 9083 89
imp 9084 89
all 9085
imp 9086 89
spec 9085 1 1895
imp 847 8940
imp 8786 9089
all 9090
all 9091
imp 9092 89
imp 8920 9093
imp 9094 89
spec 8900 17 1895
mp 8920 1895 1895
= 780 805
imp 9098 89
all 9099
imp 9100 89
= 262 6076
imp 9102 89
all 9103
imp 9104 89
imp 9105 89
imp 6075 9106
imp 9107 89
= 127 6076
imp 9109 89
all 9110
imp 9111 89
imp 9112 89
imp 6075 9113
imp 9114 89
imp 9108 9115
imp 9101 9116
= 262 807
imp 9118 89
all 9119
imp 9120 89
imp 9121 89
imp 804 9122
imp 9123 89
imp 9011 9124
imp 9074 9125
all 9126
spec 9127 5 1895
spec 9117 1 9128
mp 8786 9129 1895
= 7 5735
imp 9131 89
all 9132
imp 9133 89
+ 5740 5
= 1680 9135
imp 9136 89
all 9137
imp 9138 89
imp 9139 89
imp 9134 9140
imp 9141 89
imp 9142 9108
imp 9101 9143
imp 7771 9011
imp 9074 9145
all 9146
spec 9147 5 1895
spec 9144 1 9148
mp 8786 9149 1895
mp 847 9150 1895
mp 8933 9130 9151
intro 9152
intro 9153
gen 9154
gen 9155
mp 9092 9097 9156
intro 9157
mp 9095 9096 9158
intro 9159
mp 8902 9088 9160
intro 9161
intro 9162
mp 8944 1895 1895
intro 9164
intro 9165
mp 8946 1895 9166
intro 9167
dne 9168
mp 8944 9163 9169
intro 9170
intro 9097
intro 9172
mp 8946 1895 9173
intro 9174
dne 9175
mp 8920 9171 9176
intro 9177
mp 8947 9178 1895
mp 9087 1895 9179
intro 9180
gen 9181
mp 8949 9070 9182
intro 9183
dne 9184
mp 8905 1895 9185
intro 9186
gen 9187
mp 8804 8888 9188
intro 9189
dne 9190
intro 9191
mp 8758 1895 1895
intro 9193
intro 9194
mp 8760 1895 9195
intro 9196
dne 9197
mp 8758 9192 9198
intro 9199
mp 8752 1895 1895
intro 9201
intro 9202
mp 8760 1895 9203
intro 9204
dne 9205
mp 8752 9200 9206
intro 9207
mp 8761 1895 1895
intro 9209
intro 9210
mp 8763 1895 9211
intro 9212
dne 9213
mp 8761 9208 9214
intro 9215
mp 414 1895 1895
intro 9217
intro 9218
mp 8763 1895 9219
intro 9220
dne 9221
mp 414 9216 9222
intro 9223
mp 8764 9224 1895
mp 8798 1895 9225
intro 9226
gen 9227
mp 8766 8782 9228
intro 9229
dne 9230
gen 9231
gen 9232
gen 9233
gen 9234
mp 831 8749 9235
intro 9236
= 169 127
imp 9238 89
all 9239
imp 9240 89
imp 814 8940
imp 9241 9242
all 9243
all 9244
imp 9245 89
all 9246
imp 9247 89
imp 449 9248
all 9249
= 25 17
imp 9251 89
all 9252
imp 9253 89
spec 9249 5 1895
spec 92 5 1895
mp 9254 9255 9256
intro 9257
= 169 676
imp 9259 89
all 9260
imp 9261 89
imp 9262 9242
all 9263
all 9264
imp 9265 89
all 9266
imp 9267 89
imp 553 9268
imp 9249 9269
all 9270
= 2 17
imp 9272 89
all 9273
imp 9274 89
= 169 0
imp 9276 89
all 9277
imp 9278 89
imp 9279 766
all 9280
all 9281
imp 9282 89
all 9283
imp 9284 89
imp 9275 9285
ind 9249
= 627 8926
imp 9288 89
all 9289
imp 9290 89
imp 9291 89
imp 8924 9292
imp 9293 89
= 0 388
imp 9295 89
all 9296
imp 9297 89
imp 9298 89
imp 377 9299
imp 9300 89
imp 9294 9301
imp 9279 9302
all 9303
all 9304
spec 9283 0 1895
= 169 17
imp 9307 89
all 9308
imp 9309 89
spec 181 5 1895
= 780 0
imp 9312 89
all 9313
imp 9314 89
imp 97 1752
imp 9315 9316
all 2291
spec 125 6 1895
spec 9318 0 9319
spec 9317 5 9320
mp 9279 9321 1895
spec 97 5 1895
mp 9275 9322 9323
mp 9310 9311 9324
intro 9325
dne 9326
intro 9327
intro 9328
gen 9329
gen 9330
mp 9305 9306 9331
intro 9332
intro 9333
mp 9286 9287 9334
mp 449 1895 1895
= 169 678
imp 9337 89
all 9338
imp 9339 89
imp 847 650
imp 9340 9341
all 9342
all 9343
imp 9344 89
all 9345
imp 9346 89
imp 6083 89
all 9348
imp 814 89
all 9350
imp 9351 89
= 838 388
imp 9353 89
all 9354
imp 9355 89
imp 9356 89
imp 377 9357
imp 9358 89
imp 9359 89
all 9360
imp 9361 89
all 9362
spec 405 262 1895
spec 9363 127 9364
spec 9352 5 9365
= 169 1159
imp 9367 89
all 9368
imp 9369 89
imp 7546 9018
imp 9370 9371
all 9372
all 9373
imp 9374 89
all 9375
imp 9376 89
= 169 7781
imp 9378 89
all 9379
imp 9380 89
+ 7786 17
= 5 9382
imp 9383 89
all 9384
imp 9385 89
imp 9386 89
imp 9381 9387
imp 9388 89
imp 9124 9018
imp 798 9390
all 9391
all 9392
imp 9393 89
imp 9389 9394
imp 9395 89
imp 9396 89
all 9397
= 216 262
imp 9399 89
all 9400
imp 9401 89
= 59 627
imp 9403 89
all 9404
imp 9405 89
imp 8808 9406
imp 414 9407
all 9408
* 678 627
s 9410
= 169 9411
imp 9412 89
all 9413
imp 9414 89
* 1 9411
+ 9416 17
= 5 9417
imp 9418 89
all 9419
imp 9420 89
imp 9421 89
imp 9415 9422
imp 9423 89
= 627 840
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
imp 837 9429
imp 9430 89
= 112 840
imp 9432 89
all 9433
imp 9434 89
imp 9435 89
imp 837 9436
imp 9437 89
imp 9431 9438
imp 8786 9439
all 9440
all 9441
imp 9442 89
imp 9424 9443
imp 9444 89
imp 9445 89
all 9446
imp 9447 89
imp 8808 9448
imp 9409 9449
imp 9402 9450
= 216 627
imp 9452 89
all 9453
imp 9454 89
= 59 634
imp 9456 89
all 9457
imp 9458 89
imp 449 9459
imp 414 9460
all 9461
= 5 7583
imp 9463 89
all 9464
imp 9465 89
imp 9466 89
imp 7581 9467
imp 9468 89
= 634 7539
imp 9470 89
all 9471
imp 9472 89
imp 9473 89
imp 7537 9474
imp 9475 89
= 112 7539
imp 9477 89
all 9478
imp 9479 89
imp 9480 89
imp 7537 9481
imp 9482 89
imp 9476 9483
imp 626 9484
all 9485
all 9486
imp 9487 89
imp 9469 9488
imp 9489 89
imp 9490 89
all 9491
imp 9492 89
imp 8956 9493
imp 9462 9494
imp 9455 9495
all 9496
= 805 636
imp 9498 89
all 9499
imp 9500 89
imp 9501 89
imp 633 9502
imp 9503 89
imp 9504 650
imp 626 9505
all 9506
all 9507
imp 9508 89
imp 622 9509
imp 9510 89
imp 9511 89
all 9512
imp 9513 89
imp 449 9514
imp 615 9515
imp 608 9516
all 9517
all 9518
spec 666 5 1895
spec 9519 112 9520
spec 9497 17 9521
spec 9451 1 9522
mp 490 9523 1895
= 8 634
imp 9525 89
all 9526
imp 9527 89
imp 9528 9406
imp 414 9529
spec 9530 1 1895
mp 414 9531 1895
= 128 627
imp 9533 89
all 9534
imp 9535 89
= 25 262
imp 9537 89
all 9538
imp 9539 89
imp 2844 108
imp 9540 9541
spec 125 1 1895
spec 124 112 9543
spec 9542 262 9544
mp 494 9545 1895
mp 9536 9546 1895
mp 8956 9532 9547
intro 9548
intro 9549
gen 9550
mp 501 9524 9551
= 8822 127
imp 9553 89
all 9554
imp 9555 89
= 25 805
imp 9557 89
all 9558
imp 9559 89
imp 8841 108
imp 9560 9561
spec 124 627 9543
spec 9562 112 9563
= 7 5626
imp 9565 89
all 9566
imp 9567 89
+ 5631 5
= 805 9569
imp 9570 89
all 9571
imp 9572 89
imp 9573 89
imp 9568 9574
imp 9575 89
= 8 805
imp 9577 89
all 9578
imp 9579 89
imp 9576 9580
= 8 838
imp 9582 89
all 9583
imp 9584 89
imp 847 9585
all 9586
= 8 1680
imp 9588 89
all 9589
imp 9590 89
imp 8611 9591
all 9592
all 9593
spec 671 627 1895
spec 9594 262 9595
spec 9587 17 9596
spec 9581 1 9597
mp 6083 9598 1895
mp 9528 9564 9599
mp 9556 9600 1895
mp 494 9552 9601
= 169 873
imp 9603 89
all 9604
imp 9605 89
imp 7771 9438
imp 9606 9607
all 9608
all 9609
imp 9610 89
all 9611
imp 9612 89
spec 9611 1 1895
= 5 262
imp 9615 89
= 780 634
imp 9617 89
all 9618
imp 9619 89
= 627 8676
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
imp 8675 9625
imp 9626 89
= 127 8676
imp 9628 89
all 9629
imp 9630 89
imp 9631 89
imp 8675 9632
imp 9633 89
imp 9627 9634
imp 9620 9635
= 262 7539
imp 9637 89
all 9638
imp 9639 89
imp 9640 89
imp 7537 9641
imp 9642 89
imp 9476 9643
imp 8892 9644
all 9645
spec 9646 5 1895
spec 9636 1 9647
mp 798 9648 1895
= 7 7694
imp 9650 89
all 9651
imp 9652 89
+ 7699 5
= 1766 9654
imp 9655 89
all 9656
imp 9657 89
imp 9658 89
imp 9653 9659
imp 9660 89
imp 9661 9627
imp 9620 9662
imp 7829 9476
imp 8892 9664
all 9665
spec 9666 5 1895
spec 9663 1 9667
mp 798 9668 1895
mp 7546 9669 1895
mp 9124 9649 9670
intro 9671
= 25 627
imp 9673 89
all 9674
imp 9675 89
imp 3045 89
imp 9677 1752
imp 121 9678
spec 210 5 1895
spec 9679 262 9680
= 780 6
imp 9682 89
all 9683
imp 9684 89
imp 9685 121
spec 437 5 1895
spec 9686 262 9687
mp 9370 9688 1895
mp 9676 9681 9689
mp 9616 9690 1895
mp 798 9672 9691
mp 9018 1895 9692
intro 9693
* 6 805
s 9695
= 169 9696
imp 9697 89
all 9698
imp 9699 89
* 1 9696
+ 9701 17
= 127 9702
imp 9703 89
all 9704
imp 9705 89
imp 9706 89
imp 9700 9707
imp 9708 89
subst 4205 5 262 1895 4237
* 1159 838
s 9711
= 7 9712
imp 9713 89
all 9714
imp 9715 89
* 1 9712
+ 9717 5
= 1680 9718
imp 9719 89
all 9720
imp 9721 89
imp 9722 89
imp 9716 9723
imp 9724 89
* 873 805
s 9726
= 7 9727
imp 9728 89
all 9729
imp 9730 89
* 1 9727
+ 9732 5
= 127 9733
imp 9734 89
all 9735
imp 9736 89
imp 9737 89
imp 9731 9738
imp 9739 89
= 677 9712
imp 9741 89
all 9742
imp 9743 89
+ 9717 127
= 1680 9745
imp 9746 89
all 9747
imp 9748 89
imp 9749 89
imp 9744 9750
imp 9751 89
* 873 1680
s 9753
= 1386 9754
imp 9755 89
all 9756
imp 9757 89
* 1 9754
+ 9759 262
= 1766 9760
imp 9761 89
all 9762
imp 9763 89
imp 9764 89
imp 9758 9765
imp 9766 89
= 7 9754
imp 9768 89
all 9769
imp 9770 89
+ 9759 5
= 1766 9772
imp 9773 89
all 9774
imp 9775 89
imp 9776 89
imp 9771 9777
imp 9778 89
imp 9779 4973
imp 9767 9780
* 951 1766
s 9782
= 169 9783
imp 9784 89
all 9785
imp 9786 89
* 1 9783
+ 9788 17
= 1848 9789
imp 9790 89
all 9791
imp 9792 89
imp 9793 89
imp 9787 9794
imp 9795 89
= 7 9783
imp 9797 89
all 9798
imp 9799 89
+ 9788 5
= 1848 9801
imp 9802 89
all 9803
imp 9804 89
imp 9805 89
imp 9800 9806
imp 9807 89
imp 9808 104
imp 9796 9809
all 9810
* 249 1848
s 9812
= 169 9813
imp 9814 89
all 9815
imp 9816 89
* 1 9813
+ 9818 17
= 2648 9819
imp 9820 89
all 9821
imp 9822 89
imp 9823 89
imp 9817 9824
imp 9825 89
= 7 9813
imp 9827 89
all 9828
imp 9829 89
+ 9818 5
= 2648 9831
imp 9832 89
all 9833
imp 9834 89
imp 9835 89
imp 9830 9836
imp 9837 89
imp 9838 104
imp 9826 9839
all 9840
all 9841
= 4976 264
imp 9843 89
all 9844
imp 9845 89
imp 9846 89
imp 261 9847
imp 9848 89
= 4976 732
imp 9850 89
all 9851
imp 9852 89
imp 9853 89
imp 731 9854
imp 9855 89
imp 9856 104
imp 9849 9857
all 9858
all 9859
all 9860
spec 745 838 1895
spec 9861 805 9862
spec 9842 262 9863
spec 9811 112 9864
spec 9781 1 9865
mp 9752 9866 1895
mp 9725 9867 1895
subst 9740 112 1 9868 1895
intro 9869
* 6 1680
s 9871
= 169 9872
imp 9873 89
all 9874
imp 9875 89
* 1 9872
+ 9877 17
= 1766 9878
imp 9879 89
all 9880
imp 9881 89
imp 9882 89
imp 9876 9883
imp 9884 89
= 1 627
refl 262
law 9887
subst 9886 262 5 9710 9888
subst 9885 5 262 9889 1895
mp 9725 9870 9890
subst 9709 262 5 9710 9891
mp 9018 1895 9892
intro 9893
mp 9616 9694 9894
intro 9895
dne 9896
intro 9897
intro 9898
gen 9899
gen 9900
mp 9374 9614 9901
intro 9902
intro 9903
mp 9393 1895 1895
intro 9905
intro 9906
mp 9395 1895 9907
intro 9908
dne 9909
mp 9393 9904 9910
intro 9911
mp 9389 1895 1895
intro 9913
intro 9914
mp 9395 1895 9915
intro 9916
dne 9917
mp 9389 9912 9918
intro 9919
mp 9396 9920 1895
mp 9613 1895 9921
intro 9922
gen 9923
mp 9398 9602 9924
intro 9925
dne 9926
mp 9377 1895 9927
intro 9928
gen 9929
mp 9349 9366 9930
intro 9931
dne 9932
mp 9347 1895 9933
intro 9934
gen 9935
mp 9247 9336 9936
intro 9937
dne 9938
intro 9939
= 25 168
imp 9941 89
all 9942
imp 9943 89
imp 186 108
imp 9944 9945
spec 124 193 9543
spec 9946 17 9947
spec 102 1 1895
mp 102 9948 9949
mp 553 9950 1895
mp 449 9940 9951
intro 9952
intro 9953
gen 9954
mp 9271 9335 9955
mp 9250 9258 9956
intro 9957
intro 9958
intro 9959
gen 9960
gen 9961
gen 9962
gen 9963
mp 779 9237 9964
intro 9965
+ 585 5
= 9967 262
imp 9968 89
all 9969
imp 9970 89
imp 9971 89
imp 731 9972
imp 9973 89
+ 585 17
= 9975 262
imp 9976 89
all 9977
imp 9978 89
imp 9979 89
imp 261 9980
imp 9981 89
= 780 7781
imp 9983 89
all 9984
imp 9985 89
* 7781 1
+ 9987 112
= 9988 627
imp 9989 89
all 9990
imp 9991 89
imp 9992 89
imp 9986 9993
imp 9994 89
+ 9987 5
= 9996 627
imp 9997 89
all 9998
imp 9999 89
imp 10000 89
imp 7785 10001
imp 10002 89
imp 10003 3045
imp 9995 10004
* 9411 1
+ 10006 17
= 10007 634
imp 10008 89
all 10009
imp 10010 89
imp 10011 89
imp 9415 10012
imp 10013 89
= 7 9411
imp 10015 89
all 10016
imp 10017 89
+ 10006 5
= 10019 634
imp 10020 89
all 10021
imp 10022 89
imp 10023 89
imp 10018 10024
imp 10025 89
imp 10026 104
imp 10014 10027
all 10028
= 702 805
imp 10030 89
all 10031
imp 10032 89
imp 10033 89
imp 701 10034
imp 10035 89
= 359 805
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
imp 357 10041
imp 10042 89
imp 10043 104
imp 10036 10044
all 10045
all 10046
spec 721 127 1895
spec 10047 372 10048
spec 10029 5 10049
spec 10005 1 10050
imp 7794 10003
* 629 1
+ 10053 5
= 10054 634
imp 10055 89
all 10056
imp 10057 89
imp 10058 89
imp 633 10059
imp 10060 89
imp 643 10061
all 10062
= 805 388
imp 10064 89
all 10065
imp 10066 89
imp 10067 89
imp 377 10068
imp 10069 89
= 379 805
imp 10071 89
all 10072
imp 10073 89
imp 10074 89
imp 377 10075
imp 10076 89
imp 10070 10077
all 10078
all 10079
spec 726 127 1895
spec 10080 112 10081
spec 10063 17 10082
spec 10052 5 10083
mp 271 10084 1895
mp 9982 10051 10085
spec 10052 1 10083
mp 739 10087 1895
mp 9974 10086 10088
intro 10089
intro 10090
gen 10091
gen 10092
gen 10093
gen 10094
gen 10095
mp 746 9966 10096
intro 10097
mp 377 1895 1895
intro 10099
intro 10100
mp 394 1895 10101
intro 10102
dne 10103
mp 377 1895 10104
mp 392 1895 1895
intro 10106
intro 10107
mp 394 1895 10108
intro 10109
dne 10110
spec 9977 1 1895
* 257 5
+ 10113 17
= 10114 1
subst 4886 127 388 1895 4888
= 10114 42
= 585 263
spec 66 373 1895
spec 10118 1 10119
refl 379
law 10121
subst 10117 378 387 10120 10122
subst 10115 388 127 10116 10123
mp 380 10112 10124
intro 10125
mp 9979 1895 10126
intro 10127
gen 10128
mp 391 10111 10129
intro 10130
dne 10131
mp 383 10105 10132
intro 10133
intro 10134
gen 10135
gen 10136
gen 10137
gen 10138
mp 727 10098 10139
intro 10140
imp 688 89
all 10142
+ 683 17
= 684 10144
= 1918 3554
imp 10146 4881
= 3486 13
= 262 5
imp 10148 10149
all 10150
spec 46 112 1895
spec 10151 17 10152
spec 10147 683 10153
+ 5321 127
= 10155 1
* 678 1
+ 10157 112
+ 5321 112
= 10158 10159
imp 449 3045
imp 121 10161
spec 214 5 1895
spec 10162 1 10163
= 780 678
imp 10165 89
all 10166
imp 10167 89
= 677 1159
imp 10169 89
all 10170
imp 10171 89
+ 921 112
= 10173 627
+ 10157 127
= 10175 627
imp 10176 204
imp 10174 10177
imp 10172 10178
= 1386 873
imp 10180 89
all 10181
imp 10182 89
+ 1160 127
= 10184 634
* 1159 1
+ 10186 262
= 10187 634
imp 10188 204
imp 10185 10189
imp 10183 10190
all 10191
= 2178 951
imp 10193 89
all 10194
imp 10195 89
+ 2314 262
= 10197 805
* 873 1
+ 10199 17
= 10200 805
imp 10201 204
imp 10198 10202
imp 10196 10203
all 10204
all 10205
= 677 1190
imp 10207 89
all 10208
imp 10209 89
+ 2360 112
= 10211 838
* 951 1
+ 10213 17
= 10214 838
imp 10215 204
imp 10212 10216
imp 10210 10217
all 10218
all 10219
all 10220
= 684 1680
= 687 1680
imp 10223 204
imp 10222 10224
imp 682 10225
all 10226
all 10227
all 10228
all 10229
spec 696 262 1895
spec 10230 127 10231
spec 10221 17 10232
spec 10206 112 10233
spec 10192 1 10234
spec 10179 5 10235
mp 10168 10236 1895
mp 688 10237 1895
mp 685 10238 1895
mp 108 10164 10239
= 1386 1159
imp 10241 89
all 10242
imp 10243 89
= 10155 627
= 10158 627
imp 10246 449
imp 10245 10247
imp 10244 10248
= 2178 873
imp 10250 89
all 10251
imp 10252 89
+ 1160 262
= 10254 634
+ 10186 127
= 10256 634
imp 10257 204
imp 10255 10258
imp 10253 10259
all 10260
= 2192 951
imp 10262 89
all 10263
imp 10264 89
+ 2314 627
= 10266 805
imp 10267 10202
imp 10265 10268
all 10269
all 10270
spec 10221 112 10232
spec 10271 17 10272
spec 10261 5 10273
spec 10249 1 10274
mp 682 10275 1895
mp 685 10276 1895
mp 688 10277 1895
mp 204 10240 10278
subst 4205 5 1 10279 4237
subst 4110 1 5 10280 4114
refl 10144
law 10282
subst 10160 5 1 10281 10283
= 1 10173
refl 687
law 10286
subst 10285 687 262 1895 10287
subst 4883 687 10144 10284 10288
subst 10156 262 10144 10289 1895
mp 10145 10154 10290
mp 4761 1895 10291
intro 10292
gen 10293
mp 10143 1895 10294
intro 10295
dne 10296
mp 37 1895 10297
intro 10298
gen 10299
mp 705 1895 10300
intro 10301
dne 10302
intro 10303
mp 713 1895 1895
intro 10305
intro 10306
mp 715 1895 10307
intro 10308
dne 10309
mp 713 10304 10310
intro 10311
mp 357 1895 1895
intro 10313
intro 10314
mp 715 1895 10315
intro 10316
dne 10317
mp 357 10312 10318
intro 10319
mp 716 10320 1895
intro 10321
mp 706 1895 1895
intro 10323
intro 10324
mp 708 1895 10325
intro 10326
dne 10327
mp 706 10322 10328
intro 10329
mp 701 1895 1895
intro 10331
intro 10332
mp 708 1895 10333
intro 10334
dne 10335
mp 701 10330 10336
intro 10337
mp 709 10338 1895
intro 10339
intro 10340
gen 10341
gen 10342
gen 10343
gen 10344
mp 722 10141 10345
intro 10346
s 10155
+ 10348 1
= 10349 10155
imp 10350 89
all 10351
imp 10352 89
spec 181 684 1895
+ 10173 1
= 10355 10155
imp 10356 89
all 10357
imp 10358 89
= 10349 10173
imp 10360 89
all 10361
imp 10362 89
+ 5593 262
s 10364
+ 10365 1
* 1159 17
+ 10367 127
= 10366 10368
imp 10369 89
all 10370
imp 10371 89
+ 10368 1
= 10373 5
imp 10374 89
all 10375
imp 10376 89
= 10366 5
imp 10378 89
all 10379
imp 10380 89
imp 10377 10381
imp 10372 10382
+ 6116 627
s 10384
+ 10385 1
= 10386 17
imp 10387 89
all 10388
imp 10389 89
= 10386 5
imp 10391 89
all 10392
imp 10393 89
imp 108 10394
imp 10390 10395
all 10396
s 684
spec 125 10398 1895
spec 10397 687 10399
spec 10383 684 10400
+ 5321 678
+ 10402 1
= 10403 10173
imp 10404 89
all 10405
imp 10406 89
= 10349 10402
imp 10408 89
all 10409
imp 10410 89
+ 5593 1159
= 10366 10412
imp 10413 89
all 10414
imp 10415 89
+ 10412 1
= 10417 5
imp 10418 89
all 10419
imp 10420 89
imp 10421 10381
imp 10416 10422
+ 683 676
spec 10397 10424 10399
spec 10423 687 10425
+ 5321 676
+ 10427 1
= 10428 10402
imp 10429 89
all 10430
imp 10431 89
= 10349 10427
imp 10433 89
all 10434
imp 10435 89
+ 5593 678
= 10366 10437
imp 10438 89
all 10439
imp 10440 89
+ 10437 1
= 10442 5
imp 10443 89
all 10444
imp 10445 89
imp 10446 10381
imp 10441 10447
+ 683 249
spec 10397 10449 10399
spec 10448 10424 10450
= 10398 10449
= 10348 1
imp 10453 10381
spec 110 10398 1895
spec 10454 10449 10455
= 1 10427
addS 683 112
law 10458
refl 10449
law 10460
subst 10457 10449 10398 10459 10461
mp 10452 10456 10462
mp 10436 10451 10463
+ 5321 1
= 10465 5321
imp 10466 89
all 10467
imp 10468 89
+ 5593 1
= 10470 5593
imp 10471 89
all 10472
imp 10473 89
+ 5593 5
= 10442 10475
imp 10476 89
all 10477
imp 10478 89
imp 2299 10479
imp 10474 10480
+ 6116 1
= 10482 6116
imp 10483 89
all 10484
imp 10485 89
+ 6116 17
+ 10487 1
+ 6116 5
= 10488 10489
imp 10490 89
all 10491
imp 10492 89
imp 108 10493
imp 10486 10494
all 10495
+ 6166 1
= 10497 112
imp 10498 89
all 10499
imp 10500 89
+ 6166 17
+ 10502 1
= 10503 135
imp 10504 89
all 10505
imp 10506 89
imp 108 10507
imp 10501 10508
all 10509
all 10510
spec 144 683 1895
spec 10511 683 10512
spec 10496 249 10513
spec 10481 676 10514
spec 92 683 1895
mp 10469 10515 10516
mp 682 10517 1895
mp 10432 10464 10518
mp 10411 10426 10519
+ 921 1
= 10521 10173
imp 10522 89
all 10523
imp 10524 89
= 10403 921
imp 10526 89
all 10527
imp 10528 89
= 10417 10367
imp 10530 89
all 10531
imp 10532 89
+ 10367 1
= 10534 5
imp 10535 89
all 10536
imp 10537 89
imp 10538 10421
imp 10533 10539
+ 6116 873
+ 10541 1
= 10542 17
imp 10543 89
all 10544
imp 10545 89
= 10542 5
imp 10547 89
all 10548
imp 10549 89
imp 108 10550
imp 10546 10551
all 10552
spec 125 10424 1895
spec 10553 686 10554
spec 10540 687 10555
* 678 168
+ 10557 1
= 10558 921
imp 10559 89
all 10560
imp 10561 89
= 10403 10557
imp 10563 89
all 10564
imp 10565 89
* 1159 249
= 10417 10567
imp 10568 89
all 10569
imp 10570 89
+ 10567 1
= 10572 5
imp 10573 89
all 10574
imp 10575 89
imp 10576 10421
imp 10571 10577
* 676 6
spec 10553 10579 10554
spec 10578 686 10580
= 10424 10579
= 10402 1
imp 10583 10421
spec 110 10424 1895
spec 10584 10579 10585
= 1 10557
mulS 676 5
law 10588
refl 10579
law 10590
subst 10587 10579 10424 10589 10591
mp 10582 10586 10592
mp 10566 10581 10593
= 1386 678
imp 10595 89
all 10596
imp 10597 89
= 2178 1159
imp 10599 89
all 10600
imp 10601 89
= 10572 1160
imp 10603 89
all 10604
imp 10605 89
imp 1752 10606
imp 10602 10607
= 2192 873
imp 10609 89
all 10610
imp 10611 89
* 873 17
+ 10613 1
= 10614 2314
imp 10615 89
all 10616
imp 10617 89
imp 108 10618
imp 10612 10619
all 10620
* 951 17
+ 10622 1
= 10623 148
imp 10624 89
all 10625
imp 10626 89
imp 108 10627
imp 2647 10628
all 10629
all 10630
spec 157 676 1895
spec 10631 676 10632
spec 10621 6 10633
spec 10608 1 10634
spec 92 676 1895
mp 10598 10635 10636
mp 186 10637 1895
mp 10562 10594 10638
mp 10529 10556 10639
= 687 687
spec 10523 17 1895
mp 10641 10642 10287
intro 10643
mp 10525 10640 10644
mp 10407 10520 10645
mp 10363 10401 10646
= 687 684
= 10173 1
imp 10649 10377
spec 110 687 1895
spec 10650 684 10651
= 1 10155
refl 684
law 10654
subst 10653 684 262 1895 10655
subst 10649 262 684 10656 1895
mp 10648 10652 10657
mp 10359 10647 10658
mp 10353 10354 10659
intro 10660
imp 204 89
spec 674 1 1895
spec 673 5 10663
mp 10662 10664 1895
mp 186 10661 10665
intro 10666
dne 10667
intro 10668
intro 10669
intro 10670
gen 10671
gen 10672
gen 10673
gen 10674
gen 10675
gen 10676
mp 697 10347 10677
intro 10678
imp 4110 89
spec 210 1 1895
spec 209 5 10681
imp 457 449
spec 206 5 1895
spec 10683 1 10684
mp 200 10685 1895
mp 204 10682 10686
subst 4110 1 5 1895 4114
mp 104 3048 10688
mp 108 1895 10689
intro 10690
mp 10680 10687 10691
intro 10692
gen 10693
gen 10694
mp 675 10679 10695
intro 10696
+ 5 387
= 10698 127
spec 9538 387 1895
* 5 257
+ 17 10701
= 10702 1
= 25 42
spec 15 5 1895
spec 10704 387 10705
subst 10703 388 127 10116 10706
mp 10699 10700 10707
intro 10708
mp 9540 1895 10709
intro 10710
gen 10711
mp 391 10111 10712
intro 10713
dne 10714
intro 10715
gen 10716
gen 10717
gen 10718
gen 10719
mp 672 10697 10720
intro 10721
= 7 127
imp 10723 89
all 10724
imp 10725 89
* 8288 1
* 7781 17
s 10728
= 10727 10729
imp 10730 89
all 10731
imp 10732 89
imp 10726 10733
all 10734
imp 10735 89
all 10736
imp 204 498
imp 414 10738
all 10739
* 6 627
s 10741
* 10742 1
* 5543 17
s 10744
= 10743 10745
imp 10746 89
all 10747
imp 10748 89
imp 553 10749
all 10750
imp 10751 89
all 10752
imp 10753 89
imp 10740 10754
imp 490 10755
spec 570 17 1895
spec 10756 5 10757
mp 608 10758 1895
mp 615 10759 1895
+ 7786 112
= 5 10761
imp 10762 89
all 10763
imp 10764 89
imp 10765 89
imp 9986 10766
imp 10767 89
imp 814 9018
imp 798 10769
all 10770
all 10771
imp 10772 89
imp 10768 10773
imp 10774 89
imp 10775 89
all 10776
imp 10777 89
s 10113
* 256 262
+ 10780 17
* 10779 10781
+ 262 10782
= 10783 264
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
imp 261 10788
imp 10789 89
* 9411 112
s 10791
* 9410 634
+ 10793 127
* 10792 10794
+ 634 10795
= 10796 636
imp 10797 89
all 10798
imp 10799 89
imp 10800 89
imp 633 10801
imp 10802 89
imp 643 10803
imp 626 10804
all 10805
all 10806
imp 10807 89
imp 10790 10808
imp 10809 89
s 378
* 372 127
+ 10812 5
* 10811 10813
+ 127 10814
spec 10776 10815 1895
= 25 256
imp 10817 89
all 10818
imp 10819 89
imp 121 9685
spec 175 5 1895
spec 10821 372 10822
= 128 256
imp 10824 89
all 10825
imp 10826 89
= 25 127
imp 10828 89
all 10829
imp 10830 89
= 113 262
imp 10832 89
all 10833
imp 10834 89
imp 2844 121
imp 10835 10836
imp 108 750
imp 3195 10838
all 10839
spec 125 5 1895
spec 10840 112 10841
spec 10837 372 10842
mp 10831 10843 1895
+ 7369 1
= 10845 256
imp 10846 89
all 10847
imp 10848 89
= 128 7369
imp 10850 89
all 10851
imp 10852 89
= 1929 7392
imp 10854 89
all 10855
imp 10856 89
+ 7392 1
= 10858 5
imp 10859 89
all 10860
imp 10861 89
imp 10862 2844
imp 10857 10863
spec 3213 5512 3214
spec 10864 372 10865
= 112 5512
imp 4973 2844
spec 110 112 1895
spec 10868 5512 10869
= 1 7369
spec 56 112 1895
refl 5512
law 10873
subst 10871 5512 112 10872 10874
mp 10867 10870 10875
mp 10853 10866 10876
= 216 249
imp 10878 89
all 10879
imp 10880 89
= 216 676
imp 10882 89
all 10883
imp 10884 89
= 10858 683
imp 10886 89
all 10887
imp 10888 89
imp 2844 10889
imp 10885 10890
= 216 678
imp 10892 89
all 10893
imp 10894 89
+ 6311 1
= 10896 921
imp 10897 89
all 10898
imp 10899 89
imp 108 10900
imp 10895 10901
all 10902
= 10896 148
imp 10904 89
all 10905
imp 10906 89
imp 108 10907
imp 608 10908
all 10909
all 10910
spec 157 51 1895
spec 10911 168 10912
spec 10903 112 10913
spec 10891 112 10914
spec 329 17 1895
mp 10881 10915 10916
mp 3716 10917 3758
mp 10849 10877 10918
mp 10827 10844 10919
mp 10820 10823 10920
mp 261 1895 10921
* 1 10813
+ 10923 127
* 10924 373
+ 10925 5
= 10815 10926
spec 10785 10924 1895
s 585
* 10929 10781
+ 262 10930
* 1 10781
+ 10932 262
* 10933 257
+ 10934 17
= 10931 10935
s 9987
* 7780 627
+ 10938 5
* 10937 10939
+ 627 10940
* 1 10939
+ 10942 627
* 10943 7781
+ 10944 5
= 10941 10945
all 10946
s 10006
* 9410 17
+ 10949 5
* 10948 10950
+ 17 10951
* 1 10950
+ 10953 17
* 10954 9411
+ 10955 5
= 10952 10956
all 10957
all 10958
spec 583 372 1895
spec 10959 127 10960
spec 10947 5 10961
spec 10936 1 10962
mp 10927 10928 10963
intro 10964
mp 10787 10922 10965
intro 10966
mp 10790 1895 10967
= 10053 10795
imp 10969 89
all 10970
imp 10971 89
* 7577 1
= 10973 5
imp 10974 89
all 10975
imp 10976 89
+ 805 5
= 10978 7583
imp 10979 89
all 10980
imp 10981 89
imp 10982 89
imp 7581 10983
imp 10984 89
imp 10977 10985
imp 7590 10986
+ 10938 112
* 10729 10988
= 169 7596
imp 10990 89
all 10991
imp 10992 89
+ 7601 17
= 838 10994
imp 10995 89
all 10996
imp 10997 89
imp 10998 89
imp 10993 10999
imp 11000 89
* 7596 1
= 11002 5
imp 11003 89
all 11004
imp 11005 89
+ 838 5
= 11007 10994
imp 11008 89
all 11009
imp 11010 89
imp 11011 89
imp 10993 11012
imp 11013 89
imp 11006 11014
imp 11001 11015
all 11016
* 5735 1
= 11018 5
imp 11019 89
all 11020
imp 11021 89
+ 1680 5
= 11023 5741
imp 11024 89
all 11025
imp 11026 89
imp 11027 89
imp 5739 11028
imp 11029 89
imp 11022 11030
imp 5748 11031
all 11032
all 11033
= 1766 264
imp 11035 89
all 11036
imp 11037 89
imp 11038 89
imp 261 11039
imp 11040 89
+ 1766 5
= 11042 264
imp 11043 89
all 11044
imp 11045 89
imp 11046 89
imp 261 11047
imp 11048 89
imp 589 11049
imp 11041 11050
all 11051
all 11052
all 11053
spec 603 627 1895
spec 11054 262 11055
spec 11034 5 11056
spec 11017 1 11057
spec 10987 10989 11058
mp 643 11059 1895
= 10053 10792
imp 11061 89
all 11062
imp 11063 89
* 1159 634
s 11065
* 11066 127
s 11067
= 10973 11068
imp 11069 89
all 11070
imp 11071 89
* 11068 5
= 10973 11073
imp 11074 89
all 11075
imp 11076 89
imp 11072 11077
= 11002 17
imp 11079 89
all 11080
imp 11081 89
= 11002 69
imp 11083 89
all 11084
imp 11085 89
imp 11082 11086
all 11087
spec 434 8288 1895
spec 11088 10729 11089
spec 11078 10988 11090
= 7 627
imp 11092 89
all 11093
imp 11094 89
* 6 634
s 11096
* 11097 1
= 11098 11068
imp 11099 89
all 11100
imp 11101 89
imp 11095 11102
spec 11103 5 1895
mp 626 11104 1895
mp 11064 11091 11105
mp 10972 11060 11106
intro 11107
intro 11108
gen 11109
gen 11110
mp 10807 10968 11111
intro 11112
mp 10810 10816 11113
intro 11114
mp 10778 1895 11115
intro 11116
gen 11117
mp 10737 10760 11118
intro 11119
dne 11120
intro 11121
intro 11122
intro 11123
gen 11124
gen 11125
gen 11126
gen 11127
mp 667 10722 11128
intro 11129
mp 261 1895 1895
intro 11131
intro 11132
mp 270 1895 11133
intro 11134
dne 11135
mp 261 1895 11136
mp 268 1895 1895
intro 11138
intro 11139
mp 270 1895 11140
intro 11141
dne 11142
+ 627 17
= 11144 10761
imp 11145 89
all 11146
imp 11147 89
= 9987 17
imp 11149 89
all 11150
+ 9416 127
= 2726 11152
imp 11153 89
all 11154
imp 11155 89
* 8 7781
+ 11157 112
= 11144 11158
spec 11154 8 1895
* 18 9411
+ 11161 127
= 3554 11162
* 5 7781
+ 11164 112
= 1 634
refl 627
law 11167
subst 11166 627 11165 1895 11168
* 17 9411
+ 11170 127
+ 11171 1
= 11172 11162
* 9411 5
= 1 11174
refl 9987
law 11176
subst 11175 9987 17 1895 11177
subst 3766 17 9987 11178 4019
+ 11171 11174
= 11180 1
* 127 262
* 1 11182
* 1 262
* 5 11182
* 5 262
+ 11186 112
+ 11185 11187
+ 5 11188
+ 11184 11189
+ 11183 11190
+ 1 11191
= 1 11162
= 11162 1
+ 11185 11186
+ 5 11195
+ 11184 11196
+ 11183 11197
+ 1 11198
+ 11199 112
* 262 627
* 5 11201
* 5 627
* 17 11201
* 17 627
+ 11204 11205
+ 17 11206
+ 11203 11207
+ 11202 11208
+ 5 11209
+ 11210 127
= 11211 1
+ 11198 112
+ 1 11213
+ 11209 127
+ 5 11215
= 11216 8
= 11215 1
+ 11197 112
+ 11183 11219
+ 11208 127
+ 11202 11221
+ 11202 1
= 11222 11223
= 11221 1
+ 11196 112
+ 11184 11226
+ 11207 127
+ 11203 11228
+ 11203 1
= 11229 11230
= 11228 1
+ 11195 112
+ 5 11233
+ 11206 127
+ 17 11235
= 11236 25
+ 11206 1
+ 11205 1
+ 11204 11239
= 11238 11240
* 627 634
* 112 11242
+ 11243 5
+ 11244 1
+ 11243 8
= 11245 11246
all 11247
spec 23 11185 1895
spec 11248 11186 11249
spec 11241 112 11250
refl 11234
law 11252
subst 11237 11233 11188 11251 11253
+ 11207 1
+ 17 11238
= 11255 11256
+ 112 8
= 159 11258
all 11259
spec 23 5 1895
spec 11260 11195 11261
spec 11257 112 11262
subst 11232 11234 11189 11254 11263
refl 11227
law 11265
subst 11231 11226 11189 11264 11266
+ 11208 1
+ 11203 11255
= 11268 11269
* 17 634
+ 11271 5
+ 11272 1
+ 11271 8
= 11273 11274
all 11275
spec 23 11184 1895
spec 11276 11196 11277
spec 11270 112 11278
subst 11225 11227 11190 11267 11279
refl 11220
law 11281
subst 11224 11219 11190 11280 11282
+ 11209 1
+ 11202 11268
= 11284 11285
* 17 11242
+ 11287 5
+ 11288 1
+ 11287 8
= 11289 11290
all 11291
spec 23 11183 1895
spec 11292 11197 11293
spec 11286 112 11294
subst 11218 11220 11191 11283 11295
refl 11214
law 11297
subst 11217 11213 11191 11296 11298
+ 11210 1
+ 5 11284
= 11300 11301
spec 23 1 1895
spec 22 11198 11303
spec 11302 112 11304
subst 11212 11214 11192 11299 11305
= 11162 1918
= 11161 1
+ 11182 262
+ 51 11309
* 13 11310
+ 11201 627
+ 51 11312
* 8072 11313
= 11314 1
+ 11183 11184
+ 1 11316
+ 11317 11196
+ 11202 11203
+ 5 11319
+ 11320 11207
= 11321 1
+ 11316 11196
+ 1 11323
+ 11319 11207
+ 5 11325
= 11326 8
+ 11319 1
+ 11202 11230
= 11328 11329
spec 11292 11184 11293
spec 11330 11196 11331
refl 11324
law 11333
subst 11327 11323 11198 11332 11334
+ 11320 1
+ 5 11328
= 11336 11337
spec 22 11316 11303
spec 11338 11196 11339
subst 11322 11324 11199 11335 11340
* 1 11310
* 5 11310
+ 11342 11343
* 5 11313
* 17 11313
+ 11345 11346
= 11347 1
+ 11317 11343
+ 11320 11346
= 11350 11336
= 11346 1
* 5 51
* 5 11309
+ 11353 11354
* 17 51
* 17 11312
+ 11356 11357
= 11358 1
+ 5 11354
+ 17 11357
= 11361 25
+ 11201 1
* 17 11363
+ 11204 70
= 11364 11365
* 112 8
+ 148 423
= 11367 11368
all 11369
spec 74 5 1895
spec 11370 11182 11371
spec 11366 262 11372
refl 11360
law 11374
subst 11362 11354 11195 11373 11375
+ 1 11357
= 11358 11377
spec 53 5 1895
refl 11355
law 11380
subst 11378 11353 5 11379 11381
subst 11359 11360 11196 11376 11382
* 17 216
+ 11356 70
= 11384 11385
spec 11370 51 11371
spec 11386 11309 11387
subst 11352 11355 11196 11383 11388
refl 11349
law 11390
subst 11351 11343 11196 11389 11391
+ 1 11346
= 11347 11393
= 11345 1
* 1 11309
+ 52 11396
* 5 11312
+ 11353 11398
= 11399 1
+ 1 11396
+ 5 11398
= 11402 8
* 5 11363
+ 11202 59
= 11404 11405
spec 74 1 1895
spec 73 11182 11407
spec 11406 262 11408
refl 11401
law 11410
subst 11403 11396 11316 11409 11411
+ 1 11398
= 11399 11413
spec 53 1 1895
refl 11397
law 11416
subst 11414 52 1 11415 11417
subst 11400 11401 11317 11412 11418
* 5 216
+ 11353 59
= 11420 11421
spec 73 51 11407
spec 11422 11309 11423
subst 11395 11397 11317 11419 11424
refl 11344
law 11426
subst 11394 11342 11317 11425 11427
subst 11348 11349 11318 11392 11428
* 8072 1
+ 59 70
= 11430 11431
spec 80 1 1895
spec 79 5 11433
spec 11432 11310 11434
subst 11315 11344 11318 11429 11435
subst 11315 11318 11199 11341 11436
* 13 7781
* 8072 9411
= 11439 11430
= 9411 1
+ 11309 51
+ 11312 51
= 11443 1
+ 51 262
+ 11182 11445
+ 11201 216
+ 51 11363
= 11447 11448
+ 11242 8
+ 11242 1
+ 5 11451
= 11450 11452
all 11453
spec 34 11182 1895
spec 11454 51 11455
spec 11449 262 11456
+ 11182 3483
+ 627 51
+ 11201 11459
= 11460 11363
+ 1 627
= 3202 11462
spec 15 262 1895
spec 11463 51 11464
refl 11458
law 11466
subst 11461 3483 11445 11465 11467
+ 11312 1
+ 11201 3202
= 11469 11470
+ 11242 5
+ 11472 1
= 11473 11450
all 11474
spec 23 11182 1895
spec 11475 262 11476
spec 11471 51 11477
subst 11444 11458 11446 11468 11478
subst 11444 11446 11310 11457 11479
s 11309
= 1 11443
+ 11309 0
s 11483
+ 11312 0
s 11485
= 11486 193
add0 11309
law 11488
refl 11484
law 11490
subst 11487 11483 11309 11489 11491
addS 11309 0
law 11493
subst 11444 11484 11481 11492 11494
refl 11442
law 11496
subst 11482 11442 11481 11495 11497
= 9411 193
= 9410 1
* 2031 262
* 11445 627
= 11502 1
+ 262 11182
spec 11463 11182 11464
+ 7392 11182
* 51 627
+ 11507 11201
+ 1 11201
= 11508 11509
spec 56 262 1895
refl 11506
law 11512
subst 11510 7392 262 11511 11513
* 11445 1
* 262 1
+ 55 11516
= 11515 11517
* 1963 1
+ 55 59
= 11519 11520
all 11521
spec 80 51 1895
spec 11522 127 11523
spec 11518 262 11524
subst 11503 11506 11504 11514 11525
subst 11503 11504 11309 11505 11526
* 1 627
= 9410 11528
= 678 1
= 1 3483
= 3483 1
= 3011 193
add0 127
law 11534
refl 2059
law 11536
subst 11533 2058 127 11535 11537
addS 127 0
law 11539
subst 11532 2059 676 11538 11540
refl 1915
law 11542
subst 11531 1915 676 11541 11543
subst 11530 1915 2031 3489 11544
refl 7780
law 11546
subst 11529 676 2031 11545 11547
subst 11500 11501 11309 11527 11548
refl 7781
law 11550
subst 11499 7780 11309 11549 11551
subst 11441 11481 11442 11498 11552
subst 11441 11442 11310 11480 11553
refl 11438
law 11555
subst 11440 7781 11310 11554 11556
= 11161 9416
spec 10704 1 10705
refl 11157
law 11560
subst 11558 8 13 11559 11561
subst 11308 11438 11311 11557 11562
subst 11308 11311 11199 11437 11563
refl 11158
law 11565
subst 11307 11157 11199 11564 11566
subst 11194 11200 11192 11306 11567
subst 11193 11158 11192 11568 11566
+ 11189 11317
+ 11205 127
+ 11204 11571
+ 17 11572
+ 11573 11320
= 11574 1
+ 11184 11188
+ 11183 11576
+ 1 11577
+ 5 11578
+ 11203 11572
+ 11202 11580
+ 5 11581
+ 17 11582
= 11583 1
+ 5 11577
+ 1 11585
+ 17 11581
+ 5 11587
= 11588 8
= 11587 1
+ 5 11576
+ 11183 11591
+ 17 11580
+ 11202 11593
= 11594 11223
+ 17 11230
+ 11203 25
= 11596 11597
+ 5 113
= 11258 11599
all 11600
spec 34 5 1895
spec 11601 11184 11602
spec 11598 11188 11603
refl 11592
law 11605
subst 11595 11591 11190 11604 11606
+ 17 11223
+ 11202 25
= 11608 11609
spec 11601 11183 11602
spec 11610 11576 11611
subst 11590 11592 11191 11607 11612
refl 11586
law 11614
subst 11589 11585 11191 11613 11615
spec 11601 1 11602
spec 32 11577 11617
subst 11584 11586 11192 11616 11618
+ 11188 11317
+ 5 11620
+ 11572 11320
+ 17 11622
= 11623 25
= 11622 1
+ 11184 11187
+ 11183 11626
+ 1 11627
+ 11185 11628
+ 11203 11571
+ 11202 11630
+ 5 11631
+ 11204 11632
= 11633 1
+ 11185 11627
+ 1 11635
+ 11204 11631
+ 5 11637
= 11638 8
= 11637 1
+ 11185 11626
+ 11183 11641
+ 11204 11630
+ 11202 11643
= 11644 11223
+ 11204 11230
+ 11204 1
+ 11203 11647
= 11646 11648
+ 11243 1
+ 5 11650
= 11246 11651
all 11652
spec 34 11185 1895
spec 11653 11184 11654
spec 11649 11187 11655
refl 11642
law 11657
subst 11645 11641 11576 11656 11658
+ 11204 11223
+ 11202 11647
= 11660 11661
spec 11653 11183 11654
spec 11662 11626 11663
subst 11640 11642 11577 11659 11664
refl 11636
law 11666
subst 11639 11635 11577 11665 11667
+ 11204 8
+ 5 11647
= 11669 11670
spec 11653 1 11654
spec 11671 11627 11672
subst 11634 11636 11578 11668 11673
+ 11187 11317
+ 11185 11675
+ 11571 11320
+ 11204 11677
= 11678 11647
= 11677 1
+ 11184 112
+ 11183 11681
+ 1 11682
+ 11186 11683
+ 11203 127
+ 11202 11685
+ 5 11686
+ 11205 11687
= 11688 1
+ 11186 11682
+ 1 11690
+ 11205 11686
+ 5 11692
= 11693 8
= 11692 1
+ 11186 11681
+ 11183 11696
+ 11205 11685
+ 11202 11698
= 11699 11223
+ 11205 11230
+ 11203 11239
= 11701 11702
* 112 634
+ 11704 8
+ 11704 1
+ 5 11706
= 11705 11707
all 11708
spec 34 11186 1895
spec 11709 11184 11710
spec 11703 112 11711
refl 11697
law 11713
subst 11700 11696 11626 11712 11714
+ 11205 11223
+ 11202 11239
= 11716 11717
spec 11709 11183 11710
spec 11718 11681 11719
subst 11695 11697 11627 11715 11720
refl 11691
law 11722
subst 11694 11690 11627 11721 11723
+ 11205 8
+ 5 11239
= 11725 11726
spec 11709 1 11710
spec 11727 11682 11728
subst 11689 11691 11628 11724 11729
+ 112 11317
+ 11186 11731
+ 127 11320
+ 11205 11733
= 11734 11239
= 11733 1
+ 112 11316
+ 1 11737
+ 127 11319
+ 5 11739
= 11740 8
= 11739 1
+ 112 11184
+ 11183 11743
+ 127 11203
+ 11202 11745
= 11746 11223
spec 1919 11184 1920
refl 11744
law 11749
subst 11747 11743 11681 11748 11750
+ 127 11223
+ 11202 128
= 11752 11753
spec 1932 11183 1933
spec 11754 11184 11755
subst 11742 11744 11682 11751 11756
refl 11738
law 11758
subst 11741 11737 11682 11757 11759
spec 1932 1 1933
spec 3477 11316 11761
subst 11736 11738 11683 11760 11762
refl 11732
law 11764
subst 11735 11731 11683 11763 11765
+ 11571 1
+ 11205 128
= 11767 11768
+ 11704 5
+ 11770 1
= 11771 11705
all 11772
spec 23 11186 1895
spec 11773 112 11774
spec 11769 11317 11775
subst 11680 11732 11684 11766 11776
subst 11680 11684 11628 11730 11777
refl 11676
law 11779
subst 11679 11675 11628 11778 11780
+ 11572 1
+ 11204 11767
= 11782 11783
spec 11248 11187 11249
spec 11784 11317 11785
subst 11625 11676 11629 11781 11786
subst 11625 11629 11578 11674 11787
refl 11621
law 11789
subst 11624 11620 11578 11788 11790
+ 11573 1
+ 17 11782
= 11792 11793
spec 11260 11188 11261
spec 11794 11317 11795
subst 11575 11621 11579 11791 11796
subst 11575 11579 11192 11619 11797
+ 11189 9987
+ 11573 11174
= 11800 11792
= 11174 1
* 11310 1
* 11313 5
= 11804 1
* 11309 1
+ 55 11806
* 11312 5
+ 217 11808
= 11809 1
+ 1 11806
+ 5 11808
= 11812 8
= 11808 1
* 11182 1
+ 11815 11516
* 11201 5
* 627 5
+ 11817 11818
= 11819 1
+ 11183 11516
+ 11202 11818
= 11822 11223
* 627 1
= 11824 11528
spec 66 262 1895
spec 11825 1 11826
refl 11821
law 11828
subst 11823 11516 11184 11827 11829
+ 1 11818
= 11819 11831
= 11817 1
* 127 11184
* 262 11203
= 11835 1
* 1 127
* 11837 262
* 11186 1
* 5 11516
= 11839 11840
spec 86 1 1895
spec 85 127 11842
spec 11841 262 11843
* 127 1
* 11845 262
* 262 5
* 11847 627
= 11848 11528
= 11516 11184
spec 66 127 1895
spec 11850 1 11851
refl 11846
law 11853
subst 11849 11845 11837 11852 11854
= 1 11848
* 11847 1
* 262 59
= 11857 11858
* 11818 1
* 627 59
= 11860 11861
all 11862
spec 86 127 1895
spec 11863 1 11864
spec 11859 262 11865
subst 11856 11846 11834 11866 11854
subst 11836 11846 11838 11855 11867
subst 11836 11838 11183 11844 11868
* 127 11516
* 262 11818
= 11871 11516
refl 11870
law 11873
subst 11872 11516 11184 11827 11874
* 11201 1
* 262 11824
= 11876 11877
spec 11863 262 11864
spec 11878 1 11879
subst 11833 11870 11834 11875 11880
subst 11833 11834 11183 11869 11881
refl 11816
law 11883
subst 11832 11815 11183 11882 11884
subst 11820 11821 11316 11830 11885
* 11312 1
+ 11876 11824
= 11887 11888
* 11472 1
* 11242 1
+ 11891 59
= 11890 11892
all 11893
spec 80 11182 1895
spec 11894 262 11895
spec 11889 1 11896
subst 11814 11816 11316 11886 11897
refl 11811
law 11899
subst 11813 11806 11316 11898 11900
+ 1 11808
= 11809 11902
spec 56 1 1895
refl 11807
law 11905
subst 11903 55 1 11904 11906
subst 11810 11811 11317 11901 11907
* 11313 1
+ 55 11887
= 11909 11910
spec 11522 11309 11523
spec 11911 1 11912
subst 11805 11807 11317 11908 11913
= 11174 64
subst 11915 7781 11310 11554 11177
subst 11802 11803 11317 11914 11916
refl 11799
law 11918
subst 11801 9987 11317 11917 11919
+ 1 11174
= 11180 11921
= 11171 1
= 11171 1918
= 11170 1
= 11170 70
refl 11164
law 11927
subst 11926 7781 11310 11554 11928
subst 11925 11343 11196 11389 11929
refl 11165
law 11931
subst 11924 11164 11196 11930 11932
subst 11923 11226 11189 11264 11933
+ 11165 9987
refl 11935
law 11936
subst 11922 11165 11189 11934 11937
subst 11181 11799 11570 11920 11938
subst 11181 11570 11192 11798 11939
subst 11181 11192 11158 11569 11940
subst 11173 9987 17 11179 11941
subst 11163 11165 627 11169 11942
mp 11159 11160 11943
intro 11944
mp 11156 1895 11945
intro 11946
gen 11947
mp 11151 1895 11948
intro 11949
dne 11950
mp 11148 1895 11951
intro 11952
gen 11953
mp 267 11143 11954
intro 11955
dne 11956
mp 594 11137 11957
intro 11958
intro 11959
intro 11960
gen 11961
gen 11962
gen 11963
gen 11964
gen 11965
mp 604 11130 11966
intro 11967
* 127 112
+ 11969 17
* 781 11970
+ 112 11971
= 11972 1
* 5 112
* 1 11974
* 17 112
* 1 11976
* 112 112
* 17 11978
* 1 11979
+ 17 11976
+ 5 11981
+ 11980 11982
+ 11977 11983
+ 11975 11984
+ 64 11985
* 5 11970
+ 11987 112
* 11988 676
+ 11989 17
= 1 11990
= 11990 1
+ 11980 11981
+ 11977 11993
+ 11975 11994
+ 64 11995
+ 11996 5
* 5 17
* 17 127
* 5 11999
* 112 127
* 5 12001
* 127 127
* 112 12003
* 5 12004
+ 112 12001
+ 12005 12006
+ 12002 12007
+ 12000 12008
+ 11998 12009
+ 12010 17
= 12011 1
+ 11995 5
+ 64 12013
+ 12009 17
+ 11998 12015
+ 11998 1
= 12016 12017
= 12015 1
+ 11994 5
+ 11975 12020
+ 12008 17
+ 12000 12022
+ 12000 1
= 12023 12024
= 12022 1
+ 11993 5
+ 11977 12027
+ 12007 17
+ 12002 12029
+ 12002 1
= 12030 12031
= 12029 1
+ 11981 5
+ 11980 12034
+ 12006 17
+ 12005 12036
+ 12005 1
= 12037 12038
= 12036 1
+ 5 11976
+ 17 12041
+ 112 25
+ 17 113
= 12043 12044
spec 3478 5 3479
spec 12045 11976 12046
+ 11976 5
+ 17 12048
+ 12001 17
+ 112 12050
= 12051 113
+ 12001 1
+ 1 12001
= 12053 12054
spec 15 11976 1895
spec 12055 5 12056
refl 12049
law 12058
subst 12052 12048 12041 12057 12059
+ 12006 1
+ 112 12053
= 12061 12062
spec 3498 11976 3499
spec 12063 5 12064
subst 12040 12049 12042 12060 12065
subst 12040 12042 11982 12047 12066
refl 12035
law 12068
subst 12039 12034 11982 12067 12069
+ 12007 1
+ 12005 12061
= 12071 12072
* 262 262
* 127 12074
* 17 12075
+ 12076 5
+ 12077 1
+ 12076 8
= 12078 12079
all 12080
spec 23 11980 1895
spec 12081 11981 12082
spec 12073 5 12083
subst 12033 12035 11983 12070 12084
refl 12028
law 12086
subst 12032 12027 11983 12085 12087
+ 12008 1
+ 12002 12071
= 12089 12090
* 17 11182
+ 12092 5
+ 12093 1
+ 12092 8
= 12094 12095
all 12096
spec 23 11977 1895
spec 12097 11993 12098
spec 12091 5 12099
subst 12026 12028 11984 12088 12100
refl 12021
law 12102
subst 12025 12020 11984 12101 12103
+ 12009 1
+ 12000 12089
= 12105 12106
* 112 262
* 17 12108
+ 12109 5
+ 12110 1
+ 12109 8
= 12111 12112
all 12113
spec 23 11975 1895
spec 12114 11994 12115
spec 12107 5 12116
subst 12019 12021 11985 12104 12117
refl 12014
law 12119
subst 12018 12013 11985 12118 12120
+ 12010 1
+ 11998 12105
= 12122 12123
+ 12048 1
+ 11976 8
= 12125 12126
all 12127
spec 23 64 1895
spec 12128 11995 12129
spec 12124 5 12130
subst 12012 12014 11986 12121 12131
= 11990 42
= 11989 1
+ 11977 17
+ 64 12135
* 12136 1905
+ 12002 112
+ 11998 12138
* 12139 2031
= 12140 1
+ 64 11975
+ 12142 11994
+ 11998 12000
+ 12144 1
+ 11998 12024
= 12145 12146
spec 12128 11975 12129
spec 12147 11994 12148
* 64 1905
* 12135 1905
+ 12150 12151
* 11998 2031
* 12138 2031
+ 12153 12154
= 12155 1
+ 12142 12151
+ 12144 12154
= 12158 12145
= 12154 1
+ 11977 11980
+ 12161 11981
+ 12002 12005
+ 12163 1
+ 12002 12038
= 12164 12165
spec 12097 11980 12098
spec 12166 11981 12167
* 11977 1905
* 17 1905
+ 12169 12170
* 12002 2031
* 112 2031
+ 12172 12173
= 12174 1
+ 12161 12170
+ 12163 12173
= 12177 12164
= 12173 1
+ 11356 11976
* 112 51
+ 12181 12001
= 12182 12054
spec 53 17 1895
refl 12180
law 12185
subst 12183 11356 17 12184 12186
* 112 216
+ 12181 423
= 12188 12189
* 127 8
* 127 5
+ 12192 11845
= 12191 12193
all 12194
spec 74 17 1895
spec 12195 51 12196
spec 12190 112 12197
subst 12179 12180 11981 12187 12198
refl 12176
law 12200
subst 12178 12170 11981 12199 12201
+ 1 12173
= 12174 12203
= 12172 1
* 11977 51
* 11977 112
+ 12206 12207
* 12002 51
* 12002 127
+ 12209 12210
= 12211 1
+ 11977 12207
+ 12002 12210
= 12214 12031
= 12210 1
* 11976 112
* 1 12217
* 12001 127
* 5 12219
= 12220 59
* 12001 1
* 112 11845
= 12222 12223
* 12192 1
* 127 59
= 12225 12226
all 12227
spec 86 17 1895
spec 12228 112 12229
spec 12224 112 12230
refl 12218
law 12232
subst 12221 12217 11979 12231 12233
* 12002 1
* 5 12222
= 12235 12236
spec 85 11976 11842
spec 12237 112 12238
subst 12216 12218 11980 12234 12239
refl 12213
law 12241
subst 12215 12207 11980 12240 12242
+ 1 12210
= 12211 12244
spec 53 11977 1895
refl 12208
law 12247
subst 12245 12206 11977 12246 12248
subst 12212 12213 12161 12243 12249
* 12002 216
+ 12209 12235
= 12251 12252
* 12092 8
* 12092 5
* 12092 1
+ 12255 12256
= 12254 12257
all 12258
spec 74 11977 1895
spec 12259 51 12260
spec 12253 112 12261
subst 12205 12208 12161 12250 12262
refl 12171
law 12264
subst 12204 12169 12161 12263 12265
subst 12175 12176 12162 12202 12266
* 12138 1
+ 12235 423
= 12268 12269
* 12093 1
+ 12256 59
= 12271 12272
all 12273
spec 80 11977 1895
spec 12274 17 12275
spec 12270 1905 12276
subst 12160 12171 12162 12267 12277
subst 12160 12162 11994 12168 12278
refl 12157
law 12280
subst 12159 12151 11994 12279 12281
+ 1 12154
= 12155 12283
= 12153 1
* 64 51
* 64 112
+ 12286 12287
* 11998 51
* 11998 127
+ 12289 12290
= 12291 1
+ 64 12287
+ 11998 12290
= 12294 12017
* 11998 1
* 5 70
= 12296 12297
spec 85 5 11842
spec 12298 112 12299
refl 12293
law 12301
subst 12295 12287 11975 12300 12302
+ 1 12290
= 12291 12304
spec 53 64 1895
refl 12288
law 12307
subst 12305 12286 64 12306 12308
subst 12292 12293 12142 12303 12309
* 11998 216
+ 12289 12296
= 12311 12312
* 11976 8
* 11976 5
* 11976 1
+ 12315 12316
= 12314 12317
all 12318
spec 74 64 1895
spec 12319 51 12320
spec 12313 112 12321
subst 12285 12288 12142 12310 12322
refl 12152
law 12324
subst 12284 12150 12142 12323 12325
subst 12156 12157 12143 12282 12326
* 12139 1
+ 12296 12268
= 12328 12329
* 12048 1
+ 12316 59
= 12331 12332
all 12333
spec 80 64 1895
spec 12334 12135 12335
spec 12330 1905 12336
subst 12141 12152 12143 12327 12337
subst 12141 12143 11996 12149 12338
* 12136 249
* 12139 676
= 12341 12328
refl 12340
law 12343
subst 12342 249 1905 2072 12344
* 1 676
= 11989 12346
= 11988 1
+ 64 11977
+ 12349 17
+ 11998 12002
+ 12351 1
+ 11998 12031
= 12352 12353
spec 12128 11977 12129
spec 12354 17 12355
= 11988 3554
= 11987 1
* 1 12041
* 5 25
+ 11998 59
= 12360 12361
spec 73 5 11407
spec 12362 11976 12363
= 11987 59
= 11970 1
= 11970 42
= 11845 11837
spec 66 112 1895
spec 12368 17 12369
refl 573
law 12371
subst 12367 479 11976 12370 12372
subst 12366 12048 12041 12057 12373
refl 576
law 12375
subst 12365 573 12041 12374 12376
subst 12358 12359 12349 12364 12377
refl 577
law 12379
subst 12357 576 12349 12378 12380
subst 12348 12350 12136 12356 12381
refl 578
law 12383
subst 12347 577 12136 12382 12384
subst 12134 12340 12137 12345 12385
subst 12134 12137 11996 12339 12386
refl 579
law 12388
subst 12133 578 11996 12387 12389
subst 11992 11997 11986 12132 12390
subst 11991 579 11986 12391 12389
+ 11980 12041
+ 11977 12393
+ 11975 12394
+ 64 12395
+ 17 12396
+ 17 12001
+ 12005 12398
+ 12002 12399
+ 12000 12400
+ 11998 12401
+ 112 12402
= 12403 1
+ 17 12395
+ 64 12405
+ 112 12401
+ 11998 12407
= 12408 12017
= 12407 1
+ 17 12394
+ 11975 12411
+ 112 12400
+ 12000 12413
= 12414 12024
= 12413 1
+ 17 12393
+ 11977 12417
+ 112 12399
+ 12002 12419
= 12420 12031
= 12419 1
+ 11980 12042
+ 112 12398
+ 12005 12424
= 12425 12038
refl 12423
law 12427
subst 12426 12042 11982 12047 12428
+ 112 12038
+ 12005 113
= 12430 12431
spec 3478 11980 3479
spec 12432 12041 12433
subst 12422 12423 11983 12429 12434
refl 12418
law 12436
subst 12421 12417 11983 12435 12437
+ 112 12031
+ 12002 113
= 12439 12440
spec 3478 11977 3479
spec 12441 12393 12442
subst 12416 12418 11984 12438 12443
refl 12412
law 12445
subst 12415 12411 11984 12444 12446
+ 112 12024
+ 12000 113
= 12448 12449
spec 3478 11975 3479
spec 12450 12394 12451
subst 12410 12412 11985 12447 12452
refl 12406
law 12454
subst 12409 12405 11985 12453 12455
+ 112 12017
+ 11998 113
= 12457 12458
spec 3478 64 3479
spec 12459 12395 12460
subst 12404 12406 11986 12456 12461
= 11972 113
= 11971 1
* 1 112
+ 1 12465
+ 51 12466
* 12467 12041
* 5 127
+ 5 12469
+ 51 12470
* 12471 12398
= 12472 1
+ 11975 12161
+ 64 12474
+ 12041 12475
+ 12000 12163
+ 11998 12477
+ 12398 12478
= 12479 1
+ 11980 11976
+ 11977 12481
+ 11975 12482
+ 64 12483
+ 5 12484
+ 12005 12001
+ 12002 12486
+ 12000 12487
+ 11998 12488
+ 17 12489
= 12490 1
+ 5 12483
+ 64 12492
+ 17 12488
+ 11998 12494
= 12495 12017
= 12494 1
+ 5 12482
+ 11975 12498
+ 17 12487
+ 12000 12500
= 12501 12024
= 12500 1
+ 5 12481
+ 11977 12504
+ 17 12486
+ 12002 12506
= 12507 12031
+ 17 12038
+ 12005 25
= 12509 12510
spec 11601 11980 11602
spec 12511 11976 12512
refl 12505
law 12514
subst 12508 12504 12393 12513 12515
+ 17 12031
+ 12002 25
= 12517 12518
spec 11601 11977 11602
spec 12519 12481 12520
subst 12503 12505 12394 12516 12521
refl 12499
law 12523
subst 12502 12498 12394 12522 12524
+ 17 12024
+ 12000 25
= 12526 12527
spec 11601 11975 11602
spec 12528 12482 12529
subst 12497 12499 12395 12525 12530
refl 12493
law 12532
subst 12496 12492 12395 12531 12533
+ 17 12017
+ 11998 25
= 12535 12536
spec 11601 64 11602
spec 12537 12483 12538
subst 12491 12493 12396 12534 12539
+ 11976 12475
+ 5 12541
+ 12001 12478
+ 17 12543
= 12544 25
= 12543 1
+ 11976 12474
+ 64 12547
+ 12001 12477
+ 11998 12549
= 12550 12017
= 12549 1
+ 11976 12161
+ 11975 12553
+ 12001 12163
+ 12000 12555
= 12556 12024
= 12555 1
+ 11976 11980
+ 11977 12559
+ 12001 12005
+ 12002 12561
= 12562 12031
spec 12055 11980 12056
refl 12560
law 12565
subst 12563 12559 12481 12564 12566
+ 12001 12031
+ 12002 12053
= 12568 12569
+ 11182 8
+ 11182 1
+ 5 12572
= 12571 12573
all 12574
spec 34 11976 1895
spec 12575 11977 12576
spec 12570 11980 12577
subst 12558 12560 12482 12567 12578
refl 12554
law 12580
subst 12557 12553 12482 12579 12581
+ 12001 12024
+ 12000 12053
= 12583 12584
spec 12575 11975 12576
spec 12585 12161 12586
subst 12552 12554 12483 12582 12587
refl 12548
law 12589
subst 12551 12547 12483 12588 12590
+ 12001 12017
+ 11998 12053
= 12592 12593
spec 12575 64 12576
spec 12594 12474 12595
subst 12546 12548 12484 12591 12596
refl 12542
law 12598
subst 12545 12541 12484 12597 12599
+ 12398 1
+ 17 12053
= 12601 12602
spec 11260 11976 11261
spec 12603 12475 12604
subst 12480 12542 12485 12600 12605
subst 12480 12485 12396 12540 12606
* 51 12041
* 12466 12041
+ 12608 12609
* 51 12398
* 12470 12398
+ 12611 12612
= 12613 1
+ 12041 12609
+ 12398 12612
= 12616 12601
= 12612 1
+ 11975 11980
+ 12349 12619
+ 12000 12005
+ 12351 12621
= 12622 1
+ 11977 12619
+ 64 12624
+ 12002 12621
+ 11998 12626
= 12627 12017
+ 12002 12024
+ 12000 12031
= 12629 12630
+ 12092 1
+ 5 12632
= 12095 12633
all 12634
spec 34 11977 1895
spec 12635 11975 12636
spec 12631 11980 12637
refl 12625
law 12639
subst 12628 12624 12474 12638 12640
spec 12354 12619 12355
subst 12623 12625 12475 12641 12642
* 12465 12041
+ 12359 12644
* 5 12398
* 12469 12398
+ 12646 12647
= 12648 1
+ 12349 12644
+ 12351 12647
= 12651 12352
= 12647 1
* 12465 5
* 12465 11976
+ 12654 12655
* 12469 17
* 12469 12001
+ 12657 12658
= 12659 1
+ 11975 12655
+ 12000 12658
= 12662 12024
= 12658 1
* 112 11976
* 1 12665
* 127 12001
* 5 12667
= 12668 59
= 12667 1
* 479 112
* 11969 127
= 12672 11837
refl 12671
law 12674
subst 12673 479 11976 12370 12675
= 1 12672
* 11969 1
* 127 423
= 12678 12679
all 11859
spec 86 112 1895
spec 12681 17 12682
spec 12680 112 12683
subst 12677 12671 12665 12684 12675
subst 12670 12671 12217 12676 12685
subst 12670 12217 11979 12231 12686
refl 12666
law 12688
subst 12669 12665 11979 12687 12689
* 12469 1
* 5 11845
= 12691 12692
spec 85 112 11842
spec 12693 11976 12694
subst 12664 12666 11980 12690 12695
refl 12661
law 12697
subst 12663 12655 11980 12696 12698
+ 1 12658
= 12659 12700
= 12657 1
* 1 148
* 5 146
= 12704 59
spec 12368 5 12369
refl 12703
law 12707
subst 12705 148 11974 12706 12708
spec 12693 5 12694
subst 12702 12703 11975 12709 12710
refl 12656
law 12712
subst 12701 12654 11975 12711 12713
subst 12660 12661 12619 12699 12714
* 12469 25
+ 12657 12691
= 12716 12717
* 17 262
* 12719 8
* 12719 5
* 12719 1
+ 12721 12722
= 12720 12723
all 12724
spec 74 12465 1895
spec 12725 5 12726
spec 12718 11976 12727
subst 12653 12656 12619 12715 12728
refl 12650
law 12730
subst 12652 12644 12619 12729 12731
+ 1 12647
= 12648 12733
refl 12645
law 12735
subst 12734 12359 12349 12364 12736
subst 12649 12650 12620 12732 12737
* 12470 1
+ 59 12691
= 12739 12740
spec 79 12465 11433
spec 12741 12041 12742
subst 12618 12645 12620 12738 12743
subst 12618 12620 12475 12643 12744
refl 12615
law 12746
subst 12617 12609 12475 12745 12747
+ 1 12612
= 12613 12749
= 12611 1
* 51 11976
+ 217 12752
* 51 12001
+ 6311 12754
= 12755 1
+ 5 12752
+ 17 12754
= 12758 25
spec 56 11976 1895
refl 12757
law 12761
subst 12759 12752 11976 12760 12762
+ 1 12754
= 12755 12764
spec 56 5 1895
refl 12753
law 12767
subst 12765 217 5 12766 12768
subst 12756 12757 12041 12763 12769
* 51 25
+ 6311 55
= 12771 12772
* 51 8
+ 217 55
= 12774 12775
all 12776
spec 74 51 1895
spec 12777 5 12778
spec 12773 11976 12779
subst 12751 12753 12041 12770 12780
refl 12610
law 12782
subst 12750 12608 12041 12781 12783
subst 12614 12615 12476 12748 12784
* 12471 1
+ 55 12739
= 12786 12787
spec 11522 12466 11523
spec 12788 12041 12789
subst 12473 12610 12476 12785 12790
subst 12473 12476 12396 12607 12791
* 12467 573
* 12471 11970
= 12794 12786
refl 12793
law 12796
subst 12795 573 12041 12374 12797
* 1 11970
= 11971 12799
= 781 1
+ 12466 51
+ 12470 51
= 12803 1
+ 51 12465
+ 1 12805
+ 5 216
= 12807 1965
spec 34 1 1895
spec 33 51 12809
spec 12808 12465 12810
+ 12465 51
+ 1 12812
+ 12469 51
+ 5 12814
= 12815 8
+ 12469 1
+ 1 12469
= 12817 12818
spec 15 12465 1895
spec 12819 51 12820
refl 12813
law 12822
subst 12816 12812 12805 12821 12823
+ 12470 1
+ 5 12817
= 12825 12826
spec 22 12465 11303
spec 12827 51 12828
subst 12804 12813 12806 12824 12829
subst 12804 12806 12467 12811 12830
s 12466
= 1 12803
+ 12466 0
s 12834
+ 12470 0
s 12836
= 12837 193
add0 12466
law 12839
refl 12835
law 12841
subst 12838 12834 12466 12840 12842
addS 12466 0
law 12844
subst 12804 12835 12832 12843 12845
refl 12802
law 12847
subst 12833 12802 12832 12846 12848
= 781 193
= 683 1
* 1905 1
* 2031 5
= 12853 1
+ 55 423
+ 217 12192
= 12856 1
+ 1 423
+ 5 12192
= 12859 8
spec 12368 1 12369
refl 12858
law 12862
subst 12860 423 12465 12861 12863
+ 1 12192
= 12856 12865
refl 12855
law 12867
subst 12866 55 1 11904 12868
subst 12857 12858 12466 12864 12869
* 2031 1
+ 55 11845
= 12871 12872
spec 11522 112 11523
spec 12873 1 12874
subst 12854 12855 12466 12870 12875
= 683 64
refl 358
law 12878
subst 12877 249 1905 2072 12879
subst 12851 12852 12466 12876 12880
refl 572
law 12882
subst 12850 358 12466 12881 12883
subst 12801 12832 12802 12849 12884
subst 12801 12802 12467 12831 12885
refl 574
law 12887
subst 12800 572 12467 12886 12888
subst 12464 12793 12468 12798 12889
subst 12464 12468 12396 12792 12890
refl 575
law 12892
subst 12463 574 12396 12891 12893
subst 11973 12397 11986 12462 12894
subst 11973 11986 579 12392 12895
gen 12896
gen 12897
gen 12898
gen 12899
mp 584 11968 12900
intro 12901
imp 553 10733
all 12903
imp 12904 89
all 12905
imp 12906 89
imp 204 12907
all 12908
spec 12908 1 1895
spec 92 1 1895
mp 92 12910 12911
intro 12912
imp 357 10733
all 12914
imp 12915 89
all 12916
imp 12917 89
imp 509 12918
imp 12908 12919
all 12920
= 7 0
imp 12922 89
all 12923
imp 12924 89
imp 12925 562
all 12926
imp 12927 89
all 12928
imp 12929 89
imp 97 12930
ind 12908
* 6 112
s 12933
* 12934 1
* 373 0
s 12936
= 12935 12937
imp 12938 89
all 12939
imp 12940 89
imp 12925 12941
all 12942
spec 12928 0 1895
spec 181 1 1895
imp 97 186
imp 9279 12946
imp 108 1752
imp 2281 12948
all 12949
spec 125 193 1895
spec 12950 0 12951
spec 12947 1 12952
mp 12925 12953 1895
mp 97 12954 4239
mp 180 12945 12955
intro 12956
dne 12957
intro 12958
gen 12959
mp 12943 12944 12960
intro 12961
intro 12962
mp 12931 12932 12963
spec 9946 5 9947
mp 102 12965 9949
mp 509 12966 1895
mp 204 1895 12967
= 7 676
imp 12969 89
all 12970
imp 12971 89
* 9411 17
s 12973
= 10743 12974
imp 12975 89
all 12976
imp 12977 89
imp 12972 12978
all 12979
imp 12980 89
all 12981
imp 12982 89
* 514 5
= 12984 10937
imp 12985 89
all 12986
imp 12987 89
imp 12988 89
all 12989
= 113 112
imp 12991 89
all 12992
imp 12993 89
* 629 5
= 12995 10948
imp 12996 89
all 12997
imp 12998 89
imp 12999 89
all 13000
imp 13001 89
imp 10726 13002
imp 3716 13003
imp 9409 13004
imp 9402 13005
imp 8956 9459
imp 414 13007
all 13008
* 800 5
s 10973
= 13010 13011
imp 13012 89
all 13013
imp 13014 89
imp 13015 89
all 13016
imp 13017 89
imp 509 13018
imp 9540 13019
imp 13009 13020
imp 9455 13021
all 13022
= 216 634
imp 13024 89
all 13025
imp 13026 89
= 59 805
imp 13028 89
all 13029
imp 13030 89
imp 494 13031
imp 414 13032
all 13033
* 833 5
* 7081 1
s 13036
= 13035 13037
imp 13038 89
all 13039
imp 13040 89
imp 13041 89
all 13042
imp 13043 89
imp 509 13044
imp 505 13045
imp 13034 13046
imp 13027 13047
all 13048
all 13049
spec 530 112 1895
spec 13050 17 13051
spec 13023 17 13052
spec 13006 5 13053
mp 490 13054 1895
mp 501 13055 1895
spec 92 17 1895
mp 12994 13056 13057
mp 855 13058 1895
= 7 678
imp 13060 89
all 13061
imp 13062 89
* 11066 17
s 13064
= 11098 13065
imp 13066 89
all 13067
imp 13068 89
imp 13063 13069
all 13070
imp 13071 89
all 13072
imp 13073 89
= 7 1159
imp 13075 89
all 13076
imp 13077 89
* 9696 1
* 9727 17
s 13080
= 13079 13081
imp 13082 89
all 13083
imp 13084 89
imp 13078 13085
all 13086
imp 13087 89
all 13088
imp 13089 89
* 127 13065
+ 13091 17
* 11066 13092
s 13093
= 11098 13094
imp 13095 89
all 13096
imp 13097 89
imp 13063 13098
all 13099
* 17 10937
+ 13101 1
spec 13088 13102 1895
* 833 1
= 13104 5
imp 13105 89
all 13106
imp 13107 89
s 11174
* 10792 13109
* 112 13109
+ 13111 5
* 9411 13112
s 13113
= 1 13094
* 11066 1
s 13116
* 127 13117
+ 13118 1
* 11066 13119
s 13120
* 11068 13117
= 13121 13122
* 9727 1
s 13124
* 5 13125
+ 13126 1
* 9727 13127
s 13128
* 9727 5
s 13130
* 13131 13125
= 13129 13132
all 13133
spec 541 9411 1895
spec 13134 112 13135
spec 13123 5 13136
refl 13114
law 13138
subst 13115 13114 13110 13137 13139
imp 4891 89
* 11068 13065
= 11098 13142
imp 13143 89
all 13144
imp 13145 89
* 9727 262
s 13147
= 13104 13148
imp 13149 89
all 13150
imp 13151 89
* 13148 5
= 13104 13153
imp 13154 89
all 13155
imp 13156 89
imp 13152 13157
= 11018 17
imp 13159 89
all 13160
imp 13161 89
= 11018 69
imp 13163 89
all 13164
imp 13165 89
imp 13162 13166
all 13167
* 193 627
s 13169
spec 434 13170 1895
spec 13168 10792 13171
spec 13158 13109 13172
= 7 262
imp 13174 89
all 13175
imp 13176 89
= 13079 13148
imp 13178 89
all 13179
imp 13180 89
imp 11095 13181
spec 13182 1 1895
spec 209 127 10681
spec 437 1 1895
spec 436 127 13185
mp 13063 13186 1895
mp 8808 13184 13187
mp 13141 13188 1895
mp 13177 13183 13189
mp 11102 13173 13190
mp 13146 1895 13191
intro 13192
* 9727 112
s 13194
* 13148 13195
= 13079 13196
imp 13197 89
all 13198
imp 13199 89
subst 4110 1 127 1895 4114
* 1159 805
s 13202
* 13203 1
= 13204 5
imp 13205 89
all 13206
imp 13207 89
* 13109 10792
= 1 13142
* 11068 1
* 1 11068
= 13211 13212
spec 66 10792 1895
spec 13213 13109 13214
refl 13110
law 13216
subst 13210 13110 13209 13215 13217
* 7032 1
= 13219 13065
imp 13220 89
all 13221
imp 13222 89
= 13204 13195
imp 13224 89
all 13225
imp 13226 89
* 13195 5
= 13204 13228
imp 13229 89
all 13230
imp 13231 89
imp 13227 13232
* 873 838
s 13234
* 13235 1
= 13236 17
imp 13237 89
all 13238
imp 13239 89
= 13236 69
imp 13241 89
all 13242
imp 13243 89
imp 13240 13244
all 13245
spec 434 6980 1895
spec 13246 13109 13247
spec 13233 10792 13248
* 6980 17
= 13250 13109
spec 13221 17 1895
mp 13251 13252 1895
intro 13253
mp 13223 13249 13254
subst 13208 13209 13110 13218 13255
subst 13200 127 1 13201 13256
mp 13146 1895 13257
intro 13258
mp 13141 13193 13259
intro 13260
dne 13261
subst 13108 13110 13114 13140 13262
intro 13263
gen 13264
mp 13100 13103 13265
intro 13266
mp 13090 1895 13267
intro 13268
gen 13269
mp 12987 1895 13270
intro 13271
dne 13272
mp 13074 1895 13273
intro 13274
gen 13275
mp 12990 13059 13276
intro 13277
dne 13278
mp 12983 1895 13279
intro 13280
gen 13281
mp 12906 12968 13282
intro 13283
dne 13284
intro 13285
intro 13286
gen 13287
mp 12921 12964 13288
mp 12909 12913 13289
intro 13290
intro 13291
gen 13292
gen 13293
mp 571 12902 13294
intro 13295
s 148
* 17 13297
+ 13298 5
* 112 13299
s 13300
= 13301 1
* 17 17
* 5 13303
* 1 13304
* 1 17
+ 13306 11998
+ 13305 13307
+ 51 13308
s 479
* 13310 13297
= 1 13311
= 13311 1
+ 51 11998
+ 51 13306
* 13314 13315
+ 51 11976
+ 51 11974
* 13317 13318
= 13319 1
+ 13305 11998
+ 13315 13321
* 5 11979
+ 13323 11976
+ 13318 13324
= 13325 1
+ 13306 13321
+ 51 13327
+ 11974 13324
+ 51 13329
= 13330 216
+ 13323 1
+ 11974 13332
+ 11974 1
+ 13323 13334
= 13333 13335
+ 11999 8
+ 11999 1
+ 5 13338
= 13337 13339
all 13340
spec 34 13306 1895
spec 13341 13305 13342
spec 13336 11998 13343
refl 13328
law 13345
subst 13331 13327 13308 13344 13346
+ 13318 1
+ 51 13334
= 13348 13349
spec 1967 13306 1968
spec 13350 13321 13351
subst 13326 13328 13309 13347 13352
* 51 13315
* 11998 13315
+ 13354 13355
* 51 13318
* 11976 13318
+ 13357 13358
= 13359 1
+ 13315 13355
+ 13318 13358
= 13362 13348
= 13358 1
+ 11998 13305
+ 11976 1
+ 1 11976
= 13366 13367
spec 15 11998 1895
spec 13368 13305 13369
* 11998 13306
+ 12289 13371
* 11976 51
* 11976 11974
+ 13373 13374
= 13375 1
+ 11998 13371
+ 11976 13374
= 13378 13366
= 13374 1
* 1 13303
* 5 13381
* 5 11978
* 17 13383
= 13384 1
* 64 13303
spec 12298 13303 12299
* 59 13303
* 69 11978
* 1 11978
= 13389 13390
= 70 13306
spec 66 5 1895
spec 13392 1 13393
refl 13388
law 13395
subst 13391 59 64 13394 13396
= 1 13389
* 148 1
* 112 59
= 13399 13400
all 13401
spec 86 5 1895
spec 13402 1 13403
spec 84 13303 13404
subst 13398 13388 13382 13405 13396
subst 13385 13388 13386 13397 13406
subst 13385 13386 13305 13387 13407
* 17 13306
* 5 13409
* 112 11974
* 17 13411
= 13412 70
= 13411 1
* 13306 17
* 11974 1
* 5 423
= 13416 13417
spec 85 17 11842
spec 13418 17 13419
* 70 17
* 148 112
= 13422 12465
= 423 12465
spec 66 17 1895
spec 13424 1 13425
refl 13421
law 13427
subst 13423 70 13306 13426 13428
= 1 13422
spec 12228 1 12229
spec 13401 17 13431
subst 13430 13421 13409 13432 13428
subst 13414 13421 13415 13429 13433
subst 13414 13415 13381 13420 13434
refl 13410
law 13436
subst 13413 13409 13381 13435 13437
* 17 423
= 12316 13439
spec 13402 17 13403
spec 13440 13306 13441
subst 13380 13410 13382 13438 13442
subst 13380 13382 13305 13408 13443
refl 13377
law 13445
subst 13379 13371 13305 13444 13446
+ 1 13374
= 13375 13448
spec 53 11998 1895
refl 13372
law 13451
subst 13449 12289 11998 13450 13452
subst 13376 13377 13365 13447 13453
* 11976 216
+ 13373 12316
= 13455 13456
* 12001 8
* 12001 5
+ 13459 12222
= 13458 13460
all 13461
spec 74 11998 1895
spec 13462 51 13463
spec 13457 13306 13464
subst 13364 13372 13365 13454 13465
subst 13364 13365 13321 13370 13466
refl 13361
law 13468
subst 13363 13355 13321 13467 13469
+ 1 13358
= 13359 13471
= 13357 1
* 51 51
* 51 13306
+ 13474 13475
* 51 11974
+ 13474 13477
= 13478 1
+ 51 13475
+ 51 13477
= 13481 216
spec 56 13306 1895
refl 13480
law 13484
subst 13482 13475 13306 13483 13485
+ 1 13477
= 13478 13487
spec 56 51 1895
refl 13476
law 13490
subst 13488 13474 51 13489 13491
subst 13479 13480 13315 13486 13492
* 51 216
+ 13474 55
= 13494 13495
spec 12777 51 12778
spec 13496 13306 13497
subst 13473 13476 13315 13493 13498
refl 13356
law 13500
subst 13472 13354 13315 13499 13501
subst 13360 13361 13322 13470 13502
* 13317 1
+ 55 12316
= 13504 13505
spec 11522 11998 11523
spec 13506 13315 13507
subst 13320 13356 13322 13503 13508
subst 13320 13322 13309 13353 13509
* 13314 532
* 13317 13297
= 13512 13504
= 13297 1
+ 13306 51
+ 1 11974
= 13334 13516
spec 15 13306 1895
spec 13517 51 13518
s 13306
+ 11974 51
= 1 13521
= 13521 1
+ 13306 0
s 13524
+ 11974 0
s 13526
= 13527 193
add0 13306
law 13529
refl 13525
law 13531
subst 13528 13524 13306 13530 13532
addS 13306 0
law 13534
subst 13523 13525 13520 13533 13535
refl 13515
law 13537
subst 13522 13515 13520 13536 13538
= 13297 193
refl 532
law 13541
subst 13540 70 13306 13426 13542
subst 13514 13520 13515 13539 13543
subst 13514 13515 13315 13519 13544
refl 13511
law 13546
subst 13513 532 13315 13545 13547
* 1 13297
= 13311 13549
= 13310 1
+ 11998 51
spec 13368 51 13369
s 11998
+ 11976 51
= 1 13555
= 13555 1
+ 11998 0
s 13558
+ 11976 0
s 13560
= 13561 193
add0 11998
law 13563
refl 13559
law 13565
subst 13562 13558 11998 13564 13566
addS 11998 0
law 13568
subst 13557 13559 13554 13567 13569
refl 13552
law 13571
subst 13556 13552 13554 13570 13572
= 13310 193
spec 13424 5 13425
refl 537
law 13576
subst 13574 69 11998 13575 13577
subst 13551 13554 13552 13573 13578
subst 13551 13552 13314 13553 13579
refl 538
law 13581
subst 13550 537 13314 13580 13582
subst 13313 13511 13316 13548 13583
subst 13313 13316 13309 13510 13584
subst 13312 538 13309 13585 13582
+ 13308 51
+ 11974 11976
+ 13323 13588
+ 13589 51
= 13590 1
+ 51 13307
+ 13305 13592
+ 13323 216
+ 51 13332
= 13594 13595
* 17 12004
+ 13597 8
+ 13597 1
+ 5 13599
= 13598 13600
all 13601
spec 34 13305 1895
spec 13602 51 13603
spec 13596 13307 13604
+ 13307 51
+ 13305 13606
+ 13588 51
+ 13323 13608
= 13609 13332
= 13608 1
+ 13306 13314
+ 11974 216
= 13613 13349
spec 13341 51 13342
spec 13614 11998 13615
+ 13306 13552
+ 11974 13555
= 13618 13334
refl 13617
law 13620
subst 13619 13552 13314 13553 13621
+ 13588 1
+ 11974 13366
= 13623 13624
+ 11999 5
+ 13626 1
= 13627 13337
all 13628
spec 23 13306 1895
spec 13629 11998 13630
spec 13625 51 13631
subst 13611 13617 13612 13622 13632
subst 13611 13612 13592 13616 13633
refl 13607
law 13635
subst 13610 13606 13592 13634 13636
+ 13589 1
+ 13323 13623
= 13638 13639
+ 13597 5
+ 13641 1
= 13642 13598
all 13643
spec 23 13305 1895
spec 13644 13307 13645
spec 13640 51 13646
subst 13591 13607 13593 13637 13647
subst 13591 13593 13309 13605 13648
s 13308
= 1 13590
+ 13308 0
s 13652
+ 13589 0
s 13654
= 13655 193
add0 13308
law 13657
refl 13653
law 13659
subst 13656 13652 13308 13658 13660
addS 13308 0
law 13662
subst 13591 13653 13650 13661 13663
refl 13587
law 13665
subst 13651 13587 13650 13664 13666
= 13301 193
= 13300 1
* 1 11998
+ 13670 5
+ 1 13671
* 17 13672
* 5 11976
+ 13674 17
+ 5 13675
* 112 13676
= 13677 1
* 17 13671
+ 70 13679
* 112 13675
+ 148 13681
= 13682 1
+ 13306 13679
+ 11974 13681
= 13685 13334
= 13681 1
* 17 13670
+ 13688 69
* 112 13674
+ 13690 479
= 13691 1
+ 13305 69
+ 13323 479
= 13694 13332
refl 13693
law 13696
subst 13695 69 11998 13575 13697
+ 1 479
= 13691 13699
= 13690 1
* 17 11998
* 1 13702
* 5 12665
= 13704 59
= 12665 1
* 11998 17
spec 13440 17 13441
* 69 17
= 12671 12465
refl 13709
law 13711
subst 13710 69 11998 13575 13712
= 1 12671
* 479 1
* 112 70
= 13715 13716
spec 12228 5 12229
spec 13717 17 13718
subst 13714 13709 13702 13719 13712
subst 13706 13709 13707 13713 13720
subst 13706 13707 13304 13708 13721
refl 13703
law 13723
subst 13705 13702 13304 13722 13724
* 13306 11998
spec 13418 11998 13419
* 70 11998
* 148 11976
= 13729 11977
refl 13728
law 13731
subst 13730 70 13306 13426 13732
= 1 13729
spec 13401 11998 13431
subst 13734 13728 13688 13735 13732
subst 13701 13728 13726 13733 13736
subst 13701 13726 13703 13727 13737
subst 13701 13703 13305 13725 13738
refl 13689
law 13740
subst 13700 13688 13305 13739 13741
subst 13692 13693 13321 13698 13742
+ 13674 1
* 112 13744
+ 13690 423
= 13745 13746
spec 12195 13670 12196
spec 13747 5 13748
subst 13687 13689 13321 13743 13749
refl 13684
law 13751
subst 13686 13679 13321 13750 13752
+ 1 13681
= 13682 13754
refl 13680
law 13756
subst 13755 70 13306 13426 13757
subst 13683 13684 13327 13753 13758
spec 12195 1 12196
spec 11369 13671 13760
subst 13678 13680 13327 13759 13761
subst 13678 13327 13308 13344 13762
= 13300 423
= 13299 1
+ 13671 1
+ 13675 5
= 13767 1
+ 13670 13
+ 13674 8
+ 5 13744
= 13770 13771
* 17 12001
+ 13773 8
+ 13773 1
+ 5 13775
= 13774 13776
all 13777
spec 34 13670 1895
spec 13778 1 13779
spec 13772 5 13780
+ 13670 8
+ 13674 18
= 13783 13744
refl 13782
law 13785
subst 13784 8 13 11559 13786
+ 13675 1
+ 13674 25
= 13788 13789
+ 13773 5
+ 13791 1
= 13792 13774
all 13793
spec 23 13670 1895
spec 13794 5 13795
spec 13790 1 13796
subst 13768 13782 13769 13787 13797
subst 13768 13769 13672 13781 13798
= 13299 13
= 13298 1
* 5 13315
* 17 13318
= 13803 1
+ 5 13670
spec 10704 13670 10705
* 5 13306
+ 11353 13807
* 17 11974
+ 11356 13809
= 13810 1
+ 5 13807
+ 17 13809
= 13813 25
= 13809 1
* 64 17
spec 12298 17 12299
* 59 17
* 69 112
= 13819 12465
refl 13818
law 13821
subst 13820 59 64 13394 13822
= 1 13819
spec 84 17 13404
subst 13824 13818 13807 13825 13822
subst 13815 13818 13816 13823 13826
subst 13815 13816 13670 13817 13827
refl 13812
law 13829
subst 13814 13807 13670 13828 13830
+ 1 13809
= 13810 13832
refl 13808
law 13834
subst 13833 11353 5 11379 13835
subst 13811 13812 13805 13831 13836
spec 11386 13306 11387
subst 13804 13808 13805 13837 13838
subst 13804 13805 13671 13806 13839
= 13298 70
refl 533
law 13842
subst 13841 532 13315 13545 13843
subst 13801 13802 13671 13840 13844
refl 534
law 13846
subst 13800 533 13671 13845 13847
subst 13765 13766 13672 13799 13848
refl 535
law 13850
subst 13764 534 13672 13849 13851
subst 13669 13673 13308 13763 13852
refl 536
law 13854
subst 13668 535 13308 13853 13855
subst 13302 13650 13587 13667 13856
subst 13302 13587 13309 13649 13857
subst 13302 13309 538 13586 13858
gen 13859
gen 13860
gen 13861
mp 542 13296 13862
intro 13863
* 5543 5
* 6980 1
s 13866
= 13865 13867
imp 13868 89
all 13869
imp 13870 89
imp 13871 89
all 13872
imp 13873 89
= 58 262
imp 13875 89
all 13876
spec 9408 193 1895
spec 329 1 1895
mp 329 13878 13879
= 113 127
imp 13881 89
all 13882
imp 13883 89
imp 750 186
imp 9241 13885
spec 12950 17 12951
spec 13886 112 13887
+ 193 5
= 13889 17
spec 551 5 1895
+ 6 17
= 13892 1
+ 51 13
+ 168 5
= 1 13895
= 13895 1
+ 3530 5
= 13898 1
+ 51 18
= 13900 216
refl 1965
law 13902
subst 13901 8 13 11559 13903
+ 3530 1
+ 51 25
= 13905 13906
spec 1967 5 1968
spec 13907 1 13908
subst 13899 1965 13894 13904 13909
= 13895 13
= 168 1
+ 5 51
spec 10704 51 10705
= 1 3553
= 3553 1
+ 5 0
s 13917
= 3560 193
add0 5
law 13920
refl 13918
law 13922
subst 13919 13917 5 13921 13923
addS 5 0
law 13925
subst 13916 13918 6 13924 13926
refl 13913
law 13928
subst 13915 13913 6 13927 13929
subst 13912 13913 1963 13914 13930
refl 7
law 13932
subst 13911 6 1963 13931 13933
subst 13897 1964 13894 13910 13934
subst 13896 7 13894 13935 13933
+ 216 5
spec 1967 1 1968
spec 1966 5 13938
= 13892 42
= 6 1
+ 1 51
spec 15 1 1895
spec 14 51 13943
= 1 13913
= 13913 1
+ 1 0
s 13947
= 13918 193
add0 1
law 13950
refl 13948
law 13952
subst 13949 13947 1 13951 13953
addS 1 0
law 13955
subst 13946 13948 193 13954 13956
refl 13942
law 13958
subst 13945 13942 193 13957 13959
subst 13941 13942 216 13944 13960
refl 13889
law 13962
subst 13940 193 216 13961 13963
subst 13893 13937 13894 13939 13964
subst 13893 13894 7 13936 13965
subst 13893 7 17 1895 13966
mp 13890 13891 13967
intro 13968
mp 553 13888 13969
mp 13884 13970 1895
mp 10726 13880 13971
* 5626 5
s 13219
= 13973 13974
imp 13975 89
all 13976
imp 13977 89
imp 13978 89
all 13979
imp 13980 89
* 5543 1
* 5542 5542
* 5542 13983
s 13984
= 13982 13985
imp 13986 89
all 13987
= 216 5542
imp 13989 89
all 13990
imp 13991 89
spec 477 510 1895
= 216 683
imp 13994 89
all 13995
imp 13996 89
imp 414 13997
imp 10885 13998
spec 421 168 1895
spec 13999 262 14000
mp 10881 14001 10916
mp 9455 14002 1895
mp 13992 13993 14003
* 5681 5
s 13204
= 14005 14006
imp 14007 89
all 14008
imp 14009 89
imp 14010 89
all 14011
imp 14012 89
* 676 17
* 676 5625
* 14014 14015
+ 14016 5
* 5626 14017
= 14018 13974
imp 14019 89
all 14020
imp 14021 89
* 249 5542
* 2905 14023
+ 14024 1
spec 14011 14025 1895
* 5543 14025
* 6980 14024
s 14028
= 14027 14029
spec 14020 14024 1895
= 14018 1
* 5543 14024
+ 14033 13982
* 5626 14016
+ 14035 13973
= 14036 1
+ 14033 13985
* 5625 5625
* 5625 14039
s 14040
+ 14035 14041
= 14042 1
* 628 14024
s 14044
+ 14033 14045
* 7576 14016
s 14047
+ 14035 14048
= 14049 1
+ 5543 628
* 14051 14024
s 14052
+ 5626 7576
* 14054 14016
s 14055
* 1 14016
s 14057
= 14056 14058
= 1 7032
= 7032 1
+ 249 168
* 14062 627
s 14063
+ 676 249
* 14065 634
s 14066
= 14067 1
+ 5542 628
s 14069
= 1 14054
+ 5626 1
+ 5625 1
s 14073
= 14072 14074
spec 11 5542 1895
spec 14075 628 14076
refl 14051
law 14078
subst 14071 14051 14070 14077 14079
= 14067 193
* 14065 1
+ 686 358
= 14082 14083
+ 678 5
* 14085 1
+ 10157 59
= 14086 14087
all 14088
spec 80 249 1895
spec 14089 168 14090
spec 14084 627 14091
refl 14064
law 14093
subst 14081 14063 14069 14092 14094
subst 14068 14070 14051 14080 14095
* 1 634
s 14097
= 7032 14098
+ 249 17
s 14100
= 1 14065
addS 249 17
law 14103
refl 14062
law 14105
subst 14102 14062 14101 14104 14106
+ 676 112
= 1 14108
refl 14100
law 14110
subst 14109 14100 127 1895 14111
subst 4012 127 14100 14112 4014
subst 11530 14101 14062 14107 14113
refl 6980
law 14115
subst 14099 676 14062 14114 14116
subst 14061 14064 14051 14096 14117
subst 14060 6980 14051 14118 14116
refl 14053
law 14120
subst 14059 14051 6980 14119 14121
+ 14033 14044
s 14123
+ 14035 14047
s 14125
= 14126 193
= 1 14055
* 14054 1
* 5626 1
* 7576 1
+ 14130 14131
= 14129 14132
+ 5681 5
* 14134 1
* 5681 1
+ 14136 59
= 14135 14137
all 14138
spec 80 5543 1895
spec 14139 628 14140
spec 14133 14024 14141
refl 14052
law 14143
subst 14128 14052 14123 14142 14144
refl 14124
law 14146
subst 14127 14123 14052 14145 14147
addS 14033 14044
law 14149
subst 14050 14124 14053 14148 14150
subst 14050 14053 14029 14122 14151
+ 14035 193
= 14042 14153
= 1 14047
= 14047 1
* 168 2905
* 627 14023
* 14157 14158
* 634 14015
* 1 14160
= 14161 14040
* 249 14014
= 1 14163
= 14163 1
* 168 5
* 249 14166
* 249 17
* 676 14168
= 14169 686
refl 14167
law 14171
subst 14170 14166 627 1895 14172
+ 13674 11974
+ 11998 14174
+ 5 14175
= 1 14169
= 14169 1
+ 5 11998
* 1905 14179
* 2031 11981
= 14181 1
+ 14179 14174
+ 11981 1
+ 17 13366
= 14184 14185
spec 11260 11998 11261
spec 14186 14174 14187
* 51 14179
* 112 14179
+ 14189 14190
* 51 11981
* 127 11981
+ 14192 14193
= 14194 1
+ 14179 14190
+ 11981 14193
= 14197 14184
= 14193 1
+ 11974 13674
+ 1 11999
= 13338 14201
spec 15 11974 1895
spec 14202 13674 14203
* 112 11998
+ 148 14205
* 127 11976
+ 146 14207
= 14208 1
+ 11974 14205
+ 11999 14207
= 14211 13338
= 14207 1
* 5 479
* 17 11969
= 14215 70
refl 14214
law 14217
subst 14216 479 11976 12370 14218
* 11974 17
* 11999 1
* 17 11845
= 14221 14222
spec 13402 112 13403
spec 14223 17 14224
* 148 17
* 146 112
= 14227 12465
refl 14226
law 14229
subst 14228 148 11974 12706 14230
= 1 14227
* 146 1
* 127 70
= 14233 14234
spec 12681 5 12682
spec 14235 17 14236
subst 14232 14226 14205 14237 14230
subst 14213 14226 14220 14231 14238
subst 14213 14220 14214 14225 14239
subst 14213 14214 13674 14219 14240
refl 14210
law 14242
subst 14212 14205 13674 14241 14243
+ 1 14207
= 14208 14245
refl 14206
law 14247
subst 14246 148 11974 12706 14248
subst 14209 14210 14200 14244 14249
* 127 25
+ 146 11845
= 14251 14252
* 262 8
+ 11847 11516
= 14254 14255
all 14256
spec 74 112 1895
spec 14257 5 14258
spec 14253 11998 14259
subst 14199 14206 14200 14250 14260
subst 14199 14200 14174 14204 14261
refl 14196
law 14263
subst 14198 14190 14174 14262 14264
+ 1 14193
= 14194 14266
= 14192 1
* 51 11998
+ 217 14269
+ 6311 12752
= 14271 1
+ 5 14269
+ 17 12752
= 14274 25
spec 56 11998 1895
refl 14273
law 14277
subst 14275 14269 11998 14276 14278
+ 1 12752
= 14271 14280
refl 14270
law 14282
subst 14281 217 5 12766 14283
subst 14272 14273 14179 14279 14284
spec 12773 11998 12779
subst 14268 14270 14179 14285 14286
refl 14191
law 14288
subst 14267 14189 14179 14287 14289
subst 14195 14196 14183 14265 14290
spec 12873 14179 12874
subst 14182 14191 14183 14291 14292
subst 14182 14183 14176 14188 14293
* 1905 14166
* 2031 14168
= 14296 12871
= 14168 1
* 3530 5
* 1905 17
= 14300 1
+ 217 69
+ 6311 479
= 14303 1
+ 5 69
+ 17 479
= 14306 25
refl 14305
law 14308
subst 14307 69 11998 13575 14309
= 14303 13699
refl 14302
law 14312
subst 14311 217 5 12766 14313
subst 14304 14305 14179 14310 14314
= 12852 12855
spec 11522 17 11523
spec 14316 5 14317
subst 14301 14302 14179 14315 14318
= 14168 13306
refl 14166
law 14321
subst 14320 168 3530 3571 14322
subst 14298 14299 14179 14319 14323
refl 14295
law 14325
subst 14297 14166 14179 14324 14326
* 1 14168
= 14169 14328
subst 14329 249 1905 2072 14172
subst 14178 14295 14180 14327 14330
subst 14178 14180 14176 14294 14331
subst 14177 14167 14176 14332 14172
+ 5 11974
* 3530 14334
+ 17 11999
* 1905 14336
= 14337 1
+ 11998 13674
+ 14334 14339
+ 11976 13773
+ 14336 14341
= 14342 1
+ 11974 14339
+ 5 14344
+ 11999 14341
+ 17 14346
= 14347 25
= 14346 1
+ 11998 14200
+ 11999 13773
+ 11976 14351
= 14352 13366
refl 14350
law 14354
subst 14353 14200 14174 14204 14355
+ 11999 13366
+ 11976 13338
= 14357 14358
+ 12108 8
+ 12108 1
+ 5 14361
= 14360 14362
all 14363
spec 34 11974 1895
spec 14364 11998 14365
spec 14359 13674 14366
subst 14349 14350 14175 14356 14367
refl 14345
law 14369
subst 14348 14344 14175 14368 14370
+ 14336 1
+ 17 13338
= 14372 14373
spec 11260 11974 11261
spec 14374 14339 14375
subst 14343 14345 14176 14371 14376
* 51 14334
* 17 14334
+ 14378 14379
* 51 14336
* 112 14336
+ 14381 14382
= 14383 1
+ 14334 14379
+ 14336 14382
= 14386 14372
= 14382 1
+ 69 13809
* 112 11999
+ 479 14390
= 14391 1
+ 11998 13809
+ 11976 14390
= 14394 13366
= 14390 1
* 11998 112
spec 13440 112 13441
* 479 127
= 14399 11837
refl 13819
law 14401
subst 14400 69 11998 13575 14402
= 1 14399
spec 13717 112 13718
subst 14404 13819 13809 14405 14402
subst 14396 13819 14397 14403 14406
subst 14396 14397 13674 14398 14407
refl 14393
law 14409
subst 14395 13809 13674 14408 14410
+ 1 14390
= 14391 14412
refl 14389
law 14414
subst 14413 69 11998 13575 14415
subst 14392 14393 14339 14411 14416
* 112 25
+ 479 423
= 14418 14419
spec 12195 5 12196
spec 14420 11974 14421
subst 14388 14389 14339 14417 14422
refl 14385
law 14424
subst 14387 14379 14339 14423 14425
+ 1 14382
= 14383 14427
= 14381 1
+ 217 13477
* 51 11999
+ 6311 14431
= 14432 1
+ 5 13477
+ 17 14431
= 14435 25
spec 56 11974 1895
refl 14434
law 14438
subst 14436 13477 11974 14437 14439
+ 1 14431
= 14432 14441
refl 14430
law 14443
subst 14442 217 5 12766 14444
subst 14433 14434 14334 14440 14445
spec 12773 11974 12779
subst 14429 14430 14334 14446 14447
refl 14380
law 14449
subst 14428 14378 14334 14448 14450
subst 14384 14385 14340 14426 14451
spec 14316 14334 14317
subst 14338 14380 14340 14452 14453
subst 14338 14340 14176 14377 14454
* 3530 2905
* 1905 14014
= 14457 12852
= 14014 1
* 1905 5
* 2031 17
= 14461 1
+ 217 148
+ 6311 146
= 14464 1
+ 5 148
+ 17 146
= 14467 25
refl 14466
law 14469
subst 14468 148 11974 12706 14470
+ 1 146
= 14464 14472
refl 14463
law 14474
subst 14473 217 5 12766 14475
subst 14465 14466 14334 14471 14476
spec 12873 5 12874
subst 14462 14463 14334 14477 14478
= 14014 13306
refl 2905
law 14481
subst 14480 249 1905 2072 14482
subst 14459 14460 14334 14479 14483
refl 14456
law 14485
subst 14458 2905 14334 14484 14486
* 1 14014
= 14163 14488
refl 14157
law 14490
subst 14489 168 3530 3571 14491
subst 14165 14456 14335 14487 14492
subst 14165 14335 14176 14455 14493
subst 14165 14176 14167 14333 14494
subst 14165 14167 5542 14173 14495
subst 14164 14157 5542 14496 14491
* 5625 1
= 14498 14040
= 1 14160
= 14160 1
* 627 249
* 14502 5542
* 634 676
* 14504 5625
* 1 5625
= 14505 14506
* 634 1
= 14508 14097
spec 66 627 1895
spec 14509 249 14510
refl 14503
law 14512
subst 14507 14502 5542 14511 14513
= 1 14505
* 14504 1
* 634 686
= 14516 14517
* 805 5
* 14519 1
* 805 59
= 14520 14521
all 14522
spec 86 627 1895
spec 14523 249 14524
spec 14518 5542 14525
subst 14515 14503 14158 14526 14513
subst 14501 14503 13983 14514 14527
refl 14158
law 14529
subst 14500 14158 13983 14528 14530
refl 13984
law 14532
subst 14499 13983 14158 14531 14533
subst 14162 5542 14157 14497 14534
* 14014 1
* 7576 14536
* 14163 14508
= 14537 14538
* 7595 59
* 805 1
* 683 14541
= 14540 14542
all 14543
* 5321 59
* 921 70
= 14545 14546
all 14547
all 14548
spec 485 168 1895
spec 14549 627 14550
spec 14544 2905 14551
spec 14539 14023 14552
subst 14156 14159 13984 14535 14553
refl 14044
law 14555
subst 14155 14044 13984 14554 14556
refl 14038
law 14558
subst 14154 13984 14044 14557 14559
subst 14043 14046 14029 14152 14560
+ 14035 1
= 14036 14562
refl 14034
law 14564
subst 14563 13982 13985 1895 14565
subst 14037 14038 14029 14561 14566
+ 14016 1
* 5626 14568
+ 14035 14130
= 14569 14570
* 5681 8
+ 14005 14136
= 14572 14573
all 14574
spec 74 5543 1895
spec 14575 14024 14576
spec 14571 1 14577
subst 14032 14034 14029 14567 14578
mp 14030 14031 14579
intro 14580
mp 14022 14026 14581
intro 14582
mp 14013 1895 14583
intro 14584
gen 14585
mp 13988 14004 14586
intro 14587
dne 14588
mp 13981 1895 14589
intro 14590
gen 14591
mp 13877 13972 14592
intro 14593
dne 14594
mp 13874 1895 14595
intro 14596
gen 14597
mp 508 1895 14598
intro 14599
dne 14600
intro 14601
intro 14602
intro 14603
intro 14604
gen 14605
gen 14606
gen 14607
gen 14608
mp 531 13864 14609
intro 14610
* 11969 69
= 14612 1
* 112 83
* 112 69
* 127 14615
= 14616 1
* 112 12297
* 146 148
= 1 14619
spec 14235 70 14236
refl 481
law 14622
subst 14620 481 14618 14621 14623
= 14616 11845
= 14615 1
* 17 148
= 1 14627
= 14627 1
= 14627 70
refl 12297
law 14631
subst 14630 70 13306 13426 14632
subst 14629 13807 13670 13828 14633
subst 14628 12297 13670 14634 14632
* 17 64
= 14205 1
* 1 69
= 14214 59
refl 14638
law 14640
subst 14639 69 11998 13575 14641
* 13306 5
spec 13418 5 13419
* 70 5
= 14226 13306
refl 14645
law 14647
subst 14646 70 13306 13426 14648
= 1 14226
spec 13401 5 13431
subst 14650 14645 14636 14651 14648
subst 14637 14645 14643 14649 14652
subst 14637 14643 14638 14644 14653
subst 14637 14638 13670 14642 14654
= 14615 423
refl 83
law 14657
subst 14656 59 64 13394 14658
subst 14626 14636 13670 14655 14659
subst 14626 13670 12297 14635 14660
refl 14614
law 14662
subst 14625 83 12297 14661 14663
subst 14617 14618 481 14624 14664
spec 12680 59 12683
subst 14613 14614 481 14665 14666
gen 14667
gen 14668
gen 14669
gen 14670
mp 486 14611 14671
intro 14672
spec 468 1 1895
mp 414 14674 1895
* 168 1
* 17 13303
s 14677
= 14676 14678
imp 14679 89
all 14680
imp 14681 89
s 59
* 6 14683
= 14684 472
spec 14680 14683 1895
s 64
* 193 14687
* 1 1
* 1 14689
s 14690
= 14688 14691
subst 4205 5 193 1895 4237
* 6 5
s 14694
* 4011 14695
= 14696 1
+ 14689 14690
+ 14689 14698
+ 14689 14699
+ 1 14700
+ 1 14701
+ 1 14702
+ 51 14703
+ 51 14704
* 193 193
* 193 14706
s 14707
* 6 6
* 6 14709
s 14710
= 1 14711
= 14711 1
+ 14704 51
+ 470 471
+ 470 14715
+ 470 14716
+ 5 14717
+ 5 14718
+ 5 14719
+ 51 14720
+ 14721 51
= 14722 1
+ 14703 51
+ 51 14724
+ 14720 51
+ 51 14726
= 14727 216
= 14726 1
+ 51 14702
+ 1 14730
spec 12808 14702 12810
+ 14702 51
+ 1 14733
+ 14719 51
+ 5 14735
= 14736 8
= 14735 1
+ 51 14701
+ 1 14739
spec 12808 14701 12810
+ 14701 51
+ 1 14742
+ 14718 51
+ 5 14744
= 14745 8
= 14744 1
+ 51 14700
+ 1 14748
spec 12808 14700 12810
+ 14700 51
+ 1 14751
+ 14717 51
+ 5 14753
= 14754 8
= 14753 1
+ 51 14699
+ 14689 14757
+ 470 216
+ 470 1
+ 51 14760
= 14759 14761
+ 13303 8
+ 13303 1
+ 5 14764
= 14763 14765
all 14766
spec 34 14689 1895
spec 14767 51 14768
spec 14762 14699 14769
+ 14699 51
+ 14689 14771
+ 14716 51
+ 470 14773
= 14774 14760
= 14773 1
+ 51 14698
+ 14689 14777
spec 14762 14698 14769
+ 14698 51
+ 14689 14780
+ 14715 51
+ 470 14782
= 14783 14760
= 14782 1
+ 51 14690
+ 14689 14786
spec 14762 14690 14769
+ 14690 51
+ 14689 14789
+ 471 51
+ 470 14791
= 14792 14760
+ 471 1
+ 1 471
= 14794 14795
spec 15 14690 1895
spec 14796 51 14797
refl 14790
law 14799
subst 14793 14789 14786 14798 14800
+ 14715 1
+ 470 14794
= 14802 14803
+ 13303 5
+ 14805 1
= 14806 14763
all 14807
spec 23 14689 1895
spec 14808 14690 14809
spec 14804 51 14810
subst 14785 14790 14787 14801 14811
subst 14785 14787 14777 14788 14812
refl 14781
law 14814
subst 14784 14780 14777 14813 14815
+ 14716 1
+ 470 14802
= 14817 14818
spec 14808 14698 14809
spec 14819 51 14820
subst 14776 14781 14778 14816 14821
subst 14776 14778 14757 14779 14822
refl 14772
law 14824
subst 14775 14771 14757 14823 14825
+ 14717 1
+ 470 14817
= 14827 14828
spec 14808 14699 14809
spec 14829 51 14830
subst 14756 14772 14758 14826 14831
subst 14756 14758 14748 14770 14832
refl 14752
law 14834
subst 14755 14751 14748 14833 14835
+ 14718 1
+ 5 14827
= 14837 14838
spec 22 14700 11303
spec 14839 51 14840
subst 14747 14752 14749 14836 14841
subst 14747 14749 14739 14750 14842
refl 14743
law 14844
subst 14746 14742 14739 14843 14845
+ 14719 1
+ 5 14837
= 14847 14848
spec 22 14701 11303
spec 14849 51 14850
subst 14738 14743 14740 14846 14851
subst 14738 14740 14730 14741 14852
refl 14734
law 14854
subst 14737 14733 14730 14853 14855
+ 14720 1
+ 5 14847
= 14857 14858
spec 22 14702 11303
spec 14859 51 14860
subst 14729 14734 14731 14856 14861
subst 14729 14731 14704 14732 14862
refl 14725
law 14864
subst 14728 14724 14704 14863 14865
+ 14721 1
+ 51 14857
= 14867 14868
spec 1967 14703 1968
spec 14869 51 14870
subst 14723 14725 14705 14866 14871
s 14704
= 1 14722
+ 14704 0
s 14875
+ 14721 0
s 14877
= 14878 193
add0 14704
law 14880
refl 14876
law 14882
subst 14879 14875 14704 14881 14883
addS 14704 0
law 14885
subst 14723 14876 14873 14884 14886
refl 14714
law 14888
subst 14874 14714 14873 14887 14889
= 14711 193
= 14710 1
+ 1 14689
+ 1 14893
+ 51 14894
* 216 14895
+ 5 470
+ 5 14897
+ 51 14898
* 1963 14899
= 14900 1
+ 1 14699
+ 14895 14902
+ 5 14716
+ 14899 14904
= 14905 1
+ 14894 14902
+ 51 14907
+ 14898 14904
+ 51 14909
= 14910 216
= 14909 1
+ 14893 14902
+ 1 14913
+ 14897 14904
+ 5 14915
= 14916 8
= 14915 1
+ 14689 14902
+ 1 14919
+ 470 14904
+ 5 14921
= 14922 8
+ 470 8
+ 5 14760
= 14924 14925
spec 14767 1 14768
spec 14926 14699 14927
refl 14920
law 14929
subst 14923 14919 14701 14928 14930
+ 14897 1
= 14932 14925
spec 22 14689 11303
spec 14933 14902 14934
subst 14918 14920 14702 14931 14935
refl 14914
law 14937
subst 14917 14913 14702 14936 14938
+ 14898 1
+ 5 14932
= 14940 14941
spec 22 14893 11303
spec 14942 14902 14943
subst 14912 14914 14703 14939 14944
refl 14908
law 14946
subst 14911 14907 14703 14945 14947
+ 14899 1
+ 51 14940
= 14949 14950
spec 1967 14894 1968
spec 14951 14902 14952
subst 14906 14908 14704 14948 14953
* 51 14895
* 1 14895
+ 14955 14956
* 51 14899
* 5 14899
+ 14958 14959
= 14960 1
+ 14895 14956
+ 14899 14959
= 14963 14949
= 14959 1
* 1 14894
+ 52 14966
* 5 14898
+ 11353 14968
= 14969 1
+ 1 14966
+ 5 14968
= 14972 8
= 14968 1
* 1 14893
+ 14689 14975
* 5 14897
+ 470 14977
= 14978 14760
* 5 8
+ 470 59
= 14980 14981
spec 73 1 11407
spec 14982 14689 14983
refl 14976
law 14985
subst 14979 14975 14698 14984 14986
spec 14982 14893 14983
subst 14974 14976 14699 14987 14988
refl 14971
law 14990
subst 14973 14966 14699 14989 14991
+ 1 14968
= 14969 14993
refl 14967
law 14995
subst 14994 52 1 11415 14996
subst 14970 14971 14902 14992 14997
spec 11422 14894 11423
subst 14965 14967 14902 14998 14999
refl 14962
law 15001
subst 14964 14956 14902 15000 15002
+ 1 14959
= 14960 15004
= 14958 1
* 51 14894
+ 13474 15007
* 51 14898
+ 13474 15009
= 15010 1
+ 51 15007
+ 51 15009
= 15013 216
= 15009 1
* 51 14893
+ 55 15016
* 51 14897
+ 217 15018
= 15019 1
+ 1 15016
+ 5 15018
= 15022 8
= 15018 1
* 51 14689
+ 55 15025
* 51 470
+ 217 15027
= 15028 1
+ 1 15025
+ 5 15027
= 15031 8
spec 56 14689 1895
refl 15030
law 15034
subst 15032 15025 14689 15033 15035
+ 1 15027
= 15028 15037
refl 15026
law 15039
subst 15038 55 1 11904 15040
subst 15029 15030 14893 15036 15041
spec 12777 1 12778
spec 12776 14689 15043
subst 15024 15026 14893 15042 15044
refl 15021
law 15046
subst 15023 15016 14893 15045 15047
+ 1 15018
= 15019 15049
refl 15017
law 15051
subst 15050 55 1 11904 15052
subst 15020 15021 14894 15048 15053
spec 12776 14893 15043
subst 15015 15017 14894 15054 15055
refl 15012
law 15057
subst 15014 15007 14894 15056 15058
+ 1 15009
= 15010 15060
refl 15008
law 15062
subst 15061 13474 51 13489 15063
subst 15011 15012 14895 15059 15064
spec 13496 14894 13497
subst 15006 15008 14895 15065 15066
refl 14957
law 15068
subst 15005 14955 14895 15067 15069
subst 14961 14962 14903 15003 15070
spec 11522 1 11523
spec 11521 14895 15072
subst 14901 14957 14903 15071 15073
subst 14901 14903 14704 14954 15074
* 216 14706
* 1963 14709
= 15077 11519
= 14709 1
* 216 216
* 1963 1963
= 15081 1
+ 216 14893
spec 1966 14893 13938
* 1 216
+ 13494 15085
* 51 1963
* 5 1963
+ 15087 15088
= 15089 1
+ 216 15085
+ 1963 15088
= 15092 1964
= 15088 1
+ 52 14689
+ 11353 470
+ 1 470
= 15096 15097
refl 15095
law 15099
subst 15098 52 1 11415 15100
spec 11422 1 11423
subst 15094 15095 14893 15101 15102
refl 15091
law 15104
subst 15093 15085 14893 15103 15105
+ 1 15088
= 15089 15107
= 15087 1
+ 13474 217
= 15110 1
+ 51 55
+ 51 217
= 15113 216
refl 15112
law 15115
subst 15114 55 1 11904 15116
+ 1 217
= 15110 15118
refl 13495
law 15120
subst 15119 13474 51 13489 15121
subst 15111 15112 216 15117 15122
spec 13496 1 13497
subst 15109 13495 216 15123 15124
refl 15086
law 15126
subst 15108 13494 216 15125 15127
subst 15090 15091 15083 15106 15128
spec 11521 216 15072
subst 15082 15086 15083 15129 15130
subst 15082 15083 14895 15084 15131
* 216 193
* 1963 6
= 15134 11519
refl 15133
law 15136
subst 15135 193 216 13961 15137
* 1 6
= 14709 15139
refl 14706
law 15141
subst 15140 193 216 13961 15142
subst 15079 15133 15080 15138 15143
subst 15079 15080 14895 15132 15144
refl 15076
law 15146
subst 15078 14706 14895 15145 15147
* 1 14709
= 14710 15149
refl 14707
law 15151
subst 15150 193 216 13961 15152
subst 14892 15076 14896 15148 15153
subst 14892 14896 14704 15075 15154
refl 14708
law 15156
subst 14891 14707 14704 15155 15157
subst 14713 14873 14714 14890 15158
subst 14713 14714 14705 14872 15159
subst 14712 14708 14705 15160 15157
+ 51 14893
* 1961 15162
+ 51 1963
+ 51 14897
* 15164 15165
= 15166 1
+ 1 14902
+ 51 15168
+ 15162 15169
+ 5 14904
+ 51 15171
+ 15165 15172
= 15173 1
+ 14893 15169
+ 51 15175
+ 14897 15172
+ 51 15177
= 15178 216
= 15177 1
+ 14689 15169
+ 1 15181
+ 470 15172
+ 5 15183
= 15184 8
= 15183 1
+ 14689 15168
+ 51 15187
+ 470 15171
+ 51 15189
= 15190 216
= 15189 1
spec 14926 14902 14927
subst 15192 14920 14702 14931 15193
refl 15188
law 15195
subst 15191 15187 14702 15194 15196
spec 14762 15168 14769
subst 15186 15188 14730 15197 15198
refl 15182
law 15200
subst 15185 15181 14730 15199 15201
spec 14933 15169 14934
subst 15180 15182 14731 15202 15203
subst 15180 14731 14704 14732 15204
refl 15176
law 15206
subst 15179 15175 14704 15205 15207
+ 15165 1
+ 51 14932
= 15209 15210
spec 1967 14893 1968
spec 15211 15169 15212
subst 15174 15176 14705 15208 15213
* 51 15162
* 216 15162
+ 15215 15216
* 51 15165
* 1963 15165
+ 15218 15219
= 15220 1
+ 15162 15216
+ 15165 15219
= 15223 15209
= 15219 1
+ 1 14698
+ 15162 15226
+ 5 14715
+ 15165 15228
= 15229 1
+ 14893 15226
+ 51 15231
+ 14897 15228
+ 51 15233
= 15234 216
= 15233 1
+ 14689 15226
+ 1 15237
+ 470 15228
+ 5 15239
= 15240 8
spec 14926 14698 14927
refl 15238
law 15243
subst 15241 15237 14902 15242 15244
spec 14933 15226 14934
subst 15236 15238 15168 15245 15246
refl 15232
law 15248
subst 15235 15231 15168 15247 15249
spec 15211 15226 15212
subst 15230 15232 15169 15250 15251
* 1 15162
+ 15215 15253
* 5 15165
+ 15218 15255
= 15256 1
+ 15162 15253
+ 15165 15255
= 15259 15209
= 15255 1
+ 52 14975
+ 11353 14977
= 15263 1
+ 1 14975
+ 5 14977
= 15266 8
refl 15265
law 15268
subst 15267 14975 14698 14984 15269
+ 1 14977
= 15263 15271
refl 15262
law 15273
subst 15272 52 1 11415 15274
subst 15264 15265 15226 15270 15275
spec 11422 14893 11423
subst 15261 15262 15226 15276 15277
refl 15258
law 15279
subst 15260 15253 15226 15278 15280
+ 1 15255
= 15256 15282
= 15218 1
+ 13474 15016
+ 13474 15018
= 15286 1
+ 51 15016
+ 51 15018
= 15289 216
refl 15288
law 15291
subst 15290 15016 14893 15045 15292
= 15286 15049
refl 15285
law 15295
subst 15294 13474 51 13489 15296
subst 15287 15288 15162 15293 15297
spec 13496 14893 13497
subst 15284 15285 15162 15298 15299
refl 15254
law 15301
subst 15283 15215 15162 15300 15302
subst 15257 15258 15227 15281 15303
spec 11521 15162 15072
subst 15225 15254 15227 15304 15305
subst 15225 15227 15169 15252 15306
refl 15222
law 15308
subst 15224 15216 15169 15307 15309
+ 1 15219
= 15220 15311
refl 15217
law 15313
subst 15312 15215 15162 15300 15314
subst 15221 15222 15170 15310 15315
* 15164 1
+ 55 11519
= 15317 15318
spec 11522 216 11523
spec 15319 15162 15320
subst 15167 15217 15170 15316 15321
subst 15167 15170 14705 15214 15322
* 193 1
s 15324
* 1961 15325
* 15164 14695
= 15327 15317
= 14695 1
+ 14893 51
+ 14897 51
= 15331 1
+ 51 14689
+ 1 15333
spec 12808 14689 12810
+ 14689 51
+ 1 15336
+ 470 51
+ 5 15338
= 15339 8
= 14760 15097
spec 15 14689 1895
spec 15341 51 15342
refl 15337
law 15344
subst 15340 15336 15333 15343 15345
spec 14933 51 14934
subst 15332 15337 15334 15346 15347
subst 15332 15334 15162 15335 15348
s 14893
= 1 15331
+ 14893 0
s 15352
+ 14897 0
s 15354
= 15355 193
add0 14893
law 15357
refl 15353
law 15359
subst 15356 15352 14893 15358 15360
addS 14893 0
law 15362
subst 15332 15353 15350 15361 15363
refl 15330
law 15365
subst 15351 15330 15350 15364 15366
= 14695 193
= 14694 1
* 216 1
* 1963 5
= 15371 1
+ 55 14689
+ 217 470
= 15374 15097
refl 15373
law 15376
subst 15375 55 1 11904 15377
spec 11521 1 15072
subst 15372 15373 14893 15378 15379
= 14694 64
refl 15324
law 15382
subst 15381 193 216 13961 15383
subst 15369 15370 14893 15380 15384
refl 15325
law 15386
subst 15368 15324 14893 15385 15387
subst 15329 15350 15330 15367 15388
subst 15329 15330 15162 15349 15389
refl 15326
law 15391
subst 15328 15325 15162 15390 15392
* 1 14695
= 14696 15394
s 193
= 4011 1
+ 216 51
+ 1963 51
= 15399 1
+ 51 13942
+ 51 13913
= 15402 216
refl 15401
law 15404
subst 15403 13942 216 13944 15405
spec 1966 51 13938
subst 15400 15401 1961 15406 15407
s 216
= 1 15399
+ 216 0
s 15411
+ 1963 0
s 15413
= 15414 193
add0 216
law 15416
refl 15412
law 15418
subst 15415 15411 216 15417 15419
addS 216 0
law 15421
subst 15400 15412 15409 15420 15422
refl 15398
law 15424
subst 15410 15398 15409 15423 15425
= 4011 193
refl 15396
law 15428
subst 15427 193 216 13961 15429
subst 15397 15409 15398 15426 15430
subst 15397 15398 1961 15408 15431
* 15396 15325
refl 15433
law 15434
subst 15395 15396 1961 15432 15435
subst 14697 15326 15163 15393 15436
subst 14697 15163 14705 15323 15437
subst 14697 14705 14708 15161 15438
subst 14692 193 5 14693 15439
mp 14685 14686 15440
intro 15441
mp 14682 1895 15442
intro 15443
gen 15444
mp 196 14675 15445
intro 15446
dne 15447
intro 15448
gen 15449
mp 478 14673 15450
intro 15451
spec 198 1 1895
= 0 1
imp 15454 89
imp 414 15455
spec 189 0 1895
spec 15456 1 15457
mp 414 15458 1895
subst 4110 1 0 1895 4114
mp 15454 15459 15460
intro 15461
mp 192 15453 15462
intro 15463
gen 15464
mp 469 15452 15465
intro 15466
= 8 249
imp 15468 89
all 15469
imp 15470 89
imp 15471 453
imp 414 15472
all 15473
imp 15474 457
imp 15475 89
imp 15476 89
imp 414 15477
imp 15478 89
imp 15479 89
all 15480
imp 15481 89
imp 465 15482
all 15483
= 8 0
imp 15485 89
all 15486
imp 15487 89
imp 15488 453
imp 414 15489
all 15490
imp 15491 200
imp 15492 89
imp 15493 89
imp 414 15494
imp 15495 89
imp 15496 89
all 15497
imp 15498 89
ind 465
= 59 168
imp 15501 89
all 15502
imp 15503 89
imp 15488 15504
imp 414 15505
all 15506
imp 102 89
imp 15507 15508
imp 15509 89
imp 15510 89
imp 329 15511
imp 15512 89
spec 15497 193 1895
mp 329 1895 13879
= 216 0
imp 15516 89
all 15517
imp 15518 89
spec 181 0 1895
spec 3607 0 4124
mp 414 15521 1895
mp 15488 15522 1895
mp 15519 15520 15523
intro 15524
dne 15525
intro 15526
intro 15527
gen 15528
mp 15507 1895 15529
mp 102 15530 9949
intro 15531
mp 15510 15515 15532
intro 15533
mp 15513 15514 15534
intro 15535
mp 15499 15500 15536
= 8 676
imp 15538 89
all 15539
imp 15540 89
imp 15541 453
imp 414 15542
all 15543
imp 750 89
imp 15544 15545
imp 15546 89
imp 15547 89
imp 414 15548
imp 15549 89
imp 15550 89
all 15551
imp 15552 89
* 5 168
= 216 15554
imp 15555 89
all 15556
imp 15557 89
* 17 249
= 59 15559
imp 15560 89
all 15561
imp 15562 89
imp 15471 15563
imp 414 15564
all 15565
= 113 15554
imp 15567 89
all 15568
imp 15569 89
imp 15570 89
imp 15566 15571
imp 15572 89
imp 15573 89
imp 15558 15574
imp 15575 89
spec 15551 15139 1895
= 216 168
imp 15578 89
all 15579
imp 15580 89
spec 421 1 1895
spec 420 6 15582
mp 414 15583 1895
spec 329 5 1895
mp 15581 15584 15585
mp 15558 1895 15586
= 1 168
imp 15588 89
= 70 112
imp 15590 89
all 15591
imp 15592 89
= 70 148
imp 15594 89
all 15595
imp 15596 89
imp 15593 15597
spec 434 1 1895
spec 433 5 15599
spec 15598 168 15600
imp 494 546
imp 414 15602
spec 15603 1 1895
mp 414 15604 1895
spec 436 17 13185
spec 209 168 10681
mp 15471 15607 1895
mp 15589 15608 1895
mp 357 15606 15609
mp 449 15605 15610
mp 453 15601 15611
mp 15563 1895 15612
intro 15613
= 64 15554
spec 15561 5 1895
= 13306 15559
subst 4110 1 168 1895 4114
* 1 249
= 358 15619
spec 66 168 1895
spec 15620 5 15621
subst 15617 168 1 15618 15622
mp 15615 15616 15623
intro 15624
mp 15563 1895 15625
intro 15626
mp 15589 15614 15627
intro 15628
dne 15629
intro 15630
intro 15631
gen 15632
mp 15566 1895 15633
= 8 15554
imp 15635 89
all 15636
imp 15637 89
spec 9059 1 9060
spec 10839 15139 15639
mp 121 15640 1895
spec 444 1 1895
spec 443 6 15642
mp 15581 15643 15585
mp 15638 15641 15644
mp 15570 15634 15645
intro 15646
mp 15573 15587 15647
intro 15648
mp 15576 15577 15649
intro 15650
intro 15651
mp 121 1895 1895
intro 15653
intro 15654
mp 458 1895 15655
intro 15656
dne 15657
mp 121 15652 15658
intro 15659
mp 456 1895 1895
intro 15661
intro 15662
mp 458 1895 15663
intro 15664
dne 15665
mp 456 15660 15666
intro 15667
mp 459 1895 1895
intro 15669
intro 15670
mp 461 1895 15671
intro 15672
dne 15673
mp 459 15668 15674
intro 15675
mp 461 1895 9219
intro 15677
dne 15678
mp 414 15676 15679
intro 15680
mp 462 15681 1895
mp 15553 1895 15682
intro 15683
gen 15684
mp 464 1895 15685
intro 15686
dne 15687
intro 15688
gen 15689
mp 15484 15537 15690
gen 15691
mp 467 15467 15692
intro 15693
+ 11356 1
= 15695 69
imp 15696 89
all 15697
imp 15698 89
= 25 11356
imp 15700 89
all 15701
imp 15702 89
= 113 12181
imp 15704 89
all 15705
imp 15706 89
+ 12181 1
= 15708 5
imp 15709 89
all 15710
imp 15711 89
imp 15712 121
imp 15707 15713
spec 10840 11353 10841
spec 15714 59 15715
= 5 11353
spec 3046 11353 3047
= 1 11356
refl 11353
law 15720
subst 15719 11353 5 11379 15721
mp 15717 15718 15722
mp 15703 15716 15723
= 15708 148
imp 15725 89
all 15726
imp 15727 89
imp 414 15728
imp 12994 15729
= 147 12192
imp 15731 89
all 15732
imp 15733 89
imp 108 15734
imp 3716 15735
all 15736
= 1929 112
imp 15738 89
all 15739
imp 15740 89
* 262 17
+ 15742 1
= 15743 148
imp 15744 89
all 15745
imp 15746 89
imp 108 15747
imp 15741 15748
all 15749
all 15750
spec 157 5 1895
spec 15751 5 15752
spec 15737 51 15753
spec 15730 1 15754
mp 9254 15755 9256
mp 414 15756 1895
mp 15699 15724 15757
intro 15758
gen 15759
gen 15760
mp 445 15694 15761
intro 15762
+ 3553 1
= 15764 13913
imp 15765 89
all 15766
imp 15767 89
= 3496 18
imp 15769 89
all 15770
imp 15771 89
imp 15772 3195
all 15773
spec 166 5 1895
spec 15774 1 15775
spec 164 51 15776
= 169 13913
imp 15778 89
all 15779
imp 15780 89
= 15764 168
imp 15782 89
all 15783
imp 15784 89
+ 1913 1
= 15786 249
imp 15787 89
all 15788
imp 15789 89
= 15786 5
imp 15791 89
all 15792
imp 15793 89
imp 1752 15794
imp 15790 15795
+ 1915 1
= 15797 17
imp 15798 89
all 15799
imp 15800 89
= 15797 5
imp 15802 89
all 15803
imp 15804 89
imp 108 15805
imp 15801 15806
all 15807
spec 125 13913 1895
spec 15808 6 15809
spec 15796 13942 15810
= 13913 6
imp 13916 15794
spec 110 13913 1895
spec 15813 6 15814
refl 6
law 15816
subst 15588 6 1963 13931 15817
subst 13916 1963 6 15818 13914
mp 15812 15815 15819
mp 15785 15811 15820
= 7 13913
imp 15822 89
all 15823
imp 15824 89
= 780 168
imp 15826 89
all 15827
imp 15828 89
imp 186 1752
imp 15829 15830
spec 9318 193 9319
spec 15831 13942 15832
mp 173 15833 1895
= 193 13942
imp 13941 186
spec 110 193 1895
spec 15836 13942 15837
subst 13945 13942 216 13944 13959
subst 13941 216 13942 15839 13961
mp 15835 15838 15840
mp 15825 15834 15841
mp 15781 15821 15842
mp 15768 15777 15843
intro 15844
gen 15845
gen 15846
mp 438 15763 15847
intro 15848
= 11845 479
imp 15850 89
all 15851
imp 15852 89
* 112 64
= 15854 69
spec 15851 64 1895
* 127 11998
= 15857 1
* 423 5
* 12192 17
= 15860 13306
refl 15859
law 15862
subst 15861 423 17 1895 15863
= 1 15860
spec 12681 1 12682
spec 12227 5 15866
subst 15865 15859 15854 15867 15863
subst 15858 15859 69 15864 15868
mp 15855 15856 15869
intro 15870
mp 15853 1895 15871
intro 15872
gen 15873
mp 426 1895 15874
intro 15875
dne 15876
intro 15877
gen 15878
gen 15879
gen 15880
mp 435 15849 15881
intro 15882
+ 13474 1
= 15884 69
imp 15885 89
all 15886
imp 15887 89
= 216 13474
imp 15889 89
all 15890
imp 15891 89
= 15884 5
imp 15893 89
all 15894
imp 15895 89
imp 15896 414
imp 15892 15897
spec 3608 13474 3609
spec 15898 59 15899
= 51 13474
= 51 1
imp 15902 414
spec 110 51 1895
spec 15903 13474 15904
= 1 13474
refl 13474
law 15907
subst 15906 13474 51 13489 15908
mp 15901 15905 15909
mp 15892 15900 15910
= 15884 148
imp 15912 89
all 15913
imp 15914 89
imp 414 15915
imp 608 15916
= 10896 12192
imp 15918 89
all 15919
imp 15920 89
imp 108 15921
imp 490 15922
all 15923
spec 10911 5 10912
spec 15924 51 15925
spec 15917 1 15926
mp 410 15927 1895
mp 414 15928 1895
mp 15888 15911 15929
intro 15930
intro 15931
gen 15932
gen 15933
mp 422 15883 15934
intro 15935
imp 386 89
all 15937
= 9967 17
imp 15939 89
all 15940
imp 15941 89
imp 15942 89
imp 731 15943
imp 15944 89
imp 15945 89
all 15946
imp 15947 89
* 193 5
spec 370 15949 1895
spec 15948 17 15950
imp 739 89
all 15952
imp 15953 89
spec 15952 1 1895
imp 9974 739
* 511 1
+ 15957 5
= 15958 627
imp 15959 89
all 15960
imp 15961 89
imp 15962 89
imp 8924 15963
imp 15964 89
imp 15965 9294
all 15966
= 379 634
imp 15968 89
all 15969
imp 15970 89
imp 15971 89
imp 377 15972
imp 15973 89
= 634 388
imp 15975 89
all 15976
imp 15977 89
imp 15978 89
imp 377 15979
imp 15980 89
imp 15974 15981
all 15982
all 15983
spec 399 112 1895
spec 15984 17 15985
spec 15967 5 15986
spec 15956 1 15987
mp 386 15988 1895
mp 395 15955 15989
intro 15990
mp 15954 1895 15991
intro 15992
gen 15993
mp 15938 15951 15994
intro 15995
dne 15996
gen 15997
gen 15998
gen 15999
mp 406 15936 16000
intro 16001
mp 385 1895 10101
intro 16003
dne 16004
mp 377 1895 16005
mp 383 1895 1895
intro 16007
intro 16008
mp 385 1895 16009
intro 16010
dne 16011
spec 266 1 1895
= 1 10114
subst 16014 379 127 1895 10122
subst 6039 379 388 10123 16015
mp 389 16013 16016
intro 16017
mp 268 1895 16018
intro 16019
gen 16020
mp 382 16012 16021
intro 16022
dne 16023
mp 392 16006 16024
intro 16025
intro 16026
gen 16027
gen 16028
gen 16029
gen 16030
mp 400 16002 16031
intro 16032
= 359 168
imp 16034 89
all 16035
imp 16036 89
imp 16037 89
imp 357 16038
imp 16039 89
imp 16040 89
all 16041
imp 16042 89
imp 369 16043
all 16044
= 7 168
imp 16046 89
all 16047
imp 16048 89
+ 14676 5
= 16050 0
imp 16051 89
all 16052
imp 16053 89
imp 16054 89
imp 16049 16055
imp 16056 89
imp 16057 89
all 16058
imp 16059 89
ind 369
+ 58 0
= 16062 0
imp 16063 89
all 16064
imp 16065 89
imp 16066 89
imp 329 16067
imp 16068 89
spec 16058 0 1895
* 193 0
+ 16071 0
= 16072 0
spec 16064 0 1895
* 6 0
+ 16075 0
= 16076 1
mul0 193
law 16078
add0 16071
law 16080
subst 16077 16071 0 16079 16081
mp 16073 16074 16082
intro 16083
mp 16066 15515 16084
intro 16085
mp 16069 16070 16086
intro 16087
mp 16060 16061 16088
+ 686 5
= 16090 249
imp 16091 89
all 16092
imp 16093 89
imp 16094 89
imp 12972 16095
imp 16096 89
imp 16097 89
all 16098
imp 16099 89
mp 363 1895 1895
intro 16101
intro 16102
mp 365 1895 16103
intro 16104
dne 16105
+ 10157 5
= 16107 676
imp 16108 89
all 16109
imp 16110 89
imp 16111 89
imp 13063 16112
imp 16113 89
imp 16114 89
all 16115
imp 16116 89
= 6 249
imp 16118 89
+ 5818 1
= 16120 676
imp 16121 89
all 16122
imp 16123 89
+ 686 168
= 16125 249
imp 16126 89
all 16127
imp 16128 89
imp 16129 89
imp 16124 16130
imp 16131 89
spec 16115 6 1895
imp 13912 89
= 251 5
imp 16135 89
all 16136
imp 16137 89
imp 16134 16138
imp 1752 16139
spec 210 6 1895
spec 16140 249 16141
mp 9262 16142 1895
mp 16119 16143 1895
mp 16124 1895 16144
+ 358 6
= 16146 168
spec 16127 1 1895
+ 683 168
= 16149 1
s 359
s 10144
= 16152 193
refl 16151
law 16154
subst 16153 359 17 1895 16155
addS 358 5
law 16157
subst 16150 16151 168 16156 16158
mp 16147 16148 16159
intro 16160
mp 16129 16145 16161
intro 16162
mp 16132 16133 16163
intro 16164
mp 16117 1895 16165
intro 16166
+ 686 0
= 16168 249
imp 16169 89
all 16170
imp 16171 89
imp 16172 89
imp 10885 16173
imp 16174 89
spec 16115 0 1895
spec 329 112 1895
mp 10885 1895 16177
* 249 193
+ 16179 0
= 16180 168
spec 16170 193 1895
+ 10579 0
= 16183 1
+ 358 249
= 10424 1
+ 64 1
+ 64 168
= 16187 16188
= 1 676
subst 15588 6 249 1895 15817
refl 249
law 16192
subst 16190 249 6 16191 16193
+ 58 6
refl 16195
law 16196
subst 16189 6 249 16194 16197
subst 16186 16146 168 16159 16198
mulS 249 1
law 16200
add0 16179
law 16202
subst 16184 16179 16185 16201 16203
subst 16184 16185 168 16199 16204
mp 16181 16182 16205
intro 16206
mp 16172 16178 16207
intro 16208
mp 16175 16176 16209
intro 16210
mp 16117 1895 16211
intro 16212
mp 16119 16167 16213
intro 16214
dne 16215
mp 16117 1895 16216
intro 16217
gen 16218
mp 362 16106 16219
intro 16220
dne 16221
intro 16222
mp 365 1895 10315
intro 16224
dne 16225
mp 357 16223 16226
mp 16100 1895 16227
intro 16228
gen 16229
mp 368 1895 16230
intro 16231
dne 16232
intro 16233
gen 16234
mp 16045 16089 16235
gen 16236
mp 371 16033 16237
intro 16238
s 232
s 16240
= 16241 224
imp 16242 89
all 16243
imp 16244 89
imp 16245 89
imp 222 16246
imp 16247 89
= 16241 241
imp 16249 89
all 16250
imp 16251 89
imp 16252 89
imp 239 16253
imp 16254 89
= 16241 264
imp 16256 89
all 16257
imp 16258 89
imp 16259 89
imp 261 16260
imp 16261 89
= 16241 279
imp 16263 89
all 16264
imp 16265 89
imp 16266 89
imp 277 16267
imp 16268 89
= 16241 297
imp 16270 89
all 16271
imp 16272 89
imp 16273 89
imp 295 16274
imp 16275 89
imp 16269 16276
imp 16262 16277
imp 334 16278
all 16279
all 16280
all 16281
imp 16255 89
imp 16282 16283
imp 16284 89
imp 16285 89
imp 16255 16286
imp 16287 89
imp 16288 89
imp 16248 16289
imp 16290 89
imp 16291 89
all 16292
imp 16293 89
spec 351 16241 1895
s 13474
= 216 16296
imp 16297 89
all 16298
imp 16299 89
* 1 16296
+ 16301 0
= 16241 16302
imp 16303 89
all 16304
imp 16305 89
imp 16306 89
imp 16300 16307
imp 16308 89
* 232 51
s 16310
= 233 16311
imp 16312 89
all 16313
imp 16314 89
* 1 16311
+ 16316 51
= 16241 16317
imp 16318 89
all 16319
imp 16320 89
imp 16321 89
imp 16315 16322
imp 16323 89
* 249 51
s 16325
= 169 16326
imp 16327 89
all 16328
imp 16329 89
* 1 16326
+ 16331 17
= 16241 16332
imp 16333 89
all 16334
imp 16335 89
imp 16336 89
imp 16330 16337
imp 16338 89
* 250 51
s 16340
= 7 16341
imp 16342 89
all 16343
imp 16344 89
* 1 16341
+ 16346 5
= 16241 16347
imp 16348 89
all 16349
imp 16350 89
imp 16351 89
imp 16345 16352
imp 16353 89
* 289 51
s 16355
= 288 16356
imp 16357 89
all 16358
imp 16359 89
* 1 16356
+ 16361 18
= 16241 16362
imp 16363 89
all 16364
imp 16365 89
imp 16366 89
imp 16360 16367
imp 16368 89
imp 16354 16369
imp 16339 16370
imp 334 16371
all 16372
all 16373
all 16374
imp 16324 89
imp 16375 16376
imp 16377 89
imp 16378 89
imp 16324 16379
imp 16380 89
imp 16381 89
imp 16309 16382
imp 16383 89
spec 16292 51 1895
= 1909 16296
spec 16298 51 1895
= 1 16296
= 16296 1
= 16296 193
refl 16296
law 16391
subst 16390 13474 51 13489 16392
subst 16389 232 1909 1953 16393
subst 16388 16296 1909 16394 16392
mp 16386 16387 16395
intro 16396
mp 16300 1895 16397
* 232 16296
+ 16399 0
= 16241 16400
spec 16304 232 1895
= 16241 1
+ 51 1909
+ 51 16404
= 1 16400
= 16400 1
+ 16405 0
add0 16405
law 16409
= 16400 13947
= 16399 1
* 1909 1909
= 16413 1
+ 1909 1909
spec 1962 1909 1969
* 51 1909
+ 16417 16417
= 16418 1
+ 1909 16417
= 16420 1960
= 16417 1
+ 13474 13474
= 16423 1
+ 51 13474
= 16425 216
refl 16425
law 16427
subst 16426 13474 51 13489 16428
+ 1 13474
= 16423 16430
refl 16423
law 16432
subst 16431 13474 51 13489 16433
subst 16424 16425 1909 16429 16434
spec 13496 51 13497
subst 16422 16423 1909 16435 16436
refl 16420
law 16438
subst 16421 16417 1909 16437 16439
+ 1 16417
= 16418 16441
refl 16418
law 16443
subst 16442 16417 1909 16437 16444
subst 16419 16420 16415 16440 16445
* 1909 1
+ 55 55
= 16447 16448
spec 11522 51 11523
spec 16449 1909 16450
subst 16414 16418 16415 16446 16451
subst 16414 16415 16405 16416 16452
* 1909 16296
= 16454 16447
refl 16454
law 16456
subst 16455 16296 1909 16394 16457
= 16399 16301
refl 16399
law 16460
subst 16459 232 1909 1953 16461
subst 16412 16454 16413 16458 16462
subst 16412 16413 16405 16453 16463
refl 16400
law 16465
subst 16411 16399 16405 16464 16466
subst 16407 16408 16405 16410 16467
subst 16406 16400 16405 16468 16466
+ 16404 51
= 16470 1
+ 1909 51
+ 51 16472
= 16473 216
spec 1962 51 1969
refl 16473
law 16476
subst 16474 16472 16404 16475 16477
+ 16404 1
+ 51 1960
= 16479 16480
spec 1967 1909 1968
spec 16481 51 16482
subst 16471 16473 16405 16478 16483
s 16404
= 1 16470
+ 16404 0
s 16487
= 16488 193
add0 16404
law 16490
refl 16488
law 16492
subst 16489 16487 16404 16491 16493
addS 16404 0
law 16495
subst 16471 16488 16485 16494 16496
refl 16470
law 16498
subst 16486 16470 16485 16497 16499
= 16241 193
= 16240 1
s 1909
= 1 16472
= 16472 1
+ 1909 0
s 16506
= 16507 193
add0 1909
law 16509
refl 16507
law 16511
subst 16508 16506 1909 16510 16512
addS 1909 0
law 16514
subst 16505 16507 16503 16513 16515
refl 16472
law 16517
subst 16504 16472 16503 16516 16518
= 16240 193
refl 16240
law 16521
subst 16520 232 1909 1953 16522
subst 16502 16503 16472 16519 16523
subst 16502 16472 16404 16475 16524
refl 16241
law 16526
subst 16501 16240 16404 16525 16527
subst 16403 16485 16470 16500 16528
subst 16403 16470 16405 16484 16529
subst 16403 16405 16400 16469 16530
mp 16401 16402 16531
intro 16532
mp 16306 16398 16533
intro 16534
mp 16309 1895 16535
+ 232 51
= 16537 16311
spec 16313 51 1895
= 16537 1
= 1 16311
= 16311 1
= 16311 193
= 16310 1
* 1909 51
= 16545 1
spec 16449 51 16450
subst 16546 16423 1909 16435 16547
= 16310 52
refl 16310
law 16550
subst 16549 232 1909 1953 16551
subst 16544 16545 1909 16548 16552
refl 16311
law 16554
subst 16543 16310 1909 16553 16555
subst 16542 16503 16472 16519 16556
subst 16542 16472 16404 16475 16557
subst 16541 16311 16404 16558 16555
= 16537 13942
refl 16537
law 16561
subst 16560 232 1909 1953 16562
subst 16540 16472 16404 16475 16563
subst 16540 16404 16311 16559 16564
mp 16538 16539 16565
intro 16566
mp 16315 1895 16567
* 51 16311
+ 16569 51
= 16241 16570
spec 16319 51 1895
= 1 16570
= 16570 1
= 16570 13942
= 16569 1
* 51 16404
= 16577 1
+ 13474 16417
= 16579 1
+ 51 16417
= 16581 216
refl 16581
law 16583
subst 16582 16417 1909 16437 16584
= 16579 16441
refl 16579
law 16587
subst 16586 13474 51 13489 16588
subst 16580 16581 16404 16585 16589
spec 13496 1909 13497
subst 16578 16579 16404 16590 16591
= 16569 55
refl 16569
law 16594
subst 16593 16311 16404 16558 16595
subst 16576 16577 16404 16592 16596
refl 16570
law 16598
subst 16575 16569 16404 16597 16599
subst 16574 16470 16405 16484 16600
subst 16573 16570 16405 16601 16599
subst 16403 16405 16570 16602 16530
mp 16571 16572 16603
intro 16604
mp 16321 16568 16605
intro 16606
mp 16324 1895 16607
= 251 249
imp 16609 89
all 16610
imp 16611 89
spec 181 168 1895
= 5620 51
imp 16614 89
all 16615
imp 16616 89
imp 414 5804
imp 16617 16618
spec 5817 51 5819
spec 16619 168 16620
mp 334 16621 1895
mp 10881 16622 10916
mp 16612 16613 16623
intro 16624
dne 16625
intro 16626
intro 16627
intro 16628
gen 16629
gen 16630
gen 16631
mp 16375 1895 16632
mp 16324 16633 16607
intro 16634
mp 16378 16608 16635
intro 16636
mp 16381 16536 16637
intro 16638
mp 16384 16385 16639
intro 16640
mp 16294 16295 16641
intro 16642
mp 353 16239 16643
intro 16644
imp 97 329
spec 175 0 1895
spec 16646 1 16647
mp 97 16648 4239
gen 16649
mp 330 16645 16650
intro 16651
imp 255 16278
all 16653
all 16654
all 16655
imp 16248 89
imp 16656 16657
imp 16658 89
imp 16659 89
imp 16255 16660
imp 16661 89
imp 16662 89
imp 16248 16663
imp 16664 89
imp 16665 89
all 16666
imp 16667 89
spec 323 16241 1895
imp 255 16371
all 16670
all 16671
all 16672
imp 16309 89
imp 16673 16674
imp 16675 89
imp 16676 89
imp 16324 16677
imp 16678 89
imp 16679 89
imp 16309 16680
imp 16681 89
spec 16666 51 1895
= 2 249
imp 16684 89
all 16685
imp 16686 89
= 5620 0
imp 16688 89
all 16689
imp 16690 89
imp 97 5804
imp 16691 16692
spec 5817 0 5819
spec 16693 168 16694
mp 255 16695 1895
spec 97 168 1895
mp 16687 16696 16697
mp 16612 16613 16698
intro 16699
dne 16700
intro 16701
intro 16702
intro 16703
gen 16704
gen 16705
gen 16706
mp 16673 1895 16707
mp 16309 16708 16535
intro 16709
mp 16676 16608 16710
intro 16711
mp 16679 16536 16712
intro 16713
mp 16682 16683 16714
intro 16715
mp 16668 16669 16716
intro 16717
mp 325 16652 16718
intro 16719
spec 9318 1 9319
spec 12949 5 16721
spec 9679 1 9680
mp 108 16723 1895
mp 187 16724 1895
mp 186 16722 16725
mp 204 16726 1895
mp 9310 9311 16727
intro 16728
dne 16729
intro 16730
intro 16731
gen 16732
gen 16733
mp 215 16720 16734
intro 16735
mp 192 15453 1895
spec 1037 1 1895
+ 676 5
= 16739 1
= 1 133
refl 135
law 16742
subst 16741 135 17 1895 16743
subst 3766 17 135 16744 4019
= 16739 128
+ 51 3554
+ 112 193
+ 127 6
= 1 16749
= 16749 1
+ 127 1963
= 16752 1
+ 51 2171
= 16754 216
refl 3473
law 16756
subst 16755 113 3554 4187 16757
spec 1927 1 1934
subst 16753 3473 16747 16758 16759
= 16749 128
refl 16748
law 16762
subst 16761 193 216 13961 16763
subst 16751 3472 16747 16760 16764
subst 16750 16748 16747 16765 16763
+ 1905 1
+ 2031 5
= 16768 1
spec 2041 1 2042
subst 16769 3473 16747 16758 16770
= 16739 13
refl 780
law 16773
subst 16772 249 1905 2072 16774
subst 16740 16767 16747 16771 16775
subst 16740 16747 16748 16766 16776
subst 16746 193 5 14693 16777
subst 16740 135 17 16745 16778
mp 2278 16738 16779
intro 16780
mp 1039 1895 16781
intro 16782
gen 16783
mp 196 16737 16784
intro 16785
dne 16786
mp 2281 1895 16787
intro 16788
= 112 113
= 1 2056
refl 3139
law 16792
subst 16791 3139 17 3141 16793
subst 16790 0 1 15460 16794
subst 5186 25 5 1895 16795
mp 37 1895 16796
intro 16797
dne 16798
mp 2281 1895 16799
intro 16800
mp 192 16789 16801
intro 16802
dne 16803
mp 2281 1895 16804
intro 16805
gen 16806
mp 107 1895 16807
intro 16808
dne 16809
intro 16810
intro 16811
gen 16812
gen 16813
mp 211 16736 16814
intro 16815
imp 186 89
= 8 168
imp 16818 89
all 16819
imp 16820 89
imp 16817 16821
all 16822
imp 206 16823
all 16824
imp 97 89
imp 16826 15488
all 16827
ind 206
mp 97 1895 4239
intro 16830
dne 16831
intro 16832
gen 16833
mp 16828 16829 16834
= 25 249
imp 16836 89
all 16837
imp 16838 89
spec 175 1 1895
spec 174 17 16840
imp 15545 494
spec 16842 1 1895
imp 750 8038
spec 175 17 1895
spec 16844 1 16845
mp 121 16846 1895
subst 2289 193 5 14693 16847
mp 2281 1895 16848
intro 16849
mp 457 16843 16850
mp 449 16841 16851
subst 15541 193 5 14693 16852
mp 16839 1895 16853
intro 16854
gen 16855
mp 196 16737 16856
intro 16857
dne 16858
mp 16821 1895 16859
intro 16860
spec 97 6 1895
subst 15471 0 1 15460 16862
mp 16821 1895 16863
intro 16864
mp 192 16861 16865
intro 16866
dne 16867
intro 16868
gen 16869
intro 16870
gen 16871
mp 16825 16835 16872
mp 207 16816 16873
intro 16874
= 193 0
imp 16876 89
= 6 193
imp 16878 89
all 16879
imp 16880 89
imp 16877 16881
imp 198 16882
all 16883
= 0 0
imp 16885 89
= 0 193
imp 16887 89
all 16888
imp 16889 89
imp 16886 16890
ind 198
refl 0
law 16893
mp 16885 1895 16894
intro 16895
dne 16896
intro 16897
mp 16891 16892 16898
= 193 193
spec 16879 1 1895
refl 193
law 16902
mp 16900 16901 16903
intro 16904
intro 16905
intro 16906
gen 16907
mp 16884 16899 16908
mp 199 16875 16909
intro 16910
mp 186 16722 1895
spec 110 1 1895
spec 109 5 16913
subst 4205 5 1 1895 4237
mp 4110 16914 16915
mp 204 16912 16916
mp 9310 9311 16917
intro 16918
intro 16919
gen 16920
gen 16921
mp 190 16911 16922
intro 16923
nz 1
law 16925
+ 5 193
= 16927 13917
+ 1 6
= 16929 13947
= 6 0
imp 16930 16931
+ 1 168
= 16933 13
= 168 5
imp 16934 16935
all 16936
spec 46 193 1895
spec 16937 0 16938
spec 16932 5 16939
+ 17 6
= 16941 1
= 1 3139
refl 13917
law 16944
subst 16943 13917 5 13921 16945
subst 13897 5 13917 16946 1895
+ 17 1963
= 16948 1
+ 17 216
= 16950 13906
spec 11601 51 11602
spec 16951 1 16952
subst 16949 1965 13894 13904 16953
= 16941 25
refl 16927
law 16956
subst 16955 193 216 13961 16957
subst 16942 12807 13894 16954 16958
subst 16942 13894 7 13936 16959
subst 16942 7 13917 16947 16960
mp 16928 16940 16961
mp 16876 16926 16962
mp 89 1895 16963
intro 16964
gen 16965
mp 179 1895 16966
intro 16967
dne 16968
intro 16969
gen 16970
mp 182 16924 16971
intro 16972
spec 15827 1 1895
= 6615 193
= 1 135
refl 25
law 16977
subst 16976 25 5 1895 16978
subst 4205 5 25 16979 4237
= 6615 1
+ 51 42
s 25
= 1 5655
= 5655 1
+ 42 51
+ 5 112
+ 16987 51
= 16988 1
+ 1 3530
spec 12808 17 12810
+ 1 3553
+ 5 1913
= 16993 8
refl 16992
law 16995
subst 16994 3553 3530 3557 16996
+ 16987 1
= 16998 11599
spec 22 17 11303
spec 16999 51 17000
subst 16989 16992 16990 16997 17001
subst 16989 16990 16982 16991 17002
s 42
= 1 16988
+ 42 0
s 17006
+ 16987 0
s 17008
= 17009 193
add0 42
law 17011
refl 17007
law 17013
subst 17010 17006 42 17012 17014
addS 42 0
law 17016
subst 16989 17007 17004 17015 17017
refl 16986
law 17019
subst 17005 16986 17004 17018 17020
= 5655 193
spec 3555 1 3556
refl 16983
law 17024
subst 17022 25 42 17023 17025
subst 16985 17004 16986 17021 17026
subst 16985 16986 16982 17003 17027
subst 16984 16983 16982 17028 17025
+ 1905 5
= 17030 1
+ 51 135
= 17032 216
refl 13906
law 17034
subst 17033 25 42 17023 17035
= 16767 3473
spec 1967 17 1968
spec 17037 1 17038
subst 17031 13906 16982 17036 17039
= 6615 13
refl 169
law 17042
subst 17041 168 3530 3571 17043
subst 16981 13905 16982 17040 17044
subst 16981 16982 16983 17029 17045
subst 16975 25 5 16980 17046
mp 170 16974 17047
intro 17048
mp 15829 1895 17049
intro 17050
gen 17051
mp 107 1895 17052
intro 17053
dne 17054
intro 17055
gen 17056
gen 17057
mp 176 16973 17058
intro 17059
+ 113 5
= 17061 18
= 3496 113
= 2171 112
imp 17063 17064
= 8754 8
= 8753 5
imp 17066 17067
all 17068
spec 40 113 1895
spec 17069 17 17070
spec 17065 5 17071
+ 2171 17
= 17073 1
+ 1 16987
+ 133 5
= 1 17076
= 17076 1
+ 3461 5
= 17079 1
+ 5 3554
spec 32 112 11617
+ 17 2171
= 17083 25
refl 11599
law 17085
subst 17084 113 3554 4187 17086
+ 3461 1
+ 17 128
= 17088 17089
spec 11260 112 11261
spec 17090 1 17091
subst 17080 11599 17081 17087 17092
subst 17080 17081 17075 17082 17093
= 17076 13
spec 1919 5 1920
refl 159
law 17097
subst 17095 135 16987 17096 17098
subst 17078 16998 17075 17094 17099
subst 17077 159 17075 17100 17098
+ 3554 5
+ 3674 17
= 17103 1
+ 1 135
+ 5 133
= 17106 8
refl 17105
law 17108
subst 17107 135 16987 17096 17109
= 3675 3476
spec 22 112 11303
spec 17111 5 17112
subst 17104 17105 17075 17110 17113
= 17073 42
refl 17061
law 17116
subst 17115 113 3554 4187 17117
subst 17074 17102 17075 17114 17118
subst 17074 17075 159 17101 17119
subst 17074 159 18 1895 17120
mp 17062 17072 17121
mp 114 4185 17122
intro 17123
mp 132 1895 17124
intro 17125
gen 17126
mp 162 1895 17127
intro 17128
dne 17129
intro 17130
gen 17131
gen 17132
gen 17133
mp 167 17060 17134
intro 17135
* 262 112
+ 17137 1
= 17138 146
imp 17139 89
all 17140
imp 17141 89
* 627 127
+ 17143 1
= 17144 17137
imp 17145 89
all 17146
imp 17147 89
+ 11974 11845
+ 17137 17149
= 17150 146
spec 17146 17149 1895
+ 11999 64
+ 17143 17153
= 17154 12465
= 1 11144
refl 590
law 17157
subst 17156 590 127 1895 17158
subst 4886 127 590 17159 4888
* 11144 5
+ 11999 17161
+ 17143 17162
* 11144 1
= 17163 17164
= 1 2171
refl 113
law 17167
subst 17166 113 17 1895 17168
subst 3766 17 113 17169 4019
= 17163 1
+ 11974 12108
+ 11184 17172
+ 64 17173
* 590 113
* 11144 2171
= 1 17176
= 17176 1
+ 5 262
* 17179 3554
+ 17 627
* 17181 3674
= 17182 1
+ 64 11974
+ 11184 12108
+ 17184 17185
+ 11998 11999
* 127 627
+ 11203 17188
+ 17187 17189
= 17190 1
+ 11974 17185
+ 64 17192
+ 11999 17189
+ 11998 17194
= 17195 12017
+ 11999 11230
+ 11203 13338
= 17197 17198
spec 14364 11184 14365
spec 17199 12108 17200
refl 17193
law 17202
subst 17196 17192 17173 17201 17203
+ 17187 1
+ 11998 13338
= 17205 17206
spec 12128 11974 12129
spec 17207 17185 17208
subst 17191 17193 17174 17204 17209
* 5 3554
* 262 3554
+ 17211 17212
* 17 3674
* 627 3674
+ 17214 17215
= 17216 1
+ 17184 17212
+ 17187 17215
= 17219 17205
= 17215 1
+ 11516 17137
+ 11818 17143
= 17223 1
+ 11184 17137
+ 11203 17143
= 17226 11230
spec 11825 112 11826
refl 17225
law 17229
subst 17227 17137 12108 17228 17230
+ 1 17143
= 17223 17232
refl 17222
law 17234
subst 17233 11516 11184 11827 17235
subst 17224 17225 17185 17231 17236
* 627 8
+ 11818 11824
= 17238 17239
* 634 8
* 634 5
+ 17242 14508
= 17241 17243
all 17244
spec 74 262 1895
spec 17245 1 17246
spec 17240 112 17247
subst 17221 17222 17185 17237 17248
refl 17218
law 17250
subst 17220 17212 17185 17249 17251
+ 1 17215
= 17216 17253
= 17214 1
+ 59 11974
+ 69 11999
= 17257 14201
refl 17256
law 17259
subst 17258 59 64 13394 17260
spec 11370 1 11371
spec 72 112 17262
subst 17255 17256 17184 17261 17263
refl 17213
law 17265
subst 17254 17211 17184 17264 17266
subst 17217 17218 17186 17252 17267
* 17181 1
+ 70 11824
= 17269 17270
* 135 1
+ 423 59
= 17272 17273
all 17274
spec 80 5 1895
spec 17275 262 17276
spec 17271 3554 17277
subst 17183 17213 17186 17268 17278
subst 17183 17186 17174 17210 17279
* 17179 113
* 17181 2171
= 17282 17269
refl 17281
law 17284
subst 17283 113 3554 4187 17285
* 1 2171
= 17176 17287
spec 11463 5 11464
refl 17175
law 17290
subst 17288 590 17179 17289 17291
subst 17178 17281 17180 17286 17292
subst 17178 17180 17174 17280 17293
subst 17177 17175 17174 17294 17291
+ 11184 11974
+ 64 17296
+ 12108 17297
+ 11203 11999
+ 11998 17299
+ 17188 17300
= 17301 1
+ 12108 17296
+ 64 17303
+ 17188 17299
+ 11998 17305
= 17306 12017
= 17305 1
+ 12108 11974
+ 11184 17309
+ 17188 11999
+ 11203 17311
= 17312 11230
+ 17188 1
+ 1 17188
= 17314 17315
spec 15 12108 1895
spec 17316 11974 17317
refl 17310
law 17319
subst 17313 17309 17172 17318 17320
+ 17188 11230
+ 11203 17314
= 17322 17323
* 262 634
+ 17325 8
+ 17325 1
+ 5 17327
= 17326 17328
all 17329
spec 34 12108 1895
spec 17330 11184 17331
spec 17324 11974 17332
subst 17308 17310 17173 17321 17333
refl 17304
law 17335
subst 17307 17303 17173 17334 17336
+ 17188 12017
+ 11998 17314
= 17338 17339
spec 17330 64 17331
spec 17340 17296 17341
subst 17302 17304 17174 17337 17342
* 590 1
+ 11974 17344
+ 12108 17345
+ 17188 17162
= 17347 17314
= 17162 1
+ 64 11184
+ 11974 17350
+ 11998 11203
+ 11999 17352
= 17353 1
+ 11974 11184
+ 64 17355
+ 11999 11203
+ 11998 17357
= 17358 12017
spec 14202 11184 14203
refl 17356
law 17361
subst 17359 17355 17296 17360 17362
+ 11999 12017
= 17364 17206
spec 14364 64 14365
spec 17365 11184 17366
subst 17354 17356 17297 17363 17367
= 17162 13338
= 17161 1
* 17179 1
* 17181 5
= 17372 1
+ 59 11516
+ 69 11818
= 17375 1
+ 64 11516
+ 11998 11818
= 17378 12017
refl 17377
law 17380
subst 17379 11516 11184 11827 17381
= 17375 11831
refl 17374
law 17384
subst 17383 59 64 13394 17385
subst 17376 17377 17350 17382 17386
spec 17271 1 17277
subst 17373 17374 17350 17387 17388
= 17161 64
refl 17344
law 17391
subst 17390 590 17179 17289 17392
subst 17370 17371 17350 17389 17393
refl 17345
law 17395
subst 17369 17344 17350 17394 17396
subst 17349 17351 17297 17368 17397
refl 17346
law 17399
subst 17348 17345 17297 17398 17400
+ 1 17162
= 17163 17402
+ 17137 17345
refl 17404
law 17405
subst 17403 17137 12108 17228 17406
subst 17171 17346 17298 17401 17407
subst 17171 17298 17174 17343 17408
subst 17171 17174 17175 17295 17409
subst 17165 113 17 17170 17410
subst 17155 590 127 17160 17411
mp 17151 17152 17412
intro 17413
mp 17148 1895 17414
intro 17415
gen 17416
mp 116 1895 17417
intro 17418
dne 17419
mp 17142 1895 17420
intro 17421
gen 17422
mp 131 1895 17423
intro 17424
dne 17425
intro 17426
intro 17427
gen 17428
gen 17429
gen 17430
gen 17431
mp 158 17136 17432
intro 17433
+ 3463 1
= 17435 133
imp 17436 89
all 17437
imp 17438 89
+ 1520 1
= 17440 3463
imp 17441 89
all 17442
imp 17443 89
+ 3463 8
= 17445 133
spec 17442 8 1895
+ 1520 18
= 17448 3554
+ 11144 1
= 17448 17450
= 17448 1
+ 5 3468
+ 1 17453
+ 590 113
+ 11144 2171
= 1 17456
= 17456 1
+ 17179 3554
+ 17181 3674
= 17460 1
+ 1 3468
+ 5 17462
spec 32 3468 11617
+ 262 3554
+ 5 17465
+ 627 3674
+ 17 17467
= 17468 25
= 17467 1
+ 1 3463
+ 5 1520
= 17472 8
spec 11463 112 11464
refl 17471
law 17475
subst 17473 3463 3468 17474 17476
+ 634 8
+ 5 8822
= 17478 17479
all 17480
spec 34 262 1895
spec 17481 1 17482
spec 3545 112 17483
subst 17470 17471 17462 17477 17484
refl 17466
law 17486
subst 17469 17465 17462 17485 17487
+ 17181 1
+ 17 3202
= 17489 17490
spec 11260 262 11261
spec 17491 3554 17492
subst 17461 17466 17463 17488 17493
subst 17461 17463 17454 17464 17494
+ 17179 113
+ 17181 2171
= 17497 17489
refl 17496
law 17499
subst 17498 113 3554 4187 17500
+ 1 2171
= 17456 17502
refl 17455
law 17504
subst 17503 590 17179 17289 17505
subst 17458 17496 17459 17501 17506
subst 17458 17459 17454 17495 17507
subst 17457 17455 17454 17508 17505
+ 3468 13
+ 127 627
+ 17511 8072
= 17512 1
+ 1 17179
+ 112 17514
+ 5 17181
+ 127 17516
= 17517 1
+ 112 17179
+ 1 17519
+ 127 17181
+ 5 17521
= 17522 8
+ 127 25
= 17524 17089
spec 1932 5 1933
spec 17525 262 17526
refl 17520
law 17528
subst 17523 17519 17453 17527 17529
spec 3477 17179 11761
subst 17518 17520 17454 17530 17531
+ 262 13
+ 112 17533
+ 627 8072
+ 127 17535
= 17536 128
= 17535 1
+ 1 590
+ 5 11144
= 17540 8
refl 17539
law 17542
subst 17541 590 17179 17289 17543
spec 3545 5 17483
subst 17538 17539 17514 17544 17545
refl 17534
law 17547
subst 17537 17533 17514 17546 17548
+ 17511 1
+ 127 3202
= 17550 17551
+ 590 1
= 17553 1928
all 17554
spec 23 112 1895
spec 17555 262 17556
spec 17552 13 17557
subst 17513 17534 17515 17549 17558
subst 17513 17515 17454 17532 17559
+ 3468 8
+ 17511 18
= 17562 17550
refl 17561
law 17564
subst 17563 8 13 11559 17565
+ 1 18
= 17448 17567
refl 17445
law 17569
subst 17568 3463 3468 17474 17570
subst 17452 17561 17510 17566 17571
subst 17452 17510 17454 17560 17572
subst 17452 17454 17455 17509 17573
subst 17451 113 17 17170 17574
subst 17449 590 127 17160 17575
mp 17446 17447 17576
intro 17577
mp 17444 1895 17578
intro 17579
gen 17580
mp 116 1895 17581
intro 17582
dne 17583
mp 17439 1895 17584
intro 17585
gen 17586
mp 131 1895 17587
intro 17588
dne 17589
intro 17590
intro 17591
gen 17592
gen 17593
gen 17594
gen 17595
mp 145 17434 17596
intro 17597
= 3475 17
spec 15739 8 1895
+ 262 18
= 17601 1
= 17601 13
= 1 8753
subst 17604 2171 112 1895 8883
subst 4891 112 2171 17605 5129
+ 1 3674
+ 8753 5
= 1 17608
= 17608 1
+ 3684 5
= 17611 1
+ 5 1918
spec 32 127 11617
+ 17 590
= 17615 25
spec 3487 1 3488
refl 3476
law 17618
subst 17616 128 1918 17617 17619
+ 17 1929
= 3689 17621
spec 11260 127 11261
spec 17622 1 17623
subst 17612 3476 17613 17620 17624
subst 17612 17613 17607 17614 17625
= 17608 13
spec 3487 5 3488
refl 3496
law 17629
subst 17627 2171 3674 17628 17630
subst 17610 3675 17607 17626 17631
subst 17609 3496 17607 17632 17630
+ 127 13
+ 262 8072
= 17635 1
+ 5 8753
= 17637 8
refl 17502
law 17639
subst 17638 2171 3674 17628 17640
spec 3546 1 3547
spec 1931 5 17642
subst 17636 17502 17607 17641 17643
= 17601 1929
refl 3475
law 17646
subst 17645 8 13 11559 17647
subst 17602 17634 17607 17644 17648
subst 17602 17607 3496 17633 17649
subst 17603 2171 112 17606 17650
subst 17602 113 17 17170 17651
mp 17599 17600 17652
intro 17653
mp 15741 1895 17654
intro 17655
gen 17656
mp 116 1895 17657
intro 17658
dne 17659
mp 3195 1895 17660
intro 17661
gen 17662
mp 116 1895 17663
intro 17664
dne 17665
intro 17666
intro 17667
gen 17668
gen 17669
gen 17670
mp 126 17598 17671
intro 17672
= 13917 1
spec 106 0 1895
= 3139 1
subst 17676 5 1 1895 13921
mp 17674 17675 17677
intro 17678
intro 17679
gen 17680
gen 17681
mp 111 17673 17682
intro 17683
= 13942 193
spec 100 51 1895
= 1 6
subst 17687 193 216 13961 16903
subst 13946 216 193 17688 13944
mp 17685 17686 17689
intro 17690
gen 17691
mp 103 17684 17692
intro 17693
spec 95 1 1895
spec 3 1 1895
mp 3 17695 17696
intro 17697
gen 17698
mp 98 17694 17699
intro 17700
= 13947 1
spec 90 0 1895
mp 17702 17703 13951
intro 17704
gen 17705
mp 93 17701 17706
intro 17707
* 69 193
* 5 193
* 17 17710
= 17709 17711
imp 84 17712
all 17713
* 59 0
* 1 0
* 5 17716
= 17715 17717
ind 84
* 69 0
= 17720 1
* 5 0
* 17 0
= 17723 70
= 1 17722
mul0 1
law 17726
refl 17716
law 17728
subst 17725 17716 0 17727 17729
refl 17722
law 17731
subst 17724 0 17716 17730 17732
= 1 17723
mul0 5
law 17735
subst 17734 17722 0 17736 17732
subst 15454 17722 17717 17733 17737
mul0 59
law 17739
subst 17721 0 17717 17738 17740
mp 17718 17719 17741
* 479 6
= 17743 1
+ 82 69
* 479 5
+ 17746 479
= 17747 1
+ 83 69
+ 14615 479
= 17750 1
+ 59 5
* 17 17752
+ 69 17
* 112 17754
= 17755 423
* 17 6
= 1 17757
mulS 5 1
law 17759
refl 17710
law 17761
subst 17758 17710 17752 17760 17762
refl 17753
law 17764
subst 17756 17752 17710 17763 17765
= 1 17755
+ 69 1
* 112 17768
+ 14615 423
= 17769 17770
spec 12195 59 12196
spec 17771 5 17772
subst 17767 17753 17749 17773 17765
subst 17751 17753 17711 17766 17774
= 17747 13699
refl 17745
law 17777
subst 17776 82 83 1895 17778
subst 17748 17749 17711 17775 17779
mulS 69 1
law 17781
subst 17744 17745 17711 17780 17782
intro 17783
gen 17784
mp 17714 17742 17785
gen 17786
gen 17787
mp 87 17708 17788
intro 17789
* 4884 5
= 17791 1
* 1 18
* 5 4884
= 17794 1
+ 13306 64
+ 11974 11998
= 17797 1
+ 70 64
+ 148 11998
+ 148 1
= 17800 17801
spec 66 1 1895
spec 65 5 17803
refl 17799
law 17805
subst 17802 64 59 17804 17806
+ 1 11998
= 17797 17808
spec 65 17 17803
refl 17796
law 17811
subst 17809 13306 70 17810 17812
subst 17798 17799 77 17807 17813
* 5 113
+ 11974 59
= 17815 17816
spec 73 17 11407
spec 17817 5 17818
subst 17795 17796 77 17814 17819
* 4884 1
* 1 4884
= 17821 17822
spec 66 18 1895
spec 17823 1 17824
subst 17792 17793 77 17820 17825
gen 17826
gen 17827
gen 17828
mp 81 17790 17829
intro 17830
* 17 16927
* 17 193
+ 69 17833
= 17832 17834
imp 72 17835
all 17836
* 5 13947
+ 59 17722
= 17838 17839
ind 72
* 17 13917
= 17842 1
= 69 1
+ 59 0
+ 69 0
= 17846 17768
refl 17845
law 17848
subst 17847 0 17722 17737 17849
= 1 17846
add0 59
law 17852
subst 17851 17845 59 17853 17849
subst 17844 17845 17839 17850 17854
= 17842 70
refl 17838
law 17857
subst 17856 13947 1 13951 17858
subst 17843 59 17839 17855 17859
mp 17840 17841 17860
* 112 16941
= 17862 1
* 17 9
* 112 287
= 17865 1
+ 68 17
* 112 18
+ 17868 112
= 17869 1
+ 71 17
+ 479 148
+ 17872 112
= 17873 1
+ 70 17
+ 69 17875
+ 148 112
+ 479 17877
+ 479 1
= 17878 17879
* 112 6
= 1 17881
mulS 17 1
law 17883
refl 17833
law 17885
subst 17882 17833 17875 17884 17886
refl 17876
law 17888
subst 17880 17875 17833 17887 17889
+ 17872 1
+ 479 17801
= 17891 17892
+ 11969 5
+ 17894 1
+ 11969 8
= 17895 17896
all 17897
spec 23 69 1895
spec 17898 70 17899
spec 17893 17 17900
subst 17874 17876 17834 17890 17901
= 17869 3554
refl 17867
law 17904
subst 17903 68 71 1895 17905
subst 17870 17871 17834 17902 17906
mulS 17 8
law 17908
subst 17866 17867 17834 17907 17909
= 17862 423
addS 5 1
law 17912
refl 17832
law 17914
subst 17911 16927 9 17913 17915
subst 17863 17864 17834 17910 17916
intro 17917
gen 17918
mp 17837 17861 17919
gen 17920
gen 17921
mp 75 17831 17922
intro 17923
= 17710 15949
imp 65 17925
all 17926
= 17716 48
ind 65
= 17722 1
* 0 5
= 1 17931
spec 49 1 1895
refl 48
law 17934
subst 17932 48 0 17933 17935
subst 17930 0 48 17936 17727
mp 17928 17929 17937
= 17757 1
= 17754 1
+ 64 5
* 6 17
= 1 17942
spec 62 1 1895
spec 61 5 17944
refl 15949
law 17946
subst 17943 15949 17941 17945 17947
= 17754 42
refl 17752
law 17950
subst 17949 59 64 1895 17951
subst 17940 17941 15949 17948 17952
subst 17939 17752 15949 17953 17760
intro 17954
gen 17955
mp 17927 17938 17956
gen 17957
mp 67 17924 17958
intro 17959
* 6 193
+ 17710 193
= 17961 17962
imp 61 17963
all 17964
+ 17716 0
= 16071 17966
ind 61
= 16075 1
+ 17722 0
= 1 17970
add0 17716
law 17972
refl 17966
law 17974
subst 17971 17966 17716 17973 17975
subst 15454 17716 17966 17976 17730
subst 17969 0 17966 17977 16079
mp 17967 17968 17978
* 168 6
= 17980 1
+ 14166 168
= 17982 1
+ 60 6
+ 69 5
+ 17985 168
= 17986 1
+ 60 5
s 17988
+ 17985 17
s 17990
= 17991 1
+ 17752 1
s 17993
+ 17754 5
s 17995
= 17996 1
+ 17752 193
+ 17754 6
= 17999 16929
refl 17998
law 18001
subst 18000 17752 17710 17763 18002
= 1 17999
addS 17752 1
law 18005
subst 18004 17998 17994 18006 18002
subst 17997 17998 17962 18003 18007
= 17991 193
+ 17985 1
+ 17768 5
= 18010 18011
+ 573 1
+ 17879 5
= 18013 18014
all 18015
spec 29 59 1895
spec 18016 1 18017
spec 18012 5 18018
refl 17989
law 18020
subst 18009 17988 17993 18019 18021
subst 17992 17994 17962 18008 18022
addS 60 5
law 18024
subst 17987 17989 17962 18023 18025
= 17982 16933
subst 18027 58 60 1895 16197
subst 17983 17984 17962 18026 18028
mulS 6 1
law 18030
subst 17981 16195 17962 18029 18031
intro 18032
gen 18033
mp 17965 17979 18034
gen 18035
mp 63 17960 18036
intro 18037
* 51 193
= 18039 193
imp 56 18040
all 18041
* 51 0
= 18043 0
ind 56
mul0 51
law 18046
mp 18044 18045 18047
* 51 6
= 18049 1
+ 55 51
+ 217 51
= 18052 1
+ 55 0
s 18054
+ 217 0
s 18056
= 18057 1
s 55
= 218 193
refl 18059
law 18061
subst 18060 55 1 1895 18062
= 18057 193
add0 55
law 18065
refl 18055
law 18067
subst 18064 18054 55 18066 18068
subst 18058 18059 193 18063 18069
addS 55 0
law 18071
subst 18053 18055 193 18070 18072
mulS 51 1
law 18074
subst 18050 18051 193 18073 18075
intro 18076
gen 18077
mp 18042 18048 18078
mp 57 18038 18079
intro 18080
= 11353 1
+ 17716 1
+ 17722 5
= 18084 1
= 18084 13
refl 18083
law 18087
subst 18086 17716 0 17727 18088
subst 18085 2 1 17696 18089
mulS 1 0
law 18091
subst 18082 18083 1 18090 18092
gen 18093
mp 54 18081 18094
intro 18095
* 0 193
= 18097 0
imp 49 18098
all 18099
* 0 0
= 18101 0
ind 49
mul0 0
law 18104
mp 18102 18103 18105
* 0 6
= 18107 1
+ 48 0
+ 17931 0
= 18110 1
add0 48
law 18112
subst 18111 48 0 1895 18113
mulS 0 1
law 18115
subst 18108 18109 0 18114 18116
intro 18117
gen 18118
mp 18100 18106 18119
mp 50 18096 18120
intro 18121
= 113 25
imp 18123 4761
= 128 8
= 127 5
imp 18125 18126
all 18127
spec 40 17 1895
spec 18128 5 18129
spec 18124 1 18130
= 135 1
= 16987 1
spec 14 5 13943
subst 18133 13 8 18134 1895
subst 18132 42 8 18135 17023
mp 36 18131 18136
intro 18137
gen 18138
gen 18139
gen 18140
mp 47 18122 18141
intro 18142
+ 17 193
= 18144 16927
imp 18145 37
imp 38 18146
all 18147
= 13917 13947
imp 18149 104
ind 38
subst 17676 13947 1 13951 1895
subst 3045 13917 1 18152 16946
intro 18153
mp 18150 18151 18154
= 16983 9
inj 25 8
law 18157
+ 112 6
= 18159 1
subst 18160 16927 9 17913 1895
= 1 18159
addS 17 1
law 18163
refl 18144
law 18165
subst 18162 18144 16983 18164 18166
subst 16985 18144 9 18161 18167
mp 18156 18158 18168
mp 36 1895 18169
intro 18170
intro 18171
gen 18172
mp 18148 18155 18173
gen 18174
gen 18175
mp 41 18143 18176
intro 18177
+ 112 18
= 18179 1
+ 4884 5
= 18181 1
+ 8072 1
+ 17 112
+ 18184 1
= 18185 12044
spec 11260 17 11261
spec 18186 1 18187
= 18181 13
spec 3555 5 3556
refl 19
law 18191
subst 18189 18 8072 18190 18192
subst 18182 18183 31 18188 18193
= 1 18181
+ 4884 1
= 18196 12043
spec 3498 5 3499
spec 18197 1 18198
subst 18195 19 20 18199 18192
subst 18180 19 31 18194 18200
gen 18201
gen 18202
gen 18203
mp 35 18178 18204
intro 18205
+ 17 13
+ 135 17
= 1 18208
spec 3498 1 3499
spec 11259 5 18210
refl 26
law 18212
subst 18209 26 18207 18211 18213
= 18179 113
refl 20
law 18216
subst 18215 8 13 11559 18217
subst 18180 18207 26 18214 18218
subst 18182 20 26 18219 18199
gen 18220
gen 18221
gen 18222
mp 30 18206 18223
intro 18224
+ 18 193
+ 17 16927
= 18226 18227
imp 21 18228
all 18229
+ 8 0
+ 5 13947
= 18231 18232
ind 21
+ 18 0
= 18235 1
= 18 25
= 1 13917
refl 13947
law 18239
subst 18238 13947 1 13951 18240
subst 18237 1 13947 18241 5201
add0 8
law 18243
subst 18236 8 18232 18242 18244
mp 18233 18234 18245
+ 4884 6
= 18247 1
s 19
s 18181
= 18250 1
s 20
s 18179
= 18253 1
+ 17 9
+ 112 287
= 18256 113
= 1 16941
subst 18258 16927 9 17913 16957
refl 18255
law 18260
subst 18257 9 16927 18259 18261
= 1 18256
addS 17 8
law 18264
subst 18263 18255 18252 18265 18261
subst 18254 18255 18227 18262 18266
= 18250 193
refl 18249
law 18269
subst 18268 19 20 1895 18270
subst 18251 18252 18227 18267 18271
addS 18 1
law 18273
subst 18248 18249 18227 18272 18274
intro 18275
gen 18276
mp 18230 18246 18277
gen 18278
gen 18279
mp 24 18225 18280
intro 18281
= 16927 13889
imp 14 18283
all 18284
= 13947 2
ind 14
+ 0 5
= 1 18288
refl 2
law 18290
subst 18289 2 1 17696 18291
subst 17674 1 2 18292 13951
mp 18286 18287 18293
= 287 1
s 13
= 1 13892
spec 11 1 1895
spec 10 5 18298
subst 18297 13889 18296 18299 13963
= 287 193
refl 9
law 18302
subst 18301 8 13 1895 18303
subst 18295 18296 13889 18300 18304
subst 16942 9 13889 18305 17913
intro 18306
gen 18307
mp 18285 18294 18308
gen 18309
mp 16 18282 18310
intro 18311
+ 6 193
s 16927
= 18313 18314
imp 10 18315
all 18316
+ 193 0
= 18318 13948
ind 10
+ 6 0
= 18321 1
subst 16878 1 13947 18241 16903
add0 193
law 18324
subst 18322 193 13948 18323 18325
mp 18319 18320 18326
+ 168 6
= 18328 1
s 7
s 13895
= 18331 1
s 9
s 287
= 18334 193
refl 18333
law 18336
subst 18335 9 16927 18259 18337
= 18331 193
refl 18330
law 18340
subst 18339 7 9 1895 18341
subst 18332 18333 18314 18338 18342
addS 6 1
law 18344
subst 18329 18330 18314 18343 18345
intro 18346
gen 18347
mp 18317 18327 18348
gen 18349
mp 12 18312 18350
intro 18351
+ 0 193
= 18353 193
imp 3 18354
all 18355
+ 0 0
= 18357 0
ind 3
add0 0
law 18360
mp 18358 18359 18361
+ 0 6
= 18363 1
s 2
s 18288
= 18366 193
refl 18365
law 18368
subst 18367 2 1 1895 18369
addS 0 1
law 18371
subst 18364 18365 193 18370 18372
intro 18373
gen 18374
mp 18356 18362 18375
mp 4 18352 18376"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 2
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 5
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 4
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 8 result1
    (link Peanis.Theory.pa target part1.rest 2 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 5 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 5 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 6 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 4 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = (n0 + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (n0 + (Nat.succ (Nat.succ 0)))) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n0 + (Nat.succ (Nat.succ 0)))) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = (n1 + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n1 + (Nat.succ (Nat.succ 0)))) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n1 + (Nat.succ (Nat.succ 0)))) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = (n0 + (Nat.succ (Nat.succ 0))))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (n0 + (Nat.succ (Nat.succ 0)))) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n0 + (Nat.succ (Nat.succ 0)))) * n5))) + n2))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = (n1 + (Nat.succ (Nat.succ 0))))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n1 + (Nat.succ (Nat.succ 0)))) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n1 + (Nat.succ (Nat.succ 0)))) * n5))) + n3))))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3))))))))) :=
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
