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
s 5
+ 11 3
v n3
= 12 13
imp 14 7
all 15
imp 16 7
+ 1 3
v n1
* 1 19
s 20
= 18 21
imp 22 7
all 23
imp 24 7
v n2
* 3 21
+ 27 0
= 26 28
imp 29 7
all 30
imp 31 7
imp 32 7
imp 25 33
imp 34 7
* 2 19
s 36
= 4 37
imp 38 7
all 39
imp 40 7
* 3 37
+ 42 1
= 26 43
imp 44 7
all 45
imp 46 7
imp 47 7
imp 41 48
imp 49 7
s 13
s 51
+ 52 3
v n9
= 53 54
imp 55 7
all 56
imp 57 7
s 26
+ 59 3
* 51 5
s 61
= 60 62
imp 63 7
all 64
imp 65 7
v n5
* 3 62
+ 68 26
= 67 69
imp 70 7
all 71
imp 72 7
imp 73 7
imp 66 74
imp 75 7
s 19
+ 77 3
* 52 5
s 79
= 78 80
imp 81 7
all 82
imp 83 7
* 3 80
+ 85 19
= 67 86
imp 87 7
all 88
imp 89 7
imp 90 7
imp 84 91
imp 92 7
+ 26 19
s 94
+ 95 3
s 52
* 97 5
s 98
= 96 99
imp 100 7
all 101
imp 102 7
* 3 99
+ 104 94
= 67 105
imp 106 7
all 107
imp 108 7
imp 109 7
imp 103 110
imp 111 7
imp 93 112
imp 76 113
imp 58 114
all 115
all 116
all 117
v n6
s 119
* 120 19
s 121
= 12 122
imp 123 7
all 124
imp 125 7
* 3 122
+ 127 5
= 26 128
imp 129 7
all 130
imp 131 7
imp 132 7
imp 126 133
imp 134 7
imp 135 7
imp 118 136
imp 137 7
imp 138 7
imp 50 139
imp 140 7
imp 141 7
imp 35 142
imp 143 7
imp 144 7
all 145
imp 146 7
imp 147 7
all 148
imp 149 7
v n8
= 53 151
imp 152 7
all 153
imp 154 7
imp 155 114
all 156
all 157
all 158
+ 51 3
s 67
* 161 19
s 162
= 160 163
imp 164 7
all 165
imp 166 7
* 3 163
+ 168 13
= 26 169
imp 170 7
all 171
imp 172 7
imp 173 7
imp 167 174
imp 175 7
imp 176 7
imp 159 177
imp 178 7
imp 179 7
imp 50 180
imp 181 7
imp 182 7
imp 35 183
imp 184 7
imp 185 7
all 186
imp 187 7
imp 188 7
all 189
imp 190 7
= 60 19
imp 192 7
all 193
imp 194 7
imp 191 195
imp 150 196
imp 17 197
imp 10 198
all 199
all 200
all 201
all 202"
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
v n10
s 1565
= 251 1566
imp 1567 89
all 1568
imp 1569 89
imp 1570 306
all 1571
all 1572
all 1573
* 1111 5
s 1575
= 780 1576
imp 1577 89
all 1578
imp 1579 89
* 1 1576
+ 1581 112
= 17 1582
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
imp 1580 1587
imp 1588 89
imp 1589 89
imp 1574 1590
imp 1591 89
imp 1592 89
imp 248 1593
imp 1594 89
imp 1595 89
imp 231 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
all 1605
hyp
spec 1034 249 1607
= 780 17
imp 1609 89
all 1610
imp 1611 89
= 780 5
imp 1613 89
all 1614
imp 1615 89
= 677 17
imp 1617 89
all 1618
imp 1619 89
= 677 5
imp 1621 89
all 1622
imp 1623 89
imp 108 1624
imp 1620 1625
= 1386 17
imp 1627 89
all 1628
imp 1629 89
= 1386 5
imp 1631 89
all 1632
imp 1633 89
imp 108 1634
imp 1630 1635
all 1636
spec 125 168 1607
spec 1637 1 1638
spec 1626 5 1639
= 251 1565
imp 1641 89
all 1642
imp 1643 89
imp 1644 306
all 1645
all 1646
all 1647
* 873 5
s 1649
= 1386 1650
imp 1651 89
all 1652
imp 1653 89
* 1 1650
+ 1655 262
= 17 1656
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
imp 1654 1661
imp 1662 89
imp 1663 89
imp 1648 1664
imp 1665 89
imp 1666 89
imp 248 1667
imp 1668 89
imp 1669 89
imp 231 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
= 233 262
imp 1679 89
all 1680
imp 1681 89
= 233 627
imp 1683 89
all 1684
imp 1685 89
v n11
= 251 1687
imp 1688 89
all 1689
imp 1690 89
imp 1691 306
all 1692
all 1693
all 1694
+ 1159 1
* 951 5
s 1697
= 1696 1698
imp 1699 89
all 1700
imp 1701 89
* 1 1698
+ 1703 627
= 17 1704
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
imp 1702 1709
imp 1710 89
imp 1711 89
imp 1695 1712
imp 1713 89
imp 1714 89
imp 248 1715
imp 1716 89
imp 1717 89
imp 231 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
s 1687
= 251 1727
imp 1728 89
all 1729
imp 1730 89
imp 1731 306
all 1732
all 1733
all 1734
* 952 5
s 1736
= 780 1737
imp 1738 89
all 1739
imp 1740 89
* 1 1737
+ 1742 112
= 17 1743
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
imp 1741 1748
imp 1749 89
imp 1750 89
imp 1735 1751
imp 1752 89
imp 1753 89
imp 248 1754
imp 1755 89
imp 1756 89
imp 231 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 1765 1624
imp 1726 1766
imp 1686 1767
= 233 634
imp 1769 89
all 1770
imp 1771 89
v n12
= 251 1773
imp 1774 89
all 1775
imp 1776 89
imp 1777 306
all 1778
all 1779
all 1780
* 1190 5
s 1782
= 677 1783
imp 1784 89
all 1785
imp 1786 89
* 1 1783
+ 1788 127
= 17 1789
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
imp 1787 1794
imp 1795 89
imp 1796 89
imp 1781 1797
imp 1798 89
imp 1799 89
imp 248 1800
imp 1801 89
imp 1802 89
imp 231 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
s 1773
= 251 1812
imp 1813 89
all 1814
imp 1815 89
imp 1816 306
all 1817
all 1818
all 1819
* 1441 5
s 1821
= 780 1822
imp 1823 89
all 1824
imp 1825 89
* 1 1822
+ 1827 112
= 17 1828
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
imp 1826 1833
imp 1834 89
imp 1835 89
imp 1820 1836
imp 1837 89
imp 1838 89
imp 248 1839
imp 1840 89
imp 1841 89
imp 231 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 1850 186
imp 1811 1851
imp 1772 1852
all 1853
spec 1509 127 1607
spec 1854 17 1855
spec 1768 1 1856
mp 1682 1857 1607
mp 1678 1858 1607
mp 1604 1859 1607
mp 1616 1640 1860
= 1386 127
imp 1862 89
all 1863
imp 1864 89
= 1696 262
imp 1866 89
all 1867
imp 1868 89
= 677 1737
imp 1870 89
all 1871
imp 1872 89
+ 1742 127
= 17 1874
imp 1875 89
all 1876
imp 1877 89
imp 1878 89
imp 1873 1879
imp 1880 89
imp 1881 89
imp 1735 1882
imp 1883 89
imp 1884 89
imp 248 1885
imp 1886 89
imp 1887 89
imp 231 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
= 780 1650
imp 1897 89
all 1898
imp 1899 89
+ 1655 112
= 17 1901
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
imp 1900 1906
imp 1907 89
imp 1908 89
imp 1648 1909
imp 1910 89
imp 1911 89
imp 248 1912
imp 1913 89
imp 1914 89
imp 231 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1923 108
imp 1896 1924
imp 1869 1925
+ 873 1
= 1927 627
imp 1928 89
all 1929
imp 1930 89
= 677 1822
imp 1932 89
all 1933
imp 1934 89
+ 1827 127
= 17 1936
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
imp 1935 1941
imp 1942 89
imp 1943 89
imp 1820 1944
imp 1945 89
imp 1946 89
imp 248 1947
imp 1948 89
imp 1949 89
imp 231 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
= 780 1698
imp 1959 89
all 1960
imp 1961 89
+ 1703 112
= 17 1963
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
imp 1962 1968
imp 1969 89
imp 1970 89
imp 1695 1971
imp 1972 89
imp 1973 89
imp 248 1974
imp 1975 89
imp 1976 89
imp 231 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
all 1983
imp 1984 89
imp 1985 108
imp 1958 1986
imp 1931 1987
all 1988
+ 951 1
= 1990 112
imp 1991 89
all 1992
imp 1993 89
v n13
s 1995
= 251 1996
imp 1997 89
all 1998
imp 1999 89
imp 2000 306
all 2001
all 2002
all 2003
s 1566
* 2005 5
s 2006
= 677 2007
imp 2008 89
all 2009
imp 2010 89
* 1 2007
+ 2012 127
= 17 2013
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
imp 2011 2018
imp 2019 89
imp 2020 89
imp 2004 2021
imp 2022 89
imp 2023 89
imp 248 2024
imp 2025 89
imp 2026 89
imp 231 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 2032 89
all 2033
imp 2034 89
imp 2035 1558
imp 1994 2036
all 2037
all 2038
spec 1563 676 1607
spec 2039 112 2040
spec 1989 1 2041
spec 1926 5 2042
mp 1865 2043 1607
mp 1604 2044 1607
mp 1189 2045 1607
mp 204 1861 2046
mp 1612 1607 2047
intro 2048
gen 2049
mp 1606 1608 2050
intro 2051
dne 2052
intro 2053
intro 2054
intro 2055
intro 2056
gen 2057
gen 2058
gen 2059
gen 2060
intro 2061
+ 1565 627
= 251 2063
imp 2064 89
all 2065
imp 2066 89
imp 2067 306
all 2068
all 2069
all 2070
+ 634 112
s 2072
* 2073 5
s 2074
= 677 2075
imp 2076 89
all 2077
imp 2078 89
* 1 2075
+ 2080 127
= 17 2081
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
imp 2079 2086
imp 2087 89
imp 2088 89
imp 2071 2089
imp 2090 89
imp 2091 89
imp 248 2092
imp 2093 89
imp 2094 89
imp 231 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
+ 1687 634
= 251 2104
imp 2105 89
all 2106
imp 2107 89
imp 2108 306
all 2109
all 2110
all 2111
+ 805 127
s 2113
* 2114 5
s 2115
= 780 2116
imp 2117 89
all 2118
imp 2119 89
* 1 2116
+ 2121 112
= 17 2122
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
imp 2120 2127
imp 2128 89
imp 2129 89
imp 2112 2130
imp 2131 89
imp 2132 89
imp 248 2133
imp 2134 89
imp 2135 89
imp 231 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 2144 750
+ 1773 634
= 251 2146
imp 2147 89
all 2148
imp 2149 89
imp 2150 306
all 2151
all 2152
all 2153
+ 838 127
s 2155
* 2156 5
s 2157
= 780 2158
imp 2159 89
all 2160
imp 2161 89
* 1 2158
+ 2163 112
= 17 2164
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
imp 2162 2169
imp 2170 89
imp 2171 89
imp 2154 2172
imp 2173 89
imp 2174 89
imp 248 2175
imp 2176 89
imp 2177 89
imp 231 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
+ 262 1
= 2187 5
imp 2188 89
all 2189
imp 2190 89
imp 2186 2191
all 2192
+ 1995 634
= 251 2194
imp 2195 89
all 2196
imp 2197 89
imp 2198 306
all 2199
all 2200
all 2201
+ 1565 127
s 2203
* 2204 5
s 2205
= 780 2206
imp 2207 89
all 2208
imp 2209 89
* 1 2206
+ 2211 112
= 17 2212
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
imp 2210 2217
imp 2218 89
imp 2219 89
imp 2202 2220
imp 2221 89
imp 2222 89
imp 248 2223
imp 2224 89
imp 2225 89
imp 231 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2234 121
all 2235
all 2236
imp 1985 2237
spec 1556 127 1607
spec 2238 17 2239
mp 1678 2240 1607
spec 2193 1 2241
spec 2145 5 2242
= 251 627
imp 2244 89
all 2245
imp 2246 89
imp 2247 306
all 2248
all 2249
all 2250
* 249 5
s 2252
= 1386 2253
imp 2254 89
all 2255
imp 2256 89
* 1 2253
+ 2258 262
= 17 2259
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
imp 2257 2264
imp 2265 89
imp 2266 89
imp 2251 2267
imp 2268 89
imp 2269 89
imp 248 2270
imp 2271 89
imp 2272 89
imp 231 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
= 1 590
refl 128
law 2283
subst 2282 128 112 1607 2284
subst 2281 112 128 2285 1607
mp 2103 2243 2286
mp 117 1607 2287
intro 2288
gen 2289
mp 131 1607 2290
intro 2291
dne 2292
intro 2293
intro 2294
intro 2295
gen 2296
gen 2297
gen 2298
gen 2299
mp 1564 2062 2300
intro 2301
+ 838 873
= 251 2303
imp 2304 89
all 2305
imp 2306 89
imp 2307 306
all 2308
all 2309
all 2310
+ 627 676
s 2312
* 2313 5
s 2314
= 780 2315
imp 2316 89
all 2317
imp 2318 89
* 1 2315
+ 2320 112
= 17 2321
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
imp 2319 2326
imp 2327 89
imp 2328 89
imp 2311 2329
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
imp 2343 121
all 2344
imp 1553 2345
all 2346
+ 805 0
= 251 2348
imp 2349 89
all 2350
imp 2351 89
imp 2352 306
all 2353
all 2354
all 2355
+ 262 0
s 2357
* 2358 5
s 2359
= 780 2360
imp 2361 89
all 2362
imp 2363 89
* 1 2360
+ 2365 112
= 17 2366
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
imp 2364 2371
imp 2372 89
imp 2373 89
imp 2356 2374
imp 2375 89
imp 2376 89
imp 248 2377
imp 2378 89
imp 2379 89
imp 231 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2388 108
all 2389
ind 1553
= 17 1
imp 2392 121
spec 110 5 1607
spec 2393 1 2394
= 780 1161
imp 2396 89
all 2397
imp 2398 89
+ 1166 112
= 17 2400
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
imp 2399 2405
imp 2406 89
imp 2407 89
imp 1158 2408
imp 2409 89
imp 2410 89
imp 248 2411
imp 2412 89
imp 2413 89
imp 231 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2422 2392
imp 1413 2423
= 677 1650
imp 2425 89
all 2426
imp 2427 89
+ 1655 127
= 17 2429
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
imp 2428 2434
imp 2435 89
imp 2436 89
imp 1648 2437
imp 2438 89
imp 2439 89
imp 248 2440
imp 2441 89
imp 2442 89
imp 231 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 1923 104
imp 2451 2452
all 2453
spec 1276 17 1607
spec 2454 5 2455
spec 2424 1 2456
mp 1272 2457 1607
= 677 2253
imp 2459 89
all 2460
imp 2461 89
+ 2258 127
= 17 2463
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
imp 2462 2468
imp 2469 89
imp 2470 89
imp 2251 2471
imp 2472 89
imp 2473 89
imp 248 2474
imp 2475 89
imp 2476 89
imp 231 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
+ 17 0
add0 17
law 2487
subst 2485 2486 17 2488 1607
mp 950 2458 2489
mp 104 2395 2490
intro 2491
gen 2492
mp 2390 2391 2493
+ 1565 805
= 251 2495
imp 2496 89
all 2497
imp 2498 89
imp 2499 306
all 2500
all 2501
all 2502
+ 634 262
s 2504
* 2505 5
s 2506
= 780 2507
imp 2508 89
all 2509
imp 2510 89
* 1 2507
+ 2512 112
= 17 2513
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
imp 2511 2518
imp 2519 89
imp 2520 89
imp 2503 2521
imp 2522 89
imp 2523 89
imp 248 2524
imp 2525 89
imp 2526 89
imp 231 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
all 2536
spec 1034 135 1607
= 128 17
imp 2539 89
all 2540
imp 2541 89
= 2187 17
imp 2543 89
all 2544
imp 2545 89
imp 108 2191
imp 2546 2547
+ 627 1
= 2549 17
imp 2550 89
all 2551
imp 2552 89
= 2549 5
imp 2554 89
all 2555
imp 2556 89
imp 108 2557
imp 2553 2558
all 2559
spec 125 112 1607
spec 2560 1 2561
spec 2548 5 2562
+ 1687 838
= 251 2564
imp 2565 89
all 2566
imp 2567 89
imp 2568 306
all 2569
all 2570
all 2571
+ 805 627
s 2573
* 2574 5
s 2575
= 780 2576
imp 2577 89
all 2578
imp 2579 89
* 1 2576
+ 2581 112
= 17 2582
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
imp 2580 2587
imp 2588 89
imp 2589 89
imp 2572 2590
imp 2591 89
imp 2592 89
imp 248 2593
imp 2594 89
imp 2595 89
imp 231 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 2604 2191
spec 2605 1 1607
mp 2535 2606 1607
mp 750 2563 2607
s 2495
= 251 2609
imp 2610 89
all 2611
imp 2612 89
imp 2613 306
all 2614
all 2615
all 2616
s 2505
* 2618 5
s 2619
= 677 2620
imp 2621 89
all 2622
imp 2623 89
* 1 2620
+ 2625 127
= 17 2626
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
imp 2624 2631
imp 2632 89
imp 2633 89
imp 2617 2634
imp 2635 89
imp 2636 89
imp 248 2637
imp 2638 89
imp 2639 89
imp 231 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
= 677 2576
imp 2649 89
all 2650
imp 2651 89
+ 2581 127
= 17 2653
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
imp 2652 2658
imp 2659 89
imp 2660 89
imp 2572 2661
imp 2662 89
imp 2663 89
imp 248 2664
imp 2665 89
imp 2666 89
imp 231 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
s 2564
= 251 2676
imp 2677 89
all 2678
imp 2679 89
imp 2680 306
all 2681
all 2682
all 2683
s 2574
* 2685 5
s 2686
= 780 2687
imp 2688 89
all 2689
imp 2690 89
* 1 2687
+ 2692 112
= 17 2693
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
imp 2691 2698
imp 2699 89
imp 2700 89
imp 2684 2701
imp 2702 89
imp 2703 89
imp 248 2704
imp 2705 89
imp 2706 89
imp 231 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 2715 108
imp 2675 2716
+ 1773 1565
= 251 2718
imp 2719 89
all 2720
imp 2721 89
imp 2722 306
all 2723
all 2724
all 2725
s 1511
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
imp 2726 2743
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
s 2718
= 251 2758
imp 2759 89
all 2760
imp 2761 89
imp 2762 306
all 2763
all 2764
all 2765
s 2727
* 2767 5
s 2768
= 780 2769
imp 2770 89
all 2771
imp 2772 89
* 1 2769
+ 2774 112
= 17 2775
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
imp 2773 2780
imp 2781 89
imp 2782 89
imp 2766 2783
imp 2784 89
imp 2785 89
imp 248 2786
imp 2787 89
imp 2788 89
imp 231 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2797 108
imp 2757 2798
all 2799
spec 1492 133 1607
spec 2800 1 2801
spec 2717 5 2802
mp 2535 2803 1607
+ 127 168
+ 262 249
= 2806 1
+ 17 127
+ 51 2808
+ 262 112
s 2810
= 1 2811
= 2811 1
+ 2808 51
+ 112 262
+ 2815 51
= 2816 1
+ 51 127
+ 17 2818
+ 112 216
+ 51 113
= 2820 2821
+ 127 8
+ 5 128
= 2823 2824
all 2825
spec 34 17 1607
spec 2826 51 2827
spec 2822 127 2828
+ 127 51
+ 17 2830
+ 262 51
+ 112 2832
= 2833 113
+ 1 262
= 2187 2835
spec 15 127 1607
spec 2836 51 2837
refl 2831
law 2839
subst 2834 2830 2818 2838 2840
+ 2815 1
+ 112 2187
= 2842 2843
+ 127 5
+ 2845 1
= 2846 2823
all 2847
spec 23 17 1607
spec 2848 127 2849
spec 2844 51 2850
subst 2817 2831 2819 2841 2851
subst 2817 2819 2809 2829 2852
s 2808
= 1 2816
+ 2808 0
s 2856
+ 2815 0
s 2858
= 2859 193
add0 2808
law 2861
refl 2857
law 2863
subst 2860 2856 2808 2862 2864
addS 2808 0
law 2866
subst 2817 2857 2854 2865 2867
refl 2814
law 2869
subst 2855 2814 2854 2868 2870
= 2811 193
spec 2836 17 2837
refl 1040
law 2874
subst 2872 133 2808 2873 2875
subst 2813 2854 2814 2871 2876
subst 2813 2814 2809 2853 2877
subst 2812 1040 2809 2878 2875
+ 51 17
+ 127 2880
+ 51 112
+ 262 2882
= 2883 1
+ 51 133
+ 51 2810
= 2886 216
refl 2885
law 2888
subst 2887 133 2808 2873 2889
+ 262 216
+ 51 2187
= 2891 2892
+ 627 8
+ 5 2549
= 2894 2895
all 2896
spec 34 127 1607
spec 2897 51 2898
spec 2893 17 2899
subst 2884 2885 2809 2890 2900
= 2806 2187
= 249 1
+ 17 51
+ 1 112
= 113 2905
spec 15 17 1607
spec 2906 51 2907
+ 112 51
= 1 2909
= 2909 1
s 2486
+ 112 0
s 2913
= 2914 193
refl 2912
law 2916
subst 2915 2486 17 2488 2917
addS 17 0
law 2919
subst 2911 2912 168 2918 2920
refl 2904
law 2922
subst 2910 2904 168 2921 2923
subst 2903 2904 2880 2908 2924
refl 2805
law 2926
subst 2902 168 2880 2925 2927
subst 2807 2881 2809 2901 2928
subst 2807 2809 1040 2879 2929
subst 2281 2805 1040 2930 1607
mp 2648 2804 2931
mp 204 2608 2932
mp 2542 1607 2933
intro 2934
gen 2935
mp 2537 2538 2936
intro 2937
dne 2938
intro 2939
gen 2940
intro 2941
gen 2942
mp 2347 2494 2943
intro 2944
gen 2945
gen 2946
mp 1557 2302 2947
intro 2948
= 112 193
imp 2950 89
all 2951
spec 468 17 1607
= 216 232
imp 2954 89
all 2955
imp 2956 89
= 233 5
imp 2958 89
all 2959
imp 2960 89
imp 2961 414
imp 2957 2962
imp 108 414
imp 410 2964
all 2965
spec 125 51 1607
spec 2966 232 2967
spec 2963 17 2968
spec 102 51 1607
mp 2957 2969 2970
mp 1504 2971 1607
mp 608 2953 2972
spec 1034 1 1607
+ 0 127
s 2975
+ 2976 1
= 2977 112
imp 2978 89
all 2979
imp 2980 89
= 677 2976
imp 2982 89
all 2983
imp 2984 89
+ 0 262
s 2986
= 1386 2987
imp 2988 89
all 2989
imp 2990 89
+ 2987 1
= 2992 5
imp 2993 89
all 2994
imp 2995 89
imp 2996 1634
imp 2991 2997
= 1696 17
imp 2999 89
all 3000
imp 3001 89
= 1696 5
imp 3003 89
all 3004
imp 3005 89
imp 108 3006
imp 3002 3007
all 3008
+ 0 112
s 3010
spec 125 249 1607
spec 3009 3011 3012
spec 2998 17 3013
= 249 3011
= 676 1
imp 3016 1634
spec 110 249 1607
spec 3017 3011 3018
= 1 2976
= 2976 1
+ 1 127
= 128 3022
spec 15 112 1607
spec 3023 51 3024
= 1 2830
= 2830 1
+ 127 0
s 3028
= 3029 193
add0 112
law 3031
refl 2914
law 3033
subst 3030 2913 112 3032 3034
addS 112 0
law 3036
subst 3027 2914 249 3035 3037
refl 2909
law 3039
subst 3026 2909 249 3038 3040
= 2976 193
spec 3 112 1607
refl 3011
law 3044
subst 3042 3010 112 3043 3045
subst 3021 249 2909 3041 3046
subst 3021 2909 2882 3025 3047
subst 3020 3011 2882 3048 3045
subst 3016 2909 2882 3025 3041
subst 3016 2882 3011 3049 3050
mp 3015 3019 3051
mp 2985 3014 3052
+ 5 127
+ 3054 1
= 3055 112
imp 3056 89
all 3057
imp 3058 89
= 2977 3054
imp 3060 89
all 3061
imp 3062 89
+ 17 262
= 2992 3064
imp 3065 89
all 3066
imp 3067 89
+ 3064 1
= 3069 5
imp 3070 89
all 3071
imp 3072 89
imp 3073 2996
imp 3068 3074
+ 0 627
s 3076
+ 3077 1
= 3078 17
imp 3079 89
all 3080
imp 3081 89
= 3078 5
imp 3083 89
all 3084
imp 3085 89
imp 108 3086
imp 3082 3087
all 3088
spec 125 3011 1607
spec 3089 2905 3090
spec 3075 17 3091
= 128 127
imp 3093 89
all 3094
imp 3095 89
= 2992 18
imp 3097 89
all 3098
imp 3099 89
imp 2191 3100
imp 410 3101
+ 0 17
s 3103
+ 3104 1
= 3105 135
imp 3106 89
all 3107
imp 3108 89
imp 108 3109
imp 608 3110
all 3111
all 3112
spec 1050 0 1607
spec 3113 1 3114
spec 3112 112 3115
spec 3102 112 3116
imp 950 414
imp 608 3118
spec 1499 5 1607
spec 3119 1 3120
= 233 168
imp 3122 89
all 3123
imp 3124 89
= 233 6
imp 3126 89
all 3127
imp 3128 89
imp 3129 414
spec 437 51 1607
spec 3130 5 3131
subst 2961 127 6 1607 1607
mp 3125 3132 3133
mp 410 3121 3134
mp 1031 3135 1607
mp 414 3117 3136
spec 92 112 1607
mp 3096 3137 3138
mp 3063 3092 3139
= 2905 17
= 3054 1
imp 3142 3073
spec 110 2905 1607
spec 3143 17 3144
= 1 112
= 1386 1122
imp 3147 89
all 3148
imp 3149 89
+ 1127 262
= 17 3151
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
imp 3150 3156
imp 3157 89
imp 3158 89
imp 1119 3159
imp 3160 89
imp 3161 89
imp 248 3162
imp 3163 89
imp 3164 89
imp 231 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
= 1696 884
imp 3174 89
all 3175
imp 3176 89
+ 889 627
= 17 3178
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
imp 3177 3183
imp 3184 89
imp 3185 89
imp 881 3186
imp 3187 89
imp 3188 89
imp 248 3189
imp 3190 89
imp 3191 89
imp 231 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
= 1927 1286
imp 3201 89
all 3202
imp 3203 89
+ 1291 634
= 17 3205
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
imp 3204 3210
imp 3211 89
imp 3212 89
imp 1284 3213
imp 3214 89
imp 3215 89
imp 248 3216
imp 3217 89
imp 3218 89
imp 231 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
= 780 967
imp 3228 89
all 3229
imp 3230 89
+ 972 112
= 17 3232
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
imp 3231 3237
imp 3238 89
imp 3239 89
imp 960 3240
imp 3241 89
imp 3242 89
imp 248 3243
imp 3244 89
imp 3245 89
imp 231 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
= 1 3054
imp 3254 3255
imp 3227 3256
imp 1272 3257
= 677 1576
imp 3259 89
all 3260
imp 3261 89
+ 1581 127
= 17 3263
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
imp 3262 3268
imp 3269 89
imp 3270 89
imp 1574 3271
imp 3272 89
imp 3273 89
imp 248 3274
imp 3275 89
imp 3276 89
imp 231 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
= 251 2005
imp 3286 89
all 3287
imp 3288 89
imp 3289 306
all 3290
all 3291
all 3292
s 1111
* 3294 5
s 3295
= 780 3296
imp 3297 89
all 3298
imp 3299 89
* 1 3296
+ 3301 112
= 17 3302
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
imp 3300 3307
imp 3308 89
imp 3309 89
imp 3293 3310
imp 3311 89
imp 3312 89
imp 248 3313
imp 3314 89
imp 3315 89
imp 231 3316
imp 3317 89
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 3324 1481
imp 3285 3325
imp 1678 3326
all 3327
all 3328
spec 1487 5 1607
spec 3329 1 3330
spec 1485 112 3331
spec 3258 17 3332
mp 1031 3333 1607
= 1927 2253
imp 3335 89
all 3336
imp 3337 89
+ 2258 634
= 17 3339
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
imp 3338 3344
imp 3345 89
imp 3346 89
imp 2251 3347
imp 3348 89
imp 3349 89
imp 248 3350
imp 3351 89
imp 3352 89
imp 231 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
subst 3361 127 6 1607 1607
mp 3200 3334 3362
= 1696 2253
imp 3364 89
all 3365
imp 3366 89
+ 2258 627
= 17 3368
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
imp 3367 3373
imp 3374 89
imp 3375 89
imp 2251 3376
imp 3377 89
imp 3378 89
imp 248 3379
imp 3380 89
imp 3381 89
imp 231 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
s 6
= 678 193
refl 676
law 3393
subst 3392 127 6 1607 3394
subst 3390 676 3391 3395 1607
mp 3173 3363 3396
refl 17
law 3398
subst 3146 17 2905 3397 3399
mp 3141 3145 3400
mp 3059 3140 3401
mp 2981 3053 3402
mp 1039 1607 3403
intro 3404
gen 3405
mp 1033 2974 3406
intro 3407
dne 3408
mp 1612 1607 3409
intro 3410
gen 3411
mp 2952 2973 3412
intro 3413
dne 3414
intro 3415
intro 3416
intro 3417
gen 3418
gen 3419
gen 3420
mp 1510 2949 3421
intro 3422
= 17 193
imp 3424 89
all 3425
spec 468 5 1607
mp 410 3427 1607
= 251 1159
imp 3429 89
all 3430
imp 3431 89
imp 3432 306
all 3433
all 3434
all 3435
* 250 5
s 3437
= 677 3438
imp 3439 89
all 3440
imp 3441 89
* 1 3438
+ 3443 127
= 17 3444
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
imp 3442 3449
imp 3450 89
imp 3451 89
imp 3436 3452
imp 3453 89
imp 3454 89
imp 248 3455
imp 3456 89
imp 3457 89
imp 231 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
spec 1495 1 1607
spec 1494 5 3467
subst 2281 17 193 1607 1607
mp 3466 3468 3469
mp 410 1607 3470
intro 3471
gen 3472
mp 3426 3428 3473
intro 3474
dne 3475
intro 3476
intro 3477
gen 3478
gen 3479
mp 1500 3423 3480
intro 3481
imp 1150 414
all 3483
imp 1495 3484
all 3485
imp 1078 414
all 3487
ind 1495
= 1 5
spec 1080 1 1607
mp 1078 3491 1607
refl 1
law 3493
subst 3490 1 51 3492 3494
spec 92 51 1607
subst 414 51 1 3495 3496
intro 3497
gen 3498
mp 3488 3489 3499
imp 1341 89
all 3501
spec 1034 6 1607
spec 2966 1 2967
spec 2965 5 3504
imp 1229 414
spec 3506 1 1607
mp 1341 3507 1607
mp 414 3505 3508
= 677 967
imp 3510 89
all 3511
imp 3512 89
+ 972 127
= 17 3514
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 3513 3519
imp 3520 89
imp 3521 89
imp 960 3522
imp 3523 89
imp 3524 89
imp 248 3525
imp 3526 89
imp 3527 89
imp 231 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 1480 108
imp 1440 3537
imp 3324 108
imp 3285 3539
all 3540
spec 1492 168 1607
spec 3541 1 3542
spec 3538 5 3543
mp 1341 3544 1607
mp 3536 3545 1607
mp 204 3509 3546
mp 410 1607 3547
intro 3548
gen 3549
mp 3502 3503 3550
intro 3551
dne 3552
intro 3553
gen 3554
intro 3555
gen 3556
mp 3486 3500 3557
mp 1496 3482 3558
intro 3559
= 17 0
imp 3561 89
spec 198 17 1607
mp 3562 3563 1607
spec 130 1 1607
= 2845 1
spec 3023 1 3024
subst 3566 2905 17 3400 3567
mp 114 3565 3568
intro 3569
mp 132 1607 3570
intro 3571
gen 3572
mp 1033 2974 3573
intro 3574
dne 3575
mp 117 1607 3576
intro 3577
gen 3578
mp 2952 3564 3579
intro 3580
dne 3581
mp 108 1607 3582
intro 3583
= 1 17
= 677 218
imp 3586 89
all 3587
imp 3588 89
+ 223 127
= 17 3590
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
imp 3589 3595
imp 3596 89
imp 3597 89
imp 310 3598
imp 3599 89
imp 3600 89
imp 248 3601
imp 3602 89
imp 3603 89
imp 231 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
spec 1109 5 1607
subst 2281 17 0 1607 1607
mp 3612 3613 3614
refl 5
law 3616
subst 3585 5 0 3615 3617
spec 97 1 1607
subst 204 0 5 3618 3619
mp 108 1607 3620
intro 3621
mp 3562 3584 3622
intro 3623
dne 3624
intro 3625
intro 3626
gen 3627
gen 3628
gen 3629
mp 1493 3560 3630
intro 3631
+ 262 127
s 3633
+ 3634 1
= 3635 1452
imp 3636 89
all 3637
imp 3638 89
+ 1457 3633
= 17 3640
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
imp 3639 3645
imp 3646 89
imp 3647 89
imp 1449 3648
imp 3649 89
imp 3650 89
imp 248 3651
imp 3652 89
imp 3653 89
imp 231 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
= 677 3296
imp 3663 89
all 3664
imp 3665 89
+ 3301 127
= 17 3667
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
imp 3666 3672
imp 3673 89
imp 3674 89
imp 3293 3675
imp 3676 89
imp 3677 89
imp 248 3678
imp 3679 89
imp 3680 89
imp 231 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3324 104
imp 3689 3690
s 1727
= 251 3692
imp 3693 89
all 3694
imp 3695 89
imp 3696 306
all 3697
all 3698
all 3699
s 952
* 3701 5
s 3702
= 677 3703
imp 3704 89
all 3705
imp 3706 89
* 1 3703
+ 3708 127
= 17 3709
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
imp 3707 3714
imp 3715 89
imp 3716 89
imp 3700 3717
imp 3718 89
imp 3719 89
imp 248 3720
imp 3721 89
imp 3722 89
imp 231 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
= 780 3703
imp 3732 89
all 3733
imp 3734 89
+ 3708 112
= 17 3736
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
imp 3735 3741
imp 3742 89
imp 3743 89
imp 3700 3744
imp 3745 89
imp 3746 89
imp 248 3747
imp 3748 89
imp 3749 89
imp 231 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3758 104
imp 3731 3759
all 3760
spec 1276 250 1607
spec 3761 1 3762
spec 3691 18 3763
mp 1480 3764 1607
= 1696 1650
imp 3766 89
all 3767
imp 3768 89
+ 1655 627
= 17 3770
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
imp 3769 3775
imp 3776 89
imp 3777 89
imp 1648 3778
imp 3779 89
imp 3780 89
imp 248 3781
imp 3782 89
imp 3783 89
imp 231 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
+ 627 112
s 3793
+ 3794 1
= 3795 3296
imp 3796 89
all 3797
imp 3798 89
+ 3301 3793
= 17 3800
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
imp 3799 3805
imp 3806 89
imp 3807 89
imp 3293 3808
imp 3809 89
imp 3810 89
imp 248 3811
imp 3812 89
imp 3813 89
imp 231 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 1604 3822
imp 3792 3823
= 677 1698
imp 3825 89
all 3826
imp 3827 89
+ 1703 127
= 17 3829
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
imp 3828 3834
imp 3835 89
imp 3836 89
imp 1695 3837
imp 3838 89
imp 3839 89
imp 248 3840
imp 3841 89
imp 3842 89
imp 231 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
all 3849
imp 3850 89
= 1353 3703
imp 3852 89
all 3853
imp 3854 89
+ 3708 1351
= 17 3856
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
imp 3855 3861
imp 3862 89
imp 3863 89
imp 3700 3864
imp 3865 89
imp 3866 89
imp 248 3867
imp 3868 89
imp 3869 89
imp 231 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 1765 3878
imp 3851 3879
all 3880
spec 1384 112 1607
spec 3881 17 3882
spec 3824 5 3883
mp 1413 3884 1607
mp 1440 3885 1607
mp 3662 3765 3886
intro 3887
intro 3888
intro 3889
gen 3890
gen 3891
gen 3892
gen 3893
mp 1488 3632 3894
intro 3895
= 963 1452
imp 3897 89
all 3898
imp 3899 89
+ 1457 961
= 17 3901
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
imp 3900 3906
imp 3907 89
imp 3908 89
imp 1449 3909
imp 3910 89
imp 3911 89
imp 248 3912
imp 3913 89
imp 3914 89
imp 231 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
imp 2422 3924
imp 3925 89
imp 3926 89
all 3927
= 963 3296
imp 3929 89
all 3930
imp 3931 89
+ 3301 961
= 17 3933
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
imp 3932 3938
imp 3939 89
imp 3940 89
imp 3293 3941
imp 3942 89
imp 3943 89
imp 248 3944
imp 3945 89
imp 3946 89
imp 231 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
imp 1923 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 1229 3961
spec 1003 17 1607
spec 3962 1 3963
mp 1341 3964 1607
s 2815
+ 3966 1
= 3967 3296
imp 3968 89
all 3969
imp 3970 89
+ 3301 2815
= 17 3972
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
imp 3971 3977
imp 3978 89
imp 3979 89
imp 3293 3980
imp 3981 89
imp 3982 89
imp 248 3983
imp 3984 89
imp 3985 89
imp 231 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
imp 1985 104
imp 3851 3995
all 3996
spec 1276 112 1607
spec 3997 1 3998
spec 2453 17 3999
mp 2422 1607 1607
intro 4001
intro 4002
mp 3925 1607 4003
intro 4004
dne 4005
mp 2422 4000 4006
mp 1413 4007 1607
mp 3923 1607 1607
intro 4009
intro 4010
mp 3925 1607 4011
intro 4012
dne 4013
subst 3994 1 17 4008 4014
mp 3662 1607 4015
intro 4016
gen 4017
mp 3928 3965 4018
intro 4019
dne 4020
intro 4021
intro 4022
gen 4023
gen 4024
gen 4025
mp 1385 3896 4026
intro 4027
spec 1348 1 1607
mp 1276 1607 1607
intro 4030
intro 4031
mp 1347 4029 4032
intro 4033
dne 4034
gen 4035
mp 1350 4028 4036
intro 4037
imp 3254 104
imp 3536 4039
all 4040
all 4041
imp 4042 89
imp 1345 4043
imp 4044 89
imp 1348 4045
all 4046
imp 1108 104
imp 3612 4048
all 4049
all 4050
= 677 235
imp 4052 89
all 4053
imp 4054 89
+ 240 127
= 17 4056
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
imp 4055 4061
imp 4062 89
imp 4063 89
imp 338 4064
imp 4065 89
imp 4066 89
imp 248 4067
imp 4068 89
imp 4069 89
imp 231 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
imp 1078 104
imp 4078 4079
all 4080
all 4081
imp 4082 89
imp 4051 4083
imp 4084 89
ind 1348
spec 1109 1 1607
mp 1108 4087 1607
subst 3490 1 0 4088 3494
mp 3612 3613 1607
subst 2392 0 1 4089 4090
intro 4091
intro 4092
gen 4093
gen 4094
mp 4051 1607 4095
spec 1080 5 1607
mp 4078 4097 1607
subst 2392 51 1 3495 4098
intro 4099
intro 4100
gen 4101
gen 4102
mp 4082 4096 4103
intro 4104
mp 4085 4086 4105
mp 1345 1607 1607
intro 4107
intro 4108
mp 1347 1607 4109
intro 4110
dne 4111
mp 1345 1607 4112
= 112 8
imp 4114 89
imp 1604 4115
imp 4116 89
imp 4117 89
imp 2451 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
all 4124
imp 1765 1231
imp 4126 89
imp 4127 89
imp 3851 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 1480 4136
spec 1244 17 1607
spec 4137 5 4138
mp 3536 4139 1607
= 112 17
= 127 8
imp 4142 89
imp 1850 4143
imp 4144 89
imp 4145 89
imp 1811 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
all 4152
= 1386 3296
imp 4154 89
all 4155
imp 4156 89
+ 3301 262
= 17 4158
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
imp 4157 4163
imp 4164 89
imp 4165 89
imp 3293 4166
imp 4167 89
imp 4168 89
imp 248 4169
imp 4170 89
imp 4171 89
imp 231 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
= 251 1995
imp 4181 89
all 4182
imp 4183 89
imp 4184 306
all 4185
all 4186
all 4187
* 1566 5
s 4189
= 677 4190
imp 4191 89
all 4192
imp 4193 89
* 1 4190
+ 4195 127
= 17 4196
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
imp 4194 4201
imp 4202 89
imp 4203 89
imp 4188 4204
imp 4205 89
imp 4206 89
imp 248 4207
imp 4208 89
imp 4209 89
imp 231 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
= 780 2007
imp 4219 89
all 4220
imp 4221 89
+ 2012 112
= 17 4223
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
imp 4222 4228
imp 4229 89
imp 4230 89
imp 2004 4231
imp 4232 89
imp 4233 89
imp 248 4234
imp 4235 89
imp 4236 89
imp 231 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 4245 1231
imp 4246 89
imp 4247 89
imp 4218 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 3758 4256
spec 1244 127 1607
spec 4257 17 4258
mp 4180 4259 1607
= 127 112
= 262 127
= 627 1
+ 112 17
= 1351 1
= 1 262
refl 127
law 4267
subst 4266 127 8 1607 4268
= 2905 18
= 1 127
= 1696 1783
imp 4272 89
all 4273
imp 4274 89
+ 1788 627
= 17 4276
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
imp 4275 4281
imp 4282 89
imp 4283 89
imp 1781 4284
imp 4285 89
imp 4286 89
imp 248 4287
imp 4288 89
imp 4289 89
imp 231 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
= 1927 4190
imp 4299 89
all 4300
imp 4301 89
+ 4195 634
= 17 4303
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
imp 4302 4308
imp 4309 89
imp 4310 89
imp 4188 4311
imp 4312 89
imp 4313 89
imp 248 4314
imp 4315 89
imp 4316 89
imp 231 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
= 780 4190
imp 4326 89
all 4327
imp 4328 89
+ 4195 112
= 17 4330
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
imp 4329 4335
imp 4336 89
imp 4337 89
imp 4188 4338
imp 4339 89
imp 4340 89
imp 248 4341
imp 4342 89
imp 4343 89
imp 231 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
= 127 1
imp 4352 4353
imp 4325 4354
v n14
= 251 4356
imp 4357 89
all 4358
imp 4359 89
imp 4360 306
all 4361
all 4362
all 4363
* 1727 5
s 4365
= 677 4366
imp 4367 89
all 4368
imp 4369 89
* 1 4366
+ 4371 127
= 17 4372
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
imp 4370 4377
imp 4378 89
imp 4379 89
imp 4364 4380
imp 4381 89
imp 4382 89
imp 248 4383
imp 4384 89
imp 4385 89
imp 231 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
= 780 4366
imp 4395 89
all 4396
imp 4397 89
+ 4371 112
= 17 4399
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
imp 4398 4404
imp 4405 89
imp 4406 89
imp 4364 4407
imp 4408 89
imp 4409 89
imp 248 4410
imp 4411 89
imp 4412 89
imp 231 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4421 104
imp 4394 4422
all 4423
all 4424
s 4356
= 251 4426
imp 4427 89
all 4428
imp 4429 89
imp 4430 306
all 4431
all 4432
all 4433
* 3692 5
s 4435
= 677 4436
imp 4437 89
all 4438
imp 4439 89
* 1 4436
+ 4441 127
= 17 4442
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
imp 4440 4447
imp 4448 89
imp 4449 89
imp 4434 4450
imp 4451 89
imp 4452 89
imp 248 4453
imp 4454 89
imp 4455 89
imp 231 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
= 780 4436
imp 4465 89
all 4466
imp 4467 89
+ 4441 112
= 17 4469
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
imp 4468 4474
imp 4475 89
imp 4476 89
imp 4434 4477
imp 4478 89
imp 4479 89
imp 248 4480
imp 4481 89
imp 4482 89
imp 231 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
all 4489
imp 4490 89
imp 4491 104
imp 4464 4492
all 4493
all 4494
imp 4495 89
imp 4425 4496
mp 4425 1607 1607
intro 4498
intro 4499
mp 4497 1607 4500
intro 4501
dne 4502
spec 4424 112 4503
spec 4355 5 4504
mp 4298 4505 1607
mp 1811 4506 1607
refl 112
law 4508
subst 4271 112 5 4507 4509
= 25 18
= 1386 1822
imp 4512 89
all 4513
imp 4514 89
+ 1827 262
= 17 4516
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
imp 4515 4521
imp 4522 89
imp 4523 89
imp 1820 4524
imp 4525 89
imp 4526 89
imp 248 4527
imp 4528 89
imp 4529 89
imp 231 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
= 1696 2007
imp 4539 89
all 4540
imp 4541 89
+ 2012 627
= 17 4543
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
imp 4542 4548
imp 4549 89
imp 4550 89
imp 2004 4551
imp 4552 89
imp 4553 89
imp 248 4554
imp 4555 89
imp 4556 89
imp 231 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
= 112 1
imp 4245 4566
imp 4565 4567
mp 4495 1607 1607
intro 4569
intro 4570
mp 4497 1607 4571
intro 4572
dne 4573
spec 4494 17 4574
spec 4568 1 4575
mp 4538 4576 1607
mp 1850 4577 1607
subst 3146 17 1 4578 3399
refl 8
law 4580
subst 4511 1 17 4579 4581
subst 4270 5 112 4510 4582
subst 4265 8 127 4269 4583
subst 4263 4264 127 4584 1607
intro 4585
mp 4142 1607 1607
intro 4587
intro 4588
mp 4144 1607 4589
intro 4590
dne 4591
mp 4142 4586 4592
intro 4593
mp 1850 1607 1607
intro 4595
intro 4596
mp 4144 1607 4597
intro 4598
dne 4599
mp 1850 4594 4600
intro 4601
mp 4145 1607 1607
intro 4603
intro 4604
mp 4147 1607 4605
intro 4606
dne 4607
mp 4145 4602 4608
intro 4609
mp 1811 1607 1607
intro 4611
intro 4612
mp 4147 1607 4613
intro 4614
dne 4615
mp 1811 4610 4616
intro 4617
mp 4148 4618 1607
mp 4262 1607 4619
intro 4620
gen 4621
mp 4150 1607 4622
intro 4623
dne 4624
mp 4261 1607 4625
intro 4626
gen 4627
mp 4153 4260 4628
intro 4629
dne 4630
intro 4631
mp 4114 1607 1607
intro 4633
intro 4634
mp 4116 1607 4635
intro 4636
dne 4637
mp 4114 4632 4638
intro 4639
mp 1604 1607 1607
intro 4641
intro 4642
mp 4116 1607 4643
intro 4644
dne 4645
mp 1604 4640 4646
intro 4647
mp 4117 1607 1607
intro 4649
intro 4650
mp 4119 1607 4651
intro 4652
dne 4653
mp 4117 4648 4654
intro 4655
mp 2451 1607 1607
intro 4657
intro 4658
mp 4119 1607 4659
intro 4660
dne 4661
mp 2451 4656 4662
intro 4663
mp 4120 4664 1607
mp 4141 1607 4665
intro 4666
gen 4667
mp 4122 1607 4668
intro 4669
dne 4670
mp 37 1607 4671
intro 4672
gen 4673
mp 4125 4140 4674
intro 4675
dne 4676
intro 4677
intro 4678
gen 4679
gen 4680
mp 4042 4113 4681
intro 4682
intro 4683
gen 4684
mp 4047 4106 4685
mp 1349 4038 4686
intro 4687
imp 4125 89
imp 1765 4143
imp 4690 89
imp 4691 89
imp 3851 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
* 678 17
s 4701
= 7 4702
imp 4703 89
all 4704
imp 4705 89
* 1 4702
+ 4707 5
= 112 4708
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
imp 4706 4713
imp 4714 89
imp 4715 89
all 4716
= 262 388
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
imp 377 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
all 4727
spec 405 5 1607
spec 4728 1 4729
spec 403 112 4730
= 262 8
imp 4732 89
imp 1850 4733
imp 4734 89
imp 4735 89
imp 1811 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
* 1199 112
s 4745
= 7 4746
imp 4747 89
all 4748
imp 4749 89
* 1 4746
+ 4751 5
= 127 4752
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
imp 4750 4757
imp 4758 89
imp 4759 89
all 4760
imp 862 89
all 4762
imp 4763 89
= 627 388
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
imp 377 4769
imp 4770 89
imp 4771 89
all 4772
imp 4773 89
all 4774
spec 405 17 1607
spec 4775 5 4776
spec 4764 676 4777
= 627 8
imp 4779 89
imp 4245 4780
imp 4781 89
imp 4782 89
imp 4218 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
= 1386 1783
imp 4792 89
all 4793
imp 4794 89
+ 1788 262
= 17 4796
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
imp 4795 4801
imp 4802 89
imp 4803 89
imp 1781 4804
imp 4805 89
imp 4806 89
imp 248 4807
imp 4808 89
imp 4809 89
imp 231 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
= 262 25
imp 4819 89
imp 1850 4820
imp 4821 89
imp 4822 89
imp 4818 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
spec 4789 5 1607
spec 4826 1 1607
= 262 224
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
imp 222 4835
imp 4836 89
= 262 241
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
imp 239 4842
imp 4843 89
= 805 264
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
imp 261 4849
imp 4850 89
= 805 279
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
imp 277 4856
imp 4857 89
= 805 297
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
imp 295 4863
imp 4864 89
imp 4858 4865
imp 4851 4866
imp 1644 4867
all 4868
all 4869
all 4870
= 262 1901
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
imp 1900 4876
imp 4877 89
imp 4878 89
imp 4871 4879
imp 4880 89
imp 4881 89
imp 4844 4882
imp 4883 89
imp 4884 89
imp 4837 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
spec 3849 112 1607
* 51 112
s 4892
= 216 4893
imp 4894 89
all 4895
imp 4896 89
* 1 4893
+ 4898 0
= 127 4899
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
imp 4897 4904
imp 4905 89
* 232 112
s 4907
= 233 4908
imp 4909 89
all 4910
imp 4911 89
* 1 4908
+ 4913 51
= 127 4914
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
imp 4912 4919
imp 4920 89
* 249 627
s 4922
= 169 4923
imp 4924 89
all 4925
imp 4926 89
* 1 4923
+ 4928 17
= 634 4929
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
imp 4927 4934
imp 4935 89
* 250 627
s 4937
= 7 4938
imp 4939 89
all 4940
imp 4941 89
* 1 4938
+ 4943 5
= 634 4944
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
imp 4942 4949
imp 4950 89
* 289 627
s 4952
= 288 4953
imp 4954 89
all 4955
imp 4956 89
* 1 4953
+ 4958 18
= 634 4959
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
imp 4957 4964
imp 4965 89
imp 4951 4966
imp 4936 4967
imp 1154 4968
all 4969
all 4970
all 4971
* 1159 112
s 4973
= 169 4974
imp 4975 89
all 4976
imp 4977 89
* 1 4974
+ 4979 17
= 127 4980
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
imp 4978 4985
imp 4986 89
imp 4987 89
imp 4972 4988
imp 4989 89
imp 4990 89
imp 4921 4991
imp 4992 89
imp 4993 89
imp 4906 4994
imp 4995 89
spec 4888 17 1607
mp 4906 1607 1607
mp 4921 1607 1607
+ 882 1
= 5000 2005
imp 5001 89
all 5002
imp 5003 89
* 676 634
s 5005
= 780 5006
imp 5007 89
all 5008
imp 5009 89
* 1 5006
+ 5011 112
= 805 5012
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
imp 5010 5017
imp 5018 89
* 882 634
s 5020
= 7 5021
imp 5022 89
all 5023
imp 5024 89
* 1 5021
+ 5026 5
= 805 5027
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
imp 5025 5032
imp 5033 89
s 135
+ 5035 1
* 1120 634
s 5037
= 5036 5038
imp 5039 89
all 5040
imp 5041 89
* 1 5038
+ 5043 135
= 805 5044
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
imp 5042 5049
imp 5050 89
imp 5034 5051
imp 5019 5052
imp 5004 5053
+ 964 1
= 5055 3692
imp 5056 89
all 5057
imp 5058 89
* 678 805
s 5060
= 169 5061
imp 5062 89
all 5063
imp 5064 89
* 1 5061
+ 5066 17
= 838 5067
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
imp 5065 5072
imp 5073 89
* 964 805
s 5075
= 7 5076
imp 5077 89
all 5078
imp 5079 89
* 1 5076
+ 5081 5
= 838 5082
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
imp 5080 5087
imp 5088 89
* 965 805
s 5090
= 288 5091
imp 5092 89
all 5093
imp 5094 89
* 1 5091
+ 5096 18
= 838 5097
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
imp 5095 5102
imp 5103 89
imp 5089 5104
imp 5074 5105
imp 5059 5106
all 5107
s 1812
= 251 5109
imp 5110 89
all 5111
imp 5112 89
* 249 838
s 5114
= 169 5115
imp 5116 89
all 5117
imp 5118 89
* 1 5115
+ 5120 17
= 1565 5121
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
imp 5119 5126
imp 5127 89
* 250 838
s 5129
= 7 5130
imp 5131 89
all 5132
imp 5133 89
* 1 5130
+ 5135 5
= 1565 5136
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
imp 5134 5141
imp 5142 89
* 289 838
s 5144
= 288 5145
imp 5146 89
all 5147
imp 5148 89
* 1 5145
+ 5150 18
= 1565 5151
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
imp 5149 5156
imp 5157 89
imp 5143 5158
imp 5128 5159
imp 5113 5160
all 5161
all 5162
spec 5163 17 1607
spec 5108 5 5164
spec 5054 1 5165
+ 838 1
= 5167 1441
imp 5168 89
all 5169
imp 5170 89
= 5000 1565
imp 5172 89
all 5173
imp 5174 89
+ 1565 1
= 5176 5
imp 5177 89
all 5178
imp 5179 89
= 5000 5
imp 5181 89
all 5182
imp 5183 89
imp 5180 5184
imp 5175 5185
= 5055 17
imp 5187 89
all 5188
imp 5189 89
= 5055 5
imp 5191 89
all 5192
imp 5193 89
imp 108 5194
imp 5190 5195
all 5196
s 168
spec 125 5198 1607
spec 5197 805 5199
spec 5186 952 5200
mp 1154 5201 1607
+ 1190 1
= 5203 1441
imp 5204 89
all 5205
imp 5206 89
= 5167 1190
imp 5208 89
all 5209
imp 5210 89
= 5176 1566
imp 5212 89
all 5213
imp 5214 89
+ 1566 1
= 5216 5
imp 5217 89
all 5218
imp 5219 89
imp 5220 5180
imp 5215 5221
+ 1687 1
= 5223 17
imp 5224 89
all 5225
imp 5226 89
= 5223 5
imp 5228 89
all 5229
imp 5230 89
imp 108 5231
imp 5227 5232
all 5233
spec 125 805 1607
spec 5234 951 5235
spec 5222 952 5236
spec 102 805 1607
mp 5211 5237 5238
= 5203 1190
imp 5240 89
all 5241
imp 5242 89
= 5216 1566
imp 5244 89
all 5245
imp 5246 89
imp 5220 5220
imp 5247 5248
+ 1727 1
= 5250 17
imp 5251 89
all 5252
imp 5253 89
= 5250 5
imp 5255 89
all 5256
imp 5257 89
imp 108 5258
imp 5254 5259
all 5260
spec 125 951 1607
spec 5261 951 5262
spec 5249 952 5263
spec 92 951 1607
mp 5243 5264 5265
spec 102 951 1607
mp 5207 5266 5267
mp 5207 5239 5268
mp 5171 5202 5269
mp 1445 5166 5270
mp 4936 5271 1607
mp 4951 5272 1607
intro 5273
intro 5274
intro 5275
gen 5276
gen 5277
gen 5278
mp 4972 1607 5279
mp 4987 5280 1607
intro 5281
mp 4990 4999 5282
intro 5283
mp 4993 4998 5284
intro 5285
mp 4996 4997 5286
intro 5287
mp 4890 4891 5288
intro 5289
mp 3851 1607 5290
imp 1570 4867
all 5292
all 5293
all 5294
= 169 1576
imp 5296 89
all 5297
imp 5298 89
+ 1581 17
= 262 5300
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
imp 5299 5305
imp 5306 89
imp 5307 89
imp 5295 5308
imp 5309 89
imp 5310 89
imp 4844 5311
imp 5312 89
imp 5313 89
imp 4837 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
spec 1763 112 1607
imp 1194 4968
all 5321
all 5322
all 5323
imp 5324 4760
imp 5325 89
imp 5326 89
imp 4921 5327
imp 5328 89
imp 5329 89
imp 4906 5330
imp 5331 89
spec 5317 17 1607
= 5000 1566
imp 5334 89
all 5335
imp 5336 89
imp 5220 5184
imp 5337 5338
spec 5197 951 5199
spec 5339 952 5340
mp 1194 5341 1607
mp 5207 5342 5267
mp 1445 5166 5343
mp 4936 5344 1607
mp 4951 5345 1607
intro 5346
intro 5347
intro 5348
gen 5349
gen 5350
gen 5351
mp 5324 1607 5352
mp 4759 5353 1607
intro 5354
mp 5326 4999 5355
intro 5356
mp 5329 4998 5357
intro 5358
mp 5332 5333 5359
intro 5360
mp 5319 5320 5361
intro 5362
mp 1765 1607 5363
* 1450 112
s 5365
= 288 5366
imp 5367 89
all 5368
imp 5369 89
* 1 5366
+ 5371 18
= 127 5372
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
imp 5370 5377
imp 5378 89
= 1386 5366
imp 5380 89
all 5381
imp 5382 89
+ 5371 262
= 127 5384
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
imp 5383 5389
imp 5390 89
* 3294 127
s 5392
= 1696 5393
imp 5394 89
all 5395
imp 5396 89
* 1 5393
+ 5398 627
= 262 5399
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
imp 5397 5404
imp 5405 89
= 7 5393
imp 5407 89
all 5408
imp 5409 89
+ 5398 5
= 262 5411
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
imp 5410 5416
imp 5417 89
= 262 1
imp 5418 5419
imp 5406 5420
* 3701 262
s 5422
= 169 5423
imp 5424 89
all 5425
imp 5426 89
* 1 5423
+ 5428 17
= 627 5429
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
imp 5427 5434
imp 5435 89
= 7 5423
imp 5437 89
all 5438
imp 5439 89
+ 5428 5
= 627 5441
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
imp 5440 5446
imp 5447 89
imp 5448 104
imp 5436 5449
all 5450
= 7 4923
imp 5452 89
all 5453
imp 5454 89
+ 4928 5
= 634 5456
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
imp 5455 5461
imp 5462 89
imp 5463 104
imp 4936 5464
all 5465
all 5466
= 805 732
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
imp 731 5472
imp 5473 89
imp 5474 104
imp 4851 5475
all 5476
all 5477
all 5478
spec 745 112 1607
spec 5479 17 5480
spec 5467 964 5481
spec 5451 127 5482
spec 5421 8 5483
mp 5391 5484 1607
+ 1199 1
= 5486 1199
imp 5487 89
all 5488
imp 5489 89
+ 1111 1
= 5491 1111
imp 5492 89
all 5493
imp 5494 89
* 873 127
s 5496
= 780 5497
imp 5498 89
all 5499
imp 5500 89
* 1 5497
+ 5502 112
= 262 5503
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
imp 5501 5508
imp 5509 89
* 1111 127
s 5511
= 7 5512
imp 5513 89
all 5514
imp 5515 89
* 1 5512
+ 5517 5
= 262 5518
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
imp 5516 5523
imp 5524 89
= 5036 5393
imp 5526 89
all 5527
imp 5528 89
+ 5398 135
= 262 5530
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
imp 5529 5535
imp 5536 89
imp 5525 5537
imp 5510 5538
imp 5495 5539
+ 952 1
= 5541 952
imp 5542 89
all 5543
imp 5544 89
* 951 262
s 5546
= 169 5547
imp 5548 89
all 5549
imp 5550 89
* 1 5547
+ 5552 17
= 627 5553
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
imp 5551 5558
imp 5559 89
* 952 262
s 5561
= 7 5562
imp 5563 89
all 5564
imp 5565 89
* 1 5562
+ 5567 5
= 627 5568
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
imp 5566 5573
imp 5574 89
= 288 5423
imp 5576 89
all 5577
imp 5578 89
+ 5428 18
= 627 5580
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
imp 5579 5585
imp 5586 89
imp 5575 5587
imp 5560 5588
imp 5545 5589
all 5590
imp 1445 4968
all 5592
all 5593
spec 5594 262 1607
spec 5591 5 5595
spec 5540 1 5596
spec 92 964 1607
mp 5490 5597 5598
mp 4987 5599 1607
mp 4759 5600 1607
mp 5379 5485 5601
mp 4142 5364 5602
intro 5603
mp 4691 5291 5604
intro 5605
mp 4694 4830 5606
intro 5607
mp 4828 4829 5608
intro 5609
mp 4791 1607 5610
intro 5611
gen 5612
mp 4761 4778 5613
intro 5614
dne 5615
mp 4744 1607 5616
intro 5617
gen 5618
mp 4717 4731 5619
intro 5620
dne 5621
intro 5622
mp 1135 1607 1607
intro 5624
intro 5625
mp 1137 1607 5626
intro 5627
dne 5628
mp 1135 5623 5629
intro 5630
mp 1119 1607 1607
intro 5632
intro 5633
mp 1137 1607 5634
intro 5635
dne 5636
mp 1119 5631 5637
intro 5638
mp 1138 1607 1607
intro 5640
intro 5641
mp 1140 1607 5642
intro 5643
dne 5644
mp 1138 5639 5645
intro 5646
mp 248 1607 1607
intro 5648
intro 5649
mp 1140 1607 5650
intro 5651
dne 5652
mp 248 5647 5653
intro 5654
mp 1141 1607 1607
intro 5656
intro 5657
mp 1143 1607 5658
intro 5659
dne 5660
mp 1141 5655 5661
intro 5662
mp 231 1607 1607
intro 5664
intro 5665
mp 1143 1607 5666
intro 5667
dne 5668
mp 231 5663 5669
intro 5670
mp 1144 5671 1607
mp 4700 1607 5672
intro 5673
gen 5674
mp 1146 1607 5675
intro 5676
dne 5677
mp 4689 1607 5678
intro 5679
gen 5680
mp 1149 1607 5681
intro 5682
dne 5683
intro 5684
gen 5685
gen 5686
mp 1245 4688 5687
intro 5688
= 5 0
* 51 17
s 5691
= 677 5692
imp 5693 89
all 5694
imp 5695 89
* 1 5692
+ 5697 127
= 112 5698
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
imp 5696 5703
imp 5704 89
= 7 5692
imp 5706 89
all 5707
imp 5708 89
+ 5697 5
= 112 5710
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
imp 5709 5715
imp 5716 89
imp 5717 4566
imp 5705 5718
= 169 4893
imp 5720 89
all 5721
imp 5722 89
+ 4898 17
= 127 5724
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
imp 5723 5729
imp 5730 89
= 7 4893
imp 5732 89
all 5733
imp 5734 89
+ 4898 5
= 127 5736
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
imp 5735 5741
imp 5742 89
imp 5743 104
imp 5731 5744
all 5745
= 627 264
imp 5747 89
all 5748
imp 5749 89
imp 5750 89
imp 261 5751
imp 5752 89
= 627 732
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
imp 731 5758
imp 5759 89
imp 5760 104
imp 5753 5761
all 5762
all 5763
all 5764
spec 745 5 1607
spec 5765 1 5766
spec 743 0 5767
spec 5746 17 5768
spec 5719 0 5769
mp 1093 5770 1607
mp 231 5771 1607
intro 5772
mp 1093 1607 1607
intro 5774
intro 5775
mp 1095 1607 5776
intro 5777
dne 5778
mp 1093 5773 5779
intro 5780
mp 310 1607 1607
intro 5782
intro 5783
mp 1095 1607 5784
intro 5785
dne 5786
mp 310 5781 5787
intro 5788
mp 1096 1607 1607
intro 5790
intro 5791
mp 1098 1607 5792
intro 5793
dne 5794
mp 1096 5789 5795
intro 5796
mp 1098 1607 5650
intro 5798
dne 5799
mp 248 5797 5800
intro 5801
mp 1099 1607 1607
intro 5803
intro 5804
mp 1101 1607 5805
intro 5806
dne 5807
mp 1099 5802 5808
intro 5809
mp 1101 1607 5666
intro 5811
dne 5812
mp 231 5810 5813
intro 5814
mp 1102 5815 1607
mp 3561 1607 5816
intro 5817
gen 5818
mp 1104 1607 5819
intro 5820
dne 5821
mp 5690 1607 5822
intro 5823
gen 5824
mp 1107 1607 5825
intro 5826
dne 5827
intro 5828
gen 5829
mp 1110 5689 5830
intro 5831
= 5 51
= 17 51
* 232 17
s 5835
= 677 5836
imp 5837 89
all 5838
imp 5839 89
* 1 5836
+ 5841 127
= 112 5842
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
imp 5840 5847
imp 5848 89
= 7 5836
imp 5850 89
all 5851
imp 5852 89
+ 5841 5
= 112 5854
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
imp 5853 5859
imp 5860 89
imp 5861 4566
imp 5849 5862
= 169 4908
imp 5864 89
all 5865
imp 5866 89
+ 4913 17
= 127 5868
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
imp 5867 5873
imp 5874 89
= 7 4908
imp 5876 89
all 5877
imp 5878 89
+ 4913 5
= 127 5880
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
imp 5879 5885
imp 5886 89
imp 5887 104
imp 5875 5888
all 5889
spec 743 51 5767
spec 5890 17 5891
spec 5863 51 5892
mp 1063 5893 1607
mp 248 5894 1607
intro 5895
mp 1063 1607 1607
intro 5897
intro 5898
mp 1065 1607 5899
intro 5900
dne 5901
mp 1063 5896 5902
intro 5903
mp 338 1607 1607
intro 5905
intro 5906
mp 1065 1607 5907
intro 5908
dne 5909
mp 338 5904 5910
intro 5911
mp 1066 1607 1607
intro 5913
intro 5914
mp 1068 1607 5915
intro 5916
dne 5917
mp 1066 5912 5918
intro 5919
mp 1068 1607 5650
intro 5921
dne 5922
mp 248 5920 5923
intro 5924
mp 1069 1607 1607
intro 5926
intro 5927
mp 1071 1607 5928
intro 5929
dne 5930
mp 1069 5925 5931
intro 5932
mp 1071 1607 5666
intro 5934
dne 5935
mp 231 5933 5936
intro 5937
mp 1072 5938 1607
mp 5834 1607 5939
intro 5940
gen 5941
mp 1074 1607 5942
intro 5943
dne 5944
mp 5833 1607 5945
intro 5946
gen 5947
mp 1077 1607 5948
intro 5949
dne 5950
intro 5951
gen 5952
mp 1081 5832 5953
intro 5954
+ 676 17
+ 5956 1
= 5957 135
imp 5958 89
all 5959
imp 5960 89
= 1041 5956
imp 5962 89
all 5963
imp 5964 89
+ 2811 1
+ 678 112
= 5966 5967
imp 5968 89
all 5969
imp 5970 89
+ 5967 1
= 5972 5
imp 5973 89
all 5974
imp 5975 89
= 5966 5
imp 5977 89
all 5978
imp 5979 89
imp 5976 5980
imp 5971 5981
+ 1521 1
= 5983 17
imp 5984 89
all 5985
imp 5986 89
= 5983 5
imp 5988 89
all 5989
imp 5990 89
imp 108 5991
imp 5987 5992
all 5993
+ 249 5
spec 125 5035 1607
spec 5994 5995 5996
spec 5982 25 5997
= 5035 5995
= 1040 1
imp 6000 5980
spec 110 5035 1607
spec 6001 5995 6002
= 1 5956
s 128
= 677 6005
spec 11 112 1607
spec 6006 5 6007
refl 5995
law 6009
subst 6004 5995 5035 6008 6010
mp 5999 6003 6011
mp 5965 5998 6012
= 5972 2845
imp 6014 89
all 6015
imp 6016 89
imp 121 6017
imp 1865 6018
+ 1159 17
+ 6020 1
= 6021 590
imp 6022 89
all 6023
imp 6024 89
imp 108 6025
imp 1869 6026
all 6027
= 1927 112
imp 6029 89
all 6030
imp 6031 89
+ 873 17
+ 6033 1
= 6034 135
imp 6035 89
all 6036
imp 6037 89
imp 108 6038
imp 6032 6039
all 6040
all 6041
spec 144 249 1607
spec 6042 17 6043
spec 6028 5 6044
spec 6019 1 6045
mp 1039 6046 1607
mp 108 6047 1607
mp 5961 6013 6048
intro 6049
intro 6050
gen 6051
gen 6052
gen 6053
gen 6054
mp 1051 5955 6055
intro 6056
imp 1034 1007
all 6058
imp 1108 89
all 6060
imp 6061 89
ind 1034
spec 6060 0 1607
mp 325 6064 1607
intro 6065
mp 6062 6063 6066
spec 1007 1 1607
intro 6068
gen 6069
mp 6059 6067 6070
mp 1035 6057 6071
intro 6072
imp 1150 89
all 6074
imp 6075 89
imp 1007 6076
all 6077
imp 1078 89
all 6079
imp 6080 89
ind 1007
spec 6079 51 1607
mp 353 6083 1607
intro 6084
mp 6081 6082 6085
imp 3254 89
all 6087
imp 6088 89
imp 3928 89
imp 1341 6090
spec 1003 5 1607
spec 6091 1 6092
mp 912 6093 1607
imp 1480 89
all 6095
imp 6096 89
spec 6095 13 1607
mp 995 1607 1607
intro 6099
intro 6100
mp 997 1607 6101
intro 6102
dne 6103
mp 995 6098 6104
intro 6105
mp 6097 1607 6106
intro 6107
gen 6108
mp 1000 6094 6109
intro 6110
dne 6111
mp 6089 1607 6112
intro 6113
gen 6114
mp 1006 1607 6115
intro 6116
dne 6117
intro 6118
gen 6119
mp 6078 6086 6120
mp 1008 6073 6121
intro 6122
= 3967 1452
imp 6124 89
all 6125
imp 6126 89
+ 1457 2815
= 17 6128
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
imp 6127 6133
imp 6134 89
imp 6135 89
imp 1449 6136
imp 6137 89
imp 6138 89
imp 248 6139
imp 6140 89
imp 6141 89
imp 231 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
imp 2422 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
+ 112 627
s 6157
+ 6158 1
= 6159 3296
imp 6160 89
all 6161
imp 6162 89
+ 3301 6157
= 17 6164
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
imp 6163 6169
imp 6170 89
imp 6171 89
imp 3293 6172
imp 6173 89
imp 6174 89
imp 248 6175
imp 6176 89
imp 6177 89
imp 231 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
imp 6186 89
imp 1923 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
+ 112 634
s 6193
+ 6194 1
= 6195 3703
imp 6196 89
all 6197
imp 6198 89
+ 3708 6193
= 17 6200
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
imp 6199 6205
imp 6206 89
imp 6207 89
imp 3700 6208
imp 6209 89
imp 6210 89
imp 248 6211
imp 6212 89
imp 6213 89
imp 231 6214
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
imp 1985 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
spec 6226 1 1607
= 127 224
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
imp 222 6234
imp 6235 89
= 127 241
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
imp 239 6241
imp 6242 89
= 634 264
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
imp 261 6248
imp 6249 89
= 634 279
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
imp 277 6255
imp 6256 89
= 634 297
imp 6258 89
all 6259
imp 6260 89
imp 6261 89
imp 295 6262
imp 6263 89
imp 6257 6264
imp 6250 6265
imp 1154 6266
all 6267
all 6268
all 6269
= 169 1161
imp 6271 89
all 6272
imp 6273 89
+ 1166 17
= 127 6275
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
imp 6274 6280
imp 6281 89
imp 6282 89
imp 6270 6283
imp 6284 89
imp 6285 89
imp 6243 6286
imp 6287 89
imp 6288 89
imp 6236 6289
imp 6290 89
imp 6291 89
all 6292
imp 6293 89
spec 1921 17 1607
= 216 5692
imp 6296 89
all 6297
imp 6298 89
+ 5697 0
= 112 6300
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
imp 6299 6305
imp 6306 89
= 233 5836
imp 6308 89
all 6309
imp 6310 89
+ 5841 51
= 112 6312
imp 6313 89
all 6314
imp 6315 89
imp 6316 89
imp 6311 6317
imp 6318 89
= 169 514
imp 6320 89
all 6321
imp 6322 89
* 1 514
+ 6324 17
= 627 6325
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
imp 6323 6330
imp 6331 89
* 250 262
s 6333
= 7 6334
imp 6335 89
all 6336
imp 6337 89
* 1 6334
+ 6339 5
= 627 6340
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
imp 6338 6345
imp 6346 89
* 289 262
s 6348
= 288 6349
imp 6350 89
all 6351
imp 6352 89
* 1 6349
+ 6354 18
= 627 6355
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
imp 6353 6360
imp 6361 89
imp 6347 6362
imp 6332 6363
imp 916 6364
all 6365
all 6366
all 6367
imp 6368 4716
imp 6369 89
imp 6370 89
imp 6319 6371
imp 6372 89
imp 6373 89
imp 6307 6374
imp 6375 89
spec 6292 5 1607
mp 6307 1607 1607
mp 6319 1607 1607
= 5000 1190
imp 6380 89
all 6381
imp 6382 89
* 676 627
s 6384
= 780 6385
imp 6386 89
all 6387
imp 6388 89
* 1 6385
+ 6390 112
= 634 6391
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
imp 6389 6396
imp 6397 89
* 882 627
s 6399
= 7 6400
imp 6401 89
all 6402
imp 6403 89
* 1 6400
+ 6405 5
= 634 6406
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
imp 6404 6411
imp 6412 89
* 1120 627
s 6414
= 5036 6415
imp 6416 89
all 6417
imp 6418 89
* 1 6415
+ 6420 135
= 634 6421
imp 6422 89
all 6423
imp 6424 89
imp 6425 89
imp 6419 6426
imp 6427 89
imp 6413 6428
imp 6398 6429
imp 6383 6430
= 5055 1566
imp 6432 89
all 6433
imp 6434 89
* 678 634
s 6436
= 169 6437
imp 6438 89
all 6439
imp 6440 89
* 1 6437
+ 6442 17
= 805 6443
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
imp 6441 6448
imp 6449 89
* 964 634
s 6451
= 7 6452
imp 6453 89
all 6454
imp 6455 89
* 1 6452
+ 6457 5
= 805 6458
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
imp 6456 6463
imp 6464 89
* 965 634
s 6466
= 288 6467
imp 6468 89
all 6469
imp 6470 89
* 1 6467
+ 6472 18
= 805 6473
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
imp 6471 6478
imp 6479 89
imp 6465 6480
imp 6450 6481
imp 6435 6482
all 6483
* 249 805
s 6485
= 169 6486
imp 6487 89
all 6488
imp 6489 89
* 1 6486
+ 6491 17
= 838 6492
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
imp 6490 6497
imp 6498 89
* 250 805
s 6500
= 7 6501
imp 6502 89
all 6503
imp 6504 89
* 1 6501
+ 6506 5
= 838 6507
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
imp 6505 6512
imp 6513 89
* 289 805
s 6515
= 288 6516
imp 6517 89
all 6518
imp 6519 89
* 1 6516
+ 6521 18
= 838 6522
imp 6523 89
all 6524
imp 6525 89
imp 6526 89
imp 6520 6527
imp 6528 89
imp 6514 6529
imp 6499 6530
imp 1731 6531
all 6532
all 6533
spec 6534 17 1607
spec 6484 5 6535
spec 6431 1 6536
+ 805 1
= 6538 951
imp 6539 89
all 6540
imp 6541 89
= 5000 838
imp 6543 89
all 6544
imp 6545 89
= 5167 5
imp 6547 89
all 6548
imp 6549 89
imp 6550 5184
imp 6546 6551
spec 5197 634 5199
spec 6552 873 6553
mp 916 6554 1607
spec 102 634 1607
mp 6542 6555 6556
mp 1280 6537 6557
mp 6332 6558 1607
mp 6347 6559 1607
intro 6560
intro 6561
intro 6562
gen 6563
gen 6564
gen 6565
mp 6368 1607 6566
mp 4715 6567 1607
intro 6568
mp 6370 6379 6569
intro 6570
mp 6373 6378 6571
intro 6572
mp 6376 6377 6573
intro 6574
mp 6294 6295 6575
intro 6576
mp 1923 1607 6577
= 169 1441
imp 6579 89
all 6580
imp 6581 89
imp 643 395
imp 6582 6583
all 6584
all 6585
imp 6586 89
imp 6171 6587
imp 6588 89
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
all 6593
= 169 2005
imp 6595 89
all 6596
imp 6597 89
imp 6598 815
all 6599
all 6600
imp 6601 89
imp 3743 6602
imp 6603 89
imp 6604 89
all 6605
imp 6606 89
imp 6607 89
all 6608
imp 6609 89
imp 847 395
imp 798 6611
all 6612
all 6613
imp 6614 89
imp 794 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
all 6623
= 1565 807
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
imp 804 6629
imp 6630 89
imp 6631 395
imp 798 6632
all 6633
all 6634
imp 6635 89
imp 794 6636
imp 6637 89
imp 6638 89
all 6639
imp 6640 89
imp 6641 89
all 6642
imp 6643 89
all 6644
all 6645
spec 830 17 1607
spec 6646 5 6647
spec 6624 882 6648
spec 6610 2905 6649
+ 127 634
s 6651
+ 6652 1
= 6653 3703
imp 6654 89
all 6655
imp 6656 89
+ 3708 6651
= 17 6658
imp 6659 89
all 6660
imp 6661 89
imp 6662 89
imp 6657 6663
imp 6664 89
imp 6665 89
imp 3700 6666
imp 6667 89
imp 6668 89
imp 248 6669
imp 6670 89
imp 6671 89
imp 231 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
imp 5113 306
all 6681
all 6682
all 6683
+ 262 805
s 6685
+ 6686 1
s 1441
* 6688 5
s 6689
= 6687 6690
imp 6691 89
all 6692
imp 6693 89
* 1 6690
+ 6695 6685
= 17 6696
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
imp 6694 6701
imp 6702 89
imp 6703 89
imp 6684 6704
imp 6705 89
imp 6706 89
imp 248 6707
imp 6708 89
imp 6709 89
imp 231 6710
imp 6711 89
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
all 6716
imp 6717 89
= 112 224
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
imp 222 6723
imp 6724 89
= 112 241
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
imp 239 6730
imp 6731 89
= 627 279
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
imp 277 6737
imp 6738 89
= 627 297
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
imp 295 6744
imp 6745 89
imp 6739 6746
imp 5753 6747
imp 3696 6748
all 6749
all 6750
all 6751
= 112 6658
imp 6753 89
all 6754
imp 6755 89
imp 6756 89
imp 6657 6757
imp 6758 89
imp 6759 89
imp 6752 6760
imp 6761 89
imp 6762 89
imp 6732 6763
imp 6764 89
imp 6765 89
imp 6725 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
spec 6716 5 1607
spec 6769 1 1607
* 51 127
s 6774
= 216 6775
imp 6776 89
all 6777
imp 6778 89
* 1 6775
+ 6780 0
= 262 6781
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
imp 6779 6786
imp 6787 89
= 216 1111
imp 6789 89
all 6790
imp 6791 89
= 216 952
imp 6793 89
all 6794
imp 6795 89
* 51 262
s 6797
= 7 6798
imp 6799 89
all 6800
imp 6801 89
* 1 6798
+ 6803 5
= 627 6804
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
imp 6802 6809
imp 6810 89
imp 6811 5717
imp 6796 6812
spec 6585 0 1607
spec 6813 0 6814
spec 329 1159 1607
mp 6792 6815 6816
mp 6788 6817 1607
mp 231 1607 6818
* 232 127
s 6820
= 233 6821
imp 6822 89
all 6823
imp 6824 89
* 1 6821
+ 6826 51
= 262 6827
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
imp 6825 6832
imp 6833 89
= 233 1111
imp 6835 89
all 6836
imp 6837 89
= 233 952
imp 6839 89
all 6840
imp 6841 89
* 232 262
s 6843
= 7 6844
imp 6845 89
all 6846
imp 6847 89
* 1 6844
+ 6849 5
= 627 6850
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
imp 6848 6855
imp 6856 89
imp 6857 5861
imp 6842 6858
spec 6585 51 1607
spec 6859 51 6860
= 216 873
imp 6862 89
all 6863
imp 6864 89
imp 414 3129
spec 175 51 1607
spec 6866 1159 6867
spec 329 627 1607
mp 6865 6868 6869
mp 6838 6861 6870
mp 6834 6871 1607
mp 248 1607 6872
= 17 838
imp 6874 89
* 289 634
s 6876
= 288 6877
imp 6878 89
all 6879
imp 6880 89
* 1 6877
+ 6882 18
= 805 6883
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
imp 6881 6888
imp 6889 89
+ 289 1
= 6891 2005
imp 6892 89
all 6893
imp 6894 89
+ 1120 1
= 6896 3692
imp 6897 89
all 6898
imp 6899 89
* 1120 805
s 6901
= 7 6902
imp 6903 89
all 6904
imp 6905 89
* 1 6902
+ 6907 5
= 838 6908
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
imp 6906 6913
imp 6914 89
* 1120 262
s 6916
= 7 6917
imp 6918 89
all 6919
imp 6920 89
* 1 6917
+ 6922 5
= 627 6923
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
imp 6921 6928
imp 6929 89
imp 6915 6930
imp 6900 6931
= 169 5109
imp 6933 89
all 6934
imp 6935 89
* 168 838
s 6937
= 7 6938
imp 6939 89
all 6940
imp 6941 89
* 1 6938
+ 6943 5
= 1565 6944
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
imp 6942 6949
imp 6950 89
imp 6951 643
imp 6936 6952
all 6953
spec 6954 5198 1607
spec 6932 8 6955
= 6896 6
imp 6957 89
all 6958
imp 6959 89
imp 5184 6960
spec 175 5198 1607
spec 6961 1190 6962
mp 1570 6963 1607
mp 6895 6956 6964
* 250 634
s 6966
= 7 6967
imp 6968 89
all 6969
imp 6970 89
* 1 6967
+ 6972 5
= 805 6973
imp 6974 89
all 6975
imp 6976 89
imp 6977 89
imp 6971 6978
imp 6979 89
* 249 634
s 6981
= 169 6982
imp 6983 89
all 6984
imp 6985 89
* 1 6982
+ 6987 17
= 805 6988
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
imp 6986 6993
imp 6994 89
= 5000 1727
imp 6996 89
all 6997
imp 6998 89
* 676 805
s 7000
= 780 7001
imp 7002 89
all 7003
imp 7004 89
* 1 7001
+ 7006 112
= 838 7007
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
imp 7005 7012
imp 7013 89
* 882 805
s 7015
= 7 7016
imp 7017 89
all 7018
imp 7019 89
* 1 7016
+ 7021 5
= 838 7022
imp 7023 89
all 7024
imp 7025 89
imp 7026 89
imp 7020 7027
imp 7028 89
= 5036 6902
imp 7030 89
all 7031
imp 7032 89
+ 6907 135
= 838 7034
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
imp 7033 7039
imp 7040 89
imp 7029 7041
imp 7014 7042
imp 6999 7043
= 5055 1812
imp 7045 89
all 7046
imp 7047 89
* 678 838
s 7049
= 169 7050
imp 7051 89
all 7052
imp 7053 89
* 1 7050
+ 7055 17
= 1565 7056
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
imp 7054 7061
imp 7062 89
* 964 838
s 7064
= 7 7065
imp 7066 89
all 7067
imp 7068 89
* 1 7065
+ 7070 5
= 1565 7071
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
imp 7069 7076
imp 7077 89
* 965 838
s 7079
= 288 7080
imp 7081 89
all 7082
imp 7083 89
* 1 7080
+ 7085 18
= 1565 7086
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
imp 7084 7091
imp 7092 89
imp 7078 7093
imp 7063 7094
imp 7048 7095
all 7096
* 249 1565
s 7098
= 169 7099
imp 7100 89
all 7101
imp 7102 89
* 1 7099
+ 7104 17
= 1687 7105
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
imp 7103 7110
imp 7111 89
* 250 1565
s 7113
= 7 7114
imp 7115 89
all 7116
imp 7117 89
* 1 7114
+ 7119 5
= 1687 7120
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
imp 7118 7125
imp 7126 89
* 289 1565
s 7128
= 288 7129
imp 7130 89
all 7131
imp 7132 89
* 1 7129
+ 7134 18
= 1687 7135
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
imp 7133 7140
imp 7141 89
imp 7127 7142
imp 7112 7143
imp 2000 7144
all 7145
all 7146
spec 7147 17 1607
spec 7097 5 7148
spec 7044 1 7149
mp 1570 7150 1607
= 780 2005
imp 7152 89
all 7153
imp 7154 89
all 6954
s 1996
= 169 7157
imp 7158 89
all 7159
imp 7160 89
* 168 1565
s 7162
= 7 7163
imp 7164 89
all 7165
imp 7166 89
* 1 7163
+ 7168 5
= 1687 7169
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
imp 7167 7174
imp 7175 89
imp 7176 814
imp 7161 7177
all 7178
all 7179
= 677 3692
imp 7181 89
all 7182
imp 7183 89
* 676 262
s 7185
= 7 7186
imp 7187 89
all 7188
imp 7189 89
* 1 7186
+ 7191 5
= 627 7192
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
imp 7190 7197
imp 7198 89
= 7 7001
imp 7200 89
all 7201
imp 7202 89
+ 7006 5
= 838 7204
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
imp 7203 7209
imp 7210 89
imp 7199 7211
imp 7184 7212
imp 7180 7213
s 4426
= 169 7215
imp 7216 89
all 7217
imp 7218 89
* 168 1687
s 7220
= 7 7221
imp 7222 89
all 7223
imp 7224 89
* 1 7221
+ 7226 5
= 1773 7227
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
imp 7225 7232
imp 7233 89
imp 7234 847
imp 7219 7235
all 7236
all 7237
imp 643 6951
imp 6936 7239
imp 7238 7240
all 7241
* 168 1773
s 7243
= 7 7244
imp 7245 89
all 7246
imp 7247 89
* 1 7244
+ 7249 5
= 1995 7250
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
imp 7248 7255
imp 7256 89
imp 7257 6951
imp 626 7258
all 7259
all 7260
imp 814 7176
imp 855 7262
imp 7261 7263
all 7264
all 7265
* 168 1995
s 7267
= 7 7268
imp 7269 89
all 7270
imp 7271 89
* 1 7268
+ 7273 5
= 4356 7274
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
imp 7272 7279
imp 7280 89
= 1687 636
imp 7282 89
all 7283
imp 7284 89
imp 7285 89
imp 633 7286
imp 7287 89
imp 7281 7288
imp 626 7289
all 7290
all 7291
= 838 758
imp 7293 89
all 7294
imp 7295 89
imp 7296 89
imp 756 7297
imp 7298 89
imp 7299 7234
imp 855 7300
imp 7292 7301
all 7302
all 7303
all 7304
* 168 4356
s 7306
= 7 7307
imp 7308 89
all 7309
imp 7310 89
v n15
* 1 7307
+ 7313 5
= 7312 7314
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
imp 7311 7319
imp 7320 89
imp 7321 643
imp 626 7322
all 7323
all 7324
imp 862 7257
imp 855 7326
imp 7325 7327
all 7328
all 7329
all 7330
all 7331
v n16
= 7333 840
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
imp 837 7338
imp 7339 89
imp 7340 643
imp 626 7341
all 7342
all 7343
= 4356 636
imp 7345 89
all 7346
imp 7347 89
imp 7348 89
imp 633 7349
imp 7350 89
imp 862 7351
imp 855 7352
imp 7344 7353
all 7354
all 7355
all 7356
all 7357
all 7358
spec 871 634 1607
spec 7359 627 7360
spec 7332 127 7361
spec 7305 112 7362
spec 7266 1441 7363
spec 7242 17 7364
spec 7214 5 7365
mp 7156 7366 1607
= 780 250
imp 7368 89
all 7369
imp 7370 89
= 677 882
imp 7372 89
all 7373
imp 7374 89
imp 5184 1624
imp 7375 7376
spec 1637 5198 1638
spec 7377 1441 7378
spec 102 168 1607
mp 7371 7379 7380
mp 3289 7381 1607
mp 7155 7367 7382
mp 271 7383 1607
mp 6995 7151 7384
= 5000 3692
imp 7386 89
all 7387
imp 7388 89
* 882 262
s 7390
= 7 7391
imp 7392 89
all 7393
imp 7394 89
* 1 7391
+ 7396 5
= 627 7397
imp 7398 89
all 7399
imp 7400 89
imp 7401 89
imp 7395 7402
imp 7403 89
imp 7404 7029
imp 7389 7405
imp 7180 7406
spec 7242 168 7364
spec 7407 1 7408
mp 7156 7409 1607
mp 3289 7410 1607
mp 286 7411 1607
mp 6980 7385 7412
mp 6890 6965 7413
intro 7414
= 780 1565
imp 7416 89
all 7417
imp 7418 89
= 5000 6
imp 7420 89
all 7421
imp 7422 89
imp 1624 7423
spec 175 168 1607
spec 7424 838 7425
= 113 1565
imp 7427 89
all 7428
imp 7429 89
imp 4566 89
imp 7431 1624
imp 750 7432
spec 210 17 1607
spec 7433 838 7434
= 780 1566
imp 7436 89
all 7437
imp 7438 89
= 677 6
imp 7440 89
all 7441
imp 7442 89
imp 7443 750
spec 437 17 1607
spec 7444 838 7445
imp 7423 1624
spec 437 168 1607
spec 7447 1190 7448
mp 3289 7449 1607
mp 7439 7446 7450
mp 7430 7435 7451
mp 6875 7452 1607
mp 7419 7426 7453
mp 1570 7415 7454
mp 304 1607 7455
intro 7456
s 4264
+ 7458 1
s 3391
* 7460 262
s 7461
= 7459 7462
imp 7463 89
all 7464
imp 7465 89
* 1 7462
+ 7467 4264
= 627 7468
imp 7469 89
all 7470
imp 7471 89
imp 7472 89
imp 7466 7473
imp 7474 89
subst 3146 17 838 1607 3399
+ 5 17
s 7477
+ 7478 1
s 3692
* 7480 262
s 7481
= 7479 7482
imp 7483 89
all 7484
imp 7485 89
* 1 7482
+ 7487 7477
= 627 7488
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
imp 7486 7493
imp 7494 89
* 1566 127
s 7496
= 169 7497
imp 7498 89
all 7499
imp 7500 89
* 1 7497
+ 7502 17
= 262 7503
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
imp 7501 7508
imp 7509 89
= 1696 7497
imp 7511 89
all 7512
imp 7513 89
+ 7502 627
= 262 7515
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
imp 7514 7520
imp 7521 89
* 1727 262
s 7523
= 1927 7524
imp 7525 89
all 7526
imp 7527 89
* 1 7524
+ 7529 634
= 627 7530
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
imp 7528 7535
imp 7536 89
= 7 7524
imp 7538 89
all 7539
imp 7540 89
+ 7529 5
= 627 7542
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
imp 7541 7547
imp 7548 89
imp 7549 4263
imp 7537 7550
* 1812 627
s 7552
= 169 7553
imp 7554 89
all 7555
imp 7556 89
* 1 7553
+ 7558 17
= 634 7559
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
imp 7557 7564
imp 7565 89
= 7 7553
imp 7567 89
all 7568
imp 7569 89
+ 7558 5
= 634 7571
imp 7572 89
all 7573
imp 7574 89
imp 7575 89
imp 7570 7576
imp 7577 89
imp 7578 104
imp 7566 7579
all 7580
= 7 6982
imp 7582 89
all 7583
imp 7584 89
+ 6987 5
= 805 7586
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
imp 7585 7591
imp 7592 89
imp 7593 104
imp 6995 7594
all 7595
all 7596
= 838 264
imp 7598 89
all 7599
imp 7600 89
imp 7601 89
imp 261 7602
imp 7603 89
= 838 732
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
imp 731 7609
imp 7610 89
imp 7611 104
imp 7604 7612
all 7613
all 7614
all 7615
spec 745 127 1607
spec 7616 112 7617
spec 7597 838 7618
spec 7581 262 7619
spec 7551 5 7620
* 1566 634
s 7622
= 1696 7623
imp 7624 89
all 7625
imp 7626 89
* 1 7623
+ 7628 627
= 805 7629
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
imp 7627 7634
imp 7635 89
= 5216 2005
imp 7637 89
all 7638
imp 7639 89
= 5250 3692
imp 7641 89
all 7642
imp 7643 89
* 1727 805
s 7645
= 7 7646
imp 7647 89
all 7648
imp 7649 89
* 1 7646
+ 7651 5
= 838 7652
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
imp 7650 7657
imp 7658 89
imp 7659 7549
imp 7644 7660
spec 6954 838 1607
spec 7661 262 7662
= 5250 1727
imp 7664 89
all 7665
imp 7666 89
imp 5258 5258
imp 7667 7668
+ 1812 1
= 7670 17
imp 7671 89
all 7672
imp 7673 89
= 7670 5
imp 7675 89
all 7676
imp 7677 89
imp 108 7678
imp 7674 7679
all 7680
spec 125 1190 1607
spec 7681 1190 7682
spec 7669 1441 7683
spec 92 1190 1607
mp 5247 7684 7685
spec 102 1190 1607
mp 7640 7686 7687
mp 7640 7663 7688
mp 7636 7689 1607
mp 7522 7621 7690
* 6 262
s 7692
= 780 7693
imp 7694 89
all 7695
imp 7696 89
* 1 7693
+ 7698 112
= 627 7699
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
imp 7697 7704
imp 7705 89
subst 7706 17 838 1607 1607
mp 7510 7691 7707
+ 634 5
s 7709
+ 7710 1
= 7711 7482
imp 7712 89
all 7713
imp 7714 89
+ 7487 7709
= 627 7716
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
imp 7715 7721
imp 7722 89
* 2005 127
s 7724
= 7 7725
imp 7726 89
all 7727
imp 7728 89
* 1 7725
+ 7730 5
= 262 7731
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
imp 7729 7736
imp 7737 89
= 5203 7725
imp 7739 89
all 7740
imp 7741 89
+ 7730 838
= 262 7743
imp 7744 89
all 7745
imp 7746 89
imp 7747 89
imp 7742 7748
imp 7749 89
* 3692 262
s 7751
= 5216 7752
imp 7753 89
all 7754
imp 7755 89
* 1 7752
+ 7757 1565
= 627 7758
imp 7759 89
all 7760
imp 7761 89
imp 7762 89
imp 7756 7763
imp 7764 89
= 7 7752
imp 7766 89
all 7767
imp 7768 89
+ 7757 5
= 627 7770
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
imp 7769 7775
imp 7776 89
= 838 1
imp 7777 7778
imp 7765 7779
* 5109 627
s 7781
= 169 7782
imp 7783 89
all 7784
imp 7785 89
* 1 7782
+ 7787 17
= 634 7788
imp 7789 89
all 7790
imp 7791 89
imp 7792 89
imp 7786 7793
imp 7794 89
= 7 7782
imp 7796 89
all 7797
imp 7798 89
+ 7787 5
= 634 7800
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
imp 7799 7805
imp 7806 89
imp 7807 104
imp 7795 7808
all 7809
spec 7597 1190 7618
spec 7810 805 7811
spec 7780 1 7812
* 2005 634
s 7814
= 5203 7815
imp 7816 89
all 7817
imp 7818 89
* 1 7815
+ 7820 838
= 805 7821
imp 7822 89
all 7823
imp 7824 89
imp 7825 89
imp 7819 7826
imp 7827 89
+ 2005 1
= 7829 2005
imp 7830 89
all 7831
imp 7832 89
+ 3692 1
= 7834 3692
imp 7835 89
all 7836
imp 7837 89
* 3692 805
s 7839
= 7 7840
imp 7841 89
all 7842
imp 7843 89
* 1 7840
+ 7845 5
= 838 7846
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
imp 7844 7851
imp 7852 89
imp 7853 7777
imp 7838 7854
spec 6954 1190 1607
spec 7855 805 7856
spec 92 1441 1607
mp 7833 7857 7858
mp 7828 7859 1607
mp 7750 7813 7860
* 3391 262
s 7862
= 169 7863
imp 7864 89
all 7865
imp 7866 89
* 1 7863
+ 7868 17
= 627 7869
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
imp 7867 7874
imp 7875 89
subst 7876 17 838 1607 1607
mp 7738 7861 7877
subst 7723 805 1 7878 1607
subst 7495 262 5 7708 7879
subst 7475 838 17 7476 7880
mp 304 1607 7881
intro 7882
mp 6875 7457 7883
intro 7884
dne 7885
intro 7886
intro 7887
intro 7888
gen 7889
gen 7890
gen 7891
mp 3293 1607 7892
mp 6171 7893 1607
intro 7894
mp 6174 6873 7895
intro 7896
mp 6177 6819 7897
intro 7898
mp 6180 6773 7899
intro 7900
mp 6771 6772 7901
intro 7902
intro 7903
mp 6586 1607 1607
intro 7905
intro 7906
mp 6588 1607 7907
intro 7908
dne 7909
mp 6586 7904 7910
intro 7911
mp 6171 1607 1607
intro 7913
intro 7914
mp 6588 1607 7915
intro 7916
dne 7917
mp 6171 7912 7918
intro 7919
mp 6589 7920 1607
mp 6718 1607 7921
intro 7922
gen 7923
mp 6591 1607 7924
intro 7925
dne 7926
mp 6680 1607 7927
intro 7928
gen 7929
mp 6594 6650 7930
intro 7931
dne 7932
mp 6186 6578 7933
intro 7934
mp 6189 6229 7935
intro 7936
mp 6228 1607 7937
intro 7938
gen 7939
mp 4717 4731 7940
intro 7941
dne 7942
intro 7943
mp 897 1607 1607
intro 7945
intro 7946
mp 899 1607 7947
intro 7948
dne 7949
mp 897 7944 7950
intro 7951
mp 881 1607 1607
intro 7953
intro 7954
mp 899 1607 7955
intro 7956
dne 7957
mp 881 7952 7958
intro 7959
mp 900 1607 1607
intro 7961
intro 7962
mp 902 1607 7963
intro 7964
dne 7965
mp 900 7960 7966
intro 7967
mp 902 1607 5650
intro 7969
dne 7970
mp 248 7968 7971
intro 7972
mp 903 1607 1607
intro 7974
intro 7975
mp 905 1607 7976
intro 7977
dne 7978
mp 903 7973 7979
intro 7980
mp 905 1607 5666
intro 7982
dne 7983
mp 231 7981 7984
intro 7985
mp 906 7986 1607
mp 6192 1607 7987
intro 7988
gen 7989
mp 908 1607 7990
intro 7991
dne 7992
mp 6156 1607 7993
intro 7994
gen 7995
mp 911 1607 7996
intro 7997
dne 7998
intro 7999
gen 8000
gen 8001
mp 1004 6123 8002
intro 8003
imp 7593 89
all 8005
imp 847 89
all 8007
imp 8008 89
= 1565 388
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
imp 377 8014
imp 8015 89
imp 8016 89
all 8017
imp 8018 89
all 8019
spec 405 627 1607
spec 8020 262 8021
spec 8009 5 8022
= 7 514
imp 8024 89
all 8025
imp 8026 89
+ 6324 5
= 627 8028
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
imp 8027 8033
imp 8034 89
= 169 6385
imp 8036 89
all 8037
imp 8038 89
+ 6390 17
= 634 8040
imp 8041 89
all 8042
imp 8043 89
imp 8044 89
imp 8039 8045
imp 8046 89
= 7 6385
imp 8048 89
all 8049
imp 8050 89
+ 6390 5
= 634 8052
imp 8053 89
all 8054
imp 8055 89
imp 8056 89
imp 8051 8057
imp 8058 89
imp 8059 104
imp 8047 8060
= 7 6437
imp 8062 89
all 8063
imp 8064 89
+ 6442 5
= 805 8066
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
imp 8065 8071
imp 8072 89
imp 8073 104
imp 6450 8074
all 8075
= 7 6486
imp 8077 89
all 8078
imp 8079 89
+ 6491 5
= 838 8081
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
imp 8080 8086
imp 8087 89
imp 8088 104
imp 6499 8089
all 8090
all 8091
= 1565 264
imp 8093 89
all 8094
imp 8095 89
imp 8096 89
imp 261 8097
imp 8098 89
= 1565 732
imp 8100 89
all 8101
imp 8102 89
imp 8103 89
imp 731 8104
imp 8105 89
imp 8106 104
imp 8099 8107
all 8108
all 8109
all 8110
spec 745 262 1607
spec 8111 127 8112
spec 8092 17 8113
spec 8076 1 8114
spec 8061 5 8115
= 780 127
imp 8117 89
all 8118
imp 8119 89
= 677 262
imp 8121 89
all 8122
imp 8123 89
imp 7211 8059
imp 8124 8125
imp 6951 814
imp 798 8127
all 8128
spec 8129 17 1607
spec 8126 1 8130
mp 8120 8131 1607
mp 7593 8132 1607
mp 8035 8116 8133
mp 6332 8134 1607
subst 7211 1 5 8135 1607
mp 6995 1607 8136
intro 8137
gen 8138
mp 8006 8023 8139
intro 8140
dne 8141
intro 8142
intro 8143
intro 8144
gen 8145
gen 8146
gen 8147
gen 8148
gen 8149
gen 8150
gen 8151
mp 872 8004 8152
intro 8153
imp 494 453
imp 414 8155
all 8156
+ 262 17
+ 8158 1
= 8159 5
imp 8160 89
all 8161
imp 8162 89
imp 8163 89
imp 8157 8164
imp 8165 89
imp 8166 89
imp 414 8167
imp 8168 89
imp 8169 89
all 8170
+ 3793 1
= 8172 5
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
imp 456 8177
imp 8178 89
imp 8179 89
imp 414 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
spec 466 113 1607
spec 8185 5 8186
= 169 634
imp 8188 89
all 8189
imp 8190 89
imp 8191 6611
all 8192
all 8193
imp 8194 89
imp 1257 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
all 8201
imp 8202 89
imp 814 765
imp 798 8204
all 8205
all 8206
imp 8207 89
all 8208
= 8 262
imp 8210 89
all 8211
imp 8212 89
imp 8213 453
imp 414 8214
all 8215
imp 847 765
imp 8191 8217
all 8218
all 8219
imp 8220 89
all 8221
imp 8222 89
imp 2557 8223
imp 8216 8224
imp 414 8225
+ 634 1
= 8227 5
imp 8228 89
all 8229
imp 8230 89
imp 6951 765
imp 626 8232
all 8233
all 8234
imp 8235 89
all 8236
imp 8237 89
imp 8231 8238
imp 456 8239
imp 414 8240
all 8241
= 6538 5
imp 8243 89
all 8244
imp 8245 89
imp 7288 765
imp 626 8247
all 8248
all 8249
imp 8250 89
all 8251
imp 8252 89
imp 8246 8253
imp 456 8254
imp 414 8255
all 8256
all 8257
spec 778 127 1607
spec 8258 112 8259
spec 8242 17 8260
spec 8226 1 8261
mp 414 8262 1607
mp 8157 8263 1607
= 2187 8158
imp 8265 89
all 8266
imp 8267 89
= 2549 3793
imp 8269 89
all 8270
imp 8271 89
imp 8176 2557
imp 8272 8273
= 8227 17
imp 8275 89
all 8276
imp 8277 89
imp 108 8231
imp 8278 8279
all 8280
spec 125 127 1607
spec 8281 2845 8282
spec 8274 1 8283
= 2845 2845
spec 8266 5 1607
refl 2845
law 8287
mp 8285 8286 8288
intro 8289
mp 8268 8284 8290
mp 8163 8291 1607
mp 2191 8264 8292
= 169 805
imp 8294 89
all 8295
imp 8296 89
imp 6951 395
imp 8297 8298
all 8299
all 8300
imp 8301 89
imp 1398 8302
imp 8303 89
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
all 8308
imp 8309 89
* 678 112
s 8311
= 677 8312
imp 8313 89
all 8314
imp 8315 89
* 1 8312
+ 8317 127
= 5 8318
imp 8319 89
all 8320
imp 8321 89
imp 8322 89
imp 8316 8323
imp 8324 89
= 7 511
imp 8326 89
all 8327
imp 8328 89
* 1 511
+ 8330 5
= 127 8331
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
imp 8329 8336
imp 8337 89
= 112 8331
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
imp 8329 8343
imp 8344 89
imp 8338 8345
imp 8191 8346
all 8347
all 8348
imp 8349 89
imp 8325 8350
imp 8351 89
imp 8352 89
all 8353
imp 8213 546
imp 414 8355
all 8356
= 8 627
imp 8358 89
all 8359
imp 8360 89
imp 8361 612
imp 414 8362
all 8363
* 1159 127
s 8365
= 169 8366
imp 8367 89
all 8368
imp 8369 89
* 1 8366
+ 8371 17
= 5 8372
imp 8373 89
all 8374
imp 8375 89
imp 8376 89
imp 8370 8377
imp 8378 89
= 262 636
imp 8380 89
all 8381
imp 8382 89
imp 8383 89
imp 633 8384
imp 8385 89
imp 8386 650
imp 8297 8387
all 8388
all 8389
imp 8390 89
imp 8379 8391
imp 8392 89
imp 8393 89
all 8394
imp 8395 89
imp 449 8396
imp 8364 8397
imp 608 8398
imp 449 498
imp 414 8400
all 8401
= 5 6325
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
imp 6323 8407
imp 8408 89
= 627 807
imp 8410 89
all 8411
imp 8412 89
imp 8413 89
imp 804 8414
imp 8415 89
= 112 807
imp 8417 89
all 8418
imp 8419 89
imp 8420 89
imp 804 8421
imp 8422 89
imp 8416 8423
imp 626 8424
all 8425
all 8426
imp 8427 89
imp 8409 8428
imp 8429 89
imp 8430 89
all 8431
imp 8432 89
imp 494 8433
imp 8402 8434
imp 490 8435
all 8436
spec 666 1 1607
spec 665 5 8438
spec 8437 112 8439
spec 8399 17 8440
mp 410 8441 1607
mp 8357 8442 1607
= 8172 17
imp 8444 89
all 8445
imp 8446 89
= 113 3793
imp 8448 89
all 8449
imp 8450 89
+ 634 127
= 128 8452
imp 8453 89
all 8454
imp 8455 89
+ 8452 1
= 8457 5
imp 8458 89
all 8459
imp 8460 89
imp 8461 750
imp 8456 8462
all 2548
spec 125 17 1607
spec 8464 8158 8465
spec 8463 5 8466
= 3064 8158
spec 8449 262 1607
spec 2906 262 2907
mp 8468 8469 8470
intro 8471
mp 8451 8467 8472
mp 8447 8473 1607
mp 117 8443 8474
= 169 838
imp 8476 89
all 8477
imp 8478 89
imp 7176 395
imp 8479 8480
all 8481
all 8482
imp 8483 89
imp 3777 8484
imp 8485 89
imp 8486 89
all 8487
imp 8488 89
imp 8489 89
all 8490
imp 8491 89
spec 8490 1 1607
imp 847 8345
imp 8191 8494
all 8495
all 8496
imp 8497 89
imp 8325 8498
imp 8499 89
spec 8305 17 1607
mp 8325 1607 1607
= 780 805
imp 8503 89
all 8504
imp 8505 89
= 262 5456
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
imp 5455 8511
imp 8512 89
= 127 5456
imp 8514 89
all 8515
imp 8516 89
imp 8517 89
imp 5455 8518
imp 8519 89
imp 8513 8520
imp 8506 8521
= 262 807
imp 8523 89
all 8524
imp 8525 89
imp 8526 89
imp 804 8527
imp 8528 89
imp 8416 8529
imp 8479 8530
all 8531
spec 8532 5 1607
spec 8522 1 8533
mp 8191 8534 1607
= 7 5115
imp 8536 89
all 8537
imp 8538 89
+ 5120 5
= 1565 8540
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
imp 8539 8545
imp 8546 89
imp 8547 8513
imp 8506 8548
imp 7176 8416
imp 8479 8550
all 8551
spec 8552 5 1607
spec 8549 1 8553
mp 8191 8554 1607
mp 847 8555 1607
mp 8338 8535 8556
intro 8557
intro 8558
gen 8559
gen 8560
mp 8497 8502 8561
intro 8562
mp 8500 8501 8563
intro 8564
mp 8307 8493 8565
intro 8566
intro 8567
mp 8349 1607 1607
intro 8569
intro 8570
mp 8351 1607 8571
intro 8572
dne 8573
mp 8349 8568 8574
intro 8575
intro 8502
intro 8577
mp 8351 1607 8578
intro 8579
dne 8580
mp 8325 8576 8581
intro 8582
mp 8352 8583 1607
mp 8492 1607 8584
intro 8585
gen 8586
mp 8354 8475 8587
intro 8588
dne 8589
mp 8310 1607 8590
intro 8591
gen 8592
mp 8209 8293 8593
intro 8594
dne 8595
intro 8596
mp 8163 1607 1607
intro 8598
intro 8599
mp 8165 1607 8600
intro 8601
dne 8602
mp 8163 8597 8603
intro 8604
mp 8157 1607 1607
intro 8606
intro 8607
mp 8165 1607 8608
intro 8609
dne 8610
mp 8157 8605 8611
intro 8612
mp 8166 1607 1607
intro 8614
intro 8615
mp 8168 1607 8616
intro 8617
dne 8618
mp 8166 8613 8619
intro 8620
mp 414 1607 1607
intro 8622
intro 8623
mp 8168 1607 8624
intro 8625
dne 8626
mp 414 8621 8627
intro 8628
mp 8169 8629 1607
mp 8203 1607 8630
intro 8631
gen 8632
mp 8171 8187 8633
intro 8634
dne 8635
gen 8636
gen 8637
gen 8638
gen 8639
mp 831 8154 8640
intro 8641
= 169 127
imp 8643 89
all 8644
imp 8645 89
imp 814 8345
imp 8646 8647
all 8648
all 8649
imp 8650 89
all 8651
imp 8652 89
imp 449 8653
all 8654
= 25 17
imp 8656 89
all 8657
imp 8658 89
spec 8654 5 1607
spec 92 5 1607
mp 8659 8660 8661
intro 8662
= 169 676
imp 8664 89
all 8665
imp 8666 89
imp 8667 8647
all 8668
all 8669
imp 8670 89
all 8671
imp 8672 89
imp 553 8673
imp 8654 8674
all 8675
= 2 17
imp 8677 89
all 8678
imp 8679 89
= 169 0
imp 8681 89
all 8682
imp 8683 89
imp 8684 766
all 8685
all 8686
imp 8687 89
all 8688
imp 8689 89
imp 8680 8690
ind 8654
= 627 8331
imp 8693 89
all 8694
imp 8695 89
imp 8696 89
imp 8329 8697
imp 8698 89
= 0 388
imp 8700 89
all 8701
imp 8702 89
imp 8703 89
imp 377 8704
imp 8705 89
imp 8699 8706
imp 8684 8707
all 8708
all 8709
spec 8688 0 1607
= 169 17
imp 8712 89
all 8713
imp 8714 89
spec 181 5 1607
= 780 0
imp 8717 89
all 8718
imp 8719 89
imp 97 1616
imp 8720 8721
all 1626
spec 125 6 1607
spec 8723 0 8724
spec 8722 5 8725
mp 8684 8726 1607
spec 97 5 1607
mp 8680 8727 8728
mp 8715 8716 8729
intro 8730
dne 8731
intro 8732
intro 8733
gen 8734
gen 8735
mp 8710 8711 8736
intro 8737
intro 8738
mp 8691 8692 8739
mp 449 1607 1607
= 169 678
imp 8742 89
all 8743
imp 8744 89
imp 847 650
imp 8745 8746
all 8747
all 8748
imp 8749 89
all 8750
imp 8751 89
imp 5463 89
all 8753
imp 814 89
all 8755
imp 8756 89
= 838 388
imp 8758 89
all 8759
imp 8760 89
imp 8761 89
imp 377 8762
imp 8763 89
imp 8764 89
all 8765
imp 8766 89
all 8767
spec 405 262 1607
spec 8768 127 8769
spec 8757 5 8770
= 169 1159
imp 8772 89
all 8773
imp 8774 89
imp 6951 8423
imp 8775 8776
all 8777
all 8778
imp 8779 89
all 8780
imp 8781 89
= 169 7186
imp 8783 89
all 8784
imp 8785 89
+ 7191 17
= 5 8787
imp 8788 89
all 8789
imp 8790 89
imp 8791 89
imp 8786 8792
imp 8793 89
imp 8529 8423
imp 798 8795
all 8796
all 8797
imp 8798 89
imp 8794 8799
imp 8800 89
imp 8801 89
all 8802
= 216 262
imp 8804 89
all 8805
imp 8806 89
= 59 627
imp 8808 89
all 8809
imp 8810 89
imp 8213 8811
imp 414 8812
all 8813
* 678 627
s 8815
= 169 8816
imp 8817 89
all 8818
imp 8819 89
* 1 8816
+ 8821 17
= 5 8822
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
imp 8820 8827
imp 8828 89
= 627 840
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
imp 837 8834
imp 8835 89
= 112 840
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
imp 837 8841
imp 8842 89
imp 8836 8843
imp 8191 8844
all 8845
all 8846
imp 8847 89
imp 8829 8848
imp 8849 89
imp 8850 89
all 8851
imp 8852 89
imp 8213 8853
imp 8814 8854
imp 8807 8855
= 216 627
imp 8857 89
all 8858
imp 8859 89
= 59 634
imp 8861 89
all 8862
imp 8863 89
imp 449 8864
imp 414 8865
all 8866
= 5 6988
imp 8868 89
all 8869
imp 8870 89
imp 8871 89
imp 6986 8872
imp 8873 89
= 634 6944
imp 8875 89
all 8876
imp 8877 89
imp 8878 89
imp 6942 8879
imp 8880 89
= 112 6944
imp 8882 89
all 8883
imp 8884 89
imp 8885 89
imp 6942 8886
imp 8887 89
imp 8881 8888
imp 626 8889
all 8890
all 8891
imp 8892 89
imp 8874 8893
imp 8894 89
imp 8895 89
all 8896
imp 8897 89
imp 8361 8898
imp 8867 8899
imp 8860 8900
all 8901
= 805 636
imp 8903 89
all 8904
imp 8905 89
imp 8906 89
imp 633 8907
imp 8908 89
imp 8909 650
imp 626 8910
all 8911
all 8912
imp 8913 89
imp 622 8914
imp 8915 89
imp 8916 89
all 8917
imp 8918 89
imp 449 8919
imp 615 8920
imp 608 8921
all 8922
all 8923
spec 666 5 1607
spec 8924 112 8925
spec 8902 17 8926
spec 8856 1 8927
mp 490 8928 1607
= 8 634
imp 8930 89
all 8931
imp 8932 89
imp 8933 8811
imp 414 8934
spec 8935 1 1607
mp 414 8936 1607
= 128 627
imp 8938 89
all 8939
imp 8940 89
= 25 262
imp 8942 89
all 8943
imp 8944 89
imp 2191 108
imp 8945 8946
spec 125 1 1607
spec 124 112 8948
spec 8947 262 8949
mp 494 8950 1607
mp 8941 8951 1607
mp 8361 8937 8952
intro 8953
intro 8954
gen 8955
mp 501 8929 8956
= 8227 127
imp 8958 89
all 8959
imp 8960 89
= 25 805
imp 8962 89
all 8963
imp 8964 89
imp 8246 108
imp 8965 8966
spec 124 627 8948
spec 8967 112 8968
= 7 5006
imp 8970 89
all 8971
imp 8972 89
+ 5011 5
= 805 8974
imp 8975 89
all 8976
imp 8977 89
imp 8978 89
imp 8973 8979
imp 8980 89
= 8 805
imp 8982 89
all 8983
imp 8984 89
imp 8981 8985
= 8 838
imp 8987 89
all 8988
imp 8989 89
imp 847 8990
all 8991
= 8 1565
imp 8993 89
all 8994
imp 8995 89
imp 8016 8996
all 8997
all 8998
spec 671 627 1607
spec 8999 262 9000
spec 8992 17 9001
spec 8986 1 9002
mp 5463 9003 1607
mp 8933 8969 9004
mp 8961 9005 1607
mp 494 8957 9006
= 169 873
imp 9008 89
all 9009
imp 9010 89
imp 7176 8843
imp 9011 9012
all 9013
all 9014
imp 9015 89
all 9016
imp 9017 89
spec 9016 1 1607
= 5 262
imp 9020 89
= 780 634
imp 9022 89
all 9023
imp 9024 89
= 627 8081
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
imp 8080 9030
imp 9031 89
= 127 8081
imp 9033 89
all 9034
imp 9035 89
imp 9036 89
imp 8080 9037
imp 9038 89
imp 9032 9039
imp 9025 9040
= 262 6944
imp 9042 89
all 9043
imp 9044 89
imp 9045 89
imp 6942 9046
imp 9047 89
imp 8881 9048
imp 8297 9049
all 9050
spec 9051 5 1607
spec 9041 1 9052
mp 798 9053 1607
= 7 7099
imp 9055 89
all 9056
imp 9057 89
+ 7104 5
= 1687 9059
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
imp 9058 9064
imp 9065 89
imp 9066 9032
imp 9025 9067
imp 7234 8881
imp 8297 9069
all 9070
spec 9071 5 1607
spec 9068 1 9072
mp 798 9073 1607
mp 6951 9074 1607
mp 8529 9054 9075
intro 9076
= 25 627
imp 9078 89
all 9079
imp 9080 89
imp 2392 89
imp 9082 1616
imp 121 9083
spec 210 5 1607
spec 9084 262 9085
= 780 6
imp 9087 89
all 9088
imp 9089 89
imp 9090 121
spec 437 5 1607
spec 9091 262 9092
mp 8775 9093 1607
mp 9081 9086 9094
mp 9021 9095 1607
mp 798 9077 9096
mp 8423 1607 9097
intro 9098
* 6 805
s 9100
= 169 9101
imp 9102 89
all 9103
imp 9104 89
* 1 9101
+ 9106 17
= 127 9107
imp 9108 89
all 9109
imp 9110 89
imp 9111 89
imp 9105 9112
imp 9113 89
subst 3585 5 262 1607 3617
* 1159 838
s 9116
= 7 9117
imp 9118 89
all 9119
imp 9120 89
* 1 9117
+ 9122 5
= 1565 9123
imp 9124 89
all 9125
imp 9126 89
imp 9127 89
imp 9121 9128
imp 9129 89
* 873 805
s 9131
= 7 9132
imp 9133 89
all 9134
imp 9135 89
* 1 9132
+ 9137 5
= 127 9138
imp 9139 89
all 9140
imp 9141 89
imp 9142 89
imp 9136 9143
imp 9144 89
= 677 9117
imp 9146 89
all 9147
imp 9148 89
+ 9122 127
= 1565 9150
imp 9151 89
all 9152
imp 9153 89
imp 9154 89
imp 9149 9155
imp 9156 89
* 873 1565
s 9158
= 1386 9159
imp 9160 89
all 9161
imp 9162 89
* 1 9159
+ 9164 262
= 1687 9165
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
imp 9163 9170
imp 9171 89
= 7 9159
imp 9173 89
all 9174
imp 9175 89
+ 9164 5
= 1687 9177
imp 9178 89
all 9179
imp 9180 89
imp 9181 89
imp 9176 9182
imp 9183 89
imp 9184 4353
imp 9172 9185
* 951 1687
s 9187
= 169 9188
imp 9189 89
all 9190
imp 9191 89
* 1 9188
+ 9193 17
= 1773 9194
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
imp 9192 9199
imp 9200 89
= 7 9188
imp 9202 89
all 9203
imp 9204 89
+ 9193 5
= 1773 9206
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
imp 9205 9211
imp 9212 89
imp 9213 104
imp 9201 9214
all 9215
* 249 1773
s 9217
= 169 9218
imp 9219 89
all 9220
imp 9221 89
* 1 9218
+ 9223 17
= 1995 9224
imp 9225 89
all 9226
imp 9227 89
imp 9228 89
imp 9222 9229
imp 9230 89
= 7 9218
imp 9232 89
all 9233
imp 9234 89
+ 9223 5
= 1995 9236
imp 9237 89
all 9238
imp 9239 89
imp 9240 89
imp 9235 9241
imp 9242 89
imp 9243 104
imp 9231 9244
all 9245
all 9246
= 4356 264
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
imp 261 9252
imp 9253 89
= 4356 732
imp 9255 89
all 9256
imp 9257 89
imp 9258 89
imp 731 9259
imp 9260 89
imp 9261 104
imp 9254 9262
all 9263
all 9264
all 9265
spec 745 838 1607
spec 9266 805 9267
spec 9247 262 9268
spec 9216 112 9269
spec 9186 1 9270
mp 9157 9271 1607
mp 9130 9272 1607
subst 9145 112 1 9273 1607
intro 9274
* 6 1565
s 9276
= 169 9277
imp 9278 89
all 9279
imp 9280 89
* 1 9277
+ 9282 17
= 1687 9283
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
imp 9281 9288
imp 9289 89
= 1 627
refl 262
law 9292
subst 9291 262 5 9115 9293
subst 9290 5 262 9294 1607
mp 9130 9275 9295
subst 9114 262 5 9115 9296
mp 8423 1607 9297
intro 9298
mp 9021 9099 9299
intro 9300
dne 9301
intro 9302
intro 9303
gen 9304
gen 9305
mp 8779 9019 9306
intro 9307
intro 9308
mp 8798 1607 1607
intro 9310
intro 9311
mp 8800 1607 9312
intro 9313
dne 9314
mp 8798 9309 9315
intro 9316
mp 8794 1607 1607
intro 9318
intro 9319
mp 8800 1607 9320
intro 9321
dne 9322
mp 8794 9317 9323
intro 9324
mp 8801 9325 1607
mp 9018 1607 9326
intro 9327
gen 9328
mp 8803 9007 9329
intro 9330
dne 9331
mp 8782 1607 9332
intro 9333
gen 9334
mp 8754 8771 9335
intro 9336
dne 9337
mp 8752 1607 9338
intro 9339
gen 9340
mp 8652 8741 9341
intro 9342
dne 9343
intro 9344
= 25 168
imp 9346 89
all 9347
imp 9348 89
imp 186 108
imp 9349 9350
spec 124 193 8948
spec 9351 17 9352
spec 102 1 1607
mp 102 9353 9354
mp 553 9355 1607
mp 449 9345 9356
intro 9357
intro 9358
gen 9359
mp 8676 8740 9360
mp 8655 8663 9361
intro 9362
intro 9363
intro 9364
gen 9365
gen 9366
gen 9367
gen 9368
mp 779 8642 9369
intro 9370
+ 585 5
= 9372 262
imp 9373 89
all 9374
imp 9375 89
imp 9376 89
imp 731 9377
imp 9378 89
+ 585 17
= 9380 262
imp 9381 89
all 9382
imp 9383 89
imp 9384 89
imp 261 9385
imp 9386 89
= 780 7186
imp 9388 89
all 9389
imp 9390 89
* 7186 1
+ 9392 112
= 9393 627
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
imp 9391 9398
imp 9399 89
+ 9392 5
= 9401 627
imp 9402 89
all 9403
imp 9404 89
imp 9405 89
imp 7190 9406
imp 9407 89
imp 9408 2392
imp 9400 9409
* 8816 1
+ 9411 17
= 9412 634
imp 9413 89
all 9414
imp 9415 89
imp 9416 89
imp 8820 9417
imp 9418 89
= 7 8816
imp 9420 89
all 9421
imp 9422 89
+ 9411 5
= 9424 634
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
imp 9423 9429
imp 9430 89
imp 9431 104
imp 9419 9432
all 9433
= 702 805
imp 9435 89
all 9436
imp 9437 89
imp 9438 89
imp 701 9439
imp 9440 89
= 359 805
imp 9442 89
all 9443
imp 9444 89
imp 9445 89
imp 357 9446
imp 9447 89
imp 9448 104
imp 9441 9449
all 9450
all 9451
spec 721 127 1607
spec 9452 372 9453
spec 9434 5 9454
spec 9410 1 9455
imp 7199 9408
* 629 1
+ 9458 5
= 9459 634
imp 9460 89
all 9461
imp 9462 89
imp 9463 89
imp 633 9464
imp 9465 89
imp 643 9466
all 9467
= 805 388
imp 9469 89
all 9470
imp 9471 89
imp 9472 89
imp 377 9473
imp 9474 89
= 379 805
imp 9476 89
all 9477
imp 9478 89
imp 9479 89
imp 377 9480
imp 9481 89
imp 9475 9482
all 9483
all 9484
spec 726 127 1607
spec 9485 112 9486
spec 9468 17 9487
spec 9457 5 9488
mp 271 9489 1607
mp 9387 9456 9490
spec 9457 1 9488
mp 739 9492 1607
mp 9379 9491 9493
intro 9494
intro 9495
gen 9496
gen 9497
gen 9498
gen 9499
gen 9500
mp 746 9371 9501
intro 9502
mp 377 1607 1607
intro 9504
intro 9505
mp 394 1607 9506
intro 9507
dne 9508
mp 377 1607 9509
mp 392 1607 1607
intro 9511
intro 9512
mp 394 1607 9513
intro 9514
dne 9515
spec 9382 1 1607
* 257 5
+ 9518 17
= 9519 1
subst 4266 127 388 1607 4268
= 9519 42
= 585 263
spec 66 373 1607
spec 9523 1 9524
refl 379
law 9526
subst 9522 378 387 9525 9527
subst 9520 388 127 9521 9528
mp 380 9517 9529
intro 9530
mp 9384 1607 9531
intro 9532
gen 9533
mp 391 9516 9534
intro 9535
dne 9536
mp 383 9510 9537
intro 9538
intro 9539
gen 9540
gen 9541
gen 9542
gen 9543
mp 727 9503 9544
intro 9545
imp 688 89
all 9547
+ 683 17
= 684 9549
= 3022 2905
imp 9551 4261
= 2835 13
= 262 5
imp 9553 9554
all 9555
spec 46 112 1607
spec 9556 17 9557
spec 9552 683 9558
+ 4701 127
= 9560 1
* 678 1
+ 9562 112
+ 4701 112
= 9563 9564
imp 449 2392
imp 121 9566
spec 214 5 1607
spec 9567 1 9568
= 780 678
imp 9570 89
all 9571
imp 9572 89
= 677 1159
imp 9574 89
all 9575
imp 9576 89
+ 921 112
= 9578 627
+ 9562 127
= 9580 627
imp 9581 204
imp 9579 9582
imp 9577 9583
= 1386 873
imp 9585 89
all 9586
imp 9587 89
+ 1160 127
= 9589 634
* 1159 1
+ 9591 262
= 9592 634
imp 9593 204
imp 9590 9594
imp 9588 9595
all 9596
= 1696 951
imp 9598 89
all 9599
imp 9600 89
+ 1649 262
= 9602 805
* 873 1
+ 9604 17
= 9605 805
imp 9606 204
imp 9603 9607
imp 9601 9608
all 9609
all 9610
= 677 1190
imp 9612 89
all 9613
imp 9614 89
+ 1697 112
= 9616 838
* 951 1
+ 9618 17
= 9619 838
imp 9620 204
imp 9617 9621
imp 9615 9622
all 9623
all 9624
all 9625
= 684 1565
= 687 1565
imp 9628 204
imp 9627 9629
imp 682 9630
all 9631
all 9632
all 9633
all 9634
spec 696 262 1607
spec 9635 127 9636
spec 9626 17 9637
spec 9611 112 9638
spec 9597 1 9639
spec 9584 5 9640
mp 9573 9641 1607
mp 688 9642 1607
mp 685 9643 1607
mp 108 9569 9644
= 1386 1159
imp 9646 89
all 9647
imp 9648 89
= 9560 627
= 9563 627
imp 9651 449
imp 9650 9652
imp 9649 9653
= 1696 873
imp 9655 89
all 9656
imp 9657 89
+ 1160 262
= 9659 634
+ 9591 127
= 9661 634
imp 9662 204
imp 9660 9663
imp 9658 9664
all 9665
= 1927 951
imp 9667 89
all 9668
imp 9669 89
+ 1649 627
= 9671 805
imp 9672 9607
imp 9670 9673
all 9674
all 9675
spec 9626 112 9637
spec 9676 17 9677
spec 9666 5 9678
spec 9654 1 9679
mp 682 9680 1607
mp 685 9681 1607
mp 688 9682 1607
mp 204 9645 9683
subst 3585 5 1 9684 3617
subst 3490 1 5 9685 3494
refl 9549
law 9687
subst 9565 5 1 9686 9688
= 1 9578
refl 687
law 9691
subst 9690 687 262 1607 9692
subst 4263 687 9549 9689 9693
subst 9561 262 9549 9694 1607
mp 9550 9559 9695
mp 4141 1607 9696
intro 9697
gen 9698
mp 9548 1607 9699
intro 9700
dne 9701
mp 37 1607 9702
intro 9703
gen 9704
mp 705 1607 9705
intro 9706
dne 9707
intro 9708
mp 713 1607 1607
intro 9710
intro 9711
mp 715 1607 9712
intro 9713
dne 9714
mp 713 9709 9715
intro 9716
mp 357 1607 1607
intro 9718
intro 9719
mp 715 1607 9720
intro 9721
dne 9722
mp 357 9717 9723
intro 9724
mp 716 9725 1607
intro 9726
mp 706 1607 1607
intro 9728
intro 9729
mp 708 1607 9730
intro 9731
dne 9732
mp 706 9727 9733
intro 9734
mp 701 1607 1607
intro 9736
intro 9737
mp 708 1607 9738
intro 9739
dne 9740
mp 701 9735 9741
intro 9742
mp 709 9743 1607
intro 9744
intro 9745
gen 9746
gen 9747
gen 9748
gen 9749
mp 722 9546 9750
intro 9751
s 9560
+ 9753 1
= 9754 9560
imp 9755 89
all 9756
imp 9757 89
spec 181 684 1607
+ 9578 1
= 9760 9560
imp 9761 89
all 9762
imp 9763 89
= 9754 9578
imp 9765 89
all 9766
imp 9767 89
+ 4973 262
s 9769
+ 9770 1
* 1159 17
+ 9772 127
= 9771 9773
imp 9774 89
all 9775
imp 9776 89
+ 9773 1
= 9778 5
imp 9779 89
all 9780
imp 9781 89
= 9771 5
imp 9783 89
all 9784
imp 9785 89
imp 9782 9786
imp 9777 9787
+ 5496 627
s 9789
+ 9790 1
= 9791 17
imp 9792 89
all 9793
imp 9794 89
= 9791 5
imp 9796 89
all 9797
imp 9798 89
imp 108 9799
imp 9795 9800
all 9801
s 684
spec 125 9803 1607
spec 9802 687 9804
spec 9788 684 9805
+ 4701 678
+ 9807 1
= 9808 9578
imp 9809 89
all 9810
imp 9811 89
= 9754 9807
imp 9813 89
all 9814
imp 9815 89
+ 4973 1159
= 9771 9817
imp 9818 89
all 9819
imp 9820 89
+ 9817 1
= 9822 5
imp 9823 89
all 9824
imp 9825 89
imp 9826 9786
imp 9821 9827
+ 683 676
spec 9802 9829 9804
spec 9828 687 9830
+ 4701 676
+ 9832 1
= 9833 9807
imp 9834 89
all 9835
imp 9836 89
= 9754 9832
imp 9838 89
all 9839
imp 9840 89
+ 4973 678
= 9771 9842
imp 9843 89
all 9844
imp 9845 89
+ 9842 1
= 9847 5
imp 9848 89
all 9849
imp 9850 89
imp 9851 9786
imp 9846 9852
+ 683 249
spec 9802 9854 9804
spec 9853 9829 9855
= 9803 9854
= 9753 1
imp 9858 9786
spec 110 9803 1607
spec 9859 9854 9860
= 1 9832
addS 683 112
law 9863
refl 9854
law 9865
subst 9862 9854 9803 9864 9866
mp 9857 9861 9867
mp 9841 9856 9868
+ 4701 1
= 9870 4701
imp 9871 89
all 9872
imp 9873 89
+ 4973 1
= 9875 4973
imp 9876 89
all 9877
imp 9878 89
+ 4973 5
= 9847 9880
imp 9881 89
all 9882
imp 9883 89
imp 1634 9884
imp 9879 9885
+ 5496 1
= 9887 5496
imp 9888 89
all 9889
imp 9890 89
+ 5496 17
+ 9892 1
+ 5496 5
= 9893 9894
imp 9895 89
all 9896
imp 9897 89
imp 108 9898
imp 9891 9899
all 9900
+ 5546 1
= 9902 112
imp 9903 89
all 9904
imp 9905 89
+ 5546 17
+ 9907 1
= 9908 135
imp 9909 89
all 9910
imp 9911 89
imp 108 9912
imp 9906 9913
all 9914
all 9915
spec 144 683 1607
spec 9916 683 9917
spec 9901 249 9918
spec 9886 676 9919
spec 92 683 1607
mp 9874 9920 9921
mp 682 9922 1607
mp 9837 9869 9923
mp 9816 9831 9924
+ 921 1
= 9926 9578
imp 9927 89
all 9928
imp 9929 89
= 9808 921
imp 9931 89
all 9932
imp 9933 89
= 9822 9772
imp 9935 89
all 9936
imp 9937 89
+ 9772 1
= 9939 5
imp 9940 89
all 9941
imp 9942 89
imp 9943 9826
imp 9938 9944
+ 5496 873
+ 9946 1
= 9947 17
imp 9948 89
all 9949
imp 9950 89
= 9947 5
imp 9952 89
all 9953
imp 9954 89
imp 108 9955
imp 9951 9956
all 9957
spec 125 9829 1607
spec 9958 686 9959
spec 9945 687 9960
* 678 168
+ 9962 1
= 9963 921
imp 9964 89
all 9965
imp 9966 89
= 9808 9962
imp 9968 89
all 9969
imp 9970 89
* 1159 249
= 9822 9972
imp 9973 89
all 9974
imp 9975 89
+ 9972 1
= 9977 5
imp 9978 89
all 9979
imp 9980 89
imp 9981 9826
imp 9976 9982
* 676 6
spec 9958 9984 9959
spec 9983 686 9985
= 9829 9984
= 9807 1
imp 9988 9826
spec 110 9829 1607
spec 9989 9984 9990
= 1 9962
mulS 676 5
law 9993
refl 9984
law 9995
subst 9992 9984 9829 9994 9996
mp 9987 9991 9997
mp 9971 9986 9998
= 1386 678
imp 10000 89
all 10001
imp 10002 89
= 1696 1159
imp 10004 89
all 10005
imp 10006 89
= 9977 1160
imp 10008 89
all 10009
imp 10010 89
imp 1616 10011
imp 10007 10012
= 1927 873
imp 10014 89
all 10015
imp 10016 89
* 873 17
+ 10018 1
= 10019 1649
imp 10020 89
all 10021
imp 10022 89
imp 108 10023
imp 10017 10024
all 10025
* 951 17
+ 10027 1
= 10028 148
imp 10029 89
all 10030
imp 10031 89
imp 108 10032
imp 1994 10033
all 10034
all 10035
spec 157 676 1607
spec 10036 676 10037
spec 10026 6 10038
spec 10013 1 10039
spec 92 676 1607
mp 10003 10040 10041
mp 186 10042 1607
mp 9967 9999 10043
mp 9934 9961 10044
= 687 687
spec 9928 17 1607
mp 10046 10047 9692
intro 10048
mp 9930 10045 10049
mp 9812 9925 10050
mp 9768 9806 10051
= 687 684
= 9578 1
imp 10054 9782
spec 110 687 1607
spec 10055 684 10056
= 1 9560
refl 684
law 10059
subst 10058 684 262 1607 10060
subst 10054 262 684 10061 1607
mp 10053 10057 10062
mp 9764 10052 10063
mp 9758 9759 10064
intro 10065
imp 204 89
spec 674 1 1607
spec 673 5 10068
mp 10067 10069 1607
mp 186 10066 10070
intro 10071
dne 10072
intro 10073
intro 10074
intro 10075
gen 10076
gen 10077
gen 10078
gen 10079
gen 10080
gen 10081
mp 697 9752 10082
intro 10083
imp 3490 89
spec 210 1 1607
spec 209 5 10086
imp 457 449
spec 206 5 1607
spec 10088 1 10089
mp 200 10090 1607
mp 204 10087 10091
subst 3490 1 5 1607 3494
mp 104 2395 10093
mp 108 1607 10094
intro 10095
mp 10085 10092 10096
intro 10097
gen 10098
gen 10099
mp 675 10084 10100
intro 10101
+ 5 387
= 10103 127
spec 8943 387 1607
* 5 257
+ 17 10106
= 10107 1
= 25 42
spec 15 5 1607
spec 10109 387 10110
subst 10108 388 127 9521 10111
mp 10104 10105 10112
intro 10113
mp 8945 1607 10114
intro 10115
gen 10116
mp 391 9516 10117
intro 10118
dne 10119
intro 10120
gen 10121
gen 10122
gen 10123
gen 10124
mp 672 10102 10125
intro 10126
= 7 127
imp 10128 89
all 10129
imp 10130 89
* 7693 1
* 7186 17
s 10133
= 10132 10134
imp 10135 89
all 10136
imp 10137 89
imp 10131 10138
all 10139
imp 10140 89
all 10141
imp 204 498
imp 414 10143
all 10144
* 6 627
s 10146
* 10147 1
* 4923 17
s 10149
= 10148 10150
imp 10151 89
all 10152
imp 10153 89
imp 553 10154
all 10155
imp 10156 89
all 10157
imp 10158 89
imp 10145 10159
imp 490 10160
spec 570 17 1607
spec 10161 5 10162
mp 608 10163 1607
mp 615 10164 1607
+ 7191 112
= 5 10166
imp 10167 89
all 10168
imp 10169 89
imp 10170 89
imp 9391 10171
imp 10172 89
imp 814 8423
imp 798 10174
all 10175
all 10176
imp 10177 89
imp 10173 10178
imp 10179 89
imp 10180 89
all 10181
imp 10182 89
s 9518
* 256 262
+ 10185 17
* 10184 10186
+ 262 10187
= 10188 264
imp 10189 89
all 10190
imp 10191 89
imp 10192 89
imp 261 10193
imp 10194 89
* 8816 112
s 10196
* 8815 634
+ 10198 127
* 10197 10199
+ 634 10200
= 10201 636
imp 10202 89
all 10203
imp 10204 89
imp 10205 89
imp 633 10206
imp 10207 89
imp 643 10208
imp 626 10209
all 10210
all 10211
imp 10212 89
imp 10195 10213
imp 10214 89
s 378
* 372 127
+ 10217 5
* 10216 10218
+ 127 10219
spec 10181 10220 1607
= 25 256
imp 10222 89
all 10223
imp 10224 89
imp 121 9090
spec 175 5 1607
spec 10226 372 10227
= 128 256
imp 10229 89
all 10230
imp 10231 89
= 25 127
imp 10233 89
all 10234
imp 10235 89
= 113 262
imp 10237 89
all 10238
imp 10239 89
imp 2191 121
imp 10240 10241
imp 108 750
imp 2542 10243
all 10244
spec 125 5 1607
spec 10245 112 10246
spec 10242 372 10247
mp 10236 10248 1607
+ 6774 1
= 10250 256
imp 10251 89
all 10252
imp 10253 89
= 128 6774
imp 10255 89
all 10256
imp 10257 89
= 2187 6797
imp 10259 89
all 10260
imp 10261 89
+ 6797 1
= 10263 5
imp 10264 89
all 10265
imp 10266 89
imp 10267 2191
imp 10262 10268
spec 2560 4892 2561
spec 10269 372 10270
= 112 4892
imp 4353 2191
spec 110 112 1607
spec 10273 4892 10274
= 1 6774
spec 56 112 1607
refl 4892
law 10278
subst 10276 4892 112 10277 10279
mp 10272 10275 10280
mp 10258 10271 10281
= 216 249
imp 10283 89
all 10284
imp 10285 89
= 216 676
imp 10287 89
all 10288
imp 10289 89
= 10263 683
imp 10291 89
all 10292
imp 10293 89
imp 2191 10294
imp 10290 10295
= 216 678
imp 10297 89
all 10298
imp 10299 89
+ 5691 1
= 10301 921
imp 10302 89
all 10303
imp 10304 89
imp 108 10305
imp 10300 10306
all 10307
= 10301 148
imp 10309 89
all 10310
imp 10311 89
imp 108 10312
imp 608 10313
all 10314
all 10315
spec 157 51 1607
spec 10316 168 10317
spec 10308 112 10318
spec 10296 112 10319
spec 329 17 1607
mp 10286 10320 10321
mp 3096 10322 3138
mp 10254 10282 10323
mp 10232 10249 10324
mp 10225 10228 10325
mp 261 1607 10326
* 1 10218
+ 10328 127
* 10329 373
+ 10330 5
= 10220 10331
spec 10190 10329 1607
s 585
* 10334 10186
+ 262 10335
* 1 10186
+ 10337 262
* 10338 257
+ 10339 17
= 10336 10340
s 9392
* 7185 627
+ 10343 5
* 10342 10344
+ 627 10345
* 1 10344
+ 10347 627
* 10348 7186
+ 10349 5
= 10346 10350
all 10351
s 9411
* 8815 17
+ 10354 5
* 10353 10355
+ 17 10356
* 1 10355
+ 10358 17
* 10359 8816
+ 10360 5
= 10357 10361
all 10362
all 10363
spec 583 372 1607
spec 10364 127 10365
spec 10352 5 10366
spec 10341 1 10367
mp 10332 10333 10368
intro 10369
mp 10192 10327 10370
intro 10371
mp 10195 1607 10372
= 9458 10200
imp 10374 89
all 10375
imp 10376 89
* 6982 1
= 10378 5
imp 10379 89
all 10380
imp 10381 89
+ 805 5
= 10383 6988
imp 10384 89
all 10385
imp 10386 89
imp 10387 89
imp 6986 10388
imp 10389 89
imp 10382 10390
imp 6995 10391
+ 10343 112
* 10134 10393
= 169 7001
imp 10395 89
all 10396
imp 10397 89
+ 7006 17
= 838 10399
imp 10400 89
all 10401
imp 10402 89
imp 10403 89
imp 10398 10404
imp 10405 89
* 7001 1
= 10407 5
imp 10408 89
all 10409
imp 10410 89
+ 838 5
= 10412 10399
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
imp 10398 10417
imp 10418 89
imp 10411 10419
imp 10406 10420
all 10421
* 5115 1
= 10423 5
imp 10424 89
all 10425
imp 10426 89
+ 1565 5
= 10428 5121
imp 10429 89
all 10430
imp 10431 89
imp 10432 89
imp 5119 10433
imp 10434 89
imp 10427 10435
imp 5128 10436
all 10437
all 10438
= 1687 264
imp 10440 89
all 10441
imp 10442 89
imp 10443 89
imp 261 10444
imp 10445 89
+ 1687 5
= 10447 264
imp 10448 89
all 10449
imp 10450 89
imp 10451 89
imp 261 10452
imp 10453 89
imp 589 10454
imp 10446 10455
all 10456
all 10457
all 10458
spec 603 627 1607
spec 10459 262 10460
spec 10439 5 10461
spec 10422 1 10462
spec 10392 10394 10463
mp 643 10464 1607
= 9458 10197
imp 10466 89
all 10467
imp 10468 89
* 1159 634
s 10470
* 10471 127
s 10472
= 10378 10473
imp 10474 89
all 10475
imp 10476 89
* 10473 5
= 10378 10478
imp 10479 89
all 10480
imp 10481 89
imp 10477 10482
= 10407 17
imp 10484 89
all 10485
imp 10486 89
= 10407 69
imp 10488 89
all 10489
imp 10490 89
imp 10487 10491
all 10492
spec 434 7693 1607
spec 10493 10134 10494
spec 10483 10393 10495
= 7 627
imp 10497 89
all 10498
imp 10499 89
* 6 634
s 10501
* 10502 1
= 10503 10473
imp 10504 89
all 10505
imp 10506 89
imp 10500 10507
spec 10508 5 1607
mp 626 10509 1607
mp 10469 10496 10510
mp 10377 10465 10511
intro 10512
intro 10513
gen 10514
gen 10515
mp 10212 10373 10516
intro 10517
mp 10215 10221 10518
intro 10519
mp 10183 1607 10520
intro 10521
gen 10522
mp 10142 10165 10523
intro 10524
dne 10525
intro 10526
intro 10527
intro 10528
gen 10529
gen 10530
gen 10531
gen 10532
mp 667 10127 10533
intro 10534
mp 261 1607 1607
intro 10536
intro 10537
mp 270 1607 10538
intro 10539
dne 10540
mp 261 1607 10541
mp 268 1607 1607
intro 10543
intro 10544
mp 270 1607 10545
intro 10546
dne 10547
+ 627 17
= 10549 10166
imp 10550 89
all 10551
imp 10552 89
= 9392 17
imp 10554 89
all 10555
+ 8821 127
= 2072 10557
imp 10558 89
all 10559
imp 10560 89
* 8 7186
+ 10562 112
= 10549 10563
spec 10559 8 1607
* 18 8816
+ 10566 127
= 2905 10567
* 5 7186
+ 10569 112
= 1 634
refl 627
law 10572
subst 10571 627 10570 1607 10573
* 17 8816
+ 10575 127
+ 10576 1
= 10577 10567
* 8816 5
= 1 10579
refl 9392
law 10581
subst 10580 9392 17 1607 10582
subst 3146 17 9392 10583 3399
+ 10576 10579
= 10585 1
* 127 262
* 1 10587
* 1 262
* 5 10587
* 5 262
+ 10591 112
+ 10590 10592
+ 5 10593
+ 10589 10594
+ 10588 10595
+ 1 10596
= 1 10567
= 10567 1
+ 10590 10591
+ 5 10600
+ 10589 10601
+ 10588 10602
+ 1 10603
+ 10604 112
* 262 627
* 5 10606
* 5 627
* 17 10606
* 17 627
+ 10609 10610
+ 17 10611
+ 10608 10612
+ 10607 10613
+ 5 10614
+ 10615 127
= 10616 1
+ 10603 112
+ 1 10618
+ 10614 127
+ 5 10620
= 10621 8
= 10620 1
+ 10602 112
+ 10588 10624
+ 10613 127
+ 10607 10626
+ 10607 1
= 10627 10628
= 10626 1
+ 10601 112
+ 10589 10631
+ 10612 127
+ 10608 10633
+ 10608 1
= 10634 10635
= 10633 1
+ 10600 112
+ 5 10638
+ 10611 127
+ 17 10640
= 10641 25
+ 10611 1
+ 10610 1
+ 10609 10644
= 10643 10645
* 627 634
* 112 10647
+ 10648 5
+ 10649 1
+ 10648 8
= 10650 10651
all 10652
spec 23 10590 1607
spec 10653 10591 10654
spec 10646 112 10655
refl 10639
law 10657
subst 10642 10638 10593 10656 10658
+ 10612 1
+ 17 10643
= 10660 10661
+ 112 8
= 159 10663
all 10664
spec 23 5 1607
spec 10665 10600 10666
spec 10662 112 10667
subst 10637 10639 10594 10659 10668
refl 10632
law 10670
subst 10636 10631 10594 10669 10671
+ 10613 1
+ 10608 10660
= 10673 10674
* 17 634
+ 10676 5
+ 10677 1
+ 10676 8
= 10678 10679
all 10680
spec 23 10589 1607
spec 10681 10601 10682
spec 10675 112 10683
subst 10630 10632 10595 10672 10684
refl 10625
law 10686
subst 10629 10624 10595 10685 10687
+ 10614 1
+ 10607 10673
= 10689 10690
* 17 10647
+ 10692 5
+ 10693 1
+ 10692 8
= 10694 10695
all 10696
spec 23 10588 1607
spec 10697 10602 10698
spec 10691 112 10699
subst 10623 10625 10596 10688 10700
refl 10619
law 10702
subst 10622 10618 10596 10701 10703
+ 10615 1
+ 5 10689
= 10705 10706
spec 23 1 1607
spec 22 10603 10708
spec 10707 112 10709
subst 10617 10619 10597 10704 10710
= 10567 3022
= 10566 1
+ 10587 262
+ 51 10714
* 13 10715
+ 10606 627
+ 51 10717
* 7477 10718
= 10719 1
+ 10588 10589
+ 1 10721
+ 10722 10601
+ 10607 10608
+ 5 10724
+ 10725 10612
= 10726 1
+ 10721 10601
+ 1 10728
+ 10724 10612
+ 5 10730
= 10731 8
+ 10724 1
+ 10607 10635
= 10733 10734
spec 10697 10589 10698
spec 10735 10601 10736
refl 10729
law 10738
subst 10732 10728 10603 10737 10739
+ 10725 1
+ 5 10733
= 10741 10742
spec 22 10721 10708
spec 10743 10601 10744
subst 10727 10729 10604 10740 10745
* 1 10715
* 5 10715
+ 10747 10748
* 5 10718
* 17 10718
+ 10750 10751
= 10752 1
+ 10722 10748
+ 10725 10751
= 10755 10741
= 10751 1
* 5 51
* 5 10714
+ 10758 10759
* 17 51
* 17 10717
+ 10761 10762
= 10763 1
+ 5 10759
+ 17 10762
= 10766 25
+ 10606 1
* 17 10768
+ 10609 70
= 10769 10770
* 112 8
+ 148 423
= 10772 10773
all 10774
spec 74 5 1607
spec 10775 10587 10776
spec 10771 262 10777
refl 10765
law 10779
subst 10767 10759 10600 10778 10780
+ 1 10762
= 10763 10782
spec 53 5 1607
refl 10760
law 10785
subst 10783 10758 5 10784 10786
subst 10764 10765 10601 10781 10787
* 17 216
+ 10761 70
= 10789 10790
spec 10775 51 10776
spec 10791 10714 10792
subst 10757 10760 10601 10788 10793
refl 10754
law 10795
subst 10756 10748 10601 10794 10796
+ 1 10751
= 10752 10798
= 10750 1
* 1 10714
+ 52 10801
* 5 10717
+ 10758 10803
= 10804 1
+ 1 10801
+ 5 10803
= 10807 8
* 5 10768
+ 10607 59
= 10809 10810
spec 74 1 1607
spec 73 10587 10812
spec 10811 262 10813
refl 10806
law 10815
subst 10808 10801 10721 10814 10816
+ 1 10803
= 10804 10818
spec 53 1 1607
refl 10802
law 10821
subst 10819 52 1 10820 10822
subst 10805 10806 10722 10817 10823
* 5 216
+ 10758 59
= 10825 10826
spec 73 51 10812
spec 10827 10714 10828
subst 10800 10802 10722 10824 10829
refl 10749
law 10831
subst 10799 10747 10722 10830 10832
subst 10753 10754 10723 10797 10833
* 7477 1
+ 59 70
= 10835 10836
spec 80 1 1607
spec 79 5 10838
spec 10837 10715 10839
subst 10720 10749 10723 10834 10840
subst 10720 10723 10604 10746 10841
* 13 7186
* 7477 8816
= 10844 10835
= 8816 1
+ 10714 51
+ 10717 51
= 10848 1
+ 51 262
+ 10587 10850
+ 10606 216
+ 51 10768
= 10852 10853
+ 10647 8
+ 10647 1
+ 5 10856
= 10855 10857
all 10858
spec 34 10587 1607
spec 10859 51 10860
spec 10854 262 10861
+ 10587 2832
+ 627 51
+ 10606 10864
= 10865 10768
+ 1 627
= 2549 10867
spec 15 262 1607
spec 10868 51 10869
refl 10863
law 10871
subst 10866 2832 10850 10870 10872
+ 10717 1
+ 10606 2549
= 10874 10875
+ 10647 5
+ 10877 1
= 10878 10855
all 10879
spec 23 10587 1607
spec 10880 262 10881
spec 10876 51 10882
subst 10849 10863 10851 10873 10883
subst 10849 10851 10715 10862 10884
s 10714
= 1 10848
+ 10714 0
s 10888
+ 10717 0
s 10890
= 10891 193
add0 10714
law 10893
refl 10889
law 10895
subst 10892 10888 10714 10894 10896
addS 10714 0
law 10898
subst 10849 10889 10886 10897 10899
refl 10847
law 10901
subst 10887 10847 10886 10900 10902
= 8816 193
= 8815 1
* 2818 262
* 10850 627
= 10907 1
+ 262 10587
spec 10868 10587 10869
+ 6797 10587
* 51 627
+ 10912 10606
+ 1 10606
= 10913 10914
spec 56 262 1607
refl 10911
law 10917
subst 10915 6797 262 10916 10918
* 10850 1
* 262 1
+ 55 10921
= 10920 10922
+ 51 5
* 10924 1
+ 55 59
= 10925 10926
all 10927
spec 80 51 1607
spec 10928 127 10929
spec 10923 262 10930
subst 10908 10911 10909 10919 10931
subst 10908 10909 10714 10910 10932
* 1 627
= 8815 10934
= 678 1
= 1 2832
= 2832 1
= 2358 193
add0 127
law 10940
refl 3029
law 10942
subst 10939 3028 127 10941 10943
addS 127 0
law 10945
subst 10938 3029 676 10944 10946
refl 2830
law 10948
subst 10937 2830 676 10947 10949
subst 10936 2830 2818 2838 10950
refl 7185
law 10952
subst 10935 676 2818 10951 10953
subst 10905 10906 10714 10933 10954
refl 7186
law 10956
subst 10904 7185 10714 10955 10957
subst 10846 10886 10847 10903 10958
subst 10846 10847 10715 10885 10959
refl 10843
law 10961
subst 10845 7186 10715 10960 10962
= 10566 8821
spec 10109 1 10110
refl 10562
law 10966
subst 10964 8 13 10965 10967
subst 10713 10843 10716 10963 10968
subst 10713 10716 10604 10842 10969
refl 10563
law 10971
subst 10712 10562 10604 10970 10972
subst 10599 10605 10597 10711 10973
subst 10598 10563 10597 10974 10972
+ 10594 10722
+ 10610 127
+ 10609 10977
+ 17 10978
+ 10979 10725
= 10980 1
+ 10589 10593
+ 10588 10982
+ 1 10983
+ 5 10984
+ 10608 10978
+ 10607 10986
+ 5 10987
+ 17 10988
= 10989 1
+ 5 10983
+ 1 10991
+ 17 10987
+ 5 10993
= 10994 8
= 10993 1
+ 5 10982
+ 10588 10997
+ 17 10986
+ 10607 10999
= 11000 10628
+ 17 10635
+ 10608 25
= 11002 11003
+ 5 113
= 10663 11005
all 11006
spec 34 5 1607
spec 11007 10589 11008
spec 11004 10593 11009
refl 10998
law 11011
subst 11001 10997 10595 11010 11012
+ 17 10628
+ 10607 25
= 11014 11015
spec 11007 10588 11008
spec 11016 10982 11017
subst 10996 10998 10596 11013 11018
refl 10992
law 11020
subst 10995 10991 10596 11019 11021
spec 11007 1 11008
spec 32 10983 11023
subst 10990 10992 10597 11022 11024
+ 10593 10722
+ 5 11026
+ 10978 10725
+ 17 11028
= 11029 25
= 11028 1
+ 10589 10592
+ 10588 11032
+ 1 11033
+ 10590 11034
+ 10608 10977
+ 10607 11036
+ 5 11037
+ 10609 11038
= 11039 1
+ 10590 11033
+ 1 11041
+ 10609 11037
+ 5 11043
= 11044 8
= 11043 1
+ 10590 11032
+ 10588 11047
+ 10609 11036
+ 10607 11049
= 11050 10628
+ 10609 10635
+ 10609 1
+ 10608 11053
= 11052 11054
+ 10648 1
+ 5 11056
= 10651 11057
all 11058
spec 34 10590 1607
spec 11059 10589 11060
spec 11055 10592 11061
refl 11048
law 11063
subst 11051 11047 10982 11062 11064
+ 10609 10628
+ 10607 11053
= 11066 11067
spec 11059 10588 11060
spec 11068 11032 11069
subst 11046 11048 10983 11065 11070
refl 11042
law 11072
subst 11045 11041 10983 11071 11073
+ 10609 8
+ 5 11053
= 11075 11076
spec 11059 1 11060
spec 11077 11033 11078
subst 11040 11042 10984 11074 11079
+ 10592 10722
+ 10590 11081
+ 10977 10725
+ 10609 11083
= 11084 11053
= 11083 1
+ 10589 112
+ 10588 11087
+ 1 11088
+ 10591 11089
+ 10608 127
+ 10607 11091
+ 5 11092
+ 10610 11093
= 11094 1
+ 10591 11088
+ 1 11096
+ 10610 11092
+ 5 11098
= 11099 8
= 11098 1
+ 10591 11087
+ 10588 11102
+ 10610 11091
+ 10607 11104
= 11105 10628
+ 10610 10635
+ 10608 10644
= 11107 11108
* 112 634
+ 11110 8
+ 11110 1
+ 5 11112
= 11111 11113
all 11114
spec 34 10591 1607
spec 11115 10589 11116
spec 11109 112 11117
refl 11103
law 11119
subst 11106 11102 11032 11118 11120
+ 10610 10628
+ 10607 10644
= 11122 11123
spec 11115 10588 11116
spec 11124 11087 11125
subst 11101 11103 11033 11121 11126
refl 11097
law 11128
subst 11100 11096 11033 11127 11129
+ 10610 8
+ 5 10644
= 11131 11132
spec 11115 1 11116
spec 11133 11088 11134
subst 11095 11097 11034 11130 11135
+ 112 10722
+ 10591 11137
+ 127 10725
+ 10610 11139
= 11140 10644
= 11139 1
+ 112 10721
+ 1 11143
+ 127 10724
+ 5 11145
= 11146 8
= 11145 1
+ 112 10589
+ 10588 11149
+ 127 10608
+ 10607 11151
= 11152 10628
spec 3023 10589 3024
refl 11150
law 11155
subst 11153 11149 11087 11154 11156
+ 127 10628
+ 10607 128
= 11158 11159
+ 262 8
+ 5 2187
= 11161 11162
all 11163
spec 34 112 1607
spec 11164 10588 11165
spec 11160 10589 11166
subst 11148 11150 11088 11157 11167
refl 11144
law 11169
subst 11147 11143 11088 11168 11170
spec 11164 1 11165
spec 2825 10721 11172
subst 11142 11144 11089 11171 11173
refl 11138
law 11175
subst 11141 11137 11089 11174 11176
+ 10977 1
+ 10610 128
= 11178 11179
+ 11110 5
+ 11181 1
= 11182 11111
all 11183
spec 23 10591 1607
spec 11184 112 11185
spec 11180 10722 11186
subst 11086 11138 11090 11177 11187
subst 11086 11090 11034 11136 11188
refl 11082
law 11190
subst 11085 11081 11034 11189 11191
+ 10978 1
+ 10609 11178
= 11193 11194
spec 10653 10592 10654
spec 11195 10722 11196
subst 11031 11082 11035 11192 11197
subst 11031 11035 10984 11080 11198
refl 11027
law 11200
subst 11030 11026 10984 11199 11201
+ 10979 1
+ 17 11193
= 11203 11204
spec 10665 10593 10666
spec 11205 10722 11206
subst 10981 11027 10985 11202 11207
subst 10981 10985 10597 11025 11208
+ 10594 9392
+ 10979 10579
= 11211 11203
= 10579 1
* 10715 1
* 10718 5
= 11215 1
* 10714 1
+ 55 11217
* 10717 5
+ 217 11219
= 11220 1
+ 1 11217
+ 5 11219
= 11223 8
= 11219 1
* 10587 1
+ 11226 10921
* 10606 5
* 627 5
+ 11228 11229
= 11230 1
+ 10588 10921
+ 10607 11229
= 11233 10628
* 627 1
= 11235 10934
spec 66 262 1607
spec 11236 1 11237
refl 11232
law 11239
subst 11234 10921 10589 11238 11240
+ 1 11229
= 11230 11242
= 11228 1
* 127 10589
* 262 10608
= 11246 1
* 1 127
* 11248 262
* 10591 1
* 5 10921
= 11250 11251
spec 86 1 1607
spec 85 127 11253
spec 11252 262 11254
* 127 1
* 11256 262
* 262 5
* 11258 627
= 11259 10934
= 10921 10589
spec 66 127 1607
spec 11261 1 11262
refl 11257
law 11264
subst 11260 11256 11248 11263 11265
= 1 11259
* 11258 1
* 262 59
= 11268 11269
* 11229 1
* 627 59
= 11271 11272
all 11273
spec 86 127 1607
spec 11274 1 11275
spec 11270 262 11276
subst 11267 11257 11245 11277 11265
subst 11247 11257 11249 11266 11278
subst 11247 11249 10588 11255 11279
* 127 10921
* 262 11229
= 11282 10921
refl 11281
law 11284
subst 11283 10921 10589 11238 11285
* 10606 1
* 262 11235
= 11287 11288
spec 11274 262 11275
spec 11289 1 11290
subst 11244 11281 11245 11286 11291
subst 11244 11245 10588 11280 11292
refl 11227
law 11294
subst 11243 11226 10588 11293 11295
subst 11231 11232 10721 11241 11296
* 10717 1
+ 11287 11235
= 11298 11299
* 10877 1
* 10647 1
+ 11302 59
= 11301 11303
all 11304
spec 80 10587 1607
spec 11305 262 11306
spec 11300 1 11307
subst 11225 11227 10721 11297 11308
refl 11222
law 11310
subst 11224 11217 10721 11309 11311
+ 1 11219
= 11220 11313
spec 56 1 1607
refl 11218
law 11316
subst 11314 55 1 11315 11317
subst 11221 11222 10722 11312 11318
* 10718 1
+ 55 11298
= 11320 11321
spec 10928 10714 10929
spec 11322 1 11323
subst 11216 11218 10722 11319 11324
= 10579 64
subst 11326 7186 10715 10960 10582
subst 11213 11214 10722 11325 11327
refl 11210
law 11329
subst 11212 9392 10722 11328 11330
+ 1 10579
= 10585 11332
= 10576 1
= 10576 3022
= 10575 1
= 10575 70
refl 10569
law 11338
subst 11337 7186 10715 10960 11339
subst 11336 10748 10601 10794 11340
refl 10570
law 11342
subst 11335 10569 10601 11341 11343
subst 11334 10631 10594 10669 11344
+ 10570 9392
refl 11346
law 11347
subst 11333 10570 10594 11345 11348
subst 10586 11210 10976 11331 11349
subst 10586 10976 10597 11209 11350
subst 10586 10597 10563 10975 11351
subst 10578 9392 17 10584 11352
subst 10568 10570 627 10574 11353
mp 10564 10565 11354
intro 11355
mp 10561 1607 11356
intro 11357
gen 11358
mp 10556 1607 11359
intro 11360
dne 11361
mp 10553 1607 11362
intro 11363
gen 11364
mp 267 10548 11365
intro 11366
dne 11367
mp 594 10542 11368
intro 11369
intro 11370
intro 11371
gen 11372
gen 11373
gen 11374
gen 11375
gen 11376
mp 604 10535 11377
intro 11378
* 127 112
+ 11380 17
* 781 11381
+ 112 11382
= 11383 1
* 5 112
* 1 11385
* 17 112
* 1 11387
* 112 112
* 17 11389
* 1 11390
+ 17 11387
+ 5 11392
+ 11391 11393
+ 11388 11394
+ 11386 11395
+ 64 11396
* 5 11381
+ 11398 112
* 11399 676
+ 11400 17
= 1 11401
= 11401 1
+ 11391 11392
+ 11388 11404
+ 11386 11405
+ 64 11406
+ 11407 5
* 5 17
* 17 127
* 5 11410
* 112 127
* 5 11412
* 127 127
* 112 11414
* 5 11415
+ 112 11412
+ 11416 11417
+ 11413 11418
+ 11411 11419
+ 11409 11420
+ 11421 17
= 11422 1
+ 11406 5
+ 64 11424
+ 11420 17
+ 11409 11426
+ 11409 1
= 11427 11428
= 11426 1
+ 11405 5
+ 11386 11431
+ 11419 17
+ 11411 11433
+ 11411 1
= 11434 11435
= 11433 1
+ 11404 5
+ 11388 11438
+ 11418 17
+ 11413 11440
+ 11413 1
= 11441 11442
= 11440 1
+ 11392 5
+ 11391 11445
+ 11417 17
+ 11416 11447
+ 11416 1
= 11448 11449
= 11447 1
+ 5 11387
+ 17 11452
+ 112 25
+ 17 113
= 11454 11455
spec 2826 5 2827
spec 11456 11387 11457
+ 11387 5
+ 17 11459
+ 11412 17
+ 112 11461
= 11462 113
+ 11412 1
+ 1 11412
= 11464 11465
spec 15 11387 1607
spec 11466 5 11467
refl 11460
law 11469
subst 11463 11459 11452 11468 11470
+ 11417 1
+ 112 11464
= 11472 11473
spec 2848 11387 2849
spec 11474 5 11475
subst 11451 11460 11453 11471 11476
subst 11451 11453 11393 11458 11477
refl 11446
law 11479
subst 11450 11445 11393 11478 11480
+ 11418 1
+ 11416 11472
= 11482 11483
* 262 262
* 127 11485
* 17 11486
+ 11487 5
+ 11488 1
+ 11487 8
= 11489 11490
all 11491
spec 23 11391 1607
spec 11492 11392 11493
spec 11484 5 11494
subst 11444 11446 11394 11481 11495
refl 11439
law 11497
subst 11443 11438 11394 11496 11498
+ 11419 1
+ 11413 11482
= 11500 11501
* 17 10587
+ 11503 5
+ 11504 1
+ 11503 8
= 11505 11506
all 11507
spec 23 11388 1607
spec 11508 11404 11509
spec 11502 5 11510
subst 11437 11439 11395 11499 11511
refl 11432
law 11513
subst 11436 11431 11395 11512 11514
+ 11420 1
+ 11411 11500
= 11516 11517
* 112 262
* 17 11519
+ 11520 5
+ 11521 1
+ 11520 8
= 11522 11523
all 11524
spec 23 11386 1607
spec 11525 11405 11526
spec 11518 5 11527
subst 11430 11432 11396 11515 11528
refl 11425
law 11530
subst 11429 11424 11396 11529 11531
+ 11421 1
+ 11409 11516
= 11533 11534
+ 11459 1
+ 11387 8
= 11536 11537
all 11538
spec 23 64 1607
spec 11539 11406 11540
spec 11535 5 11541
subst 11423 11425 11397 11532 11542
= 11401 42
= 11400 1
+ 11388 17
+ 64 11546
* 11547 2882
+ 11413 112
+ 11409 11549
* 11550 2818
= 11551 1
+ 64 11386
+ 11553 11405
+ 11409 11411
+ 11555 1
+ 11409 11435
= 11556 11557
spec 11539 11386 11540
spec 11558 11405 11559
* 64 2882
* 11546 2882
+ 11561 11562
* 11409 2818
* 11549 2818
+ 11564 11565
= 11566 1
+ 11553 11562
+ 11555 11565
= 11569 11556
= 11565 1
+ 11388 11391
+ 11572 11392
+ 11413 11416
+ 11574 1
+ 11413 11449
= 11575 11576
spec 11508 11391 11509
spec 11577 11392 11578
* 11388 2882
* 17 2882
+ 11580 11581
* 11413 2818
* 112 2818
+ 11583 11584
= 11585 1
+ 11572 11581
+ 11574 11584
= 11588 11575
= 11584 1
+ 10761 11387
* 112 51
+ 11592 11412
= 11593 11465
spec 53 17 1607
refl 11591
law 11596
subst 11594 10761 17 11595 11597
* 112 216
+ 11592 423
= 11599 11600
* 127 8
* 127 5
+ 11603 11256
= 11602 11604
all 11605
spec 74 17 1607
spec 11606 51 11607
spec 11601 112 11608
subst 11590 11591 11392 11598 11609
refl 11587
law 11611
subst 11589 11581 11392 11610 11612
+ 1 11584
= 11585 11614
= 11583 1
* 11388 51
* 11388 112
+ 11617 11618
* 11413 51
* 11413 127
+ 11620 11621
= 11622 1
+ 11388 11618
+ 11413 11621
= 11625 11442
= 11621 1
* 11387 112
* 1 11628
* 11412 127
* 5 11630
= 11631 59
* 11412 1
* 112 11256
= 11633 11634
* 11603 1
* 127 59
= 11636 11637
all 11638
spec 86 17 1607
spec 11639 112 11640
spec 11635 112 11641
refl 11629
law 11643
subst 11632 11628 11390 11642 11644
* 11413 1
* 5 11633
= 11646 11647
spec 85 11387 11253
spec 11648 112 11649
subst 11627 11629 11391 11645 11650
refl 11624
law 11652
subst 11626 11618 11391 11651 11653
+ 1 11621
= 11622 11655
spec 53 11388 1607
refl 11619
law 11658
subst 11656 11617 11388 11657 11659
subst 11623 11624 11572 11654 11660
* 11413 216
+ 11620 11646
= 11662 11663
* 11503 8
* 11503 5
* 11503 1
+ 11666 11667
= 11665 11668
all 11669
spec 74 11388 1607
spec 11670 51 11671
spec 11664 112 11672
subst 11616 11619 11572 11661 11673
refl 11582
law 11675
subst 11615 11580 11572 11674 11676
subst 11586 11587 11573 11613 11677
* 11549 1
+ 11646 423
= 11679 11680
* 11504 1
+ 11667 59
= 11682 11683
all 11684
spec 80 11388 1607
spec 11685 17 11686
spec 11681 2882 11687
subst 11571 11582 11573 11678 11688
subst 11571 11573 11405 11579 11689
refl 11568
law 11691
subst 11570 11562 11405 11690 11692
+ 1 11565
= 11566 11694
= 11564 1
* 64 51
* 64 112
+ 11697 11698
* 11409 51
* 11409 127
+ 11700 11701
= 11702 1
+ 64 11698
+ 11409 11701
= 11705 11428
* 11409 1
* 5 70
= 11707 11708
spec 85 5 11253
spec 11709 112 11710
refl 11704
law 11712
subst 11706 11698 11386 11711 11713
+ 1 11701
= 11702 11715
spec 53 64 1607
refl 11699
law 11718
subst 11716 11697 64 11717 11719
subst 11703 11704 11553 11714 11720
* 11409 216
+ 11700 11707
= 11722 11723
* 11387 8
* 11387 5
* 11387 1
+ 11726 11727
= 11725 11728
all 11729
spec 74 64 1607
spec 11730 51 11731
spec 11724 112 11732
subst 11696 11699 11553 11721 11733
refl 11563
law 11735
subst 11695 11561 11553 11734 11736
subst 11567 11568 11554 11693 11737
* 11550 1
+ 11707 11679
= 11739 11740
* 11459 1
+ 11727 59
= 11742 11743
all 11744
spec 80 64 1607
spec 11745 11546 11746
spec 11741 2882 11747
subst 11552 11563 11554 11738 11748
subst 11552 11554 11407 11560 11749
* 11547 249
* 11550 676
= 11752 11739
refl 11751
law 11754
subst 11753 249 2882 3050 11755
* 1 676
= 11400 11757
= 11399 1
+ 64 11388
+ 11760 17
+ 11409 11413
+ 11762 1
+ 11409 11442
= 11763 11764
spec 11539 11388 11540
spec 11765 17 11766
= 11399 2905
= 11398 1
* 1 11452
* 5 25
+ 11409 59
= 11771 11772
spec 73 5 10812
spec 11773 11387 11774
= 11398 59
= 11381 1
= 11381 42
= 11256 11248
spec 66 112 1607
spec 11779 17 11780
refl 573
law 11782
subst 11778 479 11387 11781 11783
subst 11777 11459 11452 11468 11784
refl 576
law 11786
subst 11776 573 11452 11785 11787
subst 11769 11770 11760 11775 11788
refl 577
law 11790
subst 11768 576 11760 11789 11791
subst 11759 11761 11547 11767 11792
refl 578
law 11794
subst 11758 577 11547 11793 11795
subst 11545 11751 11548 11756 11796
subst 11545 11548 11407 11750 11797
refl 579
law 11799
subst 11544 578 11407 11798 11800
subst 11403 11408 11397 11543 11801
subst 11402 579 11397 11802 11800
+ 11391 11452
+ 11388 11804
+ 11386 11805
+ 64 11806
+ 17 11807
+ 17 11412
+ 11416 11809
+ 11413 11810
+ 11411 11811
+ 11409 11812
+ 112 11813
= 11814 1
+ 17 11806
+ 64 11816
+ 112 11812
+ 11409 11818
= 11819 11428
= 11818 1
+ 17 11805
+ 11386 11822
+ 112 11811
+ 11411 11824
= 11825 11435
= 11824 1
+ 17 11804
+ 11388 11828
+ 112 11810
+ 11413 11830
= 11831 11442
= 11830 1
+ 11391 11453
+ 112 11809
+ 11416 11835
= 11836 11449
refl 11834
law 11838
subst 11837 11453 11393 11458 11839
+ 112 11449
+ 11416 113
= 11841 11842
spec 2826 11391 2827
spec 11843 11452 11844
subst 11833 11834 11394 11840 11845
refl 11829
law 11847
subst 11832 11828 11394 11846 11848
+ 112 11442
+ 11413 113
= 11850 11851
spec 2826 11388 2827
spec 11852 11804 11853
subst 11827 11829 11395 11849 11854
refl 11823
law 11856
subst 11826 11822 11395 11855 11857
+ 112 11435
+ 11411 113
= 11859 11860
spec 2826 11386 2827
spec 11861 11805 11862
subst 11821 11823 11396 11858 11863
refl 11817
law 11865
subst 11820 11816 11396 11864 11866
+ 112 11428
+ 11409 113
= 11868 11869
spec 2826 64 2827
spec 11870 11806 11871
subst 11815 11817 11397 11867 11872
= 11383 113
= 11382 1
* 1 112
+ 1 11876
+ 51 11877
* 11878 11452
* 5 127
+ 5 11880
+ 51 11881
* 11882 11809
= 11883 1
+ 11386 11572
+ 64 11885
+ 11452 11886
+ 11411 11574
+ 11409 11888
+ 11809 11889
= 11890 1
+ 11391 11387
+ 11388 11892
+ 11386 11893
+ 64 11894
+ 5 11895
+ 11416 11412
+ 11413 11897
+ 11411 11898
+ 11409 11899
+ 17 11900
= 11901 1
+ 5 11894
+ 64 11903
+ 17 11899
+ 11409 11905
= 11906 11428
= 11905 1
+ 5 11893
+ 11386 11909
+ 17 11898
+ 11411 11911
= 11912 11435
= 11911 1
+ 5 11892
+ 11388 11915
+ 17 11897
+ 11413 11917
= 11918 11442
+ 17 11449
+ 11416 25
= 11920 11921
spec 11007 11391 11008
spec 11922 11387 11923
refl 11916
law 11925
subst 11919 11915 11804 11924 11926
+ 17 11442
+ 11413 25
= 11928 11929
spec 11007 11388 11008
spec 11930 11892 11931
subst 11914 11916 11805 11927 11932
refl 11910
law 11934
subst 11913 11909 11805 11933 11935
+ 17 11435
+ 11411 25
= 11937 11938
spec 11007 11386 11008
spec 11939 11893 11940
subst 11908 11910 11806 11936 11941
refl 11904
law 11943
subst 11907 11903 11806 11942 11944
+ 17 11428
+ 11409 25
= 11946 11947
spec 11007 64 11008
spec 11948 11894 11949
subst 11902 11904 11807 11945 11950
+ 11387 11886
+ 5 11952
+ 11412 11889
+ 17 11954
= 11955 25
= 11954 1
+ 11387 11885
+ 64 11958
+ 11412 11888
+ 11409 11960
= 11961 11428
= 11960 1
+ 11387 11572
+ 11386 11964
+ 11412 11574
+ 11411 11966
= 11967 11435
= 11966 1
+ 11387 11391
+ 11388 11970
+ 11412 11416
+ 11413 11972
= 11973 11442
spec 11466 11391 11467
refl 11971
law 11976
subst 11974 11970 11892 11975 11977
+ 11412 11442
+ 11413 11464
= 11979 11980
+ 10587 8
+ 10587 1
+ 5 11983
= 11982 11984
all 11985
spec 34 11387 1607
spec 11986 11388 11987
spec 11981 11391 11988
subst 11969 11971 11893 11978 11989
refl 11965
law 11991
subst 11968 11964 11893 11990 11992
+ 11412 11435
+ 11411 11464
= 11994 11995
spec 11986 11386 11987
spec 11996 11572 11997
subst 11963 11965 11894 11993 11998
refl 11959
law 12000
subst 11962 11958 11894 11999 12001
+ 11412 11428
+ 11409 11464
= 12003 12004
spec 11986 64 11987
spec 12005 11885 12006
subst 11957 11959 11895 12002 12007
refl 11953
law 12009
subst 11956 11952 11895 12008 12010
+ 11809 1
+ 17 11464
= 12012 12013
spec 10665 11387 10666
spec 12014 11886 12015
subst 11891 11953 11896 12011 12016
subst 11891 11896 11807 11951 12017
* 51 11452
* 11877 11452
+ 12019 12020
* 51 11809
* 11881 11809
+ 12022 12023
= 12024 1
+ 11452 12020
+ 11809 12023
= 12027 12012
= 12023 1
+ 11386 11391
+ 11760 12030
+ 11411 11416
+ 11762 12032
= 12033 1
+ 11388 12030
+ 64 12035
+ 11413 12032
+ 11409 12037
= 12038 11428
+ 11413 11435
+ 11411 11442
= 12040 12041
+ 11503 1
+ 5 12043
= 11506 12044
all 12045
spec 34 11388 1607
spec 12046 11386 12047
spec 12042 11391 12048
refl 12036
law 12050
subst 12039 12035 11885 12049 12051
spec 11765 12030 11766
subst 12034 12036 11886 12052 12053
* 11876 11452
+ 11770 12055
* 5 11809
* 11880 11809
+ 12057 12058
= 12059 1
+ 11760 12055
+ 11762 12058
= 12062 11763
= 12058 1
* 11876 5
* 11876 11387
+ 12065 12066
* 11880 17
* 11880 11412
+ 12068 12069
= 12070 1
+ 11386 12066
+ 11411 12069
= 12073 11435
= 12069 1
* 112 11387
* 1 12076
* 127 11412
* 5 12078
= 12079 59
= 12078 1
* 479 112
* 11380 127
= 12083 11248
refl 12082
law 12085
subst 12084 479 11387 11781 12086
= 1 12083
* 11380 1
* 127 423
= 12089 12090
all 11270
spec 86 112 1607
spec 12092 17 12093
spec 12091 112 12094
subst 12088 12082 12076 12095 12086
subst 12081 12082 11628 12087 12096
subst 12081 11628 11390 11642 12097
refl 12077
law 12099
subst 12080 12076 11390 12098 12100
* 11880 1
* 5 11256
= 12102 12103
spec 85 112 11253
spec 12104 11387 12105
subst 12075 12077 11391 12101 12106
refl 12072
law 12108
subst 12074 12066 11391 12107 12109
+ 1 12069
= 12070 12111
= 12068 1
* 1 148
* 5 146
= 12115 59
spec 11779 5 11780
refl 12114
law 12118
subst 12116 148 11385 12117 12119
spec 12104 5 12105
subst 12113 12114 11386 12120 12121
refl 12067
law 12123
subst 12112 12065 11386 12122 12124
subst 12071 12072 12030 12110 12125
* 11880 25
+ 12068 12102
= 12127 12128
* 17 262
* 12130 8
* 12130 5
* 12130 1
+ 12132 12133
= 12131 12134
all 12135
spec 74 11876 1607
spec 12136 5 12137
spec 12129 11387 12138
subst 12064 12067 12030 12126 12139
refl 12061
law 12141
subst 12063 12055 12030 12140 12142
+ 1 12058
= 12059 12144
refl 12056
law 12146
subst 12145 11770 11760 11775 12147
subst 12060 12061 12031 12143 12148
* 11881 1
+ 59 12102
= 12150 12151
spec 79 11876 10838
spec 12152 11452 12153
subst 12029 12056 12031 12149 12154
subst 12029 12031 11886 12054 12155
refl 12026
law 12157
subst 12028 12020 11886 12156 12158
+ 1 12023
= 12024 12160
= 12022 1
* 51 11387
+ 217 12163
* 51 11412
+ 5691 12165
= 12166 1
+ 5 12163
+ 17 12165
= 12169 25
spec 56 11387 1607
refl 12168
law 12172
subst 12170 12163 11387 12171 12173
+ 1 12165
= 12166 12175
spec 56 5 1607
refl 12164
law 12178
subst 12176 217 5 12177 12179
subst 12167 12168 11452 12174 12180
* 51 25
+ 5691 55
= 12182 12183
* 51 8
+ 217 55
= 12185 12186
all 12187
spec 74 51 1607
spec 12188 5 12189
spec 12184 11387 12190
subst 12162 12164 11452 12181 12191
refl 12021
law 12193
subst 12161 12019 11452 12192 12194
subst 12025 12026 11887 12159 12195
* 11882 1
+ 55 12150
= 12197 12198
spec 10928 11877 10929
spec 12199 11452 12200
subst 11884 12021 11887 12196 12201
subst 11884 11887 11807 12018 12202
* 11878 573
* 11882 11381
= 12205 12197
refl 12204
law 12207
subst 12206 573 11452 11785 12208
* 1 11381
= 11382 12210
= 781 1
+ 11877 51
+ 11881 51
= 12214 1
+ 51 11876
+ 1 12216
+ 5 216
+ 51 8
= 12218 12219
spec 34 1 1607
spec 33 51 12221
spec 12220 11876 12222
+ 11876 51
+ 1 12224
+ 11880 51
+ 5 12226
= 12227 8
+ 11880 1
+ 1 11880
= 12229 12230
spec 15 11876 1607
spec 12231 51 12232
refl 12225
law 12234
subst 12228 12224 12216 12233 12235
+ 11881 1
+ 5 12229
= 12237 12238
spec 22 11876 10708
spec 12239 51 12240
subst 12215 12225 12217 12236 12241
subst 12215 12217 11878 12223 12242
s 11877
= 1 12214
+ 11877 0
s 12246
+ 11881 0
s 12248
= 12249 193
add0 11877
law 12251
refl 12247
law 12253
subst 12250 12246 11877 12252 12254
addS 11877 0
law 12256
subst 12215 12247 12244 12255 12257
refl 12213
law 12259
subst 12245 12213 12244 12258 12260
= 781 193
= 683 1
* 2882 1
* 2818 5
= 12265 1
+ 55 423
+ 217 11603
= 12268 1
+ 1 423
+ 5 11603
= 12271 8
spec 11779 1 11780
refl 12270
law 12274
subst 12272 423 11876 12273 12275
+ 1 11603
= 12268 12277
refl 12267
law 12279
subst 12278 55 1 11315 12280
subst 12269 12270 11877 12276 12281
* 2818 1
+ 55 11256
= 12283 12284
spec 10928 112 10929
spec 12285 1 12286
subst 12266 12267 11877 12282 12287
= 683 64
refl 358
law 12290
subst 12289 249 2882 3050 12291
subst 12263 12264 11877 12288 12292
refl 572
law 12294
subst 12262 358 11877 12293 12295
subst 12212 12244 12213 12261 12296
subst 12212 12213 11878 12243 12297
refl 574
law 12299
subst 12211 572 11878 12298 12300
subst 11875 12204 11879 12209 12301
subst 11875 11879 11807 12203 12302
refl 575
law 12304
subst 11874 574 11807 12303 12305
subst 11384 11808 11397 11873 12306
subst 11384 11397 579 11803 12307
gen 12308
gen 12309
gen 12310
gen 12311
mp 584 11379 12312
intro 12313
imp 553 10138
all 12315
imp 12316 89
all 12317
imp 12318 89
imp 204 12319
all 12320
spec 12320 1 1607
spec 92 1 1607
mp 92 12322 12323
intro 12324
imp 357 10138
all 12326
imp 12327 89
all 12328
imp 12329 89
imp 509 12330
imp 12320 12331
all 12332
= 7 0
imp 12334 89
all 12335
imp 12336 89
imp 12337 562
all 12338
imp 12339 89
all 12340
imp 12341 89
imp 97 12342
ind 12320
* 6 112
s 12345
* 12346 1
* 373 0
s 12348
= 12347 12349
imp 12350 89
all 12351
imp 12352 89
imp 12337 12353
all 12354
spec 12340 0 1607
spec 181 1 1607
imp 97 186
imp 8684 12358
imp 108 1616
imp 1612 12360
all 12361
spec 125 193 1607
spec 12362 0 12363
spec 12359 1 12364
mp 12337 12365 1607
mp 97 12366 3619
mp 180 12357 12367
intro 12368
dne 12369
intro 12370
gen 12371
mp 12355 12356 12372
intro 12373
intro 12374
mp 12343 12344 12375
spec 9351 5 9352
mp 102 12377 9354
mp 509 12378 1607
mp 204 1607 12379
= 7 676
imp 12381 89
all 12382
imp 12383 89
* 8816 17
s 12385
= 10148 12386
imp 12387 89
all 12388
imp 12389 89
imp 12384 12390
all 12391
imp 12392 89
all 12393
imp 12394 89
* 514 5
= 12396 10342
imp 12397 89
all 12398
imp 12399 89
imp 12400 89
all 12401
= 113 112
imp 12403 89
all 12404
imp 12405 89
* 629 5
= 12407 10353
imp 12408 89
all 12409
imp 12410 89
imp 12411 89
all 12412
imp 12413 89
imp 10131 12414
imp 3096 12415
imp 8814 12416
imp 8807 12417
imp 8361 8864
imp 414 12419
all 12420
* 800 5
s 10378
= 12422 12423
imp 12424 89
all 12425
imp 12426 89
imp 12427 89
all 12428
imp 12429 89
imp 509 12430
imp 8945 12431
imp 12421 12432
imp 8860 12433
all 12434
= 216 634
imp 12436 89
all 12437
imp 12438 89
= 59 805
imp 12440 89
all 12441
imp 12442 89
imp 494 12443
imp 414 12444
all 12445
* 833 5
* 6486 1
s 12448
= 12447 12449
imp 12450 89
all 12451
imp 12452 89
imp 12453 89
all 12454
imp 12455 89
imp 509 12456
imp 505 12457
imp 12446 12458
imp 12439 12459
all 12460
all 12461
spec 530 112 1607
spec 12462 17 12463
spec 12435 17 12464
spec 12418 5 12465
mp 490 12466 1607
mp 501 12467 1607
spec 92 17 1607
mp 12406 12468 12469
mp 855 12470 1607
= 7 678
imp 12472 89
all 12473
imp 12474 89
* 10471 17
s 12476
= 10503 12477
imp 12478 89
all 12479
imp 12480 89
imp 12475 12481
all 12482
imp 12483 89
all 12484
imp 12485 89
= 7 1159
imp 12487 89
all 12488
imp 12489 89
* 9101 1
* 9132 17
s 12492
= 12491 12493
imp 12494 89
all 12495
imp 12496 89
imp 12490 12497
all 12498
imp 12499 89
all 12500
imp 12501 89
* 127 12477
+ 12503 17
* 10471 12504
s 12505
= 10503 12506
imp 12507 89
all 12508
imp 12509 89
imp 12475 12510
all 12511
* 17 10342
+ 12513 1
spec 12500 12514 1607
* 833 1
= 12516 5
imp 12517 89
all 12518
imp 12519 89
s 10579
* 10197 12521
* 112 12521
+ 12523 5
* 8816 12524
s 12525
= 1 12506
* 10471 1
s 12528
* 127 12529
+ 12530 1
* 10471 12531
s 12532
* 10473 12529
= 12533 12534
* 9132 1
s 12536
* 5 12537
+ 12538 1
* 9132 12539
s 12540
* 9132 5
s 12542
* 12543 12537
= 12541 12544
all 12545
spec 541 8816 1607
spec 12546 112 12547
spec 12535 5 12548
refl 12526
law 12550
subst 12527 12526 12522 12549 12551
imp 4271 89
* 10473 12477
= 10503 12554
imp 12555 89
all 12556
imp 12557 89
* 9132 262
s 12559
= 12516 12560
imp 12561 89
all 12562
imp 12563 89
* 12560 5
= 12516 12565
imp 12566 89
all 12567
imp 12568 89
imp 12564 12569
= 10423 17
imp 12571 89
all 12572
imp 12573 89
= 10423 69
imp 12575 89
all 12576
imp 12577 89
imp 12574 12578
all 12579
* 193 627
s 12581
spec 434 12582 1607
spec 12580 10197 12583
spec 12570 12521 12584
= 7 262
imp 12586 89
all 12587
imp 12588 89
= 12491 12560
imp 12590 89
all 12591
imp 12592 89
imp 10500 12593
spec 12594 1 1607
spec 209 127 10086
spec 437 1 1607
spec 436 127 12597
mp 12475 12598 1607
mp 8213 12596 12599
mp 12553 12600 1607
mp 12589 12595 12601
mp 10507 12585 12602
mp 12558 1607 12603
intro 12604
* 9132 112
s 12606
* 12560 12607
= 12491 12608
imp 12609 89
all 12610
imp 12611 89
subst 3490 1 127 1607 3494
* 1159 805
s 12614
* 12615 1
= 12616 5
imp 12617 89
all 12618
imp 12619 89
* 12521 10197
= 1 12554
* 10473 1
* 1 10473
= 12623 12624
spec 66 10197 1607
spec 12625 12521 12626
refl 12522
law 12628
subst 12622 12522 12621 12627 12629
* 6437 1
= 12631 12477
imp 12632 89
all 12633
imp 12634 89
= 12616 12607
imp 12636 89
all 12637
imp 12638 89
* 12607 5
= 12616 12640
imp 12641 89
all 12642
imp 12643 89
imp 12639 12644
* 873 838
s 12646
* 12647 1
= 12648 17
imp 12649 89
all 12650
imp 12651 89
= 12648 69
imp 12653 89
all 12654
imp 12655 89
imp 12652 12656
all 12657
spec 434 6385 1607
spec 12658 12521 12659
spec 12645 10197 12660
* 6385 17
= 12662 12521
spec 12633 17 1607
mp 12663 12664 1607
intro 12665
mp 12635 12661 12666
subst 12620 12621 12522 12630 12667
subst 12612 127 1 12613 12668
mp 12558 1607 12669
intro 12670
mp 12553 12605 12671
intro 12672
dne 12673
subst 12520 12522 12526 12552 12674
intro 12675
gen 12676
mp 12512 12515 12677
intro 12678
mp 12502 1607 12679
intro 12680
gen 12681
mp 12399 1607 12682
intro 12683
dne 12684
mp 12486 1607 12685
intro 12686
gen 12687
mp 12402 12471 12688
intro 12689
dne 12690
mp 12395 1607 12691
intro 12692
gen 12693
mp 12318 12380 12694
intro 12695
dne 12696
intro 12697
intro 12698
gen 12699
mp 12333 12376 12700
mp 12321 12325 12701
intro 12702
intro 12703
gen 12704
gen 12705
mp 571 12314 12706
intro 12707
s 148
* 17 12709
+ 12710 5
* 112 12711
s 12712
= 12713 1
* 17 17
* 5 12715
* 1 12716
* 1 17
+ 12718 11409
+ 12717 12719
+ 51 12720
s 479
* 12722 12709
= 1 12723
= 12723 1
+ 51 11409
+ 51 12718
* 12726 12727
+ 51 11387
+ 51 11385
* 12729 12730
= 12731 1
+ 12717 11409
+ 12727 12733
* 5 11390
+ 12735 11387
+ 12730 12736
= 12737 1
+ 12718 12733
+ 51 12739
+ 11385 12736
+ 51 12741
= 12742 216
+ 12735 1
+ 11385 12744
+ 11385 1
+ 12735 12746
= 12745 12747
+ 11410 8
+ 11410 1
+ 5 12750
= 12749 12751
all 12752
spec 34 12718 1607
spec 12753 12717 12754
spec 12748 11409 12755
refl 12740
law 12757
subst 12743 12739 12720 12756 12758
+ 12730 1
+ 51 12746
= 12760 12761
+ 10924 1
= 12763 12219
all 12764
spec 23 51 1607
spec 12765 12718 12766
spec 12762 12733 12767
subst 12738 12740 12721 12759 12768
* 51 12727
* 11409 12727
+ 12770 12771
* 51 12730
* 11387 12730
+ 12773 12774
= 12775 1
+ 12727 12771
+ 12730 12774
= 12778 12760
= 12774 1
+ 11409 12717
+ 11387 1
+ 1 11387
= 12782 12783
spec 15 11409 1607
spec 12784 12717 12785
* 11409 12718
+ 11700 12787
* 11387 51
* 11387 11385
+ 12789 12790
= 12791 1
+ 11409 12787
+ 11387 12790
= 12794 12782
= 12790 1
* 1 12715
* 5 12797
* 5 11389
* 17 12799
= 12800 1
* 64 12715
spec 11709 12715 11710
* 59 12715
* 69 11389
* 1 11389
= 12805 12806
= 70 12718
spec 66 5 1607
spec 12808 1 12809
refl 12804
law 12811
subst 12807 59 64 12810 12812
= 1 12805
* 148 1
* 112 59
= 12815 12816
all 12817
spec 86 5 1607
spec 12818 1 12819
spec 84 12715 12820
subst 12814 12804 12798 12821 12812
subst 12801 12804 12802 12813 12822
subst 12801 12802 12717 12803 12823
* 17 12718
* 5 12825
* 112 11385
* 17 12827
= 12828 70
= 12827 1
* 12718 17
* 11385 1
* 5 423
= 12832 12833
spec 85 17 11253
spec 12834 17 12835
* 70 17
* 148 112
= 12838 11876
= 423 11876
spec 66 17 1607
spec 12840 1 12841
refl 12837
law 12843
subst 12839 70 12718 12842 12844
= 1 12838
spec 11639 1 11640
spec 12817 17 12847
subst 12846 12837 12825 12848 12844
subst 12830 12837 12831 12845 12849
subst 12830 12831 12797 12836 12850
refl 12826
law 12852
subst 12829 12825 12797 12851 12853
* 17 423
= 11727 12855
spec 12818 17 12819
spec 12856 12718 12857
subst 12796 12826 12798 12854 12858
subst 12796 12798 12717 12824 12859
refl 12793
law 12861
subst 12795 12787 12717 12860 12862
+ 1 12790
= 12791 12864
spec 53 11409 1607
refl 12788
law 12867
subst 12865 11700 11409 12866 12868
subst 12792 12793 12781 12863 12869
* 11387 216
+ 12789 11727
= 12871 12872
* 11412 8
* 11412 5
+ 12875 11633
= 12874 12876
all 12877
spec 74 11409 1607
spec 12878 51 12879
spec 12873 12718 12880
subst 12780 12788 12781 12870 12881
subst 12780 12781 12733 12786 12882
refl 12777
law 12884
subst 12779 12771 12733 12883 12885
+ 1 12774
= 12775 12887
= 12773 1
* 51 51
* 51 12718
+ 12890 12891
* 51 11385
+ 12890 12893
= 12894 1
+ 51 12891
+ 51 12893
= 12897 216
spec 56 12718 1607
refl 12896
law 12900
subst 12898 12891 12718 12899 12901
+ 1 12893
= 12894 12903
spec 56 51 1607
refl 12892
law 12906
subst 12904 12890 51 12905 12907
subst 12895 12896 12727 12902 12908
* 51 216
+ 12890 55
= 12910 12911
spec 12188 51 12189
spec 12912 12718 12913
subst 12889 12892 12727 12909 12914
refl 12772
law 12916
subst 12888 12770 12727 12915 12917
subst 12776 12777 12734 12886 12918
* 12729 1
+ 55 11727
= 12920 12921
spec 10928 11409 10929
spec 12922 12727 12923
subst 12732 12772 12734 12919 12924
subst 12732 12734 12721 12769 12925
* 12726 532
* 12729 12709
= 12928 12920
= 12709 1
+ 12718 51
+ 1 11385
= 12746 12932
spec 15 12718 1607
spec 12933 51 12934
s 12718
+ 11385 51
= 1 12937
= 12937 1
+ 12718 0
s 12940
+ 11385 0
s 12942
= 12943 193
add0 12718
law 12945
refl 12941
law 12947
subst 12944 12940 12718 12946 12948
addS 12718 0
law 12950
subst 12939 12941 12936 12949 12951
refl 12931
law 12953
subst 12938 12931 12936 12952 12954
= 12709 193
refl 532
law 12957
subst 12956 70 12718 12842 12958
subst 12930 12936 12931 12955 12959
subst 12930 12931 12727 12935 12960
refl 12927
law 12962
subst 12929 532 12727 12961 12963
* 1 12709
= 12723 12965
= 12722 1
+ 11409 51
spec 12784 51 12785
s 11409
+ 11387 51
= 1 12971
= 12971 1
+ 11409 0
s 12974
+ 11387 0
s 12976
= 12977 193
add0 11409
law 12979
refl 12975
law 12981
subst 12978 12974 11409 12980 12982
addS 11409 0
law 12984
subst 12973 12975 12970 12983 12985
refl 12968
law 12987
subst 12972 12968 12970 12986 12988
= 12722 193
spec 12840 5 12841
refl 537
law 12992
subst 12990 69 11409 12991 12993
subst 12967 12970 12968 12989 12994
subst 12967 12968 12726 12969 12995
refl 538
law 12997
subst 12966 537 12726 12996 12998
subst 12725 12927 12728 12964 12999
subst 12725 12728 12721 12926 13000
subst 12724 538 12721 13001 12998
+ 12720 51
+ 11385 11387
+ 12735 13004
+ 13005 51
= 13006 1
+ 51 12719
+ 12717 13008
+ 12735 216
+ 51 12744
= 13010 13011
* 17 11415
+ 13013 8
+ 13013 1
+ 5 13015
= 13014 13016
all 13017
spec 34 12717 1607
spec 13018 51 13019
spec 13012 12719 13020
+ 12719 51
+ 12717 13022
+ 13004 51
+ 12735 13024
= 13025 12744
= 13024 1
+ 12718 12726
+ 11385 216
= 13029 12761
spec 12753 51 12754
spec 13030 11409 13031
+ 12718 12968
+ 11385 12971
= 13034 12746
refl 13033
law 13036
subst 13035 12968 12726 12969 13037
+ 13004 1
+ 11385 12782
= 13039 13040
+ 11410 5
+ 13042 1
= 13043 12749
all 13044
spec 23 12718 1607
spec 13045 11409 13046
spec 13041 51 13047
subst 13027 13033 13028 13038 13048
subst 13027 13028 13008 13032 13049
refl 13023
law 13051
subst 13026 13022 13008 13050 13052
+ 13005 1
+ 12735 13039
= 13054 13055
+ 13013 5
+ 13057 1
= 13058 13014
all 13059
spec 23 12717 1607
spec 13060 12719 13061
spec 13056 51 13062
subst 13007 13023 13009 13053 13063
subst 13007 13009 12721 13021 13064
s 12720
= 1 13006
+ 12720 0
s 13068
+ 13005 0
s 13070
= 13071 193
add0 12720
law 13073
refl 13069
law 13075
subst 13072 13068 12720 13074 13076
addS 12720 0
law 13078
subst 13007 13069 13066 13077 13079
refl 13003
law 13081
subst 13067 13003 13066 13080 13082
= 12713 193
= 12712 1
* 1 11409
+ 13086 5
+ 1 13087
* 17 13088
* 5 11387
+ 13090 17
+ 5 13091
* 112 13092
= 13093 1
* 17 13087
+ 70 13095
* 112 13091
+ 148 13097
= 13098 1
+ 12718 13095
+ 11385 13097
= 13101 12746
= 13097 1
* 17 13086
+ 13104 69
* 112 13090
+ 13106 479
= 13107 1
+ 12717 69
+ 12735 479
= 13110 12744
refl 13109
law 13112
subst 13111 69 11409 12991 13113
+ 1 479
= 13107 13115
= 13106 1
* 17 11409
* 1 13118
* 5 12076
= 13120 59
= 12076 1
* 11409 17
spec 12856 17 12857
* 69 17
= 12082 11876
refl 13125
law 13127
subst 13126 69 11409 12991 13128
= 1 12082
* 479 1
* 112 70
= 13131 13132
spec 11639 5 11640
spec 13133 17 13134
subst 13130 13125 13118 13135 13128
subst 13122 13125 13123 13129 13136
subst 13122 13123 12716 13124 13137
refl 13119
law 13139
subst 13121 13118 12716 13138 13140
* 12718 11409
spec 12834 11409 12835
* 70 11409
* 148 11387
= 13145 11388
refl 13144
law 13147
subst 13146 70 12718 12842 13148
= 1 13145
spec 12817 11409 12847
subst 13150 13144 13104 13151 13148
subst 13117 13144 13142 13149 13152
subst 13117 13142 13119 13143 13153
subst 13117 13119 12717 13141 13154
refl 13105
law 13156
subst 13116 13104 12717 13155 13157
subst 13108 13109 12733 13114 13158
+ 13090 1
* 112 13160
+ 13106 423
= 13161 13162
spec 11606 13086 11607
spec 13163 5 13164
subst 13103 13105 12733 13159 13165
refl 13100
law 13167
subst 13102 13095 12733 13166 13168
+ 1 13097
= 13098 13170
refl 13096
law 13172
subst 13171 70 12718 12842 13173
subst 13099 13100 12739 13169 13174
spec 11606 1 11607
spec 10774 13087 13176
subst 13094 13096 12739 13175 13177
subst 13094 12739 12720 12756 13178
= 12712 423
= 12711 1
+ 13087 1
+ 13091 5
= 13183 1
+ 13086 13
+ 13090 8
+ 5 13160
= 13186 13187
* 17 11412
+ 13189 8
+ 13189 1
+ 5 13191
= 13190 13192
all 13193
spec 34 13086 1607
spec 13194 1 13195
spec 13188 5 13196
+ 13086 8
+ 13090 18
= 13199 13160
refl 13198
law 13201
subst 13200 8 13 10965 13202
+ 13091 1
+ 13090 25
= 13204 13205
+ 13189 5
+ 13207 1
= 13208 13190
all 13209
spec 23 13086 1607
spec 13210 5 13211
spec 13206 1 13212
subst 13184 13198 13185 13203 13213
subst 13184 13185 13088 13197 13214
= 12711 13
= 12710 1
* 5 12727
* 17 12730
= 13219 1
+ 5 13086
spec 10109 13086 10110
* 5 12718
+ 10758 13223
* 17 11385
+ 10761 13225
= 13226 1
+ 5 13223
+ 17 13225
= 13229 25
= 13225 1
* 64 17
spec 11709 17 11710
* 59 17
* 69 112
= 13235 11876
refl 13234
law 13237
subst 13236 59 64 12810 13238
= 1 13235
spec 84 17 12820
subst 13240 13234 13223 13241 13238
subst 13231 13234 13232 13239 13242
subst 13231 13232 13086 13233 13243
refl 13228
law 13245
subst 13230 13223 13086 13244 13246
+ 1 13225
= 13226 13248
refl 13224
law 13250
subst 13249 10758 5 10784 13251
subst 13227 13228 13221 13247 13252
spec 10791 12718 10792
subst 13220 13224 13221 13253 13254
subst 13220 13221 13087 13222 13255
= 12710 70
refl 533
law 13258
subst 13257 532 12727 12961 13259
subst 13217 13218 13087 13256 13260
refl 534
law 13262
subst 13216 533 13087 13261 13263
subst 13181 13182 13088 13215 13264
refl 535
law 13266
subst 13180 534 13088 13265 13267
subst 13085 13089 12720 13179 13268
refl 536
law 13270
subst 13084 535 12720 13269 13271
subst 12714 13066 13003 13083 13272
subst 12714 13003 12721 13065 13273
subst 12714 12721 538 13002 13274
gen 13275
gen 13276
gen 13277
mp 542 12708 13278
intro 13279
* 4923 5
* 6385 1
s 13282
= 13281 13283
imp 13284 89
all 13285
imp 13286 89
imp 13287 89
all 13288
imp 13289 89
= 58 262
imp 13291 89
all 13292
spec 8813 193 1607
spec 329 1 1607
mp 329 13294 13295
= 113 127
imp 13297 89
all 13298
imp 13299 89
imp 750 186
imp 8646 13301
spec 12362 17 12363
spec 13302 112 13303
+ 193 5
= 13305 17
spec 551 5 1607
+ 6 17
= 13308 1
+ 51 13
+ 168 5
= 1 13311
= 13311 1
+ 2880 5
= 13314 1
+ 51 18
= 13316 216
refl 12219
law 13318
subst 13317 8 13 10965 13319
+ 2880 1
+ 51 25
= 13321 13322
spec 12765 5 12766
spec 13323 1 13324
subst 13315 12219 13310 13320 13325
= 13311 13
= 168 1
+ 5 51
spec 10109 51 10110
= 1 2904
= 2904 1
+ 5 0
s 13333
= 2912 193
add0 5
law 13336
refl 13334
law 13338
subst 13335 13333 5 13337 13339
addS 5 0
law 13341
subst 13332 13334 6 13340 13342
refl 13329
law 13344
subst 13331 13329 6 13343 13345
subst 13328 13329 10924 13330 13346
refl 7
law 13348
subst 13327 6 10924 13347 13349
subst 13313 12763 13310 13326 13350
subst 13312 7 13310 13351 13349
+ 216 5
spec 12765 1 12766
spec 12764 5 13354
= 13308 42
= 6 1
+ 1 51
spec 15 1 1607
spec 14 51 13359
= 1 13329
= 13329 1
+ 1 0
s 13363
= 13334 193
add0 1
law 13366
refl 13364
law 13368
subst 13365 13363 1 13367 13369
addS 1 0
law 13371
subst 13362 13364 193 13370 13372
refl 13358
law 13374
subst 13361 13358 193 13373 13375
subst 13357 13358 216 13360 13376
refl 13305
law 13378
subst 13356 193 216 13377 13379
subst 13309 13353 13310 13355 13380
subst 13309 13310 7 13352 13381
subst 13309 7 17 1607 13382
mp 13306 13307 13383
intro 13384
mp 553 13304 13385
mp 13300 13386 1607
mp 10131 13296 13387
* 5006 5
s 12631
= 13389 13390
imp 13391 89
all 13392
imp 13393 89
imp 13394 89
all 13395
imp 13396 89
* 4923 1
* 4922 4922
* 4922 13399
s 13400
= 13398 13401
imp 13402 89
all 13403
= 216 4922
imp 13405 89
all 13406
imp 13407 89
spec 477 510 1607
= 216 683
imp 13410 89
all 13411
imp 13412 89
imp 414 13413
imp 10290 13414
spec 421 168 1607
spec 13415 262 13416
mp 10286 13417 10321
mp 8860 13418 1607
mp 13408 13409 13419
* 5061 5
s 12616
= 13421 13422
imp 13423 89
all 13424
imp 13425 89
imp 13426 89
all 13427
imp 13428 89
* 676 17
* 676 5005
* 13430 13431
+ 13432 5
* 5006 13433
= 13434 13390
imp 13435 89
all 13436
imp 13437 89
* 249 4922
* 2252 13439
+ 13440 1
spec 13427 13441 1607
* 4923 13441
* 6385 13440
s 13444
= 13443 13445
spec 13436 13440 1607
= 13434 1
* 4923 13440
+ 13449 13398
* 5006 13432
+ 13451 13389
= 13452 1
+ 13449 13401
* 5005 5005
* 5005 13455
s 13456
+ 13451 13457
= 13458 1
* 628 13440
s 13460
+ 13449 13461
* 6981 13432
s 13463
+ 13451 13464
= 13465 1
+ 4923 628
* 13467 13440
s 13468
+ 5006 6981
* 13470 13432
s 13471
* 1 13432
s 13473
= 13472 13474
= 1 6437
= 6437 1
+ 249 168
* 13478 627
s 13479
+ 676 249
* 13481 634
s 13482
= 13483 1
+ 4922 628
s 13485
= 1 13470
+ 5006 1
+ 5005 1
s 13489
= 13488 13490
spec 11 4922 1607
spec 13491 628 13492
refl 13467
law 13494
subst 13487 13467 13486 13493 13495
= 13483 193
* 13481 1
+ 686 358
= 13498 13499
+ 678 5
* 13501 1
+ 9562 59
= 13502 13503
all 13504
spec 80 249 1607
spec 13505 168 13506
spec 13500 627 13507
refl 13480
law 13509
subst 13497 13479 13485 13508 13510
subst 13484 13486 13467 13496 13511
* 1 634
s 13513
= 6437 13514
+ 249 17
s 13516
= 1 13481
addS 249 17
law 13519
refl 13478
law 13521
subst 13518 13478 13517 13520 13522
+ 676 112
= 1 13524
refl 13516
law 13526
subst 13525 13516 127 1607 13527
subst 3392 127 13516 13528 3394
subst 10936 13517 13478 13523 13529
refl 6385
law 13531
subst 13515 676 13478 13530 13532
subst 13477 13480 13467 13512 13533
subst 13476 6385 13467 13534 13532
refl 13469
law 13536
subst 13475 13467 6385 13535 13537
+ 13449 13460
s 13539
+ 13451 13463
s 13541
= 13542 193
= 1 13471
* 13470 1
* 5006 1
* 6981 1
+ 13546 13547
= 13545 13548
+ 5061 5
* 13550 1
* 5061 1
+ 13552 59
= 13551 13553
all 13554
spec 80 4923 1607
spec 13555 628 13556
spec 13549 13440 13557
refl 13468
law 13559
subst 13544 13468 13539 13558 13560
refl 13540
law 13562
subst 13543 13539 13468 13561 13563
addS 13449 13460
law 13565
subst 13466 13540 13469 13564 13566
subst 13466 13469 13445 13538 13567
+ 13451 193
= 13458 13569
= 1 13463
= 13463 1
* 168 2252
* 627 13439
* 13573 13574
* 634 13431
* 1 13576
= 13577 13456
* 249 13430
= 1 13579
= 13579 1
* 168 5
* 249 13582
* 249 17
* 676 13584
= 13585 686
refl 13583
law 13587
subst 13586 13582 627 1607 13588
+ 13090 11385
+ 11409 13590
+ 5 13591
= 1 13585
= 13585 1
+ 5 11409
* 2882 13595
* 2818 11392
= 13597 1
+ 13595 13590
+ 11392 1
+ 17 12782
= 13600 13601
spec 10665 11409 10666
spec 13602 13590 13603
* 51 13595
* 112 13595
+ 13605 13606
* 51 11392
* 127 11392
+ 13608 13609
= 13610 1
+ 13595 13606
+ 11392 13609
= 13613 13600
= 13609 1
+ 11385 13090
+ 1 11410
= 12750 13617
spec 15 11385 1607
spec 13618 13090 13619
* 112 11409
+ 148 13621
* 127 11387
+ 146 13623
= 13624 1
+ 11385 13621
+ 11410 13623
= 13627 12750
= 13623 1
* 5 479
* 17 11380
= 13631 70
refl 13630
law 13633
subst 13632 479 11387 11781 13634
* 11385 17
* 11410 1
* 17 11256
= 13637 13638
spec 12818 112 12819
spec 13639 17 13640
* 148 17
* 146 112
= 13643 11876
refl 13642
law 13645
subst 13644 148 11385 12117 13646
= 1 13643
* 146 1
* 127 70
= 13649 13650
spec 12092 5 12093
spec 13651 17 13652
subst 13648 13642 13621 13653 13646
subst 13629 13642 13636 13647 13654
subst 13629 13636 13630 13641 13655
subst 13629 13630 13090 13635 13656
refl 13626
law 13658
subst 13628 13621 13090 13657 13659
+ 1 13623
= 13624 13661
refl 13622
law 13663
subst 13662 148 11385 12117 13664
subst 13625 13626 13616 13660 13665
* 127 25
+ 146 11256
= 13667 13668
* 262 8
+ 11258 10921
= 13670 13671
all 13672
spec 74 112 1607
spec 13673 5 13674
spec 13669 11409 13675
subst 13615 13622 13616 13666 13676
subst 13615 13616 13590 13620 13677
refl 13612
law 13679
subst 13614 13606 13590 13678 13680
+ 1 13609
= 13610 13682
= 13608 1
* 51 11409
+ 217 13685
+ 5691 12163
= 13687 1
+ 5 13685
+ 17 12163
= 13690 25
spec 56 11409 1607
refl 13689
law 13693
subst 13691 13685 11409 13692 13694
+ 1 12163
= 13687 13696
refl 13686
law 13698
subst 13697 217 5 12177 13699
subst 13688 13689 13595 13695 13700
spec 12184 11409 12190
subst 13684 13686 13595 13701 13702
refl 13607
law 13704
subst 13683 13605 13595 13703 13705
subst 13611 13612 13599 13681 13706
spec 12285 13595 12286
subst 13598 13607 13599 13707 13708
subst 13598 13599 13592 13604 13709
* 2882 13582
* 2818 13584
= 13712 12283
= 13584 1
* 2880 5
* 2882 17
= 13716 1
+ 217 69
+ 5691 479
= 13719 1
+ 5 69
+ 17 479
= 13722 25
refl 13721
law 13724
subst 13723 69 11409 12991 13725
= 13719 13115
refl 13718
law 13728
subst 13727 217 5 12177 13729
subst 13720 13721 13595 13726 13730
= 12264 12267
spec 10928 17 10929
spec 13732 5 13733
subst 13717 13718 13595 13731 13734
= 13584 12718
refl 13582
law 13737
subst 13736 168 2880 2925 13738
subst 13714 13715 13595 13735 13739
refl 13711
law 13741
subst 13713 13582 13595 13740 13742
* 1 13584
= 13585 13744
subst 13745 249 2882 3050 13588
subst 13594 13711 13596 13743 13746
subst 13594 13596 13592 13710 13747
subst 13593 13583 13592 13748 13588
+ 5 11385
* 2880 13750
+ 17 11410
* 2882 13752
= 13753 1
+ 11409 13090
+ 13750 13755
+ 11387 13189
+ 13752 13757
= 13758 1
+ 11385 13755
+ 5 13760
+ 11410 13757
+ 17 13762
= 13763 25
= 13762 1
+ 11409 13616
+ 11410 13189
+ 11387 13767
= 13768 12782
refl 13766
law 13770
subst 13769 13616 13590 13620 13771
+ 11410 12782
+ 11387 12750
= 13773 13774
+ 11519 8
+ 11519 1
+ 5 13777
= 13776 13778
all 13779
spec 34 11385 1607
spec 13780 11409 13781
spec 13775 13090 13782
subst 13765 13766 13591 13772 13783
refl 13761
law 13785
subst 13764 13760 13591 13784 13786
+ 13752 1
+ 17 12750
= 13788 13789
spec 10665 11385 10666
spec 13790 13755 13791
subst 13759 13761 13592 13787 13792
* 51 13750
* 17 13750
+ 13794 13795
* 51 13752
* 112 13752
+ 13797 13798
= 13799 1
+ 13750 13795
+ 13752 13798
= 13802 13788
= 13798 1
+ 69 13225
* 112 11410
+ 479 13806
= 13807 1
+ 11409 13225
+ 11387 13806
= 13810 12782
= 13806 1
* 11409 112
spec 12856 112 12857
* 479 127
= 13815 11248
refl 13235
law 13817
subst 13816 69 11409 12991 13818
= 1 13815
spec 13133 112 13134
subst 13820 13235 13225 13821 13818
subst 13812 13235 13813 13819 13822
subst 13812 13813 13090 13814 13823
refl 13809
law 13825
subst 13811 13225 13090 13824 13826
+ 1 13806
= 13807 13828
refl 13805
law 13830
subst 13829 69 11409 12991 13831
subst 13808 13809 13755 13827 13832
* 112 25
+ 479 423
= 13834 13835
spec 11606 5 11607
spec 13836 11385 13837
subst 13804 13805 13755 13833 13838
refl 13801
law 13840
subst 13803 13795 13755 13839 13841
+ 1 13798
= 13799 13843
= 13797 1
+ 217 12893
* 51 11410
+ 5691 13847
= 13848 1
+ 5 12893
+ 17 13847
= 13851 25
spec 56 11385 1607
refl 13850
law 13854
subst 13852 12893 11385 13853 13855
+ 1 13847
= 13848 13857
refl 13846
law 13859
subst 13858 217 5 12177 13860
subst 13849 13850 13750 13856 13861
spec 12184 11385 12190
subst 13845 13846 13750 13862 13863
refl 13796
law 13865
subst 13844 13794 13750 13864 13866
subst 13800 13801 13756 13842 13867
spec 13732 13750 13733
subst 13754 13796 13756 13868 13869
subst 13754 13756 13592 13793 13870
* 2880 2252
* 2882 13430
= 13873 12264
= 13430 1
* 2882 5
* 2818 17
= 13877 1
+ 217 148
+ 5691 146
= 13880 1
+ 5 148
+ 17 146
= 13883 25
refl 13882
law 13885
subst 13884 148 11385 12117 13886
+ 1 146
= 13880 13888
refl 13879
law 13890
subst 13889 217 5 12177 13891
subst 13881 13882 13750 13887 13892
spec 12285 5 12286
subst 13878 13879 13750 13893 13894
= 13430 12718
refl 2252
law 13897
subst 13896 249 2882 3050 13898
subst 13875 13876 13750 13895 13899
refl 13872
law 13901
subst 13874 2252 13750 13900 13902
* 1 13430
= 13579 13904
refl 13573
law 13906
subst 13905 168 2880 2925 13907
subst 13581 13872 13751 13903 13908
subst 13581 13751 13592 13871 13909
subst 13581 13592 13583 13749 13910
subst 13581 13583 4922 13589 13911
subst 13580 13573 4922 13912 13907
* 5005 1
= 13914 13456
= 1 13576
= 13576 1
* 627 249
* 13918 4922
* 634 676
* 13920 5005
* 1 5005
= 13921 13922
* 634 1
= 13924 13513
spec 66 627 1607
spec 13925 249 13926
refl 13919
law 13928
subst 13923 13918 4922 13927 13929
= 1 13921
* 13920 1
* 634 686
= 13932 13933
* 805 5
* 13935 1
* 805 59
= 13936 13937
all 13938
spec 86 627 1607
spec 13939 249 13940
spec 13934 4922 13941
subst 13931 13919 13574 13942 13929
subst 13917 13919 13399 13930 13943
refl 13574
law 13945
subst 13916 13574 13399 13944 13946
refl 13400
law 13948
subst 13915 13399 13574 13947 13949
subst 13578 4922 13573 13913 13950
* 13430 1
* 6981 13952
* 13579 13924
= 13953 13954
* 7000 59
* 805 1
* 683 13957
= 13956 13958
all 13959
* 4701 59
* 921 70
= 13961 13962
all 13963
all 13964
spec 485 168 1607
spec 13965 627 13966
spec 13960 2252 13967
spec 13955 13439 13968
subst 13572 13575 13400 13951 13969
refl 13460
law 13971
subst 13571 13460 13400 13970 13972
refl 13454
law 13974
subst 13570 13400 13460 13973 13975
subst 13459 13462 13445 13568 13976
+ 13451 1
= 13452 13978
refl 13450
law 13980
subst 13979 13398 13401 1607 13981
subst 13453 13454 13445 13977 13982
+ 13432 1
* 5006 13984
+ 13451 13546
= 13985 13986
* 5061 8
+ 13421 13552
= 13988 13989
all 13990
spec 74 4923 1607
spec 13991 13440 13992
spec 13987 1 13993
subst 13448 13450 13445 13983 13994
mp 13446 13447 13995
intro 13996
mp 13438 13442 13997
intro 13998
mp 13429 1607 13999
intro 14000
gen 14001
mp 13404 13420 14002
intro 14003
dne 14004
mp 13397 1607 14005
intro 14006
gen 14007
mp 13293 13388 14008
intro 14009
dne 14010
mp 13290 1607 14011
intro 14012
gen 14013
mp 508 1607 14014
intro 14015
dne 14016
intro 14017
intro 14018
intro 14019
intro 14020
gen 14021
gen 14022
gen 14023
gen 14024
mp 531 13280 14025
intro 14026
* 11380 69
= 14028 1
* 112 83
* 112 69
* 127 14031
= 14032 1
* 112 11708
* 146 148
= 1 14035
spec 13651 70 13652
refl 481
law 14038
subst 14036 481 14034 14037 14039
= 14032 11256
= 14031 1
* 17 148
= 1 14043
= 14043 1
= 14043 70
refl 11708
law 14047
subst 14046 70 12718 12842 14048
subst 14045 13223 13086 13244 14049
subst 14044 11708 13086 14050 14048
* 17 64
= 13621 1
* 1 69
= 13630 59
refl 14054
law 14056
subst 14055 69 11409 12991 14057
* 12718 5
spec 12834 5 12835
* 70 5
= 13642 12718
refl 14061
law 14063
subst 14062 70 12718 12842 14064
= 1 13642
spec 12817 5 12847
subst 14066 14061 14052 14067 14064
subst 14053 14061 14059 14065 14068
subst 14053 14059 14054 14060 14069
subst 14053 14054 13086 14058 14070
= 14031 423
refl 83
law 14073
subst 14072 59 64 12810 14074
subst 14042 14052 13086 14071 14075
subst 14042 13086 11708 14051 14076
refl 14030
law 14078
subst 14041 83 11708 14077 14079
subst 14033 14034 481 14040 14080
spec 12091 59 12094
subst 14029 14030 481 14081 14082
gen 14083
gen 14084
gen 14085
gen 14086
mp 486 14027 14087
intro 14088
spec 468 1 1607
mp 414 14090 1607
* 168 1
* 17 12715
s 14093
= 14092 14094
imp 14095 89
all 14096
imp 14097 89
s 59
* 6 14099
= 14100 472
spec 14096 14099 1607
s 64
* 193 14103
* 1 1
* 1 14105
s 14106
= 14104 14107
subst 3585 5 193 1607 3617
* 6 5
s 14110
* 3391 14111
= 14112 1
+ 14105 14106
+ 14105 14114
+ 14105 14115
+ 1 14116
+ 1 14117
+ 1 14118
+ 51 14119
+ 51 14120
* 193 193
* 193 14122
s 14123
* 6 6
* 6 14125
s 14126
= 1 14127
= 14127 1
+ 14120 51
+ 470 471
+ 470 14131
+ 470 14132
+ 5 14133
+ 5 14134
+ 5 14135
+ 51 14136
+ 14137 51
= 14138 1
+ 14119 51
+ 51 14140
+ 14136 51
+ 51 14142
= 14143 216
= 14142 1
+ 51 14118
+ 1 14146
spec 12220 14118 12222
+ 14118 51
+ 1 14149
+ 14135 51
+ 5 14151
= 14152 8
= 14151 1
+ 51 14117
+ 1 14155
spec 12220 14117 12222
+ 14117 51
+ 1 14158
+ 14134 51
+ 5 14160
= 14161 8
= 14160 1
+ 51 14116
+ 1 14164
spec 12220 14116 12222
+ 14116 51
+ 1 14167
+ 14133 51
+ 5 14169
= 14170 8
= 14169 1
+ 51 14115
+ 14105 14173
+ 470 216
+ 470 1
+ 51 14176
= 14175 14177
+ 12715 8
+ 12715 1
+ 5 14180
= 14179 14181
all 14182
spec 34 14105 1607
spec 14183 51 14184
spec 14178 14115 14185
+ 14115 51
+ 14105 14187
+ 14132 51
+ 470 14189
= 14190 14176
= 14189 1
+ 51 14114
+ 14105 14193
spec 14178 14114 14185
+ 14114 51
+ 14105 14196
+ 14131 51
+ 470 14198
= 14199 14176
= 14198 1
+ 51 14106
+ 14105 14202
spec 14178 14106 14185
+ 14106 51
+ 14105 14205
+ 471 51
+ 470 14207
= 14208 14176
+ 471 1
+ 1 471
= 14210 14211
spec 15 14106 1607
spec 14212 51 14213
refl 14206
law 14215
subst 14209 14205 14202 14214 14216
+ 14131 1
+ 470 14210
= 14218 14219
+ 12715 5
+ 14221 1
= 14222 14179
all 14223
spec 23 14105 1607
spec 14224 14106 14225
spec 14220 51 14226
subst 14201 14206 14203 14217 14227
subst 14201 14203 14193 14204 14228
refl 14197
law 14230
subst 14200 14196 14193 14229 14231
+ 14132 1
+ 470 14218
= 14233 14234
spec 14224 14114 14225
spec 14235 51 14236
subst 14192 14197 14194 14232 14237
subst 14192 14194 14173 14195 14238
refl 14188
law 14240
subst 14191 14187 14173 14239 14241
+ 14133 1
+ 470 14233
= 14243 14244
spec 14224 14115 14225
spec 14245 51 14246
subst 14172 14188 14174 14242 14247
subst 14172 14174 14164 14186 14248
refl 14168
law 14250
subst 14171 14167 14164 14249 14251
+ 14134 1
+ 5 14243
= 14253 14254
spec 22 14116 10708
spec 14255 51 14256
subst 14163 14168 14165 14252 14257
subst 14163 14165 14155 14166 14258
refl 14159
law 14260
subst 14162 14158 14155 14259 14261
+ 14135 1
+ 5 14253
= 14263 14264
spec 22 14117 10708
spec 14265 51 14266
subst 14154 14159 14156 14262 14267
subst 14154 14156 14146 14157 14268
refl 14150
law 14270
subst 14153 14149 14146 14269 14271
+ 14136 1
+ 5 14263
= 14273 14274
spec 22 14118 10708
spec 14275 51 14276
subst 14145 14150 14147 14272 14277
subst 14145 14147 14120 14148 14278
refl 14141
law 14280
subst 14144 14140 14120 14279 14281
+ 14137 1
+ 51 14273
= 14283 14284
spec 12765 14119 12766
spec 14285 51 14286
subst 14139 14141 14121 14282 14287
s 14120
= 1 14138
+ 14120 0
s 14291
+ 14137 0
s 14293
= 14294 193
add0 14120
law 14296
refl 14292
law 14298
subst 14295 14291 14120 14297 14299
addS 14120 0
law 14301
subst 14139 14292 14289 14300 14302
refl 14130
law 14304
subst 14290 14130 14289 14303 14305
= 14127 193
= 14126 1
+ 1 14105
+ 1 14309
+ 51 14310
* 216 14311
+ 5 470
+ 5 14313
+ 51 14314
* 10924 14315
= 14316 1
+ 1 14115
+ 14311 14318
+ 5 14132
+ 14315 14320
= 14321 1
+ 14310 14318
+ 51 14323
+ 14314 14320
+ 51 14325
= 14326 216
= 14325 1
+ 14309 14318
+ 1 14329
+ 14313 14320
+ 5 14331
= 14332 8
= 14331 1
+ 14105 14318
+ 1 14335
+ 470 14320
+ 5 14337
= 14338 8
+ 470 8
+ 5 14176
= 14340 14341
spec 14183 1 14184
spec 14342 14115 14343
refl 14336
law 14345
subst 14339 14335 14117 14344 14346
+ 14313 1
= 14348 14341
spec 22 14105 10708
spec 14349 14318 14350
subst 14334 14336 14118 14347 14351
refl 14330
law 14353
subst 14333 14329 14118 14352 14354
+ 14314 1
+ 5 14348
= 14356 14357
spec 22 14309 10708
spec 14358 14318 14359
subst 14328 14330 14119 14355 14360
refl 14324
law 14362
subst 14327 14323 14119 14361 14363
+ 14315 1
+ 51 14356
= 14365 14366
spec 12765 14310 12766
spec 14367 14318 14368
subst 14322 14324 14120 14364 14369
* 51 14311
* 1 14311
+ 14371 14372
* 51 14315
* 5 14315
+ 14374 14375
= 14376 1
+ 14311 14372
+ 14315 14375
= 14379 14365
= 14375 1
* 1 14310
+ 52 14382
* 5 14314
+ 10758 14384
= 14385 1
+ 1 14382
+ 5 14384
= 14388 8
= 14384 1
* 1 14309
+ 14105 14391
* 5 14313
+ 470 14393
= 14394 14176
* 5 8
+ 470 59
= 14396 14397
spec 73 1 10812
spec 14398 14105 14399
refl 14392
law 14401
subst 14395 14391 14114 14400 14402
spec 14398 14309 14399
subst 14390 14392 14115 14403 14404
refl 14387
law 14406
subst 14389 14382 14115 14405 14407
+ 1 14384
= 14385 14409
refl 14383
law 14411
subst 14410 52 1 10820 14412
subst 14386 14387 14318 14408 14413
spec 10827 14310 10828
subst 14381 14383 14318 14414 14415
refl 14378
law 14417
subst 14380 14372 14318 14416 14418
+ 1 14375
= 14376 14420
= 14374 1
* 51 14310
+ 12890 14423
* 51 14314
+ 12890 14425
= 14426 1
+ 51 14423
+ 51 14425
= 14429 216
= 14425 1
* 51 14309
+ 55 14432
* 51 14313
+ 217 14434
= 14435 1
+ 1 14432
+ 5 14434
= 14438 8
= 14434 1
* 51 14105
+ 55 14441
* 51 470
+ 217 14443
= 14444 1
+ 1 14441
+ 5 14443
= 14447 8
spec 56 14105 1607
refl 14446
law 14450
subst 14448 14441 14105 14449 14451
+ 1 14443
= 14444 14453
refl 14442
law 14455
subst 14454 55 1 11315 14456
subst 14445 14446 14309 14452 14457
spec 12188 1 12189
spec 12187 14105 14459
subst 14440 14442 14309 14458 14460
refl 14437
law 14462
subst 14439 14432 14309 14461 14463
+ 1 14434
= 14435 14465
refl 14433
law 14467
subst 14466 55 1 11315 14468
subst 14436 14437 14310 14464 14469
spec 12187 14309 14459
subst 14431 14433 14310 14470 14471
refl 14428
law 14473
subst 14430 14423 14310 14472 14474
+ 1 14425
= 14426 14476
refl 14424
law 14478
subst 14477 12890 51 12905 14479
subst 14427 14428 14311 14475 14480
spec 12912 14310 12913
subst 14422 14424 14311 14481 14482
refl 14373
law 14484
subst 14421 14371 14311 14483 14485
subst 14377 14378 14319 14419 14486
spec 10928 1 10929
spec 10927 14311 14488
subst 14317 14373 14319 14487 14489
subst 14317 14319 14120 14370 14490
* 216 14122
* 10924 14125
= 14493 10925
= 14125 1
* 216 216
* 10924 10924
= 14497 1
+ 216 14309
spec 12764 14309 13354
* 1 216
+ 12910 14501
* 51 10924
* 5 10924
+ 14503 14504
= 14505 1
+ 216 14501
+ 10924 14504
= 14508 12763
= 14504 1
+ 52 14105
+ 10758 470
+ 1 470
= 14512 14513
refl 14511
law 14515
subst 14514 52 1 10820 14516
spec 10827 1 10828
subst 14510 14511 14309 14517 14518
refl 14507
law 14520
subst 14509 14501 14309 14519 14521
+ 1 14504
= 14505 14523
= 14503 1
+ 12890 217
= 14526 1
+ 51 55
+ 51 217
= 14529 216
refl 14528
law 14531
subst 14530 55 1 11315 14532
+ 1 217
= 14526 14534
refl 12911
law 14536
subst 14535 12890 51 12905 14537
subst 14527 14528 216 14533 14538
spec 12912 1 12913
subst 14525 12911 216 14539 14540
refl 14502
law 14542
subst 14524 12910 216 14541 14543
subst 14506 14507 14499 14522 14544
spec 10927 216 14488
subst 14498 14502 14499 14545 14546
subst 14498 14499 14311 14500 14547
* 216 193
* 10924 6
= 14550 10925
refl 14549
law 14552
subst 14551 193 216 13377 14553
* 1 6
= 14125 14555
refl 14122
law 14557
subst 14556 193 216 13377 14558
subst 14495 14549 14496 14554 14559
subst 14495 14496 14311 14548 14560
refl 14492
law 14562
subst 14494 14122 14311 14561 14563
* 1 14125
= 14126 14565
refl 14123
law 14567
subst 14566 193 216 13377 14568
subst 14308 14492 14312 14564 14569
subst 14308 14312 14120 14491 14570
refl 14124
law 14572
subst 14307 14123 14120 14571 14573
subst 14129 14289 14130 14306 14574
subst 14129 14130 14121 14288 14575
subst 14128 14124 14121 14576 14573
+ 51 216
+ 51 14309
* 14578 14579
+ 51 10924
+ 51 14313
* 14581 14582
= 14583 1
+ 1 14318
+ 51 14585
+ 14579 14586
+ 5 14320
+ 51 14588
+ 14582 14589
= 14590 1
+ 14309 14586
+ 51 14592
+ 14313 14589
+ 51 14594
= 14595 216
= 14594 1
+ 14105 14586
+ 1 14598
+ 470 14589
+ 5 14600
= 14601 8
= 14600 1
+ 14105 14585
+ 51 14604
+ 470 14588
+ 51 14606
= 14607 216
= 14606 1
spec 14342 14318 14343
subst 14609 14336 14118 14347 14610
refl 14605
law 14612
subst 14608 14604 14118 14611 14613
spec 14178 14585 14185
subst 14603 14605 14146 14614 14615
refl 14599
law 14617
subst 14602 14598 14146 14616 14618
spec 14349 14586 14350
subst 14597 14599 14147 14619 14620
subst 14597 14147 14120 14148 14621
refl 14593
law 14623
subst 14596 14592 14120 14622 14624
+ 14582 1
+ 51 14348
= 14626 14627
spec 12765 14309 12766
spec 14628 14586 14629
subst 14591 14593 14121 14625 14630
* 51 14579
* 216 14579
+ 14632 14633
* 51 14582
* 10924 14582
+ 14635 14636
= 14637 1
+ 14579 14633
+ 14582 14636
= 14640 14626
= 14636 1
+ 1 14114
+ 14579 14643
+ 5 14131
+ 14582 14645
= 14646 1
+ 14309 14643
+ 51 14648
+ 14313 14645
+ 51 14650
= 14651 216
= 14650 1
+ 14105 14643
+ 1 14654
+ 470 14645
+ 5 14656
= 14657 8
spec 14342 14114 14343
refl 14655
law 14660
subst 14658 14654 14318 14659 14661
spec 14349 14643 14350
subst 14653 14655 14585 14662 14663
refl 14649
law 14665
subst 14652 14648 14585 14664 14666
spec 14628 14643 14629
subst 14647 14649 14586 14667 14668
* 1 14579
+ 14632 14670
* 5 14582
+ 14635 14672
= 14673 1
+ 14579 14670
+ 14582 14672
= 14676 14626
= 14672 1
+ 52 14391
+ 10758 14393
= 14680 1
+ 1 14391
+ 5 14393
= 14683 8
refl 14682
law 14685
subst 14684 14391 14114 14400 14686
+ 1 14393
= 14680 14688
refl 14679
law 14690
subst 14689 52 1 10820 14691
subst 14681 14682 14643 14687 14692
spec 10827 14309 10828
subst 14678 14679 14643 14693 14694
refl 14675
law 14696
subst 14677 14670 14643 14695 14697
+ 1 14672
= 14673 14699
= 14635 1
+ 12890 14432
+ 12890 14434
= 14703 1
+ 51 14432
+ 51 14434
= 14706 216
refl 14705
law 14708
subst 14707 14432 14309 14461 14709
= 14703 14465
refl 14702
law 14712
subst 14711 12890 51 12905 14713
subst 14704 14705 14579 14710 14714
spec 12912 14309 12913
subst 14701 14702 14579 14715 14716
refl 14671
law 14718
subst 14700 14632 14579 14717 14719
subst 14674 14675 14644 14698 14720
spec 10927 14579 14488
subst 14642 14671 14644 14721 14722
subst 14642 14644 14586 14669 14723
refl 14639
law 14725
subst 14641 14633 14586 14724 14726
+ 1 14636
= 14637 14728
refl 14634
law 14730
subst 14729 14632 14579 14717 14731
subst 14638 14639 14587 14727 14732
* 14581 1
+ 55 10925
= 14734 14735
spec 10928 216 10929
spec 14736 14579 14737
subst 14584 14634 14587 14733 14738
subst 14584 14587 14121 14631 14739
* 193 1
s 14741
* 14578 14742
* 14581 14111
= 14744 14734
= 14111 1
+ 14309 51
+ 14313 51
= 14748 1
+ 51 14105
+ 1 14750
spec 12220 14105 12222
+ 14105 51
+ 1 14753
+ 470 51
+ 5 14755
= 14756 8
= 14176 14513
spec 15 14105 1607
spec 14758 51 14759
refl 14754
law 14761
subst 14757 14753 14750 14760 14762
spec 14349 51 14350
subst 14749 14754 14751 14763 14764
subst 14749 14751 14579 14752 14765
s 14309
= 1 14748
+ 14309 0
s 14769
+ 14313 0
s 14771
= 14772 193
add0 14309
law 14774
refl 14770
law 14776
subst 14773 14769 14309 14775 14777
addS 14309 0
law 14779
subst 14749 14770 14767 14778 14780
refl 14747
law 14782
subst 14768 14747 14767 14781 14783
= 14111 193
= 14110 1
* 216 1
* 10924 5
= 14788 1
+ 55 14105
+ 217 470
= 14791 14513
refl 14790
law 14793
subst 14792 55 1 11315 14794
spec 10927 1 14488
subst 14789 14790 14309 14795 14796
= 14110 64
refl 14741
law 14799
subst 14798 193 216 13377 14800
subst 14786 14787 14309 14797 14801
refl 14742
law 14803
subst 14785 14741 14309 14802 14804
subst 14746 14767 14747 14784 14805
subst 14746 14747 14579 14766 14806
refl 14743
law 14808
subst 14745 14742 14579 14807 14809
* 1 14111
= 14112 14811
s 193
= 3391 1
+ 216 51
+ 10924 51
= 14816 1
+ 51 13358
+ 51 13329
= 14819 216
refl 14818
law 14821
subst 14820 13358 216 13360 14822
spec 12764 51 13354
subst 14817 14818 14578 14823 14824
s 216
= 1 14816
+ 216 0
s 14828
+ 10924 0
s 14830
= 14831 193
add0 216
law 14833
refl 14829
law 14835
subst 14832 14828 216 14834 14836
addS 216 0
law 14838
subst 14817 14829 14826 14837 14839
refl 14815
law 14841
subst 14827 14815 14826 14840 14842
= 3391 193
refl 14813
law 14845
subst 14844 193 216 13377 14846
subst 14814 14826 14815 14843 14847
subst 14814 14815 14578 14825 14848
* 14813 14742
refl 14850
law 14851
subst 14812 14813 14578 14849 14852
subst 14113 14743 14580 14810 14853
subst 14113 14580 14121 14740 14854
subst 14113 14121 14124 14577 14855
subst 14108 193 5 14109 14856
mp 14101 14102 14857
intro 14858
mp 14098 1607 14859
intro 14860
gen 14861
mp 196 14091 14862
intro 14863
dne 14864
intro 14865
gen 14866
mp 478 14089 14867
intro 14868
spec 198 1 1607
= 0 1
imp 14871 89
imp 414 14872
spec 189 0 1607
spec 14873 1 14874
mp 414 14875 1607
subst 3490 1 0 1607 3494
mp 14871 14876 14877
intro 14878
mp 192 14870 14879
intro 14880
gen 14881
mp 469 14869 14882
intro 14883
= 8 249
imp 14885 89
all 14886
imp 14887 89
imp 14888 453
imp 414 14889
all 14890
imp 14891 457
imp 14892 89
imp 14893 89
imp 414 14894
imp 14895 89
imp 14896 89
all 14897
imp 14898 89
imp 465 14899
all 14900
= 8 0
imp 14902 89
all 14903
imp 14904 89
imp 14905 453
imp 414 14906
all 14907
imp 14908 200
imp 14909 89
imp 14910 89
imp 414 14911
imp 14912 89
imp 14913 89
all 14914
imp 14915 89
ind 465
= 59 168
imp 14918 89
all 14919
imp 14920 89
imp 14905 14921
imp 414 14922
all 14923
imp 102 89
imp 14924 14925
imp 14926 89
imp 14927 89
imp 329 14928
imp 14929 89
spec 14914 193 1607
mp 329 1607 13295
= 216 0
imp 14933 89
all 14934
imp 14935 89
spec 181 0 1607
spec 2965 0 3504
mp 414 14938 1607
mp 14905 14939 1607
mp 14936 14937 14940
intro 14941
dne 14942
intro 14943
intro 14944
gen 14945
mp 14924 1607 14946
mp 102 14947 9354
intro 14948
mp 14927 14932 14949
intro 14950
mp 14930 14931 14951
intro 14952
mp 14916 14917 14953
= 8 676
imp 14955 89
all 14956
imp 14957 89
imp 14958 453
imp 414 14959
all 14960
imp 750 89
imp 14961 14962
imp 14963 89
imp 14964 89
imp 414 14965
imp 14966 89
imp 14967 89
all 14968
imp 14969 89
* 5 168
= 216 14971
imp 14972 89
all 14973
imp 14974 89
* 17 249
= 59 14976
imp 14977 89
all 14978
imp 14979 89
imp 14888 14980
imp 414 14981
all 14982
= 113 14971
imp 14984 89
all 14985
imp 14986 89
imp 14987 89
imp 14983 14988
imp 14989 89
imp 14990 89
imp 14975 14991
imp 14992 89
spec 14968 14555 1607
= 216 168
imp 14995 89
all 14996
imp 14997 89
spec 421 1 1607
spec 420 6 14999
mp 414 15000 1607
spec 329 5 1607
mp 14998 15001 15002
mp 14975 1607 15003
= 1 168
imp 15005 89
= 70 112
imp 15007 89
all 15008
imp 15009 89
= 70 148
imp 15011 89
all 15012
imp 15013 89
imp 15010 15014
spec 434 1 1607
spec 433 5 15016
spec 15015 168 15017
imp 494 546
imp 414 15019
spec 15020 1 1607
mp 414 15021 1607
spec 436 17 12597
spec 209 168 10086
mp 14888 15024 1607
mp 15006 15025 1607
mp 357 15023 15026
mp 449 15022 15027
mp 453 15018 15028
mp 14980 1607 15029
intro 15030
= 64 14971
spec 14978 5 1607
= 12718 14976
subst 3490 1 168 1607 3494
* 1 249
= 358 15036
spec 66 168 1607
spec 15037 5 15038
subst 15034 168 1 15035 15039
mp 15032 15033 15040
intro 15041
mp 14980 1607 15042
intro 15043
mp 15006 15031 15044
intro 15045
dne 15046
intro 15047
intro 15048
gen 15049
mp 14983 1607 15050
= 8 14971
imp 15052 89
all 15053
imp 15054 89
spec 8464 1 8465
spec 10244 14555 15056
mp 121 15057 1607
spec 444 1 1607
spec 443 6 15059
mp 14998 15060 15002
mp 15055 15058 15061
mp 14987 15051 15062
intro 15063
mp 14990 15004 15064
intro 15065
mp 14993 14994 15066
intro 15067
intro 15068
mp 121 1607 1607
intro 15070
intro 15071
mp 458 1607 15072
intro 15073
dne 15074
mp 121 15069 15075
intro 15076
mp 456 1607 1607
intro 15078
intro 15079
mp 458 1607 15080
intro 15081
dne 15082
mp 456 15077 15083
intro 15084
mp 459 1607 1607
intro 15086
intro 15087
mp 461 1607 15088
intro 15089
dne 15090
mp 459 15085 15091
intro 15092
mp 461 1607 8624
intro 15094
dne 15095
mp 414 15093 15096
intro 15097
mp 462 15098 1607
mp 14970 1607 15099
intro 15100
gen 15101
mp 464 1607 15102
intro 15103
dne 15104
intro 15105
gen 15106
mp 14901 14954 15107
gen 15108
mp 467 14884 15109
intro 15110
+ 10761 1
= 15112 69
imp 15113 89
all 15114
imp 15115 89
= 25 10761
imp 15117 89
all 15118
imp 15119 89
= 113 11592
imp 15121 89
all 15122
imp 15123 89
+ 11592 1
= 15125 5
imp 15126 89
all 15127
imp 15128 89
imp 15129 121
imp 15124 15130
spec 10245 10758 10246
spec 15131 59 15132
= 5 10758
spec 2393 10758 2394
= 1 10761
refl 10758
law 15137
subst 15136 10758 5 10784 15138
mp 15134 15135 15139
mp 15120 15133 15140
= 15125 148
imp 15142 89
all 15143
imp 15144 89
imp 414 15145
imp 12406 15146
= 147 11603
imp 15148 89
all 15149
imp 15150 89
imp 108 15151
imp 3096 15152
all 15153
= 2187 112
imp 15155 89
all 15156
imp 15157 89
* 262 17
+ 15159 1
= 15160 148
imp 15161 89
all 15162
imp 15163 89
imp 108 15164
imp 15158 15165
all 15166
all 15167
spec 157 5 1607
spec 15168 5 15169
spec 15154 51 15170
spec 15147 1 15171
mp 8659 15172 8661
mp 414 15173 1607
mp 15116 15141 15174
intro 15175
gen 15176
gen 15177
mp 445 15111 15178
intro 15179
+ 2904 1
= 15181 13329
imp 15182 89
all 15183
imp 15184 89
= 2846 18
imp 15186 89
all 15187
imp 15188 89
imp 15189 2542
all 15190
spec 166 5 1607
spec 15191 1 15192
spec 164 51 15193
= 169 13329
imp 15195 89
all 15196
imp 15197 89
= 15181 168
imp 15199 89
all 15200
imp 15201 89
+ 2909 1
= 15203 249
imp 15204 89
all 15205
imp 15206 89
= 15203 5
imp 15208 89
all 15209
imp 15210 89
imp 1616 15211
imp 15207 15212
+ 2830 1
= 15214 17
imp 15215 89
all 15216
imp 15217 89
= 15214 5
imp 15219 89
all 15220
imp 15221 89
imp 108 15222
imp 15218 15223
all 15224
spec 125 13329 1607
spec 15225 6 15226
spec 15213 13358 15227
= 13329 6
imp 13332 15211
spec 110 13329 1607
spec 15230 6 15231
refl 6
law 15233
subst 15005 6 10924 13347 15234
subst 13332 10924 6 15235 13330
mp 15229 15232 15236
mp 15202 15228 15237
= 7 13329
imp 15239 89
all 15240
imp 15241 89
= 780 168
imp 15243 89
all 15244
imp 15245 89
imp 186 1616
imp 15246 15247
spec 8723 193 8724
spec 15248 13358 15249
mp 173 15250 1607
= 193 13358
imp 13357 186
spec 110 193 1607
spec 15253 13358 15254
subst 13361 13358 216 13360 13375
subst 13357 216 13358 15256 13377
mp 15252 15255 15257
mp 15242 15251 15258
mp 15198 15238 15259
mp 15185 15194 15260
intro 15261
gen 15262
gen 15263
mp 438 15180 15264
intro 15265
= 11256 479
imp 15267 89
all 15268
imp 15269 89
* 112 64
= 15271 69
spec 15268 64 1607
* 127 11409
= 15274 1
* 423 5
* 11603 17
= 15277 12718
refl 15276
law 15279
subst 15278 423 17 1607 15280
= 1 15277
spec 12092 1 12093
spec 11638 5 15283
subst 15282 15276 15271 15284 15280
subst 15275 15276 69 15281 15285
mp 15272 15273 15286
intro 15287
mp 15270 1607 15288
intro 15289
gen 15290
mp 426 1607 15291
intro 15292
dne 15293
intro 15294
gen 15295
gen 15296
gen 15297
mp 435 15266 15298
intro 15299
+ 12890 1
= 15301 69
imp 15302 89
all 15303
imp 15304 89
= 216 12890
imp 15306 89
all 15307
imp 15308 89
= 15301 5
imp 15310 89
all 15311
imp 15312 89
imp 15313 414
imp 15309 15314
spec 2966 12890 2967
spec 15315 59 15316
= 51 12890
= 51 1
imp 15319 414
spec 110 51 1607
spec 15320 12890 15321
= 1 12890
refl 12890
law 15324
subst 15323 12890 51 12905 15325
mp 15318 15322 15326
mp 15309 15317 15327
= 15301 148
imp 15329 89
all 15330
imp 15331 89
imp 414 15332
imp 608 15333
= 10301 11603
imp 15335 89
all 15336
imp 15337 89
imp 108 15338
imp 490 15339
all 15340
spec 10316 5 10317
spec 15341 51 15342
spec 15334 1 15343
mp 410 15344 1607
mp 414 15345 1607
mp 15305 15328 15346
intro 15347
intro 15348
gen 15349
gen 15350
mp 422 15300 15351
intro 15352
imp 386 89
all 15354
= 9372 17
imp 15356 89
all 15357
imp 15358 89
imp 15359 89
imp 731 15360
imp 15361 89
imp 15362 89
all 15363
imp 15364 89
* 193 5
spec 370 15366 1607
spec 15365 17 15367
imp 739 89
all 15369
imp 15370 89
spec 15369 1 1607
imp 9379 739
* 511 1
+ 15374 5
= 15375 627
imp 15376 89
all 15377
imp 15378 89
imp 15379 89
imp 8329 15380
imp 15381 89
imp 15382 8699
all 15383
= 379 634
imp 15385 89
all 15386
imp 15387 89
imp 15388 89
imp 377 15389
imp 15390 89
= 634 388
imp 15392 89
all 15393
imp 15394 89
imp 15395 89
imp 377 15396
imp 15397 89
imp 15391 15398
all 15399
all 15400
spec 399 112 1607
spec 15401 17 15402
spec 15384 5 15403
spec 15373 1 15404
mp 386 15405 1607
mp 395 15372 15406
intro 15407
mp 15371 1607 15408
intro 15409
gen 15410
mp 15355 15368 15411
intro 15412
dne 15413
gen 15414
gen 15415
gen 15416
mp 406 15353 15417
intro 15418
mp 385 1607 9506
intro 15420
dne 15421
mp 377 1607 15422
mp 383 1607 1607
intro 15424
intro 15425
mp 385 1607 15426
intro 15427
dne 15428
spec 266 1 1607
= 1 9519
subst 15431 379 127 1607 9527
subst 5419 379 388 9528 15432
mp 389 15430 15433
intro 15434
mp 268 1607 15435
intro 15436
gen 15437
mp 382 15429 15438
intro 15439
dne 15440
mp 392 15423 15441
intro 15442
intro 15443
gen 15444
gen 15445
gen 15446
gen 15447
mp 400 15419 15448
intro 15449
= 359 168
imp 15451 89
all 15452
imp 15453 89
imp 15454 89
imp 357 15455
imp 15456 89
imp 15457 89
all 15458
imp 15459 89
imp 369 15460
all 15461
= 7 168
imp 15463 89
all 15464
imp 15465 89
+ 14092 5
= 15467 0
imp 15468 89
all 15469
imp 15470 89
imp 15471 89
imp 15466 15472
imp 15473 89
imp 15474 89
all 15475
imp 15476 89
ind 369
+ 58 0
= 15479 0
imp 15480 89
all 15481
imp 15482 89
imp 15483 89
imp 329 15484
imp 15485 89
spec 15475 0 1607
* 193 0
+ 15488 0
= 15489 0
spec 15481 0 1607
* 6 0
+ 15492 0
= 15493 1
mul0 193
law 15495
add0 15488
law 15497
subst 15494 15488 0 15496 15498
mp 15490 15491 15499
intro 15500
mp 15483 14932 15501
intro 15502
mp 15486 15487 15503
intro 15504
mp 15477 15478 15505
+ 686 5
= 15507 249
imp 15508 89
all 15509
imp 15510 89
imp 15511 89
imp 12384 15512
imp 15513 89
imp 15514 89
all 15515
imp 15516 89
mp 363 1607 1607
intro 15518
intro 15519
mp 365 1607 15520
intro 15521
dne 15522
+ 9562 5
= 15524 676
imp 15525 89
all 15526
imp 15527 89
imp 15528 89
imp 12475 15529
imp 15530 89
imp 15531 89
all 15532
imp 15533 89
= 6 249
imp 15535 89
+ 5198 1
= 15537 676
imp 15538 89
all 15539
imp 15540 89
+ 686 168
= 15542 249
imp 15543 89
all 15544
imp 15545 89
imp 15546 89
imp 15541 15547
imp 15548 89
spec 15532 6 1607
imp 13328 89
= 251 5
imp 15552 89
all 15553
imp 15554 89
imp 15551 15555
imp 1616 15556
spec 210 6 1607
spec 15557 249 15558
mp 8667 15559 1607
mp 15536 15560 1607
mp 15541 1607 15561
+ 358 6
= 15563 168
spec 15544 1 1607
+ 683 168
= 15566 1
s 359
s 9549
= 15569 193
refl 15568
law 15571
subst 15570 359 17 1607 15572
addS 358 5
law 15574
subst 15567 15568 168 15573 15575
mp 15564 15565 15576
intro 15577
mp 15546 15562 15578
intro 15579
mp 15549 15550 15580
intro 15581
mp 15534 1607 15582
intro 15583
+ 686 0
= 15585 249
imp 15586 89
all 15587
imp 15588 89
imp 15589 89
imp 10290 15590
imp 15591 89
spec 15532 0 1607
spec 329 112 1607
mp 10290 1607 15594
* 249 193
+ 15596 0
= 15597 168
spec 15587 193 1607
+ 9984 0
= 15600 1
+ 358 249
= 9829 1
+ 64 1
+ 64 168
= 15604 15605
= 1 676
subst 15005 6 249 1607 15234
refl 249
law 15609
subst 15607 249 6 15608 15610
+ 58 6
refl 15612
law 15613
subst 15606 6 249 15611 15614
subst 15603 15563 168 15576 15615
mulS 249 1
law 15617
add0 15596
law 15619
subst 15601 15596 15602 15618 15620
subst 15601 15602 168 15616 15621
mp 15598 15599 15622
intro 15623
mp 15589 15595 15624
intro 15625
mp 15592 15593 15626
intro 15627
mp 15534 1607 15628
intro 15629
mp 15536 15584 15630
intro 15631
dne 15632
mp 15534 1607 15633
intro 15634
gen 15635
mp 362 15523 15636
intro 15637
dne 15638
intro 15639
mp 365 1607 9720
intro 15641
dne 15642
mp 357 15640 15643
mp 15517 1607 15644
intro 15645
gen 15646
mp 368 1607 15647
intro 15648
dne 15649
intro 15650
gen 15651
mp 15462 15506 15652
gen 15653
mp 371 15450 15654
intro 15655
s 232
s 15657
= 15658 224
imp 15659 89
all 15660
imp 15661 89
imp 15662 89
imp 222 15663
imp 15664 89
= 15658 241
imp 15666 89
all 15667
imp 15668 89
imp 15669 89
imp 239 15670
imp 15671 89
= 15658 264
imp 15673 89
all 15674
imp 15675 89
imp 15676 89
imp 261 15677
imp 15678 89
= 15658 279
imp 15680 89
all 15681
imp 15682 89
imp 15683 89
imp 277 15684
imp 15685 89
= 15658 297
imp 15687 89
all 15688
imp 15689 89
imp 15690 89
imp 295 15691
imp 15692 89
imp 15686 15693
imp 15679 15694
imp 334 15695
all 15696
all 15697
all 15698
imp 15672 89
imp 15699 15700
imp 15701 89
imp 15702 89
imp 15672 15703
imp 15704 89
imp 15705 89
imp 15665 15706
imp 15707 89
imp 15708 89
all 15709
imp 15710 89
spec 351 15658 1607
s 12890
= 216 15713
imp 15714 89
all 15715
imp 15716 89
* 1 15713
+ 15718 0
= 15658 15719
imp 15720 89
all 15721
imp 15722 89
imp 15723 89
imp 15717 15724
imp 15725 89
* 232 51
s 15727
= 233 15728
imp 15729 89
all 15730
imp 15731 89
* 1 15728
+ 15733 51
= 15658 15734
imp 15735 89
all 15736
imp 15737 89
imp 15738 89
imp 15732 15739
imp 15740 89
* 249 51
s 15742
= 169 15743
imp 15744 89
all 15745
imp 15746 89
* 1 15743
+ 15748 17
= 15658 15749
imp 15750 89
all 15751
imp 15752 89
imp 15753 89
imp 15747 15754
imp 15755 89
* 250 51
s 15757
= 7 15758
imp 15759 89
all 15760
imp 15761 89
* 1 15758
+ 15763 5
= 15658 15764
imp 15765 89
all 15766
imp 15767 89
imp 15768 89
imp 15762 15769
imp 15770 89
* 289 51
s 15772
= 288 15773
imp 15774 89
all 15775
imp 15776 89
* 1 15773
+ 15778 18
= 15658 15779
imp 15780 89
all 15781
imp 15782 89
imp 15783 89
imp 15777 15784
imp 15785 89
imp 15771 15786
imp 15756 15787
imp 334 15788
all 15789
all 15790
all 15791
imp 15741 89
imp 15792 15793
imp 15794 89
imp 15795 89
imp 15741 15796
imp 15797 89
imp 15798 89
imp 15726 15799
imp 15800 89
spec 15709 51 1607
+ 51 51
= 15803 15713
spec 15715 51 1607
= 1 15713
= 15713 1
= 1 15803
= 15803 1
+ 51 0
s 15810
= 15811 193
add0 51
law 15813
refl 15811
law 15815
subst 15812 15810 51 15814 15816
addS 51 0
law 15818
subst 15809 15811 232 15817 15819
refl 15803
law 15821
subst 15808 15803 232 15820 15822
= 15713 193
refl 15713
law 15825
subst 15824 12890 51 12905 15826
subst 15807 232 15803 15823 15827
subst 15806 15713 15803 15828 15826
mp 15804 15805 15829
intro 15830
mp 15717 1607 15831
* 232 15713
+ 15833 0
= 15658 15834
spec 15721 232 1607
= 15658 1
+ 51 15803
+ 51 15838
= 1 15834
= 15834 1
+ 15839 0
add0 15839
law 15843
= 15834 13363
= 15833 1
* 15803 15803
= 15847 1
+ 15803 15803
+ 15803 1
= 15850 14578
spec 12765 51 12766
spec 15851 15803 15852
* 51 15803
+ 15854 15854
= 15855 1
+ 15803 15854
= 15857 15850
= 15854 1
+ 12890 12890
= 15860 1
+ 51 12890
= 15862 216
refl 15862
law 15864
subst 15863 12890 51 12905 15865
+ 1 12890
= 15860 15867
refl 15860
law 15869
subst 15868 12890 51 12905 15870
subst 15861 15862 15803 15866 15871
spec 12912 51 12913
subst 15859 15860 15803 15872 15873
refl 15857
law 15875
subst 15858 15854 15803 15874 15876
+ 1 15854
= 15855 15878
refl 15855
law 15880
subst 15879 15854 15803 15874 15881
subst 15856 15857 15849 15877 15882
* 15803 1
+ 55 55
= 15884 15885
spec 10928 51 10929
spec 15886 15803 15887
subst 15848 15855 15849 15883 15888
subst 15848 15849 15839 15853 15889
* 15803 15713
= 15891 15884
refl 15891
law 15893
subst 15892 15713 15803 15828 15894
= 15833 15718
refl 15833
law 15897
subst 15896 232 15803 15823 15898
subst 15846 15891 15847 15895 15899
subst 15846 15847 15839 15890 15900
refl 15834
law 15902
subst 15845 15833 15839 15901 15903
subst 15841 15842 15839 15844 15904
subst 15840 15834 15839 15905 15903
+ 15838 51
= 15907 1
+ 15803 51
+ 51 15909
= 15910 216
spec 15851 51 15852
refl 15910
law 15913
subst 15911 15909 15838 15912 15914
+ 15838 1
+ 51 15850
= 15916 15917
spec 12765 15803 12766
spec 15918 51 15919
subst 15908 15910 15839 15915 15920
s 15838
= 1 15907
+ 15838 0
s 15924
= 15925 193
add0 15838
law 15927
refl 15925
law 15929
subst 15926 15924 15838 15928 15930
addS 15838 0
law 15932
subst 15908 15925 15922 15931 15933
refl 15907
law 15935
subst 15923 15907 15922 15934 15936
= 15658 193
= 15657 1
s 15803
= 1 15909
= 15909 1
+ 15803 0
s 15943
= 15944 193
add0 15803
law 15946
refl 15944
law 15948
subst 15945 15943 15803 15947 15949
addS 15803 0
law 15951
subst 15942 15944 15940 15950 15952
refl 15909
law 15954
subst 15941 15909 15940 15953 15955
= 15657 193
refl 15657
law 15958
subst 15957 232 15803 15823 15959
subst 15939 15940 15909 15956 15960
subst 15939 15909 15838 15912 15961
refl 15658
law 15963
subst 15938 15657 15838 15962 15964
subst 15837 15922 15907 15937 15965
subst 15837 15907 15839 15921 15966
subst 15837 15839 15834 15906 15967
mp 15835 15836 15968
intro 15969
mp 15723 15832 15970
intro 15971
mp 15726 1607 15972
+ 232 51
= 15974 15728
spec 15730 51 1607
= 15974 1
= 1 15728
= 15728 1
= 15728 193
= 15727 1
* 15803 51
= 15982 1
spec 15886 51 15887
subst 15983 15860 15803 15872 15984
= 15727 52
refl 15727
law 15987
subst 15986 232 15803 15823 15988
subst 15981 15982 15803 15985 15989
refl 15728
law 15991
subst 15980 15727 15803 15990 15992
subst 15979 15940 15909 15956 15993
subst 15979 15909 15838 15912 15994
subst 15978 15728 15838 15995 15992
= 15974 13358
refl 15974
law 15998
subst 15997 232 15803 15823 15999
subst 15977 15909 15838 15912 16000
subst 15977 15838 15728 15996 16001
mp 15975 15976 16002
intro 16003
mp 15732 1607 16004
* 51 15728
+ 16006 51
= 15658 16007
spec 15736 51 1607
= 1 16007
= 16007 1
= 16007 13358
= 16006 1
* 51 15838
= 16014 1
+ 12890 15854
= 16016 1
+ 51 15854
= 16018 216
refl 16018
law 16020
subst 16019 15854 15803 15874 16021
= 16016 15878
refl 16016
law 16024
subst 16023 12890 51 12905 16025
subst 16017 16018 15838 16022 16026
spec 12912 15803 12913
subst 16015 16016 15838 16027 16028
= 16006 55
refl 16006
law 16031
subst 16030 15728 15838 15995 16032
subst 16013 16014 15838 16029 16033
refl 16007
law 16035
subst 16012 16006 15838 16034 16036
subst 16011 15907 15839 15921 16037
subst 16010 16007 15839 16038 16036
subst 15837 15839 16007 16039 15967
mp 16008 16009 16040
intro 16041
mp 15738 16005 16042
intro 16043
mp 15741 1607 16044
= 251 249
imp 16046 89
all 16047
imp 16048 89
spec 181 168 1607
= 5000 51
imp 16051 89
all 16052
imp 16053 89
imp 414 5184
imp 16054 16055
spec 5197 51 5199
spec 16056 168 16057
mp 334 16058 1607
mp 10286 16059 10321
mp 16049 16050 16060
intro 16061
dne 16062
intro 16063
intro 16064
intro 16065
gen 16066
gen 16067
gen 16068
mp 15792 1607 16069
mp 15741 16070 16044
intro 16071
mp 15795 16045 16072
intro 16073
mp 15798 15973 16074
intro 16075
mp 15801 15802 16076
intro 16077
mp 15711 15712 16078
intro 16079
mp 353 15656 16080
intro 16081
imp 97 329
spec 175 0 1607
spec 16083 1 16084
mp 97 16085 3619
gen 16086
mp 330 16082 16087
intro 16088
imp 255 15695
all 16090
all 16091
all 16092
imp 15665 89
imp 16093 16094
imp 16095 89
imp 16096 89
imp 15672 16097
imp 16098 89
imp 16099 89
imp 15665 16100
imp 16101 89
imp 16102 89
all 16103
imp 16104 89
spec 323 15658 1607
imp 255 15788
all 16107
all 16108
all 16109
imp 15726 89
imp 16110 16111
imp 16112 89
imp 16113 89
imp 15741 16114
imp 16115 89
imp 16116 89
imp 15726 16117
imp 16118 89
spec 16103 51 1607
= 2 249
imp 16121 89
all 16122
imp 16123 89
= 5000 0
imp 16125 89
all 16126
imp 16127 89
imp 97 5184
imp 16128 16129
spec 5197 0 5199
spec 16130 168 16131
mp 255 16132 1607
spec 97 168 1607
mp 16124 16133 16134
mp 16049 16050 16135
intro 16136
dne 16137
intro 16138
intro 16139
intro 16140
gen 16141
gen 16142
gen 16143
mp 16110 1607 16144
mp 15726 16145 15972
intro 16146
mp 16113 16045 16147
intro 16148
mp 16116 15973 16149
intro 16150
mp 16119 16120 16151
intro 16152
mp 16105 16106 16153
intro 16154
mp 325 16089 16155
intro 16156
spec 8723 1 8724
spec 12361 5 16158
spec 9084 1 9085
mp 108 16160 1607
mp 187 16161 1607
mp 186 16159 16162
mp 204 16163 1607
mp 8715 8716 16164
intro 16165
dne 16166
intro 16167
intro 16168
gen 16169
gen 16170
mp 215 16157 16171
intro 16172
mp 192 14870 1607
spec 1037 1 1607
+ 676 5
= 16176 1
= 1 133
refl 135
law 16179
subst 16178 135 17 1607 16180
subst 3146 17 135 16181 3399
= 16176 128
+ 51 2905
+ 112 193
+ 127 6
= 1 16186
= 16186 1
+ 127 10924
= 16189 1
+ 51 2845
= 16191 216
refl 2821
law 16193
subst 16192 113 2905 3567 16194
+ 127 216
+ 51 128
= 16196 16197
spec 11164 51 11165
spec 16198 1 16199
subst 16190 2821 16184 16195 16200
= 16186 128
refl 16185
law 16203
subst 16202 193 216 13377 16204
subst 16188 2820 16184 16201 16205
subst 16187 16185 16184 16206 16204
+ 2882 1
+ 2818 5
= 16209 1
+ 2818 1
= 16211 16197
spec 12765 112 12766
spec 16212 1 16213
subst 16210 2821 16184 16195 16214
= 16176 13
refl 780
law 16217
subst 16216 249 2882 3050 16218
subst 16177 16208 16184 16215 16219
subst 16177 16184 16185 16207 16220
subst 16183 193 5 14109 16221
subst 16177 135 17 16182 16222
mp 1609 16175 16223
intro 16224
mp 1039 1607 16225
intro 16226
gen 16227
mp 196 16174 16228
intro 16229
dne 16230
mp 1612 1607 16231
intro 16232
= 112 113
= 1 2913
refl 2486
law 16236
subst 16235 2486 17 2488 16237
subst 16234 0 1 14877 16238
subst 4566 25 5 1607 16239
mp 37 1607 16240
intro 16241
dne 16242
mp 1612 1607 16243
intro 16244
mp 192 16233 16245
intro 16246
dne 16247
mp 1612 1607 16248
intro 16249
gen 16250
mp 107 1607 16251
intro 16252
dne 16253
intro 16254
intro 16255
gen 16256
gen 16257
mp 211 16173 16258
intro 16259
imp 186 89
= 8 168
imp 16262 89
all 16263
imp 16264 89
imp 16261 16265
all 16266
imp 206 16267
all 16268
imp 97 89
imp 16270 14905
all 16271
ind 206
mp 97 1607 3619
intro 16274
dne 16275
intro 16276
gen 16277
mp 16272 16273 16278
= 25 249
imp 16280 89
all 16281
imp 16282 89
spec 175 1 1607
spec 174 17 16284
imp 14962 494
spec 16286 1 1607
imp 750 7443
spec 175 17 1607
spec 16288 1 16289
mp 121 16290 1607
subst 1624 193 5 14109 16291
mp 1612 1607 16292
intro 16293
mp 457 16287 16294
mp 449 16285 16295
subst 14958 193 5 14109 16296
mp 16283 1607 16297
intro 16298
gen 16299
mp 196 16174 16300
intro 16301
dne 16302
mp 16265 1607 16303
intro 16304
spec 97 6 1607
subst 14888 0 1 14877 16306
mp 16265 1607 16307
intro 16308
mp 192 16305 16309
intro 16310
dne 16311
intro 16312
gen 16313
intro 16314
gen 16315
mp 16269 16279 16316
mp 207 16260 16317
intro 16318
= 193 0
imp 16320 89
= 6 193
imp 16322 89
all 16323
imp 16324 89
imp 16321 16325
imp 198 16326
all 16327
= 0 0
imp 16329 89
= 0 193
imp 16331 89
all 16332
imp 16333 89
imp 16330 16334
ind 198
refl 0
law 16337
mp 16329 1607 16338
intro 16339
dne 16340
intro 16341
mp 16335 16336 16342
= 193 193
spec 16323 1 1607
refl 193
law 16346
mp 16344 16345 16347
intro 16348
intro 16349
intro 16350
gen 16351
mp 16328 16343 16352
mp 199 16319 16353
intro 16354
mp 186 16159 1607
spec 110 1 1607
spec 109 5 16357
subst 3585 5 1 1607 3617
mp 3490 16358 16359
mp 204 16356 16360
mp 8715 8716 16361
intro 16362
intro 16363
gen 16364
gen 16365
mp 190 16355 16366
intro 16367
nz 1
law 16369
+ 5 193
= 16371 13333
+ 1 6
= 16373 13363
= 6 0
imp 16374 16375
+ 1 168
= 16377 13
= 168 5
imp 16378 16379
all 16380
spec 46 193 1607
spec 16381 0 16382
spec 16376 5 16383
+ 17 6
= 16385 1
= 1 2486
refl 13333
law 16388
subst 16387 13333 5 13337 16389
subst 13313 5 13333 16390 1607
+ 17 10924
= 16392 1
+ 17 216
= 16394 13322
spec 11007 51 11008
spec 16395 1 16396
subst 16393 12219 13310 13320 16397
= 16385 25
refl 16371
law 16400
subst 16399 193 216 13377 16401
subst 16386 12218 13310 16398 16402
subst 16386 13310 7 13352 16403
subst 16386 7 13333 16391 16404
mp 16372 16384 16405
mp 16320 16370 16406
mp 89 1607 16407
intro 16408
gen 16409
mp 179 1607 16410
intro 16411
dne 16412
intro 16413
gen 16414
mp 182 16368 16415
intro 16416
spec 15244 1 1607
= 5995 193
= 1 135
refl 25
law 16421
subst 16420 25 5 1607 16422
subst 3585 5 25 16423 3617
= 5995 1
+ 51 42
s 25
= 1 5035
= 5035 1
+ 42 51
+ 5 112
+ 16431 51
= 16432 1
+ 1 2880
spec 12220 17 12222
+ 1 2904
+ 5 2909
= 16437 8
refl 16436
law 16439
subst 16438 2904 2880 2908 16440
+ 16431 1
= 16442 11005
spec 22 17 10708
spec 16443 51 16444
subst 16433 16436 16434 16441 16445
subst 16433 16434 16426 16435 16446
s 42
= 1 16432
+ 42 0
s 16450
+ 16431 0
s 16452
= 16453 193
add0 42
law 16455
refl 16451
law 16457
subst 16454 16450 42 16456 16458
addS 42 0
law 16460
subst 16433 16451 16448 16459 16461
refl 16430
law 16463
subst 16449 16430 16448 16462 16464
= 5035 193
spec 2906 1 2907
refl 16427
law 16468
subst 16466 25 42 16467 16469
subst 16429 16448 16430 16465 16470
subst 16429 16430 16426 16447 16471
subst 16428 16427 16426 16472 16469
+ 2882 5
= 16474 1
+ 51 135
= 16476 216
refl 13322
law 16478
subst 16477 25 42 16467 16479
= 16208 2821
spec 12765 17 12766
spec 16481 1 16482
subst 16475 13322 16426 16480 16483
= 5995 13
refl 169
law 16486
subst 16485 168 2880 2925 16487
subst 16425 13321 16426 16484 16488
subst 16425 16426 16427 16473 16489
subst 16419 25 5 16424 16490
mp 170 16418 16491
intro 16492
mp 15246 1607 16493
intro 16494
gen 16495
mp 107 1607 16496
intro 16497
dne 16498
intro 16499
gen 16500
gen 16501
mp 176 16417 16502
intro 16503
+ 113 5
= 16505 18
= 2846 113
= 2845 112
imp 16507 16508
= 8159 8
= 8158 5
imp 16510 16511
all 16512
spec 40 113 1607
spec 16513 17 16514
spec 16509 5 16515
+ 2845 17
= 16517 1
+ 1 16431
+ 133 5
= 1 16520
= 16520 1
+ 2808 5
= 16523 1
+ 5 2905
spec 32 112 11023
+ 17 2845
= 16527 25
refl 11005
law 16529
subst 16528 113 2905 3567 16530
+ 2808 1
+ 17 128
= 16532 16533
spec 10665 112 10666
spec 16534 1 16535
subst 16524 11005 16525 16531 16536
subst 16524 16525 16519 16526 16537
= 16520 13
spec 3023 5 3024
refl 159
law 16541
subst 16539 135 16431 16540 16542
subst 16522 16442 16519 16538 16543
subst 16521 159 16519 16544 16542
+ 2905 5
+ 3054 17
= 16547 1
+ 1 135
+ 5 133
= 16550 8
refl 16549
law 16552
subst 16551 135 16431 16540 16553
= 3055 2824
spec 22 112 10708
spec 16555 5 16556
subst 16548 16549 16519 16554 16557
= 16517 42
refl 16505
law 16560
subst 16559 113 2905 3567 16561
subst 16518 16546 16519 16558 16562
subst 16518 16519 159 16545 16563
subst 16518 159 18 1607 16564
mp 16506 16516 16565
mp 114 3565 16566
intro 16567
mp 132 1607 16568
intro 16569
gen 16570
mp 162 1607 16571
intro 16572
dne 16573
intro 16574
gen 16575
gen 16576
gen 16577
mp 167 16504 16578
intro 16579
* 262 112
+ 16581 1
= 16582 146
imp 16583 89
all 16584
imp 16585 89
* 627 127
+ 16587 1
= 16588 16581
imp 16589 89
all 16590
imp 16591 89
+ 11385 11256
+ 16581 16593
= 16594 146
spec 16590 16593 1607
+ 11410 64
+ 16587 16597
= 16598 11876
= 1 10549
refl 590
law 16601
subst 16600 590 127 1607 16602
subst 4266 127 590 16603 4268
* 10549 5
+ 11410 16605
+ 16587 16606
* 10549 1
= 16607 16608
= 1 2845
refl 113
law 16611
subst 16610 113 17 1607 16612
subst 3146 17 113 16613 3399
= 16607 1
+ 11385 11519
+ 10589 16616
+ 64 16617
* 590 113
* 10549 2845
= 1 16620
= 16620 1
+ 5 262
* 16623 2905
+ 17 627
* 16625 3054
= 16626 1
+ 64 11385
+ 10589 11519
+ 16628 16629
+ 11409 11410
* 127 627
+ 10608 16632
+ 16631 16633
= 16634 1
+ 11385 16629
+ 64 16636
+ 11410 16633
+ 11409 16638
= 16639 11428
+ 11410 10635
+ 10608 12750
= 16641 16642
spec 13780 10589 13781
spec 16643 11519 16644
refl 16637
law 16646
subst 16640 16636 16617 16645 16647
+ 16631 1
+ 11409 12750
= 16649 16650
spec 11539 11385 11540
spec 16651 16629 16652
subst 16635 16637 16618 16648 16653
* 5 2905
* 262 2905
+ 16655 16656
* 17 3054
* 627 3054
+ 16658 16659
= 16660 1
+ 16628 16656
+ 16631 16659
= 16663 16649
= 16659 1
+ 10921 16581
+ 11229 16587
= 16667 1
+ 10589 16581
+ 10608 16587
= 16670 10635
spec 11236 112 11237
refl 16669
law 16673
subst 16671 16581 11519 16672 16674
+ 1 16587
= 16667 16676
refl 16666
law 16678
subst 16677 10921 10589 11238 16679
subst 16668 16669 16629 16675 16680
* 627 8
+ 11229 11235
= 16682 16683
* 634 8
* 634 5
+ 16686 13924
= 16685 16687
all 16688
spec 74 262 1607
spec 16689 1 16690
spec 16684 112 16691
subst 16665 16666 16629 16681 16692
refl 16662
law 16694
subst 16664 16656 16629 16693 16695
+ 1 16659
= 16660 16697
= 16658 1
+ 59 11385
+ 69 11410
= 16701 13617
refl 16700
law 16703
subst 16702 59 64 12810 16704
spec 10775 1 10776
spec 72 112 16706
subst 16699 16700 16628 16705 16707
refl 16657
law 16709
subst 16698 16655 16628 16708 16710
subst 16661 16662 16630 16696 16711
* 16625 1
+ 70 11235
= 16713 16714
* 135 1
+ 423 59
= 16716 16717
all 16718
spec 80 5 1607
spec 16719 262 16720
spec 16715 2905 16721
subst 16627 16657 16630 16712 16722
subst 16627 16630 16618 16654 16723
* 16623 113
* 16625 2845
= 16726 16713
refl 16725
law 16728
subst 16727 113 2905 3567 16729
* 1 2845
= 16620 16731
spec 10868 5 10869
refl 16619
law 16734
subst 16732 590 16623 16733 16735
subst 16622 16725 16624 16730 16736
subst 16622 16624 16618 16724 16737
subst 16621 16619 16618 16738 16735
+ 10589 11385
+ 64 16740
+ 11519 16741
+ 10608 11410
+ 11409 16743
+ 16632 16744
= 16745 1
+ 11519 16740
+ 64 16747
+ 16632 16743
+ 11409 16749
= 16750 11428
= 16749 1
+ 11519 11385
+ 10589 16753
+ 16632 11410
+ 10608 16755
= 16756 10635
+ 16632 1
+ 1 16632
= 16758 16759
spec 15 11519 1607
spec 16760 11385 16761
refl 16754
law 16763
subst 16757 16753 16616 16762 16764
+ 16632 10635
+ 10608 16758
= 16766 16767
* 262 634
+ 16769 8
+ 16769 1
+ 5 16771
= 16770 16772
all 16773
spec 34 11519 1607
spec 16774 10589 16775
spec 16768 11385 16776
subst 16752 16754 16617 16765 16777
refl 16748
law 16779
subst 16751 16747 16617 16778 16780
+ 16632 11428
+ 11409 16758
= 16782 16783
spec 16774 64 16775
spec 16784 16740 16785
subst 16746 16748 16618 16781 16786
* 590 1
+ 11385 16788
+ 11519 16789
+ 16632 16606
= 16791 16758
= 16606 1
+ 64 10589
+ 11385 16794
+ 11409 10608
+ 11410 16796
= 16797 1
+ 11385 10589
+ 64 16799
+ 11410 10608
+ 11409 16801
= 16802 11428
spec 13618 10589 13619
refl 16800
law 16805
subst 16803 16799 16740 16804 16806
+ 11410 11428
= 16808 16650
spec 13780 64 13781
spec 16809 10589 16810
subst 16798 16800 16741 16807 16811
= 16606 12750
= 16605 1
* 16623 1
* 16625 5
= 16816 1
+ 59 10921
+ 69 11229
= 16819 1
+ 64 10921
+ 11409 11229
= 16822 11428
refl 16821
law 16824
subst 16823 10921 10589 11238 16825
= 16819 11242
refl 16818
law 16828
subst 16827 59 64 12810 16829
subst 16820 16821 16794 16826 16830
spec 16715 1 16721
subst 16817 16818 16794 16831 16832
= 16605 64
refl 16788
law 16835
subst 16834 590 16623 16733 16836
subst 16814 16815 16794 16833 16837
refl 16789
law 16839
subst 16813 16788 16794 16838 16840
subst 16793 16795 16741 16812 16841
refl 16790
law 16843
subst 16792 16789 16741 16842 16844
+ 1 16606
= 16607 16846
+ 16581 16789
refl 16848
law 16849
subst 16847 16581 11519 16672 16850
subst 16615 16790 16742 16845 16851
subst 16615 16742 16618 16787 16852
subst 16615 16618 16619 16739 16853
subst 16609 113 17 16614 16854
subst 16599 590 127 16604 16855
mp 16595 16596 16856
intro 16857
mp 16592 1607 16858
intro 16859
gen 16860
mp 116 1607 16861
intro 16862
dne 16863
mp 16586 1607 16864
intro 16865
gen 16866
mp 131 1607 16867
intro 16868
dne 16869
intro 16870
intro 16871
gen 16872
gen 16873
gen 16874
gen 16875
mp 158 16580 16876
intro 16877
+ 2810 1
= 16879 133
imp 16880 89
all 16881
imp 16882 89
+ 1520 1
= 16884 2810
imp 16885 89
all 16886
imp 16887 89
+ 2810 8
= 16889 133
spec 16886 8 1607
+ 1520 18
= 16892 2905
+ 10549 1
= 16892 16894
= 16892 1
+ 5 2815
+ 1 16897
+ 590 113
+ 10549 2845
= 1 16900
= 16900 1
+ 16623 2905
+ 16625 3054
= 16904 1
+ 1 2815
+ 5 16906
spec 32 2815 11023
+ 262 2905
+ 5 16909
+ 627 3054
+ 17 16911
= 16912 25
= 16911 1
+ 1 2810
+ 5 1520
= 16916 8
spec 10868 112 10869
refl 16915
law 16919
subst 16917 2810 2815 16918 16920
+ 634 8
+ 5 8227
= 16922 16923
all 16924
spec 34 262 1607
spec 16925 1 16926
spec 2896 112 16927
subst 16914 16915 16906 16921 16928
refl 16910
law 16930
subst 16913 16909 16906 16929 16931
+ 16625 1
+ 17 2549
= 16933 16934
spec 10665 262 10666
spec 16935 2905 16936
subst 16905 16910 16907 16932 16937
subst 16905 16907 16898 16908 16938
+ 16623 113
+ 16625 2845
= 16941 16933
refl 16940
law 16943
subst 16942 113 2905 3567 16944
+ 1 2845
= 16900 16946
refl 16899
law 16948
subst 16947 590 16623 16733 16949
subst 16902 16940 16903 16945 16950
subst 16902 16903 16898 16939 16951
subst 16901 16899 16898 16952 16949
+ 2815 13
+ 127 627
+ 16955 7477
= 16956 1
+ 1 16623
+ 112 16958
+ 5 16625
+ 127 16960
= 16961 1
+ 112 16623
+ 1 16963
+ 127 16625
+ 5 16965
= 16966 8
+ 127 25
= 16968 16533
spec 11164 5 11165
spec 16969 262 16970
refl 16964
law 16972
subst 16967 16963 16897 16971 16973
spec 2825 16623 11172
subst 16962 16964 16898 16974 16975
+ 262 13
+ 112 16977
+ 627 7477
+ 127 16979
= 16980 128
= 16979 1
+ 1 590
+ 5 10549
= 16984 8
refl 16983
law 16986
subst 16985 590 16623 16733 16987
spec 2896 5 16927
subst 16982 16983 16958 16988 16989
refl 16978
law 16991
subst 16981 16977 16958 16990 16992
+ 16955 1
+ 127 2549
= 16994 16995
+ 590 1
= 16997 11161
all 16998
spec 23 112 1607
spec 16999 262 17000
spec 16996 13 17001
subst 16957 16978 16959 16993 17002
subst 16957 16959 16898 16976 17003
+ 2815 8
+ 16955 18
= 17006 16994
refl 17005
law 17008
subst 17007 8 13 10965 17009
+ 1 18
= 16892 17011
refl 16889
law 17013
subst 17012 2810 2815 16918 17014
subst 16896 17005 16954 17010 17015
subst 16896 16954 16898 17004 17016
subst 16896 16898 16899 16953 17017
subst 16895 113 17 16614 17018
subst 16893 590 127 16604 17019
mp 16890 16891 17020
intro 17021
mp 16888 1607 17022
intro 17023
gen 17024
mp 116 1607 17025
intro 17026
dne 17027
mp 16883 1607 17028
intro 17029
gen 17030
mp 131 1607 17031
intro 17032
dne 17033
intro 17034
intro 17035
gen 17036
gen 17037
gen 17038
gen 17039
mp 145 16878 17040
intro 17041
= 2823 17
spec 15156 8 1607
+ 262 18
= 17045 1
= 17045 13
= 1 8158
subst 17048 2845 112 1607 8288
subst 4271 112 2845 17049 4509
+ 1 3054
+ 8158 5
= 1 17052
= 17052 1
+ 3064 5
= 17055 1
+ 5 3022
spec 32 127 11023
+ 17 590
= 17059 25
spec 2836 1 2837
refl 2824
law 17062
subst 17060 128 3022 17061 17063
+ 17 2187
= 3069 17065
spec 10665 127 10666
spec 17066 1 17067
subst 17056 2824 17057 17064 17068
subst 17056 17057 17051 17058 17069
= 17052 13
spec 2836 5 2837
refl 2846
law 17073
subst 17071 2845 3054 17072 17074
subst 17054 3055 17051 17070 17075
subst 17053 2846 17051 17076 17074
+ 127 13
+ 262 7477
= 17079 1
+ 5 8158
= 17081 8
refl 16946
law 17083
subst 17082 2845 3054 17072 17084
spec 2897 1 2898
spec 11163 5 17086
subst 17080 16946 17051 17085 17087
= 17045 2187
refl 2823
law 17090
subst 17089 8 13 10965 17091
subst 17046 17078 17051 17088 17092
subst 17046 17051 2846 17077 17093
subst 17047 2845 112 17050 17094
subst 17046 113 17 16614 17095
mp 17043 17044 17096
intro 17097
mp 15158 1607 17098
intro 17099
gen 17100
mp 116 1607 17101
intro 17102
dne 17103
mp 2542 1607 17104
intro 17105
gen 17106
mp 116 1607 17107
intro 17108
dne 17109
intro 17110
intro 17111
gen 17112
gen 17113
gen 17114
mp 126 17042 17115
intro 17116
= 13333 1
spec 106 0 1607
= 2486 1
subst 17120 5 1 1607 13337
mp 17118 17119 17121
intro 17122
intro 17123
gen 17124
gen 17125
mp 111 17117 17126
intro 17127
= 13358 193
spec 100 51 1607
= 1 6
subst 17131 193 216 13377 16347
subst 13362 216 193 17132 13360
mp 17129 17130 17133
intro 17134
gen 17135
mp 103 17128 17136
intro 17137
spec 95 1 1607
spec 3 1 1607
mp 3 17139 17140
intro 17141
gen 17142
mp 98 17138 17143
intro 17144
= 13363 1
spec 90 0 1607
mp 17146 17147 13367
intro 17148
gen 17149
mp 93 17145 17150
intro 17151
* 69 193
* 5 193
* 17 17154
= 17153 17155
imp 84 17156
all 17157
* 59 0
* 1 0
* 5 17160
= 17159 17161
ind 84
* 69 0
= 17164 1
* 5 0
* 17 0
= 17167 70
= 1 17166
mul0 1
law 17170
refl 17160
law 17172
subst 17169 17160 0 17171 17173
refl 17166
law 17175
subst 17168 0 17160 17174 17176
= 1 17167
mul0 5
law 17179
subst 17178 17166 0 17180 17176
subst 14871 17166 17161 17177 17181
mul0 59
law 17183
subst 17165 0 17161 17182 17184
mp 17162 17163 17185
* 479 6
= 17187 1
+ 82 69
* 479 5
+ 17190 479
= 17191 1
+ 83 69
+ 14031 479
= 17194 1
+ 59 5
* 17 17196
+ 69 17
* 112 17198
= 17199 423
* 17 6
= 1 17201
mulS 5 1
law 17203
refl 17154
law 17205
subst 17202 17154 17196 17204 17206
refl 17197
law 17208
subst 17200 17196 17154 17207 17209
= 1 17199
+ 69 1
* 112 17212
+ 14031 423
= 17213 17214
spec 11606 59 11607
spec 17215 5 17216
subst 17211 17197 17193 17217 17209
subst 17195 17197 17155 17210 17218
= 17191 13115
refl 17189
law 17221
subst 17220 82 83 1607 17222
subst 17192 17193 17155 17219 17223
mulS 69 1
law 17225
subst 17188 17189 17155 17224 17226
intro 17227
gen 17228
mp 17158 17186 17229
gen 17230
gen 17231
mp 87 17152 17232
intro 17233
* 4264 5
= 17235 1
* 1 18
* 5 4264
= 17238 1
+ 12718 64
+ 11385 11409
= 17241 1
+ 70 64
+ 148 11409
+ 148 1
= 17244 17245
spec 66 1 1607
spec 65 5 17247
refl 17243
law 17249
subst 17246 64 59 17248 17250
+ 1 11409
= 17241 17252
spec 65 17 17247
refl 17240
law 17255
subst 17253 12718 70 17254 17256
subst 17242 17243 77 17251 17257
* 5 113
+ 11385 59
= 17259 17260
spec 73 17 10812
spec 17261 5 17262
subst 17239 17240 77 17258 17263
* 4264 1
* 1 4264
= 17265 17266
spec 66 18 1607
spec 17267 1 17268
subst 17236 17237 77 17264 17269
gen 17270
gen 17271
gen 17272
mp 81 17234 17273
intro 17274
* 17 16371
* 17 193
+ 69 17277
= 17276 17278
imp 72 17279
all 17280
* 5 13363
+ 59 17166
= 17282 17283
ind 72
* 17 13333
= 17286 1
= 69 1
+ 59 0
+ 69 0
= 17290 17212
refl 17289
law 17292
subst 17291 0 17166 17181 17293
= 1 17290
add0 59
law 17296
subst 17295 17289 59 17297 17293
subst 17288 17289 17283 17294 17298
= 17286 70
refl 17282
law 17301
subst 17300 13363 1 13367 17302
subst 17287 59 17283 17299 17303
mp 17284 17285 17304
* 112 16385
= 17306 1
* 17 9
* 112 287
= 17309 1
+ 68 17
* 112 18
+ 17312 112
= 17313 1
+ 71 17
+ 479 148
+ 17316 112
= 17317 1
+ 70 17
+ 69 17319
+ 148 112
+ 479 17321
+ 479 1
= 17322 17323
* 112 6
= 1 17325
mulS 17 1
law 17327
refl 17277
law 17329
subst 17326 17277 17319 17328 17330
refl 17320
law 17332
subst 17324 17319 17277 17331 17333
+ 17316 1
+ 479 17245
= 17335 17336
+ 11380 5
+ 17338 1
+ 11380 8
= 17339 17340
all 17341
spec 23 69 1607
spec 17342 70 17343
spec 17337 17 17344
subst 17318 17320 17278 17334 17345
= 17313 2905
refl 17311
law 17348
subst 17347 68 71 1607 17349
subst 17314 17315 17278 17346 17350
mulS 17 8
law 17352
subst 17310 17311 17278 17351 17353
= 17306 423
addS 5 1
law 17356
refl 17276
law 17358
subst 17355 16371 9 17357 17359
subst 17307 17308 17278 17354 17360
intro 17361
gen 17362
mp 17281 17305 17363
gen 17364
gen 17365
mp 75 17275 17366
intro 17367
= 17154 15366
imp 65 17369
all 17370
= 17160 48
ind 65
= 17166 1
* 0 5
= 1 17375
spec 49 1 1607
refl 48
law 17378
subst 17376 48 0 17377 17379
subst 17374 0 48 17380 17171
mp 17372 17373 17381
= 17201 1
= 17198 1
+ 64 5
* 6 17
= 1 17386
spec 62 1 1607
spec 61 5 17388
refl 15366
law 17390
subst 17387 15366 17385 17389 17391
= 17198 42
refl 17196
law 17394
subst 17393 59 64 1607 17395
subst 17384 17385 15366 17392 17396
subst 17383 17196 15366 17397 17204
intro 17398
gen 17399
mp 17371 17382 17400
gen 17401
mp 67 17368 17402
intro 17403
* 6 193
+ 17154 193
= 17405 17406
imp 61 17407
all 17408
+ 17160 0
= 15488 17410
ind 61
= 15492 1
+ 17166 0
= 1 17414
add0 17160
law 17416
refl 17410
law 17418
subst 17415 17410 17160 17417 17419
subst 14871 17160 17410 17420 17174
subst 17413 0 17410 17421 15496
mp 17411 17412 17422
* 168 6
= 17424 1
+ 13582 168
= 17426 1
+ 60 6
+ 69 5
+ 17429 168
= 17430 1
+ 60 5
s 17432
+ 17429 17
s 17434
= 17435 1
+ 17196 1
s 17437
+ 17198 5
s 17439
= 17440 1
+ 17196 193
+ 17198 6
= 17443 16373
refl 17442
law 17445
subst 17444 17196 17154 17207 17446
= 1 17443
addS 17196 1
law 17449
subst 17448 17442 17438 17450 17446
subst 17441 17442 17406 17447 17451
= 17435 193
+ 17429 1
+ 17212 5
= 17454 17455
+ 573 1
+ 17323 5
= 17457 17458
all 17459
spec 29 59 1607
spec 17460 1 17461
spec 17456 5 17462
refl 17433
law 17464
subst 17453 17432 17437 17463 17465
subst 17436 17438 17406 17452 17466
addS 60 5
law 17468
subst 17431 17433 17406 17467 17469
= 17426 16377
subst 17471 58 60 1607 15614
subst 17427 17428 17406 17470 17472
mulS 6 1
law 17474
subst 17425 15612 17406 17473 17475
intro 17476
gen 17477
mp 17409 17423 17478
gen 17479
mp 63 17404 17480
intro 17481
* 51 193
= 17483 193
imp 56 17484
all 17485
* 51 0
= 17487 0
ind 56
mul0 51
law 17490
mp 17488 17489 17491
* 51 6
= 17493 1
+ 55 51
+ 217 51
= 17496 1
+ 55 0
s 17498
+ 217 0
s 17500
= 17501 1
s 55
= 218 193
refl 17503
law 17505
subst 17504 55 1 1607 17506
= 17501 193
add0 55
law 17509
refl 17499
law 17511
subst 17508 17498 55 17510 17512
subst 17502 17503 193 17507 17513
addS 55 0
law 17515
subst 17497 17499 193 17514 17516
mulS 51 1
law 17518
subst 17494 17495 193 17517 17519
intro 17520
gen 17521
mp 17486 17492 17522
mp 57 17482 17523
intro 17524
= 10758 1
+ 17160 1
+ 17166 5
= 17528 1
= 17528 13
refl 17527
law 17531
subst 17530 17160 0 17171 17532
subst 17529 2 1 17140 17533
mulS 1 0
law 17535
subst 17526 17527 1 17534 17536
gen 17537
mp 54 17525 17538
intro 17539
* 0 193
= 17541 0
imp 49 17542
all 17543
* 0 0
= 17545 0
ind 49
mul0 0
law 17548
mp 17546 17547 17549
* 0 6
= 17551 1
+ 48 0
+ 17375 0
= 17554 1
add0 48
law 17556
subst 17555 48 0 1607 17557
mulS 0 1
law 17559
subst 17552 17553 0 17558 17560
intro 17561
gen 17562
mp 17544 17550 17563
mp 50 17540 17564
intro 17565
= 113 25
imp 17567 4141
= 128 8
= 127 5
imp 17569 17570
all 17571
spec 40 17 1607
spec 17572 5 17573
spec 17568 1 17574
= 135 1
= 16431 1
spec 14 5 13359
subst 17577 13 8 17578 1607
subst 17576 42 8 17579 16467
mp 36 17575 17580
intro 17581
gen 17582
gen 17583
gen 17584
mp 47 17566 17585
intro 17586
+ 17 193
= 17588 16371
imp 17589 37
imp 38 17590
all 17591
= 13333 13363
imp 17593 104
ind 38
subst 17120 13363 1 13367 1607
subst 2392 13333 1 17596 16390
intro 17597
mp 17594 17595 17598
= 16427 9
inj 25 8
law 17601
+ 112 6
= 17603 1
subst 17604 16371 9 17357 1607
= 1 17603
addS 17 1
law 17607
refl 17588
law 17609
subst 17606 17588 16427 17608 17610
subst 16429 17588 9 17605 17611
mp 17600 17602 17612
mp 36 1607 17613
intro 17614
intro 17615
gen 17616
mp 17592 17599 17617
gen 17618
gen 17619
mp 41 17587 17620
intro 17621
+ 112 18
= 17623 1
+ 4264 5
= 17625 1
+ 7477 1
+ 17 112
+ 17628 1
= 17629 11455
spec 10665 17 10666
spec 17630 1 17631
= 17625 13
spec 2906 5 2907
refl 19
law 17635
subst 17633 18 7477 17634 17636
subst 17626 17627 31 17632 17637
= 1 17625
+ 4264 1
= 17640 11454
spec 2848 5 2849
spec 17641 1 17642
subst 17639 19 20 17643 17636
subst 17624 19 31 17638 17644
gen 17645
gen 17646
gen 17647
mp 35 17622 17648
intro 17649
+ 17 13
+ 135 17
= 1 17652
spec 2848 1 2849
spec 10664 5 17654
refl 26
law 17656
subst 17653 26 17651 17655 17657
= 17623 113
refl 20
law 17660
subst 17659 8 13 10965 17661
subst 17624 17651 26 17658 17662
subst 17626 20 26 17663 17643
gen 17664
gen 17665
gen 17666
mp 30 17650 17667
intro 17668
+ 18 193
+ 17 16371
= 17670 17671
imp 21 17672
all 17673
+ 8 0
+ 5 13363
= 17675 17676
ind 21
+ 18 0
= 17679 1
= 18 25
= 1 13333
refl 13363
law 17683
subst 17682 13363 1 13367 17684
subst 17681 1 13363 17685 4581
add0 8
law 17687
subst 17680 8 17676 17686 17688
mp 17677 17678 17689
+ 4264 6
= 17691 1
s 19
s 17625
= 17694 1
s 20
s 17623
= 17697 1
+ 17 9
+ 112 287
= 17700 113
= 1 16385
subst 17702 16371 9 17357 16401
refl 17699
law 17704
subst 17701 9 16371 17703 17705
= 1 17700
addS 17 8
law 17708
subst 17707 17699 17696 17709 17705
subst 17698 17699 17671 17706 17710
= 17694 193
refl 17693
law 17713
subst 17712 19 20 1607 17714
subst 17695 17696 17671 17711 17715
addS 18 1
law 17717
subst 17692 17693 17671 17716 17718
intro 17719
gen 17720
mp 17674 17690 17721
gen 17722
gen 17723
mp 24 17669 17724
intro 17725
= 16371 13305
imp 14 17727
all 17728
= 13363 2
ind 14
+ 0 5
= 1 17732
refl 2
law 17734
subst 17733 2 1 17140 17735
subst 17118 1 2 17736 13367
mp 17730 17731 17737
= 287 1
s 13
= 1 13308
spec 11 1 1607
spec 10 5 17742
subst 17741 13305 17740 17743 13379
= 287 193
refl 9
law 17746
subst 17745 8 13 1607 17747
subst 17739 17740 13305 17744 17748
subst 16386 9 13305 17749 17357
intro 17750
gen 17751
mp 17729 17738 17752
gen 17753
mp 16 17726 17754
intro 17755
+ 6 193
s 16371
= 17757 17758
imp 10 17759
all 17760
+ 193 0
= 17762 13364
ind 10
+ 6 0
= 17765 1
subst 16322 1 13363 17685 16347
add0 193
law 17768
subst 17766 193 13364 17767 17769
mp 17763 17764 17770
+ 168 6
= 17772 1
s 7
s 13311
= 17775 1
s 9
s 287
= 17778 193
refl 17777
law 17780
subst 17779 9 16371 17703 17781
= 17775 193
refl 17774
law 17784
subst 17783 7 9 1607 17785
subst 17776 17777 17758 17782 17786
addS 6 1
law 17788
subst 17773 17774 17758 17787 17789
intro 17790
gen 17791
mp 17761 17771 17792
gen 17793
mp 12 17756 17794
intro 17795
+ 0 193
= 17797 193
imp 3 17798
all 17799
+ 0 0
= 17801 0
ind 3
add0 0
law 17804
mp 17802 17803 17805
+ 0 6
= 17807 1
s 2
s 17732
= 17810 193
refl 17809
law 17812
subst 17811 2 1 1607 17813
addS 0 1
law 17815
subst 17808 17809 193 17814 17816
intro 17817
gen 17818
mp 17800 17806 17819
mp 4 17796 17820"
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
noncomputable def part12 := take Peanis.Theory.pa part11.rest 3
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
    (link Peanis.Theory.pa target part11.rest 3 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3))))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)))))))))) :=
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
