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
  peanis_table% "v n3
v n0
+ 0 1
v n4
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
z
s 10
+ 11 1
v n1
* 11 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n2
* 1 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
s 11
+ 30 1
* 30 13
s 32
= 31 33
imp 34 6
all 35
imp 36 6
* 1 33
+ 38 11
= 20 39
imp 40 6
all 41
imp 42 6
imp 43 6
imp 37 44
imp 45 6
s 0
s 47
+ 48 1
v n9
= 49 50
imp 51 6
all 52
imp 53 6
s 20
+ 55 1
* 47 3
s 57
= 56 58
imp 59 6
all 60
imp 61 6
v n5
* 1 58
+ 64 20
= 63 65
imp 66 6
all 67
imp 68 6
imp 69 6
imp 62 70
imp 71 6
s 13
+ 73 1
* 48 3
s 75
= 74 76
imp 77 6
all 78
imp 79 6
* 1 76
+ 81 13
= 63 82
imp 83 6
all 84
imp 85 6
imp 86 6
imp 80 87
imp 88 6
+ 20 13
s 90
+ 91 1
s 48
* 93 3
s 94
= 92 95
imp 96 6
all 97
imp 98 6
* 1 95
+ 100 90
= 63 101
imp 102 6
all 103
imp 104 6
imp 105 6
imp 99 106
imp 107 6
imp 89 108
imp 72 109
imp 54 110
all 111
all 112
all 113
+ 47 1
v n6
s 116
* 117 13
s 118
= 115 119
imp 120 6
all 121
imp 122 6
* 1 119
+ 124 0
= 20 125
imp 126 6
all 127
imp 128 6
imp 129 6
imp 123 130
imp 131 6
imp 132 6
imp 114 133
imp 134 6
imp 135 6
imp 46 136
imp 137 6
imp 138 6
imp 29 139
imp 140 6
imp 141 6
all 142
imp 143 6
imp 144 6
all 145
imp 146 6
+ 13 1
= 148 63
imp 149 6
all 150
imp 151 6
imp 147 152
all 153
v n7
= 49 155
imp 156 6
all 157
imp 158 6
imp 159 110
all 160
all 161
all 162
* 4 13
s 164
= 115 165
imp 166 6
all 167
imp 168 6
* 1 165
+ 170 0
= 20 171
imp 172 6
all 173
imp 174 6
imp 175 6
imp 169 176
imp 177 6
imp 178 6
imp 163 179
imp 180 6
imp 181 6
imp 46 182
imp 183 6
imp 184 6
imp 29 185
imp 186 6
imp 187 6
all 188
imp 189 6
imp 190 6
all 191
imp 192 6
+ 20 1
= 194 117
imp 195 6
all 196
imp 197 6
= 148 116
imp 199 6
all 200
imp 201 6
= 194 63
imp 203 6
all 204
imp 205 6
imp 202 206
imp 198 207
imp 193 208
all 209
all 210
imp 211 6
imp 154 212
imp 213 6
imp 214 6
imp 9 215
imp 216 6
= 194 0
imp 218 6
all 219
imp 220 6
= 148 3
imp 222 6
all 223
imp 224 6
imp 221 225
imp 225 221
imp 227 6
imp 226 228
imp 229 6
imp 193 230
imp 217 231
all 232
all 233
all 234
all 235"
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
= 780 218
imp 1036 89
all 1037
imp 1038 89
+ 223 112
= 17 1040
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
imp 1039 1045
imp 1046 89
imp 1047 89
imp 310 1048
imp 1049 89
imp 1050 89
imp 248 1051
imp 1052 89
imp 1053 89
imp 231 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 191
all 1063
= 780 235
imp 1065 89
all 1066
imp 1067 89
+ 240 112
= 17 1069
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
imp 1068 1074
imp 1075 89
imp 1076 89
imp 338 1077
imp 1078 89
imp 1079 89
imp 248 1080
imp 1081 89
imp 1082 89
imp 231 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
= 1 51
imp 1091 1092
all 1093
s 873
= 251 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 306
all 1100
all 1101
all 1102
s 882
* 1104 5
s 1105
= 780 1106
imp 1107 89
all 1108
imp 1109 89
* 1 1106
+ 1111 112
= 17 1112
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
imp 1110 1117
imp 1118 89
imp 1119 89
imp 1103 1120
imp 1121 89
imp 1122 89
imp 248 1123
imp 1124 89
imp 1125 89
imp 231 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
= 251 838
imp 1135 89
all 1136
imp 1137 89
imp 1138 306
all 1139
all 1140
all 1141
s 627
* 1143 5
s 1144
= 677 1145
imp 1146 89
all 1147
imp 1148 89
* 1 1145
+ 1150 127
= 17 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 1149 1156
imp 1157 89
imp 1158 89
imp 1142 1159
imp 1160 89
imp 1161 89
imp 248 1162
imp 1163 89
imp 1164 89
imp 231 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
s 838
= 251 1174
imp 1175 89
all 1176
imp 1177 89
imp 1178 306
all 1179
all 1180
all 1181
s 1143
* 1183 5
s 1184
= 780 1185
imp 1186 89
all 1187
imp 1188 89
* 1 1185
+ 1190 112
= 17 1191
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 1189 1196
imp 1197 89
imp 1198 89
imp 1182 1199
imp 1200 89
imp 1201 89
imp 248 1202
imp 1203 89
imp 1204 89
imp 231 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
all 1211
imp 1212 89
= 17 8
imp 1214 89
imp 1213 1215
imp 1216 89
imp 1217 89
imp 1173 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
all 1224
imp 1225 89
imp 1134 1226
all 1227
all 1228
= 677 922
imp 1230 89
all 1231
imp 1232 89
+ 927 127
= 17 1234
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
imp 1233 1239
imp 1240 89
imp 1241 89
imp 920 1242
imp 1243 89
imp 1244 89
imp 248 1245
imp 1246 89
imp 1247 89
imp 231 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
imp 950 104
imp 1256 1257
all 1258
all 1259
= 251 951
imp 1261 89
all 1262
imp 1263 89
imp 1264 306
all 1265
all 1266
all 1267
* 964 5
s 1269
= 677 1270
imp 1271 89
all 1272
imp 1273 89
* 1 1270
+ 1275 127
= 17 1276
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
imp 1274 1281
imp 1282 89
imp 1283 89
imp 1268 1284
imp 1285 89
imp 1286 89
imp 248 1287
imp 1288 89
imp 1289 89
imp 231 1290
imp 1291 89
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
= 780 1270
imp 1299 89
all 1300
imp 1301 89
+ 1275 112
= 17 1303
imp 1304 89
all 1305
imp 1306 89
imp 1307 89
imp 1302 1308
imp 1309 89
imp 1310 89
imp 1268 1311
imp 1312 89
imp 1313 89
imp 248 1314
imp 1315 89
imp 1316 89
imp 231 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
imp 1325 104
imp 1298 1326
all 1327
all 1328
imp 1329 89
imp 1260 1330
imp 1331 89
all 1332
all 1260
+ 127 112
s 1335
+ 1336 1
= 1337 967
imp 1338 89
all 1339
imp 1340 89
+ 972 1335
= 17 1342
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
imp 1341 1347
imp 1348 89
imp 1349 89
imp 960 1350
imp 1351 89
imp 1352 89
imp 248 1353
imp 1354 89
imp 1355 89
imp 231 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
imp 1325 1364
imp 1256 1365
all 1366
all 1367
all 1368
+ 678 1
= 1370 1145
imp 1371 89
all 1372
imp 1373 89
+ 1150 262
= 17 1375
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
imp 1374 1380
imp 1381 89
imp 1382 89
imp 1142 1383
imp 1384 89
imp 1385 89
imp 248 1386
imp 1387 89
imp 1388 89
imp 231 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
all 1395
imp 1396 89
= 677 1185
imp 1398 89
all 1399
imp 1400 89
+ 1190 127
= 17 1402
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
imp 1401 1407
imp 1408 89
imp 1409 89
imp 1182 1410
imp 1411 89
imp 1412 89
imp 248 1413
imp 1414 89
imp 1415 89
imp 231 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
s 1174
= 251 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 306
all 1430
all 1431
all 1432
s 1183
* 1434 5
s 1435
= 780 1436
imp 1437 89
all 1438
imp 1439 89
* 1 1436
+ 1441 112
= 17 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 1440 1447
imp 1448 89
imp 1449 89
imp 1433 1450
imp 1451 89
imp 1452 89
imp 248 1453
imp 1454 89
imp 1455 89
imp 231 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
= 1 18
imp 1464 1465
imp 1424 1466
imp 1397 1467
all 1468
all 1469
all 1470
all 1471
imp 1325 108
imp 1256 1473
all 1474
all 1475
all 1476
+ 838 634
= 251 1478
imp 1479 89
all 1480
imp 1481 89
imp 1482 306
all 1483
all 1484
all 1485
+ 627 127
s 1487
* 1488 5
s 1489
= 780 1490
imp 1491 89
all 1492
imp 1493 89
* 1 1490
+ 1495 112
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
imp 248 1507
imp 1508 89
imp 1509 89
imp 231 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 121
all 1519
all 1520
imp 1031 1521
all 1522
all 1523
imp 950 108
imp 1173 1525
imp 132 1526
all 1527
all 1528
all 1529
all 1530
imp 186 89
imp 1532 204
all 1533
all 1534
= 780 1145
imp 1536 89
all 1537
imp 1538 89
+ 1150 112
= 17 1540
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
imp 1539 1545
imp 1546 89
imp 1547 89
imp 1142 1548
imp 1549 89
imp 1550 89
imp 248 1551
imp 1552 89
imp 1553 89
imp 231 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
= 8 262
imp 1563 89
all 1564
imp 1565 89
imp 1562 1566
all 1567
= 1370 5
imp 1569 89
all 1570
imp 1571 89
imp 1213 1572
all 1573
imp 1574 89
imp 1568 1575
imp 1576 89
imp 505 494
imp 494 505
imp 1579 89
imp 1578 1580
imp 1581 89
imp 1031 1582
imp 1577 1583
all 1584
all 1585
all 1586
all 1587
= 677 112
imp 1589 89
all 1590
imp 1591 89
s 133
+ 1593 1
= 1594 135
imp 1595 89
all 1596
imp 1597 89
imp 108 1598
imp 1592 1599
all 1600
all 1601
all 1602
all 1603
imp 912 414
all 1605
all 1606
imp 1031 414
imp 410 1608
all 1609
all 1610
= 233 112
imp 1612 89
all 1613
imp 1614 89
imp 1325 186
imp 1256 1616
imp 1615 1617
all 1618
all 1619
all 1620
+ 5 51
= 25 1622
imp 1623 89
all 1624
imp 1625 89
imp 1031 1626
all 1627
all 1628
= 8 168
imp 1630 89
all 1631
imp 1632 89
imp 1031 449
all 1634
= 25 676
imp 1636 89
all 1637
imp 1638 89
imp 1639 1579
imp 1031 1640
all 1641
all 1642
imp 1643 89
imp 1635 1644
imp 1645 89
imp 1646 89
imp 1633 1647
imp 1648 89
= 780 5
imp 1650 89
all 1651
imp 1652 89
imp 912 1653
all 1654
imp 1655 89
imp 1635 1656
imp 1657 89
imp 1649 1658
all 1659
all 1660
v n10
= 251 1662
imp 1663 89
all 1664
imp 1665 89
imp 1666 306
all 1667
all 1668
all 1669
* 873 5
s 1671
= 780 1672
imp 1673 89
all 1674
imp 1675 89
* 1 1672
+ 1677 112
= 17 1678
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
imp 1676 1683
imp 1684 89
imp 1685 89
imp 1670 1686
imp 1687 89
imp 1688 89
imp 248 1689
imp 1690 89
imp 1691 89
imp 231 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
= 8 627
imp 1701 89
all 1702
imp 1703 89
imp 1700 1704
all 1705
s 1662
= 251 1707
imp 1708 89
all 1709
imp 1710 89
imp 1711 306
all 1712
all 1713
all 1714
* 1095 5
s 1716
= 780 1717
imp 1718 89
all 1719
imp 1720 89
* 1 1717
+ 1722 112
= 17 1723
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
imp 1721 1728
imp 1729 89
imp 1730 89
imp 1715 1731
imp 1732 89
imp 1733 89
imp 248 1734
imp 1735 89
imp 1736 89
imp 231 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
+ 1143 1
= 1746 5
imp 1747 89
all 1748
imp 1749 89
imp 1745 1750
all 1751
imp 1752 89
imp 1706 1753
imp 1754 89
= 113 127
imp 1756 89
all 1757
imp 1758 89
imp 1759 1566
imp 1566 1759
imp 1761 89
imp 1760 1762
imp 1763 89
imp 950 1764
imp 1755 1765
v n11
= 251 1767
imp 1768 89
all 1769
imp 1770 89
imp 1771 306
all 1772
all 1773
all 1774
* 951 5
s 1776
= 780 1777
imp 1778 89
all 1779
imp 1780 89
* 1 1777
+ 1782 112
= 17 1783
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
imp 1781 1788
imp 1789 89
imp 1790 89
imp 1775 1791
imp 1792 89
imp 1793 89
imp 248 1794
imp 1795 89
imp 1796 89
imp 231 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
= 8 634
imp 1806 89
all 1807
imp 1808 89
imp 1805 1809
all 1810
s 1767
= 251 1812
imp 1813 89
all 1814
imp 1815 89
imp 1816 306
all 1817
all 1818
all 1819
* 952 5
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
+ 873 1
= 1851 5
imp 1852 89
all 1853
imp 1854 89
imp 1850 1855
all 1856
imp 1857 89
imp 1811 1858
imp 1859 89
= 25 262
imp 1861 89
all 1862
imp 1863 89
imp 1864 1704
imp 1704 1864
imp 1866 89
imp 1865 1867
imp 1868 89
imp 1031 1869
imp 1860 1870
all 1871
= 8 805
imp 1873 89
all 1874
imp 1875 89
imp 1562 1876
all 1877
+ 951 1
= 1879 5
imp 1880 89
all 1881
imp 1882 89
imp 1213 1883
all 1884
imp 1885 89
imp 1878 1886
imp 1887 89
imp 505 1809
imp 1809 505
imp 1890 89
imp 1889 1891
imp 1892 89
imp 1031 1893
imp 1888 1894
all 1895
all 1896
hyp
spec 1587 112 1898
spec 1897 17 1899
spec 1872 5 1900
spec 1766 1 1901
= 113 676
imp 1903 89
all 1904
imp 1905 89
= 25 1143
imp 1907 89
all 1908
imp 1909 89
imp 1910 1866
imp 1031 1911
all 1912
all 1913
imp 1914 89
imp 1568 1915
imp 1916 89
imp 1917 89
imp 1906 1918
imp 1919 89
= 8 678
imp 1921 89
all 1922
imp 1923 89
imp 1031 1704
all 1925
= 25 873
imp 1927 89
all 1928
imp 1929 89
imp 1930 1890
imp 1031 1931
all 1932
all 1933
imp 1934 89
imp 1926 1935
imp 1936 89
imp 1937 89
imp 1924 1938
imp 1939 89
imp 912 1750
all 1941
imp 1942 89
imp 1926 1943
imp 1944 89
imp 1940 1945
spec 1660 112 1898
spec 1946 17 1947
mp 1920 1948 1898
mp 1577 1902 1949
mp 1031 1950 1898
intro 1951
intro 1952
gen 1953
gen 1954
gen 1955
gen 1956
intro 1957
mp 1646 1898 1898
intro 1959
intro 1960
mp 1648 1898 1961
intro 1962
dne 1963
mp 1635 1898 1898
intro 1965
intro 1966
mp 1645 1964 1967
intro 1968
dne 1969
mp 1635 1898 1970
imp 449 89
spec 674 1 1898
spec 673 17 1973
= 169 17
imp 1975 89
all 1976
imp 1977 89
spec 181 5 1898
= 780 676
imp 1980 89
all 1981
imp 1982 89
= 780 112
imp 1984 89
all 1985
imp 1986 89
imp 494 1987
imp 1983 1988
imp 1325 1989
= 25 678
imp 1991 89
all 1992
imp 1993 89
= 25 127
imp 1995 89
all 1996
imp 1997 89
imp 1566 1998
imp 1994 1999
imp 1031 2000
all 2001
imp 950 494
all 2003
all 2002
imp 2005 89
imp 2004 2006
= 25 249
imp 2008 89
all 2009
imp 2010 89
imp 2007 89
imp 2012 89
imp 2011 2013
mp 2012 1898 1898
intro 2015
intro 2016
mp 2014 1898 2017
intro 2018
dne 2019
mp 2005 1898 1898
intro 2021
intro 2022
mp 2007 2020 2023
intro 2024
dne 2025
spec 2002 6 2026
spec 1990 1 2027
mp 912 2028 1898
= 780 168
imp 2030 89
all 2031
imp 2032 89
imp 186 1653
imp 2033 2034
= 677 17
imp 2036 89
all 2037
imp 2038 89
= 677 5
imp 2040 89
all 2041
imp 2042 89
imp 108 2043
imp 2039 2044
all 2045
spec 125 6 1898
spec 2046 193 2047
spec 2035 168 2048
= 169 168
imp 2050 89
all 2051
imp 2052 89
= 780 249
imp 2054 89
all 2055
imp 2056 89
imp 1653 1653
imp 2057 2058
spec 2046 6 2047
spec 2059 193 2060
= 6 6
= 168 1
imp 2063 1653
spec 110 6 1898
spec 2064 6 2065
refl 6
law 2067
mp 2062 2066 2068
mp 2053 2061 2069
+ 1622 1
= 2071 6
imp 2072 89
all 2073
imp 2074 89
= 169 1622
imp 2076 89
all 2077
imp 2078 89
+ 17 51
= 780 2080
imp 2081 89
all 2082
imp 2083 89
+ 2080 1
= 2085 5
imp 2086 89
all 2087
imp 2088 89
imp 2089 1653
imp 2084 2090
+ 1 51
spec 2046 2092 2047
spec 2091 193 2093
= 780 1622
imp 2095 89
all 2096
imp 2097 89
imp 1325 2098
spec 1628 6 1898
spec 2099 1 2100
mp 912 2101 1898
mp 2079 2094 2102
= 2092 193
= 1622 1
imp 2105 2089
spec 110 2092 1898
spec 2106 193 2107
= 1 6
= 6 1
spec 15 1 1898
spec 14 51 2111
= 1 1622
+ 1 0
s 2114
+ 5 0
s 2116
= 2117 193
add0 1
law 2119
refl 2115
law 2121
subst 2118 2114 1 2120 2122
addS 1 0
law 2124
subst 2105 2115 193 2123 2125
refl 2092
law 2127
subst 2113 2092 193 2126 2128
subst 2110 2092 216 2112 2129
refl 193
law 2131
subst 2109 193 216 2130 2132
subst 2105 216 193 2133 2112
mp 2104 2108 2134
mp 2075 2103 2135
mp 173 2070 2136
mp 173 2049 2137
spec 175 1 1898
spec 174 17 2139
mp 449 2140 1898
mp 357 2138 2141
mp 701 2029 2142
mp 449 2143 1898
mp 1978 1979 2144
intro 2145
mp 1972 1974 2146
intro 2147
gen 2148
mp 1655 1971 2149
intro 2150
intro 2151
gen 2152
gen 2153
mp 1661 1958 2154
intro 2155
imp 912 2079
all 2157
imp 1628 2158
all 2159
= 2 1622
imp 2161 89
all 2162
imp 2163 89
imp 1062 2164
all 2165
ind 1628
spec 97 2092 1898
intro 2168
gen 2169
mp 2166 2167 2170
subst 2113 2092 216 2112 2128
subst 2110 216 2092 2172 2130
= 780 6
imp 2174 89
all 2175
imp 2176 89
imp 121 2177
spec 175 5 1898
spec 2178 1 2179
= 25 51
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
imp 950 89
all 2186
spec 1034 5 1898
= 2071 17
imp 2189 89
all 2190
imp 2191 89
= 113 1622
imp 2193 89
all 2194
imp 2195 89
= 128 2080
imp 2197 89
all 2198
imp 2199 89
imp 2089 750
imp 2200 2201
+ 262 1
= 2203 17
imp 2204 89
all 2205
imp 2206 89
= 2203 5
imp 2208 89
all 2209
imp 2210 89
imp 108 2211
imp 2207 2212
all 2213
spec 125 17 1898
spec 2214 2092 2215
spec 2202 5 2216
= 128 1622
imp 2218 89
all 2219
imp 2220 89
imp 1562 2221
spec 2222 1 1898
mp 950 2223 1898
mp 2196 2217 2224
= 233 127
imp 2226 89
all 2227
imp 2228 89
imp 1213 186
imp 1173 2230
imp 2229 2231
= 233 262
imp 2233 89
all 2234
imp 2235 89
= 677 1672
imp 2237 89
all 2238
imp 2239 89
+ 1677 127
= 17 2241
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
imp 2240 2246
imp 2247 89
imp 2248 89
imp 1670 2249
imp 2250 89
imp 2251 89
imp 248 2252
imp 2253 89
imp 2254 89
imp 231 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 1745 186
imp 2263 2264
imp 2236 2265
all 2266
spec 1620 17 1898
spec 2267 1 2268
spec 2232 5 2269
= 113 51
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
imp 750 89
= 7 127
imp 2277 89
all 2278
imp 2279 89
imp 2276 2280
spec 674 17 1898
spec 2281 51 2282
mp 2275 2283 1898
mp 1615 2270 2284
mp 950 2285 1898
mp 1298 2286 1898
subst 449 193 2092 2173 2287
mp 2192 2225 2288
mp 117 1898 2289
intro 2290
gen 2291
mp 2187 2188 2292
intro 2293
dne 2294
mp 108 1898 2295
intro 2296
imp 414 121
imp 2274 2298
= 128 17
imp 2300 89
all 2301
imp 2302 89
imp 108 750
imp 2303 2304
all 2305
spec 125 5 1898
spec 2306 51 2307
spec 2299 1 2308
mp 2184 2309 1898
= 216 168
imp 2311 89
all 2312
imp 2313 89
= 216 249
imp 2315 89
all 2316
imp 2317 89
imp 1325 414
imp 2318 2319
spec 1610 6 1898
spec 2320 1 2321
spec 329 5 1898
mp 2314 2322 2323
mp 912 2324 1898
mp 414 2310 2325
mp 108 1898 2326
intro 2327
mp 2185 2297 2328
intro 2329
dne 2330
mp 108 2180 2331
subst 1653 193 2092 2173 2332
intro 2333
gen 2334
intro 2335
gen 2336
mp 2160 2171 2337
mp 1629 2156 2338
intro 2339
= 112 193
imp 2341 89
all 2342
spec 468 17 1898
= 216 232
imp 2345 89
all 2346
imp 2347 89
= 233 5
imp 2349 89
all 2350
imp 2351 89
imp 2352 414
imp 2348 2353
imp 108 414
imp 410 2355
all 2356
spec 125 51 1898
spec 2357 232 2358
spec 2354 17 2359
spec 102 51 1898
mp 2348 2360 2361
mp 1615 2362 1898
mp 608 2344 2363
= 780 17
imp 2365 89
all 2366
imp 2367 89
spec 1034 1 1898
+ 0 127
s 2370
+ 2371 1
= 2372 112
imp 2373 89
all 2374
imp 2375 89
= 677 2371
imp 2377 89
all 2378
imp 2379 89
+ 0 262
s 2381
= 1370 2382
imp 2383 89
all 2384
imp 2385 89
+ 2382 1
= 2387 5
imp 2388 89
all 2389
imp 2390 89
imp 2391 1572
imp 2386 2392
= 1746 17
imp 2394 89
all 2395
imp 2396 89
imp 108 1750
imp 2397 2398
all 2399
+ 0 112
s 2401
spec 125 249 1898
spec 2400 2402 2403
spec 2393 17 2404
= 249 2402
= 676 1
imp 2407 1572
spec 110 249 1898
spec 2408 2402 2409
+ 51 112
= 1 2371
= 2371 1
+ 112 51
+ 1 127
= 128 2415
spec 15 112 1898
spec 2416 51 2417
+ 127 51
= 1 2419
= 2419 1
+ 112 0
s 2422
+ 127 0
s 2424
= 2425 193
add0 112
law 2427
refl 2423
law 2429
subst 2426 2422 112 2428 2430
addS 112 0
law 2432
subst 2421 2423 249 2431 2433
refl 2414
law 2435
subst 2420 2414 249 2434 2436
= 2371 193
spec 3 112 1898
refl 2402
law 2440
subst 2438 2401 112 2439 2441
subst 2413 249 2414 2437 2442
subst 2413 2414 2411 2418 2443
subst 2412 2402 2411 2444 2441
subst 2407 2414 2411 2418 2437
subst 2407 2411 2402 2445 2446
mp 2406 2410 2447
mp 2380 2405 2448
+ 5 127
+ 2450 1
= 2451 112
imp 2452 89
all 2453
imp 2454 89
= 2372 2450
imp 2456 89
all 2457
imp 2458 89
+ 17 262
= 2387 2460
imp 2461 89
all 2462
imp 2463 89
+ 2460 1
= 2465 5
imp 2466 89
all 2467
imp 2468 89
imp 2469 2391
imp 2464 2470
+ 0 627
s 2472
+ 2473 1
= 2474 17
imp 2475 89
all 2476
imp 2477 89
= 2474 5
imp 2479 89
all 2480
imp 2481 89
imp 108 2482
imp 2478 2483
all 2484
+ 1 112
spec 125 2402 1898
spec 2485 2486 2487
spec 2471 17 2488
= 128 127
imp 2490 89
all 2491
imp 2492 89
= 2387 18
imp 2494 89
all 2495
imp 2496 89
imp 2211 2497
imp 410 2498
+ 0 17
s 2500
+ 2501 1
= 2502 135
imp 2503 89
all 2504
imp 2505 89
imp 108 2506
imp 608 2507
all 2508
all 2509
spec 1603 0 1898
spec 2510 1 2511
spec 2509 112 2512
spec 2499 112 2513
imp 950 414
imp 608 2515
spec 1610 5 1898
spec 2516 1 2517
= 233 168
imp 2519 89
all 2520
imp 2521 89
= 233 6
imp 2523 89
all 2524
imp 2525 89
imp 2526 414
spec 437 51 1898
spec 2527 5 2528
subst 2352 127 6 1898 1898
mp 2522 2529 2530
mp 410 2518 2531
mp 1031 2532 1898
mp 414 2514 2533
spec 92 112 1898
mp 2493 2534 2535
mp 2459 2489 2536
= 2486 17
= 2450 1
imp 2539 2469
spec 110 2486 1898
spec 2540 17 2541
= 1 112
= 1370 1106
imp 2544 89
all 2545
imp 2546 89
+ 1111 262
= 17 2548
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
imp 2547 2553
imp 2554 89
imp 2555 89
imp 1103 2556
imp 2557 89
imp 2558 89
imp 248 2559
imp 2560 89
imp 2561 89
imp 231 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
= 1746 884
imp 2571 89
all 2572
imp 2573 89
+ 889 627
= 17 2575
imp 2576 89
all 2577
imp 2578 89
imp 2579 89
imp 2574 2580
imp 2581 89
imp 2582 89
imp 881 2583
imp 2584 89
imp 2585 89
imp 248 2586
imp 2587 89
imp 2588 89
imp 231 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
= 1851 1270
imp 2598 89
all 2599
imp 2600 89
+ 1275 634
= 17 2602
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
imp 2601 2607
imp 2608 89
imp 2609 89
imp 1268 2610
imp 2611 89
imp 2612 89
imp 248 2613
imp 2614 89
imp 2615 89
imp 231 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
= 780 967
imp 2625 89
all 2626
imp 2627 89
+ 972 112
= 17 2629
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
imp 2628 2634
imp 2635 89
imp 2636 89
imp 960 2637
imp 2638 89
imp 2639 89
imp 248 2640
imp 2641 89
imp 2642 89
imp 231 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
all 2649
imp 2650 89
= 1 2450
imp 2651 2652
imp 2624 2653
imp 1256 2654
= 1370 1672
imp 2656 89
all 2657
imp 2658 89
+ 1677 262
= 17 2660
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
imp 2659 2665
imp 2666 89
imp 2667 89
imp 1670 2668
imp 2669 89
imp 2670 89
imp 248 2671
imp 2672 89
imp 2673 89
imp 231 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
= 677 1717
imp 2683 89
all 2684
imp 2685 89
+ 1722 127
= 17 2687
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
imp 2686 2692
imp 2693 89
imp 2694 89
imp 1715 2695
imp 2696 89
imp 2697 89
imp 248 2698
imp 2699 89
imp 2700 89
imp 231 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
s 1707
= 251 2710
imp 2711 89
all 2712
imp 2713 89
imp 2714 306
all 2715
all 2716
all 2717
s 1095
* 2719 5
s 2720
= 780 2721
imp 2722 89
all 2723
imp 2724 89
* 1 2721
+ 2726 112
= 17 2727
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
imp 2725 2732
imp 2733 89
imp 2734 89
imp 2718 2735
imp 2736 89
imp 2737 89
imp 248 2738
imp 2739 89
imp 2740 89
imp 231 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2749 1465
imp 2709 2750
imp 2682 2751
all 2752
all 2753
spec 1471 5 1898
spec 2754 1 2755
spec 1469 112 2756
spec 2655 17 2757
mp 1031 2758 1898
= 251 627
imp 2760 89
all 2761
imp 2762 89
imp 2763 306
all 2764
all 2765
all 2766
* 249 5
s 2768
= 1851 2769
imp 2770 89
all 2771
imp 2772 89
* 1 2769
+ 2774 634
= 17 2775
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
imp 2773 2780
imp 2781 89
imp 2782 89
imp 2767 2783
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
subst 2797 127 6 1898 1898
mp 2597 2759 2798
= 1746 2769
imp 2800 89
all 2801
imp 2802 89
+ 2774 627
= 17 2804
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
imp 2803 2809
imp 2810 89
imp 2811 89
imp 2767 2812
imp 2813 89
imp 2814 89
imp 248 2815
imp 2816 89
imp 2817 89
imp 231 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
s 6
= 678 193
refl 676
law 2829
subst 2828 127 6 1898 2830
subst 2826 676 2827 2831 1898
mp 2570 2799 2832
refl 17
law 2834
subst 2543 17 2486 2833 2835
mp 2538 2542 2836
mp 2455 2537 2837
mp 2376 2449 2838
mp 1592 1898 2839
intro 2840
gen 2841
mp 1033 2369 2842
intro 2843
dne 2844
mp 2368 1898 2845
intro 2846
gen 2847
mp 2343 2364 2848
intro 2849
dne 2850
intro 2851
intro 2852
intro 2853
gen 2854
gen 2855
gen 2856
mp 1621 2340 2857
intro 2858
= 17 193
imp 2860 89
all 2861
spec 468 5 1898
mp 410 2863 1898
= 251 1143
imp 2865 89
all 2866
imp 2867 89
imp 2868 306
all 2869
all 2870
all 2871
* 250 5
s 2873
= 677 2874
imp 2875 89
all 2876
imp 2877 89
* 1 2874
+ 2879 127
= 17 2880
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
imp 2878 2885
imp 2886 89
imp 2887 89
imp 2872 2888
imp 2889 89
imp 2890 89
imp 248 2891
imp 2892 89
imp 2893 89
imp 231 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
spec 1606 1 1898
spec 1605 5 2903
= 1370 2769
imp 2905 89
all 2906
imp 2907 89
+ 2774 262
= 17 2909
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
imp 2908 2914
imp 2915 89
imp 2916 89
imp 2767 2917
imp 2918 89
imp 2919 89
imp 248 2920
imp 2921 89
imp 2922 89
imp 231 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
subst 2931 17 193 1898 1898
mp 2902 2904 2932
mp 410 1898 2933
intro 2934
gen 2935
mp 2862 2864 2936
intro 2937
dne 2938
intro 2939
intro 2940
gen 2941
gen 2942
mp 1611 2859 2943
intro 2944
imp 1134 414
all 2946
imp 1606 2947
all 2948
imp 1091 414
all 2950
ind 1606
= 1 5
spec 1093 1 1898
mp 1091 2954 1898
refl 1
law 2956
subst 2953 1 51 2955 2957
spec 92 51 1898
subst 414 51 1 2958 2959
intro 2960
gen 2961
mp 2951 2952 2962
imp 1325 89
all 2964
spec 1034 6 1898
spec 2357 1 2358
spec 2356 5 2967
imp 1213 414
spec 2969 1 1898
mp 1325 2970 1898
mp 414 2968 2971
= 677 967
imp 2973 89
all 2974
imp 2975 89
+ 972 127
= 17 2977
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
imp 2976 2982
imp 2983 89
imp 2984 89
imp 960 2985
imp 2986 89
imp 2987 89
imp 248 2988
imp 2989 89
imp 2990 89
imp 231 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 1464 108
imp 1424 3000
imp 2749 108
imp 2709 3002
all 3003
spec 1476 168 1898
spec 3004 1 3005
spec 3001 5 3006
mp 1325 3007 1898
mp 2999 3008 1898
mp 204 2972 3009
mp 410 1898 3010
intro 3011
gen 3012
mp 2965 2966 3013
intro 3014
dne 3015
intro 3016
gen 3017
intro 3018
gen 3019
mp 2949 2963 3020
mp 1607 2945 3021
intro 3022
+ 676 17
+ 3024 1
= 3025 135
imp 3026 89
all 3027
imp 3028 89
= 1594 3024
imp 3030 89
all 3031
imp 3032 89
+ 262 112
s 3034
+ 3035 1
+ 678 112
= 3036 3037
imp 3038 89
all 3039
imp 3040 89
+ 3037 1
= 3042 5
imp 3043 89
all 3044
imp 3045 89
= 3036 5
imp 3047 89
all 3048
imp 3049 89
imp 3046 3050
imp 3041 3051
+ 1488 1
= 3053 17
imp 3054 89
all 3055
imp 3056 89
= 3053 5
imp 3058 89
all 3059
imp 3060 89
imp 108 3061
imp 3057 3062
all 3063
+ 249 5
s 135
spec 125 3066 1898
spec 3064 3065 3067
spec 3052 25 3068
= 3066 3065
= 1593 1
imp 3071 3050
spec 110 3066 1898
spec 3072 3065 3073
= 1 3024
s 128
= 677 3076
spec 11 112 1898
spec 3077 5 3078
refl 3065
law 3080
subst 3075 3065 3066 3079 3081
mp 3070 3074 3082
mp 3033 3069 3083
= 1370 127
imp 3085 89
all 3086
imp 3087 89
+ 127 5
= 3042 3089
imp 3090 89
all 3091
imp 3092 89
imp 121 3093
imp 3088 3094
= 1746 262
imp 3096 89
all 3097
imp 3098 89
+ 1143 17
+ 3100 1
= 3101 590
imp 3102 89
all 3103
imp 3104 89
imp 108 3105
imp 3099 3106
all 3107
= 1851 112
imp 3109 89
all 3110
imp 3111 89
+ 873 17
+ 3113 1
= 3114 135
imp 3115 89
all 3116
imp 3117 89
imp 108 3118
imp 3112 3119
all 3120
all 3121
spec 144 249 1898
spec 3122 17 3123
spec 3108 5 3124
spec 3095 1 3125
mp 1592 3126 1898
mp 108 3127 1898
mp 3029 3084 3128
intro 3129
intro 3130
gen 3131
gen 3132
gen 3133
gen 3134
mp 1604 3023 3135
intro 3136
imp 1562 89
all 3138
spec 1034 17 1898
spec 2306 1 2307
spec 123 127 3141
= 128 262
imp 3143 89
all 3144
imp 3145 89
imp 1700 121
imp 1397 3147
imp 3146 3148
= 2203 627
imp 3150 89
all 3151
imp 3152 89
imp 1805 108
imp 2263 3154
imp 3153 3155
all 3156
+ 627 1
= 3158 112
imp 3159 89
all 3160
imp 3161 89
= 677 1777
imp 3163 89
all 3164
imp 3165 89
+ 1782 127
= 17 3167
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
imp 3166 3172
imp 3173 89
imp 3174 89
imp 1775 3175
imp 3176 89
imp 3177 89
imp 248 3178
imp 3179 89
imp 3180 89
imp 231 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 3189 1525
imp 3162 3190
all 3191
all 3192
spec 1530 17 1898
spec 3193 112 3194
spec 3157 5 3195
spec 3149 1 3196
mp 1759 3197 1898
mp 1256 3198 1898
mp 1562 3199 1898
mp 108 3142 3200
mp 1706 1898 1898
intro 3202
intro 3203
mp 1754 1898 3204
intro 3205
dne 3206
spec 1705 1 3207
mp 1562 3208 1898
mp 1566 3201 3209
mp 1864 1898 3210
intro 3211
gen 3212
mp 3139 3140 3213
intro 3214
dne 3215
intro 3216
mp 1578 1898 3217
imp 2368 89
imp 2043 89
imp 3220 494
spec 1534 17 1898
spec 3221 5 3222
imp 1213 89
all 3224
spec 1034 168 1898
= 1370 262
imp 3227 89
all 3228
imp 3229 89
spec 181 127 1898
= 1851 17
imp 3232 89
all 3233
imp 3234 89
imp 108 1855
imp 3235 3236
all 3237
spec 125 676 1898
spec 3238 1 3239
spec 2399 127 3240
mp 1752 1898 1898
intro 3242
intro 3243
mp 1754 1898 3244
intro 3245
dne 3246
spec 1751 1 3247
mp 1213 3248 1898
mp 1572 3241 3249
imp 121 108
imp 505 3251
spec 125 1 1898
spec 124 5 3253
spec 3252 127 3254
imp 1562 108
imp 2709 3256
imp 3088 3257
= 677 1822
imp 3259 89
all 3260
imp 3261 89
+ 1827 127
= 17 3263
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
imp 3262 3268
imp 3269 89
imp 3270 89
imp 1820 3271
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
imp 1700 108
imp 3285 3286
imp 3099 3287
all 3288
v n12
s 3290
= 251 3291
imp 3292 89
all 3293
imp 3294 89
imp 3295 306
all 3296
all 3297
all 3298
* 1425 5
s 3300
= 677 3301
imp 3302 89
all 3303
imp 3304 89
* 1 3301
+ 3306 127
= 17 3307
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
imp 3305 3312
imp 3313 89
imp 3314 89
imp 3299 3315
imp 3316 89
imp 3317 89
imp 248 3318
imp 3319 89
imp 3320 89
imp 231 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3329 1525
imp 3112 3330
all 3331
all 3332
spec 1530 249 1898
spec 3333 17 3334
spec 3289 1 3335
spec 3258 5 3336
mp 1592 3337 1898
mp 1213 3338 1898
mp 1256 3339 1898
mp 204 3255 3340
mp 1864 3341 1898
mp 1566 3250 3342
mp 3230 3231 3343
mp 89 1898 3344
intro 3345
gen 3346
mp 3225 3226 3347
intro 3348
dne 3349
intro 3350
mp 3219 3223 3351
intro 3352
mp 1579 3218 3353
intro 3354
intro 3355
intro 3356
gen 3357
gen 3358
gen 3359
gen 3360
mp 1588 3137 3361
intro 3362
imp 204 89
spec 673 5 1973
mp 3364 3365 1898
mp 186 1898 3366
intro 3367
dne 3368
intro 3369
gen 3370
gen 3371
mp 1535 3363 3372
intro 3373
+ 1662 627
= 251 3375
imp 3376 89
all 3377
imp 3378 89
imp 3379 306
all 3380
all 3381
all 3382
+ 634 112
s 3384
* 3385 5
s 3386
= 677 3387
imp 3388 89
all 3389
imp 3390 89
* 1 3387
+ 3392 127
= 17 3393
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
imp 3391 3398
imp 3399 89
imp 3400 89
imp 3383 3401
imp 3402 89
imp 3403 89
imp 248 3404
imp 3405 89
imp 3406 89
imp 231 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
+ 1767 634
= 251 3416
imp 3417 89
all 3418
imp 3419 89
imp 3420 306
all 3421
all 3422
all 3423
+ 805 127
s 3425
* 3426 5
s 3427
= 780 3428
imp 3429 89
all 3430
imp 3431 89
* 1 3428
+ 3433 112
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
imp 248 3445
imp 3446 89
imp 3447 89
imp 231 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3456 750
+ 3290 634
= 251 3458
imp 3459 89
all 3460
imp 3461 89
imp 3462 306
all 3463
all 3464
all 3465
+ 838 127
s 3467
* 3468 5
s 3469
= 780 3470
imp 3471 89
all 3472
imp 3473 89
* 1 3470
+ 3475 112
= 17 3476
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
imp 3474 3481
imp 3482 89
imp 3483 89
imp 3466 3484
imp 3485 89
imp 3486 89
imp 248 3487
imp 3488 89
imp 3489 89
imp 231 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 3498 2211
all 3499
v n13
+ 3501 634
= 251 3502
imp 3503 89
all 3504
imp 3505 89
imp 3506 306
all 3507
all 3508
all 3509
+ 1662 127
s 3511
* 3512 5
s 3513
= 780 3514
imp 3515 89
all 3516
imp 3517 89
* 1 3514
+ 3519 112
= 17 3520
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
imp 3518 3525
imp 3526 89
imp 3527 89
imp 3510 3528
imp 3529 89
imp 3530 89
imp 248 3531
imp 3532 89
imp 3533 89
imp 231 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 3542 121
all 3543
all 3544
imp 1805 3545
spec 1523 127 1898
spec 3546 17 3547
mp 2682 3548 1898
spec 3500 1 3549
spec 3457 5 3550
= 1 590
refl 128
law 3553
subst 3552 128 112 1898 3554
subst 2931 112 128 3555 1898
mp 3415 3551 3556
mp 117 1898 3557
intro 3558
gen 3559
mp 131 1898 3560
intro 3561
dne 3562
intro 3563
intro 3564
intro 3565
gen 3566
gen 3567
gen 3568
gen 3569
mp 1531 3374 3570
intro 3571
+ 838 873
= 251 3573
imp 3574 89
all 3575
imp 3576 89
imp 3577 306
all 3578
all 3579
all 3580
+ 627 676
s 3582
* 3583 5
s 3584
= 780 3585
imp 3586 89
all 3587
imp 3588 89
* 1 3585
+ 3590 112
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
imp 248 3602
imp 3603 89
imp 3604 89
imp 231 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3613 121
all 3614
imp 1520 3615
all 3616
+ 805 0
= 251 3618
imp 3619 89
all 3620
imp 3621 89
imp 3622 306
all 3623
all 3624
all 3625
+ 262 0
s 3627
* 3628 5
s 3629
= 780 3630
imp 3631 89
all 3632
imp 3633 89
* 1 3630
+ 3635 112
= 17 3636
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
imp 3634 3641
imp 3642 89
imp 3643 89
imp 3626 3644
imp 3645 89
imp 3646 89
imp 248 3647
imp 3648 89
imp 3649 89
imp 231 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3658 108
all 3659
ind 1520
= 17 1
imp 3662 121
spec 110 5 1898
spec 3663 1 3664
imp 1562 3662
imp 1397 3666
imp 1700 104
imp 2263 3668
all 3669
spec 1260 17 1898
spec 3670 5 3671
spec 3667 1 3672
mp 1256 3673 1898
= 677 2769
imp 3675 89
all 3676
imp 3677 89
+ 2774 127
= 17 3679
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
imp 3678 3684
imp 3685 89
imp 3686 89
imp 2767 3687
imp 3688 89
imp 3689 89
imp 248 3690
imp 3691 89
imp 3692 89
imp 231 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
+ 17 0
add0 17
law 3703
subst 3701 3702 17 3704 1898
mp 950 3674 3705
mp 104 3665 3706
intro 3707
gen 3708
mp 3660 3661 3709
+ 1662 805
= 251 3711
imp 3712 89
all 3713
imp 3714 89
imp 3715 306
all 3716
all 3717
all 3718
+ 634 262
s 3720
* 3721 5
s 3722
= 780 3723
imp 3724 89
all 3725
imp 3726 89
* 1 3723
+ 3728 112
= 17 3729
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
imp 3727 3734
imp 3735 89
imp 3736 89
imp 3719 3737
imp 3738 89
imp 3739 89
imp 248 3740
imp 3741 89
imp 3742 89
imp 231 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
all 3752
spec 1034 135 1898
= 3158 17
imp 3755 89
all 3756
imp 3757 89
= 3158 5
imp 3759 89
all 3760
imp 3761 89
imp 108 3762
imp 3758 3763
all 3764
spec 125 112 1898
spec 3765 1 3766
spec 2213 5 3767
+ 1767 838
= 251 3769
imp 3770 89
all 3771
imp 3772 89
imp 3773 306
all 3774
all 3775
all 3776
+ 805 627
s 3778
* 3779 5
s 3780
= 780 3781
imp 3782 89
all 3783
imp 3784 89
* 1 3781
+ 3786 112
= 17 3787
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
imp 3785 3792
imp 3793 89
imp 3794 89
imp 3777 3795
imp 3796 89
imp 3797 89
imp 248 3798
imp 3799 89
imp 3800 89
imp 231 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 3809 2211
spec 3810 1 1898
mp 3751 3811 1898
mp 750 3768 3812
s 3711
= 251 3814
imp 3815 89
all 3816
imp 3817 89
imp 3818 306
all 3819
all 3820
all 3821
s 3721
* 3823 5
s 3824
= 677 3825
imp 3826 89
all 3827
imp 3828 89
* 1 3825
+ 3830 127
= 17 3831
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
imp 3829 3836
imp 3837 89
imp 3838 89
imp 3822 3839
imp 3840 89
imp 3841 89
imp 248 3842
imp 3843 89
imp 3844 89
imp 231 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
= 677 3781
imp 3854 89
all 3855
imp 3856 89
+ 3786 127
= 17 3858
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
imp 3857 3863
imp 3864 89
imp 3865 89
imp 3777 3866
imp 3867 89
imp 3868 89
imp 248 3869
imp 3870 89
imp 3871 89
imp 231 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
s 3769
= 251 3881
imp 3882 89
all 3883
imp 3884 89
imp 3885 306
all 3886
all 3887
all 3888
s 3779
* 3890 5
s 3891
= 780 3892
imp 3893 89
all 3894
imp 3895 89
* 1 3892
+ 3897 112
= 17 3898
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
imp 3896 3903
imp 3904 89
imp 3905 89
imp 3889 3906
imp 3907 89
imp 3908 89
imp 248 3909
imp 3910 89
imp 3911 89
imp 231 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3920 108
imp 3880 3921
+ 3290 1662
= 251 3923
imp 3924 89
all 3925
imp 3926 89
imp 3927 306
all 3928
all 3929
all 3930
s 1478
* 3932 5
s 3933
= 677 3934
imp 3935 89
all 3936
imp 3937 89
* 1 3934
+ 3939 127
= 17 3940
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
imp 3938 3945
imp 3946 89
imp 3947 89
imp 3931 3948
imp 3949 89
imp 3950 89
imp 248 3951
imp 3952 89
imp 3953 89
imp 231 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
s 3923
= 251 3963
imp 3964 89
all 3965
imp 3966 89
imp 3967 306
all 3968
all 3969
all 3970
s 3932
* 3972 5
s 3973
= 780 3974
imp 3975 89
all 3976
imp 3977 89
* 1 3974
+ 3979 112
= 17 3980
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
imp 3978 3985
imp 3986 89
imp 3987 89
imp 3971 3988
imp 3989 89
imp 3990 89
imp 248 3991
imp 3992 89
imp 3993 89
imp 231 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 4002 108
imp 3962 4003
all 4004
spec 1476 133 1898
spec 4005 1 4006
spec 3922 5 4007
mp 3751 4008 1898
+ 127 168
+ 262 249
= 4011 1
+ 17 127
+ 51 4013
= 1 3035
= 3035 1
+ 4013 51
+ 112 262
+ 4018 51
= 4019 1
+ 51 127
+ 17 4021
+ 112 216
+ 51 113
= 4023 4024
+ 127 8
+ 5 128
= 4026 4027
all 4028
spec 34 17 1898
spec 4029 51 4030
spec 4025 127 4031
+ 17 2419
+ 262 51
+ 112 4034
= 4035 113
+ 1 262
= 2203 4037
spec 15 127 1898
spec 4038 51 4039
refl 4033
law 4041
subst 4036 2419 4021 4040 4042
+ 4018 1
+ 112 2203
= 4044 4045
+ 3089 1
= 4047 4026
all 4048
spec 23 17 1898
spec 4049 127 4050
spec 4046 51 4051
subst 4020 4033 4022 4043 4052
subst 4020 4022 4014 4032 4053
s 4013
= 1 4019
+ 4013 0
s 4057
+ 4018 0
s 4059
= 4060 193
add0 4013
law 4062
refl 4058
law 4064
subst 4061 4057 4013 4063 4065
addS 4013 0
law 4067
subst 4020 4058 4055 4066 4068
refl 4017
law 4070
subst 4056 4017 4055 4069 4071
= 3035 193
spec 4038 17 4039
refl 1593
law 4075
subst 4073 133 4013 4074 4076
subst 4016 4055 4017 4072 4077
subst 4016 4017 4014 4054 4078
subst 4015 1593 4014 4079 4076
+ 51 17
+ 127 4081
+ 262 2411
= 4083 1
+ 51 133
+ 51 3034
= 4086 216
refl 4085
law 4088
subst 4087 133 4013 4074 4089
+ 262 216
+ 51 2203
= 4091 4092
+ 627 8
+ 5 3158
= 4094 4095
all 4096
spec 34 127 1898
spec 4097 51 4098
spec 4093 17 4099
subst 4084 4085 4014 4090 4100
= 4011 2203
= 249 1
= 113 2486
spec 15 17 1898
spec 4104 51 4105
= 1 2414
= 2414 1
s 3702
= 2423 193
refl 4109
law 4111
subst 4110 3702 17 3704 4112
addS 17 0
law 4114
subst 4108 4109 168 4113 4115
refl 2080
law 4117
subst 4107 2080 168 4116 4118
subst 4103 2080 4081 4106 4119
refl 4010
law 4121
subst 4102 168 4081 4120 4122
subst 4012 4082 4014 4101 4123
subst 4012 4014 1593 4080 4124
subst 2931 4010 1593 4125 1898
mp 3853 4009 4126
mp 204 3813 4127
mp 2303 1898 4128
intro 4129
gen 4130
mp 3753 3754 4131
intro 4132
dne 4133
intro 4134
gen 4135
intro 4136
gen 4137
mp 3617 3710 4138
intro 4139
gen 4140
gen 4141
mp 1524 3572 4142
intro 4143
= 17 0
imp 4145 89
spec 198 17 1898
mp 4146 4147 1898
spec 130 1 1898
= 3089 1
spec 2416 1 2417
subst 4150 2486 17 2836 4151
mp 114 4149 4152
intro 4153
mp 132 1898 4154
intro 4155
gen 4156
mp 1033 2369 4157
intro 4158
dne 4159
mp 117 1898 4160
intro 4161
gen 4162
mp 2343 4148 4163
intro 4164
dne 4165
mp 108 1898 4166
intro 4167
= 1 17
= 677 218
imp 4170 89
all 4171
imp 4172 89
+ 223 127
= 17 4174
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
imp 4173 4179
imp 4180 89
imp 4181 89
imp 310 4182
imp 4183 89
imp 4184 89
imp 248 4185
imp 4186 89
imp 4187 89
imp 231 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
spec 1063 5 1898
subst 2931 17 0 1898 1898
mp 4196 4197 4198
refl 5
law 4200
subst 4169 5 0 4199 4201
spec 97 1 1898
subst 204 0 5 4202 4203
mp 108 1898 4204
intro 4205
mp 4146 4168 4206
intro 4207
dne 4208
intro 4209
intro 4210
gen 4211
gen 4212
gen 4213
mp 1477 4144 4214
intro 4215
+ 262 127
s 4217
+ 4218 1
= 4219 1436
imp 4220 89
all 4221
imp 4222 89
+ 1441 4217
= 17 4224
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
imp 4223 4229
imp 4230 89
imp 4231 89
imp 1433 4232
imp 4233 89
imp 4234 89
imp 248 4235
imp 4236 89
imp 4237 89
imp 231 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
= 677 2721
imp 4247 89
all 4248
imp 4249 89
+ 2726 127
= 17 4251
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
imp 4250 4256
imp 4257 89
imp 4258 89
imp 2718 4259
imp 4260 89
imp 4261 89
imp 248 4262
imp 4263 89
imp 4264 89
imp 231 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
imp 2749 104
imp 4273 4274
s 1812
= 251 4276
imp 4277 89
all 4278
imp 4279 89
imp 4280 306
all 4281
all 4282
all 4283
s 952
* 4285 5
s 4286
= 677 4287
imp 4288 89
all 4289
imp 4290 89
* 1 4287
+ 4292 127
= 17 4293
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
imp 4291 4298
imp 4299 89
imp 4300 89
imp 4284 4301
imp 4302 89
imp 4303 89
imp 248 4304
imp 4305 89
imp 4306 89
imp 231 4307
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
= 780 4287
imp 4316 89
all 4317
imp 4318 89
+ 4292 112
= 17 4320
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
imp 4319 4325
imp 4326 89
imp 4327 89
imp 4284 4328
imp 4329 89
imp 4330 89
imp 248 4331
imp 4332 89
imp 4333 89
imp 231 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
imp 4342 104
imp 4315 4343
all 4344
spec 1260 250 1898
spec 4345 1 4346
spec 4275 18 4347
mp 1464 4348 1898
= 1746 1672
imp 4350 89
all 4351
imp 4352 89
+ 1677 627
= 17 4354
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
imp 4353 4359
imp 4360 89
imp 4361 89
imp 1670 4362
imp 4363 89
imp 4364 89
imp 248 4365
imp 4366 89
imp 4367 89
imp 231 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
+ 627 112
s 4377
+ 4378 1
= 4379 2721
imp 4380 89
all 4381
imp 4382 89
+ 2726 4377
= 17 4384
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
imp 4383 4389
imp 4390 89
imp 4391 89
imp 2718 4392
imp 4393 89
imp 4394 89
imp 248 4395
imp 4396 89
imp 4397 89
imp 231 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 1745 4406
imp 4376 4407
= 1337 4287
imp 4409 89
all 4410
imp 4411 89
+ 4292 1335
= 17 4413
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
imp 4412 4418
imp 4419 89
imp 4420 89
imp 4284 4421
imp 4422 89
imp 4423 89
imp 248 4424
imp 4425 89
imp 4426 89
imp 231 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 1850 4435
imp 3189 4436
all 4437
spec 1368 112 1898
spec 4438 17 4439
spec 4408 5 4440
mp 1397 4441 1898
mp 1424 4442 1898
mp 4246 4349 4443
intro 4444
intro 4445
intro 4446
gen 4447
gen 4448
gen 4449
gen 4450
mp 1472 4216 4451
intro 4452
= 963 1436
imp 4454 89
all 4455
imp 4456 89
+ 1441 961
= 17 4458
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
imp 4457 4463
imp 4464 89
imp 4465 89
imp 1433 4466
imp 4467 89
imp 4468 89
imp 248 4469
imp 4470 89
imp 4471 89
imp 231 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
imp 1562 4481
imp 4482 89
imp 4483 89
all 4484
= 963 2721
imp 4486 89
all 4487
imp 4488 89
+ 2726 961
= 17 4490
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
imp 4489 4495
imp 4496 89
imp 4497 89
imp 2718 4498
imp 4499 89
imp 4500 89
imp 248 4501
imp 4502 89
imp 4503 89
imp 231 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
imp 1700 4513
imp 4514 89
imp 4515 89
all 4516
imp 4517 89
imp 1213 4518
spec 1003 17 1898
spec 4519 1 4520
mp 1325 4521 1898
s 4018
+ 4523 1
= 4524 2721
imp 4525 89
all 4526
imp 4527 89
+ 2726 4018
= 17 4529
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
imp 4528 4534
imp 4535 89
imp 4536 89
imp 2718 4537
imp 4538 89
imp 4539 89
imp 248 4540
imp 4541 89
imp 4542 89
imp 231 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 1805 104
imp 3189 4552
all 4553
spec 1260 112 1898
spec 4554 1 4555
spec 3669 17 4556
mp 1562 1898 1898
intro 4558
intro 4559
mp 4482 1898 4560
intro 4561
dne 4562
mp 1562 4557 4563
mp 1397 4564 1898
mp 4480 1898 1898
intro 4566
intro 4567
mp 4482 1898 4568
intro 4569
dne 4570
subst 4551 1 17 4565 4571
mp 4246 1898 4572
intro 4573
gen 4574
mp 4485 4522 4575
intro 4576
dne 4577
intro 4578
intro 4579
gen 4580
gen 4581
gen 4582
mp 1369 4453 4583
intro 4584
spec 1332 1 1898
mp 1260 1898 1898
intro 4587
intro 4588
mp 1331 4586 4589
intro 4590
dne 4591
gen 4592
mp 1334 4585 4593
intro 4594
imp 2651 104
imp 2999 4596
all 4597
all 4598
imp 4599 89
imp 1329 4600
imp 4601 89
imp 1332 4602
all 4603
imp 1062 104
imp 4196 4605
all 4606
all 4607
= 677 235
imp 4609 89
all 4610
imp 4611 89
+ 240 127
= 17 4613
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
imp 4612 4618
imp 4619 89
imp 4620 89
imp 338 4621
imp 4622 89
imp 4623 89
imp 248 4624
imp 4625 89
imp 4626 89
imp 231 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
imp 1091 104
imp 4635 4636
all 4637
all 4638
imp 4639 89
imp 4608 4640
imp 4641 89
ind 1332
spec 1063 1 1898
mp 1062 4644 1898
subst 2953 1 0 4645 2957
mp 4196 4197 1898
subst 3662 0 1 4646 4647
intro 4648
intro 4649
gen 4650
gen 4651
mp 4608 1898 4652
spec 1093 5 1898
mp 4635 4654 1898
subst 3662 51 1 2958 4655
intro 4656
intro 4657
gen 4658
gen 4659
mp 4639 4653 4660
intro 4661
mp 4642 4643 4662
mp 1329 1898 1898
intro 4664
intro 4665
mp 1331 1898 4666
intro 4667
dne 4668
mp 1329 1898 4669
= 112 8
imp 4671 89
imp 1745 4672
imp 4673 89
imp 4674 89
imp 2263 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
all 4681
imp 1850 1215
imp 4683 89
imp 4684 89
imp 3189 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 1464 4693
spec 1228 17 1898
spec 4694 5 4695
mp 2999 4696 1898
= 112 17
= 251 3290
imp 4699 89
all 4700
imp 4701 89
imp 4702 306
all 4703
all 4704
all 4705
* 1174 5
s 4707
= 677 4708
imp 4709 89
all 4710
imp 4711 89
* 1 4708
+ 4713 127
= 17 4714
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
imp 4712 4719
imp 4720 89
imp 4721 89
imp 4706 4722
imp 4723 89
imp 4724 89
imp 248 4725
imp 4726 89
imp 4727 89
imp 231 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
= 780 3301
imp 4737 89
all 4738
imp 4739 89
+ 3306 112
= 17 4741
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
imp 4740 4746
imp 4747 89
imp 4748 89
imp 3299 4749
imp 4750 89
imp 4751 89
imp 248 4752
imp 4753 89
imp 4754 89
imp 231 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
= 127 8
imp 4764 89
imp 4763 4765
imp 4766 89
imp 4767 89
imp 4736 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
all 4774
= 1370 2721
imp 4776 89
all 4777
imp 4778 89
+ 2726 262
= 17 4780
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
imp 4779 4785
imp 4786 89
imp 4787 89
imp 2718 4788
imp 4789 89
imp 4790 89
imp 248 4791
imp 4792 89
imp 4793 89
imp 231 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
= 251 3501
imp 4803 89
all 4804
imp 4805 89
imp 4806 306
all 4807
all 4808
all 4809
* 1707 5
s 4811
= 677 4812
imp 4813 89
all 4814
imp 4815 89
* 1 4812
+ 4817 127
= 17 4818
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
imp 4816 4823
imp 4824 89
imp 4825 89
imp 4810 4826
imp 4827 89
imp 4828 89
imp 248 4829
imp 4830 89
imp 4831 89
imp 231 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
s 3501
= 251 4841
imp 4842 89
all 4843
imp 4844 89
imp 4845 306
all 4846
all 4847
all 4848
* 2710 5
s 4850
= 780 4851
imp 4852 89
all 4853
imp 4854 89
* 1 4851
+ 4856 112
= 17 4857
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
imp 4855 4862
imp 4863 89
imp 4864 89
imp 4849 4865
imp 4866 89
imp 4867 89
imp 248 4868
imp 4869 89
imp 4870 89
imp 231 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 4879 1215
imp 4880 89
imp 4881 89
imp 4840 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 4342 4890
spec 1228 127 1898
spec 4891 17 4892
mp 4802 4893 1898
= 127 112
= 262 127
= 627 1
+ 112 17
= 1335 1
= 1 262
refl 127
law 4901
subst 4900 127 8 1898 4902
= 2486 18
= 1 127
= 1746 4708
imp 4906 89
all 4907
imp 4908 89
+ 4713 627
= 17 4910
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
imp 4909 4915
imp 4916 89
imp 4917 89
imp 4706 4918
imp 4919 89
imp 4920 89
imp 248 4921
imp 4922 89
imp 4923 89
imp 231 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
= 1851 4812
imp 4933 89
all 4934
imp 4935 89
+ 4817 634
= 17 4937
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
imp 4936 4942
imp 4943 89
imp 4944 89
imp 4810 4945
imp 4946 89
imp 4947 89
imp 248 4948
imp 4949 89
imp 4950 89
imp 231 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
= 780 4812
imp 4960 89
all 4961
imp 4962 89
+ 4817 112
= 17 4964
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
imp 4963 4969
imp 4970 89
imp 4971 89
imp 4810 4972
imp 4973 89
imp 4974 89
imp 248 4975
imp 4976 89
imp 4977 89
imp 231 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
= 127 1
imp 4986 4987
imp 4959 4988
v n14
= 251 4990
imp 4991 89
all 4992
imp 4993 89
imp 4994 306
all 4995
all 4996
all 4997
* 1812 5
s 4999
= 677 5000
imp 5001 89
all 5002
imp 5003 89
* 1 5000
+ 5005 127
= 17 5006
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
imp 5004 5011
imp 5012 89
imp 5013 89
imp 4998 5014
imp 5015 89
imp 5016 89
imp 248 5017
imp 5018 89
imp 5019 89
imp 231 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
= 780 5000
imp 5029 89
all 5030
imp 5031 89
+ 5005 112
= 17 5033
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
imp 5032 5038
imp 5039 89
imp 5040 89
imp 4998 5041
imp 5042 89
imp 5043 89
imp 248 5044
imp 5045 89
imp 5046 89
imp 231 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
imp 5055 104
imp 5028 5056
all 5057
all 5058
s 4990
= 251 5060
imp 5061 89
all 5062
imp 5063 89
imp 5064 306
all 5065
all 5066
all 5067
* 4276 5
s 5069
= 677 5070
imp 5071 89
all 5072
imp 5073 89
* 1 5070
+ 5075 127
= 17 5076
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
imp 5074 5081
imp 5082 89
imp 5083 89
imp 5068 5084
imp 5085 89
imp 5086 89
imp 248 5087
imp 5088 89
imp 5089 89
imp 231 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
= 780 5070
imp 5099 89
all 5100
imp 5101 89
+ 5075 112
= 17 5103
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
imp 5102 5108
imp 5109 89
imp 5110 89
imp 5068 5111
imp 5112 89
imp 5113 89
imp 248 5114
imp 5115 89
imp 5116 89
imp 231 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
imp 5125 104
imp 5098 5126
all 5127
all 5128
imp 5129 89
imp 5059 5130
mp 5059 1898 1898
intro 5132
intro 5133
mp 5131 1898 5134
intro 5135
dne 5136
spec 5058 112 5137
spec 4989 5 5138
mp 4932 5139 1898
mp 4736 5140 1898
refl 112
law 5142
subst 4905 112 5 5141 5143
= 25 18
= 1370 3301
imp 5146 89
all 5147
imp 5148 89
+ 3306 262
= 17 5150
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
imp 5149 5155
imp 5156 89
imp 5157 89
imp 3299 5158
imp 5159 89
imp 5160 89
imp 248 5161
imp 5162 89
imp 5163 89
imp 231 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
= 1746 4851
imp 5173 89
all 5174
imp 5175 89
+ 4856 627
= 17 5177
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
imp 5176 5182
imp 5183 89
imp 5184 89
imp 4849 5185
imp 5186 89
imp 5187 89
imp 248 5188
imp 5189 89
imp 5190 89
imp 231 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
= 112 1
imp 4879 5200
imp 5199 5201
mp 5129 1898 1898
intro 5203
intro 5204
mp 5131 1898 5205
intro 5206
dne 5207
spec 5128 17 5208
spec 5202 1 5209
mp 5172 5210 1898
mp 4763 5211 1898
subst 2543 17 1 5212 2835
refl 8
law 5214
subst 5145 1 17 5213 5215
subst 4904 5 112 5144 5216
subst 4899 8 127 4903 5217
subst 4897 4898 127 5218 1898
intro 5219
mp 4764 1898 1898
intro 5221
intro 5222
mp 4766 1898 5223
intro 5224
dne 5225
mp 4764 5220 5226
intro 5227
mp 4763 1898 1898
intro 5229
intro 5230
mp 4766 1898 5231
intro 5232
dne 5233
mp 4763 5228 5234
intro 5235
mp 4767 1898 1898
intro 5237
intro 5238
mp 4769 1898 5239
intro 5240
dne 5241
mp 4767 5236 5242
intro 5243
mp 4736 1898 1898
intro 5245
intro 5246
mp 4769 1898 5247
intro 5248
dne 5249
mp 4736 5244 5250
intro 5251
mp 4770 5252 1898
mp 4896 1898 5253
intro 5254
gen 5255
mp 4772 1898 5256
intro 5257
dne 5258
mp 4895 1898 5259
intro 5260
gen 5261
mp 4775 4894 5262
intro 5263
dne 5264
intro 5265
mp 4671 1898 1898
intro 5267
intro 5268
mp 4673 1898 5269
intro 5270
dne 5271
mp 4671 5266 5272
intro 5273
mp 1745 1898 1898
intro 5275
intro 5276
mp 4673 1898 5277
intro 5278
dne 5279
mp 1745 5274 5280
intro 5281
mp 4674 1898 1898
intro 5283
intro 5284
mp 4676 1898 5285
intro 5286
dne 5287
mp 4674 5282 5288
intro 5289
mp 2263 1898 1898
intro 5291
intro 5292
mp 4676 1898 5293
intro 5294
dne 5295
mp 2263 5290 5296
intro 5297
mp 4677 5298 1898
mp 4698 1898 5299
intro 5300
gen 5301
mp 4679 1898 5302
intro 5303
dne 5304
mp 37 1898 5305
intro 5306
gen 5307
mp 4682 4697 5308
intro 5309
dne 5310
intro 5311
intro 5312
gen 5313
gen 5314
mp 4599 4670 5315
intro 5316
intro 5317
gen 5318
mp 4604 4663 5319
mp 1333 4595 5320
intro 5321
imp 4682 89
imp 1850 4765
imp 5324 89
imp 5325 89
imp 3189 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
* 678 17
s 5335
= 7 5336
imp 5337 89
all 5338
imp 5339 89
* 1 5336
+ 5341 5
= 112 5342
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
imp 5340 5347
imp 5348 89
imp 5349 89
all 5350
= 262 388
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
imp 377 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
all 5361
spec 405 5 1898
spec 5362 1 5363
spec 403 112 5364
= 262 8
imp 5366 89
imp 4763 5367
imp 5368 89
imp 5369 89
imp 4736 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
* 1183 112
s 5379
= 7 5380
imp 5381 89
all 5382
imp 5383 89
* 1 5380
+ 5385 5
= 127 5386
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
imp 5384 5391
imp 5392 89
imp 5393 89
all 5394
imp 862 89
all 5396
imp 5397 89
= 627 388
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
imp 377 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
all 5408
spec 405 17 1898
spec 5409 5 5410
spec 5398 676 5411
= 627 8
imp 5413 89
imp 4879 5414
imp 5415 89
imp 5416 89
imp 4840 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
= 1370 4708
imp 5426 89
all 5427
imp 5428 89
+ 4713 262
= 17 5430
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
imp 5429 5435
imp 5436 89
imp 5437 89
imp 4706 5438
imp 5439 89
imp 5440 89
imp 248 5441
imp 5442 89
imp 5443 89
imp 231 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
= 262 25
imp 5453 89
imp 4763 5454
imp 5455 89
imp 5456 89
imp 5452 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
spec 5423 5 1898
spec 5460 1 1898
= 262 224
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
imp 222 5469
imp 5470 89
= 262 241
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
imp 239 5476
imp 5477 89
= 805 264
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
imp 261 5483
imp 5484 89
= 805 279
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
imp 277 5490
imp 5491 89
= 805 297
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
imp 295 5497
imp 5498 89
imp 5492 5499
imp 5485 5500
imp 1666 5501
all 5502
all 5503
all 5504
= 262 1678
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
imp 1676 5510
imp 5511 89
imp 5512 89
imp 5505 5513
imp 5514 89
imp 5515 89
imp 5478 5516
imp 5517 89
imp 5518 89
imp 5471 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
spec 3187 112 1898
* 51 112
s 5526
= 216 5527
imp 5528 89
all 5529
imp 5530 89
* 1 5527
+ 5532 0
= 127 5533
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
imp 5531 5538
imp 5539 89
* 232 112
s 5541
= 233 5542
imp 5543 89
all 5544
imp 5545 89
* 1 5542
+ 5547 51
= 127 5548
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
imp 5546 5553
imp 5554 89
* 249 627
s 5556
= 169 5557
imp 5558 89
all 5559
imp 5560 89
* 1 5557
+ 5562 17
= 634 5563
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
imp 5561 5568
imp 5569 89
* 250 627
s 5571
= 7 5572
imp 5573 89
all 5574
imp 5575 89
* 1 5572
+ 5577 5
= 634 5578
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
imp 5576 5583
imp 5584 89
* 289 627
s 5586
= 288 5587
imp 5588 89
all 5589
imp 5590 89
* 1 5587
+ 5592 18
= 634 5593
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
imp 5591 5598
imp 5599 89
imp 5585 5600
imp 5570 5601
imp 1138 5602
all 5603
all 5604
all 5605
* 1143 112
s 5607
= 169 5608
imp 5609 89
all 5610
imp 5611 89
* 1 5608
+ 5613 17
= 127 5614
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
imp 5612 5619
imp 5620 89
imp 5621 89
imp 5606 5622
imp 5623 89
imp 5624 89
imp 5555 5625
imp 5626 89
imp 5627 89
imp 5540 5628
imp 5629 89
spec 5522 17 1898
mp 5540 1898 1898
mp 5555 1898 1898
+ 882 1
= 5634 2710
imp 5635 89
all 5636
imp 5637 89
* 676 634
s 5639
= 780 5640
imp 5641 89
all 5642
imp 5643 89
* 1 5640
+ 5645 112
= 805 5646
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
imp 5644 5651
imp 5652 89
* 882 634
s 5654
= 7 5655
imp 5656 89
all 5657
imp 5658 89
* 1 5655
+ 5660 5
= 805 5661
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
imp 5659 5666
imp 5667 89
+ 3066 1
* 1104 634
s 5670
= 5669 5671
imp 5672 89
all 5673
imp 5674 89
* 1 5671
+ 5676 135
= 805 5677
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
imp 5675 5682
imp 5683 89
imp 5668 5684
imp 5653 5685
imp 5638 5686
+ 964 1
= 5688 4276
imp 5689 89
all 5690
imp 5691 89
* 678 805
s 5693
= 169 5694
imp 5695 89
all 5696
imp 5697 89
* 1 5694
+ 5699 17
= 838 5700
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
imp 5698 5705
imp 5706 89
* 964 805
s 5708
= 7 5709
imp 5710 89
all 5711
imp 5712 89
* 1 5709
+ 5714 5
= 838 5715
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
imp 5713 5720
imp 5721 89
* 965 805
s 5723
= 288 5724
imp 5725 89
all 5726
imp 5727 89
* 1 5724
+ 5729 18
= 838 5730
imp 5731 89
all 5732
imp 5733 89
imp 5734 89
imp 5728 5735
imp 5736 89
imp 5722 5737
imp 5707 5738
imp 5692 5739
all 5740
s 3291
= 251 5742
imp 5743 89
all 5744
imp 5745 89
* 249 838
s 5747
= 169 5748
imp 5749 89
all 5750
imp 5751 89
* 1 5748
+ 5753 17
= 1662 5754
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
imp 5752 5759
imp 5760 89
* 250 838
s 5762
= 7 5763
imp 5764 89
all 5765
imp 5766 89
* 1 5763
+ 5768 5
= 1662 5769
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
imp 5767 5774
imp 5775 89
* 289 838
s 5777
= 288 5778
imp 5779 89
all 5780
imp 5781 89
* 1 5778
+ 5783 18
= 1662 5784
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
imp 5782 5789
imp 5790 89
imp 5776 5791
imp 5761 5792
imp 5746 5793
all 5794
all 5795
spec 5796 17 1898
spec 5741 5 5797
spec 5687 1 5798
+ 838 1
= 5800 1425
imp 5801 89
all 5802
imp 5803 89
= 5634 1662
imp 5805 89
all 5806
imp 5807 89
+ 1662 1
= 5809 5
imp 5810 89
all 5811
imp 5812 89
= 5634 5
imp 5814 89
all 5815
imp 5816 89
imp 5813 5817
imp 5808 5818
= 5688 17
imp 5820 89
all 5821
imp 5822 89
= 5688 5
imp 5824 89
all 5825
imp 5826 89
imp 108 5827
imp 5823 5828
all 5829
s 168
spec 125 5831 1898
spec 5830 805 5832
spec 5819 952 5833
mp 1138 5834 1898
+ 1174 1
= 5836 1425
imp 5837 89
all 5838
imp 5839 89
= 5800 1174
imp 5841 89
all 5842
imp 5843 89
= 5809 1707
imp 5845 89
all 5846
imp 5847 89
+ 1707 1
= 5849 5
imp 5850 89
all 5851
imp 5852 89
imp 5853 5813
imp 5848 5854
+ 1767 1
= 5856 17
imp 5857 89
all 5858
imp 5859 89
= 5856 5
imp 5861 89
all 5862
imp 5863 89
imp 108 5864
imp 5860 5865
all 5866
spec 125 805 1898
spec 5867 951 5868
spec 5855 952 5869
spec 102 805 1898
mp 5844 5870 5871
= 5836 1174
imp 5873 89
all 5874
imp 5875 89
= 5849 1707
imp 5877 89
all 5878
imp 5879 89
imp 5853 5853
imp 5880 5881
+ 1812 1
= 5883 17
imp 5884 89
all 5885
imp 5886 89
= 5883 5
imp 5888 89
all 5889
imp 5890 89
imp 108 5891
imp 5887 5892
all 5893
spec 125 951 1898
spec 5894 951 5895
spec 5882 952 5896
spec 92 951 1898
mp 5876 5897 5898
spec 102 951 1898
mp 5840 5899 5900
mp 5840 5872 5901
mp 5804 5835 5902
mp 1429 5799 5903
mp 5570 5904 1898
mp 5585 5905 1898
intro 5906
intro 5907
intro 5908
gen 5909
gen 5910
gen 5911
mp 5606 1898 5912
mp 5621 5913 1898
intro 5914
mp 5624 5633 5915
intro 5916
mp 5627 5632 5917
intro 5918
mp 5630 5631 5919
intro 5920
mp 5524 5525 5921
intro 5922
mp 3189 1898 5923
imp 1711 5501
all 5925
all 5926
all 5927
= 169 1717
imp 5929 89
all 5930
imp 5931 89
+ 1722 17
= 262 5933
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
imp 5932 5938
imp 5939 89
imp 5940 89
imp 5928 5941
imp 5942 89
imp 5943 89
imp 5478 5944
imp 5945 89
imp 5946 89
imp 5471 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
spec 1848 112 1898
imp 1178 5602
all 5954
all 5955
all 5956
imp 5957 5394
imp 5958 89
imp 5959 89
imp 5555 5960
imp 5961 89
imp 5962 89
imp 5540 5963
imp 5964 89
spec 5950 17 1898
= 5634 1707
imp 5967 89
all 5968
imp 5969 89
imp 5853 5817
imp 5970 5971
spec 5830 951 5832
spec 5972 952 5973
mp 1178 5974 1898
mp 5840 5975 5900
mp 1429 5799 5976
mp 5570 5977 1898
mp 5585 5978 1898
intro 5979
intro 5980
intro 5981
gen 5982
gen 5983
gen 5984
mp 5957 1898 5985
mp 5393 5986 1898
intro 5987
mp 5959 5633 5988
intro 5989
mp 5962 5632 5990
intro 5991
mp 5965 5966 5992
intro 5993
mp 5952 5953 5994
intro 5995
mp 1850 1898 5996
* 1434 112
s 5998
= 288 5999
imp 6000 89
all 6001
imp 6002 89
* 1 5999
+ 6004 18
= 127 6005
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
imp 6003 6010
imp 6011 89
= 1370 5999
imp 6013 89
all 6014
imp 6015 89
+ 6004 262
= 127 6017
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
imp 6016 6022
imp 6023 89
* 2719 127
s 6025
= 1746 6026
imp 6027 89
all 6028
imp 6029 89
* 1 6026
+ 6031 627
= 262 6032
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
imp 6030 6037
imp 6038 89
= 7 6026
imp 6040 89
all 6041
imp 6042 89
+ 6031 5
= 262 6044
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
imp 6043 6049
imp 6050 89
= 262 1
imp 6051 6052
imp 6039 6053
* 4285 262
s 6055
= 169 6056
imp 6057 89
all 6058
imp 6059 89
* 1 6056
+ 6061 17
= 627 6062
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
imp 6060 6067
imp 6068 89
= 7 6056
imp 6070 89
all 6071
imp 6072 89
+ 6061 5
= 627 6074
imp 6075 89
all 6076
imp 6077 89
imp 6078 89
imp 6073 6079
imp 6080 89
imp 6081 104
imp 6069 6082
all 6083
= 7 5557
imp 6085 89
all 6086
imp 6087 89
+ 5562 5
= 634 6089
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
imp 6088 6094
imp 6095 89
imp 6096 104
imp 5570 6097
all 6098
all 6099
= 805 732
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
imp 731 6105
imp 6106 89
imp 6107 104
imp 5485 6108
all 6109
all 6110
all 6111
spec 745 112 1898
spec 6112 17 6113
spec 6100 964 6114
spec 6084 127 6115
spec 6054 8 6116
mp 6024 6117 1898
+ 1183 1
= 6119 1183
imp 6120 89
all 6121
imp 6122 89
+ 1095 1
= 6124 1095
imp 6125 89
all 6126
imp 6127 89
* 873 127
s 6129
= 780 6130
imp 6131 89
all 6132
imp 6133 89
* 1 6130
+ 6135 112
= 262 6136
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
imp 6134 6141
imp 6142 89
* 1095 127
s 6144
= 7 6145
imp 6146 89
all 6147
imp 6148 89
* 1 6145
+ 6150 5
= 262 6151
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
imp 6149 6156
imp 6157 89
= 5669 6026
imp 6159 89
all 6160
imp 6161 89
+ 6031 135
= 262 6163
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
imp 6162 6168
imp 6169 89
imp 6158 6170
imp 6143 6171
imp 6128 6172
+ 952 1
= 6174 952
imp 6175 89
all 6176
imp 6177 89
* 951 262
s 6179
= 169 6180
imp 6181 89
all 6182
imp 6183 89
* 1 6180
+ 6185 17
= 627 6186
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
imp 6184 6191
imp 6192 89
* 952 262
s 6194
= 7 6195
imp 6196 89
all 6197
imp 6198 89
* 1 6195
+ 6200 5
= 627 6201
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
imp 6199 6206
imp 6207 89
= 288 6056
imp 6209 89
all 6210
imp 6211 89
+ 6061 18
= 627 6213
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
imp 6212 6218
imp 6219 89
imp 6208 6220
imp 6193 6221
imp 6178 6222
all 6223
imp 1429 5602
all 6225
all 6226
spec 6227 262 1898
spec 6224 5 6228
spec 6173 1 6229
spec 92 964 1898
mp 6123 6230 6231
mp 5621 6232 1898
mp 5393 6233 1898
mp 6012 6118 6234
mp 4764 5997 6235
intro 6236
mp 5325 5924 6237
intro 6238
mp 5328 5464 6239
intro 6240
mp 5462 5463 6241
intro 6242
mp 5425 1898 6243
intro 6244
gen 6245
mp 5395 5412 6246
intro 6247
dne 6248
mp 5378 1898 6249
intro 6250
gen 6251
mp 5351 5365 6252
intro 6253
dne 6254
intro 6255
mp 1119 1898 1898
intro 6257
intro 6258
mp 1121 1898 6259
intro 6260
dne 6261
mp 1119 6256 6262
intro 6263
mp 1103 1898 1898
intro 6265
intro 6266
mp 1121 1898 6267
intro 6268
dne 6269
mp 1103 6264 6270
intro 6271
mp 1122 1898 1898
intro 6273
intro 6274
mp 1124 1898 6275
intro 6276
dne 6277
mp 1122 6272 6278
intro 6279
mp 248 1898 1898
intro 6281
intro 6282
mp 1124 1898 6283
intro 6284
dne 6285
mp 248 6280 6286
intro 6287
mp 1125 1898 1898
intro 6289
intro 6290
mp 1127 1898 6291
intro 6292
dne 6293
mp 1125 6288 6294
intro 6295
mp 231 1898 1898
intro 6297
intro 6298
mp 1127 1898 6299
intro 6300
dne 6301
mp 231 6296 6302
intro 6303
mp 1128 6304 1898
mp 5334 1898 6305
intro 6306
gen 6307
mp 1130 1898 6308
intro 6309
dne 6310
mp 5323 1898 6311
intro 6312
gen 6313
mp 1133 1898 6314
intro 6315
dne 6316
intro 6317
gen 6318
gen 6319
mp 1229 5322 6320
intro 6321
= 5 51
= 17 51
* 232 17
s 6325
= 677 6326
imp 6327 89
all 6328
imp 6329 89
* 1 6326
+ 6331 127
= 112 6332
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
imp 6330 6337
imp 6338 89
= 7 6326
imp 6340 89
all 6341
imp 6342 89
+ 6331 5
= 112 6344
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
imp 6343 6349
imp 6350 89
imp 6351 5200
imp 6339 6352
= 169 5542
imp 6354 89
all 6355
imp 6356 89
+ 5547 17
= 127 6358
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
imp 6357 6363
imp 6364 89
= 7 5542
imp 6366 89
all 6367
imp 6368 89
+ 5547 5
= 127 6370
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
imp 6369 6375
imp 6376 89
imp 6377 104
imp 6365 6378
all 6379
= 627 264
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
imp 261 6385
imp 6386 89
= 627 732
imp 6388 89
all 6389
imp 6390 89
imp 6391 89
imp 731 6392
imp 6393 89
imp 6394 104
imp 6387 6395
all 6396
all 6397
all 6398
spec 745 5 1898
spec 6399 1 6400
spec 743 51 6401
spec 6380 17 6402
spec 6353 51 6403
mp 1076 6404 1898
mp 248 6405 1898
intro 6406
mp 1076 1898 1898
intro 6408
intro 6409
mp 1078 1898 6410
intro 6411
dne 6412
mp 1076 6407 6413
intro 6414
mp 338 1898 1898
intro 6416
intro 6417
mp 1078 1898 6418
intro 6419
dne 6420
mp 338 6415 6421
intro 6422
mp 1079 1898 1898
intro 6424
intro 6425
mp 1081 1898 6426
intro 6427
dne 6428
mp 1079 6423 6429
intro 6430
mp 1081 1898 6283
intro 6432
dne 6433
mp 248 6431 6434
intro 6435
mp 1082 1898 1898
intro 6437
intro 6438
mp 1084 1898 6439
intro 6440
dne 6441
mp 1082 6436 6442
intro 6443
mp 1084 1898 6299
intro 6445
dne 6446
mp 231 6444 6447
intro 6448
mp 1085 6449 1898
mp 6324 1898 6450
intro 6451
gen 6452
mp 1087 1898 6453
intro 6454
dne 6455
mp 6323 1898 6456
intro 6457
gen 6458
mp 1090 1898 6459
intro 6460
dne 6461
intro 6462
gen 6463
mp 1094 6322 6464
intro 6465
= 5 0
* 51 17
s 6468
= 677 6469
imp 6470 89
all 6471
imp 6472 89
* 1 6469
+ 6474 127
= 112 6475
imp 6476 89
all 6477
imp 6478 89
imp 6479 89
imp 6473 6480
imp 6481 89
= 7 6469
imp 6483 89
all 6484
imp 6485 89
+ 6474 5
= 112 6487
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
imp 6486 6492
imp 6493 89
imp 6494 5200
imp 6482 6495
= 169 5527
imp 6497 89
all 6498
imp 6499 89
+ 5532 17
= 127 6501
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
imp 6500 6506
imp 6507 89
= 7 5527
imp 6509 89
all 6510
imp 6511 89
+ 5532 5
= 127 6513
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
imp 6512 6518
imp 6519 89
imp 6520 104
imp 6508 6521
all 6522
spec 743 0 6401
spec 6523 17 6524
spec 6496 0 6525
mp 1047 6526 1898
mp 231 6527 1898
intro 6528
mp 1047 1898 1898
intro 6530
intro 6531
mp 1049 1898 6532
intro 6533
dne 6534
mp 1047 6529 6535
intro 6536
mp 310 1898 1898
intro 6538
intro 6539
mp 1049 1898 6540
intro 6541
dne 6542
mp 310 6537 6543
intro 6544
mp 1050 1898 1898
intro 6546
intro 6547
mp 1052 1898 6548
intro 6549
dne 6550
mp 1050 6545 6551
intro 6552
mp 1052 1898 6283
intro 6554
dne 6555
mp 248 6553 6556
intro 6557
mp 1053 1898 1898
intro 6559
intro 6560
mp 1055 1898 6561
intro 6562
dne 6563
mp 1053 6558 6564
intro 6565
mp 1055 1898 6299
intro 6567
dne 6568
mp 231 6566 6569
intro 6570
mp 1056 6571 1898
mp 4145 1898 6572
intro 6573
gen 6574
mp 1058 1898 6575
intro 6576
dne 6577
mp 6467 1898 6578
intro 6579
gen 6580
mp 1061 1898 6581
intro 6582
dne 6583
intro 6584
gen 6585
mp 1064 6466 6586
intro 6587
imp 1034 1007
all 6589
imp 1062 89
all 6591
imp 6592 89
ind 1034
spec 6591 0 1898
mp 325 6595 1898
intro 6596
mp 6593 6594 6597
spec 1007 1 1898
intro 6599
gen 6600
mp 6590 6598 6601
mp 1035 6588 6602
intro 6603
imp 1134 89
all 6605
imp 6606 89
imp 1007 6607
all 6608
imp 1091 89
all 6610
imp 6611 89
ind 1007
spec 6610 51 1898
mp 353 6614 1898
intro 6615
mp 6612 6613 6616
imp 2651 89
all 6618
imp 6619 89
imp 4485 89
imp 1325 6621
spec 1003 5 1898
spec 6622 1 6623
mp 912 6624 1898
imp 1464 89
all 6626
imp 6627 89
spec 6626 13 1898
mp 995 1898 1898
intro 6630
intro 6631
mp 997 1898 6632
intro 6633
dne 6634
mp 995 6629 6635
intro 6636
mp 6628 1898 6637
intro 6638
gen 6639
mp 1000 6625 6640
intro 6641
dne 6642
mp 6620 1898 6643
intro 6644
gen 6645
mp 1006 1898 6646
intro 6647
dne 6648
intro 6649
gen 6650
mp 6609 6617 6651
mp 1008 6604 6652
intro 6653
= 4524 1436
imp 6655 89
all 6656
imp 6657 89
+ 1441 4018
= 17 6659
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
imp 6658 6664
imp 6665 89
imp 6666 89
imp 1433 6667
imp 6668 89
imp 6669 89
imp 248 6670
imp 6671 89
imp 6672 89
imp 231 6673
imp 6674 89
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
imp 1562 6682
imp 6683 89
imp 6684 89
all 6685
imp 6686 89
+ 112 627
s 6688
+ 6689 1
= 6690 2721
imp 6691 89
all 6692
imp 6693 89
+ 2726 6688
= 17 6695
imp 6696 89
all 6697
imp 6698 89
imp 6699 89
imp 6694 6700
imp 6701 89
imp 6702 89
imp 2718 6703
imp 6704 89
imp 6705 89
imp 248 6706
imp 6707 89
imp 6708 89
imp 231 6709
imp 6710 89
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
imp 1700 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
+ 112 634
s 6724
+ 6725 1
= 6726 4287
imp 6727 89
all 6728
imp 6729 89
+ 4292 6724
= 17 6731
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
imp 6730 6736
imp 6737 89
imp 6738 89
imp 4284 6739
imp 6740 89
imp 6741 89
imp 248 6742
imp 6743 89
imp 6744 89
imp 231 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
imp 1805 6754
imp 6755 89
imp 6756 89
all 6757
imp 6758 89
spec 6757 1 1898
= 127 224
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
imp 222 6765
imp 6766 89
= 127 241
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
imp 239 6772
imp 6773 89
= 634 264
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
imp 261 6779
imp 6780 89
= 634 279
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
imp 277 6786
imp 6787 89
= 634 297
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
imp 295 6793
imp 6794 89
imp 6788 6795
imp 6781 6796
imp 1138 6797
all 6798
all 6799
all 6800
= 169 1145
imp 6802 89
all 6803
imp 6804 89
+ 1150 17
= 127 6806
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
imp 6805 6811
imp 6812 89
imp 6813 89
imp 6801 6814
imp 6815 89
imp 6816 89
imp 6774 6817
imp 6818 89
imp 6819 89
imp 6767 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
spec 1698 17 1898
= 216 6469
imp 6827 89
all 6828
imp 6829 89
+ 6474 0
= 112 6831
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
imp 6830 6836
imp 6837 89
= 233 6326
imp 6839 89
all 6840
imp 6841 89
+ 6331 51
= 112 6843
imp 6844 89
all 6845
imp 6846 89
imp 6847 89
imp 6842 6848
imp 6849 89
= 169 514
imp 6851 89
all 6852
imp 6853 89
* 1 514
+ 6855 17
= 627 6856
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
imp 6854 6861
imp 6862 89
* 250 262
s 6864
= 7 6865
imp 6866 89
all 6867
imp 6868 89
* 1 6865
+ 6870 5
= 627 6871
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
imp 6869 6876
imp 6877 89
* 289 262
s 6879
= 288 6880
imp 6881 89
all 6882
imp 6883 89
* 1 6880
+ 6885 18
= 627 6886
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
imp 6884 6891
imp 6892 89
imp 6878 6893
imp 6863 6894
imp 916 6895
all 6896
all 6897
all 6898
imp 6899 5350
imp 6900 89
imp 6901 89
imp 6850 6902
imp 6903 89
imp 6904 89
imp 6838 6905
imp 6906 89
spec 6823 5 1898
mp 6838 1898 1898
mp 6850 1898 1898
= 5634 1174
imp 6911 89
all 6912
imp 6913 89
* 676 627
s 6915
= 780 6916
imp 6917 89
all 6918
imp 6919 89
* 1 6916
+ 6921 112
= 634 6922
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
imp 6920 6927
imp 6928 89
* 882 627
s 6930
= 7 6931
imp 6932 89
all 6933
imp 6934 89
* 1 6931
+ 6936 5
= 634 6937
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
imp 6935 6942
imp 6943 89
* 1104 627
s 6945
= 5669 6946
imp 6947 89
all 6948
imp 6949 89
* 1 6946
+ 6951 135
= 634 6952
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
imp 6950 6957
imp 6958 89
imp 6944 6959
imp 6929 6960
imp 6914 6961
= 5688 1707
imp 6963 89
all 6964
imp 6965 89
* 678 634
s 6967
= 169 6968
imp 6969 89
all 6970
imp 6971 89
* 1 6968
+ 6973 17
= 805 6974
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
imp 6972 6979
imp 6980 89
* 964 634
s 6982
= 7 6983
imp 6984 89
all 6985
imp 6986 89
* 1 6983
+ 6988 5
= 805 6989
imp 6990 89
all 6991
imp 6992 89
imp 6993 89
imp 6987 6994
imp 6995 89
* 965 634
s 6997
= 288 6998
imp 6999 89
all 7000
imp 7001 89
* 1 6998
+ 7003 18
= 805 7004
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
imp 7002 7009
imp 7010 89
imp 6996 7011
imp 6981 7012
imp 6966 7013
all 7014
* 249 805
s 7016
= 169 7017
imp 7018 89
all 7019
imp 7020 89
* 1 7017
+ 7022 17
= 838 7023
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
imp 7021 7028
imp 7029 89
* 250 805
s 7031
= 7 7032
imp 7033 89
all 7034
imp 7035 89
* 1 7032
+ 7037 5
= 838 7038
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
imp 7036 7043
imp 7044 89
* 289 805
s 7046
= 288 7047
imp 7048 89
all 7049
imp 7050 89
* 1 7047
+ 7052 18
= 838 7053
imp 7054 89
all 7055
imp 7056 89
imp 7057 89
imp 7051 7058
imp 7059 89
imp 7045 7060
imp 7030 7061
imp 1816 7062
all 7063
all 7064
spec 7065 17 1898
spec 7015 5 7066
spec 6962 1 7067
+ 805 1
= 7069 951
imp 7070 89
all 7071
imp 7072 89
= 5634 838
imp 7074 89
all 7075
imp 7076 89
= 5800 5
imp 7078 89
all 7079
imp 7080 89
imp 7081 5817
imp 7077 7082
spec 5830 634 5832
spec 7083 873 7084
mp 916 7085 1898
spec 102 634 1898
mp 7073 7086 7087
mp 1264 7068 7088
mp 6863 7089 1898
mp 6878 7090 1898
intro 7091
intro 7092
intro 7093
gen 7094
gen 7095
gen 7096
mp 6899 1898 7097
mp 5349 7098 1898
intro 7099
mp 6901 6910 7100
intro 7101
mp 6904 6909 7102
intro 7103
mp 6907 6908 7104
intro 7105
mp 6825 6826 7106
intro 7107
mp 1700 1898 7108
= 169 1425
imp 7110 89
all 7111
imp 7112 89
imp 643 395
imp 7113 7114
all 7115
all 7116
imp 7117 89
imp 6702 7118
imp 7119 89
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
all 7124
= 169 2710
imp 7126 89
all 7127
imp 7128 89
imp 7129 815
all 7130
all 7131
imp 7132 89
imp 4327 7133
imp 7134 89
imp 7135 89
all 7136
imp 7137 89
imp 7138 89
all 7139
imp 7140 89
imp 847 395
imp 798 7142
all 7143
all 7144
imp 7145 89
imp 794 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
all 7154
= 1662 807
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
imp 804 7160
imp 7161 89
imp 7162 395
imp 798 7163
all 7164
all 7165
imp 7166 89
imp 794 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
imp 7172 89
all 7173
imp 7174 89
all 7175
all 7176
spec 830 17 1898
spec 7177 5 7178
spec 7155 882 7179
spec 7141 2486 7180
+ 127 634
s 7182
+ 7183 1
= 7184 4287
imp 7185 89
all 7186
imp 7187 89
+ 4292 7182
= 17 7189
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
imp 7188 7194
imp 7195 89
imp 7196 89
imp 4284 7197
imp 7198 89
imp 7199 89
imp 248 7200
imp 7201 89
imp 7202 89
imp 231 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
all 7209
imp 7210 89
imp 5746 306
all 7212
all 7213
all 7214
+ 262 805
s 7216
+ 7217 1
s 1425
* 7219 5
s 7220
= 7218 7221
imp 7222 89
all 7223
imp 7224 89
* 1 7221
+ 7226 7216
= 17 7227
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
imp 7225 7232
imp 7233 89
imp 7234 89
imp 7215 7235
imp 7236 89
imp 7237 89
imp 248 7238
imp 7239 89
imp 7240 89
imp 231 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
imp 7246 89
all 7247
imp 7248 89
= 112 224
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
imp 222 7254
imp 7255 89
= 112 241
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
imp 239 7261
imp 7262 89
= 627 279
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
imp 277 7268
imp 7269 89
= 627 297
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
imp 295 7275
imp 7276 89
imp 7270 7277
imp 6387 7278
imp 4280 7279
all 7280
all 7281
all 7282
= 112 7189
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
imp 7188 7288
imp 7289 89
imp 7290 89
imp 7283 7291
imp 7292 89
imp 7293 89
imp 7263 7294
imp 7295 89
imp 7296 89
imp 7256 7297
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
spec 7247 5 1898
spec 7300 1 1898
* 51 127
s 7305
= 216 7306
imp 7307 89
all 7308
imp 7309 89
* 1 7306
+ 7311 0
= 262 7312
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
imp 7310 7317
imp 7318 89
= 216 1095
imp 7320 89
all 7321
imp 7322 89
= 216 952
imp 7324 89
all 7325
imp 7326 89
* 51 262
s 7328
= 7 7329
imp 7330 89
all 7331
imp 7332 89
* 1 7329
+ 7334 5
= 627 7335
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
imp 7333 7340
imp 7341 89
imp 7342 6494
imp 7327 7343
spec 7116 0 1898
spec 7344 0 7345
spec 329 1143 1898
mp 7323 7346 7347
mp 7319 7348 1898
mp 231 1898 7349
* 232 127
s 7351
= 233 7352
imp 7353 89
all 7354
imp 7355 89
* 1 7352
+ 7357 51
= 262 7358
imp 7359 89
all 7360
imp 7361 89
imp 7362 89
imp 7356 7363
imp 7364 89
= 233 1095
imp 7366 89
all 7367
imp 7368 89
= 233 952
imp 7370 89
all 7371
imp 7372 89
* 232 262
s 7374
= 7 7375
imp 7376 89
all 7377
imp 7378 89
* 1 7375
+ 7380 5
= 627 7381
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
imp 7379 7386
imp 7387 89
imp 7388 6351
imp 7373 7389
spec 7116 51 1898
spec 7390 51 7391
= 216 873
imp 7393 89
all 7394
imp 7395 89
imp 414 2526
spec 175 51 1898
spec 7397 1143 7398
spec 329 627 1898
mp 7396 7399 7400
mp 7369 7392 7401
mp 7365 7402 1898
mp 248 1898 7403
= 17 838
imp 7405 89
* 289 634
s 7407
= 288 7408
imp 7409 89
all 7410
imp 7411 89
* 1 7408
+ 7413 18
= 805 7414
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
imp 7412 7419
imp 7420 89
+ 289 1
= 7422 2710
imp 7423 89
all 7424
imp 7425 89
+ 1104 1
= 7427 4276
imp 7428 89
all 7429
imp 7430 89
* 1104 805
s 7432
= 7 7433
imp 7434 89
all 7435
imp 7436 89
* 1 7433
+ 7438 5
= 838 7439
imp 7440 89
all 7441
imp 7442 89
imp 7443 89
imp 7437 7444
imp 7445 89
* 1104 262
s 7447
= 7 7448
imp 7449 89
all 7450
imp 7451 89
* 1 7448
+ 7453 5
= 627 7454
imp 7455 89
all 7456
imp 7457 89
imp 7458 89
imp 7452 7459
imp 7460 89
imp 7446 7461
imp 7431 7462
= 169 5742
imp 7464 89
all 7465
imp 7466 89
* 168 838
s 7468
= 7 7469
imp 7470 89
all 7471
imp 7472 89
* 1 7469
+ 7474 5
= 1662 7475
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
imp 7473 7480
imp 7481 89
imp 7482 643
imp 7467 7483
all 7484
spec 7485 5831 1898
spec 7463 8 7486
= 7427 6
imp 7488 89
all 7489
imp 7490 89
imp 5817 7491
spec 175 5831 1898
spec 7492 1174 7493
mp 1711 7494 1898
mp 7426 7487 7495
* 250 634
s 7497
= 7 7498
imp 7499 89
all 7500
imp 7501 89
* 1 7498
+ 7503 5
= 805 7504
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
imp 7502 7509
imp 7510 89
* 249 634
s 7512
= 169 7513
imp 7514 89
all 7515
imp 7516 89
* 1 7513
+ 7518 17
= 805 7519
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
imp 7517 7524
imp 7525 89
= 5634 1812
imp 7527 89
all 7528
imp 7529 89
* 676 805
s 7531
= 780 7532
imp 7533 89
all 7534
imp 7535 89
* 1 7532
+ 7537 112
= 838 7538
imp 7539 89
all 7540
imp 7541 89
imp 7542 89
imp 7536 7543
imp 7544 89
* 882 805
s 7546
= 7 7547
imp 7548 89
all 7549
imp 7550 89
* 1 7547
+ 7552 5
= 838 7553
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
imp 7551 7558
imp 7559 89
= 5669 7433
imp 7561 89
all 7562
imp 7563 89
+ 7438 135
= 838 7565
imp 7566 89
all 7567
imp 7568 89
imp 7569 89
imp 7564 7570
imp 7571 89
imp 7560 7572
imp 7545 7573
imp 7530 7574
= 5688 3291
imp 7576 89
all 7577
imp 7578 89
* 678 838
s 7580
= 169 7581
imp 7582 89
all 7583
imp 7584 89
* 1 7581
+ 7586 17
= 1662 7587
imp 7588 89
all 7589
imp 7590 89
imp 7591 89
imp 7585 7592
imp 7593 89
* 964 838
s 7595
= 7 7596
imp 7597 89
all 7598
imp 7599 89
* 1 7596
+ 7601 5
= 1662 7602
imp 7603 89
all 7604
imp 7605 89
imp 7606 89
imp 7600 7607
imp 7608 89
* 965 838
s 7610
= 288 7611
imp 7612 89
all 7613
imp 7614 89
* 1 7611
+ 7616 18
= 1662 7617
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
imp 7615 7622
imp 7623 89
imp 7609 7624
imp 7594 7625
imp 7579 7626
all 7627
* 249 1662
s 7629
= 169 7630
imp 7631 89
all 7632
imp 7633 89
* 1 7630
+ 7635 17
= 1767 7636
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
imp 7634 7641
imp 7642 89
* 250 1662
s 7644
= 7 7645
imp 7646 89
all 7647
imp 7648 89
* 1 7645
+ 7650 5
= 1767 7651
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
imp 7649 7656
imp 7657 89
* 289 1662
s 7659
= 288 7660
imp 7661 89
all 7662
imp 7663 89
* 1 7660
+ 7665 18
= 1767 7666
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
imp 7664 7671
imp 7672 89
imp 7658 7673
imp 7643 7674
imp 4845 7675
all 7676
all 7677
spec 7678 17 1898
spec 7628 5 7679
spec 7575 1 7680
mp 1711 7681 1898
= 780 2710
imp 7683 89
all 7684
imp 7685 89
all 7485
s 4841
= 169 7688
imp 7689 89
all 7690
imp 7691 89
* 168 1662
s 7693
= 7 7694
imp 7695 89
all 7696
imp 7697 89
* 1 7694
+ 7699 5
= 1767 7700
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
imp 7698 7705
imp 7706 89
imp 7707 814
imp 7692 7708
all 7709
all 7710
= 677 4276
imp 7712 89
all 7713
imp 7714 89
* 676 262
s 7716
= 7 7717
imp 7718 89
all 7719
imp 7720 89
* 1 7717
+ 7722 5
= 627 7723
imp 7724 89
all 7725
imp 7726 89
imp 7727 89
imp 7721 7728
imp 7729 89
= 7 7532
imp 7731 89
all 7732
imp 7733 89
+ 7537 5
= 838 7735
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
imp 7734 7740
imp 7741 89
imp 7730 7742
imp 7715 7743
imp 7711 7744
s 5060
= 169 7746
imp 7747 89
all 7748
imp 7749 89
* 168 1767
s 7751
= 7 7752
imp 7753 89
all 7754
imp 7755 89
* 1 7752
+ 7757 5
= 3290 7758
imp 7759 89
all 7760
imp 7761 89
imp 7762 89
imp 7756 7763
imp 7764 89
imp 7765 847
imp 7750 7766
all 7767
all 7768
imp 643 7482
imp 7467 7770
imp 7769 7771
all 7772
* 168 3290
s 7774
= 7 7775
imp 7776 89
all 7777
imp 7778 89
* 1 7775
+ 7780 5
= 3501 7781
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
imp 7779 7786
imp 7787 89
imp 7788 7482
imp 626 7789
all 7790
all 7791
imp 814 7707
imp 855 7793
imp 7792 7794
all 7795
all 7796
* 168 3501
s 7798
= 7 7799
imp 7800 89
all 7801
imp 7802 89
* 1 7799
+ 7804 5
= 4990 7805
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
imp 7803 7810
imp 7811 89
= 1767 636
imp 7813 89
all 7814
imp 7815 89
imp 7816 89
imp 633 7817
imp 7818 89
imp 7812 7819
imp 626 7820
all 7821
all 7822
= 838 758
imp 7824 89
all 7825
imp 7826 89
imp 7827 89
imp 756 7828
imp 7829 89
imp 7830 7765
imp 855 7831
imp 7823 7832
all 7833
all 7834
all 7835
* 168 4990
s 7837
= 7 7838
imp 7839 89
all 7840
imp 7841 89
v n15
* 1 7838
+ 7844 5
= 7843 7845
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
imp 7842 7850
imp 7851 89
imp 7852 643
imp 626 7853
all 7854
all 7855
imp 862 7788
imp 855 7857
imp 7856 7858
all 7859
all 7860
all 7861
all 7862
v n16
= 7864 840
imp 7865 89
all 7866
imp 7867 89
imp 7868 89
imp 837 7869
imp 7870 89
imp 7871 643
imp 626 7872
all 7873
all 7874
= 4990 636
imp 7876 89
all 7877
imp 7878 89
imp 7879 89
imp 633 7880
imp 7881 89
imp 862 7882
imp 855 7883
imp 7875 7884
all 7885
all 7886
all 7887
all 7888
all 7889
spec 871 634 1898
spec 7890 627 7891
spec 7863 127 7892
spec 7836 112 7893
spec 7797 1425 7894
spec 7773 17 7895
spec 7745 5 7896
mp 7687 7897 1898
= 780 250
imp 7899 89
all 7900
imp 7901 89
= 677 882
imp 7903 89
all 7904
imp 7905 89
imp 5817 2043
imp 7906 7907
= 1370 17
imp 7909 89
all 7910
imp 7911 89
imp 108 1572
imp 7912 7913
all 7914
spec 125 168 1898
spec 7915 5831 7916
spec 7908 1425 7917
spec 102 168 1898
mp 7902 7918 7919
mp 2714 7920 1898
mp 7686 7898 7921
mp 271 7922 1898
mp 7526 7682 7923
= 5634 4276
imp 7925 89
all 7926
imp 7927 89
* 882 262
s 7929
= 7 7930
imp 7931 89
all 7932
imp 7933 89
* 1 7930
+ 7935 5
= 627 7936
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
imp 7934 7941
imp 7942 89
imp 7943 7560
imp 7928 7944
imp 7711 7945
spec 7773 168 7895
spec 7946 1 7947
mp 7687 7948 1898
mp 2714 7949 1898
mp 286 7950 1898
mp 7511 7924 7951
mp 7421 7496 7952
intro 7953
= 780 1662
imp 7955 89
all 7956
imp 7957 89
= 5634 6
imp 7959 89
all 7960
imp 7961 89
imp 2043 7962
spec 175 168 1898
spec 7963 838 7964
= 113 1662
imp 7966 89
all 7967
imp 7968 89
imp 5200 89
imp 7970 2043
imp 750 7971
spec 210 17 1898
spec 7972 838 7973
= 780 1707
imp 7975 89
all 7976
imp 7977 89
= 677 6
imp 7979 89
all 7980
imp 7981 89
imp 7982 750
spec 437 17 1898
spec 7983 838 7984
imp 7962 2043
spec 437 168 1898
spec 7986 1174 7987
mp 2714 7988 1898
mp 7978 7985 7989
mp 7969 7974 7990
mp 7406 7991 1898
mp 7958 7965 7992
mp 1711 7954 7993
mp 304 1898 7994
intro 7995
s 4898
+ 7997 1
s 2827
* 7999 262
s 8000
= 7998 8001
imp 8002 89
all 8003
imp 8004 89
* 1 8001
+ 8006 4898
= 627 8007
imp 8008 89
all 8009
imp 8010 89
imp 8011 89
imp 8005 8012
imp 8013 89
subst 2543 17 838 1898 2835
+ 5 17
s 8016
+ 8017 1
s 4276
* 8019 262
s 8020
= 8018 8021
imp 8022 89
all 8023
imp 8024 89
* 1 8021
+ 8026 8016
= 627 8027
imp 8028 89
all 8029
imp 8030 89
imp 8031 89
imp 8025 8032
imp 8033 89
* 1707 127
s 8035
= 169 8036
imp 8037 89
all 8038
imp 8039 89
* 1 8036
+ 8041 17
= 262 8042
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
imp 8040 8047
imp 8048 89
= 1746 8036
imp 8050 89
all 8051
imp 8052 89
+ 8041 627
= 262 8054
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
imp 8053 8059
imp 8060 89
* 1812 262
s 8062
= 1851 8063
imp 8064 89
all 8065
imp 8066 89
* 1 8063
+ 8068 634
= 627 8069
imp 8070 89
all 8071
imp 8072 89
imp 8073 89
imp 8067 8074
imp 8075 89
= 7 8063
imp 8077 89
all 8078
imp 8079 89
+ 8068 5
= 627 8081
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
imp 8080 8086
imp 8087 89
imp 8088 4897
imp 8076 8089
* 3291 627
s 8091
= 169 8092
imp 8093 89
all 8094
imp 8095 89
* 1 8092
+ 8097 17
= 634 8098
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
imp 8096 8103
imp 8104 89
= 7 8092
imp 8106 89
all 8107
imp 8108 89
+ 8097 5
= 634 8110
imp 8111 89
all 8112
imp 8113 89
imp 8114 89
imp 8109 8115
imp 8116 89
imp 8117 104
imp 8105 8118
all 8119
= 7 7513
imp 8121 89
all 8122
imp 8123 89
+ 7518 5
= 805 8125
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
imp 8124 8130
imp 8131 89
imp 8132 104
imp 7526 8133
all 8134
all 8135
= 838 264
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
imp 261 8141
imp 8142 89
= 838 732
imp 8144 89
all 8145
imp 8146 89
imp 8147 89
imp 731 8148
imp 8149 89
imp 8150 104
imp 8143 8151
all 8152
all 8153
all 8154
spec 745 127 1898
spec 8155 112 8156
spec 8136 838 8157
spec 8120 262 8158
spec 8090 5 8159
* 1707 634
s 8161
= 1746 8162
imp 8163 89
all 8164
imp 8165 89
* 1 8162
+ 8167 627
= 805 8168
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
imp 8166 8173
imp 8174 89
= 5849 2710
imp 8176 89
all 8177
imp 8178 89
= 5883 4276
imp 8180 89
all 8181
imp 8182 89
* 1812 805
s 8184
= 7 8185
imp 8186 89
all 8187
imp 8188 89
* 1 8185
+ 8190 5
= 838 8191
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
imp 8189 8196
imp 8197 89
imp 8198 8088
imp 8183 8199
spec 7485 838 1898
spec 8200 262 8201
= 5883 1812
imp 8203 89
all 8204
imp 8205 89
imp 5891 5891
imp 8206 8207
+ 3291 1
= 8209 17
imp 8210 89
all 8211
imp 8212 89
= 8209 5
imp 8214 89
all 8215
imp 8216 89
imp 108 8217
imp 8213 8218
all 8219
spec 125 1174 1898
spec 8220 1174 8221
spec 8208 1425 8222
spec 92 1174 1898
mp 5880 8223 8224
spec 102 1174 1898
mp 8179 8225 8226
mp 8179 8202 8227
mp 8175 8228 1898
mp 8061 8160 8229
* 6 262
s 8231
= 780 8232
imp 8233 89
all 8234
imp 8235 89
* 1 8232
+ 8237 112
= 627 8238
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
imp 8236 8243
imp 8244 89
subst 8245 17 838 1898 1898
mp 8049 8230 8246
+ 634 5
s 8248
+ 8249 1
= 8250 8021
imp 8251 89
all 8252
imp 8253 89
+ 8026 8248
= 627 8255
imp 8256 89
all 8257
imp 8258 89
imp 8259 89
imp 8254 8260
imp 8261 89
* 2710 127
s 8263
= 7 8264
imp 8265 89
all 8266
imp 8267 89
* 1 8264
+ 8269 5
= 262 8270
imp 8271 89
all 8272
imp 8273 89
imp 8274 89
imp 8268 8275
imp 8276 89
= 5836 8264
imp 8278 89
all 8279
imp 8280 89
+ 8269 838
= 262 8282
imp 8283 89
all 8284
imp 8285 89
imp 8286 89
imp 8281 8287
imp 8288 89
* 4276 262
s 8290
= 5849 8291
imp 8292 89
all 8293
imp 8294 89
* 1 8291
+ 8296 1662
= 627 8297
imp 8298 89
all 8299
imp 8300 89
imp 8301 89
imp 8295 8302
imp 8303 89
= 7 8291
imp 8305 89
all 8306
imp 8307 89
+ 8296 5
= 627 8309
imp 8310 89
all 8311
imp 8312 89
imp 8313 89
imp 8308 8314
imp 8315 89
= 838 1
imp 8316 8317
imp 8304 8318
* 5742 627
s 8320
= 169 8321
imp 8322 89
all 8323
imp 8324 89
* 1 8321
+ 8326 17
= 634 8327
imp 8328 89
all 8329
imp 8330 89
imp 8331 89
imp 8325 8332
imp 8333 89
= 7 8321
imp 8335 89
all 8336
imp 8337 89
+ 8326 5
= 634 8339
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
imp 8338 8344
imp 8345 89
imp 8346 104
imp 8334 8347
all 8348
spec 8136 1174 8157
spec 8349 805 8350
spec 8319 1 8351
* 2710 634
s 8353
= 5836 8354
imp 8355 89
all 8356
imp 8357 89
* 1 8354
+ 8359 838
= 805 8360
imp 8361 89
all 8362
imp 8363 89
imp 8364 89
imp 8358 8365
imp 8366 89
+ 2710 1
= 8368 2710
imp 8369 89
all 8370
imp 8371 89
+ 4276 1
= 8373 4276
imp 8374 89
all 8375
imp 8376 89
* 4276 805
s 8378
= 7 8379
imp 8380 89
all 8381
imp 8382 89
* 1 8379
+ 8384 5
= 838 8385
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
imp 8383 8390
imp 8391 89
imp 8392 8316
imp 8377 8393
spec 7485 1174 1898
spec 8394 805 8395
spec 92 1425 1898
mp 8372 8396 8397
mp 8367 8398 1898
mp 8289 8352 8399
* 2827 262
s 8401
= 169 8402
imp 8403 89
all 8404
imp 8405 89
* 1 8402
+ 8407 17
= 627 8408
imp 8409 89
all 8410
imp 8411 89
imp 8412 89
imp 8406 8413
imp 8414 89
subst 8415 17 838 1898 1898
mp 8277 8400 8416
subst 8262 805 1 8417 1898
subst 8034 262 5 8247 8418
subst 8014 838 17 8015 8419
mp 304 1898 8420
intro 8421
mp 7406 7996 8422
intro 8423
dne 8424
intro 8425
intro 8426
intro 8427
gen 8428
gen 8429
gen 8430
mp 2718 1898 8431
mp 6702 8432 1898
intro 8433
mp 6705 7404 8434
intro 8435
mp 6708 7350 8436
intro 8437
mp 6711 7304 8438
intro 8439
mp 7302 7303 8440
intro 8441
intro 8442
mp 7117 1898 1898
intro 8444
intro 8445
mp 7119 1898 8446
intro 8447
dne 8448
mp 7117 8443 8449
intro 8450
mp 6702 1898 1898
intro 8452
intro 8453
mp 7119 1898 8454
intro 8455
dne 8456
mp 6702 8451 8457
intro 8458
mp 7120 8459 1898
mp 7249 1898 8460
intro 8461
gen 8462
mp 7122 1898 8463
intro 8464
dne 8465
mp 7211 1898 8466
intro 8467
gen 8468
mp 7125 7181 8469
intro 8470
dne 8471
mp 6717 7109 8472
intro 8473
mp 6720 6760 8474
intro 8475
mp 6759 1898 8476
intro 8477
gen 8478
mp 5351 5365 8479
intro 8480
dne 8481
intro 8482
mp 897 1898 1898
intro 8484
intro 8485
mp 899 1898 8486
intro 8487
dne 8488
mp 897 8483 8489
intro 8490
mp 881 1898 1898
intro 8492
intro 8493
mp 899 1898 8494
intro 8495
dne 8496
mp 881 8491 8497
intro 8498
mp 900 1898 1898
intro 8500
intro 8501
mp 902 1898 8502
intro 8503
dne 8504
mp 900 8499 8505
intro 8506
mp 902 1898 6283
intro 8508
dne 8509
mp 248 8507 8510
intro 8511
mp 903 1898 1898
intro 8513
intro 8514
mp 905 1898 8515
intro 8516
dne 8517
mp 903 8512 8518
intro 8519
mp 905 1898 6299
intro 8521
dne 8522
mp 231 8520 8523
intro 8524
mp 906 8525 1898
mp 6723 1898 8526
intro 8527
gen 8528
mp 908 1898 8529
intro 8530
dne 8531
mp 6687 1898 8532
intro 8533
gen 8534
mp 911 1898 8535
intro 8536
dne 8537
intro 8538
gen 8539
gen 8540
mp 1004 6654 8541
intro 8542
imp 8132 89
all 8544
imp 847 89
all 8546
imp 8547 89
= 1662 388
imp 8549 89
all 8550
imp 8551 89
imp 8552 89
imp 377 8553
imp 8554 89
imp 8555 89
all 8556
imp 8557 89
all 8558
spec 405 627 1898
spec 8559 262 8560
spec 8548 5 8561
= 7 514
imp 8563 89
all 8564
imp 8565 89
+ 6855 5
= 627 8567
imp 8568 89
all 8569
imp 8570 89
imp 8571 89
imp 8566 8572
imp 8573 89
= 169 6916
imp 8575 89
all 8576
imp 8577 89
+ 6921 17
= 634 8579
imp 8580 89
all 8581
imp 8582 89
imp 8583 89
imp 8578 8584
imp 8585 89
= 7 6916
imp 8587 89
all 8588
imp 8589 89
+ 6921 5
= 634 8591
imp 8592 89
all 8593
imp 8594 89
imp 8595 89
imp 8590 8596
imp 8597 89
imp 8598 104
imp 8586 8599
= 7 6968
imp 8601 89
all 8602
imp 8603 89
+ 6973 5
= 805 8605
imp 8606 89
all 8607
imp 8608 89
imp 8609 89
imp 8604 8610
imp 8611 89
imp 8612 104
imp 6981 8613
all 8614
= 7 7017
imp 8616 89
all 8617
imp 8618 89
+ 7022 5
= 838 8620
imp 8621 89
all 8622
imp 8623 89
imp 8624 89
imp 8619 8625
imp 8626 89
imp 8627 104
imp 7030 8628
all 8629
all 8630
= 1662 264
imp 8632 89
all 8633
imp 8634 89
imp 8635 89
imp 261 8636
imp 8637 89
= 1662 732
imp 8639 89
all 8640
imp 8641 89
imp 8642 89
imp 731 8643
imp 8644 89
imp 8645 104
imp 8638 8646
all 8647
all 8648
all 8649
spec 745 262 1898
spec 8650 127 8651
spec 8631 17 8652
spec 8615 1 8653
spec 8600 5 8654
= 780 127
imp 8656 89
all 8657
imp 8658 89
= 677 262
imp 8660 89
all 8661
imp 8662 89
imp 7742 8598
imp 8663 8664
imp 7482 814
imp 798 8666
all 8667
spec 8668 17 1898
spec 8665 1 8669
mp 8659 8670 1898
mp 8132 8671 1898
mp 8574 8655 8672
mp 6863 8673 1898
subst 7742 1 5 8674 1898
mp 7526 1898 8675
intro 8676
gen 8677
mp 8545 8562 8678
intro 8679
dne 8680
intro 8681
intro 8682
intro 8683
gen 8684
gen 8685
gen 8686
gen 8687
gen 8688
gen 8689
gen 8690
mp 872 8543 8691
intro 8692
imp 494 453
imp 414 8694
all 8695
+ 262 17
+ 8697 1
= 8698 5
imp 8699 89
all 8700
imp 8701 89
imp 8702 89
imp 8696 8703
imp 8704 89
imp 8705 89
imp 414 8706
imp 8707 89
imp 8708 89
all 8709
+ 4377 1
= 8711 5
imp 8712 89
all 8713
imp 8714 89
imp 8715 89
imp 456 8716
imp 8717 89
imp 8718 89
imp 414 8719
imp 8720 89
imp 8721 89
all 8722
imp 8723 89
spec 466 113 1898
spec 8724 5 8725
= 169 634
imp 8727 89
all 8728
imp 8729 89
imp 8730 7142
all 8731
all 8732
imp 8733 89
imp 1241 8734
imp 8735 89
imp 8736 89
all 8737
imp 8738 89
imp 8739 89
all 8740
imp 8741 89
imp 814 765
imp 798 8743
all 8744
all 8745
imp 8746 89
all 8747
imp 1566 453
imp 414 8749
all 8750
imp 847 765
imp 8730 8752
all 8753
all 8754
imp 8755 89
all 8756
imp 8757 89
imp 3762 8758
imp 8751 8759
imp 414 8760
+ 634 1
= 8762 5
imp 8763 89
all 8764
imp 8765 89
imp 7482 765
imp 626 8767
all 8768
all 8769
imp 8770 89
all 8771
imp 8772 89
imp 8766 8773
imp 456 8774
imp 414 8775
all 8776
= 7069 5
imp 8778 89
all 8779
imp 8780 89
imp 7819 765
imp 626 8782
all 8783
all 8784
imp 8785 89
all 8786
imp 8787 89
imp 8781 8788
imp 456 8789
imp 414 8790
all 8791
all 8792
spec 778 127 1898
spec 8793 112 8794
spec 8777 17 8795
spec 8761 1 8796
mp 414 8797 1898
mp 8696 8798 1898
= 2203 8697
imp 8800 89
all 8801
imp 8802 89
= 3158 4377
imp 8804 89
all 8805
imp 8806 89
imp 8715 3762
imp 8807 8808
= 8762 17
imp 8810 89
all 8811
imp 8812 89
imp 108 8766
imp 8813 8814
all 8815
spec 125 127 1898
spec 8816 3089 8817
spec 8809 1 8818
= 3089 3089
spec 8801 5 1898
refl 3089
law 8822
mp 8820 8821 8823
intro 8824
mp 8803 8819 8825
mp 8702 8826 1898
mp 2211 8799 8827
= 169 805
imp 8829 89
all 8830
imp 8831 89
imp 7482 395
imp 8832 8833
all 8834
all 8835
imp 8836 89
imp 1382 8837
imp 8838 89
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
all 8843
imp 8844 89
* 678 112
s 8846
= 677 8847
imp 8848 89
all 8849
imp 8850 89
* 1 8847
+ 8852 127
= 5 8853
imp 8854 89
all 8855
imp 8856 89
imp 8857 89
imp 8851 8858
imp 8859 89
= 7 511
imp 8861 89
all 8862
imp 8863 89
* 1 511
+ 8865 5
= 127 8866
imp 8867 89
all 8868
imp 8869 89
imp 8870 89
imp 8864 8871
imp 8872 89
= 112 8866
imp 8874 89
all 8875
imp 8876 89
imp 8877 89
imp 8864 8878
imp 8879 89
imp 8873 8880
imp 8730 8881
all 8882
all 8883
imp 8884 89
imp 8860 8885
imp 8886 89
imp 8887 89
all 8888
imp 1566 546
imp 414 8890
all 8891
imp 1704 612
imp 414 8893
all 8894
* 1143 127
s 8896
= 169 8897
imp 8898 89
all 8899
imp 8900 89
* 1 8897
+ 8902 17
= 5 8903
imp 8904 89
all 8905
imp 8906 89
imp 8907 89
imp 8901 8908
imp 8909 89
= 262 636
imp 8911 89
all 8912
imp 8913 89
imp 8914 89
imp 633 8915
imp 8916 89
imp 8917 650
imp 8832 8918
all 8919
all 8920
imp 8921 89
imp 8910 8922
imp 8923 89
imp 8924 89
all 8925
imp 8926 89
imp 449 8927
imp 8895 8928
imp 608 8929
imp 449 498
imp 414 8931
all 8932
= 5 6856
imp 8934 89
all 8935
imp 8936 89
imp 8937 89
imp 6854 8938
imp 8939 89
= 627 807
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
imp 804 8945
imp 8946 89
= 112 807
imp 8948 89
all 8949
imp 8950 89
imp 8951 89
imp 804 8952
imp 8953 89
imp 8947 8954
imp 626 8955
all 8956
all 8957
imp 8958 89
imp 8940 8959
imp 8960 89
imp 8961 89
all 8962
imp 8963 89
imp 494 8964
imp 8933 8965
imp 490 8966
all 8967
spec 666 1 1898
spec 665 5 8969
spec 8968 112 8970
spec 8930 17 8971
mp 410 8972 1898
mp 8892 8973 1898
= 8711 17
imp 8975 89
all 8976
imp 8977 89
= 113 4377
imp 8979 89
all 8980
imp 8981 89
+ 634 127
= 128 8983
imp 8984 89
all 8985
imp 8986 89
+ 8983 1
= 8988 5
imp 8989 89
all 8990
imp 8991 89
imp 8992 750
imp 8987 8993
spec 2214 8697 2215
spec 8994 5 8995
= 2460 8697
spec 8980 262 1898
spec 4104 262 4105
mp 8997 8998 8999
intro 9000
mp 8982 8996 9001
mp 8978 9002 1898
mp 117 8974 9003
= 169 838
imp 9005 89
all 9006
imp 9007 89
imp 7707 395
imp 9008 9009
all 9010
all 9011
imp 9012 89
imp 4361 9013
imp 9014 89
imp 9015 89
all 9016
imp 9017 89
imp 9018 89
all 9019
imp 9020 89
spec 9019 1 1898
imp 847 8880
imp 8730 9023
all 9024
all 9025
imp 9026 89
imp 8860 9027
imp 9028 89
spec 8840 17 1898
mp 8860 1898 1898
= 780 805
imp 9032 89
all 9033
imp 9034 89
= 262 6089
imp 9036 89
all 9037
imp 9038 89
imp 9039 89
imp 6088 9040
imp 9041 89
= 127 6089
imp 9043 89
all 9044
imp 9045 89
imp 9046 89
imp 6088 9047
imp 9048 89
imp 9042 9049
imp 9035 9050
= 262 807
imp 9052 89
all 9053
imp 9054 89
imp 9055 89
imp 804 9056
imp 9057 89
imp 8947 9058
imp 9008 9059
all 9060
spec 9061 5 1898
spec 9051 1 9062
mp 8730 9063 1898
= 7 5748
imp 9065 89
all 9066
imp 9067 89
+ 5753 5
= 1662 9069
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
imp 9068 9074
imp 9075 89
imp 9076 9042
imp 9035 9077
imp 7707 8947
imp 9008 9079
all 9080
spec 9081 5 1898
spec 9078 1 9082
mp 8730 9083 1898
mp 847 9084 1898
mp 8873 9064 9085
intro 9086
intro 9087
gen 9088
gen 9089
mp 9026 9031 9090
intro 9091
mp 9029 9030 9092
intro 9093
mp 8842 9022 9094
intro 9095
intro 9096
mp 8884 1898 1898
intro 9098
intro 9099
mp 8886 1898 9100
intro 9101
dne 9102
mp 8884 9097 9103
intro 9104
intro 9031
intro 9106
mp 8886 1898 9107
intro 9108
dne 9109
mp 8860 9105 9110
intro 9111
mp 8887 9112 1898
mp 9021 1898 9113
intro 9114
gen 9115
mp 8889 9004 9116
intro 9117
dne 9118
mp 8845 1898 9119
intro 9120
gen 9121
mp 8748 8828 9122
intro 9123
dne 9124
intro 9125
mp 8702 1898 1898
intro 9127
intro 9128
mp 8704 1898 9129
intro 9130
dne 9131
mp 8702 9126 9132
intro 9133
mp 8696 1898 1898
intro 9135
intro 9136
mp 8704 1898 9137
intro 9138
dne 9139
mp 8696 9134 9140
intro 9141
mp 8705 1898 1898
intro 9143
intro 9144
mp 8707 1898 9145
intro 9146
dne 9147
mp 8705 9142 9148
intro 9149
mp 414 1898 1898
intro 9151
intro 9152
mp 8707 1898 9153
intro 9154
dne 9155
mp 414 9150 9156
intro 9157
mp 8708 9158 1898
mp 8742 1898 9159
intro 9160
gen 9161
mp 8710 8726 9162
intro 9163
dne 9164
gen 9165
gen 9166
gen 9167
gen 9168
mp 831 8693 9169
intro 9170
= 169 127
imp 9172 89
all 9173
imp 9174 89
imp 814 8880
imp 9175 9176
all 9177
all 9178
imp 9179 89
all 9180
imp 9181 89
imp 449 9182
all 9183
= 25 17
imp 9185 89
all 9186
imp 9187 89
spec 9183 5 1898
spec 92 5 1898
mp 9188 9189 9190
intro 9191
= 169 676
imp 9193 89
all 9194
imp 9195 89
imp 9196 9176
all 9197
all 9198
imp 9199 89
all 9200
imp 9201 89
imp 553 9202
imp 9183 9203
all 9204
= 2 17
imp 9206 89
all 9207
imp 9208 89
= 169 0
imp 9210 89
all 9211
imp 9212 89
imp 9213 766
all 9214
all 9215
imp 9216 89
all 9217
imp 9218 89
imp 9209 9219
ind 9183
= 627 8866
imp 9222 89
all 9223
imp 9224 89
imp 9225 89
imp 8864 9226
imp 9227 89
= 0 388
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
imp 377 9233
imp 9234 89
imp 9228 9235
imp 9213 9236
all 9237
all 9238
spec 9217 0 1898
= 780 0
imp 9241 89
all 9242
imp 9243 89
imp 97 1653
imp 9244 9245
spec 2046 0 2047
spec 9246 5 9247
mp 9213 9248 1898
spec 97 5 1898
mp 9209 9249 9250
mp 1978 1979 9251
intro 9252
dne 9253
intro 9254
intro 9255
gen 9256
gen 9257
mp 9239 9240 9258
intro 9259
intro 9260
mp 9220 9221 9261
mp 449 1898 1898
= 169 678
imp 9264 89
all 9265
imp 9266 89
imp 847 650
imp 9267 9268
all 9269
all 9270
imp 9271 89
all 9272
imp 9273 89
imp 6096 89
all 9275
imp 814 89
all 9277
imp 9278 89
= 838 388
imp 9280 89
all 9281
imp 9282 89
imp 9283 89
imp 377 9284
imp 9285 89
imp 9286 89
all 9287
imp 9288 89
all 9289
spec 405 262 1898
spec 9290 127 9291
spec 9279 5 9292
= 169 1143
imp 9294 89
all 9295
imp 9296 89
imp 7482 8954
imp 9297 9298
all 9299
all 9300
imp 9301 89
all 9302
imp 9303 89
= 169 7717
imp 9305 89
all 9306
imp 9307 89
+ 7722 17
= 5 9309
imp 9310 89
all 9311
imp 9312 89
imp 9313 89
imp 9308 9314
imp 9315 89
imp 9058 8954
imp 798 9317
all 9318
all 9319
imp 9320 89
imp 9316 9321
imp 9322 89
imp 9323 89
all 9324
= 216 262
imp 9326 89
all 9327
imp 9328 89
= 59 627
imp 9330 89
all 9331
imp 9332 89
imp 1566 9333
imp 414 9334
all 9335
* 678 627
s 9337
= 169 9338
imp 9339 89
all 9340
imp 9341 89
* 1 9338
+ 9343 17
= 5 9344
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
imp 9342 9349
imp 9350 89
= 627 840
imp 9352 89
all 9353
imp 9354 89
imp 9355 89
imp 837 9356
imp 9357 89
= 112 840
imp 9359 89
all 9360
imp 9361 89
imp 9362 89
imp 837 9363
imp 9364 89
imp 9358 9365
imp 8730 9366
all 9367
all 9368
imp 9369 89
imp 9351 9370
imp 9371 89
imp 9372 89
all 9373
imp 9374 89
imp 1566 9375
imp 9336 9376
imp 9329 9377
= 216 627
imp 9379 89
all 9380
imp 9381 89
= 59 634
imp 9383 89
all 9384
imp 9385 89
imp 449 9386
imp 414 9387
all 9388
= 5 7519
imp 9390 89
all 9391
imp 9392 89
imp 9393 89
imp 7517 9394
imp 9395 89
= 634 7475
imp 9397 89
all 9398
imp 9399 89
imp 9400 89
imp 7473 9401
imp 9402 89
= 112 7475
imp 9404 89
all 9405
imp 9406 89
imp 9407 89
imp 7473 9408
imp 9409 89
imp 9403 9410
imp 626 9411
all 9412
all 9413
imp 9414 89
imp 9396 9415
imp 9416 89
imp 9417 89
all 9418
imp 9419 89
imp 1704 9420
imp 9389 9421
imp 9382 9422
all 9423
= 805 636
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
imp 633 9429
imp 9430 89
imp 9431 650
imp 626 9432
all 9433
all 9434
imp 9435 89
imp 622 9436
imp 9437 89
imp 9438 89
all 9439
imp 9440 89
imp 449 9441
imp 615 9442
imp 608 9443
all 9444
all 9445
spec 666 5 1898
spec 9446 112 9447
spec 9424 17 9448
spec 9378 1 9449
mp 490 9450 1898
imp 1809 9333
imp 414 9452
spec 9453 1 1898
mp 414 9454 1898
= 128 627
imp 9456 89
all 9457
imp 9458 89
imp 2211 108
imp 1864 9460
spec 124 112 3253
spec 9461 262 9462
mp 494 9463 1898
mp 9459 9464 1898
mp 1704 9455 9465
intro 9466
intro 9467
gen 9468
mp 501 9451 9469
= 8762 127
imp 9471 89
all 9472
imp 9473 89
= 25 805
imp 9475 89
all 9476
imp 9477 89
imp 8781 108
imp 9478 9479
spec 124 627 3253
spec 9480 112 9481
= 7 5640
imp 9483 89
all 9484
imp 9485 89
+ 5645 5
= 805 9487
imp 9488 89
all 9489
imp 9490 89
imp 9491 89
imp 9486 9492
imp 9493 89
imp 9494 1876
= 8 838
imp 9496 89
all 9497
imp 9498 89
imp 847 9499
all 9500
= 8 1662
imp 9502 89
all 9503
imp 9504 89
imp 8555 9505
all 9506
all 9507
spec 671 627 1898
spec 9508 262 9509
spec 9501 17 9510
spec 9495 1 9511
mp 6096 9512 1898
mp 1809 9482 9513
mp 9474 9514 1898
mp 494 9470 9515
= 169 873
imp 9517 89
all 9518
imp 9519 89
imp 7707 9365
imp 9520 9521
all 9522
all 9523
imp 9524 89
all 9525
imp 9526 89
spec 9525 1 1898
= 5 262
imp 9529 89
= 780 634
imp 9531 89
all 9532
imp 9533 89
= 627 8620
imp 9535 89
all 9536
imp 9537 89
imp 9538 89
imp 8619 9539
imp 9540 89
= 127 8620
imp 9542 89
all 9543
imp 9544 89
imp 9545 89
imp 8619 9546
imp 9547 89
imp 9541 9548
imp 9534 9549
= 262 7475
imp 9551 89
all 9552
imp 9553 89
imp 9554 89
imp 7473 9555
imp 9556 89
imp 9403 9557
imp 8832 9558
all 9559
spec 9560 5 1898
spec 9550 1 9561
mp 798 9562 1898
= 7 7630
imp 9564 89
all 9565
imp 9566 89
+ 7635 5
= 1767 9568
imp 9569 89
all 9570
imp 9571 89
imp 9572 89
imp 9567 9573
imp 9574 89
imp 9575 9541
imp 9534 9576
imp 7765 9403
imp 8832 9578
all 9579
spec 9580 5 1898
spec 9577 1 9581
mp 798 9582 1898
mp 7482 9583 1898
mp 9058 9563 9584
intro 9585
= 25 627
imp 9587 89
all 9588
imp 9589 89
imp 3662 89
imp 9591 1653
imp 121 9592
spec 210 5 1898
spec 9593 262 9594
imp 2177 121
spec 437 5 1898
spec 9596 262 9597
mp 9297 9598 1898
mp 9590 9595 9599
mp 9530 9600 1898
mp 798 9586 9601
mp 8954 1898 9602
intro 9603
* 6 805
s 9605
= 169 9606
imp 9607 89
all 9608
imp 9609 89
* 1 9606
+ 9611 17
= 127 9612
imp 9613 89
all 9614
imp 9615 89
imp 9616 89
imp 9610 9617
imp 9618 89
subst 4169 5 262 1898 4201
* 1143 838
s 9621
= 7 9622
imp 9623 89
all 9624
imp 9625 89
* 1 9622
+ 9627 5
= 1662 9628
imp 9629 89
all 9630
imp 9631 89
imp 9632 89
imp 9626 9633
imp 9634 89
* 873 805
s 9636
= 7 9637
imp 9638 89
all 9639
imp 9640 89
* 1 9637
+ 9642 5
= 127 9643
imp 9644 89
all 9645
imp 9646 89
imp 9647 89
imp 9641 9648
imp 9649 89
= 677 9622
imp 9651 89
all 9652
imp 9653 89
+ 9627 127
= 1662 9655
imp 9656 89
all 9657
imp 9658 89
imp 9659 89
imp 9654 9660
imp 9661 89
* 873 1662
s 9663
= 1370 9664
imp 9665 89
all 9666
imp 9667 89
* 1 9664
+ 9669 262
= 1767 9670
imp 9671 89
all 9672
imp 9673 89
imp 9674 89
imp 9668 9675
imp 9676 89
= 7 9664
imp 9678 89
all 9679
imp 9680 89
+ 9669 5
= 1767 9682
imp 9683 89
all 9684
imp 9685 89
imp 9686 89
imp 9681 9687
imp 9688 89
imp 9689 4987
imp 9677 9690
* 951 1767
s 9692
= 169 9693
imp 9694 89
all 9695
imp 9696 89
* 1 9693
+ 9698 17
= 3290 9699
imp 9700 89
all 9701
imp 9702 89
imp 9703 89
imp 9697 9704
imp 9705 89
= 7 9693
imp 9707 89
all 9708
imp 9709 89
+ 9698 5
= 3290 9711
imp 9712 89
all 9713
imp 9714 89
imp 9715 89
imp 9710 9716
imp 9717 89
imp 9718 104
imp 9706 9719
all 9720
* 249 3290
s 9722
= 169 9723
imp 9724 89
all 9725
imp 9726 89
* 1 9723
+ 9728 17
= 3501 9729
imp 9730 89
all 9731
imp 9732 89
imp 9733 89
imp 9727 9734
imp 9735 89
= 7 9723
imp 9737 89
all 9738
imp 9739 89
+ 9728 5
= 3501 9741
imp 9742 89
all 9743
imp 9744 89
imp 9745 89
imp 9740 9746
imp 9747 89
imp 9748 104
imp 9736 9749
all 9750
all 9751
= 4990 264
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
imp 261 9757
imp 9758 89
= 4990 732
imp 9760 89
all 9761
imp 9762 89
imp 9763 89
imp 731 9764
imp 9765 89
imp 9766 104
imp 9759 9767
all 9768
all 9769
all 9770
spec 745 838 1898
spec 9771 805 9772
spec 9752 262 9773
spec 9721 112 9774
spec 9691 1 9775
mp 9662 9776 1898
mp 9635 9777 1898
subst 9650 112 1 9778 1898
intro 9779
* 6 1662
s 9781
= 169 9782
imp 9783 89
all 9784
imp 9785 89
* 1 9782
+ 9787 17
= 1767 9788
imp 9789 89
all 9790
imp 9791 89
imp 9792 89
imp 9786 9793
imp 9794 89
= 1 627
refl 262
law 9797
subst 9796 262 5 9620 9798
subst 9795 5 262 9799 1898
mp 9635 9780 9800
subst 9619 262 5 9620 9801
mp 8954 1898 9802
intro 9803
mp 9530 9604 9804
intro 9805
dne 9806
intro 9807
intro 9808
gen 9809
gen 9810
mp 9301 9528 9811
intro 9812
intro 9813
mp 9320 1898 1898
intro 9815
intro 9816
mp 9322 1898 9817
intro 9818
dne 9819
mp 9320 9814 9820
intro 9821
mp 9316 1898 1898
intro 9823
intro 9824
mp 9322 1898 9825
intro 9826
dne 9827
mp 9316 9822 9828
intro 9829
mp 9323 9830 1898
mp 9527 1898 9831
intro 9832
gen 9833
mp 9325 9516 9834
intro 9835
dne 9836
mp 9304 1898 9837
intro 9838
gen 9839
mp 9276 9293 9840
intro 9841
dne 9842
mp 9274 1898 9843
intro 9844
gen 9845
mp 9181 9263 9846
intro 9847
dne 9848
intro 9849
= 25 168
imp 9851 89
all 9852
imp 9853 89
imp 186 108
imp 9854 9855
spec 124 193 3253
spec 9856 17 9857
spec 102 1 1898
mp 102 9858 9859
mp 553 9860 1898
mp 449 9850 9861
intro 9862
intro 9863
gen 9864
mp 9205 9262 9865
mp 9184 9192 9866
intro 9867
intro 9868
intro 9869
gen 9870
gen 9871
gen 9872
gen 9873
mp 779 9171 9874
intro 9875
+ 585 5
= 9877 262
imp 9878 89
all 9879
imp 9880 89
imp 9881 89
imp 731 9882
imp 9883 89
+ 585 17
= 9885 262
imp 9886 89
all 9887
imp 9888 89
imp 9889 89
imp 261 9890
imp 9891 89
= 780 7717
imp 9893 89
all 9894
imp 9895 89
* 7717 1
+ 9897 112
= 9898 627
imp 9899 89
all 9900
imp 9901 89
imp 9902 89
imp 9896 9903
imp 9904 89
+ 9897 5
= 9906 627
imp 9907 89
all 9908
imp 9909 89
imp 9910 89
imp 7721 9911
imp 9912 89
imp 9913 3662
imp 9905 9914
* 9338 1
+ 9916 17
= 9917 634
imp 9918 89
all 9919
imp 9920 89
imp 9921 89
imp 9342 9922
imp 9923 89
= 7 9338
imp 9925 89
all 9926
imp 9927 89
+ 9916 5
= 9929 634
imp 9930 89
all 9931
imp 9932 89
imp 9933 89
imp 9928 9934
imp 9935 89
imp 9936 104
imp 9924 9937
all 9938
= 702 805
imp 9940 89
all 9941
imp 9942 89
imp 9943 89
imp 701 9944
imp 9945 89
= 359 805
imp 9947 89
all 9948
imp 9949 89
imp 9950 89
imp 357 9951
imp 9952 89
imp 9953 104
imp 9946 9954
all 9955
all 9956
spec 721 127 1898
spec 9957 372 9958
spec 9939 5 9959
spec 9915 1 9960
imp 7730 9913
* 629 1
+ 9963 5
= 9964 634
imp 9965 89
all 9966
imp 9967 89
imp 9968 89
imp 633 9969
imp 9970 89
imp 643 9971
all 9972
= 805 388
imp 9974 89
all 9975
imp 9976 89
imp 9977 89
imp 377 9978
imp 9979 89
= 379 805
imp 9981 89
all 9982
imp 9983 89
imp 9984 89
imp 377 9985
imp 9986 89
imp 9980 9987
all 9988
all 9989
spec 726 127 1898
spec 9990 112 9991
spec 9973 17 9992
spec 9962 5 9993
mp 271 9994 1898
mp 9892 9961 9995
spec 9962 1 9993
mp 739 9997 1898
mp 9884 9996 9998
intro 9999
intro 10000
gen 10001
gen 10002
gen 10003
gen 10004
gen 10005
mp 746 9876 10006
intro 10007
mp 377 1898 1898
intro 10009
intro 10010
mp 394 1898 10011
intro 10012
dne 10013
mp 377 1898 10014
mp 392 1898 1898
intro 10016
intro 10017
mp 394 1898 10018
intro 10019
dne 10020
spec 9887 1 1898
* 257 5
+ 10023 17
= 10024 1
subst 4900 127 388 1898 4902
= 10024 42
= 585 263
spec 66 373 1898
spec 10028 1 10029
refl 379
law 10031
subst 10027 378 387 10030 10032
subst 10025 388 127 10026 10033
mp 380 10022 10034
intro 10035
mp 9889 1898 10036
intro 10037
gen 10038
mp 391 10021 10039
intro 10040
dne 10041
mp 383 10015 10042
intro 10043
intro 10044
gen 10045
gen 10046
gen 10047
gen 10048
mp 727 10008 10049
intro 10050
imp 688 89
all 10052
+ 683 17
= 684 10054
= 2415 2486
imp 10056 4895
= 4037 13
= 262 5
imp 10058 10059
all 10060
spec 46 112 1898
spec 10061 17 10062
spec 10057 683 10063
+ 5335 127
= 10065 1
* 678 1
+ 10067 112
+ 5335 112
= 10068 10069
imp 449 3662
imp 121 10071
spec 214 5 1898
spec 10072 1 10073
= 780 678
imp 10075 89
all 10076
imp 10077 89
= 677 1143
imp 10079 89
all 10080
imp 10081 89
+ 921 112
= 10083 627
+ 10067 127
= 10085 627
imp 10086 204
imp 10084 10087
imp 10082 10088
= 1370 873
imp 10090 89
all 10091
imp 10092 89
+ 1144 127
= 10094 634
* 1143 1
+ 10096 262
= 10097 634
imp 10098 204
imp 10095 10099
imp 10093 10100
all 10101
= 1746 951
imp 10103 89
all 10104
imp 10105 89
+ 1671 262
= 10107 805
* 873 1
+ 10109 17
= 10110 805
imp 10111 204
imp 10108 10112
imp 10106 10113
all 10114
all 10115
= 677 1174
imp 10117 89
all 10118
imp 10119 89
+ 1776 112
= 10121 838
* 951 1
+ 10123 17
= 10124 838
imp 10125 204
imp 10122 10126
imp 10120 10127
all 10128
all 10129
all 10130
= 684 1662
= 687 1662
imp 10133 204
imp 10132 10134
imp 682 10135
all 10136
all 10137
all 10138
all 10139
spec 696 262 1898
spec 10140 127 10141
spec 10131 17 10142
spec 10116 112 10143
spec 10102 1 10144
spec 10089 5 10145
mp 10078 10146 1898
mp 688 10147 1898
mp 685 10148 1898
mp 108 10074 10149
= 1370 1143
imp 10151 89
all 10152
imp 10153 89
= 10065 627
= 10068 627
imp 10156 449
imp 10155 10157
imp 10154 10158
= 1746 873
imp 10160 89
all 10161
imp 10162 89
+ 1144 262
= 10164 634
+ 10096 127
= 10166 634
imp 10167 204
imp 10165 10168
imp 10163 10169
all 10170
= 1851 951
imp 10172 89
all 10173
imp 10174 89
+ 1671 627
= 10176 805
imp 10177 10112
imp 10175 10178
all 10179
all 10180
spec 10131 112 10142
spec 10181 17 10182
spec 10171 5 10183
spec 10159 1 10184
mp 682 10185 1898
mp 685 10186 1898
mp 688 10187 1898
mp 204 10150 10188
subst 4169 5 1 10189 4201
subst 2953 1 5 10190 2957
refl 10054
law 10192
subst 10070 5 1 10191 10193
= 1 10083
refl 687
law 10196
subst 10195 687 262 1898 10197
subst 4897 687 10054 10194 10198
subst 10066 262 10054 10199 1898
mp 10055 10064 10200
mp 4698 1898 10201
intro 10202
gen 10203
mp 10053 1898 10204
intro 10205
dne 10206
mp 37 1898 10207
intro 10208
gen 10209
mp 705 1898 10210
intro 10211
dne 10212
intro 10213
mp 713 1898 1898
intro 10215
intro 10216
mp 715 1898 10217
intro 10218
dne 10219
mp 713 10214 10220
intro 10221
mp 357 1898 1898
intro 10223
intro 10224
mp 715 1898 10225
intro 10226
dne 10227
mp 357 10222 10228
intro 10229
mp 716 10230 1898
intro 10231
mp 706 1898 1898
intro 10233
intro 10234
mp 708 1898 10235
intro 10236
dne 10237
mp 706 10232 10238
intro 10239
mp 701 1898 1898
intro 10241
intro 10242
mp 708 1898 10243
intro 10244
dne 10245
mp 701 10240 10246
intro 10247
mp 709 10248 1898
intro 10249
intro 10250
gen 10251
gen 10252
gen 10253
gen 10254
mp 722 10051 10255
intro 10256
s 10065
+ 10258 1
= 10259 10065
imp 10260 89
all 10261
imp 10262 89
spec 181 684 1898
+ 10083 1
= 10265 10065
imp 10266 89
all 10267
imp 10268 89
= 10259 10083
imp 10270 89
all 10271
imp 10272 89
+ 5607 262
s 10274
+ 10275 1
* 1143 17
+ 10277 127
= 10276 10278
imp 10279 89
all 10280
imp 10281 89
+ 10278 1
= 10283 5
imp 10284 89
all 10285
imp 10286 89
= 10276 5
imp 10288 89
all 10289
imp 10290 89
imp 10287 10291
imp 10282 10292
+ 6129 627
s 10294
+ 10295 1
= 10296 17
imp 10297 89
all 10298
imp 10299 89
= 10296 5
imp 10301 89
all 10302
imp 10303 89
imp 108 10304
imp 10300 10305
all 10306
s 684
spec 125 10308 1898
spec 10307 687 10309
spec 10293 684 10310
+ 5335 678
+ 10312 1
= 10313 10083
imp 10314 89
all 10315
imp 10316 89
= 10259 10312
imp 10318 89
all 10319
imp 10320 89
+ 5607 1143
= 10276 10322
imp 10323 89
all 10324
imp 10325 89
+ 10322 1
= 10327 5
imp 10328 89
all 10329
imp 10330 89
imp 10331 10291
imp 10326 10332
+ 683 676
spec 10307 10334 10309
spec 10333 687 10335
+ 5335 676
+ 10337 1
= 10338 10312
imp 10339 89
all 10340
imp 10341 89
= 10259 10337
imp 10343 89
all 10344
imp 10345 89
+ 5607 678
= 10276 10347
imp 10348 89
all 10349
imp 10350 89
+ 10347 1
= 10352 5
imp 10353 89
all 10354
imp 10355 89
imp 10356 10291
imp 10351 10357
+ 683 249
spec 10307 10359 10309
spec 10358 10334 10360
= 10308 10359
= 10258 1
imp 10363 10291
spec 110 10308 1898
spec 10364 10359 10365
= 1 10337
addS 683 112
law 10368
refl 10359
law 10370
subst 10367 10359 10308 10369 10371
mp 10362 10366 10372
mp 10346 10361 10373
+ 5335 1
= 10375 5335
imp 10376 89
all 10377
imp 10378 89
+ 5607 1
= 10380 5607
imp 10381 89
all 10382
imp 10383 89
+ 5607 5
= 10352 10385
imp 10386 89
all 10387
imp 10388 89
imp 1572 10389
imp 10384 10390
+ 6129 1
= 10392 6129
imp 10393 89
all 10394
imp 10395 89
+ 6129 17
+ 10397 1
+ 6129 5
= 10398 10399
imp 10400 89
all 10401
imp 10402 89
imp 108 10403
imp 10396 10404
all 10405
+ 6179 1
= 10407 112
imp 10408 89
all 10409
imp 10410 89
+ 6179 17
+ 10412 1
= 10413 135
imp 10414 89
all 10415
imp 10416 89
imp 108 10417
imp 10411 10418
all 10419
all 10420
spec 144 683 1898
spec 10421 683 10422
spec 10406 249 10423
spec 10391 676 10424
spec 92 683 1898
mp 10379 10425 10426
mp 682 10427 1898
mp 10342 10374 10428
mp 10321 10336 10429
+ 921 1
= 10431 10083
imp 10432 89
all 10433
imp 10434 89
= 10313 921
imp 10436 89
all 10437
imp 10438 89
= 10327 10277
imp 10440 89
all 10441
imp 10442 89
+ 10277 1
= 10444 5
imp 10445 89
all 10446
imp 10447 89
imp 10448 10331
imp 10443 10449
+ 6129 873
+ 10451 1
= 10452 17
imp 10453 89
all 10454
imp 10455 89
= 10452 5
imp 10457 89
all 10458
imp 10459 89
imp 108 10460
imp 10456 10461
all 10462
spec 125 10334 1898
spec 10463 686 10464
spec 10450 687 10465
* 678 168
+ 10467 1
= 10468 921
imp 10469 89
all 10470
imp 10471 89
= 10313 10467
imp 10473 89
all 10474
imp 10475 89
* 1143 249
= 10327 10477
imp 10478 89
all 10479
imp 10480 89
+ 10477 1
= 10482 5
imp 10483 89
all 10484
imp 10485 89
imp 10486 10331
imp 10481 10487
* 676 6
spec 10463 10489 10464
spec 10488 686 10490
= 10334 10489
= 10312 1
imp 10493 10331
spec 110 10334 1898
spec 10494 10489 10495
= 1 10467
mulS 676 5
law 10498
refl 10489
law 10500
subst 10497 10489 10334 10499 10501
mp 10492 10496 10502
mp 10476 10491 10503
= 1370 678
imp 10505 89
all 10506
imp 10507 89
= 1746 1143
imp 10509 89
all 10510
imp 10511 89
= 10482 1144
imp 10513 89
all 10514
imp 10515 89
imp 1653 10516
imp 10512 10517
= 1851 873
imp 10519 89
all 10520
imp 10521 89
* 873 17
+ 10523 1
= 10524 1671
imp 10525 89
all 10526
imp 10527 89
imp 108 10528
imp 10522 10529
all 10530
= 1879 112
imp 10532 89
all 10533
imp 10534 89
* 951 17
+ 10536 1
= 10537 148
imp 10538 89
all 10539
imp 10540 89
imp 108 10541
imp 10535 10542
all 10543
all 10544
spec 157 676 1898
spec 10545 676 10546
spec 10531 6 10547
spec 10518 1 10548
spec 92 676 1898
mp 10508 10549 10550
mp 186 10551 1898
mp 10472 10504 10552
mp 10439 10466 10553
= 687 687
spec 10433 17 1898
mp 10555 10556 10197
intro 10557
mp 10435 10554 10558
mp 10317 10430 10559
mp 10273 10311 10560
= 687 684
= 10083 1
imp 10563 10287
spec 110 687 1898
spec 10564 684 10565
= 1 10065
refl 684
law 10568
subst 10567 684 262 1898 10569
subst 10563 262 684 10570 1898
mp 10562 10566 10571
mp 10269 10561 10572
mp 10263 10264 10573
intro 10574
mp 186 10575 3366
intro 10576
dne 10577
intro 10578
intro 10579
intro 10580
gen 10581
gen 10582
gen 10583
gen 10584
gen 10585
gen 10586
mp 697 10257 10587
intro 10588
imp 2953 89
spec 210 1 1898
spec 209 5 10591
imp 457 449
spec 206 5 1898
spec 10593 1 10594
mp 200 10595 1898
mp 204 10592 10596
subst 2953 1 5 1898 2957
mp 104 3665 10598
mp 108 1898 10599
intro 10600
mp 10590 10597 10601
intro 10602
gen 10603
gen 10604
mp 675 10589 10605
intro 10606
+ 5 387
= 10608 127
spec 1862 387 1898
* 5 257
+ 17 10611
= 10612 1
= 25 42
spec 15 5 1898
spec 10614 387 10615
subst 10613 388 127 10026 10616
mp 10609 10610 10617
intro 10618
mp 1864 1898 10619
intro 10620
gen 10621
mp 391 10021 10622
intro 10623
dne 10624
intro 10625
gen 10626
gen 10627
gen 10628
gen 10629
mp 672 10607 10630
intro 10631
* 8232 1
* 7717 17
s 10634
= 10633 10635
imp 10636 89
all 10637
imp 10638 89
imp 2280 10639
all 10640
imp 10641 89
all 10642
imp 204 498
imp 414 10644
all 10645
* 6 627
s 10647
* 10648 1
* 5557 17
s 10650
= 10649 10651
imp 10652 89
all 10653
imp 10654 89
imp 553 10655
all 10656
imp 10657 89
all 10658
imp 10659 89
imp 10646 10660
imp 490 10661
spec 570 17 1898
spec 10662 5 10663
mp 608 10664 1898
mp 615 10665 1898
+ 7722 112
= 5 10667
imp 10668 89
all 10669
imp 10670 89
imp 10671 89
imp 9896 10672
imp 10673 89
imp 814 8954
imp 798 10675
all 10676
all 10677
imp 10678 89
imp 10674 10679
imp 10680 89
imp 10681 89
all 10682
imp 10683 89
s 10023
* 256 262
+ 10686 17
* 10685 10687
+ 262 10688
= 10689 264
imp 10690 89
all 10691
imp 10692 89
imp 10693 89
imp 261 10694
imp 10695 89
* 9338 112
s 10697
* 9337 634
+ 10699 127
* 10698 10700
+ 634 10701
= 10702 636
imp 10703 89
all 10704
imp 10705 89
imp 10706 89
imp 633 10707
imp 10708 89
imp 643 10709
imp 626 10710
all 10711
all 10712
imp 10713 89
imp 10696 10714
imp 10715 89
s 378
* 372 127
+ 10718 5
* 10717 10719
+ 127 10720
spec 10682 10721 1898
= 25 256
imp 10723 89
all 10724
imp 10725 89
spec 2178 372 2179
= 128 256
imp 10728 89
all 10729
imp 10730 89
= 113 262
imp 10732 89
all 10733
imp 10734 89
imp 2211 121
imp 10735 10736
spec 2306 112 2307
spec 10737 372 10738
mp 1998 10739 1898
+ 7305 1
= 10741 256
imp 10742 89
all 10743
imp 10744 89
= 128 7305
imp 10746 89
all 10747
imp 10748 89
= 2203 7328
imp 10750 89
all 10751
imp 10752 89
+ 7328 1
= 10754 5
imp 10755 89
all 10756
imp 10757 89
imp 10758 2211
imp 10753 10759
spec 3765 5526 3766
spec 10760 372 10761
= 112 5526
imp 4987 2211
spec 110 112 1898
spec 10764 5526 10765
= 1 7305
spec 56 112 1898
refl 5526
law 10769
subst 10767 5526 112 10768 10770
mp 10763 10766 10771
mp 10749 10762 10772
= 216 676
imp 10774 89
all 10775
imp 10776 89
= 10754 683
imp 10778 89
all 10779
imp 10780 89
imp 2211 10781
imp 10777 10782
= 216 678
imp 10784 89
all 10785
imp 10786 89
+ 6468 1
= 10788 921
imp 10789 89
all 10790
imp 10791 89
imp 108 10792
imp 10787 10793
all 10794
= 10788 148
imp 10796 89
all 10797
imp 10798 89
imp 108 10799
imp 608 10800
all 10801
all 10802
spec 157 51 1898
spec 10803 168 10804
spec 10795 112 10805
spec 10783 112 10806
spec 329 17 1898
mp 2318 10807 10808
mp 2493 10809 2535
mp 10745 10773 10810
mp 10731 10740 10811
mp 10726 10727 10812
mp 261 1898 10813
* 1 10719
+ 10815 127
* 10816 373
+ 10817 5
= 10721 10818
spec 10691 10816 1898
s 585
* 10821 10687
+ 262 10822
* 1 10687
+ 10824 262
* 10825 257
+ 10826 17
= 10823 10827
s 9897
* 7716 627
+ 10830 5
* 10829 10831
+ 627 10832
* 1 10831
+ 10834 627
* 10835 7717
+ 10836 5
= 10833 10837
all 10838
s 9916
* 9337 17
+ 10841 5
* 10840 10842
+ 17 10843
* 1 10842
+ 10845 17
* 10846 9338
+ 10847 5
= 10844 10848
all 10849
all 10850
spec 583 372 1898
spec 10851 127 10852
spec 10839 5 10853
spec 10828 1 10854
mp 10819 10820 10855
intro 10856
mp 10693 10814 10857
intro 10858
mp 10696 1898 10859
= 9963 10701
imp 10861 89
all 10862
imp 10863 89
* 7513 1
= 10865 5
imp 10866 89
all 10867
imp 10868 89
+ 805 5
= 10870 7519
imp 10871 89
all 10872
imp 10873 89
imp 10874 89
imp 7517 10875
imp 10876 89
imp 10869 10877
imp 7526 10878
+ 10830 112
* 10635 10880
= 169 7532
imp 10882 89
all 10883
imp 10884 89
+ 7537 17
= 838 10886
imp 10887 89
all 10888
imp 10889 89
imp 10890 89
imp 10885 10891
imp 10892 89
* 7532 1
= 10894 5
imp 10895 89
all 10896
imp 10897 89
+ 838 5
= 10899 10886
imp 10900 89
all 10901
imp 10902 89
imp 10903 89
imp 10885 10904
imp 10905 89
imp 10898 10906
imp 10893 10907
all 10908
* 5748 1
= 10910 5
imp 10911 89
all 10912
imp 10913 89
+ 1662 5
= 10915 5754
imp 10916 89
all 10917
imp 10918 89
imp 10919 89
imp 5752 10920
imp 10921 89
imp 10914 10922
imp 5761 10923
all 10924
all 10925
= 1767 264
imp 10927 89
all 10928
imp 10929 89
imp 10930 89
imp 261 10931
imp 10932 89
+ 1767 5
= 10934 264
imp 10935 89
all 10936
imp 10937 89
imp 10938 89
imp 261 10939
imp 10940 89
imp 589 10941
imp 10933 10942
all 10943
all 10944
all 10945
spec 603 627 1898
spec 10946 262 10947
spec 10926 5 10948
spec 10909 1 10949
spec 10879 10881 10950
mp 643 10951 1898
= 9963 10698
imp 10953 89
all 10954
imp 10955 89
* 1143 634
s 10957
* 10958 127
s 10959
= 10865 10960
imp 10961 89
all 10962
imp 10963 89
* 10960 5
= 10865 10965
imp 10966 89
all 10967
imp 10968 89
imp 10964 10969
= 10894 17
imp 10971 89
all 10972
imp 10973 89
= 10894 69
imp 10975 89
all 10976
imp 10977 89
imp 10974 10978
all 10979
spec 434 8232 1898
spec 10980 10635 10981
spec 10970 10880 10982
= 7 627
imp 10984 89
all 10985
imp 10986 89
* 6 634
s 10988
* 10989 1
= 10990 10960
imp 10991 89
all 10992
imp 10993 89
imp 10987 10994
spec 10995 5 1898
mp 626 10996 1898
mp 10956 10983 10997
mp 10864 10952 10998
intro 10999
intro 11000
gen 11001
gen 11002
mp 10713 10860 11003
intro 11004
mp 10716 10722 11005
intro 11006
mp 10684 1898 11007
intro 11008
gen 11009
mp 10643 10666 11010
intro 11011
dne 11012
intro 11013
intro 11014
intro 11015
gen 11016
gen 11017
gen 11018
gen 11019
mp 667 10632 11020
intro 11021
mp 261 1898 1898
intro 11023
intro 11024
mp 270 1898 11025
intro 11026
dne 11027
mp 261 1898 11028
mp 268 1898 1898
intro 11030
intro 11031
mp 270 1898 11032
intro 11033
dne 11034
+ 627 17
= 11036 10667
imp 11037 89
all 11038
imp 11039 89
= 9897 17
imp 11041 89
all 11042
+ 9343 127
= 3384 11044
imp 11045 89
all 11046
imp 11047 89
* 8 7717
+ 11049 112
= 11036 11050
spec 11046 8 1898
* 18 9338
+ 11053 127
= 2486 11054
* 5 7717
+ 11056 112
= 1 634
refl 627
law 11059
subst 11058 627 11057 1898 11060
* 17 9338
+ 11062 127
+ 11063 1
= 11064 11054
* 9338 5
= 1 11066
refl 9897
law 11068
subst 11067 9897 17 1898 11069
subst 2543 17 9897 11070 2835
+ 11063 11066
= 11072 1
* 127 262
* 1 11074
* 1 262
* 5 11074
* 5 262
+ 11078 112
+ 11077 11079
+ 5 11080
+ 11076 11081
+ 11075 11082
+ 1 11083
= 1 11054
= 11054 1
+ 11077 11078
+ 5 11087
+ 11076 11088
+ 11075 11089
+ 1 11090
+ 11091 112
* 262 627
* 5 11093
* 5 627
* 17 11093
* 17 627
+ 11096 11097
+ 17 11098
+ 11095 11099
+ 11094 11100
+ 5 11101
+ 11102 127
= 11103 1
+ 11090 112
+ 1 11105
+ 11101 127
+ 5 11107
= 11108 8
= 11107 1
+ 11089 112
+ 11075 11111
+ 11100 127
+ 11094 11113
+ 11094 1
= 11114 11115
= 11113 1
+ 11088 112
+ 11076 11118
+ 11099 127
+ 11095 11120
+ 11095 1
= 11121 11122
= 11120 1
+ 11087 112
+ 5 11125
+ 11098 127
+ 17 11127
= 11128 25
+ 11098 1
+ 11097 1
+ 11096 11131
= 11130 11132
* 627 634
* 112 11134
+ 11135 5
+ 11136 1
+ 11135 8
= 11137 11138
all 11139
spec 23 11077 1898
spec 11140 11078 11141
spec 11133 112 11142
refl 11126
law 11144
subst 11129 11125 11080 11143 11145
+ 11099 1
+ 17 11130
= 11147 11148
+ 112 8
= 159 11150
all 11151
spec 23 5 1898
spec 11152 11087 11153
spec 11149 112 11154
subst 11124 11126 11081 11146 11155
refl 11119
law 11157
subst 11123 11118 11081 11156 11158
+ 11100 1
+ 11095 11147
= 11160 11161
* 17 634
+ 11163 5
+ 11164 1
+ 11163 8
= 11165 11166
all 11167
spec 23 11076 1898
spec 11168 11088 11169
spec 11162 112 11170
subst 11117 11119 11082 11159 11171
refl 11112
law 11173
subst 11116 11111 11082 11172 11174
+ 11101 1
+ 11094 11160
= 11176 11177
* 17 11134
+ 11179 5
+ 11180 1
+ 11179 8
= 11181 11182
all 11183
spec 23 11075 1898
spec 11184 11089 11185
spec 11178 112 11186
subst 11110 11112 11083 11175 11187
refl 11106
law 11189
subst 11109 11105 11083 11188 11190
+ 11102 1
+ 5 11176
= 11192 11193
spec 23 1 1898
spec 22 11090 11195
spec 11194 112 11196
subst 11104 11106 11084 11191 11197
= 11054 2415
= 11053 1
+ 11074 262
+ 51 11201
* 13 11202
+ 11093 627
+ 51 11204
* 8016 11205
= 11206 1
+ 11075 11076
+ 1 11208
+ 11209 11088
+ 11094 11095
+ 5 11211
+ 11212 11099
= 11213 1
+ 11208 11088
+ 1 11215
+ 11211 11099
+ 5 11217
= 11218 8
+ 11211 1
+ 11094 11122
= 11220 11221
spec 11184 11076 11185
spec 11222 11088 11223
refl 11216
law 11225
subst 11219 11215 11090 11224 11226
+ 11212 1
+ 5 11220
= 11228 11229
spec 22 11208 11195
spec 11230 11088 11231
subst 11214 11216 11091 11227 11232
* 1 11202
* 5 11202
+ 11234 11235
* 5 11205
* 17 11205
+ 11237 11238
= 11239 1
+ 11209 11235
+ 11212 11238
= 11242 11228
= 11238 1
* 5 51
* 5 11201
+ 11245 11246
* 17 51
* 17 11204
+ 11248 11249
= 11250 1
+ 5 11246
+ 17 11249
= 11253 25
+ 11093 1
* 17 11255
+ 11096 70
= 11256 11257
* 112 8
+ 148 423
= 11259 11260
all 11261
spec 74 5 1898
spec 11262 11074 11263
spec 11258 262 11264
refl 11252
law 11266
subst 11254 11246 11087 11265 11267
+ 1 11249
= 11250 11269
spec 53 5 1898
refl 11247
law 11272
subst 11270 11245 5 11271 11273
subst 11251 11252 11088 11268 11274
* 17 216
+ 11248 70
= 11276 11277
spec 11262 51 11263
spec 11278 11201 11279
subst 11244 11247 11088 11275 11280
refl 11241
law 11282
subst 11243 11235 11088 11281 11283
+ 1 11238
= 11239 11285
= 11237 1
* 1 11201
+ 52 11288
* 5 11204
+ 11245 11290
= 11291 1
+ 1 11288
+ 5 11290
= 11294 8
* 5 11255
+ 11094 59
= 11296 11297
spec 74 1 1898
spec 73 11074 11299
spec 11298 262 11300
refl 11293
law 11302
subst 11295 11288 11208 11301 11303
+ 1 11290
= 11291 11305
spec 53 1 1898
refl 11289
law 11308
subst 11306 52 1 11307 11309
subst 11292 11293 11209 11304 11310
* 5 216
+ 11245 59
= 11312 11313
spec 73 51 11299
spec 11314 11201 11315
subst 11287 11289 11209 11311 11316
refl 11236
law 11318
subst 11286 11234 11209 11317 11319
subst 11240 11241 11210 11284 11320
* 8016 1
+ 59 70
= 11322 11323
spec 80 1 1898
spec 79 5 11325
spec 11324 11202 11326
subst 11207 11236 11210 11321 11327
subst 11207 11210 11091 11233 11328
* 13 7717
* 8016 9338
= 11331 11322
= 9338 1
+ 11201 51
+ 11204 51
= 11335 1
+ 51 262
+ 11074 11337
+ 11093 216
+ 51 11255
= 11339 11340
+ 11134 8
+ 11134 1
+ 5 11343
= 11342 11344
all 11345
spec 34 11074 1898
spec 11346 51 11347
spec 11341 262 11348
+ 11074 4034
+ 627 51
+ 11093 11351
= 11352 11255
+ 1 627
= 3158 11354
spec 15 262 1898
spec 11355 51 11356
refl 11350
law 11358
subst 11353 4034 11337 11357 11359
+ 11204 1
+ 11093 3158
= 11361 11362
+ 11134 5
+ 11364 1
= 11365 11342
all 11366
spec 23 11074 1898
spec 11367 262 11368
spec 11363 51 11369
subst 11336 11350 11338 11360 11370
subst 11336 11338 11202 11349 11371
s 11201
= 1 11335
+ 11201 0
s 11375
+ 11204 0
s 11377
= 11378 193
add0 11201
law 11380
refl 11376
law 11382
subst 11379 11375 11201 11381 11383
addS 11201 0
law 11385
subst 11336 11376 11373 11384 11386
refl 11334
law 11388
subst 11374 11334 11373 11387 11389
= 9338 193
= 9337 1
* 4021 262
* 11337 627
= 11394 1
+ 262 11074
spec 11355 11074 11356
+ 7328 11074
* 51 627
+ 11399 11093
+ 1 11093
= 11400 11401
spec 56 262 1898
refl 11398
law 11404
subst 11402 7328 262 11403 11405
* 11337 1
* 262 1
+ 55 11408
= 11407 11409
+ 51 5
* 11411 1
+ 55 59
= 11412 11413
all 11414
spec 80 51 1898
spec 11415 127 11416
spec 11410 262 11417
subst 11395 11398 11396 11406 11418
subst 11395 11396 11201 11397 11419
* 1 627
= 9337 11421
= 678 1
= 1 4034
= 4034 1
= 3628 193
add0 127
law 11427
refl 2425
law 11429
subst 11426 2424 127 11428 11430
addS 127 0
law 11432
subst 11425 2425 676 11431 11433
refl 2419
law 11435
subst 11424 2419 676 11434 11436
subst 11423 2419 4021 4040 11437
refl 7716
law 11439
subst 11422 676 4021 11438 11440
subst 11392 11393 11201 11420 11441
refl 7717
law 11443
subst 11391 7716 11201 11442 11444
subst 11333 11373 11334 11390 11445
subst 11333 11334 11202 11372 11446
refl 11330
law 11448
subst 11332 7717 11202 11447 11449
= 11053 9343
spec 10614 1 10615
refl 11049
law 11453
subst 11451 8 13 11452 11454
subst 11200 11330 11203 11450 11455
subst 11200 11203 11091 11329 11456
refl 11050
law 11458
subst 11199 11049 11091 11457 11459
subst 11086 11092 11084 11198 11460
subst 11085 11050 11084 11461 11459
+ 11081 11209
+ 11097 127
+ 11096 11464
+ 17 11465
+ 11466 11212
= 11467 1
+ 11076 11080
+ 11075 11469
+ 1 11470
+ 5 11471
+ 11095 11465
+ 11094 11473
+ 5 11474
+ 17 11475
= 11476 1
+ 5 11470
+ 1 11478
+ 17 11474
+ 5 11480
= 11481 8
= 11480 1
+ 5 11469
+ 11075 11484
+ 17 11473
+ 11094 11486
= 11487 11115
+ 17 11122
+ 11095 25
= 11489 11490
+ 5 113
= 11150 11492
all 11493
spec 34 5 1898
spec 11494 11076 11495
spec 11491 11080 11496
refl 11485
law 11498
subst 11488 11484 11082 11497 11499
+ 17 11115
+ 11094 25
= 11501 11502
spec 11494 11075 11495
spec 11503 11469 11504
subst 11483 11485 11083 11500 11505
refl 11479
law 11507
subst 11482 11478 11083 11506 11508
spec 11494 1 11495
spec 32 11470 11510
subst 11477 11479 11084 11509 11511
+ 11080 11209
+ 5 11513
+ 11465 11212
+ 17 11515
= 11516 25
= 11515 1
+ 11076 11079
+ 11075 11519
+ 1 11520
+ 11077 11521
+ 11095 11464
+ 11094 11523
+ 5 11524
+ 11096 11525
= 11526 1
+ 11077 11520
+ 1 11528
+ 11096 11524
+ 5 11530
= 11531 8
= 11530 1
+ 11077 11519
+ 11075 11534
+ 11096 11523
+ 11094 11536
= 11537 11115
+ 11096 11122
+ 11096 1
+ 11095 11540
= 11539 11541
+ 11135 1
+ 5 11543
= 11138 11544
all 11545
spec 34 11077 1898
spec 11546 11076 11547
spec 11542 11079 11548
refl 11535
law 11550
subst 11538 11534 11469 11549 11551
+ 11096 11115
+ 11094 11540
= 11553 11554
spec 11546 11075 11547
spec 11555 11519 11556
subst 11533 11535 11470 11552 11557
refl 11529
law 11559
subst 11532 11528 11470 11558 11560
+ 11096 8
+ 5 11540
= 11562 11563
spec 11546 1 11547
spec 11564 11520 11565
subst 11527 11529 11471 11561 11566
+ 11079 11209
+ 11077 11568
+ 11464 11212
+ 11096 11570
= 11571 11540
= 11570 1
+ 11076 112
+ 11075 11574
+ 1 11575
+ 11078 11576
+ 11095 127
+ 11094 11578
+ 5 11579
+ 11097 11580
= 11581 1
+ 11078 11575
+ 1 11583
+ 11097 11579
+ 5 11585
= 11586 8
= 11585 1
+ 11078 11574
+ 11075 11589
+ 11097 11578
+ 11094 11591
= 11592 11115
+ 11097 11122
+ 11095 11131
= 11594 11595
* 112 634
+ 11597 8
+ 11597 1
+ 5 11599
= 11598 11600
all 11601
spec 34 11078 1898
spec 11602 11076 11603
spec 11596 112 11604
refl 11590
law 11606
subst 11593 11589 11519 11605 11607
+ 11097 11115
+ 11094 11131
= 11609 11610
spec 11602 11075 11603
spec 11611 11574 11612
subst 11588 11590 11520 11608 11613
refl 11584
law 11615
subst 11587 11583 11520 11614 11616
+ 11097 8
+ 5 11131
= 11618 11619
spec 11602 1 11603
spec 11620 11575 11621
subst 11582 11584 11521 11617 11622
+ 112 11209
+ 11078 11624
+ 127 11212
+ 11097 11626
= 11627 11131
= 11626 1
+ 112 11208
+ 1 11630
+ 127 11211
+ 5 11632
= 11633 8
= 11632 1
+ 112 11076
+ 11075 11636
+ 127 11095
+ 11094 11638
= 11639 11115
spec 2416 11076 2417
refl 11637
law 11642
subst 11640 11636 11574 11641 11643
+ 127 11115
+ 11094 128
= 11645 11646
+ 262 8
+ 5 2203
= 11648 11649
all 11650
spec 34 112 1898
spec 11651 11075 11652
spec 11647 11076 11653
subst 11635 11637 11575 11644 11654
refl 11631
law 11656
subst 11634 11630 11575 11655 11657
spec 11651 1 11652
spec 4028 11208 11659
subst 11629 11631 11576 11658 11660
refl 11625
law 11662
subst 11628 11624 11576 11661 11663
+ 11464 1
+ 11097 128
= 11665 11666
+ 11597 5
+ 11668 1
= 11669 11598
all 11670
spec 23 11078 1898
spec 11671 112 11672
spec 11667 11209 11673
subst 11573 11625 11577 11664 11674
subst 11573 11577 11521 11623 11675
refl 11569
law 11677
subst 11572 11568 11521 11676 11678
+ 11465 1
+ 11096 11665
= 11680 11681
spec 11140 11079 11141
spec 11682 11209 11683
subst 11518 11569 11522 11679 11684
subst 11518 11522 11471 11567 11685
refl 11514
law 11687
subst 11517 11513 11471 11686 11688
+ 11466 1
+ 17 11680
= 11690 11691
spec 11152 11080 11153
spec 11692 11209 11693
subst 11468 11514 11472 11689 11694
subst 11468 11472 11084 11512 11695
+ 11081 9897
+ 11466 11066
= 11698 11690
= 11066 1
* 11202 1
* 11205 5
= 11702 1
* 11201 1
+ 55 11704
* 11204 5
+ 217 11706
= 11707 1
+ 1 11704
+ 5 11706
= 11710 8
= 11706 1
* 11074 1
+ 11713 11408
* 11093 5
* 627 5
+ 11715 11716
= 11717 1
+ 11075 11408
+ 11094 11716
= 11720 11115
* 627 1
= 11722 11421
spec 66 262 1898
spec 11723 1 11724
refl 11719
law 11726
subst 11721 11408 11076 11725 11727
+ 1 11716
= 11717 11729
= 11715 1
* 127 11076
* 262 11095
= 11733 1
* 1 127
* 11735 262
* 11078 1
* 5 11408
= 11737 11738
spec 86 1 1898
spec 85 127 11740
spec 11739 262 11741
* 127 1
* 11743 262
* 262 5
* 11745 627
= 11746 11421
= 11408 11076
spec 66 127 1898
spec 11748 1 11749
refl 11744
law 11751
subst 11747 11743 11735 11750 11752
= 1 11746
* 11745 1
* 262 59
= 11755 11756
* 11716 1
* 627 59
= 11758 11759
all 11760
spec 86 127 1898
spec 11761 1 11762
spec 11757 262 11763
subst 11754 11744 11732 11764 11752
subst 11734 11744 11736 11753 11765
subst 11734 11736 11075 11742 11766
* 127 11408
* 262 11716
= 11769 11408
refl 11768
law 11771
subst 11770 11408 11076 11725 11772
* 11093 1
* 262 11722
= 11774 11775
spec 11761 262 11762
spec 11776 1 11777
subst 11731 11768 11732 11773 11778
subst 11731 11732 11075 11767 11779
refl 11714
law 11781
subst 11730 11713 11075 11780 11782
subst 11718 11719 11208 11728 11783
* 11204 1
+ 11774 11722
= 11785 11786
* 11364 1
* 11134 1
+ 11789 59
= 11788 11790
all 11791
spec 80 11074 1898
spec 11792 262 11793
spec 11787 1 11794
subst 11712 11714 11208 11784 11795
refl 11709
law 11797
subst 11711 11704 11208 11796 11798
+ 1 11706
= 11707 11800
spec 56 1 1898
refl 11705
law 11803
subst 11801 55 1 11802 11804
subst 11708 11709 11209 11799 11805
* 11205 1
+ 55 11785
= 11807 11808
spec 11415 11201 11416
spec 11809 1 11810
subst 11703 11705 11209 11806 11811
= 11066 64
subst 11813 7717 11202 11447 11069
subst 11700 11701 11209 11812 11814
refl 11697
law 11816
subst 11699 9897 11209 11815 11817
+ 1 11066
= 11072 11819
= 11063 1
= 11063 2415
= 11062 1
= 11062 70
refl 11056
law 11825
subst 11824 7717 11202 11447 11826
subst 11823 11235 11088 11281 11827
refl 11057
law 11829
subst 11822 11056 11088 11828 11830
subst 11821 11118 11081 11156 11831
+ 11057 9897
refl 11833
law 11834
subst 11820 11057 11081 11832 11835
subst 11073 11697 11463 11818 11836
subst 11073 11463 11084 11696 11837
subst 11073 11084 11050 11462 11838
subst 11065 9897 17 11071 11839
subst 11055 11057 627 11061 11840
mp 11051 11052 11841
intro 11842
mp 11048 1898 11843
intro 11844
gen 11845
mp 11043 1898 11846
intro 11847
dne 11848
mp 11040 1898 11849
intro 11850
gen 11851
mp 267 11035 11852
intro 11853
dne 11854
mp 594 11029 11855
intro 11856
intro 11857
intro 11858
gen 11859
gen 11860
gen 11861
gen 11862
gen 11863
mp 604 11022 11864
intro 11865
* 127 112
+ 11867 17
* 781 11868
+ 112 11869
= 11870 1
* 5 112
* 1 11872
* 17 112
* 1 11874
* 112 112
* 17 11876
* 1 11877
+ 17 11874
+ 5 11879
+ 11878 11880
+ 11875 11881
+ 11873 11882
+ 64 11883
* 5 11868
+ 11885 112
* 11886 676
+ 11887 17
= 1 11888
= 11888 1
+ 11878 11879
+ 11875 11891
+ 11873 11892
+ 64 11893
+ 11894 5
* 5 17
* 17 127
* 5 11897
* 112 127
* 5 11899
* 127 127
* 112 11901
* 5 11902
+ 112 11899
+ 11903 11904
+ 11900 11905
+ 11898 11906
+ 11896 11907
+ 11908 17
= 11909 1
+ 11893 5
+ 64 11911
+ 11907 17
+ 11896 11913
+ 11896 1
= 11914 11915
= 11913 1
+ 11892 5
+ 11873 11918
+ 11906 17
+ 11898 11920
+ 11898 1
= 11921 11922
= 11920 1
+ 11891 5
+ 11875 11925
+ 11905 17
+ 11900 11927
+ 11900 1
= 11928 11929
= 11927 1
+ 11879 5
+ 11878 11932
+ 11904 17
+ 11903 11934
+ 11903 1
= 11935 11936
= 11934 1
+ 5 11874
+ 17 11939
+ 112 25
+ 17 113
= 11941 11942
spec 4029 5 4030
spec 11943 11874 11944
+ 11874 5
+ 17 11946
+ 11899 17
+ 112 11948
= 11949 113
+ 11899 1
+ 1 11899
= 11951 11952
spec 15 11874 1898
spec 11953 5 11954
refl 11947
law 11956
subst 11950 11946 11939 11955 11957
+ 11904 1
+ 112 11951
= 11959 11960
spec 4049 11874 4050
spec 11961 5 11962
subst 11938 11947 11940 11958 11963
subst 11938 11940 11880 11945 11964
refl 11933
law 11966
subst 11937 11932 11880 11965 11967
+ 11905 1
+ 11903 11959
= 11969 11970
* 262 262
* 127 11972
* 17 11973
+ 11974 5
+ 11975 1
+ 11974 8
= 11976 11977
all 11978
spec 23 11878 1898
spec 11979 11879 11980
spec 11971 5 11981
subst 11931 11933 11881 11968 11982
refl 11926
law 11984
subst 11930 11925 11881 11983 11985
+ 11906 1
+ 11900 11969
= 11987 11988
* 17 11074
+ 11990 5
+ 11991 1
+ 11990 8
= 11992 11993
all 11994
spec 23 11875 1898
spec 11995 11891 11996
spec 11989 5 11997
subst 11924 11926 11882 11986 11998
refl 11919
law 12000
subst 11923 11918 11882 11999 12001
+ 11907 1
+ 11898 11987
= 12003 12004
* 112 262
* 17 12006
+ 12007 5
+ 12008 1
+ 12007 8
= 12009 12010
all 12011
spec 23 11873 1898
spec 12012 11892 12013
spec 12005 5 12014
subst 11917 11919 11883 12002 12015
refl 11912
law 12017
subst 11916 11911 11883 12016 12018
+ 11908 1
+ 11896 12003
= 12020 12021
+ 11946 1
+ 11874 8
= 12023 12024
all 12025
spec 23 64 1898
spec 12026 11893 12027
spec 12022 5 12028
subst 11910 11912 11884 12019 12029
= 11888 42
= 11887 1
+ 11875 17
+ 64 12033
* 12034 2411
+ 11900 112
+ 11896 12036
* 12037 4021
= 12038 1
+ 64 11873
+ 12040 11892
+ 11896 11898
+ 12042 1
+ 11896 11922
= 12043 12044
spec 12026 11873 12027
spec 12045 11892 12046
* 64 2411
* 12033 2411
+ 12048 12049
* 11896 4021
* 12036 4021
+ 12051 12052
= 12053 1
+ 12040 12049
+ 12042 12052
= 12056 12043
= 12052 1
+ 11875 11878
+ 12059 11879
+ 11900 11903
+ 12061 1
+ 11900 11936
= 12062 12063
spec 11995 11878 11996
spec 12064 11879 12065
* 11875 2411
* 17 2411
+ 12067 12068
* 11900 4021
* 112 4021
+ 12070 12071
= 12072 1
+ 12059 12068
+ 12061 12071
= 12075 12062
= 12071 1
+ 11248 11874
* 112 51
+ 12079 11899
= 12080 11952
spec 53 17 1898
refl 12078
law 12083
subst 12081 11248 17 12082 12084
* 112 216
+ 12079 423
= 12086 12087
* 127 8
* 127 5
+ 12090 11743
= 12089 12091
all 12092
spec 74 17 1898
spec 12093 51 12094
spec 12088 112 12095
subst 12077 12078 11879 12085 12096
refl 12074
law 12098
subst 12076 12068 11879 12097 12099
+ 1 12071
= 12072 12101
= 12070 1
* 11875 51
* 11875 112
+ 12104 12105
* 11900 51
* 11900 127
+ 12107 12108
= 12109 1
+ 11875 12105
+ 11900 12108
= 12112 11929
= 12108 1
* 11874 112
* 1 12115
* 11899 127
* 5 12117
= 12118 59
* 11899 1
* 112 11743
= 12120 12121
* 12090 1
* 127 59
= 12123 12124
all 12125
spec 86 17 1898
spec 12126 112 12127
spec 12122 112 12128
refl 12116
law 12130
subst 12119 12115 11877 12129 12131
* 11900 1
* 5 12120
= 12133 12134
spec 85 11874 11740
spec 12135 112 12136
subst 12114 12116 11878 12132 12137
refl 12111
law 12139
subst 12113 12105 11878 12138 12140
+ 1 12108
= 12109 12142
spec 53 11875 1898
refl 12106
law 12145
subst 12143 12104 11875 12144 12146
subst 12110 12111 12059 12141 12147
* 11900 216
+ 12107 12133
= 12149 12150
* 11990 8
* 11990 5
* 11990 1
+ 12153 12154
= 12152 12155
all 12156
spec 74 11875 1898
spec 12157 51 12158
spec 12151 112 12159
subst 12103 12106 12059 12148 12160
refl 12069
law 12162
subst 12102 12067 12059 12161 12163
subst 12073 12074 12060 12100 12164
* 12036 1
+ 12133 423
= 12166 12167
* 11991 1
+ 12154 59
= 12169 12170
all 12171
spec 80 11875 1898
spec 12172 17 12173
spec 12168 2411 12174
subst 12058 12069 12060 12165 12175
subst 12058 12060 11892 12066 12176
refl 12055
law 12178
subst 12057 12049 11892 12177 12179
+ 1 12052
= 12053 12181
= 12051 1
* 64 51
* 64 112
+ 12184 12185
* 11896 51
* 11896 127
+ 12187 12188
= 12189 1
+ 64 12185
+ 11896 12188
= 12192 11915
* 11896 1
* 5 70
= 12194 12195
spec 85 5 11740
spec 12196 112 12197
refl 12191
law 12199
subst 12193 12185 11873 12198 12200
+ 1 12188
= 12189 12202
spec 53 64 1898
refl 12186
law 12205
subst 12203 12184 64 12204 12206
subst 12190 12191 12040 12201 12207
* 11896 216
+ 12187 12194
= 12209 12210
* 11874 8
* 11874 5
* 11874 1
+ 12213 12214
= 12212 12215
all 12216
spec 74 64 1898
spec 12217 51 12218
spec 12211 112 12219
subst 12183 12186 12040 12208 12220
refl 12050
law 12222
subst 12182 12048 12040 12221 12223
subst 12054 12055 12041 12180 12224
* 12037 1
+ 12194 12166
= 12226 12227
* 11946 1
+ 12214 59
= 12229 12230
all 12231
spec 80 64 1898
spec 12232 12033 12233
spec 12228 2411 12234
subst 12039 12050 12041 12225 12235
subst 12039 12041 11894 12047 12236
* 12034 249
* 12037 676
= 12239 12226
refl 12238
law 12241
subst 12240 249 2411 2446 12242
* 1 676
= 11887 12244
= 11886 1
+ 64 11875
+ 12247 17
+ 11896 11900
+ 12249 1
+ 11896 11929
= 12250 12251
spec 12026 11875 12027
spec 12252 17 12253
= 11886 2486
= 11885 1
* 1 11939
* 5 25
+ 11896 59
= 12258 12259
spec 73 5 11299
spec 12260 11874 12261
= 11885 59
= 11868 1
= 11868 42
= 11743 11735
spec 66 112 1898
spec 12266 17 12267
refl 573
law 12269
subst 12265 479 11874 12268 12270
subst 12264 11946 11939 11955 12271
refl 576
law 12273
subst 12263 573 11939 12272 12274
subst 12256 12257 12247 12262 12275
refl 577
law 12277
subst 12255 576 12247 12276 12278
subst 12246 12248 12034 12254 12279
refl 578
law 12281
subst 12245 577 12034 12280 12282
subst 12032 12238 12035 12243 12283
subst 12032 12035 11894 12237 12284
refl 579
law 12286
subst 12031 578 11894 12285 12287
subst 11890 11895 11884 12030 12288
subst 11889 579 11884 12289 12287
+ 11878 11939
+ 11875 12291
+ 11873 12292
+ 64 12293
+ 17 12294
+ 17 11899
+ 11903 12296
+ 11900 12297
+ 11898 12298
+ 11896 12299
+ 112 12300
= 12301 1
+ 17 12293
+ 64 12303
+ 112 12299
+ 11896 12305
= 12306 11915
= 12305 1
+ 17 12292
+ 11873 12309
+ 112 12298
+ 11898 12311
= 12312 11922
= 12311 1
+ 17 12291
+ 11875 12315
+ 112 12297
+ 11900 12317
= 12318 11929
= 12317 1
+ 11878 11940
+ 112 12296
+ 11903 12322
= 12323 11936
refl 12321
law 12325
subst 12324 11940 11880 11945 12326
+ 112 11936
+ 11903 113
= 12328 12329
spec 4029 11878 4030
spec 12330 11939 12331
subst 12320 12321 11881 12327 12332
refl 12316
law 12334
subst 12319 12315 11881 12333 12335
+ 112 11929
+ 11900 113
= 12337 12338
spec 4029 11875 4030
spec 12339 12291 12340
subst 12314 12316 11882 12336 12341
refl 12310
law 12343
subst 12313 12309 11882 12342 12344
+ 112 11922
+ 11898 113
= 12346 12347
spec 4029 11873 4030
spec 12348 12292 12349
subst 12308 12310 11883 12345 12350
refl 12304
law 12352
subst 12307 12303 11883 12351 12353
+ 112 11915
+ 11896 113
= 12355 12356
spec 4029 64 4030
spec 12357 12293 12358
subst 12302 12304 11884 12354 12359
= 11870 113
= 11869 1
* 1 112
+ 1 12363
+ 51 12364
* 12365 11939
* 5 127
+ 5 12367
+ 51 12368
* 12369 12296
= 12370 1
+ 11873 12059
+ 64 12372
+ 11939 12373
+ 11898 12061
+ 11896 12375
+ 12296 12376
= 12377 1
+ 11878 11874
+ 11875 12379
+ 11873 12380
+ 64 12381
+ 5 12382
+ 11903 11899
+ 11900 12384
+ 11898 12385
+ 11896 12386
+ 17 12387
= 12388 1
+ 5 12381
+ 64 12390
+ 17 12386
+ 11896 12392
= 12393 11915
= 12392 1
+ 5 12380
+ 11873 12396
+ 17 12385
+ 11898 12398
= 12399 11922
= 12398 1
+ 5 12379
+ 11875 12402
+ 17 12384
+ 11900 12404
= 12405 11929
+ 17 11936
+ 11903 25
= 12407 12408
spec 11494 11878 11495
spec 12409 11874 12410
refl 12403
law 12412
subst 12406 12402 12291 12411 12413
+ 17 11929
+ 11900 25
= 12415 12416
spec 11494 11875 11495
spec 12417 12379 12418
subst 12401 12403 12292 12414 12419
refl 12397
law 12421
subst 12400 12396 12292 12420 12422
+ 17 11922
+ 11898 25
= 12424 12425
spec 11494 11873 11495
spec 12426 12380 12427
subst 12395 12397 12293 12423 12428
refl 12391
law 12430
subst 12394 12390 12293 12429 12431
+ 17 11915
+ 11896 25
= 12433 12434
spec 11494 64 11495
spec 12435 12381 12436
subst 12389 12391 12294 12432 12437
+ 11874 12373
+ 5 12439
+ 11899 12376
+ 17 12441
= 12442 25
= 12441 1
+ 11874 12372
+ 64 12445
+ 11899 12375
+ 11896 12447
= 12448 11915
= 12447 1
+ 11874 12059
+ 11873 12451
+ 11899 12061
+ 11898 12453
= 12454 11922
= 12453 1
+ 11874 11878
+ 11875 12457
+ 11899 11903
+ 11900 12459
= 12460 11929
spec 11953 11878 11954
refl 12458
law 12463
subst 12461 12457 12379 12462 12464
+ 11899 11929
+ 11900 11951
= 12466 12467
+ 11074 8
+ 11074 1
+ 5 12470
= 12469 12471
all 12472
spec 34 11874 1898
spec 12473 11875 12474
spec 12468 11878 12475
subst 12456 12458 12380 12465 12476
refl 12452
law 12478
subst 12455 12451 12380 12477 12479
+ 11899 11922
+ 11898 11951
= 12481 12482
spec 12473 11873 12474
spec 12483 12059 12484
subst 12450 12452 12381 12480 12485
refl 12446
law 12487
subst 12449 12445 12381 12486 12488
+ 11899 11915
+ 11896 11951
= 12490 12491
spec 12473 64 12474
spec 12492 12372 12493
subst 12444 12446 12382 12489 12494
refl 12440
law 12496
subst 12443 12439 12382 12495 12497
+ 12296 1
+ 17 11951
= 12499 12500
spec 11152 11874 11153
spec 12501 12373 12502
subst 12378 12440 12383 12498 12503
subst 12378 12383 12294 12438 12504
* 51 11939
* 12364 11939
+ 12506 12507
* 51 12296
* 12368 12296
+ 12509 12510
= 12511 1
+ 11939 12507
+ 12296 12510
= 12514 12499
= 12510 1
+ 11873 11878
+ 12247 12517
+ 11898 11903
+ 12249 12519
= 12520 1
+ 11875 12517
+ 64 12522
+ 11900 12519
+ 11896 12524
= 12525 11915
+ 11900 11922
+ 11898 11929
= 12527 12528
+ 11990 1
+ 5 12530
= 11993 12531
all 12532
spec 34 11875 1898
spec 12533 11873 12534
spec 12529 11878 12535
refl 12523
law 12537
subst 12526 12522 12372 12536 12538
spec 12252 12517 12253
subst 12521 12523 12373 12539 12540
* 12363 11939
+ 12257 12542
* 5 12296
* 12367 12296
+ 12544 12545
= 12546 1
+ 12247 12542
+ 12249 12545
= 12549 12250
= 12545 1
* 12363 5
* 12363 11874
+ 12552 12553
* 12367 17
* 12367 11899
+ 12555 12556
= 12557 1
+ 11873 12553
+ 11898 12556
= 12560 11922
= 12556 1
* 112 11874
* 1 12563
* 127 11899
* 5 12565
= 12566 59
= 12565 1
* 479 112
* 11867 127
= 12570 11735
refl 12569
law 12572
subst 12571 479 11874 12268 12573
= 1 12570
* 11867 1
* 127 423
= 12576 12577
all 11757
spec 86 112 1898
spec 12579 17 12580
spec 12578 112 12581
subst 12575 12569 12563 12582 12573
subst 12568 12569 12115 12574 12583
subst 12568 12115 11877 12129 12584
refl 12564
law 12586
subst 12567 12563 11877 12585 12587
* 12367 1
* 5 11743
= 12589 12590
spec 85 112 11740
spec 12591 11874 12592
subst 12562 12564 11878 12588 12593
refl 12559
law 12595
subst 12561 12553 11878 12594 12596
+ 1 12556
= 12557 12598
= 12555 1
* 1 148
* 5 146
= 12602 59
spec 12266 5 12267
refl 12601
law 12605
subst 12603 148 11872 12604 12606
spec 12591 5 12592
subst 12600 12601 11873 12607 12608
refl 12554
law 12610
subst 12599 12552 11873 12609 12611
subst 12558 12559 12517 12597 12612
* 12367 25
+ 12555 12589
= 12614 12615
* 17 262
* 12617 8
* 12617 5
* 12617 1
+ 12619 12620
= 12618 12621
all 12622
spec 74 12363 1898
spec 12623 5 12624
spec 12616 11874 12625
subst 12551 12554 12517 12613 12626
refl 12548
law 12628
subst 12550 12542 12517 12627 12629
+ 1 12545
= 12546 12631
refl 12543
law 12633
subst 12632 12257 12247 12262 12634
subst 12547 12548 12518 12630 12635
* 12368 1
+ 59 12589
= 12637 12638
spec 79 12363 11325
spec 12639 11939 12640
subst 12516 12543 12518 12636 12641
subst 12516 12518 12373 12541 12642
refl 12513
law 12644
subst 12515 12507 12373 12643 12645
+ 1 12510
= 12511 12647
= 12509 1
* 51 11874
+ 217 12650
* 51 11899
+ 6468 12652
= 12653 1
+ 5 12650
+ 17 12652
= 12656 25
spec 56 11874 1898
refl 12655
law 12659
subst 12657 12650 11874 12658 12660
+ 1 12652
= 12653 12662
spec 56 5 1898
refl 12651
law 12665
subst 12663 217 5 12664 12666
subst 12654 12655 11939 12661 12667
* 51 25
+ 6468 55
= 12669 12670
* 51 8
+ 217 55
= 12672 12673
all 12674
spec 74 51 1898
spec 12675 5 12676
spec 12671 11874 12677
subst 12649 12651 11939 12668 12678
refl 12508
law 12680
subst 12648 12506 11939 12679 12681
subst 12512 12513 12374 12646 12682
* 12369 1
+ 55 12637
= 12684 12685
spec 11415 12364 11416
spec 12686 11939 12687
subst 12371 12508 12374 12683 12688
subst 12371 12374 12294 12505 12689
* 12365 573
* 12369 11868
= 12692 12684
refl 12691
law 12694
subst 12693 573 11939 12272 12695
* 1 11868
= 11869 12697
= 781 1
+ 12364 51
+ 12368 51
= 12701 1
+ 51 12363
+ 1 12703
+ 5 216
+ 51 8
= 12705 12706
spec 34 1 1898
spec 33 51 12708
spec 12707 12363 12709
+ 12363 51
+ 1 12711
+ 12367 51
+ 5 12713
= 12714 8
+ 12367 1
+ 1 12367
= 12716 12717
spec 15 12363 1898
spec 12718 51 12719
refl 12712
law 12721
subst 12715 12711 12703 12720 12722
+ 12368 1
+ 5 12716
= 12724 12725
spec 22 12363 11195
spec 12726 51 12727
subst 12702 12712 12704 12723 12728
subst 12702 12704 12365 12710 12729
s 12364
= 1 12701
+ 12364 0
s 12733
+ 12368 0
s 12735
= 12736 193
add0 12364
law 12738
refl 12734
law 12740
subst 12737 12733 12364 12739 12741
addS 12364 0
law 12743
subst 12702 12734 12731 12742 12744
refl 12700
law 12746
subst 12732 12700 12731 12745 12747
= 781 193
= 683 1
* 2411 1
* 4021 5
= 12752 1
+ 55 423
+ 217 12090
= 12755 1
+ 1 423
+ 5 12090
= 12758 8
spec 12266 1 12267
refl 12757
law 12761
subst 12759 423 12363 12760 12762
+ 1 12090
= 12755 12764
refl 12754
law 12766
subst 12765 55 1 11802 12767
subst 12756 12757 12364 12763 12768
* 4021 1
+ 55 11743
= 12770 12771
spec 11415 112 11416
spec 12772 1 12773
subst 12753 12754 12364 12769 12774
= 683 64
refl 358
law 12777
subst 12776 249 2411 2446 12778
subst 12750 12751 12364 12775 12779
refl 572
law 12781
subst 12749 358 12364 12780 12782
subst 12699 12731 12700 12748 12783
subst 12699 12700 12365 12730 12784
refl 574
law 12786
subst 12698 572 12365 12785 12787
subst 12362 12691 12366 12696 12788
subst 12362 12366 12294 12690 12789
refl 575
law 12791
subst 12361 574 12294 12790 12792
subst 11871 12295 11884 12360 12793
subst 11871 11884 579 12290 12794
gen 12795
gen 12796
gen 12797
gen 12798
mp 584 11866 12799
intro 12800
imp 553 10639
all 12802
imp 12803 89
all 12804
imp 12805 89
imp 204 12806
all 12807
spec 12807 1 1898
spec 92 1 1898
mp 92 12809 12810
intro 12811
imp 357 10639
all 12813
imp 12814 89
all 12815
imp 12816 89
imp 509 12817
imp 12807 12818
all 12819
= 7 0
imp 12821 89
all 12822
imp 12823 89
imp 12824 562
all 12825
imp 12826 89
all 12827
imp 12828 89
imp 97 12829
ind 12807
* 6 112
s 12832
* 12833 1
* 373 0
s 12835
= 12834 12836
imp 12837 89
all 12838
imp 12839 89
imp 12824 12840
all 12841
spec 12827 0 1898
spec 181 1 1898
imp 97 186
imp 9213 12845
imp 108 1653
imp 2368 12847
all 12848
spec 125 193 1898
spec 12849 0 12850
spec 12846 1 12851
mp 12824 12852 1898
mp 97 12853 4203
mp 180 12844 12854
intro 12855
dne 12856
intro 12857
gen 12858
mp 12842 12843 12859
intro 12860
intro 12861
mp 12830 12831 12862
spec 9856 5 9857
mp 102 12864 9859
mp 509 12865 1898
mp 204 1898 12866
= 7 676
imp 12868 89
all 12869
imp 12870 89
* 9338 17
s 12872
= 10649 12873
imp 12874 89
all 12875
imp 12876 89
imp 12871 12877
all 12878
imp 12879 89
all 12880
imp 12881 89
* 514 5
= 12883 10829
imp 12884 89
all 12885
imp 12886 89
imp 12887 89
all 12888
= 113 112
imp 12890 89
all 12891
imp 12892 89
* 629 5
= 12894 10840
imp 12895 89
all 12896
imp 12897 89
imp 12898 89
all 12899
imp 12900 89
imp 2280 12901
imp 2493 12902
imp 9336 12903
imp 9329 12904
imp 1704 9386
imp 414 12906
all 12907
* 800 5
s 10865
= 12909 12910
imp 12911 89
all 12912
imp 12913 89
imp 12914 89
all 12915
imp 12916 89
imp 509 12917
imp 1864 12918
imp 12908 12919
imp 9382 12920
all 12921
= 216 634
imp 12923 89
all 12924
imp 12925 89
= 59 805
imp 12927 89
all 12928
imp 12929 89
imp 494 12930
imp 414 12931
all 12932
* 833 5
* 7017 1
s 12935
= 12934 12936
imp 12937 89
all 12938
imp 12939 89
imp 12940 89
all 12941
imp 12942 89
imp 509 12943
imp 505 12944
imp 12933 12945
imp 12926 12946
all 12947
all 12948
spec 530 112 1898
spec 12949 17 12950
spec 12922 17 12951
spec 12905 5 12952
mp 490 12953 1898
mp 501 12954 1898
spec 92 17 1898
mp 12893 12955 12956
mp 855 12957 1898
= 7 678
imp 12959 89
all 12960
imp 12961 89
* 10958 17
s 12963
= 10990 12964
imp 12965 89
all 12966
imp 12967 89
imp 12962 12968
all 12969
imp 12970 89
all 12971
imp 12972 89
= 7 1143
imp 12974 89
all 12975
imp 12976 89
* 9606 1
* 9637 17
s 12979
= 12978 12980
imp 12981 89
all 12982
imp 12983 89
imp 12977 12984
all 12985
imp 12986 89
all 12987
imp 12988 89
* 127 12964
+ 12990 17
* 10958 12991
s 12992
= 10990 12993
imp 12994 89
all 12995
imp 12996 89
imp 12962 12997
all 12998
* 17 10829
+ 13000 1
spec 12987 13001 1898
* 833 1
= 13003 5
imp 13004 89
all 13005
imp 13006 89
s 11066
* 10698 13008
* 112 13008
+ 13010 5
* 9338 13011
s 13012
= 1 12993
* 10958 1
s 13015
* 127 13016
+ 13017 1
* 10958 13018
s 13019
* 10960 13016
= 13020 13021
* 9637 1
s 13023
* 5 13024
+ 13025 1
* 9637 13026
s 13027
* 9637 5
s 13029
* 13030 13024
= 13028 13031
all 13032
spec 541 9338 1898
spec 13033 112 13034
spec 13022 5 13035
refl 13013
law 13037
subst 13014 13013 13009 13036 13038
imp 4905 89
* 10960 12964
= 10990 13041
imp 13042 89
all 13043
imp 13044 89
* 9637 262
s 13046
= 13003 13047
imp 13048 89
all 13049
imp 13050 89
* 13047 5
= 13003 13052
imp 13053 89
all 13054
imp 13055 89
imp 13051 13056
= 10910 17
imp 13058 89
all 13059
imp 13060 89
= 10910 69
imp 13062 89
all 13063
imp 13064 89
imp 13061 13065
all 13066
* 193 627
s 13068
spec 434 13069 1898
spec 13067 10698 13070
spec 13057 13008 13071
= 7 262
imp 13073 89
all 13074
imp 13075 89
= 12978 13047
imp 13077 89
all 13078
imp 13079 89
imp 10987 13080
spec 13081 1 1898
spec 209 127 10591
spec 437 1 1898
spec 436 127 13084
mp 12962 13085 1898
mp 1566 13083 13086
mp 13040 13087 1898
mp 13076 13082 13088
mp 10994 13072 13089
mp 13045 1898 13090
intro 13091
* 9637 112
s 13093
* 13047 13094
= 12978 13095
imp 13096 89
all 13097
imp 13098 89
subst 2953 1 127 1898 2957
* 1143 805
s 13101
* 13102 1
= 13103 5
imp 13104 89
all 13105
imp 13106 89
* 13008 10698
= 1 13041
* 10960 1
* 1 10960
= 13110 13111
spec 66 10698 1898
spec 13112 13008 13113
refl 13009
law 13115
subst 13109 13009 13108 13114 13116
* 6968 1
= 13118 12964
imp 13119 89
all 13120
imp 13121 89
= 13103 13094
imp 13123 89
all 13124
imp 13125 89
* 13094 5
= 13103 13127
imp 13128 89
all 13129
imp 13130 89
imp 13126 13131
* 873 838
s 13133
* 13134 1
= 13135 17
imp 13136 89
all 13137
imp 13138 89
= 13135 69
imp 13140 89
all 13141
imp 13142 89
imp 13139 13143
all 13144
spec 434 6916 1898
spec 13145 13008 13146
spec 13132 10698 13147
* 6916 17
= 13149 13008
spec 13120 17 1898
mp 13150 13151 1898
intro 13152
mp 13122 13148 13153
subst 13107 13108 13009 13117 13154
subst 13099 127 1 13100 13155
mp 13045 1898 13156
intro 13157
mp 13040 13092 13158
intro 13159
dne 13160
subst 13007 13009 13013 13039 13161
intro 13162
gen 13163
mp 12999 13002 13164
intro 13165
mp 12989 1898 13166
intro 13167
gen 13168
mp 12886 1898 13169
intro 13170
dne 13171
mp 12973 1898 13172
intro 13173
gen 13174
mp 12889 12958 13175
intro 13176
dne 13177
mp 12882 1898 13178
intro 13179
gen 13180
mp 12805 12867 13181
intro 13182
dne 13183
intro 13184
intro 13185
gen 13186
mp 12820 12863 13187
mp 12808 12812 13188
intro 13189
intro 13190
gen 13191
gen 13192
mp 571 12801 13193
intro 13194
s 148
* 17 13196
+ 13197 5
* 112 13198
s 13199
= 13200 1
* 17 17
* 5 13202
* 1 13203
* 1 17
+ 13205 11896
+ 13204 13206
+ 51 13207
s 479
* 13209 13196
= 1 13210
= 13210 1
+ 51 11896
+ 51 13205
* 13213 13214
+ 51 11874
+ 51 11872
* 13216 13217
= 13218 1
+ 13204 11896
+ 13214 13220
* 5 11877
+ 13222 11874
+ 13217 13223
= 13224 1
+ 13205 13220
+ 51 13226
+ 11872 13223
+ 51 13228
= 13229 216
+ 13222 1
+ 11872 13231
+ 11872 1
+ 13222 13233
= 13232 13234
+ 11897 8
+ 11897 1
+ 5 13237
= 13236 13238
all 13239
spec 34 13205 1898
spec 13240 13204 13241
spec 13235 11896 13242
refl 13227
law 13244
subst 13230 13226 13207 13243 13245
+ 13217 1
+ 51 13233
= 13247 13248
+ 11411 1
= 13250 12706
all 13251
spec 23 51 1898
spec 13252 13205 13253
spec 13249 13220 13254
subst 13225 13227 13208 13246 13255
* 51 13214
* 11896 13214
+ 13257 13258
* 51 13217
* 11874 13217
+ 13260 13261
= 13262 1
+ 13214 13258
+ 13217 13261
= 13265 13247
= 13261 1
+ 11896 13204
+ 11874 1
+ 1 11874
= 13269 13270
spec 15 11896 1898
spec 13271 13204 13272
* 11896 13205
+ 12187 13274
* 11874 51
* 11874 11872
+ 13276 13277
= 13278 1
+ 11896 13274
+ 11874 13277
= 13281 13269
= 13277 1
* 1 13202
* 5 13284
* 5 11876
* 17 13286
= 13287 1
* 64 13202
spec 12196 13202 12197
* 59 13202
* 69 11876
* 1 11876
= 13292 13293
= 70 13205
spec 66 5 1898
spec 13295 1 13296
refl 13291
law 13298
subst 13294 59 64 13297 13299
= 1 13292
* 148 1
* 112 59
= 13302 13303
all 13304
spec 86 5 1898
spec 13305 1 13306
spec 84 13202 13307
subst 13301 13291 13285 13308 13299
subst 13288 13291 13289 13300 13309
subst 13288 13289 13204 13290 13310
* 17 13205
* 5 13312
* 112 11872
* 17 13314
= 13315 70
= 13314 1
* 13205 17
* 11872 1
* 5 423
= 13319 13320
spec 85 17 11740
spec 13321 17 13322
* 70 17
* 148 112
= 13325 12363
= 423 12363
spec 66 17 1898
spec 13327 1 13328
refl 13324
law 13330
subst 13326 70 13205 13329 13331
= 1 13325
spec 12126 1 12127
spec 13304 17 13334
subst 13333 13324 13312 13335 13331
subst 13317 13324 13318 13332 13336
subst 13317 13318 13284 13323 13337
refl 13313
law 13339
subst 13316 13312 13284 13338 13340
* 17 423
= 12214 13342
spec 13305 17 13306
spec 13343 13205 13344
subst 13283 13313 13285 13341 13345
subst 13283 13285 13204 13311 13346
refl 13280
law 13348
subst 13282 13274 13204 13347 13349
+ 1 13277
= 13278 13351
spec 53 11896 1898
refl 13275
law 13354
subst 13352 12187 11896 13353 13355
subst 13279 13280 13268 13350 13356
* 11874 216
+ 13276 12214
= 13358 13359
* 11899 8
* 11899 5
+ 13362 12120
= 13361 13363
all 13364
spec 74 11896 1898
spec 13365 51 13366
spec 13360 13205 13367
subst 13267 13275 13268 13357 13368
subst 13267 13268 13220 13273 13369
refl 13264
law 13371
subst 13266 13258 13220 13370 13372
+ 1 13261
= 13262 13374
= 13260 1
* 51 51
* 51 13205
+ 13377 13378
* 51 11872
+ 13377 13380
= 13381 1
+ 51 13378
+ 51 13380
= 13384 216
spec 56 13205 1898
refl 13383
law 13387
subst 13385 13378 13205 13386 13388
+ 1 13380
= 13381 13390
spec 56 51 1898
refl 13379
law 13393
subst 13391 13377 51 13392 13394
subst 13382 13383 13214 13389 13395
* 51 216
+ 13377 55
= 13397 13398
spec 12675 51 12676
spec 13399 13205 13400
subst 13376 13379 13214 13396 13401
refl 13259
law 13403
subst 13375 13257 13214 13402 13404
subst 13263 13264 13221 13373 13405
* 13216 1
+ 55 12214
= 13407 13408
spec 11415 11896 11416
spec 13409 13214 13410
subst 13219 13259 13221 13406 13411
subst 13219 13221 13208 13256 13412
* 13213 532
* 13216 13196
= 13415 13407
= 13196 1
+ 13205 51
+ 1 11872
= 13233 13419
spec 15 13205 1898
spec 13420 51 13421
s 13205
+ 11872 51
= 1 13424
= 13424 1
+ 13205 0
s 13427
+ 11872 0
s 13429
= 13430 193
add0 13205
law 13432
refl 13428
law 13434
subst 13431 13427 13205 13433 13435
addS 13205 0
law 13437
subst 13426 13428 13423 13436 13438
refl 13418
law 13440
subst 13425 13418 13423 13439 13441
= 13196 193
refl 532
law 13444
subst 13443 70 13205 13329 13445
subst 13417 13423 13418 13442 13446
subst 13417 13418 13214 13422 13447
refl 13414
law 13449
subst 13416 532 13214 13448 13450
* 1 13196
= 13210 13452
= 13209 1
+ 11896 51
spec 13271 51 13272
s 11896
+ 11874 51
= 1 13458
= 13458 1
+ 11896 0
s 13461
+ 11874 0
s 13463
= 13464 193
add0 11896
law 13466
refl 13462
law 13468
subst 13465 13461 11896 13467 13469
addS 11896 0
law 13471
subst 13460 13462 13457 13470 13472
refl 13455
law 13474
subst 13459 13455 13457 13473 13475
= 13209 193
spec 13327 5 13328
refl 537
law 13479
subst 13477 69 11896 13478 13480
subst 13454 13457 13455 13476 13481
subst 13454 13455 13213 13456 13482
refl 538
law 13484
subst 13453 537 13213 13483 13485
subst 13212 13414 13215 13451 13486
subst 13212 13215 13208 13413 13487
subst 13211 538 13208 13488 13485
+ 13207 51
+ 11872 11874
+ 13222 13491
+ 13492 51
= 13493 1
+ 51 13206
+ 13204 13495
+ 13222 216
+ 51 13231
= 13497 13498
* 17 11902
+ 13500 8
+ 13500 1
+ 5 13502
= 13501 13503
all 13504
spec 34 13204 1898
spec 13505 51 13506
spec 13499 13206 13507
+ 13206 51
+ 13204 13509
+ 13491 51
+ 13222 13511
= 13512 13231
= 13511 1
+ 13205 13213
+ 11872 216
= 13516 13248
spec 13240 51 13241
spec 13517 11896 13518
+ 13205 13455
+ 11872 13458
= 13521 13233
refl 13520
law 13523
subst 13522 13455 13213 13456 13524
+ 13491 1
+ 11872 13269
= 13526 13527
+ 11897 5
+ 13529 1
= 13530 13236
all 13531
spec 23 13205 1898
spec 13532 11896 13533
spec 13528 51 13534
subst 13514 13520 13515 13525 13535
subst 13514 13515 13495 13519 13536
refl 13510
law 13538
subst 13513 13509 13495 13537 13539
+ 13492 1
+ 13222 13526
= 13541 13542
+ 13500 5
+ 13544 1
= 13545 13501
all 13546
spec 23 13204 1898
spec 13547 13206 13548
spec 13543 51 13549
subst 13494 13510 13496 13540 13550
subst 13494 13496 13208 13508 13551
s 13207
= 1 13493
+ 13207 0
s 13555
+ 13492 0
s 13557
= 13558 193
add0 13207
law 13560
refl 13556
law 13562
subst 13559 13555 13207 13561 13563
addS 13207 0
law 13565
subst 13494 13556 13553 13564 13566
refl 13490
law 13568
subst 13554 13490 13553 13567 13569
= 13200 193
= 13199 1
* 1 11896
+ 13573 5
+ 1 13574
* 17 13575
* 5 11874
+ 13577 17
+ 5 13578
* 112 13579
= 13580 1
* 17 13574
+ 70 13582
* 112 13578
+ 148 13584
= 13585 1
+ 13205 13582
+ 11872 13584
= 13588 13233
= 13584 1
* 17 13573
+ 13591 69
* 112 13577
+ 13593 479
= 13594 1
+ 13204 69
+ 13222 479
= 13597 13231
refl 13596
law 13599
subst 13598 69 11896 13478 13600
+ 1 479
= 13594 13602
= 13593 1
* 17 11896
* 1 13605
* 5 12563
= 13607 59
= 12563 1
* 11896 17
spec 13343 17 13344
* 69 17
= 12569 12363
refl 13612
law 13614
subst 13613 69 11896 13478 13615
= 1 12569
* 479 1
* 112 70
= 13618 13619
spec 12126 5 12127
spec 13620 17 13621
subst 13617 13612 13605 13622 13615
subst 13609 13612 13610 13616 13623
subst 13609 13610 13203 13611 13624
refl 13606
law 13626
subst 13608 13605 13203 13625 13627
* 13205 11896
spec 13321 11896 13322
* 70 11896
* 148 11874
= 13632 11875
refl 13631
law 13634
subst 13633 70 13205 13329 13635
= 1 13632
spec 13304 11896 13334
subst 13637 13631 13591 13638 13635
subst 13604 13631 13629 13636 13639
subst 13604 13629 13606 13630 13640
subst 13604 13606 13204 13628 13641
refl 13592
law 13643
subst 13603 13591 13204 13642 13644
subst 13595 13596 13220 13601 13645
+ 13577 1
* 112 13647
+ 13593 423
= 13648 13649
spec 12093 13573 12094
spec 13650 5 13651
subst 13590 13592 13220 13646 13652
refl 13587
law 13654
subst 13589 13582 13220 13653 13655
+ 1 13584
= 13585 13657
refl 13583
law 13659
subst 13658 70 13205 13329 13660
subst 13586 13587 13226 13656 13661
spec 12093 1 12094
spec 11261 13574 13663
subst 13581 13583 13226 13662 13664
subst 13581 13226 13207 13243 13665
= 13199 423
= 13198 1
+ 13574 1
+ 13578 5
= 13670 1
+ 13573 13
+ 13577 8
+ 5 13647
= 13673 13674
* 17 11899
+ 13676 8
+ 13676 1
+ 5 13678
= 13677 13679
all 13680
spec 34 13573 1898
spec 13681 1 13682
spec 13675 5 13683
+ 13573 8
+ 13577 18
= 13686 13647
refl 13685
law 13688
subst 13687 8 13 11452 13689
+ 13578 1
+ 13577 25
= 13691 13692
+ 13676 5
+ 13694 1
= 13695 13677
all 13696
spec 23 13573 1898
spec 13697 5 13698
spec 13693 1 13699
subst 13671 13685 13672 13690 13700
subst 13671 13672 13575 13684 13701
= 13198 13
= 13197 1
* 5 13214
* 17 13217
= 13706 1
+ 5 13573
spec 10614 13573 10615
* 5 13205
+ 11245 13710
* 17 11872
+ 11248 13712
= 13713 1
+ 5 13710
+ 17 13712
= 13716 25
= 13712 1
* 64 17
spec 12196 17 12197
* 59 17
* 69 112
= 13722 12363
refl 13721
law 13724
subst 13723 59 64 13297 13725
= 1 13722
spec 84 17 13307
subst 13727 13721 13710 13728 13725
subst 13718 13721 13719 13726 13729
subst 13718 13719 13573 13720 13730
refl 13715
law 13732
subst 13717 13710 13573 13731 13733
+ 1 13712
= 13713 13735
refl 13711
law 13737
subst 13736 11245 5 11271 13738
subst 13714 13715 13708 13734 13739
spec 11278 13205 11279
subst 13707 13711 13708 13740 13741
subst 13707 13708 13574 13709 13742
= 13197 70
refl 533
law 13745
subst 13744 532 13214 13448 13746
subst 13704 13705 13574 13743 13747
refl 534
law 13749
subst 13703 533 13574 13748 13750
subst 13668 13669 13575 13702 13751
refl 535
law 13753
subst 13667 534 13575 13752 13754
subst 13572 13576 13207 13666 13755
refl 536
law 13757
subst 13571 535 13207 13756 13758
subst 13201 13553 13490 13570 13759
subst 13201 13490 13208 13552 13760
subst 13201 13208 538 13489 13761
gen 13762
gen 13763
gen 13764
mp 542 13195 13765
intro 13766
* 5557 5
* 6916 1
s 13769
= 13768 13770
imp 13771 89
all 13772
imp 13773 89
imp 13774 89
all 13775
imp 13776 89
= 58 262
imp 13778 89
all 13779
spec 9335 193 1898
spec 329 1 1898
mp 329 13781 13782
imp 750 186
imp 9175 13784
spec 12849 17 12850
spec 13785 112 13786
+ 193 5
= 13788 17
spec 551 5 1898
+ 6 17
= 13791 1
+ 51 13
+ 168 5
= 1 13794
= 13794 1
+ 4081 5
= 13797 1
+ 51 18
= 13799 216
refl 12706
law 13801
subst 13800 8 13 11452 13802
+ 4081 1
+ 51 25
= 13804 13805
spec 13252 5 13253
spec 13806 1 13807
subst 13798 12706 13793 13803 13808
= 13794 13
spec 10614 51 10615
= 1 2080
= 2080 1
= 4109 193
add0 5
law 13815
refl 2117
law 13817
subst 13814 2116 5 13816 13818
addS 5 0
law 13820
subst 13813 2117 6 13819 13821
refl 1622
law 13823
subst 13812 1622 6 13822 13824
subst 2063 1622 11411 13811 13825
refl 7
law 13827
subst 13810 6 11411 13826 13828
subst 13796 13250 13793 13809 13829
subst 13795 7 13793 13830 13828
+ 216 5
spec 13252 1 13253
spec 13251 5 13833
= 13791 42
refl 13788
law 13836
subst 13835 193 216 2130 13837
subst 13792 13832 13793 13834 13838
subst 13792 13793 7 13831 13839
subst 13792 7 17 1898 13840
mp 13789 13790 13841
intro 13842
mp 553 13787 13843
mp 1759 13844 1898
mp 2280 13783 13845
* 5640 5
s 13118
= 13847 13848
imp 13849 89
all 13850
imp 13851 89
imp 13852 89
all 13853
imp 13854 89
* 5557 1
* 5556 5556
* 5556 13857
s 13858
= 13856 13859
imp 13860 89
all 13861
= 216 5556
imp 13863 89
all 13864
imp 13865 89
spec 477 510 1898
= 216 683
imp 13868 89
all 13869
imp 13870 89
imp 414 13871
imp 10777 13872
spec 421 168 1898
spec 13873 262 13874
mp 2318 13875 10808
mp 9382 13876 1898
mp 13866 13867 13877
* 5694 5
s 13103
= 13879 13880
imp 13881 89
all 13882
imp 13883 89
imp 13884 89
all 13885
imp 13886 89
* 676 17
* 676 5639
* 13888 13889
+ 13890 5
* 5640 13891
= 13892 13848
imp 13893 89
all 13894
imp 13895 89
* 249 5556
* 2768 13897
+ 13898 1
spec 13885 13899 1898
* 5557 13899
* 6916 13898
s 13902
= 13901 13903
spec 13894 13898 1898
= 13892 1
* 5557 13898
+ 13907 13856
* 5640 13890
+ 13909 13847
= 13910 1
+ 13907 13859
* 5639 5639
* 5639 13913
s 13914
+ 13909 13915
= 13916 1
* 628 13898
s 13918
+ 13907 13919
* 7512 13890
s 13921
+ 13909 13922
= 13923 1
+ 5557 628
* 13925 13898
s 13926
+ 5640 7512
* 13928 13890
s 13929
* 1 13890
s 13931
= 13930 13932
= 1 6968
= 6968 1
+ 249 168
* 13936 627
s 13937
+ 676 249
* 13939 634
s 13940
= 13941 1
+ 5556 628
s 13943
= 1 13928
+ 5640 1
+ 5639 1
s 13947
= 13946 13948
spec 11 5556 1898
spec 13949 628 13950
refl 13925
law 13952
subst 13945 13925 13944 13951 13953
= 13941 193
* 13939 1
+ 686 358
= 13956 13957
+ 678 5
* 13959 1
+ 10067 59
= 13960 13961
all 13962
spec 80 249 1898
spec 13963 168 13964
spec 13958 627 13965
refl 13938
law 13967
subst 13955 13937 13943 13966 13968
subst 13942 13944 13925 13954 13969
* 1 634
s 13971
= 6968 13972
+ 249 17
s 13974
= 1 13939
addS 249 17
law 13977
refl 13936
law 13979
subst 13976 13936 13975 13978 13980
+ 676 112
= 1 13982
refl 13974
law 13984
subst 13983 13974 127 1898 13985
subst 2828 127 13974 13986 2830
subst 11423 13975 13936 13981 13987
refl 6916
law 13989
subst 13973 676 13936 13988 13990
subst 13935 13938 13925 13970 13991
subst 13934 6916 13925 13992 13990
refl 13927
law 13994
subst 13933 13925 6916 13993 13995
+ 13907 13918
s 13997
+ 13909 13921
s 13999
= 14000 193
= 1 13929
* 13928 1
* 5640 1
* 7512 1
+ 14004 14005
= 14003 14006
+ 5694 5
* 14008 1
* 5694 1
+ 14010 59
= 14009 14011
all 14012
spec 80 5557 1898
spec 14013 628 14014
spec 14007 13898 14015
refl 13926
law 14017
subst 14002 13926 13997 14016 14018
refl 13998
law 14020
subst 14001 13997 13926 14019 14021
addS 13907 13918
law 14023
subst 13924 13998 13927 14022 14024
subst 13924 13927 13903 13996 14025
+ 13909 193
= 13916 14027
= 1 13921
= 13921 1
* 168 2768
* 627 13897
* 14031 14032
* 634 13889
* 1 14034
= 14035 13914
* 249 13888
= 1 14037
= 14037 1
* 168 5
* 249 14040
* 249 17
* 676 14042
= 14043 686
refl 14041
law 14045
subst 14044 14040 627 1898 14046
+ 13577 11872
+ 11896 14048
+ 5 14049
= 1 14043
= 14043 1
+ 5 11896
* 2411 14053
* 4021 11879
= 14055 1
+ 14053 14048
+ 11879 1
+ 17 13269
= 14058 14059
spec 11152 11896 11153
spec 14060 14048 14061
* 51 14053
* 112 14053
+ 14063 14064
* 51 11879
* 127 11879
+ 14066 14067
= 14068 1
+ 14053 14064
+ 11879 14067
= 14071 14058
= 14067 1
+ 11872 13577
+ 1 11897
= 13237 14075
spec 15 11872 1898
spec 14076 13577 14077
* 112 11896
+ 148 14079
* 127 11874
+ 146 14081
= 14082 1
+ 11872 14079
+ 11897 14081
= 14085 13237
= 14081 1
* 5 479
* 17 11867
= 14089 70
refl 14088
law 14091
subst 14090 479 11874 12268 14092
* 11872 17
* 11897 1
* 17 11743
= 14095 14096
spec 13305 112 13306
spec 14097 17 14098
* 148 17
* 146 112
= 14101 12363
refl 14100
law 14103
subst 14102 148 11872 12604 14104
= 1 14101
* 146 1
* 127 70
= 14107 14108
spec 12579 5 12580
spec 14109 17 14110
subst 14106 14100 14079 14111 14104
subst 14087 14100 14094 14105 14112
subst 14087 14094 14088 14099 14113
subst 14087 14088 13577 14093 14114
refl 14084
law 14116
subst 14086 14079 13577 14115 14117
+ 1 14081
= 14082 14119
refl 14080
law 14121
subst 14120 148 11872 12604 14122
subst 14083 14084 14074 14118 14123
* 127 25
+ 146 11743
= 14125 14126
* 262 8
+ 11745 11408
= 14128 14129
all 14130
spec 74 112 1898
spec 14131 5 14132
spec 14127 11896 14133
subst 14073 14080 14074 14124 14134
subst 14073 14074 14048 14078 14135
refl 14070
law 14137
subst 14072 14064 14048 14136 14138
+ 1 14067
= 14068 14140
= 14066 1
* 51 11896
+ 217 14143
+ 6468 12650
= 14145 1
+ 5 14143
+ 17 12650
= 14148 25
spec 56 11896 1898
refl 14147
law 14151
subst 14149 14143 11896 14150 14152
+ 1 12650
= 14145 14154
refl 14144
law 14156
subst 14155 217 5 12664 14157
subst 14146 14147 14053 14153 14158
spec 12671 11896 12677
subst 14142 14144 14053 14159 14160
refl 14065
law 14162
subst 14141 14063 14053 14161 14163
subst 14069 14070 14057 14139 14164
spec 12772 14053 12773
subst 14056 14065 14057 14165 14166
subst 14056 14057 14050 14062 14167
* 2411 14040
* 4021 14042
= 14170 12770
= 14042 1
* 4081 5
* 2411 17
= 14174 1
+ 217 69
+ 6468 479
= 14177 1
+ 5 69
+ 17 479
= 14180 25
refl 14179
law 14182
subst 14181 69 11896 13478 14183
= 14177 13602
refl 14176
law 14186
subst 14185 217 5 12664 14187
subst 14178 14179 14053 14184 14188
= 12751 12754
spec 11415 17 11416
spec 14190 5 14191
subst 14175 14176 14053 14189 14192
= 14042 13205
refl 14040
law 14195
subst 14194 168 4081 4120 14196
subst 14172 14173 14053 14193 14197
refl 14169
law 14199
subst 14171 14040 14053 14198 14200
* 1 14042
= 14043 14202
subst 14203 249 2411 2446 14046
subst 14052 14169 14054 14201 14204
subst 14052 14054 14050 14168 14205
subst 14051 14041 14050 14206 14046
+ 5 11872
* 4081 14208
+ 17 11897
* 2411 14210
= 14211 1
+ 11896 13577
+ 14208 14213
+ 11874 13676
+ 14210 14215
= 14216 1
+ 11872 14213
+ 5 14218
+ 11897 14215
+ 17 14220
= 14221 25
= 14220 1
+ 11896 14074
+ 11897 13676
+ 11874 14225
= 14226 13269
refl 14224
law 14228
subst 14227 14074 14048 14078 14229
+ 11897 13269
+ 11874 13237
= 14231 14232
+ 12006 8
+ 12006 1
+ 5 14235
= 14234 14236
all 14237
spec 34 11872 1898
spec 14238 11896 14239
spec 14233 13577 14240
subst 14223 14224 14049 14230 14241
refl 14219
law 14243
subst 14222 14218 14049 14242 14244
+ 14210 1
+ 17 13237
= 14246 14247
spec 11152 11872 11153
spec 14248 14213 14249
subst 14217 14219 14050 14245 14250
* 51 14208
* 17 14208
+ 14252 14253
* 51 14210
* 112 14210
+ 14255 14256
= 14257 1
+ 14208 14253
+ 14210 14256
= 14260 14246
= 14256 1
+ 69 13712
* 112 11897
+ 479 14264
= 14265 1
+ 11896 13712
+ 11874 14264
= 14268 13269
= 14264 1
* 11896 112
spec 13343 112 13344
* 479 127
= 14273 11735
refl 13722
law 14275
subst 14274 69 11896 13478 14276
= 1 14273
spec 13620 112 13621
subst 14278 13722 13712 14279 14276
subst 14270 13722 14271 14277 14280
subst 14270 14271 13577 14272 14281
refl 14267
law 14283
subst 14269 13712 13577 14282 14284
+ 1 14264
= 14265 14286
refl 14263
law 14288
subst 14287 69 11896 13478 14289
subst 14266 14267 14213 14285 14290
* 112 25
+ 479 423
= 14292 14293
spec 12093 5 12094
spec 14294 11872 14295
subst 14262 14263 14213 14291 14296
refl 14259
law 14298
subst 14261 14253 14213 14297 14299
+ 1 14256
= 14257 14301
= 14255 1
+ 217 13380
* 51 11897
+ 6468 14305
= 14306 1
+ 5 13380
+ 17 14305
= 14309 25
spec 56 11872 1898
refl 14308
law 14312
subst 14310 13380 11872 14311 14313
+ 1 14305
= 14306 14315
refl 14304
law 14317
subst 14316 217 5 12664 14318
subst 14307 14308 14208 14314 14319
spec 12671 11872 12677
subst 14303 14304 14208 14320 14321
refl 14254
law 14323
subst 14302 14252 14208 14322 14324
subst 14258 14259 14214 14300 14325
spec 14190 14208 14191
subst 14212 14254 14214 14326 14327
subst 14212 14214 14050 14251 14328
* 4081 2768
* 2411 13888
= 14331 12751
= 13888 1
* 2411 5
* 4021 17
= 14335 1
+ 217 148
+ 6468 146
= 14338 1
+ 5 148
+ 17 146
= 14341 25
refl 14340
law 14343
subst 14342 148 11872 12604 14344
+ 1 146
= 14338 14346
refl 14337
law 14348
subst 14347 217 5 12664 14349
subst 14339 14340 14208 14345 14350
spec 12772 5 12773
subst 14336 14337 14208 14351 14352
= 13888 13205
refl 2768
law 14355
subst 14354 249 2411 2446 14356
subst 14333 14334 14208 14353 14357
refl 14330
law 14359
subst 14332 2768 14208 14358 14360
* 1 13888
= 14037 14362
refl 14031
law 14364
subst 14363 168 4081 4120 14365
subst 14039 14330 14209 14361 14366
subst 14039 14209 14050 14329 14367
subst 14039 14050 14041 14207 14368
subst 14039 14041 5556 14047 14369
subst 14038 14031 5556 14370 14365
* 5639 1
= 14372 13914
= 1 14034
= 14034 1
* 627 249
* 14376 5556
* 634 676
* 14378 5639
* 1 5639
= 14379 14380
* 634 1
= 14382 13971
spec 66 627 1898
spec 14383 249 14384
refl 14377
law 14386
subst 14381 14376 5556 14385 14387
= 1 14379
* 14378 1
* 634 686
= 14390 14391
* 805 5
* 14393 1
* 805 59
= 14394 14395
all 14396
spec 86 627 1898
spec 14397 249 14398
spec 14392 5556 14399
subst 14389 14377 14032 14400 14387
subst 14375 14377 13857 14388 14401
refl 14032
law 14403
subst 14374 14032 13857 14402 14404
refl 13858
law 14406
subst 14373 13857 14032 14405 14407
subst 14036 5556 14031 14371 14408
* 13888 1
* 7512 14410
* 14037 14382
= 14411 14412
* 7531 59
* 805 1
* 683 14415
= 14414 14416
all 14417
* 5335 59
* 921 70
= 14419 14420
all 14421
all 14422
spec 485 168 1898
spec 14423 627 14424
spec 14418 2768 14425
spec 14413 13897 14426
subst 14030 14033 13858 14409 14427
refl 13918
law 14429
subst 14029 13918 13858 14428 14430
refl 13912
law 14432
subst 14028 13858 13918 14431 14433
subst 13917 13920 13903 14026 14434
+ 13909 1
= 13910 14436
refl 13908
law 14438
subst 14437 13856 13859 1898 14439
subst 13911 13912 13903 14435 14440
+ 13890 1
* 5640 14442
+ 13909 14004
= 14443 14444
* 5694 8
+ 13879 14010
= 14446 14447
all 14448
spec 74 5557 1898
spec 14449 13898 14450
spec 14445 1 14451
subst 13906 13908 13903 14441 14452
mp 13904 13905 14453
intro 14454
mp 13896 13900 14455
intro 14456
mp 13887 1898 14457
intro 14458
gen 14459
mp 13862 13878 14460
intro 14461
dne 14462
mp 13855 1898 14463
intro 14464
gen 14465
mp 13780 13846 14466
intro 14467
dne 14468
mp 13777 1898 14469
intro 14470
gen 14471
mp 508 1898 14472
intro 14473
dne 14474
intro 14475
intro 14476
intro 14477
intro 14478
gen 14479
gen 14480
gen 14481
gen 14482
mp 531 13767 14483
intro 14484
* 11867 69
= 14486 1
* 112 83
* 112 69
* 127 14489
= 14490 1
* 112 12195
* 146 148
= 1 14493
spec 14109 70 14110
refl 481
law 14496
subst 14494 481 14492 14495 14497
= 14490 11743
= 14489 1
* 17 148
= 1 14501
= 14501 1
= 14501 70
refl 12195
law 14505
subst 14504 70 13205 13329 14506
subst 14503 13710 13573 13731 14507
subst 14502 12195 13573 14508 14506
* 17 64
= 14079 1
* 1 69
= 14088 59
refl 14512
law 14514
subst 14513 69 11896 13478 14515
* 13205 5
spec 13321 5 13322
* 70 5
= 14100 13205
refl 14519
law 14521
subst 14520 70 13205 13329 14522
= 1 14100
spec 13304 5 13334
subst 14524 14519 14510 14525 14522
subst 14511 14519 14517 14523 14526
subst 14511 14517 14512 14518 14527
subst 14511 14512 13573 14516 14528
= 14489 423
refl 83
law 14531
subst 14530 59 64 13297 14532
subst 14500 14510 13573 14529 14533
subst 14500 13573 12195 14509 14534
refl 14488
law 14536
subst 14499 83 12195 14535 14537
subst 14491 14492 481 14498 14538
spec 12578 59 12581
subst 14487 14488 481 14539 14540
gen 14541
gen 14542
gen 14543
gen 14544
mp 486 14485 14545
intro 14546
spec 468 1 1898
mp 414 14548 1898
* 168 1
* 17 13202
s 14551
= 14550 14552
imp 14553 89
all 14554
imp 14555 89
s 59
* 6 14557
= 14558 472
spec 14554 14557 1898
s 64
* 193 14561
* 1 1
* 1 14563
s 14564
= 14562 14565
subst 4169 5 193 1898 4201
* 6 5
s 14568
* 2827 14569
= 14570 1
+ 14563 14564
+ 14563 14572
+ 14563 14573
+ 1 14574
+ 1 14575
+ 1 14576
+ 51 14577
+ 51 14578
* 193 193
* 193 14580
s 14581
* 6 6
* 6 14583
s 14584
= 1 14585
= 14585 1
+ 14578 51
+ 470 471
+ 470 14589
+ 470 14590
+ 5 14591
+ 5 14592
+ 5 14593
+ 51 14594
+ 14595 51
= 14596 1
+ 14577 51
+ 51 14598
+ 14594 51
+ 51 14600
= 14601 216
= 14600 1
+ 51 14576
+ 1 14604
spec 12707 14576 12709
+ 14576 51
+ 1 14607
+ 14593 51
+ 5 14609
= 14610 8
= 14609 1
+ 51 14575
+ 1 14613
spec 12707 14575 12709
+ 14575 51
+ 1 14616
+ 14592 51
+ 5 14618
= 14619 8
= 14618 1
+ 51 14574
+ 1 14622
spec 12707 14574 12709
+ 14574 51
+ 1 14625
+ 14591 51
+ 5 14627
= 14628 8
= 14627 1
+ 51 14573
+ 14563 14631
+ 470 216
+ 470 1
+ 51 14634
= 14633 14635
+ 13202 8
+ 13202 1
+ 5 14638
= 14637 14639
all 14640
spec 34 14563 1898
spec 14641 51 14642
spec 14636 14573 14643
+ 14573 51
+ 14563 14645
+ 14590 51
+ 470 14647
= 14648 14634
= 14647 1
+ 51 14572
+ 14563 14651
spec 14636 14572 14643
+ 14572 51
+ 14563 14654
+ 14589 51
+ 470 14656
= 14657 14634
= 14656 1
+ 51 14564
+ 14563 14660
spec 14636 14564 14643
+ 14564 51
+ 14563 14663
+ 471 51
+ 470 14665
= 14666 14634
+ 471 1
+ 1 471
= 14668 14669
spec 15 14564 1898
spec 14670 51 14671
refl 14664
law 14673
subst 14667 14663 14660 14672 14674
+ 14589 1
+ 470 14668
= 14676 14677
+ 13202 5
+ 14679 1
= 14680 14637
all 14681
spec 23 14563 1898
spec 14682 14564 14683
spec 14678 51 14684
subst 14659 14664 14661 14675 14685
subst 14659 14661 14651 14662 14686
refl 14655
law 14688
subst 14658 14654 14651 14687 14689
+ 14590 1
+ 470 14676
= 14691 14692
spec 14682 14572 14683
spec 14693 51 14694
subst 14650 14655 14652 14690 14695
subst 14650 14652 14631 14653 14696
refl 14646
law 14698
subst 14649 14645 14631 14697 14699
+ 14591 1
+ 470 14691
= 14701 14702
spec 14682 14573 14683
spec 14703 51 14704
subst 14630 14646 14632 14700 14705
subst 14630 14632 14622 14644 14706
refl 14626
law 14708
subst 14629 14625 14622 14707 14709
+ 14592 1
+ 5 14701
= 14711 14712
spec 22 14574 11195
spec 14713 51 14714
subst 14621 14626 14623 14710 14715
subst 14621 14623 14613 14624 14716
refl 14617
law 14718
subst 14620 14616 14613 14717 14719
+ 14593 1
+ 5 14711
= 14721 14722
spec 22 14575 11195
spec 14723 51 14724
subst 14612 14617 14614 14720 14725
subst 14612 14614 14604 14615 14726
refl 14608
law 14728
subst 14611 14607 14604 14727 14729
+ 14594 1
+ 5 14721
= 14731 14732
spec 22 14576 11195
spec 14733 51 14734
subst 14603 14608 14605 14730 14735
subst 14603 14605 14578 14606 14736
refl 14599
law 14738
subst 14602 14598 14578 14737 14739
+ 14595 1
+ 51 14731
= 14741 14742
spec 13252 14577 13253
spec 14743 51 14744
subst 14597 14599 14579 14740 14745
s 14578
= 1 14596
+ 14578 0
s 14749
+ 14595 0
s 14751
= 14752 193
add0 14578
law 14754
refl 14750
law 14756
subst 14753 14749 14578 14755 14757
addS 14578 0
law 14759
subst 14597 14750 14747 14758 14760
refl 14588
law 14762
subst 14748 14588 14747 14761 14763
= 14585 193
= 14584 1
+ 1 14563
+ 1 14767
+ 51 14768
* 216 14769
+ 5 470
+ 5 14771
+ 51 14772
* 11411 14773
= 14774 1
+ 1 14573
+ 14769 14776
+ 5 14590
+ 14773 14778
= 14779 1
+ 14768 14776
+ 51 14781
+ 14772 14778
+ 51 14783
= 14784 216
= 14783 1
+ 14767 14776
+ 1 14787
+ 14771 14778
+ 5 14789
= 14790 8
= 14789 1
+ 14563 14776
+ 1 14793
+ 470 14778
+ 5 14795
= 14796 8
+ 470 8
+ 5 14634
= 14798 14799
spec 14641 1 14642
spec 14800 14573 14801
refl 14794
law 14803
subst 14797 14793 14575 14802 14804
+ 14771 1
= 14806 14799
spec 22 14563 11195
spec 14807 14776 14808
subst 14792 14794 14576 14805 14809
refl 14788
law 14811
subst 14791 14787 14576 14810 14812
+ 14772 1
+ 5 14806
= 14814 14815
spec 22 14767 11195
spec 14816 14776 14817
subst 14786 14788 14577 14813 14818
refl 14782
law 14820
subst 14785 14781 14577 14819 14821
+ 14773 1
+ 51 14814
= 14823 14824
spec 13252 14768 13253
spec 14825 14776 14826
subst 14780 14782 14578 14822 14827
* 51 14769
* 1 14769
+ 14829 14830
* 51 14773
* 5 14773
+ 14832 14833
= 14834 1
+ 14769 14830
+ 14773 14833
= 14837 14823
= 14833 1
* 1 14768
+ 52 14840
* 5 14772
+ 11245 14842
= 14843 1
+ 1 14840
+ 5 14842
= 14846 8
= 14842 1
* 1 14767
+ 14563 14849
* 5 14771
+ 470 14851
= 14852 14634
* 5 8
+ 470 59
= 14854 14855
spec 73 1 11299
spec 14856 14563 14857
refl 14850
law 14859
subst 14853 14849 14572 14858 14860
spec 14856 14767 14857
subst 14848 14850 14573 14861 14862
refl 14845
law 14864
subst 14847 14840 14573 14863 14865
+ 1 14842
= 14843 14867
refl 14841
law 14869
subst 14868 52 1 11307 14870
subst 14844 14845 14776 14866 14871
spec 11314 14768 11315
subst 14839 14841 14776 14872 14873
refl 14836
law 14875
subst 14838 14830 14776 14874 14876
+ 1 14833
= 14834 14878
= 14832 1
* 51 14768
+ 13377 14881
* 51 14772
+ 13377 14883
= 14884 1
+ 51 14881
+ 51 14883
= 14887 216
= 14883 1
* 51 14767
+ 55 14890
* 51 14771
+ 217 14892
= 14893 1
+ 1 14890
+ 5 14892
= 14896 8
= 14892 1
* 51 14563
+ 55 14899
* 51 470
+ 217 14901
= 14902 1
+ 1 14899
+ 5 14901
= 14905 8
spec 56 14563 1898
refl 14904
law 14908
subst 14906 14899 14563 14907 14909
+ 1 14901
= 14902 14911
refl 14900
law 14913
subst 14912 55 1 11802 14914
subst 14903 14904 14767 14910 14915
spec 12675 1 12676
spec 12674 14563 14917
subst 14898 14900 14767 14916 14918
refl 14895
law 14920
subst 14897 14890 14767 14919 14921
+ 1 14892
= 14893 14923
refl 14891
law 14925
subst 14924 55 1 11802 14926
subst 14894 14895 14768 14922 14927
spec 12674 14767 14917
subst 14889 14891 14768 14928 14929
refl 14886
law 14931
subst 14888 14881 14768 14930 14932
+ 1 14883
= 14884 14934
refl 14882
law 14936
subst 14935 13377 51 13392 14937
subst 14885 14886 14769 14933 14938
spec 13399 14768 13400
subst 14880 14882 14769 14939 14940
refl 14831
law 14942
subst 14879 14829 14769 14941 14943
subst 14835 14836 14777 14877 14944
spec 11415 1 11416
spec 11414 14769 14946
subst 14775 14831 14777 14945 14947
subst 14775 14777 14578 14828 14948
* 216 14580
* 11411 14583
= 14951 11412
= 14583 1
* 216 216
* 11411 11411
= 14955 1
+ 216 14767
spec 13251 14767 13833
* 1 216
+ 13397 14959
* 51 11411
* 5 11411
+ 14961 14962
= 14963 1
+ 216 14959
+ 11411 14962
= 14966 13250
= 14962 1
+ 52 14563
+ 11245 470
+ 1 470
= 14970 14971
refl 14969
law 14973
subst 14972 52 1 11307 14974
spec 11314 1 11315
subst 14968 14969 14767 14975 14976
refl 14965
law 14978
subst 14967 14959 14767 14977 14979
+ 1 14962
= 14963 14981
= 14961 1
+ 13377 217
= 14984 1
+ 51 55
+ 51 217
= 14987 216
refl 14986
law 14989
subst 14988 55 1 11802 14990
+ 1 217
= 14984 14992
refl 13398
law 14994
subst 14993 13377 51 13392 14995
subst 14985 14986 216 14991 14996
spec 13399 1 13400
subst 14983 13398 216 14997 14998
refl 14960
law 15000
subst 14982 13397 216 14999 15001
subst 14964 14965 14957 14980 15002
spec 11414 216 14946
subst 14956 14960 14957 15003 15004
subst 14956 14957 14769 14958 15005
* 216 193
* 11411 6
= 15008 11412
refl 15007
law 15010
subst 15009 193 216 2130 15011
* 1 6
= 14583 15013
refl 14580
law 15015
subst 15014 193 216 2130 15016
subst 14953 15007 14954 15012 15017
subst 14953 14954 14769 15006 15018
refl 14950
law 15020
subst 14952 14580 14769 15019 15021
* 1 14583
= 14584 15023
refl 14581
law 15025
subst 15024 193 216 2130 15026
subst 14766 14950 14770 15022 15027
subst 14766 14770 14578 14949 15028
refl 14582
law 15030
subst 14765 14581 14578 15029 15031
subst 14587 14747 14588 14764 15032
subst 14587 14588 14579 14746 15033
subst 14586 14582 14579 15034 15031
+ 51 216
+ 51 14767
* 15036 15037
+ 51 11411
+ 51 14771
* 15039 15040
= 15041 1
+ 1 14776
+ 51 15043
+ 15037 15044
+ 5 14778
+ 51 15046
+ 15040 15047
= 15048 1
+ 14767 15044
+ 51 15050
+ 14771 15047
+ 51 15052
= 15053 216
= 15052 1
+ 14563 15044
+ 1 15056
+ 470 15047
+ 5 15058
= 15059 8
= 15058 1
+ 14563 15043
+ 51 15062
+ 470 15046
+ 51 15064
= 15065 216
= 15064 1
spec 14800 14776 14801
subst 15067 14794 14576 14805 15068
refl 15063
law 15070
subst 15066 15062 14576 15069 15071
spec 14636 15043 14643
subst 15061 15063 14604 15072 15073
refl 15057
law 15075
subst 15060 15056 14604 15074 15076
spec 14807 15044 14808
subst 15055 15057 14605 15077 15078
subst 15055 14605 14578 14606 15079
refl 15051
law 15081
subst 15054 15050 14578 15080 15082
+ 15040 1
+ 51 14806
= 15084 15085
spec 13252 14767 13253
spec 15086 15044 15087
subst 15049 15051 14579 15083 15088
* 51 15037
* 216 15037
+ 15090 15091
* 51 15040
* 11411 15040
+ 15093 15094
= 15095 1
+ 15037 15091
+ 15040 15094
= 15098 15084
= 15094 1
+ 1 14572
+ 15037 15101
+ 5 14589
+ 15040 15103
= 15104 1
+ 14767 15101
+ 51 15106
+ 14771 15103
+ 51 15108
= 15109 216
= 15108 1
+ 14563 15101
+ 1 15112
+ 470 15103
+ 5 15114
= 15115 8
spec 14800 14572 14801
refl 15113
law 15118
subst 15116 15112 14776 15117 15119
spec 14807 15101 14808
subst 15111 15113 15043 15120 15121
refl 15107
law 15123
subst 15110 15106 15043 15122 15124
spec 15086 15101 15087
subst 15105 15107 15044 15125 15126
* 1 15037
+ 15090 15128
* 5 15040
+ 15093 15130
= 15131 1
+ 15037 15128
+ 15040 15130
= 15134 15084
= 15130 1
+ 52 14849
+ 11245 14851
= 15138 1
+ 1 14849
+ 5 14851
= 15141 8
refl 15140
law 15143
subst 15142 14849 14572 14858 15144
+ 1 14851
= 15138 15146
refl 15137
law 15148
subst 15147 52 1 11307 15149
subst 15139 15140 15101 15145 15150
spec 11314 14767 11315
subst 15136 15137 15101 15151 15152
refl 15133
law 15154
subst 15135 15128 15101 15153 15155
+ 1 15130
= 15131 15157
= 15093 1
+ 13377 14890
+ 13377 14892
= 15161 1
+ 51 14890
+ 51 14892
= 15164 216
refl 15163
law 15166
subst 15165 14890 14767 14919 15167
= 15161 14923
refl 15160
law 15170
subst 15169 13377 51 13392 15171
subst 15162 15163 15037 15168 15172
spec 13399 14767 13400
subst 15159 15160 15037 15173 15174
refl 15129
law 15176
subst 15158 15090 15037 15175 15177
subst 15132 15133 15102 15156 15178
spec 11414 15037 14946
subst 15100 15129 15102 15179 15180
subst 15100 15102 15044 15127 15181
refl 15097
law 15183
subst 15099 15091 15044 15182 15184
+ 1 15094
= 15095 15186
refl 15092
law 15188
subst 15187 15090 15037 15175 15189
subst 15096 15097 15045 15185 15190
* 15039 1
+ 55 11412
= 15192 15193
spec 11415 216 11416
spec 15194 15037 15195
subst 15042 15092 15045 15191 15196
subst 15042 15045 14579 15089 15197
* 193 1
s 15199
* 15036 15200
* 15039 14569
= 15202 15192
= 14569 1
+ 14767 51
+ 14771 51
= 15206 1
+ 51 14563
+ 1 15208
spec 12707 14563 12709
+ 14563 51
+ 1 15211
+ 470 51
+ 5 15213
= 15214 8
= 14634 14971
spec 15 14563 1898
spec 15216 51 15217
refl 15212
law 15219
subst 15215 15211 15208 15218 15220
spec 14807 51 14808
subst 15207 15212 15209 15221 15222
subst 15207 15209 15037 15210 15223
s 14767
= 1 15206
+ 14767 0
s 15227
+ 14771 0
s 15229
= 15230 193
add0 14767
law 15232
refl 15228
law 15234
subst 15231 15227 14767 15233 15235
addS 14767 0
law 15237
subst 15207 15228 15225 15236 15238
refl 15205
law 15240
subst 15226 15205 15225 15239 15241
= 14569 193
= 14568 1
* 216 1
* 11411 5
= 15246 1
+ 55 14563
+ 217 470
= 15249 14971
refl 15248
law 15251
subst 15250 55 1 11802 15252
spec 11414 1 14946
subst 15247 15248 14767 15253 15254
= 14568 64
refl 15199
law 15257
subst 15256 193 216 2130 15258
subst 15244 15245 14767 15255 15259
refl 15200
law 15261
subst 15243 15199 14767 15260 15262
subst 15204 15225 15205 15242 15263
subst 15204 15205 15037 15224 15264
refl 15201
law 15266
subst 15203 15200 15037 15265 15267
* 1 14569
= 14570 15269
s 193
= 2827 1
+ 216 51
+ 11411 51
= 15274 1
+ 51 2092
+ 51 1622
= 15277 216
refl 15276
law 15279
subst 15278 2092 216 2112 15280
spec 13251 51 13833
subst 15275 15276 15036 15281 15282
s 216
= 1 15274
+ 216 0
s 15286
+ 11411 0
s 15288
= 15289 193
add0 216
law 15291
refl 15287
law 15293
subst 15290 15286 216 15292 15294
addS 216 0
law 15296
subst 15275 15287 15284 15295 15297
refl 15273
law 15299
subst 15285 15273 15284 15298 15300
= 2827 193
refl 15271
law 15303
subst 15302 193 216 2130 15304
subst 15272 15284 15273 15301 15305
subst 15272 15273 15036 15283 15306
* 15271 15200
refl 15308
law 15309
subst 15270 15271 15036 15307 15310
subst 14571 15201 15038 15268 15311
subst 14571 15038 14579 15198 15312
subst 14571 14579 14582 15035 15313
subst 14566 193 5 14567 15314
mp 14559 14560 15315
intro 15316
mp 14556 1898 15317
intro 15318
gen 15319
mp 196 14549 15320
intro 15321
dne 15322
intro 15323
gen 15324
mp 478 14547 15325
intro 15326
spec 198 1 1898
= 0 1
imp 15329 89
imp 414 15330
spec 189 0 1898
spec 15331 1 15332
mp 414 15333 1898
subst 2953 1 0 1898 2957
mp 15329 15334 15335
intro 15336
mp 192 15328 15337
intro 15338
gen 15339
mp 469 15327 15340
intro 15341
= 8 249
imp 15343 89
all 15344
imp 15345 89
imp 15346 453
imp 414 15347
all 15348
imp 15349 457
imp 15350 89
imp 15351 89
imp 414 15352
imp 15353 89
imp 15354 89
all 15355
imp 15356 89
imp 465 15357
all 15358
= 8 0
imp 15360 89
all 15361
imp 15362 89
imp 15363 453
imp 414 15364
all 15365
imp 15366 200
imp 15367 89
imp 15368 89
imp 414 15369
imp 15370 89
imp 15371 89
all 15372
imp 15373 89
ind 465
= 59 168
imp 15376 89
all 15377
imp 15378 89
imp 15363 15379
imp 414 15380
all 15381
imp 102 89
imp 15382 15383
imp 15384 89
imp 15385 89
imp 329 15386
imp 15387 89
spec 15372 193 1898
mp 329 1898 13782
= 216 0
imp 15391 89
all 15392
imp 15393 89
spec 181 0 1898
spec 2356 0 2967
mp 414 15396 1898
mp 15363 15397 1898
mp 15394 15395 15398
intro 15399
dne 15400
intro 15401
intro 15402
gen 15403
mp 15382 1898 15404
mp 102 15405 9859
intro 15406
mp 15385 15390 15407
intro 15408
mp 15388 15389 15409
intro 15410
mp 15374 15375 15411
= 8 676
imp 15413 89
all 15414
imp 15415 89
imp 15416 453
imp 414 15417
all 15418
imp 15419 2276
imp 15420 89
imp 15421 89
imp 414 15422
imp 15423 89
imp 15424 89
all 15425
imp 15426 89
* 5 168
= 216 15428
imp 15429 89
all 15430
imp 15431 89
* 17 249
= 59 15433
imp 15434 89
all 15435
imp 15436 89
imp 15346 15437
imp 414 15438
all 15439
= 113 15428
imp 15441 89
all 15442
imp 15443 89
imp 15444 89
imp 15440 15445
imp 15446 89
imp 15447 89
imp 15432 15448
imp 15449 89
spec 15425 15013 1898
spec 421 1 1898
spec 420 6 15452
mp 414 15453 1898
mp 2314 15454 2323
mp 15432 1898 15455
= 1 168
imp 15457 89
= 70 112
imp 15459 89
all 15460
imp 15461 89
= 70 148
imp 15463 89
all 15464
imp 15465 89
imp 15462 15466
spec 434 1 1898
spec 433 5 15468
spec 15467 168 15469
imp 494 546
imp 414 15471
spec 15472 1 1898
mp 414 15473 1898
spec 436 17 13084
spec 209 168 10591
mp 15346 15476 1898
mp 15458 15477 1898
mp 357 15475 15478
mp 449 15474 15479
mp 453 15470 15480
mp 15437 1898 15481
intro 15482
= 64 15428
spec 15435 5 1898
= 13205 15433
subst 2953 1 168 1898 2957
* 1 249
= 358 15488
spec 66 168 1898
spec 15489 5 15490
subst 15486 168 1 15487 15491
mp 15484 15485 15492
intro 15493
mp 15437 1898 15494
intro 15495
mp 15458 15483 15496
intro 15497
dne 15498
intro 15499
intro 15500
gen 15501
mp 15440 1898 15502
= 8 15428
imp 15504 89
all 15505
imp 15506 89
spec 2214 1 2215
spec 2305 15013 15508
mp 121 15509 1898
spec 444 1 1898
spec 443 6 15511
mp 2314 15512 2323
mp 15507 15510 15513
mp 15444 15503 15514
intro 15515
mp 15447 15456 15516
intro 15517
mp 15450 15451 15518
intro 15519
intro 15520
mp 121 1898 1898
intro 15522
intro 15523
mp 458 1898 15524
intro 15525
dne 15526
mp 121 15521 15527
intro 15528
mp 456 1898 1898
intro 15530
intro 15531
mp 458 1898 15532
intro 15533
dne 15534
mp 456 15529 15535
intro 15536
mp 459 1898 1898
intro 15538
intro 15539
mp 461 1898 15540
intro 15541
dne 15542
mp 459 15537 15543
intro 15544
mp 461 1898 9153
intro 15546
dne 15547
mp 414 15545 15548
intro 15549
mp 462 15550 1898
mp 15427 1898 15551
intro 15552
gen 15553
mp 464 1898 15554
intro 15555
dne 15556
intro 15557
gen 15558
mp 15359 15412 15559
gen 15560
mp 467 15342 15561
intro 15562
+ 11248 1
= 15564 69
imp 15565 89
all 15566
imp 15567 89
= 25 11248
imp 15569 89
all 15570
imp 15571 89
= 113 12079
imp 15573 89
all 15574
imp 15575 89
+ 12079 1
= 15577 5
imp 15578 89
all 15579
imp 15580 89
imp 15581 121
imp 15576 15582
spec 2306 11245 2307
spec 15583 59 15584
= 5 11245
spec 3663 11245 3664
= 1 11248
refl 11245
law 15589
subst 15588 11245 5 11271 15590
mp 15586 15587 15591
mp 15572 15585 15592
= 15577 148
imp 15594 89
all 15595
imp 15596 89
imp 414 15597
imp 12893 15598
= 147 12090
imp 15600 89
all 15601
imp 15602 89
imp 108 15603
imp 2493 15604
all 15605
= 2203 112
imp 15607 89
all 15608
imp 15609 89
* 262 17
+ 15611 1
= 15612 148
imp 15613 89
all 15614
imp 15615 89
imp 108 15616
imp 15610 15617
all 15618
all 15619
spec 157 5 1898
spec 15620 5 15621
spec 15606 51 15622
spec 15599 1 15623
mp 9188 15624 9190
mp 414 15625 1898
mp 15568 15593 15626
intro 15627
gen 15628
gen 15629
mp 445 15563 15630
intro 15631
= 2085 1622
imp 15633 89
all 15634
imp 15635 89
= 4047 18
imp 15637 89
all 15638
imp 15639 89
imp 15640 2303
all 15641
spec 166 5 1898
spec 15642 1 15643
spec 164 51 15644
= 2085 168
imp 15646 89
all 15647
imp 15648 89
+ 2414 1
= 15650 249
imp 15651 89
all 15652
imp 15653 89
= 15650 5
imp 15655 89
all 15656
imp 15657 89
imp 1653 15658
imp 15654 15659
+ 2419 1
= 15661 17
imp 15662 89
all 15663
imp 15664 89
= 15661 5
imp 15666 89
all 15667
imp 15668 89
imp 108 15669
imp 15665 15670
all 15671
spec 125 1622 1898
spec 15672 6 15673
spec 15660 2092 15674
= 1622 6
imp 13813 15658
spec 110 1622 1898
spec 15677 6 15678
subst 15457 6 11411 13826 2068
subst 13813 11411 6 15680 13811
mp 15676 15679 15681
mp 15649 15675 15682
= 7 1622
imp 15684 89
all 15685
imp 15686 89
spec 2035 2092 2048
mp 173 15688 1898
= 193 2092
imp 2110 186
spec 110 193 1898
spec 15691 2092 15692
mp 15690 15693 2173
mp 15687 15689 15694
mp 2079 15683 15695
mp 15636 15645 15696
intro 15697
gen 15698
gen 15699
mp 438 15632 15700
intro 15701
= 11743 479
imp 15703 89
all 15704
imp 15705 89
* 112 64
= 15707 69
spec 15704 64 1898
* 127 11896
= 15710 1
* 423 5
* 12090 17
= 15713 13205
refl 15712
law 15715
subst 15714 423 17 1898 15716
= 1 15713
spec 12579 1 12580
spec 12125 5 15719
subst 15718 15712 15707 15720 15716
subst 15711 15712 69 15717 15721
mp 15708 15709 15722
intro 15723
mp 15706 1898 15724
intro 15725
gen 15726
mp 426 1898 15727
intro 15728
dne 15729
intro 15730
gen 15731
gen 15732
gen 15733
mp 435 15702 15734
intro 15735
+ 13377 1
= 15737 69
imp 15738 89
all 15739
imp 15740 89
= 216 13377
imp 15742 89
all 15743
imp 15744 89
= 15737 5
imp 15746 89
all 15747
imp 15748 89
imp 15749 414
imp 15745 15750
spec 2357 13377 2358
spec 15751 59 15752
= 51 13377
= 51 1
imp 15755 414
spec 110 51 1898
spec 15756 13377 15757
= 1 13377
refl 13377
law 15760
subst 15759 13377 51 13392 15761
mp 15754 15758 15762
mp 15745 15753 15763
= 15737 148
imp 15765 89
all 15766
imp 15767 89
imp 414 15768
imp 608 15769
= 10788 12090
imp 15771 89
all 15772
imp 15773 89
imp 108 15774
imp 490 15775
all 15776
spec 10803 5 10804
spec 15777 51 15778
spec 15770 1 15779
mp 410 15780 1898
mp 414 15781 1898
mp 15741 15764 15782
intro 15783
intro 15784
gen 15785
gen 15786
mp 422 15736 15787
intro 15788
imp 386 89
all 15790
= 9877 17
imp 15792 89
all 15793
imp 15794 89
imp 15795 89
imp 731 15796
imp 15797 89
imp 15798 89
all 15799
imp 15800 89
* 193 5
spec 370 15802 1898
spec 15801 17 15803
imp 739 89
all 15805
imp 15806 89
spec 15805 1 1898
imp 9884 739
* 511 1
+ 15810 5
= 15811 627
imp 15812 89
all 15813
imp 15814 89
imp 15815 89
imp 8864 15816
imp 15817 89
imp 15818 9228
all 15819
= 379 634
imp 15821 89
all 15822
imp 15823 89
imp 15824 89
imp 377 15825
imp 15826 89
= 634 388
imp 15828 89
all 15829
imp 15830 89
imp 15831 89
imp 377 15832
imp 15833 89
imp 15827 15834
all 15835
all 15836
spec 399 112 1898
spec 15837 17 15838
spec 15820 5 15839
spec 15809 1 15840
mp 386 15841 1898
mp 395 15808 15842
intro 15843
mp 15807 1898 15844
intro 15845
gen 15846
mp 15791 15804 15847
intro 15848
dne 15849
gen 15850
gen 15851
gen 15852
mp 406 15789 15853
intro 15854
mp 385 1898 10011
intro 15856
dne 15857
mp 377 1898 15858
mp 383 1898 1898
intro 15860
intro 15861
mp 385 1898 15862
intro 15863
dne 15864
spec 266 1 1898
= 1 10024
subst 15867 379 127 1898 10032
subst 6052 379 388 10033 15868
mp 389 15866 15869
intro 15870
mp 268 1898 15871
intro 15872
gen 15873
mp 382 15865 15874
intro 15875
dne 15876
mp 392 15859 15877
intro 15878
intro 15879
gen 15880
gen 15881
gen 15882
gen 15883
mp 400 15855 15884
intro 15885
= 359 168
imp 15887 89
all 15888
imp 15889 89
imp 15890 89
imp 357 15891
imp 15892 89
imp 15893 89
all 15894
imp 15895 89
imp 369 15896
all 15897
= 7 168
imp 15899 89
all 15900
imp 15901 89
+ 14550 5
= 15903 0
imp 15904 89
all 15905
imp 15906 89
imp 15907 89
imp 15902 15908
imp 15909 89
imp 15910 89
all 15911
imp 15912 89
ind 369
+ 58 0
= 15915 0
imp 15916 89
all 15917
imp 15918 89
imp 15919 89
imp 329 15920
imp 15921 89
spec 15911 0 1898
* 193 0
+ 15924 0
= 15925 0
spec 15917 0 1898
* 6 0
+ 15928 0
= 15929 1
mul0 193
law 15931
add0 15924
law 15933
subst 15930 15924 0 15932 15934
mp 15926 15927 15935
intro 15936
mp 15919 15390 15937
intro 15938
mp 15922 15923 15939
intro 15940
mp 15913 15914 15941
+ 686 5
= 15943 249
imp 15944 89
all 15945
imp 15946 89
imp 15947 89
imp 12871 15948
imp 15949 89
imp 15950 89
all 15951
imp 15952 89
mp 363 1898 1898
intro 15954
intro 15955
mp 365 1898 15956
intro 15957
dne 15958
+ 10067 5
= 15960 676
imp 15961 89
all 15962
imp 15963 89
imp 15964 89
imp 12962 15965
imp 15966 89
imp 15967 89
all 15968
imp 15969 89
= 6 249
imp 15971 89
+ 5831 1
= 15973 676
imp 15974 89
all 15975
imp 15976 89
+ 686 168
= 15978 249
imp 15979 89
all 15980
imp 15981 89
imp 15982 89
imp 15977 15983
imp 15984 89
spec 15968 6 1898
imp 2063 89
= 251 5
imp 15988 89
all 15989
imp 15990 89
imp 15987 15991
imp 1653 15992
spec 210 6 1898
spec 15993 249 15994
mp 9196 15995 1898
mp 15972 15996 1898
mp 15977 1898 15997
+ 358 6
= 15999 168
spec 15980 1 1898
+ 683 168
= 16002 1
s 359
s 10054
= 16005 193
refl 16004
law 16007
subst 16006 359 17 1898 16008
addS 358 5
law 16010
subst 16003 16004 168 16009 16011
mp 16000 16001 16012
intro 16013
mp 15982 15998 16014
intro 16015
mp 15985 15986 16016
intro 16017
mp 15970 1898 16018
intro 16019
+ 686 0
= 16021 249
imp 16022 89
all 16023
imp 16024 89
imp 16025 89
imp 10777 16026
imp 16027 89
spec 15968 0 1898
spec 329 112 1898
mp 10777 1898 16030
* 249 193
+ 16032 0
= 16033 168
spec 16023 193 1898
+ 10489 0
= 16036 1
+ 358 249
= 10334 1
+ 64 1
+ 64 168
= 16040 16041
= 1 676
subst 15457 6 249 1898 2068
refl 249
law 16045
subst 16043 249 6 16044 16046
+ 58 6
refl 16048
law 16049
subst 16042 6 249 16047 16050
subst 16039 15999 168 16012 16051
mulS 249 1
law 16053
add0 16032
law 16055
subst 16037 16032 16038 16054 16056
subst 16037 16038 168 16052 16057
mp 16034 16035 16058
intro 16059
mp 16025 16031 16060
intro 16061
mp 16028 16029 16062
intro 16063
mp 15970 1898 16064
intro 16065
mp 15972 16020 16066
intro 16067
dne 16068
mp 15970 1898 16069
intro 16070
gen 16071
mp 362 15959 16072
intro 16073
dne 16074
intro 16075
mp 365 1898 10225
intro 16077
dne 16078
mp 357 16076 16079
mp 15953 1898 16080
intro 16081
gen 16082
mp 368 1898 16083
intro 16084
dne 16085
intro 16086
gen 16087
mp 15898 15942 16088
gen 16089
mp 371 15886 16090
intro 16091
s 232
s 16093
= 16094 224
imp 16095 89
all 16096
imp 16097 89
imp 16098 89
imp 222 16099
imp 16100 89
= 16094 241
imp 16102 89
all 16103
imp 16104 89
imp 16105 89
imp 239 16106
imp 16107 89
= 16094 264
imp 16109 89
all 16110
imp 16111 89
imp 16112 89
imp 261 16113
imp 16114 89
= 16094 279
imp 16116 89
all 16117
imp 16118 89
imp 16119 89
imp 277 16120
imp 16121 89
= 16094 297
imp 16123 89
all 16124
imp 16125 89
imp 16126 89
imp 295 16127
imp 16128 89
imp 16122 16129
imp 16115 16130
imp 334 16131
all 16132
all 16133
all 16134
imp 16108 89
imp 16135 16136
imp 16137 89
imp 16138 89
imp 16108 16139
imp 16140 89
imp 16141 89
imp 16101 16142
imp 16143 89
imp 16144 89
all 16145
imp 16146 89
spec 351 16094 1898
s 13377
= 216 16149
imp 16150 89
all 16151
imp 16152 89
* 1 16149
+ 16154 0
= 16094 16155
imp 16156 89
all 16157
imp 16158 89
imp 16159 89
imp 16153 16160
imp 16161 89
* 232 51
s 16163
= 233 16164
imp 16165 89
all 16166
imp 16167 89
* 1 16164
+ 16169 51
= 16094 16170
imp 16171 89
all 16172
imp 16173 89
imp 16174 89
imp 16168 16175
imp 16176 89
* 249 51
s 16178
= 169 16179
imp 16180 89
all 16181
imp 16182 89
* 1 16179
+ 16184 17
= 16094 16185
imp 16186 89
all 16187
imp 16188 89
imp 16189 89
imp 16183 16190
imp 16191 89
* 250 51
s 16193
= 7 16194
imp 16195 89
all 16196
imp 16197 89
* 1 16194
+ 16199 5
= 16094 16200
imp 16201 89
all 16202
imp 16203 89
imp 16204 89
imp 16198 16205
imp 16206 89
* 289 51
s 16208
= 288 16209
imp 16210 89
all 16211
imp 16212 89
* 1 16209
+ 16214 18
= 16094 16215
imp 16216 89
all 16217
imp 16218 89
imp 16219 89
imp 16213 16220
imp 16221 89
imp 16207 16222
imp 16192 16223
imp 334 16224
all 16225
all 16226
all 16227
imp 16177 89
imp 16228 16229
imp 16230 89
imp 16231 89
imp 16177 16232
imp 16233 89
imp 16234 89
imp 16162 16235
imp 16236 89
spec 16145 51 1898
+ 51 51
= 16239 16149
spec 16151 51 1898
= 1 16149
= 16149 1
= 1 16239
= 16239 1
+ 51 0
s 16246
= 16247 193
add0 51
law 16249
refl 16247
law 16251
subst 16248 16246 51 16250 16252
addS 51 0
law 16254
subst 16245 16247 232 16253 16255
refl 16239
law 16257
subst 16244 16239 232 16256 16258
= 16149 193
refl 16149
law 16261
subst 16260 13377 51 13392 16262
subst 16243 232 16239 16259 16263
subst 16242 16149 16239 16264 16262
mp 16240 16241 16265
intro 16266
mp 16153 1898 16267
* 232 16149
+ 16269 0
= 16094 16270
spec 16157 232 1898
= 16094 1
+ 51 16239
+ 51 16274
= 1 16270
= 16270 1
+ 16275 0
add0 16275
law 16279
= 16270 2114
= 16269 1
* 16239 16239
= 16283 1
+ 16239 16239
+ 16239 1
= 16286 15036
spec 13252 51 13253
spec 16287 16239 16288
* 51 16239
+ 16290 16290
= 16291 1
+ 16239 16290
= 16293 16286
= 16290 1
+ 13377 13377
= 16296 1
+ 51 13377
= 16298 216
refl 16298
law 16300
subst 16299 13377 51 13392 16301
+ 1 13377
= 16296 16303
refl 16296
law 16305
subst 16304 13377 51 13392 16306
subst 16297 16298 16239 16302 16307
spec 13399 51 13400
subst 16295 16296 16239 16308 16309
refl 16293
law 16311
subst 16294 16290 16239 16310 16312
+ 1 16290
= 16291 16314
refl 16291
law 16316
subst 16315 16290 16239 16310 16317
subst 16292 16293 16285 16313 16318
* 16239 1
+ 55 55
= 16320 16321
spec 11415 51 11416
spec 16322 16239 16323
subst 16284 16291 16285 16319 16324
subst 16284 16285 16275 16289 16325
* 16239 16149
= 16327 16320
refl 16327
law 16329
subst 16328 16149 16239 16264 16330
= 16269 16154
refl 16269
law 16333
subst 16332 232 16239 16259 16334
subst 16282 16327 16283 16331 16335
subst 16282 16283 16275 16326 16336
refl 16270
law 16338
subst 16281 16269 16275 16337 16339
subst 16277 16278 16275 16280 16340
subst 16276 16270 16275 16341 16339
+ 16274 51
= 16343 1
+ 16239 51
+ 51 16345
= 16346 216
spec 16287 51 16288
refl 16346
law 16349
subst 16347 16345 16274 16348 16350
+ 16274 1
+ 51 16286
= 16352 16353
spec 13252 16239 13253
spec 16354 51 16355
subst 16344 16346 16275 16351 16356
s 16274
= 1 16343
+ 16274 0
s 16360
= 16361 193
add0 16274
law 16363
refl 16361
law 16365
subst 16362 16360 16274 16364 16366
addS 16274 0
law 16368
subst 16344 16361 16358 16367 16369
refl 16343
law 16371
subst 16359 16343 16358 16370 16372
= 16094 193
= 16093 1
s 16239
= 1 16345
= 16345 1
+ 16239 0
s 16379
= 16380 193
add0 16239
law 16382
refl 16380
law 16384
subst 16381 16379 16239 16383 16385
addS 16239 0
law 16387
subst 16378 16380 16376 16386 16388
refl 16345
law 16390
subst 16377 16345 16376 16389 16391
= 16093 193
refl 16093
law 16394
subst 16393 232 16239 16259 16395
subst 16375 16376 16345 16392 16396
subst 16375 16345 16274 16348 16397
refl 16094
law 16399
subst 16374 16093 16274 16398 16400
subst 16273 16358 16343 16373 16401
subst 16273 16343 16275 16357 16402
subst 16273 16275 16270 16342 16403
mp 16271 16272 16404
intro 16405
mp 16159 16268 16406
intro 16407
mp 16162 1898 16408
+ 232 51
= 16410 16164
spec 16166 51 1898
= 16410 1
= 1 16164
= 16164 1
= 16164 193
= 16163 1
* 16239 51
= 16418 1
spec 16322 51 16323
subst 16419 16296 16239 16308 16420
= 16163 52
refl 16163
law 16423
subst 16422 232 16239 16259 16424
subst 16417 16418 16239 16421 16425
refl 16164
law 16427
subst 16416 16163 16239 16426 16428
subst 16415 16376 16345 16392 16429
subst 16415 16345 16274 16348 16430
subst 16414 16164 16274 16431 16428
= 16410 2092
refl 16410
law 16434
subst 16433 232 16239 16259 16435
subst 16413 16345 16274 16348 16436
subst 16413 16274 16164 16432 16437
mp 16411 16412 16438
intro 16439
mp 16168 1898 16440
* 51 16164
+ 16442 51
= 16094 16443
spec 16172 51 1898
= 1 16443
= 16443 1
= 16443 2092
= 16442 1
* 51 16274
= 16450 1
+ 13377 16290
= 16452 1
+ 51 16290
= 16454 216
refl 16454
law 16456
subst 16455 16290 16239 16310 16457
= 16452 16314
refl 16452
law 16460
subst 16459 13377 51 13392 16461
subst 16453 16454 16274 16458 16462
spec 13399 16239 13400
subst 16451 16452 16274 16463 16464
= 16442 55
refl 16442
law 16467
subst 16466 16164 16274 16431 16468
subst 16449 16450 16274 16465 16469
refl 16443
law 16471
subst 16448 16442 16274 16470 16472
subst 16447 16343 16275 16357 16473
subst 16446 16443 16275 16474 16472
subst 16273 16275 16443 16475 16403
mp 16444 16445 16476
intro 16477
mp 16174 16441 16478
intro 16479
mp 16177 1898 16480
= 251 249
imp 16482 89
all 16483
imp 16484 89
spec 181 168 1898
= 5634 51
imp 16487 89
all 16488
imp 16489 89
imp 414 5817
imp 16490 16491
spec 5830 51 5832
spec 16492 168 16493
mp 334 16494 1898
mp 2318 16495 10808
mp 16485 16486 16496
intro 16497
dne 16498
intro 16499
intro 16500
intro 16501
gen 16502
gen 16503
gen 16504
mp 16228 1898 16505
mp 16177 16506 16480
intro 16507
mp 16231 16481 16508
intro 16509
mp 16234 16409 16510
intro 16511
mp 16237 16238 16512
intro 16513
mp 16147 16148 16514
intro 16515
mp 353 16092 16516
intro 16517
imp 97 329
spec 175 0 1898
spec 16519 1 16520
mp 97 16521 4203
gen 16522
mp 330 16518 16523
intro 16524
imp 255 16131
all 16526
all 16527
all 16528
imp 16101 89
imp 16529 16530
imp 16531 89
imp 16532 89
imp 16108 16533
imp 16534 89
imp 16535 89
imp 16101 16536
imp 16537 89
imp 16538 89
all 16539
imp 16540 89
spec 323 16094 1898
imp 255 16224
all 16543
all 16544
all 16545
imp 16162 89
imp 16546 16547
imp 16548 89
imp 16549 89
imp 16177 16550
imp 16551 89
imp 16552 89
imp 16162 16553
imp 16554 89
spec 16539 51 1898
= 2 249
imp 16557 89
all 16558
imp 16559 89
= 5634 0
imp 16561 89
all 16562
imp 16563 89
imp 97 5817
imp 16564 16565
spec 5830 0 5832
spec 16566 168 16567
mp 255 16568 1898
spec 97 168 1898
mp 16560 16569 16570
mp 16485 16486 16571
intro 16572
dne 16573
intro 16574
intro 16575
intro 16576
gen 16577
gen 16578
gen 16579
mp 16546 1898 16580
mp 16162 16581 16408
intro 16582
mp 16549 16481 16583
intro 16584
mp 16552 16409 16585
intro 16586
mp 16555 16556 16587
intro 16588
mp 16541 16542 16589
intro 16590
mp 325 16525 16591
intro 16592
spec 2046 1 2047
spec 12848 5 16594
spec 9593 1 9594
mp 108 16596 1898
mp 187 16597 1898
mp 186 16595 16598
mp 204 16599 1898
mp 1978 1979 16600
intro 16601
dne 16602
intro 16603
intro 16604
gen 16605
gen 16606
mp 215 16593 16607
intro 16608
mp 192 15328 1898
spec 1590 1 1898
+ 676 5
= 16612 1
= 1 133
refl 135
law 16615
subst 16614 135 17 1898 16616
subst 2543 17 135 16617 2835
= 16612 128
+ 51 2486
+ 112 193
+ 127 6
= 1 16622
= 16622 1
+ 127 11411
= 16625 1
+ 51 3089
= 16627 216
refl 4024
law 16629
subst 16628 113 2486 4151 16630
+ 127 216
+ 51 128
= 16632 16633
spec 11651 51 11652
spec 16634 1 16635
subst 16626 4024 16620 16631 16636
= 16622 128
refl 16621
law 16639
subst 16638 193 216 2130 16640
subst 16624 4023 16620 16637 16641
subst 16623 16621 16620 16642 16640
+ 2411 1
+ 4021 5
= 16645 1
+ 4021 1
= 16647 16633
spec 13252 112 13253
spec 16648 1 16649
subst 16646 4024 16620 16631 16650
= 16612 13
refl 780
law 16653
subst 16652 249 2411 2446 16654
subst 16613 16644 16620 16651 16655
subst 16613 16620 16621 16643 16656
subst 16619 193 5 14567 16657
subst 16613 135 17 16618 16658
mp 2365 16611 16659
intro 16660
mp 1592 1898 16661
intro 16662
gen 16663
mp 196 16610 16664
intro 16665
dne 16666
mp 2368 1898 16667
intro 16668
= 112 113
= 1 2422
refl 3702
law 16672
subst 16671 3702 17 3704 16673
subst 16670 0 1 15335 16674
subst 5200 25 5 1898 16675
mp 37 1898 16676
intro 16677
dne 16678
mp 2368 1898 16679
intro 16680
mp 192 16669 16681
intro 16682
dne 16683
mp 2368 1898 16684
intro 16685
gen 16686
mp 107 1898 16687
intro 16688
dne 16689
intro 16690
intro 16691
gen 16692
gen 16693
mp 211 16609 16694
intro 16695
imp 1532 1633
all 16697
imp 206 16698
all 16699
imp 97 89
imp 16701 15363
all 16702
ind 206
mp 97 1898 4203
intro 16705
dne 16706
intro 16707
gen 16708
mp 16703 16704 16709
imp 2276 494
spec 16711 1 1898
imp 750 7982
spec 175 17 1898
spec 16713 1 16714
mp 121 16715 1898
subst 2043 193 5 14567 16716
mp 2368 1898 16717
intro 16718
mp 457 16712 16719
mp 449 2140 16720
subst 15416 193 5 14567 16721
mp 2011 1898 16722
intro 16723
gen 16724
mp 196 16610 16725
intro 16726
dne 16727
mp 1633 1898 16728
intro 16729
spec 97 6 1898
subst 15346 0 1 15335 16731
mp 1633 1898 16732
intro 16733
mp 192 16730 16734
intro 16735
dne 16736
intro 16737
gen 16738
intro 16739
gen 16740
mp 16700 16710 16741
mp 207 16696 16742
intro 16743
= 193 0
imp 16745 89
= 6 193
imp 16747 89
all 16748
imp 16749 89
imp 16746 16750
imp 198 16751
all 16752
= 0 0
imp 16754 89
= 0 193
imp 16756 89
all 16757
imp 16758 89
imp 16755 16759
ind 198
refl 0
law 16762
mp 16754 1898 16763
intro 16764
dne 16765
intro 16766
mp 16760 16761 16767
= 193 193
spec 16748 1 1898
mp 16769 16770 2132
intro 16771
intro 16772
intro 16773
gen 16774
mp 16753 16768 16775
mp 199 16744 16776
intro 16777
mp 186 16595 1898
spec 110 1 1898
spec 109 5 16780
subst 4169 5 1 1898 4201
mp 2953 16781 16782
mp 204 16779 16783
mp 1978 1979 16784
intro 16785
intro 16786
gen 16787
gen 16788
mp 190 16778 16789
intro 16790
nz 1
law 16792
+ 5 193
= 16794 2116
+ 1 6
= 16796 2114
= 6 0
imp 16797 16798
+ 1 168
= 16800 13
= 168 5
imp 16801 16802
all 16803
spec 46 193 1898
spec 16804 0 16805
spec 16799 5 16806
+ 17 6
= 16808 1
= 1 3702
refl 2116
law 16811
subst 16810 2116 5 13816 16812
subst 13796 5 2116 16813 1898
+ 17 11411
= 16815 1
+ 17 216
= 16817 13805
spec 11494 51 11495
spec 16818 1 16819
subst 16816 12706 13793 13803 16820
= 16808 25
refl 16794
law 16823
subst 16822 193 216 2130 16824
subst 16809 12705 13793 16821 16825
subst 16809 13793 7 13831 16826
subst 16809 7 2116 16814 16827
mp 16795 16807 16828
mp 16745 16793 16829
mp 89 1898 16830
intro 16831
gen 16832
mp 179 1898 16833
intro 16834
dne 16835
intro 16836
gen 16837
mp 182 16791 16838
intro 16839
spec 2031 1 1898
= 3065 193
= 1 135
refl 25
law 16844
subst 16843 25 5 1898 16845
subst 4169 5 25 16846 4201
= 3065 1
+ 51 42
s 25
= 1 3066
= 3066 1
+ 42 51
+ 5 112
+ 16854 51
= 16855 1
+ 1 4081
spec 12707 17 12709
+ 1 2080
+ 5 2414
= 16860 8
refl 16859
law 16862
subst 16861 2080 4081 4106 16863
+ 16854 1
= 16865 11492
spec 22 17 11195
spec 16866 51 16867
subst 16856 16859 16857 16864 16868
subst 16856 16857 16849 16858 16869
s 42
= 1 16855
+ 42 0
s 16873
+ 16854 0
s 16875
= 16876 193
add0 42
law 16878
refl 16874
law 16880
subst 16877 16873 42 16879 16881
addS 42 0
law 16883
subst 16856 16874 16871 16882 16884
refl 16853
law 16886
subst 16872 16853 16871 16885 16887
= 3066 193
spec 4104 1 4105
refl 16850
law 16891
subst 16889 25 42 16890 16892
subst 16852 16871 16853 16888 16893
subst 16852 16853 16849 16870 16894
subst 16851 16850 16849 16895 16892
+ 2411 5
= 16897 1
+ 51 135
= 16899 216
refl 13805
law 16901
subst 16900 25 42 16890 16902
= 16644 4024
spec 13252 17 13253
spec 16904 1 16905
subst 16898 13805 16849 16903 16906
= 3065 13
refl 169
law 16909
subst 16908 168 4081 4120 16910
subst 16848 13804 16849 16907 16911
subst 16848 16849 16850 16896 16912
subst 16842 25 5 16847 16913
mp 170 16841 16914
intro 16915
mp 2033 1898 16916
intro 16917
gen 16918
mp 107 1898 16919
intro 16920
dne 16921
intro 16922
gen 16923
gen 16924
mp 176 16840 16925
intro 16926
+ 113 5
= 16928 18
= 4047 113
= 3089 112
imp 16930 16931
= 8698 8
= 8697 5
imp 16933 16934
all 16935
spec 40 113 1898
spec 16936 17 16937
spec 16932 5 16938
+ 3089 17
= 16940 1
+ 1 16854
+ 133 5
= 1 16943
= 16943 1
+ 4013 5
= 16946 1
+ 5 2486
spec 32 112 11510
+ 17 3089
= 16950 25
refl 11492
law 16952
subst 16951 113 2486 4151 16953
+ 4013 1
+ 17 128
= 16955 16956
spec 11152 112 11153
spec 16957 1 16958
subst 16947 11492 16948 16954 16959
subst 16947 16948 16942 16949 16960
= 16943 13
spec 2416 5 2417
refl 159
law 16964
subst 16962 135 16854 16963 16965
subst 16945 16865 16942 16961 16966
subst 16944 159 16942 16967 16965
+ 2486 5
+ 2450 17
= 16970 1
+ 1 135
+ 5 133
= 16973 8
refl 16972
law 16975
subst 16974 135 16854 16963 16976
= 2451 4027
spec 22 112 11195
spec 16978 5 16979
subst 16971 16972 16942 16977 16980
= 16940 42
refl 16928
law 16983
subst 16982 113 2486 4151 16984
subst 16941 16969 16942 16981 16985
subst 16941 16942 159 16968 16986
subst 16941 159 18 1898 16987
mp 16929 16939 16988
mp 114 4149 16989
intro 16990
mp 132 1898 16991
intro 16992
gen 16993
mp 162 1898 16994
intro 16995
dne 16996
intro 16997
gen 16998
gen 16999
gen 17000
mp 167 16927 17001
intro 17002
* 262 112
+ 17004 1
= 17005 146
imp 17006 89
all 17007
imp 17008 89
* 627 127
+ 17010 1
= 17011 17004
imp 17012 89
all 17013
imp 17014 89
+ 11872 11743
+ 17004 17016
= 17017 146
spec 17013 17016 1898
+ 11897 64
+ 17010 17020
= 17021 12363
= 1 11036
refl 590
law 17024
subst 17023 590 127 1898 17025
subst 4900 127 590 17026 4902
* 11036 5
+ 11897 17028
+ 17010 17029
* 11036 1
= 17030 17031
= 1 3089
refl 113
law 17034
subst 17033 113 17 1898 17035
subst 2543 17 113 17036 2835
= 17030 1
+ 11872 12006
+ 11076 17039
+ 64 17040
* 590 113
* 11036 3089
= 1 17043
= 17043 1
+ 5 262
* 17046 2486
+ 17 627
* 17048 2450
= 17049 1
+ 64 11872
+ 11076 12006
+ 17051 17052
+ 11896 11897
* 127 627
+ 11095 17055
+ 17054 17056
= 17057 1
+ 11872 17052
+ 64 17059
+ 11897 17056
+ 11896 17061
= 17062 11915
+ 11897 11122
+ 11095 13237
= 17064 17065
spec 14238 11076 14239
spec 17066 12006 17067
refl 17060
law 17069
subst 17063 17059 17040 17068 17070
+ 17054 1
+ 11896 13237
= 17072 17073
spec 12026 11872 12027
spec 17074 17052 17075
subst 17058 17060 17041 17071 17076
* 5 2486
* 262 2486
+ 17078 17079
* 17 2450
* 627 2450
+ 17081 17082
= 17083 1
+ 17051 17079
+ 17054 17082
= 17086 17072
= 17082 1
+ 11408 17004
+ 11716 17010
= 17090 1
+ 11076 17004
+ 11095 17010
= 17093 11122
spec 11723 112 11724
refl 17092
law 17096
subst 17094 17004 12006 17095 17097
+ 1 17010
= 17090 17099
refl 17089
law 17101
subst 17100 11408 11076 11725 17102
subst 17091 17092 17052 17098 17103
* 627 8
+ 11716 11722
= 17105 17106
* 634 8
* 634 5
+ 17109 14382
= 17108 17110
all 17111
spec 74 262 1898
spec 17112 1 17113
spec 17107 112 17114
subst 17088 17089 17052 17104 17115
refl 17085
law 17117
subst 17087 17079 17052 17116 17118
+ 1 17082
= 17083 17120
= 17081 1
+ 59 11872
+ 69 11897
= 17124 14075
refl 17123
law 17126
subst 17125 59 64 13297 17127
spec 11262 1 11263
spec 72 112 17129
subst 17122 17123 17051 17128 17130
refl 17080
law 17132
subst 17121 17078 17051 17131 17133
subst 17084 17085 17053 17119 17134
* 17048 1
+ 70 11722
= 17136 17137
* 135 1
+ 423 59
= 17139 17140
all 17141
spec 80 5 1898
spec 17142 262 17143
spec 17138 2486 17144
subst 17050 17080 17053 17135 17145
subst 17050 17053 17041 17077 17146
* 17046 113
* 17048 3089
= 17149 17136
refl 17148
law 17151
subst 17150 113 2486 4151 17152
* 1 3089
= 17043 17154
spec 11355 5 11356
refl 17042
law 17157
subst 17155 590 17046 17156 17158
subst 17045 17148 17047 17153 17159
subst 17045 17047 17041 17147 17160
subst 17044 17042 17041 17161 17158
+ 11076 11872
+ 64 17163
+ 12006 17164
+ 11095 11897
+ 11896 17166
+ 17055 17167
= 17168 1
+ 12006 17163
+ 64 17170
+ 17055 17166
+ 11896 17172
= 17173 11915
= 17172 1
+ 12006 11872
+ 11076 17176
+ 17055 11897
+ 11095 17178
= 17179 11122
+ 17055 1
+ 1 17055
= 17181 17182
spec 15 12006 1898
spec 17183 11872 17184
refl 17177
law 17186
subst 17180 17176 17039 17185 17187
+ 17055 11122
+ 11095 17181
= 17189 17190
* 262 634
+ 17192 8
+ 17192 1
+ 5 17194
= 17193 17195
all 17196
spec 34 12006 1898
spec 17197 11076 17198
spec 17191 11872 17199
subst 17175 17177 17040 17188 17200
refl 17171
law 17202
subst 17174 17170 17040 17201 17203
+ 17055 11915
+ 11896 17181
= 17205 17206
spec 17197 64 17198
spec 17207 17163 17208
subst 17169 17171 17041 17204 17209
* 590 1
+ 11872 17211
+ 12006 17212
+ 17055 17029
= 17214 17181
= 17029 1
+ 64 11076
+ 11872 17217
+ 11896 11095
+ 11897 17219
= 17220 1
+ 11872 11076
+ 64 17222
+ 11897 11095
+ 11896 17224
= 17225 11915
spec 14076 11076 14077
refl 17223
law 17228
subst 17226 17222 17163 17227 17229
+ 11897 11915
= 17231 17073
spec 14238 64 14239
spec 17232 11076 17233
subst 17221 17223 17164 17230 17234
= 17029 13237
= 17028 1
* 17046 1
* 17048 5
= 17239 1
+ 59 11408
+ 69 11716
= 17242 1
+ 64 11408
+ 11896 11716
= 17245 11915
refl 17244
law 17247
subst 17246 11408 11076 11725 17248
= 17242 11729
refl 17241
law 17251
subst 17250 59 64 13297 17252
subst 17243 17244 17217 17249 17253
spec 17138 1 17144
subst 17240 17241 17217 17254 17255
= 17028 64
refl 17211
law 17258
subst 17257 590 17046 17156 17259
subst 17237 17238 17217 17256 17260
refl 17212
law 17262
subst 17236 17211 17217 17261 17263
subst 17216 17218 17164 17235 17264
refl 17213
law 17266
subst 17215 17212 17164 17265 17267
+ 1 17029
= 17030 17269
+ 17004 17212
refl 17271
law 17272
subst 17270 17004 12006 17095 17273
subst 17038 17213 17165 17268 17274
subst 17038 17165 17041 17210 17275
subst 17038 17041 17042 17162 17276
subst 17032 113 17 17037 17277
subst 17022 590 127 17027 17278
mp 17018 17019 17279
intro 17280
mp 17015 1898 17281
intro 17282
gen 17283
mp 116 1898 17284
intro 17285
dne 17286
mp 17009 1898 17287
intro 17288
gen 17289
mp 131 1898 17290
intro 17291
dne 17292
intro 17293
intro 17294
gen 17295
gen 17296
gen 17297
gen 17298
mp 158 17003 17299
intro 17300
+ 3034 1
= 17302 133
imp 17303 89
all 17304
imp 17305 89
+ 1487 1
= 17307 3034
imp 17308 89
all 17309
imp 17310 89
+ 3034 8
= 17312 133
spec 17309 8 1898
+ 1487 18
= 17315 2486
+ 11036 1
= 17315 17317
= 17315 1
+ 5 4018
+ 1 17320
+ 590 113
+ 11036 3089
= 1 17323
= 17323 1
+ 17046 2486
+ 17048 2450
= 17327 1
+ 1 4018
+ 5 17329
spec 32 4018 11510
+ 262 2486
+ 5 17332
+ 627 2450
+ 17 17334
= 17335 25
= 17334 1
+ 1 3034
+ 5 1487
= 17339 8
spec 11355 112 11356
refl 17338
law 17342
subst 17340 3034 4018 17341 17343
+ 634 8
+ 5 8762
= 17345 17346
all 17347
spec 34 262 1898
spec 17348 1 17349
spec 4096 112 17350
subst 17337 17338 17329 17344 17351
refl 17333
law 17353
subst 17336 17332 17329 17352 17354
+ 17048 1
+ 17 3158
= 17356 17357
spec 11152 262 11153
spec 17358 2486 17359
subst 17328 17333 17330 17355 17360
subst 17328 17330 17321 17331 17361
+ 17046 113
+ 17048 3089
= 17364 17356
refl 17363
law 17366
subst 17365 113 2486 4151 17367
+ 1 3089
= 17323 17369
refl 17322
law 17371
subst 17370 590 17046 17156 17372
subst 17325 17363 17326 17368 17373
subst 17325 17326 17321 17362 17374
subst 17324 17322 17321 17375 17372
+ 4018 13
+ 127 627
+ 17378 8016
= 17379 1
+ 1 17046
+ 112 17381
+ 5 17048
+ 127 17383
= 17384 1
+ 112 17046
+ 1 17386
+ 127 17048
+ 5 17388
= 17389 8
+ 127 25
= 17391 16956
spec 11651 5 11652
spec 17392 262 17393
refl 17387
law 17395
subst 17390 17386 17320 17394 17396
spec 4028 17046 11659
subst 17385 17387 17321 17397 17398
+ 262 13
+ 112 17400
+ 627 8016
+ 127 17402
= 17403 128
= 17402 1
+ 1 590
+ 5 11036
= 17407 8
refl 17406
law 17409
subst 17408 590 17046 17156 17410
spec 4096 5 17350
subst 17405 17406 17381 17411 17412
refl 17401
law 17414
subst 17404 17400 17381 17413 17415
+ 17378 1
+ 127 3158
= 17417 17418
+ 590 1
= 17420 11648
all 17421
spec 23 112 1898
spec 17422 262 17423
spec 17419 13 17424
subst 17380 17401 17382 17416 17425
subst 17380 17382 17321 17399 17426
+ 4018 8
+ 17378 18
= 17429 17417
refl 17428
law 17431
subst 17430 8 13 11452 17432
+ 1 18
= 17315 17434
refl 17312
law 17436
subst 17435 3034 4018 17341 17437
subst 17319 17428 17377 17433 17438
subst 17319 17377 17321 17427 17439
subst 17319 17321 17322 17376 17440
subst 17318 113 17 17037 17441
subst 17316 590 127 17027 17442
mp 17313 17314 17443
intro 17444
mp 17311 1898 17445
intro 17446
gen 17447
mp 116 1898 17448
intro 17449
dne 17450
mp 17306 1898 17451
intro 17452
gen 17453
mp 131 1898 17454
intro 17455
dne 17456
intro 17457
intro 17458
gen 17459
gen 17460
gen 17461
gen 17462
mp 145 17301 17463
intro 17464
= 4026 17
spec 15608 8 1898
+ 262 18
= 17468 1
= 17468 13
= 1 8697
subst 17471 3089 112 1898 8823
subst 4905 112 3089 17472 5143
+ 1 2450
+ 8697 5
= 1 17475
= 17475 1
+ 2460 5
= 17478 1
+ 5 2415
spec 32 127 11510
+ 17 590
= 17482 25
spec 4038 1 4039
refl 4027
law 17485
subst 17483 128 2415 17484 17486
+ 17 2203
= 2465 17488
spec 11152 127 11153
spec 17489 1 17490
subst 17479 4027 17480 17487 17491
subst 17479 17480 17474 17481 17492
= 17475 13
spec 4038 5 4039
refl 4047
law 17496
subst 17494 3089 2450 17495 17497
subst 17477 2451 17474 17493 17498
subst 17476 4047 17474 17499 17497
+ 127 13
+ 262 8016
= 17502 1
+ 5 8697
= 17504 8
refl 17369
law 17506
subst 17505 3089 2450 17495 17507
spec 4097 1 4098
spec 11650 5 17509
subst 17503 17369 17474 17508 17510
= 17468 2203
refl 4026
law 17513
subst 17512 8 13 11452 17514
subst 17469 17501 17474 17511 17515
subst 17469 17474 4047 17500 17516
subst 17470 3089 112 17473 17517
subst 17469 113 17 17037 17518
mp 17466 17467 17519
intro 17520
mp 15610 1898 17521
intro 17522
gen 17523
mp 116 1898 17524
intro 17525
dne 17526
mp 2303 1898 17527
intro 17528
gen 17529
mp 116 1898 17530
intro 17531
dne 17532
intro 17533
intro 17534
gen 17535
gen 17536
gen 17537
mp 126 17465 17538
intro 17539
= 2116 1
spec 106 0 1898
= 3702 1
subst 17543 5 1 1898 13816
mp 17541 17542 17544
intro 17545
intro 17546
gen 17547
gen 17548
mp 111 17540 17549
intro 17550
spec 100 51 1898
mp 2104 17552 2134
intro 17553
gen 17554
mp 103 17551 17555
intro 17556
spec 95 1 1898
spec 3 1 1898
mp 3 17558 17559
intro 17560
gen 17561
mp 98 17557 17562
intro 17563
= 2114 1
spec 90 0 1898
mp 17565 17566 2120
intro 17567
gen 17568
mp 93 17564 17569
intro 17570
* 69 193
* 5 193
* 17 17573
= 17572 17574
imp 84 17575
all 17576
* 59 0
* 1 0
* 5 17579
= 17578 17580
ind 84
* 69 0
= 17583 1
* 5 0
* 17 0
= 17586 70
= 1 17585
mul0 1
law 17589
refl 17579
law 17591
subst 17588 17579 0 17590 17592
refl 17585
law 17594
subst 17587 0 17579 17593 17595
= 1 17586
mul0 5
law 17598
subst 17597 17585 0 17599 17595
subst 15329 17585 17580 17596 17600
mul0 59
law 17602
subst 17584 0 17580 17601 17603
mp 17581 17582 17604
* 479 6
= 17606 1
+ 82 69
* 479 5
+ 17609 479
= 17610 1
+ 83 69
+ 14489 479
= 17613 1
+ 59 5
* 17 17615
+ 69 17
* 112 17617
= 17618 423
* 17 6
= 1 17620
mulS 5 1
law 17622
refl 17573
law 17624
subst 17621 17573 17615 17623 17625
refl 17616
law 17627
subst 17619 17615 17573 17626 17628
= 1 17618
+ 69 1
* 112 17631
+ 14489 423
= 17632 17633
spec 12093 59 12094
spec 17634 5 17635
subst 17630 17616 17612 17636 17628
subst 17614 17616 17574 17629 17637
= 17610 13602
refl 17608
law 17640
subst 17639 82 83 1898 17641
subst 17611 17612 17574 17638 17642
mulS 69 1
law 17644
subst 17607 17608 17574 17643 17645
intro 17646
gen 17647
mp 17577 17605 17648
gen 17649
gen 17650
mp 87 17571 17651
intro 17652
* 4898 5
= 17654 1
* 1 18
* 5 4898
= 17657 1
+ 13205 64
+ 11872 11896
= 17660 1
+ 70 64
+ 148 11896
+ 148 1
= 17663 17664
spec 66 1 1898
spec 65 5 17666
refl 17662
law 17668
subst 17665 64 59 17667 17669
+ 1 11896
= 17660 17671
spec 65 17 17666
refl 17659
law 17674
subst 17672 13205 70 17673 17675
subst 17661 17662 77 17670 17676
* 5 113
+ 11872 59
= 17678 17679
spec 73 17 11299
spec 17680 5 17681
subst 17658 17659 77 17677 17682
* 4898 1
* 1 4898
= 17684 17685
spec 66 18 1898
spec 17686 1 17687
subst 17655 17656 77 17683 17688
gen 17689
gen 17690
gen 17691
mp 81 17653 17692
intro 17693
* 17 16794
* 17 193
+ 69 17696
= 17695 17697
imp 72 17698
all 17699
* 5 2114
+ 59 17585
= 17701 17702
ind 72
* 17 2116
= 17705 1
= 69 1
+ 59 0
+ 69 0
= 17709 17631
refl 17708
law 17711
subst 17710 0 17585 17600 17712
= 1 17709
add0 59
law 17715
subst 17714 17708 59 17716 17712
subst 17707 17708 17702 17713 17717
= 17705 70
refl 17701
law 17720
subst 17719 2114 1 2120 17721
subst 17706 59 17702 17718 17722
mp 17703 17704 17723
* 112 16808
= 17725 1
* 17 9
* 112 287
= 17728 1
+ 68 17
* 112 18
+ 17731 112
= 17732 1
+ 71 17
+ 479 148
+ 17735 112
= 17736 1
+ 70 17
+ 69 17738
+ 148 112
+ 479 17740
+ 479 1
= 17741 17742
* 112 6
= 1 17744
mulS 17 1
law 17746
refl 17696
law 17748
subst 17745 17696 17738 17747 17749
refl 17739
law 17751
subst 17743 17738 17696 17750 17752
+ 17735 1
+ 479 17664
= 17754 17755
+ 11867 5
+ 17757 1
+ 11867 8
= 17758 17759
all 17760
spec 23 69 1898
spec 17761 70 17762
spec 17756 17 17763
subst 17737 17739 17697 17753 17764
= 17732 2486
refl 17730
law 17767
subst 17766 68 71 1898 17768
subst 17733 17734 17697 17765 17769
mulS 17 8
law 17771
subst 17729 17730 17697 17770 17772
= 17725 423
addS 5 1
law 17775
refl 17695
law 17777
subst 17774 16794 9 17776 17778
subst 17726 17727 17697 17773 17779
intro 17780
gen 17781
mp 17700 17724 17782
gen 17783
gen 17784
mp 75 17694 17785
intro 17786
= 17573 15802
imp 65 17788
all 17789
= 17579 48
ind 65
= 17585 1
* 0 5
= 1 17794
spec 49 1 1898
refl 48
law 17797
subst 17795 48 0 17796 17798
subst 17793 0 48 17799 17590
mp 17791 17792 17800
= 17620 1
= 17617 1
+ 64 5
* 6 17
= 1 17805
spec 62 1 1898
spec 61 5 17807
refl 15802
law 17809
subst 17806 15802 17804 17808 17810
= 17617 42
refl 17615
law 17813
subst 17812 59 64 1898 17814
subst 17803 17804 15802 17811 17815
subst 17802 17615 15802 17816 17623
intro 17817
gen 17818
mp 17790 17801 17819
gen 17820
mp 67 17787 17821
intro 17822
* 6 193
+ 17573 193
= 17824 17825
imp 61 17826
all 17827
+ 17579 0
= 15924 17829
ind 61
= 15928 1
+ 17585 0
= 1 17833
add0 17579
law 17835
refl 17829
law 17837
subst 17834 17829 17579 17836 17838
subst 15329 17579 17829 17839 17593
subst 17832 0 17829 17840 15932
mp 17830 17831 17841
* 168 6
= 17843 1
+ 14040 168
= 17845 1
+ 60 6
+ 69 5
+ 17848 168
= 17849 1
+ 60 5
s 17851
+ 17848 17
s 17853
= 17854 1
+ 17615 1
s 17856
+ 17617 5
s 17858
= 17859 1
+ 17615 193
+ 17617 6
= 17862 16796
refl 17861
law 17864
subst 17863 17615 17573 17626 17865
= 1 17862
addS 17615 1
law 17868
subst 17867 17861 17857 17869 17865
subst 17860 17861 17825 17866 17870
= 17854 193
+ 17848 1
+ 17631 5
= 17873 17874
+ 573 1
+ 17742 5
= 17876 17877
all 17878
spec 29 59 1898
spec 17879 1 17880
spec 17875 5 17881
refl 17852
law 17883
subst 17872 17851 17856 17882 17884
subst 17855 17857 17825 17871 17885
addS 60 5
law 17887
subst 17850 17852 17825 17886 17888
= 17845 16800
subst 17890 58 60 1898 16050
subst 17846 17847 17825 17889 17891
mulS 6 1
law 17893
subst 17844 16048 17825 17892 17894
intro 17895
gen 17896
mp 17828 17842 17897
gen 17898
mp 63 17823 17899
intro 17900
* 51 193
= 17902 193
imp 56 17903
all 17904
* 51 0
= 17906 0
ind 56
mul0 51
law 17909
mp 17907 17908 17910
* 51 6
= 17912 1
+ 55 51
+ 217 51
= 17915 1
+ 55 0
s 17917
+ 217 0
s 17919
= 17920 1
s 55
= 218 193
refl 17922
law 17924
subst 17923 55 1 1898 17925
= 17920 193
add0 55
law 17928
refl 17918
law 17930
subst 17927 17917 55 17929 17931
subst 17921 17922 193 17926 17932
addS 55 0
law 17934
subst 17916 17918 193 17933 17935
mulS 51 1
law 17937
subst 17913 17914 193 17936 17938
intro 17939
gen 17940
mp 17905 17911 17941
mp 57 17901 17942
intro 17943
= 11245 1
+ 17579 1
+ 17585 5
= 17947 1
= 17947 13
refl 17946
law 17950
subst 17949 17579 0 17590 17951
subst 17948 2 1 17559 17952
mulS 1 0
law 17954
subst 17945 17946 1 17953 17955
gen 17956
mp 54 17944 17957
intro 17958
* 0 193
= 17960 0
imp 49 17961
all 17962
* 0 0
= 17964 0
ind 49
mul0 0
law 17967
mp 17965 17966 17968
* 0 6
= 17970 1
+ 48 0
+ 17794 0
= 17973 1
add0 48
law 17975
subst 17974 48 0 1898 17976
mulS 0 1
law 17978
subst 17971 17972 0 17977 17979
intro 17980
gen 17981
mp 17963 17969 17982
mp 50 17959 17983
intro 17984
= 113 25
imp 17986 4698
= 128 8
= 127 5
imp 17988 17989
all 17990
spec 40 17 1898
spec 17991 5 17992
spec 17987 1 17993
= 135 1
= 16854 1
spec 14 5 2111
subst 17996 13 8 17997 1898
subst 17995 42 8 17998 16890
mp 36 17994 17999
intro 18000
gen 18001
gen 18002
gen 18003
mp 47 17985 18004
intro 18005
+ 17 193
= 18007 16794
imp 18008 37
imp 38 18009
all 18010
= 2116 2114
imp 18012 104
ind 38
subst 17543 2114 1 2120 1898
subst 3662 2116 1 18015 16813
intro 18016
mp 18013 18014 18017
= 16850 9
inj 25 8
law 18020
+ 112 6
= 18022 1
subst 18023 16794 9 17776 1898
= 1 18022
addS 17 1
law 18026
refl 18007
law 18028
subst 18025 18007 16850 18027 18029
subst 16852 18007 9 18024 18030
mp 18019 18021 18031
mp 36 1898 18032
intro 18033
intro 18034
gen 18035
mp 18011 18018 18036
gen 18037
gen 18038
mp 41 18006 18039
intro 18040
+ 112 18
= 18042 1
+ 4898 5
= 18044 1
+ 8016 1
+ 17 112
+ 18047 1
= 18048 11942
spec 11152 17 11153
spec 18049 1 18050
= 18044 13
spec 4104 5 4105
refl 19
law 18054
subst 18052 18 8016 18053 18055
subst 18045 18046 31 18051 18056
= 1 18044
+ 4898 1
= 18059 11941
spec 4049 5 4050
spec 18060 1 18061
subst 18058 19 20 18062 18055
subst 18043 19 31 18057 18063
gen 18064
gen 18065
gen 18066
mp 35 18041 18067
intro 18068
+ 17 13
+ 135 17
= 1 18071
spec 4049 1 4050
spec 11151 5 18073
refl 26
law 18075
subst 18072 26 18070 18074 18076
= 18042 113
refl 20
law 18079
subst 18078 8 13 11452 18080
subst 18043 18070 26 18077 18081
subst 18045 20 26 18082 18062
gen 18083
gen 18084
gen 18085
mp 30 18069 18086
intro 18087
+ 18 193
+ 17 16794
= 18089 18090
imp 21 18091
all 18092
+ 8 0
+ 5 2114
= 18094 18095
ind 21
+ 18 0
= 18098 1
= 18 25
= 1 2116
refl 2114
law 18102
subst 18101 2114 1 2120 18103
subst 18100 1 2114 18104 5215
add0 8
law 18106
subst 18099 8 18095 18105 18107
mp 18096 18097 18108
+ 4898 6
= 18110 1
s 19
s 18044
= 18113 1
s 20
s 18042
= 18116 1
+ 17 9
+ 112 287
= 18119 113
= 1 16808
subst 18121 16794 9 17776 16824
refl 18118
law 18123
subst 18120 9 16794 18122 18124
= 1 18119
addS 17 8
law 18127
subst 18126 18118 18115 18128 18124
subst 18117 18118 18090 18125 18129
= 18113 193
refl 18112
law 18132
subst 18131 19 20 1898 18133
subst 18114 18115 18090 18130 18134
addS 18 1
law 18136
subst 18111 18112 18090 18135 18137
intro 18138
gen 18139
mp 18093 18109 18140
gen 18141
gen 18142
mp 24 18088 18143
intro 18144
= 16794 13788
imp 14 18146
all 18147
= 2114 2
ind 14
+ 0 5
= 1 18151
refl 2
law 18153
subst 18152 2 1 17559 18154
subst 17541 1 2 18155 2120
mp 18149 18150 18156
= 287 1
s 13
= 1 13791
spec 11 1 1898
spec 10 5 18161
subst 18160 13788 18159 18162 13837
= 287 193
refl 9
law 18165
subst 18164 8 13 1898 18166
subst 18158 18159 13788 18163 18167
subst 16809 9 13788 18168 17776
intro 18169
gen 18170
mp 18148 18157 18171
gen 18172
mp 16 18145 18173
intro 18174
+ 6 193
s 16794
= 18176 18177
imp 10 18178
all 18179
+ 193 0
= 18181 2115
ind 10
+ 6 0
= 18184 1
subst 16747 1 2114 18104 2132
add0 193
law 18187
subst 18185 193 2115 18186 18188
mp 18182 18183 18189
+ 168 6
= 18191 1
s 7
s 13794
= 18194 1
s 9
s 287
= 18197 193
refl 18196
law 18199
subst 18198 9 16794 18122 18200
= 18194 193
refl 18193
law 18203
subst 18202 7 9 1898 18204
subst 18195 18196 18177 18201 18205
addS 6 1
law 18207
subst 18192 18193 18177 18206 18208
intro 18209
gen 18210
mp 18180 18190 18211
gen 18212
mp 12 18175 18213
intro 18214
+ 0 193
= 18216 193
imp 3 18217
all 18218
+ 0 0
= 18220 0
ind 3
add0 0
law 18223
mp 18221 18222 18224
+ 0 6
= 18226 1
s 2
s 18151
= 18229 193
refl 18228
law 18231
subst 18230 2 1 1898 18232
addS 0 1
law 18234
subst 18227 18228 193 18233 18235
intro 18236
gen 18237
mp 18219 18225 18238
mp 4 18215 18239"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 5
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 7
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
    (link Peanis.Theory.pa target part9.rest 5 result10
    (link Peanis.Theory.pa target part10.rest 9 result11
    (link Peanis.Theory.pa target part11.rest 7 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ n0)) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ n7)) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))) → False)) → False) → False)) → False))))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n4 + n5) = n0) → False)) → False))) → ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ (Nat.succ n8)) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))) → False)) → False) → False)) → False))))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((n4 + n6) = (Nat.succ n0)) → False)) → False) → (((∀ n6 : Nat, (((n5 + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((n4 + n6) = n1) → False)) → False)))))) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n2 + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False)) → ((((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n1) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ n0))) ∧ ((∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ n7)) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4))))))))) → (∃ n5 : Nat, ((n4 + n5) = n0)))) ∧ (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ (Nat.succ n8)) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5))))))))) → ((∃ n6 : Nat, ((n4 + n6) = (Nat.succ n0))) → ((∃ n6 : Nat, ((n5 + n6) = n0)) → (∃ n6 : Nat, ((n4 + n6) = n1))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3))))))))) → (((∃ n4 : Nat, ((n2 + n4) = n1)) → (∃ n4 : Nat, ((n3 + n4) = n0))) ∧ ((∃ n4 : Nat, ((n3 + n4) = n0)) → (∃ n4 : Nat, ((n2 + n4) = n1)))))))))) :=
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
