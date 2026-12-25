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
v n0
+ 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
+ 9 1
s 0
= 10 11
imp 12 5
all 13
imp 14 5
z
s 16
+ 17 1
v n1
* 17 19
s 20
= 18 21
imp 22 5
all 23
imp 24 5
* 1 21
+ 26 16
= 9 27
imp 28 5
all 29
imp 30 5
imp 31 5
imp 25 32
imp 33 5
s 17
+ 35 1
* 35 19
s 37
= 36 38
imp 39 5
all 40
imp 41 5
* 1 38
+ 43 17
= 9 44
imp 45 5
all 46
imp 47 5
imp 48 5
imp 42 49
imp 50 5
s 3
s 52
+ 53 1
v n8
= 54 55
imp 56 5
all 57
imp 58 5
s 9
+ 60 1
* 52 0
s 62
= 61 63
imp 64 5
all 65
imp 66 5
v n5
* 1 63
+ 69 9
= 68 70
imp 71 5
all 72
imp 73 5
imp 74 5
imp 67 75
imp 76 5
s 19
+ 78 1
* 53 0
s 80
= 79 81
imp 82 5
all 83
imp 84 5
* 1 81
+ 86 19
= 68 87
imp 88 5
all 89
imp 90 5
imp 91 5
imp 85 92
imp 93 5
+ 9 19
s 95
+ 96 1
s 53
* 98 0
s 99
= 97 100
imp 101 5
all 102
imp 103 5
* 1 100
+ 105 95
= 68 106
imp 107 5
all 108
imp 109 5
imp 110 5
imp 104 111
imp 112 5
imp 94 113
imp 77 114
imp 59 115
all 116
all 117
all 118
+ 52 1
s 68
* 121 19
s 122
= 120 123
imp 124 5
all 125
imp 126 5
* 1 123
+ 128 3
= 9 129
imp 130 5
all 131
imp 132 5
imp 133 5
imp 127 134
imp 135 5
imp 136 5
imp 119 137
imp 138 5
imp 139 5
imp 51 140
imp 141 5
imp 142 5
imp 34 143
imp 144 5
imp 145 5
all 146
imp 147 5
imp 148 5
all 149
imp 150 5
+ 19 1
= 152 68
imp 153 5
all 154
imp 155 5
imp 151 156
all 157
v n7
= 54 159
imp 160 5
all 161
imp 162 5
imp 163 115
all 164
all 165
all 166
* 11 19
s 168
= 120 169
imp 170 5
all 171
imp 172 5
* 1 169
+ 174 3
= 9 175
imp 176 5
all 177
imp 178 5
imp 179 5
imp 173 180
imp 181 5
imp 182 5
imp 167 183
imp 184 5
imp 185 5
imp 51 186
imp 187 5
imp 188 5
imp 34 189
imp 190 5
imp 191 5
all 192
imp 193 5
imp 194 5
all 195
imp 196 5
v n6
s 198
= 10 199
imp 200 5
all 201
imp 202 5
= 152 198
imp 204 5
all 205
imp 206 5
= 10 0
imp 208 5
all 209
imp 210 5
imp 207 211
imp 203 212
imp 197 213
all 214
all 215
imp 216 5
imp 158 217
imp 218 5
imp 219 5
imp 15 220
imp 221 5
= 152 52
imp 223 5
all 224
imp 225 5
= 152 0
imp 227 5
all 228
imp 229 5
imp 197 230
all 231
= 10 121
imp 233 5
all 234
imp 235 5
= 10 3
imp 237 5
all 238
imp 239 5
imp 156 240
imp 236 241
imp 197 242
all 243
all 244
imp 245 5
imp 232 246
imp 247 5
imp 248 5
imp 226 249
imp 250 5
= 10 19
imp 252 5
all 253
imp 254 5
imp 251 255
imp 222 256
imp 8 257
all 258
all 259
all 260
all 261"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
imp 186 89
imp 223 204
all 224
all 225
+ 51 1
* 51 5
s 228
= 227 229
imp 230 89
all 231
imp 232 89
* 1 229
+ 234 0
= 17 235
imp 236 89
all 237
imp 238 89
imp 239 89
imp 233 240
imp 241 89
s 51
+ 243 1
* 243 5
s 245
= 244 246
imp 247 89
all 248
imp 249 89
* 1 246
+ 251 51
= 17 252
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
s 112
s 260
+ 261 1
= 262 0
imp 263 89
all 264
imp 265 89
* 260 127
s 267
= 169 268
imp 269 89
all 270
imp 271 89
v n5
* 1 268
+ 274 17
= 273 275
imp 276 89
all 277
imp 278 89
imp 279 89
imp 272 280
imp 281 89
* 261 127
s 283
= 7 284
imp 285 89
all 286
imp 287 89
* 1 284
+ 289 5
= 273 290
imp 291 89
all 292
imp 293 89
imp 294 89
imp 288 295
imp 296 89
s 18
+ 298 1
s 261
* 300 127
s 301
= 299 302
imp 303 89
all 304
imp 305 89
* 1 302
+ 307 18
= 273 308
imp 309 89
all 310
imp 311 89
imp 312 89
imp 306 313
imp 314 89
imp 297 315
imp 282 316
imp 266 317
all 318
all 319
all 320
imp 242 89
imp 321 322
imp 323 89
imp 324 89
imp 259 325
imp 326 89
imp 327 89
imp 242 328
imp 329 89
imp 330 89
all 331
imp 332 89
imp 333 89
all 334
imp 335 89
= 227 6
imp 337 89
all 338
imp 339 89
all 340
= 262 51
imp 342 89
all 343
imp 344 89
imp 345 317
all 346
all 347
all 348
imp 259 89
imp 349 350
imp 351 89
imp 352 89
imp 259 353
imp 354 89
imp 355 89
imp 242 356
imp 357 89
imp 358 89
all 359
imp 360 89
imp 361 89
all 362
imp 363 89
= 7 260
imp 365 89
all 366
imp 367 89
* 260 1
+ 369 5
= 370 17
imp 371 89
all 372
imp 373 89
imp 374 89
imp 368 375
imp 376 89
imp 377 89
all 378
imp 379 89
all 380
all 381
* 168 112
s 383
= 7 384
imp 385 89
all 386
imp 387 89
* 384 1
+ 389 5
= 390 127
imp 391 89
all 392
imp 393 89
imp 394 89
imp 388 395
imp 396 89
* 1 384
+ 398 5
= 127 399
imp 400 89
all 401
imp 402 89
imp 403 89
imp 388 404
imp 405 89
imp 397 406
all 407
all 408
all 409
all 410
imp 406 89
all 412
imp 413 89
all 414
all 415
all 416
= 227 17
imp 418 89
all 419
imp 420 89
= 227 5
imp 422 89
all 423
imp 424 89
= 227 69
imp 426 89
all 427
imp 428 89
imp 425 429
imp 421 430
all 431
all 432
* 112 1
= 434 17
imp 435 89
all 436
imp 437 89
= 434 69
imp 439 89
all 440
imp 441 89
imp 438 442
all 443
all 444
all 445
imp 173 108
all 447
all 448
= 25 69
imp 450 89
all 451
imp 452 89
imp 425 453
all 454
all 455
= 8 112
imp 457 89
all 458
imp 459 89
= 59 17
imp 461 89
all 462
imp 463 89
imp 460 464
imp 425 465
all 466
imp 121 89
imp 467 468
imp 469 89
imp 470 89
imp 425 471
imp 472 89
imp 473 89
all 474
imp 475 89
all 476
all 477
imp 425 197
all 479
* 5 5
* 5 481
s 482
= 58 483
imp 484 89
all 485
imp 486 89
imp 425 487
all 488
* 112 17
* 490 59
* 148 70
= 491 492
all 493
all 494
all 495
all 496
= 227 127
imp 498 89
all 499
imp 500 89
= 8 127
imp 502 89
all 503
imp 504 89
= 59 273
imp 506 89
all 507
imp 508 89
imp 505 509
imp 425 510
all 511
= 25 112
imp 513 89
all 514
imp 515 89
* 168 273
s 517
* 518 5
* 260 273
s 520
* 521 1
s 522
= 519 523
imp 524 89
all 525
imp 526 89
imp 527 89
all 528
imp 529 89
imp 219 530
imp 516 531
imp 512 532
imp 501 533
all 534
all 535
all 536
all 537
s 70
* 5 539
+ 540 1
* 17 541
s 542
s 69
* 544 539
= 543 545
all 546
all 547
all 548
= 59 112
imp 550 89
all 551
imp 552 89
imp 204 553
imp 425 554
all 555
= 7 112
imp 557 89
all 558
imp 559 89
* 6 127
s 561
* 562 1
* 268 17
s 564
= 563 565
imp 566 89
all 567
imp 568 89
imp 560 569
all 570
imp 571 89
all 572
imp 573 89
imp 556 574
imp 421 575
all 576
all 577
s 369
+ 490 5
* 579 580
+ 17 581
* 1 580
+ 583 17
* 584 260
+ 585 5
= 582 586
all 587
all 588
all 589
all 590
* 268 1
= 592 5
imp 593 89
all 594
imp 595 89
+ 273 5
= 597 275
imp 598 89
all 599
imp 600 89
imp 601 89
imp 272 602
imp 603 89
imp 596 604
imp 282 605
all 606
all 607
all 608
all 609
all 610
= 227 112
imp 612 89
all 613
imp 614 89
= 59 127
imp 616 89
all 617
imp 618 89
imp 460 619
imp 425 620
all 621
= 5 275
imp 623 89
all 624
imp 625 89
imp 626 89
imp 272 627
imp 628 89
= 169 273
imp 630 89
all 631
imp 632 89
v n6
* 168 634
s 635
= 7 636
imp 637 89
all 638
imp 639 89
v n7
* 1 636
+ 642 5
= 641 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 640 648
imp 649 89
= 112 643
imp 651 89
all 652
imp 653 89
imp 654 89
imp 640 655
imp 656 89
imp 650 657
imp 633 658
all 659
all 660
imp 661 89
imp 629 662
imp 663 89
imp 664 89
all 665
imp 666 89
imp 460 667
imp 622 668
imp 615 669
all 670
all 671
all 672
all 673
imp 406 505
all 675
all 676
all 677
all 678
s 127
+ 680 1
s 273
= 681 682
imp 683 89
all 684
imp 685 89
* 680 5
+ 687 112
= 688 273
* 680 1
+ 690 17
= 691 273
imp 692 204
imp 689 693
imp 686 694
all 695
all 696
all 697
all 698
all 699
all 700
= 169 260
imp 702 89
all 703
imp 704 89
+ 369 17
= 706 127
imp 707 89
all 708
imp 709 89
imp 710 89
imp 705 711
imp 712 89
= 370 127
imp 714 89
all 715
imp 716 89
imp 717 89
imp 368 718
imp 719 89
imp 720 104
imp 713 721
all 722
all 723
all 724
all 725
imp 406 397
all 727
all 728
all 729
all 730
= 7 268
imp 732 89
all 733
imp 734 89
+ 274 5
= 273 736
imp 737 89
all 738
imp 739 89
imp 740 89
imp 735 741
imp 742 89
imp 743 104
imp 282 744
all 745
all 746
all 747
all 748
all 749
= 128 5
imp 751 89
all 752
imp 753 89
* 168 127
s 755
= 7 756
imp 757 89
all 758
imp 759 89
* 1 756
+ 761 5
= 112 762
imp 763 89
all 764
imp 765 89
imp 766 89
imp 760 767
imp 768 89
imp 650 769
imp 633 770
all 771
all 772
imp 773 89
all 774
imp 775 89
imp 754 776
imp 467 777
imp 425 778
all 779
all 780
all 781
all 782
+ 260 1
s 687
= 784 785
imp 786 89
all 787
imp 788 89
* 1 785
+ 790 112
= 17 791
imp 792 89
all 793
imp 794 89
imp 795 89
imp 789 796
imp 797 89
= 169 634
imp 799 89
all 800
imp 801 89
* 168 641
s 803
= 7 804
imp 805 89
all 806
imp 807 89
v n8
* 1 804
+ 810 5
= 809 811
imp 812 89
all 813
imp 814 89
imp 815 89
imp 808 816
imp 817 89
imp 818 406
imp 802 819
all 820
all 821
imp 822 89
imp 798 823
imp 824 89
imp 825 89
all 826
imp 827 89
imp 828 89
all 829
imp 830 89
all 831
all 832
all 833
all 834
* 168 809
s 836
= 7 837
imp 838 89
all 839
imp 840 89
v n9
* 1 837
+ 843 5
= 842 844
imp 845 89
all 846
imp 847 89
imp 848 89
imp 841 849
imp 850 89
imp 851 650
imp 633 852
all 853
all 854
= 169 112
imp 856 89
all 857
imp 858 89
= 273 762
imp 860 89
all 861
imp 862 89
imp 863 89
imp 760 864
imp 865 89
imp 866 650
imp 859 867
imp 855 868
all 869
all 870
all 871
all 872
all 873
all 874
all 875
s 641
= 262 877
imp 878 89
all 879
imp 880 89
imp 881 317
all 882
all 883
all 884
s 680
* 886 5
s 887
= 784 888
imp 889 89
all 890
imp 891 89
* 1 888
+ 893 112
= 17 894
imp 895 89
all 896
imp 897 89
imp 898 89
imp 892 899
imp 900 89
imp 901 89
imp 885 902
imp 903 89
imp 904 89
imp 259 905
imp 906 89
imp 907 89
imp 242 908
imp 909 89
imp 910 89
all 911
imp 912 89
imp 913 89
all 914
imp 915 89
= 262 809
imp 917 89
all 918
imp 919 89
imp 920 317
all 921
all 922
all 923
* 682 5
s 925
= 784 926
imp 927 89
all 928
imp 929 89
* 1 926
+ 931 112
= 17 932
imp 933 89
all 934
imp 935 89
imp 936 89
imp 930 937
imp 938 89
imp 939 89
imp 924 940
imp 941 89
imp 942 89
imp 259 943
imp 944 89
imp 945 89
imp 242 946
imp 947 89
imp 948 89
all 949
imp 950 89
imp 951 89
all 952
imp 953 89
s 809
s 955
= 262 956
imp 957 89
all 958
imp 959 89
imp 960 317
all 961
all 962
all 963
+ 112 127
s 965
+ 966 1
s 682
s 968
* 969 5
s 970
= 967 971
imp 972 89
all 973
imp 974 89
* 1 971
+ 976 965
= 17 977
imp 978 89
all 979
imp 980 89
imp 981 89
imp 975 982
imp 983 89
imp 984 89
imp 964 985
imp 986 89
imp 987 89
imp 259 988
imp 989 89
imp 990 89
imp 242 991
imp 992 89
imp 993 89
all 994
imp 995 89
imp 996 89
all 997
imp 998 89
imp 999 89
imp 954 1000
imp 1001 89
imp 1002 89
all 1003
imp 1004 89
imp 916 1005
all 1006
all 1007
imp 916 89
all 1009
imp 1010 89
all 1011
= 262 641
imp 1013 89
all 1014
imp 1015 89
imp 1016 317
all 1017
all 1018
all 1019
imp 798 89
imp 1020 1021
imp 1022 89
imp 1023 89
imp 259 1024
imp 1025 89
imp 1026 89
imp 242 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
all 1038
= 784 229
imp 1040 89
all 1041
imp 1042 89
+ 234 112
= 17 1044
imp 1045 89
all 1046
imp 1047 89
imp 1048 89
imp 1043 1049
imp 1050 89
imp 1051 89
imp 321 1052
imp 1053 89
imp 1054 89
imp 259 1055
imp 1056 89
imp 1057 89
imp 242 1058
imp 1059 89
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
all 1064
imp 1065 89
imp 1066 191
all 1067
= 784 246
imp 1069 89
all 1070
imp 1071 89
+ 251 112
= 17 1073
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
imp 1072 1078
imp 1079 89
imp 1080 89
imp 349 1081
imp 1082 89
imp 1083 89
imp 259 1084
imp 1085 89
imp 1086 89
imp 242 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
all 1093
imp 1094 89
= 1 51
imp 1095 1096
all 1097
s 877
= 262 1099
imp 1100 89
all 1101
imp 1102 89
imp 1103 317
all 1104
all 1105
all 1106
s 886
* 1108 5
s 1109
= 784 1110
imp 1111 89
all 1112
imp 1113 89
* 1 1110
+ 1115 112
= 17 1116
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
imp 1114 1121
imp 1122 89
imp 1123 89
imp 1107 1124
imp 1125 89
imp 1126 89
imp 259 1127
imp 1128 89
imp 1129 89
imp 242 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
= 262 842
imp 1139 89
all 1140
imp 1141 89
imp 1142 317
all 1143
all 1144
all 1145
s 634
* 1147 5
s 1148
= 681 1149
imp 1150 89
all 1151
imp 1152 89
* 1 1149
+ 1154 127
= 17 1155
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
imp 1153 1160
imp 1161 89
imp 1162 89
imp 1146 1163
imp 1164 89
imp 1165 89
imp 259 1166
imp 1167 89
imp 1168 89
imp 242 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
s 842
= 262 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 317
all 1183
all 1184
all 1185
s 1147
* 1187 5
s 1188
= 784 1189
imp 1190 89
all 1191
imp 1192 89
* 1 1189
+ 1194 112
= 17 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1193 1200
imp 1201 89
imp 1202 89
imp 1186 1203
imp 1204 89
imp 1205 89
imp 259 1206
imp 1207 89
imp 1208 89
imp 242 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
= 17 8
imp 1218 89
imp 1217 1219
imp 1220 89
imp 1221 89
imp 1177 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
imp 1138 1230
all 1231
all 1232
= 681 926
imp 1234 89
all 1235
imp 1236 89
+ 931 127
= 17 1238
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
imp 1237 1243
imp 1244 89
imp 1245 89
imp 924 1246
imp 1247 89
imp 1248 89
imp 259 1249
imp 1250 89
imp 1251 89
imp 242 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
imp 954 104
imp 1260 1261
all 1262
all 1263
= 262 955
imp 1265 89
all 1266
imp 1267 89
imp 1268 317
all 1269
all 1270
all 1271
* 968 5
s 1273
= 681 1274
imp 1275 89
all 1276
imp 1277 89
* 1 1274
+ 1279 127
= 17 1280
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
imp 1278 1285
imp 1286 89
imp 1287 89
imp 1272 1288
imp 1289 89
imp 1290 89
imp 259 1291
imp 1292 89
imp 1293 89
imp 242 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
= 784 1274
imp 1303 89
all 1304
imp 1305 89
+ 1279 112
= 17 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 1306 1312
imp 1313 89
imp 1314 89
imp 1272 1315
imp 1316 89
imp 1317 89
imp 259 1318
imp 1319 89
imp 1320 89
imp 242 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
imp 1329 104
imp 1302 1330
all 1331
all 1332
imp 1333 89
imp 1264 1334
imp 1335 89
all 1336
all 1264
+ 127 112
s 1339
+ 1340 1
= 1341 971
imp 1342 89
all 1343
imp 1344 89
+ 976 1339
= 17 1346
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
imp 1345 1351
imp 1352 89
imp 1353 89
imp 964 1354
imp 1355 89
imp 1356 89
imp 259 1357
imp 1358 89
imp 1359 89
imp 242 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 1329 1368
imp 1260 1369
all 1370
all 1371
all 1372
+ 682 1
= 1374 1149
imp 1375 89
all 1376
imp 1377 89
+ 1154 273
= 17 1379
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
imp 1378 1384
imp 1385 89
imp 1386 89
imp 1146 1387
imp 1388 89
imp 1389 89
imp 259 1390
imp 1391 89
imp 1392 89
imp 242 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
= 681 1189
imp 1402 89
all 1403
imp 1404 89
+ 1194 127
= 17 1406
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
imp 1405 1411
imp 1412 89
imp 1413 89
imp 1186 1414
imp 1415 89
imp 1416 89
imp 259 1417
imp 1418 89
imp 1419 89
imp 242 1420
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
s 1178
= 262 1429
imp 1430 89
all 1431
imp 1432 89
imp 1433 317
all 1434
all 1435
all 1436
s 1187
* 1438 5
s 1439
= 784 1440
imp 1441 89
all 1442
imp 1443 89
* 1 1440
+ 1445 112
= 17 1446
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
imp 1444 1451
imp 1452 89
imp 1453 89
imp 1437 1454
imp 1455 89
imp 1456 89
imp 259 1457
imp 1458 89
imp 1459 89
imp 242 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
= 1 18
imp 1468 1469
imp 1428 1470
imp 1401 1471
all 1472
all 1473
all 1474
all 1475
imp 1329 108
imp 1260 1477
all 1478
all 1479
all 1480
+ 842 641
= 262 1482
imp 1483 89
all 1484
imp 1485 89
imp 1486 317
all 1487
all 1488
all 1489
+ 634 127
s 1491
* 1492 5
s 1493
= 784 1494
imp 1495 89
all 1496
imp 1497 89
* 1 1494
+ 1499 112
= 17 1500
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
imp 1498 1505
imp 1506 89
imp 1507 89
imp 1490 1508
imp 1509 89
imp 1510 89
imp 259 1511
imp 1512 89
imp 1513 89
imp 242 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
all 1520
imp 1521 89
imp 1522 121
all 1523
all 1524
imp 1035 1525
all 1526
all 1527
imp 954 108
imp 1177 1529
imp 132 1530
all 1531
all 1532
all 1533
all 1534
= 8 273
imp 1536 89
all 1537
imp 1538 89
imp 954 1539
all 1540
= 1374 5
imp 1542 89
all 1543
imp 1544 89
imp 1329 1545
all 1546
imp 1547 89
imp 1541 1548
imp 1549 89
imp 1035 505
all 1551
= 681 5
imp 1553 89
all 1554
imp 1555 89
imp 916 1556
all 1557
imp 1558 89
imp 1552 1559
imp 1560 89
imp 1561 108
imp 1550 1562
imp 132 1563
all 1564
all 1565
all 1566
all 1567
= 681 112
imp 1569 89
all 1570
imp 1571 89
s 133
+ 1573 1
= 1574 135
imp 1575 89
all 1576
imp 1577 89
imp 108 1578
imp 1572 1579
all 1580
all 1581
all 1582
all 1583
imp 916 425
all 1585
all 1586
imp 1035 425
imp 421 1588
all 1589
all 1590
= 244 112
imp 1592 89
all 1593
imp 1594 89
imp 1329 186
imp 1260 1596
imp 1595 1597
all 1598
all 1599
all 1600
+ 5 51
= 25 1602
imp 1603 89
all 1604
imp 1605 89
imp 1035 1606
all 1607
all 1608
= 8 168
imp 1610 89
all 1611
imp 1612 89
imp 1035 460
all 1614
= 25 680
imp 1616 89
all 1617
imp 1618 89
imp 505 516
imp 1619 1620
imp 1035 1621
all 1622
all 1623
imp 1624 89
imp 1615 1625
imp 1626 89
imp 1627 89
imp 1613 1628
imp 1629 89
= 784 5
imp 1631 89
all 1632
imp 1633 89
imp 916 1634
all 1635
imp 1636 89
imp 1615 1637
imp 1638 89
imp 1630 1639
all 1640
all 1641
+ 273 1
= 1643 127
imp 1644 89
all 1645
imp 1646 89
= 784 1149
imp 1648 89
all 1649
imp 1650 89
+ 1154 112
= 17 1652
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
imp 1651 1657
imp 1658 89
imp 1659 89
imp 1146 1660
imp 1661 89
imp 1662 89
imp 259 1663
imp 1664 89
imp 1665 89
imp 242 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
= 8 634
imp 1675 89
all 1676
imp 1677 89
imp 1674 1678
all 1679
+ 1147 1
= 1681 5
imp 1682 89
all 1683
imp 1684 89
imp 1217 1685
all 1686
imp 1687 89
imp 1680 1688
imp 1689 89
imp 1035 1539
all 1691
imp 916 1545
all 1693
imp 1694 89
imp 1692 1695
imp 1696 89
imp 1697 121
imp 1690 1698
imp 1647 1699
+ 634 1
= 1701 273
imp 1702 89
all 1703
imp 1704 89
= 8 641
imp 1706 89
all 1707
imp 1708 89
imp 954 1709
all 1710
+ 877 1
= 1712 5
imp 1713 89
all 1714
imp 1715 89
imp 1329 1716
all 1717
imp 1718 89
imp 1711 1719
imp 1720 89
imp 1035 1678
all 1722
imp 916 1685
all 1724
imp 1725 89
imp 1723 1726
imp 1727 89
imp 1728 108
imp 1721 1729
imp 1705 1730
all 1731
+ 641 1
= 1733 112
imp 1734 89
all 1735
imp 1736 89
= 8 809
imp 1738 89
all 1739
imp 1740 89
imp 954 1741
all 1742
+ 955 1
= 1744 5
imp 1745 89
all 1746
imp 1747 89
imp 1329 1748
all 1749
imp 1750 89
imp 1743 1751
imp 1752 89
imp 1753 1562
imp 1737 1754
all 1755
all 1756
hyp
spec 1567 112 1758
spec 1757 17 1759
spec 1732 5 1760
spec 1700 1 1761
mp 132 1762 1758
= 25 1147
imp 1764 89
all 1765
imp 1766 89
= 25 127
imp 1768 89
all 1769
imp 1770 89
imp 1678 1771
imp 1767 1772
imp 1035 1773
all 1774
all 1775
imp 1776 89
imp 1541 1777
imp 1778 89
imp 1779 89
imp 1619 1780
imp 1781 89
= 8 682
imp 1783 89
all 1784
imp 1785 89
= 25 877
imp 1787 89
all 1788
imp 1789 89
imp 1709 516
imp 1790 1791
imp 1035 1792
all 1793
all 1794
imp 1795 89
imp 1723 1796
imp 1797 89
imp 1798 89
imp 1786 1799
imp 1800 89
imp 1801 1728
spec 1641 112 1758
spec 1802 5 1803
mp 1782 1804 1758
mp 1550 1763 1805
= 8 260
imp 1807 89
all 1808
imp 1809 89
= 25 682
imp 1811 89
all 1812
imp 1813 89
imp 1539 516
imp 1814 1815
imp 1035 1816
all 1817
all 1818
imp 1819 89
imp 1552 1820
imp 1821 89
imp 1822 89
imp 1810 1823
imp 1824 89
= 8 680
imp 1826 89
all 1827
imp 1828 89
imp 1678 516
imp 1767 1830
imp 1035 1831
all 1832
all 1833
imp 1834 89
imp 1692 1835
imp 1836 89
imp 1837 89
imp 1829 1838
imp 1839 89
imp 1840 1697
spec 1641 17 1758
spec 1841 1 1842
mp 1825 1843 1758
mp 1561 1806 1844
intro 1845
intro 1846
intro 1847
gen 1848
gen 1849
gen 1850
gen 1851
intro 1852
mp 1627 1758 1758
intro 1854
intro 1855
mp 1629 1758 1856
intro 1857
dne 1858
mp 1615 1758 1758
intro 1860
intro 1861
mp 1626 1859 1862
intro 1863
dne 1864
mp 1615 1758 1865
imp 460 89
spec 221 1 1758
spec 220 17 1868
= 169 17
imp 1870 89
all 1871
imp 1872 89
spec 181 5 1758
= 784 680
imp 1875 89
all 1876
imp 1877 89
= 784 112
imp 1879 89
all 1880
imp 1881 89
imp 505 1882
imp 1878 1883
imp 1329 1884
imp 1539 1771
imp 1814 1886
imp 1035 1887
all 1888
imp 954 505
all 1890
all 1889
imp 1892 89
imp 1891 1893
= 25 260
imp 1895 89
all 1896
imp 1897 89
imp 1894 89
imp 1899 89
imp 1898 1900
mp 1899 1758 1758
intro 1902
intro 1903
mp 1901 1758 1904
intro 1905
dne 1906
mp 1892 1758 1758
intro 1908
intro 1909
mp 1894 1907 1910
intro 1911
dne 1912
spec 1889 6 1913
spec 1885 1 1914
mp 916 1915 1758
= 784 168
imp 1917 89
all 1918
imp 1919 89
imp 186 1634
imp 1920 1921
= 681 17
imp 1923 89
all 1924
imp 1925 89
imp 108 1556
imp 1926 1927
all 1928
spec 125 6 1758
spec 1929 193 1930
spec 1922 168 1931
= 169 168
imp 1933 89
all 1934
imp 1935 89
= 784 260
imp 1937 89
all 1938
imp 1939 89
imp 1634 1634
imp 1940 1941
spec 1929 6 1930
spec 1942 193 1943
= 6 6
= 168 1
imp 1946 1634
spec 110 6 1758
spec 1947 6 1948
refl 6
law 1950
mp 1945 1949 1951
mp 1936 1944 1952
+ 1602 1
= 1954 6
imp 1955 89
all 1956
imp 1957 89
= 169 1602
imp 1959 89
all 1960
imp 1961 89
+ 17 51
= 784 1963
imp 1964 89
all 1965
imp 1966 89
+ 1963 1
= 1968 5
imp 1969 89
all 1970
imp 1971 89
imp 1972 1634
imp 1967 1973
+ 1 51
spec 1929 1975 1930
spec 1974 193 1976
= 784 1602
imp 1978 89
all 1979
imp 1980 89
imp 1329 1981
spec 1608 6 1758
spec 1982 1 1983
mp 916 1984 1758
mp 1962 1977 1985
= 1975 193
= 1602 1
imp 1988 1972
spec 110 1975 1758
spec 1989 193 1990
= 1 6
= 6 1
spec 15 1 1758
spec 14 51 1994
= 1 1602
+ 1 0
s 1997
+ 5 0
s 1999
= 2000 193
add0 1
law 2002
refl 1998
law 2004
subst 2001 1997 1 2003 2005
addS 1 0
law 2007
subst 1988 1998 193 2006 2008
refl 1975
law 2010
subst 1996 1975 193 2009 2011
subst 1993 1975 227 1995 2012
refl 193
law 2014
subst 1992 193 227 2013 2015
subst 1988 227 193 2016 1995
mp 1987 1991 2017
mp 1958 1986 2018
mp 173 1953 2019
mp 173 1932 2020
spec 175 1 1758
spec 174 17 2022
mp 460 2023 1758
mp 368 2021 2024
mp 705 1916 2025
mp 460 2026 1758
mp 1873 1874 2027
intro 2028
mp 1867 1869 2029
intro 2030
gen 2031
mp 1636 1866 2032
intro 2033
intro 2034
gen 2035
gen 2036
mp 1642 1853 2037
intro 2038
imp 916 1962
all 2040
imp 1608 2041
all 2042
= 2 1602
imp 2044 89
all 2045
imp 2046 89
imp 1066 2047
all 2048
ind 1608
spec 97 1975 1758
intro 2051
gen 2052
mp 2049 2050 2053
subst 1996 1975 227 1995 2011
subst 1993 227 1975 2055 2013
= 784 6
imp 2057 89
all 2058
imp 2059 89
imp 121 2060
spec 175 5 1758
spec 2061 1 2062
= 25 51
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
imp 954 89
all 2069
spec 1038 5 1758
= 1954 17
imp 2072 89
all 2073
imp 2074 89
= 113 1602
imp 2076 89
all 2077
imp 2078 89
= 128 1963
imp 2080 89
all 2081
imp 2082 89
imp 1972 754
imp 2083 2084
= 1643 17
imp 2086 89
all 2087
imp 2088 89
= 1643 5
imp 2090 89
all 2091
imp 2092 89
imp 108 2093
imp 2089 2094
all 2095
spec 125 17 1758
spec 2096 1975 2097
spec 2085 5 2098
= 128 1602
imp 2100 89
all 2101
imp 2102 89
imp 1674 2103
spec 2104 1 1758
mp 954 2105 1758
mp 2079 2099 2106
= 244 127
imp 2108 89
all 2109
imp 2110 89
imp 1217 186
imp 1177 2112
imp 2111 2113
= 244 273
imp 2115 89
all 2116
imp 2117 89
v n10
= 262 2119
imp 2120 89
all 2121
imp 2122 89
imp 2123 317
all 2124
all 2125
all 2126
* 877 5
s 2128
= 681 2129
imp 2130 89
all 2131
imp 2132 89
* 1 2129
+ 2134 127
= 17 2135
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
imp 2133 2140
imp 2141 89
imp 2142 89
imp 2127 2143
imp 2144 89
imp 2145 89
imp 259 2146
imp 2147 89
imp 2148 89
imp 242 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
s 2119
= 262 2158
imp 2159 89
all 2160
imp 2161 89
imp 2162 317
all 2163
all 2164
all 2165
* 1099 5
s 2167
= 784 2168
imp 2169 89
all 2170
imp 2171 89
* 1 2168
+ 2173 112
= 17 2174
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
imp 2172 2179
imp 2180 89
imp 2181 89
imp 2166 2182
imp 2183 89
imp 2184 89
imp 259 2185
imp 2186 89
imp 2187 89
imp 242 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2196 186
imp 2157 2197
imp 2118 2198
all 2199
spec 1600 17 1758
spec 2200 1 2201
spec 2114 5 2202
= 113 51
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
imp 754 89
= 7 127
imp 2210 89
all 2211
imp 2212 89
imp 2209 2213
spec 221 17 1758
spec 2214 51 2215
mp 2208 2216 1758
mp 1595 2203 2217
mp 954 2218 1758
mp 1302 2219 1758
subst 460 193 1975 2056 2220
mp 2075 2107 2221
mp 117 1758 2222
intro 2223
gen 2224
mp 2070 2071 2225
intro 2226
dne 2227
mp 108 1758 2228
intro 2229
imp 425 121
imp 2207 2231
= 128 17
imp 2233 89
all 2234
imp 2235 89
imp 108 754
imp 2236 2237
all 2238
spec 125 5 1758
spec 2239 51 2240
spec 2232 1 2241
mp 2067 2242 1758
= 227 168
imp 2244 89
all 2245
imp 2246 89
= 227 260
imp 2248 89
all 2249
imp 2250 89
imp 1329 425
imp 2251 2252
spec 1590 6 1758
spec 2253 1 2254
spec 340 5 1758
mp 2247 2255 2256
mp 916 2257 1758
mp 425 2243 2258
mp 108 1758 2259
intro 2260
mp 2068 2230 2261
intro 2262
dne 2263
mp 108 2063 2264
subst 1634 193 1975 2056 2265
intro 2266
gen 2267
intro 2268
gen 2269
mp 2043 2054 2270
mp 1609 2039 2271
intro 2272
= 112 193
imp 2274 89
all 2275
spec 479 17 1758
= 227 243
imp 2278 89
all 2279
imp 2280 89
= 244 5
imp 2282 89
all 2283
imp 2284 89
imp 2285 425
imp 2281 2286
imp 108 425
imp 421 2288
all 2289
spec 125 51 1758
spec 2290 243 2291
spec 2287 17 2292
spec 102 51 1758
mp 2281 2293 2294
mp 1595 2295 1758
mp 615 2277 2296
= 784 17
imp 2298 89
all 2299
imp 2300 89
spec 1038 1 1758
+ 0 127
s 2303
+ 2304 1
= 2305 112
imp 2306 89
all 2307
imp 2308 89
= 681 2304
imp 2310 89
all 2311
imp 2312 89
+ 0 273
s 2314
= 1374 2315
imp 2316 89
all 2317
imp 2318 89
+ 2315 1
= 2320 5
imp 2321 89
all 2322
imp 2323 89
imp 2324 1545
imp 2319 2325
= 1681 17
imp 2327 89
all 2328
imp 2329 89
imp 108 1685
imp 2330 2331
all 2332
+ 0 112
s 2334
spec 125 260 1758
spec 2333 2335 2336
spec 2326 17 2337
= 260 2335
= 680 1
imp 2340 1545
spec 110 260 1758
spec 2341 2335 2342
+ 51 112
= 1 2304
= 2304 1
+ 112 51
+ 1 127
= 128 2348
spec 15 112 1758
spec 2349 51 2350
+ 127 51
= 1 2352
= 2352 1
+ 112 0
s 2355
+ 127 0
s 2357
= 2358 193
add0 112
law 2360
refl 2356
law 2362
subst 2359 2355 112 2361 2363
addS 112 0
law 2365
subst 2354 2356 260 2364 2366
refl 2347
law 2368
subst 2353 2347 260 2367 2369
= 2304 193
spec 3 112 1758
refl 2335
law 2373
subst 2371 2334 112 2372 2374
subst 2346 260 2347 2370 2375
subst 2346 2347 2344 2351 2376
subst 2345 2335 2344 2377 2374
subst 2340 2347 2344 2351 2370
subst 2340 2344 2335 2378 2379
mp 2339 2343 2380
mp 2313 2338 2381
+ 5 127
+ 2383 1
= 2384 112
imp 2385 89
all 2386
imp 2387 89
= 2305 2383
imp 2389 89
all 2390
imp 2391 89
+ 17 273
= 2320 2393
imp 2394 89
all 2395
imp 2396 89
+ 2393 1
= 2398 5
imp 2399 89
all 2400
imp 2401 89
imp 2402 2324
imp 2397 2403
+ 0 634
s 2405
+ 2406 1
= 2407 17
imp 2408 89
all 2409
imp 2410 89
= 2407 5
imp 2412 89
all 2413
imp 2414 89
imp 108 2415
imp 2411 2416
all 2417
+ 1 112
spec 125 2335 1758
spec 2418 2419 2420
spec 2404 17 2421
= 128 127
imp 2423 89
all 2424
imp 2425 89
= 2320 18
imp 2427 89
all 2428
imp 2429 89
imp 2093 2430
imp 421 2431
+ 0 17
s 2433
+ 2434 1
= 2435 135
imp 2436 89
all 2437
imp 2438 89
imp 108 2439
imp 615 2440
all 2441
all 2442
spec 1583 0 1758
spec 2443 1 2444
spec 2442 112 2445
spec 2432 112 2446
imp 954 425
imp 615 2448
spec 1590 5 1758
spec 2449 1 2450
= 244 168
imp 2452 89
all 2453
imp 2454 89
= 244 6
imp 2456 89
all 2457
imp 2458 89
imp 2459 425
spec 448 51 1758
spec 2460 5 2461
subst 2285 127 6 1758 1758
mp 2455 2462 2463
mp 421 2451 2464
mp 1035 2465 1758
mp 425 2447 2466
spec 92 112 1758
mp 2426 2467 2468
mp 2392 2422 2469
= 2419 17
= 2383 1
imp 2472 2402
spec 110 2419 1758
spec 2473 17 2474
= 1 112
= 1374 1110
imp 2477 89
all 2478
imp 2479 89
+ 1115 273
= 17 2481
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
imp 2480 2486
imp 2487 89
imp 2488 89
imp 1107 2489
imp 2490 89
imp 2491 89
imp 259 2492
imp 2493 89
imp 2494 89
imp 242 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
= 1681 888
imp 2504 89
all 2505
imp 2506 89
+ 893 634
= 17 2508
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
imp 2507 2513
imp 2514 89
imp 2515 89
imp 885 2516
imp 2517 89
imp 2518 89
imp 259 2519
imp 2520 89
imp 2521 89
imp 242 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
= 1712 1274
imp 2531 89
all 2532
imp 2533 89
+ 1279 641
= 17 2535
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
imp 2534 2540
imp 2541 89
imp 2542 89
imp 1272 2543
imp 2544 89
imp 2545 89
imp 259 2546
imp 2547 89
imp 2548 89
imp 242 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
= 784 971
imp 2558 89
all 2559
imp 2560 89
+ 976 112
= 17 2562
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
imp 2561 2567
imp 2568 89
imp 2569 89
imp 964 2570
imp 2571 89
imp 2572 89
imp 259 2573
imp 2574 89
imp 2575 89
imp 242 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
= 1 2383
imp 2584 2585
imp 2557 2586
imp 1260 2587
= 1374 2129
imp 2589 89
all 2590
imp 2591 89
+ 2134 273
= 17 2593
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
imp 2592 2598
imp 2599 89
imp 2600 89
imp 2127 2601
imp 2602 89
imp 2603 89
imp 259 2604
imp 2605 89
imp 2606 89
imp 242 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
= 681 2168
imp 2616 89
all 2617
imp 2618 89
+ 2173 127
= 17 2620
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
imp 2619 2625
imp 2626 89
imp 2627 89
imp 2166 2628
imp 2629 89
imp 2630 89
imp 259 2631
imp 2632 89
imp 2633 89
imp 242 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
s 2158
= 262 2643
imp 2644 89
all 2645
imp 2646 89
imp 2647 317
all 2648
all 2649
all 2650
s 1099
* 2652 5
s 2653
= 784 2654
imp 2655 89
all 2656
imp 2657 89
* 1 2654
+ 2659 112
= 17 2660
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
imp 2658 2665
imp 2666 89
imp 2667 89
imp 2651 2668
imp 2669 89
imp 2670 89
imp 259 2671
imp 2672 89
imp 2673 89
imp 242 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2682 1469
imp 2642 2683
imp 2615 2684
all 2685
all 2686
spec 1475 5 1758
spec 2687 1 2688
spec 1473 112 2689
spec 2588 17 2690
mp 1035 2691 1758
= 262 634
imp 2693 89
all 2694
imp 2695 89
imp 2696 317
all 2697
all 2698
all 2699
* 260 5
s 2701
= 1712 2702
imp 2703 89
all 2704
imp 2705 89
* 1 2702
+ 2707 641
= 17 2708
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
imp 2706 2713
imp 2714 89
imp 2715 89
imp 2700 2716
imp 2717 89
imp 2718 89
imp 259 2719
imp 2720 89
imp 2721 89
imp 242 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
subst 2730 127 6 1758 1758
mp 2530 2692 2731
= 1681 2702
imp 2733 89
all 2734
imp 2735 89
+ 2707 634
= 17 2737
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
imp 2736 2742
imp 2743 89
imp 2744 89
imp 2700 2745
imp 2746 89
imp 2747 89
imp 259 2748
imp 2749 89
imp 2750 89
imp 242 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
s 6
= 682 193
refl 680
law 2762
subst 2761 127 6 1758 2763
subst 2759 680 2760 2764 1758
mp 2503 2732 2765
refl 17
law 2767
subst 2476 17 2419 2766 2768
mp 2471 2475 2769
mp 2388 2470 2770
mp 2309 2382 2771
mp 1572 1758 2772
intro 2773
gen 2774
mp 1037 2302 2775
intro 2776
dne 2777
mp 2301 1758 2778
intro 2779
gen 2780
mp 2276 2297 2781
intro 2782
dne 2783
intro 2784
intro 2785
intro 2786
gen 2787
gen 2788
gen 2789
mp 1601 2273 2790
intro 2791
= 17 193
imp 2793 89
all 2794
spec 479 5 1758
mp 421 2796 1758
= 262 1147
imp 2798 89
all 2799
imp 2800 89
imp 2801 317
all 2802
all 2803
all 2804
* 261 5
s 2806
= 681 2807
imp 2808 89
all 2809
imp 2810 89
* 1 2807
+ 2812 127
= 17 2813
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
imp 2811 2818
imp 2819 89
imp 2820 89
imp 2805 2821
imp 2822 89
imp 2823 89
imp 259 2824
imp 2825 89
imp 2826 89
imp 242 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
spec 1586 1 1758
spec 1585 5 2836
= 1374 2702
imp 2838 89
all 2839
imp 2840 89
+ 2707 273
= 17 2842
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
imp 2841 2847
imp 2848 89
imp 2849 89
imp 2700 2850
imp 2851 89
imp 2852 89
imp 259 2853
imp 2854 89
imp 2855 89
imp 242 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
subst 2864 17 193 1758 1758
mp 2835 2837 2865
mp 421 1758 2866
intro 2867
gen 2868
mp 2795 2797 2869
intro 2870
dne 2871
intro 2872
intro 2873
gen 2874
gen 2875
mp 1591 2792 2876
intro 2877
imp 1138 425
all 2879
imp 1586 2880
all 2881
imp 1095 425
all 2883
ind 1586
= 1 5
spec 1097 1 1758
mp 1095 2887 1758
refl 1
law 2889
subst 2886 1 51 2888 2890
spec 92 51 1758
subst 425 51 1 2891 2892
intro 2893
gen 2894
mp 2884 2885 2895
imp 1329 89
all 2897
spec 1038 6 1758
spec 2290 1 2291
spec 2289 5 2900
imp 1217 425
spec 2902 1 1758
mp 1329 2903 1758
mp 425 2901 2904
= 681 971
imp 2906 89
all 2907
imp 2908 89
+ 976 127
= 17 2910
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
imp 2909 2915
imp 2916 89
imp 2917 89
imp 964 2918
imp 2919 89
imp 2920 89
imp 259 2921
imp 2922 89
imp 2923 89
imp 242 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 1468 108
imp 1428 2933
imp 2682 108
imp 2642 2935
all 2936
spec 1480 168 1758
spec 2937 1 2938
spec 2934 5 2939
mp 1329 2940 1758
mp 2932 2941 1758
mp 204 2905 2942
mp 421 1758 2943
intro 2944
gen 2945
mp 2898 2899 2946
intro 2947
dne 2948
intro 2949
gen 2950
intro 2951
gen 2952
mp 2882 2896 2953
mp 1587 2878 2954
intro 2955
+ 680 17
+ 2957 1
= 2958 135
imp 2959 89
all 2960
imp 2961 89
= 1574 2957
imp 2963 89
all 2964
imp 2965 89
+ 273 112
s 2967
+ 2968 1
+ 682 112
= 2969 2970
imp 2971 89
all 2972
imp 2973 89
+ 2970 1
= 2975 5
imp 2976 89
all 2977
imp 2978 89
= 2969 5
imp 2980 89
all 2981
imp 2982 89
imp 2979 2983
imp 2974 2984
+ 1492 1
= 2986 17
imp 2987 89
all 2988
imp 2989 89
= 2986 5
imp 2991 89
all 2992
imp 2993 89
imp 108 2994
imp 2990 2995
all 2996
+ 260 5
s 135
spec 125 2999 1758
spec 2997 2998 3000
spec 2985 25 3001
= 2999 2998
= 1573 1
imp 3004 2983
spec 110 2999 1758
spec 3005 2998 3006
= 1 2957
s 128
= 681 3009
spec 11 112 1758
spec 3010 5 3011
refl 2998
law 3013
subst 3008 2998 2999 3012 3014
mp 3003 3007 3015
mp 2966 3002 3016
= 1374 127
imp 3018 89
all 3019
imp 3020 89
+ 127 5
= 2975 3022
imp 3023 89
all 3024
imp 3025 89
imp 121 3026
imp 3021 3027
= 1681 273
imp 3029 89
all 3030
imp 3031 89
+ 1147 17
+ 3033 1
= 3034 597
imp 3035 89
all 3036
imp 3037 89
imp 108 3038
imp 3032 3039
all 3040
= 1712 112
imp 3042 89
all 3043
imp 3044 89
+ 877 17
+ 3046 1
= 3047 135
imp 3048 89
all 3049
imp 3050 89
imp 108 3051
imp 3045 3052
all 3053
all 3054
spec 144 260 1758
spec 3055 17 3056
spec 3041 5 3057
spec 3028 1 3058
mp 1572 3059 1758
mp 108 3060 1758
mp 2962 3017 3061
intro 3062
intro 3063
gen 3064
gen 3065
gen 3066
gen 3067
mp 1584 2956 3068
intro 3069
imp 219 89
spec 225 1 1758
spec 224 5 3072
= 1374 273
imp 3074 89
all 3075
imp 3076 89
spec 181 127 1758
= 1712 17
imp 3079 89
all 3080
imp 3081 89
imp 108 1716
imp 3082 3083
all 3084
spec 125 680 1758
spec 3085 1 3086
spec 2332 127 3087
mp 1687 1758 1758
intro 3089
intro 3090
mp 1689 1758 3091
intro 3092
dne 3093
spec 1686 1 3094
mp 1329 3095 1758
mp 1545 3088 3096
= 25 273
imp 3098 89
all 3099
imp 3100 89
imp 121 108
imp 516 3102
spec 125 1 1758
spec 124 5 3104
spec 3103 127 3105
= 784 127
imp 3107 89
all 3108
imp 3109 89
= 681 273
imp 3111 89
all 3112
imp 3113 89
= 784 2129
imp 3115 89
all 3116
imp 3117 89
+ 2134 112
= 17 3119
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
imp 3118 3124
imp 3125 89
imp 3126 89
imp 2127 3127
imp 3128 89
imp 3129 89
imp 259 3130
imp 3131 89
imp 3132 89
imp 242 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3141 108
imp 1428 3142
imp 3114 3143
= 1374 634
imp 3145 89
all 3146
imp 3147 89
v n11
= 262 3149
imp 3150 89
all 3151
imp 3152 89
imp 3153 317
all 3154
all 3155
all 3156
* 955 5
s 3158
= 784 3159
imp 3160 89
all 3161
imp 3162 89
* 1 3159
+ 3164 112
= 17 3165
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
imp 3163 3170
imp 3171 89
imp 3172 89
imp 3157 3173
imp 3174 89
imp 3175 89
imp 259 3176
imp 3177 89
imp 3178 89
imp 242 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3187 108
imp 2642 3188
imp 3148 3189
all 3190
= 1681 112
imp 3192 89
all 3193
imp 3194 89
s 3149
= 262 3196
imp 3197 89
all 3198
imp 3199 89
imp 3200 317
all 3201
all 3202
all 3203
* 956 5
s 3205
= 681 3206
imp 3207 89
all 3208
imp 3209 89
* 1 3206
+ 3211 127
= 17 3212
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
imp 3210 3217
imp 3218 89
imp 3219 89
imp 3204 3220
imp 3221 89
imp 3222 89
imp 259 3223
imp 3224 89
imp 3225 89
imp 242 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
imp 3234 1529
imp 3195 3235
all 3236
all 3237
spec 1534 168 1758
spec 3238 112 3239
spec 3191 1 3240
spec 3144 5 3241
mp 3110 3242 1758
mp 1329 3243 1758
mp 1177 3244 1758
mp 204 3106 3245
= 25 634
imp 3247 89
all 3248
imp 3249 89
= 113 641
imp 3251 89
all 3252
imp 3253 89
= 1733 5
imp 3255 89
all 3256
imp 3257 89
imp 3258 121
imp 3254 3259
spec 2239 273 2240
spec 3260 127 3261
imp 3141 1709
all 3263
imp 2196 1716
all 3265
imp 3266 89
imp 3264 3267
mp 3264 1758 1758
intro 3269
intro 3270
mp 3268 1758 3271
intro 3272
dne 3273
spec 3263 5 3274
mp 1177 3275 1758
mp 3250 3262 3276
mp 1705 3277 1758
mp 3101 3246 3278
mp 1539 3097 3279
mp 3077 3078 3280
mp 89 1758 3281
intro 3282
gen 3283
mp 2898 2899 3284
intro 3285
dne 3286
mp 89 1758 3287
intro 3288
gen 3289
mp 2070 2071 3290
intro 3291
dne 3292
intro 3293
mp 3071 3073 3294
intro 3295
intro 3296
intro 3297
gen 3298
gen 3299
gen 3300
gen 3301
mp 1568 3070 3302
intro 3303
+ 2119 634
= 262 3305
imp 3306 89
all 3307
imp 3308 89
imp 3309 317
all 3310
all 3311
all 3312
+ 641 112
s 3314
* 3315 5
s 3316
= 681 3317
imp 3318 89
all 3319
imp 3320 89
* 1 3317
+ 3322 127
= 17 3323
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
imp 3321 3328
imp 3329 89
imp 3330 89
imp 3313 3331
imp 3332 89
imp 3333 89
imp 259 3334
imp 3335 89
imp 3336 89
imp 242 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
+ 3149 641
= 262 3346
imp 3347 89
all 3348
imp 3349 89
imp 3350 317
all 3351
all 3352
all 3353
+ 809 127
s 3355
* 3356 5
s 3357
= 784 3358
imp 3359 89
all 3360
imp 3361 89
* 1 3358
+ 3363 112
= 17 3364
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
imp 3362 3369
imp 3370 89
imp 3371 89
imp 3354 3372
imp 3373 89
imp 3374 89
imp 259 3375
imp 3376 89
imp 3377 89
imp 242 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 3386 754
v n12
+ 3388 641
= 262 3389
imp 3390 89
all 3391
imp 3392 89
imp 3393 317
all 3394
all 3395
all 3396
+ 842 127
s 3398
* 3399 5
s 3400
= 784 3401
imp 3402 89
all 3403
imp 3404 89
* 1 3401
+ 3406 112
= 17 3407
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
imp 3405 3412
imp 3413 89
imp 3414 89
imp 3397 3415
imp 3416 89
imp 3417 89
imp 259 3418
imp 3419 89
imp 3420 89
imp 242 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
imp 3429 2093
all 3430
v n13
+ 3432 641
= 262 3433
imp 3434 89
all 3435
imp 3436 89
imp 3437 317
all 3438
all 3439
all 3440
+ 2119 127
s 3442
* 3443 5
s 3444
= 784 3445
imp 3446 89
all 3447
imp 3448 89
* 1 3445
+ 3450 112
= 17 3451
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
imp 3449 3456
imp 3457 89
imp 3458 89
imp 3441 3459
imp 3460 89
imp 3461 89
imp 259 3462
imp 3463 89
imp 3464 89
imp 242 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3473 121
all 3474
all 3475
imp 3187 3476
spec 1527 127 1758
spec 3477 17 3478
mp 2615 3479 1758
spec 3431 1 3480
spec 3387 5 3481
= 1 597
refl 128
law 3484
subst 3483 128 112 1758 3485
subst 2864 112 128 3486 1758
mp 3345 3482 3487
mp 117 1758 3488
intro 3489
gen 3490
mp 131 1758 3491
intro 3492
dne 3493
intro 3494
intro 3495
intro 3496
gen 3497
gen 3498
gen 3499
gen 3500
mp 1535 3304 3501
intro 3502
+ 842 877
= 262 3504
imp 3505 89
all 3506
imp 3507 89
imp 3508 317
all 3509
all 3510
all 3511
+ 634 680
s 3513
* 3514 5
s 3515
= 784 3516
imp 3517 89
all 3518
imp 3519 89
* 1 3516
+ 3521 112
= 17 3522
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
imp 3520 3527
imp 3528 89
imp 3529 89
imp 3512 3530
imp 3531 89
imp 3532 89
imp 259 3533
imp 3534 89
imp 3535 89
imp 242 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
imp 3544 121
all 3545
imp 1524 3546
all 3547
+ 809 0
= 262 3549
imp 3550 89
all 3551
imp 3552 89
imp 3553 317
all 3554
all 3555
all 3556
+ 273 0
s 3558
* 3559 5
s 3560
= 784 3561
imp 3562 89
all 3563
imp 3564 89
* 1 3561
+ 3566 112
= 17 3567
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
imp 3565 3572
imp 3573 89
imp 3574 89
imp 3557 3575
imp 3576 89
imp 3577 89
imp 259 3578
imp 3579 89
imp 3580 89
imp 242 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 3589 108
all 3590
ind 1524
= 17 1
imp 3593 121
spec 110 5 1758
spec 3594 1 3595
imp 1674 3593
imp 1401 3597
imp 3141 104
imp 2157 3599
all 3600
spec 1264 17 1758
spec 3601 5 3602
spec 3598 1 3603
mp 1260 3604 1758
= 681 2702
imp 3606 89
all 3607
imp 3608 89
+ 2707 127
= 17 3610
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 3609 3615
imp 3616 89
imp 3617 89
imp 2700 3618
imp 3619 89
imp 3620 89
imp 259 3621
imp 3622 89
imp 3623 89
imp 242 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
+ 17 0
add0 17
law 3634
subst 3632 3633 17 3635 1758
mp 954 3605 3636
mp 104 3596 3637
intro 3638
gen 3639
mp 3591 3592 3640
+ 2119 809
= 262 3642
imp 3643 89
all 3644
imp 3645 89
imp 3646 317
all 3647
all 3648
all 3649
+ 641 273
s 3651
* 3652 5
s 3653
= 784 3654
imp 3655 89
all 3656
imp 3657 89
* 1 3654
+ 3659 112
= 17 3660
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
imp 3658 3665
imp 3666 89
imp 3667 89
imp 3650 3668
imp 3669 89
imp 3670 89
imp 259 3671
imp 3672 89
imp 3673 89
imp 242 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
all 3683
spec 1038 135 1758
= 1701 17
imp 3686 89
all 3687
imp 3688 89
= 1701 5
imp 3690 89
all 3691
imp 3692 89
imp 108 3693
imp 3689 3694
all 3695
spec 125 112 1758
spec 3696 1 3697
spec 2095 5 3698
+ 3149 842
= 262 3700
imp 3701 89
all 3702
imp 3703 89
imp 3704 317
all 3705
all 3706
all 3707
+ 809 634
s 3709
* 3710 5
s 3711
= 784 3712
imp 3713 89
all 3714
imp 3715 89
* 1 3712
+ 3717 112
= 17 3718
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
imp 3716 3723
imp 3724 89
imp 3725 89
imp 3708 3726
imp 3727 89
imp 3728 89
imp 259 3729
imp 3730 89
imp 3731 89
imp 242 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3740 2093
spec 3741 1 1758
mp 3682 3742 1758
mp 754 3699 3743
s 3642
= 262 3745
imp 3746 89
all 3747
imp 3748 89
imp 3749 317
all 3750
all 3751
all 3752
s 3652
* 3754 5
s 3755
= 681 3756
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
imp 3753 3770
imp 3771 89
imp 3772 89
imp 259 3773
imp 3774 89
imp 3775 89
imp 242 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
= 681 3712
imp 3785 89
all 3786
imp 3787 89
+ 3717 127
= 17 3789
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
imp 3788 3794
imp 3795 89
imp 3796 89
imp 3708 3797
imp 3798 89
imp 3799 89
imp 259 3800
imp 3801 89
imp 3802 89
imp 242 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
s 3700
= 262 3812
imp 3813 89
all 3814
imp 3815 89
imp 3816 317
all 3817
all 3818
all 3819
s 3710
* 3821 5
s 3822
= 784 3823
imp 3824 89
all 3825
imp 3826 89
* 1 3823
+ 3828 112
= 17 3829
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
imp 3827 3834
imp 3835 89
imp 3836 89
imp 3820 3837
imp 3838 89
imp 3839 89
imp 259 3840
imp 3841 89
imp 3842 89
imp 242 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
all 3849
imp 3850 89
imp 3851 108
imp 3811 3852
+ 3388 2119
= 262 3854
imp 3855 89
all 3856
imp 3857 89
imp 3858 317
all 3859
all 3860
all 3861
s 1482
* 3863 5
s 3864
= 681 3865
imp 3866 89
all 3867
imp 3868 89
* 1 3865
+ 3870 127
= 17 3871
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
imp 3869 3876
imp 3877 89
imp 3878 89
imp 3862 3879
imp 3880 89
imp 3881 89
imp 259 3882
imp 3883 89
imp 3884 89
imp 242 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
s 3854
= 262 3894
imp 3895 89
all 3896
imp 3897 89
imp 3898 317
all 3899
all 3900
all 3901
s 3863
* 3903 5
s 3904
= 784 3905
imp 3906 89
all 3907
imp 3908 89
* 1 3905
+ 3910 112
= 17 3911
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
imp 3909 3916
imp 3917 89
imp 3918 89
imp 3902 3919
imp 3920 89
imp 3921 89
imp 259 3922
imp 3923 89
imp 3924 89
imp 242 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 3933 108
imp 3893 3934
all 3935
spec 1480 133 1758
spec 3936 1 3937
spec 3853 5 3938
mp 3682 3939 1758
+ 127 168
+ 273 260
= 3942 1
+ 17 127
+ 51 3944
= 1 2968
= 2968 1
+ 3944 51
+ 112 273
+ 3949 51
= 3950 1
+ 51 127
+ 17 3952
+ 112 227
+ 51 113
= 3954 3955
+ 127 8
+ 5 128
= 3957 3958
all 3959
spec 34 17 1758
spec 3960 51 3961
spec 3956 127 3962
+ 17 2352
+ 273 51
+ 112 3965
= 3966 113
+ 1 273
= 1643 3968
spec 15 127 1758
spec 3969 51 3970
refl 3964
law 3972
subst 3967 2352 3952 3971 3973
+ 3949 1
+ 112 1643
= 3975 3976
+ 3022 1
= 3978 3957
all 3979
spec 23 17 1758
spec 3980 127 3981
spec 3977 51 3982
subst 3951 3964 3953 3974 3983
subst 3951 3953 3945 3963 3984
s 3944
= 1 3950
+ 3944 0
s 3988
+ 3949 0
s 3990
= 3991 193
add0 3944
law 3993
refl 3989
law 3995
subst 3992 3988 3944 3994 3996
addS 3944 0
law 3998
subst 3951 3989 3986 3997 3999
refl 3948
law 4001
subst 3987 3948 3986 4000 4002
= 2968 193
spec 3969 17 3970
refl 1573
law 4006
subst 4004 133 3944 4005 4007
subst 3947 3986 3948 4003 4008
subst 3947 3948 3945 3985 4009
subst 3946 1573 3945 4010 4007
+ 51 17
+ 127 4012
+ 273 2344
= 4014 1
+ 51 133
+ 51 2967
= 4017 227
refl 4016
law 4019
subst 4018 133 3944 4005 4020
+ 273 227
+ 51 1643
= 4022 4023
+ 634 8
+ 5 1701
= 4025 4026
all 4027
spec 34 127 1758
spec 4028 51 4029
spec 4024 17 4030
subst 4015 4016 3945 4021 4031
= 3942 1643
= 260 1
= 113 2419
spec 15 17 1758
spec 4035 51 4036
= 1 2347
= 2347 1
s 3633
= 2356 193
refl 4040
law 4042
subst 4041 3633 17 3635 4043
addS 17 0
law 4045
subst 4039 4040 168 4044 4046
refl 1963
law 4048
subst 4038 1963 168 4047 4049
subst 4034 1963 4012 4037 4050
refl 3941
law 4052
subst 4033 168 4012 4051 4053
subst 3943 4013 3945 4032 4054
subst 3943 3945 1573 4011 4055
subst 2864 3941 1573 4056 1758
mp 3784 3940 4057
mp 204 3744 4058
mp 2236 1758 4059
intro 4060
gen 4061
mp 3684 3685 4062
intro 4063
dne 4064
intro 4065
gen 4066
intro 4067
gen 4068
mp 3548 3641 4069
intro 4070
gen 4071
gen 4072
mp 1528 3503 4073
intro 4074
= 17 0
imp 4076 89
spec 198 17 1758
mp 4077 4078 1758
spec 130 1 1758
= 3022 1
spec 2349 1 2350
subst 4081 2419 17 2769 4082
mp 114 4080 4083
intro 4084
mp 132 1758 4085
intro 4086
gen 4087
mp 1037 2302 4088
intro 4089
dne 4090
mp 117 1758 4091
intro 4092
gen 4093
mp 2276 4079 4094
intro 4095
dne 4096
mp 108 1758 4097
intro 4098
= 1 17
= 681 229
imp 4101 89
all 4102
imp 4103 89
+ 234 127
= 17 4105
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
imp 4104 4110
imp 4111 89
imp 4112 89
imp 321 4113
imp 4114 89
imp 4115 89
imp 259 4116
imp 4117 89
imp 4118 89
imp 242 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
spec 1067 5 1758
subst 2864 17 0 1758 1758
mp 4127 4128 4129
refl 5
law 4131
subst 4100 5 0 4130 4132
spec 97 1 1758
subst 204 0 5 4133 4134
mp 108 1758 4135
intro 4136
mp 4077 4099 4137
intro 4138
dne 4139
intro 4140
intro 4141
gen 4142
gen 4143
gen 4144
mp 1481 4075 4145
intro 4146
+ 273 127
s 4148
+ 4149 1
= 4150 1440
imp 4151 89
all 4152
imp 4153 89
+ 1445 4148
= 17 4155
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
imp 4154 4160
imp 4161 89
imp 4162 89
imp 1437 4163
imp 4164 89
imp 4165 89
imp 259 4166
imp 4167 89
imp 4168 89
imp 242 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
= 681 2654
imp 4178 89
all 4179
imp 4180 89
+ 2659 127
= 17 4182
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
imp 4181 4187
imp 4188 89
imp 4189 89
imp 2651 4190
imp 4191 89
imp 4192 89
imp 259 4193
imp 4194 89
imp 4195 89
imp 242 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 2682 104
imp 4204 4205
s 3196
= 262 4207
imp 4208 89
all 4209
imp 4210 89
imp 4211 317
all 4212
all 4213
all 4214
s 956
* 4216 5
s 4217
= 681 4218
imp 4219 89
all 4220
imp 4221 89
* 1 4218
+ 4223 127
= 17 4224
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
imp 4222 4229
imp 4230 89
imp 4231 89
imp 4215 4232
imp 4233 89
imp 4234 89
imp 259 4235
imp 4236 89
imp 4237 89
imp 242 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
= 784 4218
imp 4247 89
all 4248
imp 4249 89
+ 4223 112
= 17 4251
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
imp 4250 4256
imp 4257 89
imp 4258 89
imp 4215 4259
imp 4260 89
imp 4261 89
imp 259 4262
imp 4263 89
imp 4264 89
imp 242 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
imp 4273 104
imp 4246 4274
all 4275
spec 1264 261 1758
spec 4276 1 4277
spec 4206 18 4278
mp 1468 4279 1758
= 1681 2129
imp 4281 89
all 4282
imp 4283 89
+ 2134 634
= 17 4285
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
imp 4284 4290
imp 4291 89
imp 4292 89
imp 2127 4293
imp 4294 89
imp 4295 89
imp 259 4296
imp 4297 89
imp 4298 89
imp 242 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
+ 634 112
s 4308
+ 4309 1
= 4310 2654
imp 4311 89
all 4312
imp 4313 89
+ 2659 4308
= 17 4315
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
imp 4314 4320
imp 4321 89
imp 4322 89
imp 2651 4323
imp 4324 89
imp 4325 89
imp 259 4326
imp 4327 89
imp 4328 89
imp 242 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
imp 2196 4337
imp 4307 4338
= 681 3159
imp 4340 89
all 4341
imp 4342 89
+ 3164 127
= 17 4344
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
imp 4343 4349
imp 4350 89
imp 4351 89
imp 3157 4352
imp 4353 89
imp 4354 89
imp 259 4355
imp 4356 89
imp 4357 89
imp 242 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
= 784 3206
imp 4367 89
all 4368
imp 4369 89
+ 3211 112
= 17 4371
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
imp 4370 4376
imp 4377 89
imp 4378 89
imp 3204 4379
imp 4380 89
imp 4381 89
imp 259 4382
imp 4383 89
imp 4384 89
imp 242 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
= 1341 4218
imp 4394 89
all 4395
imp 4396 89
+ 4223 1339
= 17 4398
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
imp 4397 4403
imp 4404 89
imp 4405 89
imp 4215 4406
imp 4407 89
imp 4408 89
imp 259 4409
imp 4410 89
imp 4411 89
imp 242 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 4393 4420
imp 4366 4421
all 4422
spec 1372 112 1758
spec 4423 17 4424
spec 4339 5 4425
mp 1401 4426 1758
mp 1428 4427 1758
mp 4177 4280 4428
intro 4429
intro 4430
intro 4431
gen 4432
gen 4433
gen 4434
gen 4435
mp 1476 4147 4436
intro 4437
= 967 1440
imp 4439 89
all 4440
imp 4441 89
+ 1445 965
= 17 4443
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
imp 4442 4448
imp 4449 89
imp 4450 89
imp 1437 4451
imp 4452 89
imp 4453 89
imp 259 4454
imp 4455 89
imp 4456 89
imp 242 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
imp 1674 4466
imp 4467 89
imp 4468 89
all 4469
= 967 2654
imp 4471 89
all 4472
imp 4473 89
+ 2659 965
= 17 4475
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
imp 4474 4480
imp 4481 89
imp 4482 89
imp 2651 4483
imp 4484 89
imp 4485 89
imp 259 4486
imp 4487 89
imp 4488 89
imp 242 4489
imp 4490 89
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
imp 3141 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 1217 4503
spec 1007 17 1758
spec 4504 1 4505
mp 1329 4506 1758
s 3949
+ 4508 1
= 4509 2654
imp 4510 89
all 4511
imp 4512 89
+ 2659 3949
= 17 4514
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
imp 4513 4519
imp 4520 89
imp 4521 89
imp 2651 4522
imp 4523 89
imp 4524 89
imp 259 4525
imp 4526 89
imp 4527 89
imp 242 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 3187 104
imp 4366 4537
all 4538
spec 1264 112 1758
spec 4539 1 4540
spec 3600 17 4541
mp 1674 1758 1758
intro 4543
intro 4544
mp 4467 1758 4545
intro 4546
dne 4547
mp 1674 4542 4548
mp 1401 4549 1758
mp 4465 1758 1758
intro 4551
intro 4552
mp 4467 1758 4553
intro 4554
dne 4555
subst 4536 1 17 4550 4556
mp 4177 1758 4557
intro 4558
gen 4559
mp 4470 4507 4560
intro 4561
dne 4562
intro 4563
intro 4564
gen 4565
gen 4566
gen 4567
mp 1373 4438 4568
intro 4569
spec 1336 1 1758
mp 1264 1758 1758
intro 4572
intro 4573
mp 1335 4571 4574
intro 4575
dne 4576
gen 4577
mp 1338 4570 4578
intro 4579
imp 2584 104
imp 2932 4581
all 4582
all 4583
imp 4584 89
imp 1333 4585
imp 4586 89
imp 1336 4587
all 4588
imp 1066 104
imp 4127 4590
all 4591
all 4592
= 681 246
imp 4594 89
all 4595
imp 4596 89
+ 251 127
= 17 4598
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
imp 4597 4603
imp 4604 89
imp 4605 89
imp 349 4606
imp 4607 89
imp 4608 89
imp 259 4609
imp 4610 89
imp 4611 89
imp 242 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 1095 104
imp 4620 4621
all 4622
all 4623
imp 4624 89
imp 4593 4625
imp 4626 89
ind 1336
spec 1067 1 1758
mp 1066 4629 1758
subst 2886 1 0 4630 2890
mp 4127 4128 1758
subst 3593 0 1 4631 4632
intro 4633
intro 4634
gen 4635
gen 4636
mp 4593 1758 4637
spec 1097 5 1758
mp 4620 4639 1758
subst 3593 51 1 2891 4640
intro 4641
intro 4642
gen 4643
gen 4644
mp 4624 4638 4645
intro 4646
mp 4627 4628 4647
mp 1333 1758 1758
intro 4649
intro 4650
mp 1335 1758 4651
intro 4652
dne 4653
mp 1333 1758 4654
= 112 8
imp 4656 89
imp 2196 4657
imp 4658 89
imp 4659 89
imp 2157 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
all 4666
imp 4393 1219
imp 4668 89
imp 4669 89
imp 4366 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 1468 4678
spec 1232 17 1758
spec 4679 5 4680
mp 2932 4681 1758
= 112 17
= 262 3388
imp 4684 89
all 4685
imp 4686 89
imp 4687 317
all 4688
all 4689
all 4690
* 1178 5
s 4692
= 681 4693
imp 4694 89
all 4695
imp 4696 89
* 1 4693
+ 4698 127
= 17 4699
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
imp 4697 4704
imp 4705 89
imp 4706 89
imp 4691 4707
imp 4708 89
imp 4709 89
imp 259 4710
imp 4711 89
imp 4712 89
imp 242 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
s 3388
= 262 4722
imp 4723 89
all 4724
imp 4725 89
imp 4726 317
all 4727
all 4728
all 4729
* 1429 5
s 4731
= 784 4732
imp 4733 89
all 4734
imp 4735 89
* 1 4732
+ 4737 112
= 17 4738
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
imp 4736 4743
imp 4744 89
imp 4745 89
imp 4730 4746
imp 4747 89
imp 4748 89
imp 259 4749
imp 4750 89
imp 4751 89
imp 242 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
= 127 8
imp 4761 89
imp 4760 4762
imp 4763 89
imp 4764 89
imp 4721 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
all 4771
= 1374 2654
imp 4773 89
all 4774
imp 4775 89
+ 2659 273
= 17 4777
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
imp 4776 4782
imp 4783 89
imp 4784 89
imp 2651 4785
imp 4786 89
imp 4787 89
imp 259 4788
imp 4789 89
imp 4790 89
imp 242 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
= 262 3432
imp 4800 89
all 4801
imp 4802 89
imp 4803 317
all 4804
all 4805
all 4806
* 2158 5
s 4808
= 681 4809
imp 4810 89
all 4811
imp 4812 89
* 1 4809
+ 4814 127
= 17 4815
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
imp 4813 4820
imp 4821 89
imp 4822 89
imp 4807 4823
imp 4824 89
imp 4825 89
imp 259 4826
imp 4827 89
imp 4828 89
imp 242 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
s 3432
= 262 4838
imp 4839 89
all 4840
imp 4841 89
imp 4842 317
all 4843
all 4844
all 4845
* 2643 5
s 4847
= 784 4848
imp 4849 89
all 4850
imp 4851 89
* 1 4848
+ 4853 112
= 17 4854
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
imp 4852 4859
imp 4860 89
imp 4861 89
imp 4846 4862
imp 4863 89
imp 4864 89
imp 259 4865
imp 4866 89
imp 4867 89
imp 242 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 4876 1219
imp 4877 89
imp 4878 89
imp 4837 4879
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 4273 4887
spec 1232 127 1758
spec 4888 17 4889
mp 4799 4890 1758
= 127 112
= 273 127
= 634 1
+ 112 17
= 1339 1
= 1 273
refl 127
law 4898
subst 4897 127 8 1758 4899
= 2419 18
= 1 127
= 1681 4693
imp 4903 89
all 4904
imp 4905 89
+ 4698 634
= 17 4907
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
imp 4906 4912
imp 4913 89
imp 4914 89
imp 4691 4915
imp 4916 89
imp 4917 89
imp 259 4918
imp 4919 89
imp 4920 89
imp 242 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
= 1712 4809
imp 4930 89
all 4931
imp 4932 89
+ 4814 641
= 17 4934
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
imp 4933 4939
imp 4940 89
imp 4941 89
imp 4807 4942
imp 4943 89
imp 4944 89
imp 259 4945
imp 4946 89
imp 4947 89
imp 242 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
= 784 4809
imp 4957 89
all 4958
imp 4959 89
+ 4814 112
= 17 4961
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
imp 4960 4966
imp 4967 89
imp 4968 89
imp 4807 4969
imp 4970 89
imp 4971 89
imp 259 4972
imp 4973 89
imp 4974 89
imp 242 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
= 127 1
imp 4983 4984
imp 4956 4985
v n14
= 262 4987
imp 4988 89
all 4989
imp 4990 89
imp 4991 317
all 4992
all 4993
all 4994
* 3196 5
s 4996
= 681 4997
imp 4998 89
all 4999
imp 5000 89
* 1 4997
+ 5002 127
= 17 5003
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
imp 5001 5008
imp 5009 89
imp 5010 89
imp 4995 5011
imp 5012 89
imp 5013 89
imp 259 5014
imp 5015 89
imp 5016 89
imp 242 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
= 784 4997
imp 5026 89
all 5027
imp 5028 89
+ 5002 112
= 17 5030
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
imp 5029 5035
imp 5036 89
imp 5037 89
imp 4995 5038
imp 5039 89
imp 5040 89
imp 259 5041
imp 5042 89
imp 5043 89
imp 242 5044
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 5052 104
imp 5025 5053
all 5054
all 5055
s 4987
= 262 5057
imp 5058 89
all 5059
imp 5060 89
imp 5061 317
all 5062
all 5063
all 5064
* 4207 5
s 5066
= 681 5067
imp 5068 89
all 5069
imp 5070 89
* 1 5067
+ 5072 127
= 17 5073
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
imp 5071 5078
imp 5079 89
imp 5080 89
imp 5065 5081
imp 5082 89
imp 5083 89
imp 259 5084
imp 5085 89
imp 5086 89
imp 242 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
= 784 5067
imp 5096 89
all 5097
imp 5098 89
+ 5072 112
= 17 5100
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
imp 5099 5105
imp 5106 89
imp 5107 89
imp 5065 5108
imp 5109 89
imp 5110 89
imp 259 5111
imp 5112 89
imp 5113 89
imp 242 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
imp 5122 104
imp 5095 5123
all 5124
all 5125
imp 5126 89
imp 5056 5127
mp 5056 1758 1758
intro 5129
intro 5130
mp 5128 1758 5131
intro 5132
dne 5133
spec 5055 112 5134
spec 4986 5 5135
mp 4929 5136 1758
mp 4721 5137 1758
refl 112
law 5139
subst 4902 112 5 5138 5140
= 25 18
= 1374 4732
imp 5143 89
all 5144
imp 5145 89
+ 4737 273
= 17 5147
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
imp 5146 5152
imp 5153 89
imp 5154 89
imp 4730 5155
imp 5156 89
imp 5157 89
imp 259 5158
imp 5159 89
imp 5160 89
imp 242 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
= 1681 4848
imp 5170 89
all 5171
imp 5172 89
+ 4853 634
= 17 5174
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
imp 5173 5179
imp 5180 89
imp 5181 89
imp 4846 5182
imp 5183 89
imp 5184 89
imp 259 5185
imp 5186 89
imp 5187 89
imp 242 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
= 112 1
imp 4876 5197
imp 5196 5198
mp 5126 1758 1758
intro 5200
intro 5201
mp 5128 1758 5202
intro 5203
dne 5204
spec 5125 17 5205
spec 5199 1 5206
mp 5169 5207 1758
mp 4760 5208 1758
subst 2476 17 1 5209 2768
refl 8
law 5211
subst 5142 1 17 5210 5212
subst 4901 5 112 5141 5213
subst 4896 8 127 4900 5214
subst 4894 4895 127 5215 1758
intro 5216
mp 4761 1758 1758
intro 5218
intro 5219
mp 4763 1758 5220
intro 5221
dne 5222
mp 4761 5217 5223
intro 5224
mp 4760 1758 1758
intro 5226
intro 5227
mp 4763 1758 5228
intro 5229
dne 5230
mp 4760 5225 5231
intro 5232
mp 4764 1758 1758
intro 5234
intro 5235
mp 4766 1758 5236
intro 5237
dne 5238
mp 4764 5233 5239
intro 5240
mp 4721 1758 1758
intro 5242
intro 5243
mp 4766 1758 5244
intro 5245
dne 5246
mp 4721 5241 5247
intro 5248
mp 4767 5249 1758
mp 4893 1758 5250
intro 5251
gen 5252
mp 4769 1758 5253
intro 5254
dne 5255
mp 4892 1758 5256
intro 5257
gen 5258
mp 4772 4891 5259
intro 5260
dne 5261
intro 5262
mp 4656 1758 1758
intro 5264
intro 5265
mp 4658 1758 5266
intro 5267
dne 5268
mp 4656 5263 5269
intro 5270
mp 2196 1758 1758
intro 5272
intro 5273
mp 4658 1758 5274
intro 5275
dne 5276
mp 2196 5271 5277
intro 5278
mp 4659 1758 1758
intro 5280
intro 5281
mp 4661 1758 5282
intro 5283
dne 5284
mp 4659 5279 5285
intro 5286
mp 2157 1758 1758
intro 5288
intro 5289
mp 4661 1758 5290
intro 5291
dne 5292
mp 2157 5287 5293
intro 5294
mp 4662 5295 1758
mp 4683 1758 5296
intro 5297
gen 5298
mp 4664 1758 5299
intro 5300
dne 5301
mp 37 1758 5302
intro 5303
gen 5304
mp 4667 4682 5305
intro 5306
dne 5307
intro 5308
intro 5309
gen 5310
gen 5311
mp 4584 4655 5312
intro 5313
intro 5314
gen 5315
mp 4589 4648 5316
mp 1337 4580 5317
intro 5318
imp 4667 89
imp 4393 4762
imp 5321 89
imp 5322 89
imp 4366 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
* 682 17
s 5332
= 7 5333
imp 5334 89
all 5335
imp 5336 89
* 1 5333
+ 5338 5
= 112 5339
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
imp 5337 5344
imp 5345 89
imp 5346 89
all 5347
= 273 399
imp 5349 89
all 5350
imp 5351 89
imp 5352 89
imp 388 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
all 5358
spec 416 5 1758
spec 5359 1 5360
spec 414 112 5361
= 273 8
imp 5363 89
imp 4760 5364
imp 5365 89
imp 5366 89
imp 4721 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
* 1187 112
s 5376
= 7 5377
imp 5378 89
all 5379
imp 5380 89
* 1 5377
+ 5382 5
= 127 5383
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
imp 5381 5388
imp 5389 89
imp 5390 89
all 5391
imp 866 89
all 5393
imp 5394 89
= 634 399
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
imp 388 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
all 5405
spec 416 17 1758
spec 5406 5 5407
spec 5395 680 5408
= 634 8
imp 5410 89
imp 4876 5411
imp 5412 89
imp 5413 89
imp 4837 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
= 1374 4693
imp 5423 89
all 5424
imp 5425 89
+ 4698 273
= 17 5427
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
imp 5426 5432
imp 5433 89
imp 5434 89
imp 4691 5435
imp 5436 89
imp 5437 89
imp 259 5438
imp 5439 89
imp 5440 89
imp 242 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
= 273 25
imp 5450 89
imp 4760 5451
imp 5452 89
imp 5453 89
imp 5449 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
spec 5420 5 1758
spec 5457 1 1758
= 273 235
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
imp 233 5466
imp 5467 89
= 273 252
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
imp 250 5473
imp 5474 89
= 809 275
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
imp 272 5480
imp 5481 89
= 809 290
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
imp 288 5487
imp 5488 89
= 809 308
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
imp 306 5494
imp 5495 89
imp 5489 5496
imp 5482 5497
imp 2123 5498
all 5499
all 5500
all 5501
= 273 3119
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
imp 3118 5507
imp 5508 89
imp 5509 89
imp 5502 5510
imp 5511 89
imp 5512 89
imp 5475 5513
imp 5514 89
imp 5515 89
imp 5468 5516
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
spec 4364 112 1758
* 51 112
s 5523
= 227 5524
imp 5525 89
all 5526
imp 5527 89
* 1 5524
+ 5529 0
= 127 5530
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
imp 5528 5535
imp 5536 89
* 243 112
s 5538
= 244 5539
imp 5540 89
all 5541
imp 5542 89
* 1 5539
+ 5544 51
= 127 5545
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
imp 5543 5550
imp 5551 89
* 260 634
s 5553
= 169 5554
imp 5555 89
all 5556
imp 5557 89
* 1 5554
+ 5559 17
= 641 5560
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
imp 5558 5565
imp 5566 89
* 261 634
s 5568
= 7 5569
imp 5570 89
all 5571
imp 5572 89
* 1 5569
+ 5574 5
= 641 5575
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
imp 5573 5580
imp 5581 89
* 300 634
s 5583
= 299 5584
imp 5585 89
all 5586
imp 5587 89
* 1 5584
+ 5589 18
= 641 5590
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
imp 5588 5595
imp 5596 89
imp 5582 5597
imp 5567 5598
imp 1142 5599
all 5600
all 5601
all 5602
* 1147 112
s 5604
= 169 5605
imp 5606 89
all 5607
imp 5608 89
* 1 5605
+ 5610 17
= 127 5611
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
imp 5609 5616
imp 5617 89
imp 5618 89
imp 5603 5619
imp 5620 89
imp 5621 89
imp 5552 5622
imp 5623 89
imp 5624 89
imp 5537 5625
imp 5626 89
spec 5519 17 1758
mp 5537 1758 1758
mp 5552 1758 1758
+ 886 1
= 5631 2643
imp 5632 89
all 5633
imp 5634 89
* 680 641
s 5636
= 784 5637
imp 5638 89
all 5639
imp 5640 89
* 1 5637
+ 5642 112
= 809 5643
imp 5644 89
all 5645
imp 5646 89
imp 5647 89
imp 5641 5648
imp 5649 89
* 886 641
s 5651
= 7 5652
imp 5653 89
all 5654
imp 5655 89
* 1 5652
+ 5657 5
= 809 5658
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
imp 5656 5663
imp 5664 89
+ 2999 1
* 1108 641
s 5667
= 5666 5668
imp 5669 89
all 5670
imp 5671 89
* 1 5668
+ 5673 135
= 809 5674
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
imp 5672 5679
imp 5680 89
imp 5665 5681
imp 5650 5682
imp 5635 5683
+ 968 1
= 5685 4207
imp 5686 89
all 5687
imp 5688 89
* 682 809
s 5690
= 169 5691
imp 5692 89
all 5693
imp 5694 89
* 1 5691
+ 5696 17
= 842 5697
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
imp 5695 5702
imp 5703 89
* 968 809
s 5705
= 7 5706
imp 5707 89
all 5708
imp 5709 89
* 1 5706
+ 5711 5
= 842 5712
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
imp 5710 5717
imp 5718 89
* 969 809
s 5720
= 299 5721
imp 5722 89
all 5723
imp 5724 89
* 1 5721
+ 5726 18
= 842 5727
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
imp 5725 5732
imp 5733 89
imp 5719 5734
imp 5704 5735
imp 5689 5736
all 5737
s 4722
= 262 5739
imp 5740 89
all 5741
imp 5742 89
* 260 842
s 5744
= 169 5745
imp 5746 89
all 5747
imp 5748 89
* 1 5745
+ 5750 17
= 2119 5751
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
imp 5749 5756
imp 5757 89
* 261 842
s 5759
= 7 5760
imp 5761 89
all 5762
imp 5763 89
* 1 5760
+ 5765 5
= 2119 5766
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 5764 5771
imp 5772 89
* 300 842
s 5774
= 299 5775
imp 5776 89
all 5777
imp 5778 89
* 1 5775
+ 5780 18
= 2119 5781
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
imp 5779 5786
imp 5787 89
imp 5773 5788
imp 5758 5789
imp 5743 5790
all 5791
all 5792
spec 5793 17 1758
spec 5738 5 5794
spec 5684 1 5795
+ 842 1
= 5797 1429
imp 5798 89
all 5799
imp 5800 89
= 5631 2119
imp 5802 89
all 5803
imp 5804 89
+ 2119 1
= 5806 5
imp 5807 89
all 5808
imp 5809 89
= 5631 5
imp 5811 89
all 5812
imp 5813 89
imp 5810 5814
imp 5805 5815
= 5685 17
imp 5817 89
all 5818
imp 5819 89
= 5685 5
imp 5821 89
all 5822
imp 5823 89
imp 108 5824
imp 5820 5825
all 5826
s 168
spec 125 5828 1758
spec 5827 809 5829
spec 5816 956 5830
mp 1142 5831 1758
+ 1178 1
= 5833 1429
imp 5834 89
all 5835
imp 5836 89
= 5797 1178
imp 5838 89
all 5839
imp 5840 89
= 5806 2158
imp 5842 89
all 5843
imp 5844 89
+ 2158 1
= 5846 5
imp 5847 89
all 5848
imp 5849 89
imp 5850 5810
imp 5845 5851
+ 3149 1
= 5853 17
imp 5854 89
all 5855
imp 5856 89
= 5853 5
imp 5858 89
all 5859
imp 5860 89
imp 108 5861
imp 5857 5862
all 5863
spec 125 809 1758
spec 5864 955 5865
spec 5852 956 5866
spec 102 809 1758
mp 5841 5867 5868
= 5833 1178
imp 5870 89
all 5871
imp 5872 89
= 5846 2158
imp 5874 89
all 5875
imp 5876 89
imp 5850 5850
imp 5877 5878
+ 3196 1
= 5880 17
imp 5881 89
all 5882
imp 5883 89
= 5880 5
imp 5885 89
all 5886
imp 5887 89
imp 108 5888
imp 5884 5889
all 5890
spec 125 955 1758
spec 5891 955 5892
spec 5879 956 5893
spec 92 955 1758
mp 5873 5894 5895
spec 102 955 1758
mp 5837 5896 5897
mp 5837 5869 5898
mp 5801 5832 5899
mp 1433 5796 5900
mp 5567 5901 1758
mp 5582 5902 1758
intro 5903
intro 5904
intro 5905
gen 5906
gen 5907
gen 5908
mp 5603 1758 5909
mp 5618 5910 1758
intro 5911
mp 5621 5630 5912
intro 5913
mp 5624 5629 5914
intro 5915
mp 5627 5628 5916
intro 5917
mp 5521 5522 5918
intro 5919
mp 4366 1758 5920
imp 2162 5498
all 5922
all 5923
all 5924
= 169 2168
imp 5926 89
all 5927
imp 5928 89
+ 2173 17
= 273 5930
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
imp 5929 5935
imp 5936 89
imp 5937 89
imp 5925 5938
imp 5939 89
imp 5940 89
imp 5475 5941
imp 5942 89
imp 5943 89
imp 5468 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
spec 4391 112 1758
imp 1182 5599
all 5951
all 5952
all 5953
imp 5954 5391
imp 5955 89
imp 5956 89
imp 5552 5957
imp 5958 89
imp 5959 89
imp 5537 5960
imp 5961 89
spec 5947 17 1758
= 5631 2158
imp 5964 89
all 5965
imp 5966 89
imp 5850 5814
imp 5967 5968
spec 5827 955 5829
spec 5969 956 5970
mp 1182 5971 1758
mp 5837 5972 5897
mp 1433 5796 5973
mp 5567 5974 1758
mp 5582 5975 1758
intro 5976
intro 5977
intro 5978
gen 5979
gen 5980
gen 5981
mp 5954 1758 5982
mp 5390 5983 1758
intro 5984
mp 5956 5630 5985
intro 5986
mp 5959 5629 5987
intro 5988
mp 5962 5963 5989
intro 5990
mp 5949 5950 5991
intro 5992
mp 4393 1758 5993
* 1438 112
s 5995
= 299 5996
imp 5997 89
all 5998
imp 5999 89
* 1 5996
+ 6001 18
= 127 6002
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
imp 6000 6007
imp 6008 89
= 1374 5996
imp 6010 89
all 6011
imp 6012 89
+ 6001 273
= 127 6014
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
imp 6013 6019
imp 6020 89
* 2652 127
s 6022
= 1681 6023
imp 6024 89
all 6025
imp 6026 89
* 1 6023
+ 6028 634
= 273 6029
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
imp 6027 6034
imp 6035 89
= 7 6023
imp 6037 89
all 6038
imp 6039 89
+ 6028 5
= 273 6041
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
imp 6040 6046
imp 6047 89
= 273 1
imp 6048 6049
imp 6036 6050
* 4216 273
s 6052
= 169 6053
imp 6054 89
all 6055
imp 6056 89
* 1 6053
+ 6058 17
= 634 6059
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
imp 6057 6064
imp 6065 89
= 7 6053
imp 6067 89
all 6068
imp 6069 89
+ 6058 5
= 634 6071
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
imp 6070 6076
imp 6077 89
imp 6078 104
imp 6066 6079
all 6080
= 7 5554
imp 6082 89
all 6083
imp 6084 89
+ 5559 5
= 641 6086
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
imp 6085 6091
imp 6092 89
imp 6093 104
imp 5567 6094
all 6095
all 6096
= 809 736
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
imp 735 6102
imp 6103 89
imp 6104 104
imp 5482 6105
all 6106
all 6107
all 6108
spec 749 112 1758
spec 6109 17 6110
spec 6097 968 6111
spec 6081 127 6112
spec 6051 8 6113
mp 6021 6114 1758
+ 1187 1
= 6116 1187
imp 6117 89
all 6118
imp 6119 89
+ 1099 1
= 6121 1099
imp 6122 89
all 6123
imp 6124 89
* 877 127
s 6126
= 784 6127
imp 6128 89
all 6129
imp 6130 89
* 1 6127
+ 6132 112
= 273 6133
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
imp 6131 6138
imp 6139 89
* 1099 127
s 6141
= 7 6142
imp 6143 89
all 6144
imp 6145 89
* 1 6142
+ 6147 5
= 273 6148
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
imp 6146 6153
imp 6154 89
= 5666 6023
imp 6156 89
all 6157
imp 6158 89
+ 6028 135
= 273 6160
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
imp 6159 6165
imp 6166 89
imp 6155 6167
imp 6140 6168
imp 6125 6169
+ 956 1
= 6171 956
imp 6172 89
all 6173
imp 6174 89
* 955 273
s 6176
= 169 6177
imp 6178 89
all 6179
imp 6180 89
* 1 6177
+ 6182 17
= 634 6183
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
imp 6181 6188
imp 6189 89
* 956 273
s 6191
= 7 6192
imp 6193 89
all 6194
imp 6195 89
* 1 6192
+ 6197 5
= 634 6198
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
imp 6196 6203
imp 6204 89
= 299 6053
imp 6206 89
all 6207
imp 6208 89
+ 6058 18
= 634 6210
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
imp 6209 6215
imp 6216 89
imp 6205 6217
imp 6190 6218
imp 6175 6219
all 6220
imp 1433 5599
all 6222
all 6223
spec 6224 273 1758
spec 6221 5 6225
spec 6170 1 6226
spec 92 968 1758
mp 6120 6227 6228
mp 5618 6229 1758
mp 5390 6230 1758
mp 6009 6115 6231
mp 4761 5994 6232
intro 6233
mp 5322 5921 6234
intro 6235
mp 5325 5461 6236
intro 6237
mp 5459 5460 6238
intro 6239
mp 5422 1758 6240
intro 6241
gen 6242
mp 5392 5409 6243
intro 6244
dne 6245
mp 5375 1758 6246
intro 6247
gen 6248
mp 5348 5362 6249
intro 6250
dne 6251
intro 6252
mp 1123 1758 1758
intro 6254
intro 6255
mp 1125 1758 6256
intro 6257
dne 6258
mp 1123 6253 6259
intro 6260
mp 1107 1758 1758
intro 6262
intro 6263
mp 1125 1758 6264
intro 6265
dne 6266
mp 1107 6261 6267
intro 6268
mp 1126 1758 1758
intro 6270
intro 6271
mp 1128 1758 6272
intro 6273
dne 6274
mp 1126 6269 6275
intro 6276
mp 259 1758 1758
intro 6278
intro 6279
mp 1128 1758 6280
intro 6281
dne 6282
mp 259 6277 6283
intro 6284
mp 1129 1758 1758
intro 6286
intro 6287
mp 1131 1758 6288
intro 6289
dne 6290
mp 1129 6285 6291
intro 6292
mp 242 1758 1758
intro 6294
intro 6295
mp 1131 1758 6296
intro 6297
dne 6298
mp 242 6293 6299
intro 6300
mp 1132 6301 1758
mp 5331 1758 6302
intro 6303
gen 6304
mp 1134 1758 6305
intro 6306
dne 6307
mp 5320 1758 6308
intro 6309
gen 6310
mp 1137 1758 6311
intro 6312
dne 6313
intro 6314
gen 6315
gen 6316
mp 1233 5319 6317
intro 6318
= 5 51
= 17 51
* 243 17
s 6322
= 681 6323
imp 6324 89
all 6325
imp 6326 89
* 1 6323
+ 6328 127
= 112 6329
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
imp 6327 6334
imp 6335 89
= 7 6323
imp 6337 89
all 6338
imp 6339 89
+ 6328 5
= 112 6341
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
imp 6340 6346
imp 6347 89
imp 6348 5197
imp 6336 6349
= 169 5539
imp 6351 89
all 6352
imp 6353 89
+ 5544 17
= 127 6355
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
imp 6354 6360
imp 6361 89
= 7 5539
imp 6363 89
all 6364
imp 6365 89
+ 5544 5
= 127 6367
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
imp 6366 6372
imp 6373 89
imp 6374 104
imp 6362 6375
all 6376
= 634 275
imp 6378 89
all 6379
imp 6380 89
imp 6381 89
imp 272 6382
imp 6383 89
= 634 736
imp 6385 89
all 6386
imp 6387 89
imp 6388 89
imp 735 6389
imp 6390 89
imp 6391 104
imp 6384 6392
all 6393
all 6394
all 6395
spec 749 5 1758
spec 6396 1 6397
spec 747 51 6398
spec 6377 17 6399
spec 6350 51 6400
mp 1080 6401 1758
mp 259 6402 1758
intro 6403
mp 1080 1758 1758
intro 6405
intro 6406
mp 1082 1758 6407
intro 6408
dne 6409
mp 1080 6404 6410
intro 6411
mp 349 1758 1758
intro 6413
intro 6414
mp 1082 1758 6415
intro 6416
dne 6417
mp 349 6412 6418
intro 6419
mp 1083 1758 1758
intro 6421
intro 6422
mp 1085 1758 6423
intro 6424
dne 6425
mp 1083 6420 6426
intro 6427
mp 1085 1758 6280
intro 6429
dne 6430
mp 259 6428 6431
intro 6432
mp 1086 1758 1758
intro 6434
intro 6435
mp 1088 1758 6436
intro 6437
dne 6438
mp 1086 6433 6439
intro 6440
mp 1088 1758 6296
intro 6442
dne 6443
mp 242 6441 6444
intro 6445
mp 1089 6446 1758
mp 6321 1758 6447
intro 6448
gen 6449
mp 1091 1758 6450
intro 6451
dne 6452
mp 6320 1758 6453
intro 6454
gen 6455
mp 1094 1758 6456
intro 6457
dne 6458
intro 6459
gen 6460
mp 1098 6319 6461
intro 6462
= 5 0
* 51 17
s 6465
= 681 6466
imp 6467 89
all 6468
imp 6469 89
* 1 6466
+ 6471 127
= 112 6472
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
imp 6470 6477
imp 6478 89
= 7 6466
imp 6480 89
all 6481
imp 6482 89
+ 6471 5
= 112 6484
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
imp 6483 6489
imp 6490 89
imp 6491 5197
imp 6479 6492
= 169 5524
imp 6494 89
all 6495
imp 6496 89
+ 5529 17
= 127 6498
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
imp 6497 6503
imp 6504 89
= 7 5524
imp 6506 89
all 6507
imp 6508 89
+ 5529 5
= 127 6510
imp 6511 89
all 6512
imp 6513 89
imp 6514 89
imp 6509 6515
imp 6516 89
imp 6517 104
imp 6505 6518
all 6519
spec 747 0 6398
spec 6520 17 6521
spec 6493 0 6522
mp 1051 6523 1758
mp 242 6524 1758
intro 6525
mp 1051 1758 1758
intro 6527
intro 6528
mp 1053 1758 6529
intro 6530
dne 6531
mp 1051 6526 6532
intro 6533
mp 321 1758 1758
intro 6535
intro 6536
mp 1053 1758 6537
intro 6538
dne 6539
mp 321 6534 6540
intro 6541
mp 1054 1758 1758
intro 6543
intro 6544
mp 1056 1758 6545
intro 6546
dne 6547
mp 1054 6542 6548
intro 6549
mp 1056 1758 6280
intro 6551
dne 6552
mp 259 6550 6553
intro 6554
mp 1057 1758 1758
intro 6556
intro 6557
mp 1059 1758 6558
intro 6559
dne 6560
mp 1057 6555 6561
intro 6562
mp 1059 1758 6296
intro 6564
dne 6565
mp 242 6563 6566
intro 6567
mp 1060 6568 1758
mp 4076 1758 6569
intro 6570
gen 6571
mp 1062 1758 6572
intro 6573
dne 6574
mp 6464 1758 6575
intro 6576
gen 6577
mp 1065 1758 6578
intro 6579
dne 6580
intro 6581
gen 6582
mp 1068 6463 6583
intro 6584
imp 1038 1011
all 6586
imp 1066 89
all 6588
imp 6589 89
ind 1038
spec 6588 0 1758
mp 336 6592 1758
intro 6593
mp 6590 6591 6594
spec 1011 1 1758
intro 6596
gen 6597
mp 6587 6595 6598
mp 1039 6585 6599
intro 6600
imp 1138 89
all 6602
imp 6603 89
imp 1011 6604
all 6605
imp 1095 89
all 6607
imp 6608 89
ind 1011
spec 6607 51 1758
mp 364 6611 1758
intro 6612
mp 6609 6610 6613
imp 2584 89
all 6615
imp 6616 89
imp 4470 89
imp 1329 6618
spec 1007 5 1758
spec 6619 1 6620
mp 916 6621 1758
imp 1468 89
all 6623
imp 6624 89
spec 6623 13 1758
mp 999 1758 1758
intro 6627
intro 6628
mp 1001 1758 6629
intro 6630
dne 6631
mp 999 6626 6632
intro 6633
mp 6625 1758 6634
intro 6635
gen 6636
mp 1004 6622 6637
intro 6638
dne 6639
mp 6617 1758 6640
intro 6641
gen 6642
mp 1010 1758 6643
intro 6644
dne 6645
intro 6646
gen 6647
mp 6606 6614 6648
mp 1012 6601 6649
intro 6650
= 4509 1440
imp 6652 89
all 6653
imp 6654 89
+ 1445 3949
= 17 6656
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
imp 6655 6661
imp 6662 89
imp 6663 89
imp 1437 6664
imp 6665 89
imp 6666 89
imp 259 6667
imp 6668 89
imp 6669 89
imp 242 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
imp 1674 6679
imp 6680 89
imp 6681 89
all 6682
imp 6683 89
+ 112 634
s 6685
+ 6686 1
= 6687 2654
imp 6688 89
all 6689
imp 6690 89
+ 2659 6685
= 17 6692
imp 6693 89
all 6694
imp 6695 89
imp 6696 89
imp 6691 6697
imp 6698 89
imp 6699 89
imp 2651 6700
imp 6701 89
imp 6702 89
imp 259 6703
imp 6704 89
imp 6705 89
imp 242 6706
imp 6707 89
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
imp 3141 6715
imp 6716 89
imp 6717 89
all 6718
imp 6719 89
+ 112 641
s 6721
+ 6722 1
= 6723 4218
imp 6724 89
all 6725
imp 6726 89
+ 4223 6721
= 17 6728
imp 6729 89
all 6730
imp 6731 89
imp 6732 89
imp 6727 6733
imp 6734 89
imp 6735 89
imp 4215 6736
imp 6737 89
imp 6738 89
imp 259 6739
imp 6740 89
imp 6741 89
imp 242 6742
imp 6743 89
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
imp 3187 6751
imp 6752 89
imp 6753 89
all 6754
imp 6755 89
spec 6754 1 1758
= 127 235
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
imp 233 6762
imp 6763 89
= 127 252
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
imp 250 6769
imp 6770 89
= 641 275
imp 6772 89
all 6773
imp 6774 89
imp 6775 89
imp 272 6776
imp 6777 89
= 641 290
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
imp 288 6783
imp 6784 89
= 641 308
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
imp 306 6790
imp 6791 89
imp 6785 6792
imp 6778 6793
imp 1142 6794
all 6795
all 6796
all 6797
= 169 1149
imp 6799 89
all 6800
imp 6801 89
+ 1154 17
= 127 6803
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
imp 6802 6808
imp 6809 89
imp 6810 89
imp 6798 6811
imp 6812 89
imp 6813 89
imp 6771 6814
imp 6815 89
imp 6816 89
imp 6764 6817
imp 6818 89
imp 6819 89
all 6820
imp 6821 89
spec 3139 17 1758
= 227 6466
imp 6824 89
all 6825
imp 6826 89
+ 6471 0
= 112 6828
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
imp 6827 6833
imp 6834 89
= 244 6323
imp 6836 89
all 6837
imp 6838 89
+ 6328 51
= 112 6840
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
imp 6839 6845
imp 6846 89
= 169 521
imp 6848 89
all 6849
imp 6850 89
* 1 521
+ 6852 17
= 634 6853
imp 6854 89
all 6855
imp 6856 89
imp 6857 89
imp 6851 6858
imp 6859 89
* 261 273
s 6861
= 7 6862
imp 6863 89
all 6864
imp 6865 89
* 1 6862
+ 6867 5
= 634 6868
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
imp 6866 6873
imp 6874 89
* 300 273
s 6876
= 299 6877
imp 6878 89
all 6879
imp 6880 89
* 1 6877
+ 6882 18
= 634 6883
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
imp 6881 6888
imp 6889 89
imp 6875 6890
imp 6860 6891
imp 920 6892
all 6893
all 6894
all 6895
imp 6896 5347
imp 6897 89
imp 6898 89
imp 6847 6899
imp 6900 89
imp 6901 89
imp 6835 6902
imp 6903 89
spec 6820 5 1758
mp 6835 1758 1758
mp 6847 1758 1758
= 5631 1178
imp 6908 89
all 6909
imp 6910 89
* 680 634
s 6912
= 784 6913
imp 6914 89
all 6915
imp 6916 89
* 1 6913
+ 6918 112
= 641 6919
imp 6920 89
all 6921
imp 6922 89
imp 6923 89
imp 6917 6924
imp 6925 89
* 886 634
s 6927
= 7 6928
imp 6929 89
all 6930
imp 6931 89
* 1 6928
+ 6933 5
= 641 6934
imp 6935 89
all 6936
imp 6937 89
imp 6938 89
imp 6932 6939
imp 6940 89
* 1108 634
s 6942
= 5666 6943
imp 6944 89
all 6945
imp 6946 89
* 1 6943
+ 6948 135
= 641 6949
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
imp 6947 6954
imp 6955 89
imp 6941 6956
imp 6926 6957
imp 6911 6958
= 5685 2158
imp 6960 89
all 6961
imp 6962 89
* 682 641
s 6964
= 169 6965
imp 6966 89
all 6967
imp 6968 89
* 1 6965
+ 6970 17
= 809 6971
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
imp 6969 6976
imp 6977 89
* 968 641
s 6979
= 7 6980
imp 6981 89
all 6982
imp 6983 89
* 1 6980
+ 6985 5
= 809 6986
imp 6987 89
all 6988
imp 6989 89
imp 6990 89
imp 6984 6991
imp 6992 89
* 969 641
s 6994
= 299 6995
imp 6996 89
all 6997
imp 6998 89
* 1 6995
+ 7000 18
= 809 7001
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
imp 6999 7006
imp 7007 89
imp 6993 7008
imp 6978 7009
imp 6963 7010
all 7011
* 260 809
s 7013
= 169 7014
imp 7015 89
all 7016
imp 7017 89
* 1 7014
+ 7019 17
= 842 7020
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
imp 7018 7025
imp 7026 89
* 261 809
s 7028
= 7 7029
imp 7030 89
all 7031
imp 7032 89
* 1 7029
+ 7034 5
= 842 7035
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
imp 7033 7040
imp 7041 89
* 300 809
s 7043
= 299 7044
imp 7045 89
all 7046
imp 7047 89
* 1 7044
+ 7049 18
= 842 7050
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
imp 7048 7055
imp 7056 89
imp 7042 7057
imp 7027 7058
imp 3200 7059
all 7060
all 7061
spec 7062 17 1758
spec 7012 5 7063
spec 6959 1 7064
+ 809 1
= 7066 955
imp 7067 89
all 7068
imp 7069 89
= 5631 842
imp 7071 89
all 7072
imp 7073 89
= 5797 5
imp 7075 89
all 7076
imp 7077 89
imp 7078 5814
imp 7074 7079
spec 5827 641 5829
spec 7080 877 7081
mp 920 7082 1758
spec 102 641 1758
mp 7070 7083 7084
mp 1268 7065 7085
mp 6860 7086 1758
mp 6875 7087 1758
intro 7088
intro 7089
intro 7090
gen 7091
gen 7092
gen 7093
mp 6896 1758 7094
mp 5346 7095 1758
intro 7096
mp 6898 6907 7097
intro 7098
mp 6901 6906 7099
intro 7100
mp 6904 6905 7101
intro 7102
mp 6822 6823 7103
intro 7104
mp 3141 1758 7105
= 169 1429
imp 7107 89
all 7108
imp 7109 89
imp 650 406
imp 7110 7111
all 7112
all 7113
imp 7114 89
imp 6699 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
all 7121
= 169 2643
imp 7123 89
all 7124
imp 7125 89
imp 7126 819
all 7127
all 7128
imp 7129 89
imp 4258 7130
imp 7131 89
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
all 7136
imp 7137 89
imp 851 406
imp 802 7139
all 7140
all 7141
imp 7142 89
imp 798 7143
imp 7144 89
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
all 7151
= 2119 811
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
imp 808 7157
imp 7158 89
imp 7159 406
imp 802 7160
all 7161
all 7162
imp 7163 89
imp 798 7164
imp 7165 89
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
all 7172
all 7173
spec 834 17 1758
spec 7174 5 7175
spec 7152 886 7176
spec 7138 2419 7177
+ 127 641
s 7179
+ 7180 1
= 7181 4218
imp 7182 89
all 7183
imp 7184 89
+ 4223 7179
= 17 7186
imp 7187 89
all 7188
imp 7189 89
imp 7190 89
imp 7185 7191
imp 7192 89
imp 7193 89
imp 4215 7194
imp 7195 89
imp 7196 89
imp 259 7197
imp 7198 89
imp 7199 89
imp 242 7200
imp 7201 89
imp 7202 89
all 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
imp 5743 317
all 7209
all 7210
all 7211
+ 273 809
s 7213
+ 7214 1
s 1429
* 7216 5
s 7217
= 7215 7218
imp 7219 89
all 7220
imp 7221 89
* 1 7218
+ 7223 7213
= 17 7224
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
imp 7222 7229
imp 7230 89
imp 7231 89
imp 7212 7232
imp 7233 89
imp 7234 89
imp 259 7235
imp 7236 89
imp 7237 89
imp 242 7238
imp 7239 89
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
= 112 235
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
imp 233 7251
imp 7252 89
= 112 252
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
imp 250 7258
imp 7259 89
= 634 290
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
imp 288 7265
imp 7266 89
= 634 308
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
imp 306 7272
imp 7273 89
imp 7267 7274
imp 6384 7275
imp 4211 7276
all 7277
all 7278
all 7279
= 112 7186
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
imp 7185 7285
imp 7286 89
imp 7287 89
imp 7280 7288
imp 7289 89
imp 7290 89
imp 7260 7291
imp 7292 89
imp 7293 89
imp 7253 7294
imp 7295 89
imp 7296 89
all 7297
imp 7298 89
spec 7244 5 1758
spec 7297 1 1758
* 51 127
s 7302
= 227 7303
imp 7304 89
all 7305
imp 7306 89
* 1 7303
+ 7308 0
= 273 7309
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
imp 7307 7314
imp 7315 89
= 227 1099
imp 7317 89
all 7318
imp 7319 89
= 227 956
imp 7321 89
all 7322
imp 7323 89
* 51 273
s 7325
= 7 7326
imp 7327 89
all 7328
imp 7329 89
* 1 7326
+ 7331 5
= 634 7332
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
imp 7330 7337
imp 7338 89
imp 7339 6491
imp 7324 7340
spec 7113 0 1758
spec 7341 0 7342
spec 340 1147 1758
mp 7320 7343 7344
mp 7316 7345 1758
mp 242 1758 7346
* 243 127
s 7348
= 244 7349
imp 7350 89
all 7351
imp 7352 89
* 1 7349
+ 7354 51
= 273 7355
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
imp 7353 7360
imp 7361 89
= 244 1099
imp 7363 89
all 7364
imp 7365 89
= 244 956
imp 7367 89
all 7368
imp 7369 89
* 243 273
s 7371
= 7 7372
imp 7373 89
all 7374
imp 7375 89
* 1 7372
+ 7377 5
= 634 7378
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
imp 7376 7383
imp 7384 89
imp 7385 6348
imp 7370 7386
spec 7113 51 1758
spec 7387 51 7388
= 227 877
imp 7390 89
all 7391
imp 7392 89
imp 425 2459
spec 175 51 1758
spec 7394 1147 7395
spec 340 634 1758
mp 7393 7396 7397
mp 7366 7389 7398
mp 7362 7399 1758
mp 259 1758 7400
= 17 842
imp 7402 89
* 300 641
s 7404
= 299 7405
imp 7406 89
all 7407
imp 7408 89
* 1 7405
+ 7410 18
= 809 7411
imp 7412 89
all 7413
imp 7414 89
imp 7415 89
imp 7409 7416
imp 7417 89
+ 300 1
= 7419 2643
imp 7420 89
all 7421
imp 7422 89
+ 1108 1
= 7424 4207
imp 7425 89
all 7426
imp 7427 89
* 1108 809
s 7429
= 7 7430
imp 7431 89
all 7432
imp 7433 89
* 1 7430
+ 7435 5
= 842 7436
imp 7437 89
all 7438
imp 7439 89
imp 7440 89
imp 7434 7441
imp 7442 89
* 1108 273
s 7444
= 7 7445
imp 7446 89
all 7447
imp 7448 89
* 1 7445
+ 7450 5
= 634 7451
imp 7452 89
all 7453
imp 7454 89
imp 7455 89
imp 7449 7456
imp 7457 89
imp 7443 7458
imp 7428 7459
= 169 5739
imp 7461 89
all 7462
imp 7463 89
* 168 842
s 7465
= 7 7466
imp 7467 89
all 7468
imp 7469 89
* 1 7466
+ 7471 5
= 2119 7472
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
imp 7470 7477
imp 7478 89
imp 7479 650
imp 7464 7480
all 7481
spec 7482 5828 1758
spec 7460 8 7483
= 7424 6
imp 7485 89
all 7486
imp 7487 89
imp 5814 7488
spec 175 5828 1758
spec 7489 1178 7490
mp 2162 7491 1758
mp 7423 7484 7492
* 261 641
s 7494
= 7 7495
imp 7496 89
all 7497
imp 7498 89
* 1 7495
+ 7500 5
= 809 7501
imp 7502 89
all 7503
imp 7504 89
imp 7505 89
imp 7499 7506
imp 7507 89
* 260 641
s 7509
= 169 7510
imp 7511 89
all 7512
imp 7513 89
* 1 7510
+ 7515 17
= 809 7516
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
imp 7514 7521
imp 7522 89
= 5631 3196
imp 7524 89
all 7525
imp 7526 89
* 680 809
s 7528
= 784 7529
imp 7530 89
all 7531
imp 7532 89
* 1 7529
+ 7534 112
= 842 7535
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
imp 7533 7540
imp 7541 89
* 886 809
s 7543
= 7 7544
imp 7545 89
all 7546
imp 7547 89
* 1 7544
+ 7549 5
= 842 7550
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
imp 7548 7555
imp 7556 89
= 5666 7430
imp 7558 89
all 7559
imp 7560 89
+ 7435 135
= 842 7562
imp 7563 89
all 7564
imp 7565 89
imp 7566 89
imp 7561 7567
imp 7568 89
imp 7557 7569
imp 7542 7570
imp 7527 7571
= 5685 4722
imp 7573 89
all 7574
imp 7575 89
* 682 842
s 7577
= 169 7578
imp 7579 89
all 7580
imp 7581 89
* 1 7578
+ 7583 17
= 2119 7584
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
imp 7582 7589
imp 7590 89
* 968 842
s 7592
= 7 7593
imp 7594 89
all 7595
imp 7596 89
* 1 7593
+ 7598 5
= 2119 7599
imp 7600 89
all 7601
imp 7602 89
imp 7603 89
imp 7597 7604
imp 7605 89
* 969 842
s 7607
= 299 7608
imp 7609 89
all 7610
imp 7611 89
* 1 7608
+ 7613 18
= 2119 7614
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
imp 7612 7619
imp 7620 89
imp 7606 7621
imp 7591 7622
imp 7576 7623
all 7624
* 260 2119
s 7626
= 169 7627
imp 7628 89
all 7629
imp 7630 89
* 1 7627
+ 7632 17
= 3149 7633
imp 7634 89
all 7635
imp 7636 89
imp 7637 89
imp 7631 7638
imp 7639 89
* 261 2119
s 7641
= 7 7642
imp 7643 89
all 7644
imp 7645 89
* 1 7642
+ 7647 5
= 3149 7648
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
imp 7646 7653
imp 7654 89
* 300 2119
s 7656
= 299 7657
imp 7658 89
all 7659
imp 7660 89
* 1 7657
+ 7662 18
= 3149 7663
imp 7664 89
all 7665
imp 7666 89
imp 7667 89
imp 7661 7668
imp 7669 89
imp 7655 7670
imp 7640 7671
imp 4842 7672
all 7673
all 7674
spec 7675 17 1758
spec 7625 5 7676
spec 7572 1 7677
mp 2162 7678 1758
= 784 2643
imp 7680 89
all 7681
imp 7682 89
all 7482
s 4838
= 169 7685
imp 7686 89
all 7687
imp 7688 89
* 168 2119
s 7690
= 7 7691
imp 7692 89
all 7693
imp 7694 89
* 1 7691
+ 7696 5
= 3149 7697
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
imp 7695 7702
imp 7703 89
imp 7704 818
imp 7689 7705
all 7706
all 7707
= 681 4207
imp 7709 89
all 7710
imp 7711 89
* 680 273
s 7713
= 7 7714
imp 7715 89
all 7716
imp 7717 89
* 1 7714
+ 7719 5
= 634 7720
imp 7721 89
all 7722
imp 7723 89
imp 7724 89
imp 7718 7725
imp 7726 89
= 7 7529
imp 7728 89
all 7729
imp 7730 89
+ 7534 5
= 842 7732
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
imp 7731 7737
imp 7738 89
imp 7727 7739
imp 7712 7740
imp 7708 7741
s 5057
= 169 7743
imp 7744 89
all 7745
imp 7746 89
* 168 3149
s 7748
= 7 7749
imp 7750 89
all 7751
imp 7752 89
* 1 7749
+ 7754 5
= 3388 7755
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
imp 7753 7760
imp 7761 89
imp 7762 851
imp 7747 7763
all 7764
all 7765
imp 650 7479
imp 7464 7767
imp 7766 7768
all 7769
* 168 3388
s 7771
= 7 7772
imp 7773 89
all 7774
imp 7775 89
* 1 7772
+ 7777 5
= 3432 7778
imp 7779 89
all 7780
imp 7781 89
imp 7782 89
imp 7776 7783
imp 7784 89
imp 7785 7479
imp 633 7786
all 7787
all 7788
imp 818 7704
imp 859 7790
imp 7789 7791
all 7792
all 7793
* 168 3432
s 7795
= 7 7796
imp 7797 89
all 7798
imp 7799 89
* 1 7796
+ 7801 5
= 4987 7802
imp 7803 89
all 7804
imp 7805 89
imp 7806 89
imp 7800 7807
imp 7808 89
= 3149 643
imp 7810 89
all 7811
imp 7812 89
imp 7813 89
imp 640 7814
imp 7815 89
imp 7809 7816
imp 633 7817
all 7818
all 7819
= 842 762
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
imp 760 7825
imp 7826 89
imp 7827 7762
imp 859 7828
imp 7820 7829
all 7830
all 7831
all 7832
* 168 4987
s 7834
= 7 7835
imp 7836 89
all 7837
imp 7838 89
v n15
* 1 7835
+ 7841 5
= 7840 7842
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
imp 7839 7847
imp 7848 89
imp 7849 650
imp 633 7850
all 7851
all 7852
imp 866 7785
imp 859 7854
imp 7853 7855
all 7856
all 7857
all 7858
all 7859
v n16
= 7861 844
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
imp 841 7866
imp 7867 89
imp 7868 650
imp 633 7869
all 7870
all 7871
= 4987 643
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
imp 640 7877
imp 7878 89
imp 866 7879
imp 859 7880
imp 7872 7881
all 7882
all 7883
all 7884
all 7885
all 7886
spec 875 641 1758
spec 7887 634 7888
spec 7860 127 7889
spec 7833 112 7890
spec 7794 1429 7891
spec 7770 17 7892
spec 7742 5 7893
mp 7684 7894 1758
= 784 261
imp 7896 89
all 7897
imp 7898 89
= 681 886
imp 7900 89
all 7901
imp 7902 89
imp 5814 1556
imp 7903 7904
= 1374 17
imp 7906 89
all 7907
imp 7908 89
imp 108 1545
imp 7909 7910
all 7911
spec 125 168 1758
spec 7912 5828 7913
spec 7905 1429 7914
spec 102 168 1758
mp 7899 7915 7916
mp 2647 7917 1758
mp 7683 7895 7918
mp 282 7919 1758
mp 7523 7679 7920
= 5631 4207
imp 7922 89
all 7923
imp 7924 89
* 886 273
s 7926
= 7 7927
imp 7928 89
all 7929
imp 7930 89
* 1 7927
+ 7932 5
= 634 7933
imp 7934 89
all 7935
imp 7936 89
imp 7937 89
imp 7931 7938
imp 7939 89
imp 7940 7557
imp 7925 7941
imp 7708 7942
spec 7770 168 7892
spec 7943 1 7944
mp 7684 7945 1758
mp 2647 7946 1758
mp 297 7947 1758
mp 7508 7921 7948
mp 7418 7493 7949
intro 7950
= 784 2119
imp 7952 89
all 7953
imp 7954 89
= 5631 6
imp 7956 89
all 7957
imp 7958 89
imp 1556 7959
spec 175 168 1758
spec 7960 842 7961
= 113 2119
imp 7963 89
all 7964
imp 7965 89
imp 5197 89
imp 7967 1556
imp 754 7968
spec 210 17 1758
spec 7969 842 7970
= 784 2158
imp 7972 89
all 7973
imp 7974 89
= 681 6
imp 7976 89
all 7977
imp 7978 89
imp 7979 754
spec 448 17 1758
spec 7980 842 7981
imp 7959 1556
spec 448 168 1758
spec 7983 1178 7984
mp 2647 7985 1758
mp 7975 7982 7986
mp 7966 7971 7987
mp 7403 7988 1758
mp 7955 7962 7989
mp 2162 7951 7990
mp 315 1758 7991
intro 7992
s 4895
+ 7994 1
s 2760
* 7996 273
s 7997
= 7995 7998
imp 7999 89
all 8000
imp 8001 89
* 1 7998
+ 8003 4895
= 634 8004
imp 8005 89
all 8006
imp 8007 89
imp 8008 89
imp 8002 8009
imp 8010 89
subst 2476 17 842 1758 2768
+ 5 17
s 8013
+ 8014 1
s 4207
* 8016 273
s 8017
= 8015 8018
imp 8019 89
all 8020
imp 8021 89
* 1 8018
+ 8023 8013
= 634 8024
imp 8025 89
all 8026
imp 8027 89
imp 8028 89
imp 8022 8029
imp 8030 89
* 2158 127
s 8032
= 169 8033
imp 8034 89
all 8035
imp 8036 89
* 1 8033
+ 8038 17
= 273 8039
imp 8040 89
all 8041
imp 8042 89
imp 8043 89
imp 8037 8044
imp 8045 89
= 1681 8033
imp 8047 89
all 8048
imp 8049 89
+ 8038 634
= 273 8051
imp 8052 89
all 8053
imp 8054 89
imp 8055 89
imp 8050 8056
imp 8057 89
* 3196 273
s 8059
= 1712 8060
imp 8061 89
all 8062
imp 8063 89
* 1 8060
+ 8065 641
= 634 8066
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
imp 8064 8071
imp 8072 89
= 7 8060
imp 8074 89
all 8075
imp 8076 89
+ 8065 5
= 634 8078
imp 8079 89
all 8080
imp 8081 89
imp 8082 89
imp 8077 8083
imp 8084 89
imp 8085 4894
imp 8073 8086
* 4722 634
s 8088
= 169 8089
imp 8090 89
all 8091
imp 8092 89
* 1 8089
+ 8094 17
= 641 8095
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
imp 8093 8100
imp 8101 89
= 7 8089
imp 8103 89
all 8104
imp 8105 89
+ 8094 5
= 641 8107
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
imp 8106 8112
imp 8113 89
imp 8114 104
imp 8102 8115
all 8116
= 7 7510
imp 8118 89
all 8119
imp 8120 89
+ 7515 5
= 809 8122
imp 8123 89
all 8124
imp 8125 89
imp 8126 89
imp 8121 8127
imp 8128 89
imp 8129 104
imp 7523 8130
all 8131
all 8132
= 842 275
imp 8134 89
all 8135
imp 8136 89
imp 8137 89
imp 272 8138
imp 8139 89
= 842 736
imp 8141 89
all 8142
imp 8143 89
imp 8144 89
imp 735 8145
imp 8146 89
imp 8147 104
imp 8140 8148
all 8149
all 8150
all 8151
spec 749 127 1758
spec 8152 112 8153
spec 8133 842 8154
spec 8117 273 8155
spec 8087 5 8156
* 2158 641
s 8158
= 1681 8159
imp 8160 89
all 8161
imp 8162 89
* 1 8159
+ 8164 634
= 809 8165
imp 8166 89
all 8167
imp 8168 89
imp 8169 89
imp 8163 8170
imp 8171 89
= 5846 2643
imp 8173 89
all 8174
imp 8175 89
= 5880 4207
imp 8177 89
all 8178
imp 8179 89
* 3196 809
s 8181
= 7 8182
imp 8183 89
all 8184
imp 8185 89
* 1 8182
+ 8187 5
= 842 8188
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
imp 8186 8193
imp 8194 89
imp 8195 8085
imp 8180 8196
spec 7482 842 1758
spec 8197 273 8198
= 5880 3196
imp 8200 89
all 8201
imp 8202 89
imp 5888 5888
imp 8203 8204
+ 4722 1
= 8206 17
imp 8207 89
all 8208
imp 8209 89
= 8206 5
imp 8211 89
all 8212
imp 8213 89
imp 108 8214
imp 8210 8215
all 8216
spec 125 1178 1758
spec 8217 1178 8218
spec 8205 1429 8219
spec 92 1178 1758
mp 5877 8220 8221
spec 102 1178 1758
mp 8176 8222 8223
mp 8176 8199 8224
mp 8172 8225 1758
mp 8058 8157 8226
* 6 273
s 8228
= 784 8229
imp 8230 89
all 8231
imp 8232 89
* 1 8229
+ 8234 112
= 634 8235
imp 8236 89
all 8237
imp 8238 89
imp 8239 89
imp 8233 8240
imp 8241 89
subst 8242 17 842 1758 1758
mp 8046 8227 8243
+ 641 5
s 8245
+ 8246 1
= 8247 8018
imp 8248 89
all 8249
imp 8250 89
+ 8023 8245
= 634 8252
imp 8253 89
all 8254
imp 8255 89
imp 8256 89
imp 8251 8257
imp 8258 89
* 2643 127
s 8260
= 7 8261
imp 8262 89
all 8263
imp 8264 89
* 1 8261
+ 8266 5
= 273 8267
imp 8268 89
all 8269
imp 8270 89
imp 8271 89
imp 8265 8272
imp 8273 89
= 5833 8261
imp 8275 89
all 8276
imp 8277 89
+ 8266 842
= 273 8279
imp 8280 89
all 8281
imp 8282 89
imp 8283 89
imp 8278 8284
imp 8285 89
* 4207 273
s 8287
= 5846 8288
imp 8289 89
all 8290
imp 8291 89
* 1 8288
+ 8293 2119
= 634 8294
imp 8295 89
all 8296
imp 8297 89
imp 8298 89
imp 8292 8299
imp 8300 89
= 7 8288
imp 8302 89
all 8303
imp 8304 89
+ 8293 5
= 634 8306
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
imp 8305 8311
imp 8312 89
= 842 1
imp 8313 8314
imp 8301 8315
* 5739 634
s 8317
= 169 8318
imp 8319 89
all 8320
imp 8321 89
* 1 8318
+ 8323 17
= 641 8324
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
imp 8322 8329
imp 8330 89
= 7 8318
imp 8332 89
all 8333
imp 8334 89
+ 8323 5
= 641 8336
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
imp 8335 8341
imp 8342 89
imp 8343 104
imp 8331 8344
all 8345
spec 8133 1178 8154
spec 8346 809 8347
spec 8316 1 8348
* 2643 641
s 8350
= 5833 8351
imp 8352 89
all 8353
imp 8354 89
* 1 8351
+ 8356 842
= 809 8357
imp 8358 89
all 8359
imp 8360 89
imp 8361 89
imp 8355 8362
imp 8363 89
+ 2643 1
= 8365 2643
imp 8366 89
all 8367
imp 8368 89
+ 4207 1
= 8370 4207
imp 8371 89
all 8372
imp 8373 89
* 4207 809
s 8375
= 7 8376
imp 8377 89
all 8378
imp 8379 89
* 1 8376
+ 8381 5
= 842 8382
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
imp 8380 8387
imp 8388 89
imp 8389 8313
imp 8374 8390
spec 7482 1178 1758
spec 8391 809 8392
spec 92 1429 1758
mp 8369 8393 8394
mp 8364 8395 1758
mp 8286 8349 8396
* 2760 273
s 8398
= 169 8399
imp 8400 89
all 8401
imp 8402 89
* 1 8399
+ 8404 17
= 634 8405
imp 8406 89
all 8407
imp 8408 89
imp 8409 89
imp 8403 8410
imp 8411 89
subst 8412 17 842 1758 1758
mp 8274 8397 8413
subst 8259 809 1 8414 1758
subst 8031 273 5 8244 8415
subst 8011 842 17 8012 8416
mp 315 1758 8417
intro 8418
mp 7403 7993 8419
intro 8420
dne 8421
intro 8422
intro 8423
intro 8424
gen 8425
gen 8426
gen 8427
mp 2651 1758 8428
mp 6699 8429 1758
intro 8430
mp 6702 7401 8431
intro 8432
mp 6705 7347 8433
intro 8434
mp 6708 7301 8435
intro 8436
mp 7299 7300 8437
intro 8438
intro 8439
mp 7114 1758 1758
intro 8441
intro 8442
mp 7116 1758 8443
intro 8444
dne 8445
mp 7114 8440 8446
intro 8447
mp 6699 1758 1758
intro 8449
intro 8450
mp 7116 1758 8451
intro 8452
dne 8453
mp 6699 8448 8454
intro 8455
mp 7117 8456 1758
mp 7246 1758 8457
intro 8458
gen 8459
mp 7119 1758 8460
intro 8461
dne 8462
mp 7208 1758 8463
intro 8464
gen 8465
mp 7122 7178 8466
intro 8467
dne 8468
mp 6714 7106 8469
intro 8470
mp 6717 6757 8471
intro 8472
mp 6756 1758 8473
intro 8474
gen 8475
mp 5348 5362 8476
intro 8477
dne 8478
intro 8479
mp 901 1758 1758
intro 8481
intro 8482
mp 903 1758 8483
intro 8484
dne 8485
mp 901 8480 8486
intro 8487
mp 885 1758 1758
intro 8489
intro 8490
mp 903 1758 8491
intro 8492
dne 8493
mp 885 8488 8494
intro 8495
mp 904 1758 1758
intro 8497
intro 8498
mp 906 1758 8499
intro 8500
dne 8501
mp 904 8496 8502
intro 8503
mp 906 1758 6280
intro 8505
dne 8506
mp 259 8504 8507
intro 8508
mp 907 1758 1758
intro 8510
intro 8511
mp 909 1758 8512
intro 8513
dne 8514
mp 907 8509 8515
intro 8516
mp 909 1758 6296
intro 8518
dne 8519
mp 242 8517 8520
intro 8521
mp 910 8522 1758
mp 6720 1758 8523
intro 8524
gen 8525
mp 912 1758 8526
intro 8527
dne 8528
mp 6684 1758 8529
intro 8530
gen 8531
mp 915 1758 8532
intro 8533
dne 8534
intro 8535
gen 8536
gen 8537
mp 1008 6651 8538
intro 8539
imp 8129 89
all 8541
imp 851 89
all 8543
imp 8544 89
= 2119 399
imp 8546 89
all 8547
imp 8548 89
imp 8549 89
imp 388 8550
imp 8551 89
imp 8552 89
all 8553
imp 8554 89
all 8555
spec 416 634 1758
spec 8556 273 8557
spec 8545 5 8558
= 7 521
imp 8560 89
all 8561
imp 8562 89
+ 6852 5
= 634 8564
imp 8565 89
all 8566
imp 8567 89
imp 8568 89
imp 8563 8569
imp 8570 89
= 169 6913
imp 8572 89
all 8573
imp 8574 89
+ 6918 17
= 641 8576
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
imp 8575 8581
imp 8582 89
= 7 6913
imp 8584 89
all 8585
imp 8586 89
+ 6918 5
= 641 8588
imp 8589 89
all 8590
imp 8591 89
imp 8592 89
imp 8587 8593
imp 8594 89
imp 8595 104
imp 8583 8596
= 7 6965
imp 8598 89
all 8599
imp 8600 89
+ 6970 5
= 809 8602
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
imp 8601 8607
imp 8608 89
imp 8609 104
imp 6978 8610
all 8611
= 7 7014
imp 8613 89
all 8614
imp 8615 89
+ 7019 5
= 842 8617
imp 8618 89
all 8619
imp 8620 89
imp 8621 89
imp 8616 8622
imp 8623 89
imp 8624 104
imp 7027 8625
all 8626
all 8627
= 2119 275
imp 8629 89
all 8630
imp 8631 89
imp 8632 89
imp 272 8633
imp 8634 89
= 2119 736
imp 8636 89
all 8637
imp 8638 89
imp 8639 89
imp 735 8640
imp 8641 89
imp 8642 104
imp 8635 8643
all 8644
all 8645
all 8646
spec 749 273 1758
spec 8647 127 8648
spec 8628 17 8649
spec 8612 1 8650
spec 8597 5 8651
imp 7739 8595
imp 3114 8653
imp 7479 818
imp 802 8655
all 8656
spec 8657 17 1758
spec 8654 1 8658
mp 3110 8659 1758
mp 8129 8660 1758
mp 8571 8652 8661
mp 6860 8662 1758
subst 7739 1 5 8663 1758
mp 7523 1758 8664
intro 8665
gen 8666
mp 8542 8559 8667
intro 8668
dne 8669
intro 8670
intro 8671
intro 8672
gen 8673
gen 8674
gen 8675
gen 8676
gen 8677
gen 8678
gen 8679
mp 876 8540 8680
intro 8681
imp 505 464
imp 425 8683
all 8684
+ 273 17
+ 8686 1
= 8687 5
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
imp 8685 8692
imp 8693 89
imp 8694 89
imp 425 8695
imp 8696 89
imp 8697 89
all 8698
+ 4308 1
= 8700 5
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
imp 467 8705
imp 8706 89
imp 8707 89
imp 425 8708
imp 8709 89
imp 8710 89
all 8711
imp 8712 89
spec 477 113 1758
spec 8713 5 8714
= 169 641
imp 8716 89
all 8717
imp 8718 89
imp 8719 7139
all 8720
all 8721
imp 8722 89
imp 1245 8723
imp 8724 89
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
all 8729
imp 8730 89
imp 818 769
imp 802 8732
all 8733
all 8734
imp 8735 89
all 8736
imp 1539 464
imp 425 8738
all 8739
imp 851 769
imp 8719 8741
all 8742
all 8743
imp 8744 89
all 8745
imp 8746 89
imp 3693 8747
imp 8740 8748
imp 425 8749
imp 7479 769
imp 633 8751
all 8752
all 8753
imp 8754 89
all 8755
imp 8756 89
imp 3258 8757
imp 467 8758
imp 425 8759
all 8760
= 7066 5
imp 8762 89
all 8763
imp 8764 89
imp 7816 769
imp 633 8766
all 8767
all 8768
imp 8769 89
all 8770
imp 8771 89
imp 8765 8772
imp 467 8773
imp 425 8774
all 8775
all 8776
spec 782 127 1758
spec 8777 112 8778
spec 8761 17 8779
spec 8750 1 8780
mp 425 8781 1758
mp 8685 8782 1758
= 1643 8686
imp 8784 89
all 8785
imp 8786 89
= 1701 4308
imp 8788 89
all 8789
imp 8790 89
imp 8704 3693
imp 8791 8792
= 1733 17
imp 8794 89
all 8795
imp 8796 89
imp 108 3258
imp 8797 8798
all 8799
spec 125 127 1758
spec 8800 3022 8801
spec 8793 1 8802
= 3022 3022
spec 8785 5 1758
refl 3022
law 8806
mp 8804 8805 8807
intro 8808
mp 8787 8803 8809
mp 8691 8810 1758
mp 2093 8783 8811
= 169 809
imp 8813 89
all 8814
imp 8815 89
imp 7479 406
imp 8816 8817
all 8818
all 8819
imp 8820 89
imp 1386 8821
imp 8822 89
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
all 8827
imp 8828 89
* 682 112
s 8830
= 681 8831
imp 8832 89
all 8833
imp 8834 89
* 1 8831
+ 8836 127
= 5 8837
imp 8838 89
all 8839
imp 8840 89
imp 8841 89
imp 8835 8842
imp 8843 89
= 7 518
imp 8845 89
all 8846
imp 8847 89
* 1 518
+ 8849 5
= 127 8850
imp 8851 89
all 8852
imp 8853 89
imp 8854 89
imp 8848 8855
imp 8856 89
= 112 8850
imp 8858 89
all 8859
imp 8860 89
imp 8861 89
imp 8848 8862
imp 8863 89
imp 8857 8864
imp 8719 8865
all 8866
all 8867
imp 8868 89
imp 8844 8869
imp 8870 89
imp 8871 89
all 8872
imp 1539 553
imp 425 8874
all 8875
imp 1678 619
imp 425 8877
all 8878
* 1147 127
s 8880
= 169 8881
imp 8882 89
all 8883
imp 8884 89
* 1 8881
+ 8886 17
= 5 8887
imp 8888 89
all 8889
imp 8890 89
imp 8891 89
imp 8885 8892
imp 8893 89
= 273 643
imp 8895 89
all 8896
imp 8897 89
imp 8898 89
imp 640 8899
imp 8900 89
imp 8901 657
imp 8816 8902
all 8903
all 8904
imp 8905 89
imp 8894 8906
imp 8907 89
imp 8908 89
all 8909
imp 8910 89
imp 460 8911
imp 8879 8912
imp 615 8913
imp 460 509
imp 425 8915
all 8916
= 5 6853
imp 8918 89
all 8919
imp 8920 89
imp 8921 89
imp 6851 8922
imp 8923 89
= 634 811
imp 8925 89
all 8926
imp 8927 89
imp 8928 89
imp 808 8929
imp 8930 89
= 112 811
imp 8932 89
all 8933
imp 8934 89
imp 8935 89
imp 808 8936
imp 8937 89
imp 8931 8938
imp 633 8939
all 8940
all 8941
imp 8942 89
imp 8924 8943
imp 8944 89
imp 8945 89
all 8946
imp 8947 89
imp 505 8948
imp 8917 8949
imp 501 8950
all 8951
spec 673 1 1758
spec 672 5 8953
spec 8952 112 8954
spec 8914 17 8955
mp 421 8956 1758
mp 8876 8957 1758
= 8700 17
imp 8959 89
all 8960
imp 8961 89
= 113 4308
imp 8963 89
all 8964
imp 8965 89
+ 641 127
= 128 8967
imp 8968 89
all 8969
imp 8970 89
+ 8967 1
= 8972 5
imp 8973 89
all 8974
imp 8975 89
imp 8976 754
imp 8971 8977
spec 2096 8686 2097
spec 8978 5 8979
= 2393 8686
spec 8964 273 1758
spec 4035 273 4036
mp 8981 8982 8983
intro 8984
mp 8966 8980 8985
mp 8962 8986 1758
mp 117 8958 8987
= 169 842
imp 8989 89
all 8990
imp 8991 89
imp 7704 406
imp 8992 8993
all 8994
all 8995
imp 8996 89
imp 4292 8997
imp 8998 89
imp 8999 89
all 9000
imp 9001 89
imp 9002 89
all 9003
imp 9004 89
spec 9003 1 1758
imp 851 8864
imp 8719 9007
all 9008
all 9009
imp 9010 89
imp 8844 9011
imp 9012 89
spec 8824 17 1758
mp 8844 1758 1758
= 784 809
imp 9016 89
all 9017
imp 9018 89
= 273 6086
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
imp 6085 9024
imp 9025 89
= 127 6086
imp 9027 89
all 9028
imp 9029 89
imp 9030 89
imp 6085 9031
imp 9032 89
imp 9026 9033
imp 9019 9034
= 273 811
imp 9036 89
all 9037
imp 9038 89
imp 9039 89
imp 808 9040
imp 9041 89
imp 8931 9042
imp 8992 9043
all 9044
spec 9045 5 1758
spec 9035 1 9046
mp 8719 9047 1758
= 7 5745
imp 9049 89
all 9050
imp 9051 89
+ 5750 5
= 2119 9053
imp 9054 89
all 9055
imp 9056 89
imp 9057 89
imp 9052 9058
imp 9059 89
imp 9060 9026
imp 9019 9061
imp 7704 8931
imp 8992 9063
all 9064
spec 9065 5 1758
spec 9062 1 9066
mp 8719 9067 1758
mp 851 9068 1758
mp 8857 9048 9069
intro 9070
intro 9071
gen 9072
gen 9073
mp 9010 9015 9074
intro 9075
mp 9013 9014 9076
intro 9077
mp 8826 9006 9078
intro 9079
intro 9080
mp 8868 1758 1758
intro 9082
intro 9083
mp 8870 1758 9084
intro 9085
dne 9086
mp 8868 9081 9087
intro 9088
intro 9015
intro 9090
mp 8870 1758 9091
intro 9092
dne 9093
mp 8844 9089 9094
intro 9095
mp 8871 9096 1758
mp 9005 1758 9097
intro 9098
gen 9099
mp 8873 8988 9100
intro 9101
dne 9102
mp 8829 1758 9103
intro 9104
gen 9105
mp 8737 8812 9106
intro 9107
dne 9108
intro 9109
mp 8691 1758 1758
intro 9111
intro 9112
mp 8693 1758 9113
intro 9114
dne 9115
mp 8691 9110 9116
intro 9117
mp 8685 1758 1758
intro 9119
intro 9120
mp 8693 1758 9121
intro 9122
dne 9123
mp 8685 9118 9124
intro 9125
mp 8694 1758 1758
intro 9127
intro 9128
mp 8696 1758 9129
intro 9130
dne 9131
mp 8694 9126 9132
intro 9133
mp 425 1758 1758
intro 9135
intro 9136
mp 8696 1758 9137
intro 9138
dne 9139
mp 425 9134 9140
intro 9141
mp 8697 9142 1758
mp 8731 1758 9143
intro 9144
gen 9145
mp 8699 8715 9146
intro 9147
dne 9148
gen 9149
gen 9150
gen 9151
gen 9152
mp 835 8682 9153
intro 9154
= 169 127
imp 9156 89
all 9157
imp 9158 89
imp 818 8864
imp 9159 9160
all 9161
all 9162
imp 9163 89
all 9164
imp 9165 89
imp 460 9166
all 9167
= 25 17
imp 9169 89
all 9170
imp 9171 89
spec 9167 5 1758
spec 92 5 1758
mp 9172 9173 9174
intro 9175
= 169 680
imp 9177 89
all 9178
imp 9179 89
imp 9180 9160
all 9181
all 9182
imp 9183 89
all 9184
imp 9185 89
imp 560 9186
imp 9167 9187
all 9188
= 2 17
imp 9190 89
all 9191
imp 9192 89
= 169 0
imp 9194 89
all 9195
imp 9196 89
imp 9197 770
all 9198
all 9199
imp 9200 89
all 9201
imp 9202 89
imp 9193 9203
ind 9167
= 634 8850
imp 9206 89
all 9207
imp 9208 89
imp 9209 89
imp 8848 9210
imp 9211 89
= 0 399
imp 9213 89
all 9214
imp 9215 89
imp 9216 89
imp 388 9217
imp 9218 89
imp 9212 9219
imp 9197 9220
all 9221
all 9222
spec 9201 0 1758
= 784 0
imp 9225 89
all 9226
imp 9227 89
imp 97 1634
imp 9228 9229
spec 1929 0 1930
spec 9230 5 9231
mp 9197 9232 1758
spec 97 5 1758
mp 9193 9233 9234
mp 1873 1874 9235
intro 9236
dne 9237
intro 9238
intro 9239
gen 9240
gen 9241
mp 9223 9224 9242
intro 9243
intro 9244
mp 9204 9205 9245
mp 460 1758 1758
= 169 682
imp 9248 89
all 9249
imp 9250 89
imp 851 657
imp 9251 9252
all 9253
all 9254
imp 9255 89
all 9256
imp 9257 89
imp 6093 89
all 9259
imp 818 89
all 9261
imp 9262 89
= 842 399
imp 9264 89
all 9265
imp 9266 89
imp 9267 89
imp 388 9268
imp 9269 89
imp 9270 89
all 9271
imp 9272 89
all 9273
spec 416 273 1758
spec 9274 127 9275
spec 9263 5 9276
= 169 1147
imp 9278 89
all 9279
imp 9280 89
imp 7479 8938
imp 9281 9282
all 9283
all 9284
imp 9285 89
all 9286
imp 9287 89
= 169 7714
imp 9289 89
all 9290
imp 9291 89
+ 7719 17
= 5 9293
imp 9294 89
all 9295
imp 9296 89
imp 9297 89
imp 9292 9298
imp 9299 89
imp 9042 8938
imp 802 9301
all 9302
all 9303
imp 9304 89
imp 9300 9305
imp 9306 89
imp 9307 89
all 9308
= 227 273
imp 9310 89
all 9311
imp 9312 89
= 59 634
imp 9314 89
all 9315
imp 9316 89
imp 1539 9317
imp 425 9318
all 9319
* 682 634
s 9321
= 169 9322
imp 9323 89
all 9324
imp 9325 89
* 1 9322
+ 9327 17
= 5 9328
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
imp 9326 9333
imp 9334 89
= 634 844
imp 9336 89
all 9337
imp 9338 89
imp 9339 89
imp 841 9340
imp 9341 89
= 112 844
imp 9343 89
all 9344
imp 9345 89
imp 9346 89
imp 841 9347
imp 9348 89
imp 9342 9349
imp 8719 9350
all 9351
all 9352
imp 9353 89
imp 9335 9354
imp 9355 89
imp 9356 89
all 9357
imp 9358 89
imp 1539 9359
imp 9320 9360
imp 9313 9361
= 227 634
imp 9363 89
all 9364
imp 9365 89
= 59 641
imp 9367 89
all 9368
imp 9369 89
imp 460 9370
imp 425 9371
all 9372
= 5 7516
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
imp 7514 9378
imp 9379 89
= 641 7472
imp 9381 89
all 9382
imp 9383 89
imp 9384 89
imp 7470 9385
imp 9386 89
= 112 7472
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
imp 7470 9392
imp 9393 89
imp 9387 9394
imp 633 9395
all 9396
all 9397
imp 9398 89
imp 9380 9399
imp 9400 89
imp 9401 89
all 9402
imp 9403 89
imp 1678 9404
imp 9373 9405
imp 9366 9406
all 9407
= 809 643
imp 9409 89
all 9410
imp 9411 89
imp 9412 89
imp 640 9413
imp 9414 89
imp 9415 657
imp 633 9416
all 9417
all 9418
imp 9419 89
imp 629 9420
imp 9421 89
imp 9422 89
all 9423
imp 9424 89
imp 460 9425
imp 622 9426
imp 615 9427
all 9428
all 9429
spec 673 5 1758
spec 9430 112 9431
spec 9408 17 9432
spec 9362 1 9433
mp 501 9434 1758
imp 1709 9317
imp 425 9436
spec 9437 1 1758
mp 425 9438 1758
= 128 634
imp 9440 89
all 9441
imp 9442 89
imp 2093 108
imp 3101 9444
spec 124 112 3104
spec 9445 273 9446
mp 505 9447 1758
mp 9443 9448 1758
mp 1678 9439 9449
intro 9450
intro 9451
gen 9452
mp 512 9435 9453
= 1733 127
imp 9455 89
all 9456
imp 9457 89
= 25 809
imp 9459 89
all 9460
imp 9461 89
imp 8765 108
imp 9462 9463
spec 124 634 3104
spec 9464 112 9465
= 7 5637
imp 9467 89
all 9468
imp 9469 89
+ 5642 5
= 809 9471
imp 9472 89
all 9473
imp 9474 89
imp 9475 89
imp 9470 9476
imp 9477 89
imp 9478 1741
= 8 842
imp 9480 89
all 9481
imp 9482 89
imp 851 9483
all 9484
= 8 2119
imp 9486 89
all 9487
imp 9488 89
imp 8552 9489
all 9490
all 9491
spec 678 634 1758
spec 9492 273 9493
spec 9485 17 9494
spec 9479 1 9495
mp 6093 9496 1758
mp 1709 9466 9497
mp 9458 9498 1758
mp 505 9454 9499
= 169 877
imp 9501 89
all 9502
imp 9503 89
imp 7704 9349
imp 9504 9505
all 9506
all 9507
imp 9508 89
all 9509
imp 9510 89
spec 9509 1 1758
= 5 273
imp 9513 89
= 784 641
imp 9515 89
all 9516
imp 9517 89
= 634 8617
imp 9519 89
all 9520
imp 9521 89
imp 9522 89
imp 8616 9523
imp 9524 89
= 127 8617
imp 9526 89
all 9527
imp 9528 89
imp 9529 89
imp 8616 9530
imp 9531 89
imp 9525 9532
imp 9518 9533
= 273 7472
imp 9535 89
all 9536
imp 9537 89
imp 9538 89
imp 7470 9539
imp 9540 89
imp 9387 9541
imp 8816 9542
all 9543
spec 9544 5 1758
spec 9534 1 9545
mp 802 9546 1758
= 7 7627
imp 9548 89
all 9549
imp 9550 89
+ 7632 5
= 3149 9552
imp 9553 89
all 9554
imp 9555 89
imp 9556 89
imp 9551 9557
imp 9558 89
imp 9559 9525
imp 9518 9560
imp 7762 9387
imp 8816 9562
all 9563
spec 9564 5 1758
spec 9561 1 9565
mp 802 9566 1758
mp 7479 9567 1758
mp 9042 9547 9568
intro 9569
imp 3593 89
imp 9571 1634
imp 121 9572
spec 210 5 1758
spec 9573 273 9574
imp 2060 121
spec 448 5 1758
spec 9576 273 9577
mp 9281 9578 1758
mp 3250 9575 9579
mp 9514 9580 1758
mp 802 9570 9581
mp 8938 1758 9582
intro 9583
* 6 809
s 9585
= 169 9586
imp 9587 89
all 9588
imp 9589 89
* 1 9586
+ 9591 17
= 127 9592
imp 9593 89
all 9594
imp 9595 89
imp 9596 89
imp 9590 9597
imp 9598 89
subst 4100 5 273 1758 4132
* 1147 842
s 9601
= 7 9602
imp 9603 89
all 9604
imp 9605 89
* 1 9602
+ 9607 5
= 2119 9608
imp 9609 89
all 9610
imp 9611 89
imp 9612 89
imp 9606 9613
imp 9614 89
* 877 809
s 9616
= 7 9617
imp 9618 89
all 9619
imp 9620 89
* 1 9617
+ 9622 5
= 127 9623
imp 9624 89
all 9625
imp 9626 89
imp 9627 89
imp 9621 9628
imp 9629 89
= 681 9602
imp 9631 89
all 9632
imp 9633 89
+ 9607 127
= 2119 9635
imp 9636 89
all 9637
imp 9638 89
imp 9639 89
imp 9634 9640
imp 9641 89
* 877 2119
s 9643
= 1374 9644
imp 9645 89
all 9646
imp 9647 89
* 1 9644
+ 9649 273
= 3149 9650
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
imp 9648 9655
imp 9656 89
= 7 9644
imp 9658 89
all 9659
imp 9660 89
+ 9649 5
= 3149 9662
imp 9663 89
all 9664
imp 9665 89
imp 9666 89
imp 9661 9667
imp 9668 89
imp 9669 4984
imp 9657 9670
* 955 3149
s 9672
= 169 9673
imp 9674 89
all 9675
imp 9676 89
* 1 9673
+ 9678 17
= 3388 9679
imp 9680 89
all 9681
imp 9682 89
imp 9683 89
imp 9677 9684
imp 9685 89
= 7 9673
imp 9687 89
all 9688
imp 9689 89
+ 9678 5
= 3388 9691
imp 9692 89
all 9693
imp 9694 89
imp 9695 89
imp 9690 9696
imp 9697 89
imp 9698 104
imp 9686 9699
all 9700
* 260 3388
s 9702
= 169 9703
imp 9704 89
all 9705
imp 9706 89
* 1 9703
+ 9708 17
= 3432 9709
imp 9710 89
all 9711
imp 9712 89
imp 9713 89
imp 9707 9714
imp 9715 89
= 7 9703
imp 9717 89
all 9718
imp 9719 89
+ 9708 5
= 3432 9721
imp 9722 89
all 9723
imp 9724 89
imp 9725 89
imp 9720 9726
imp 9727 89
imp 9728 104
imp 9716 9729
all 9730
all 9731
= 4987 275
imp 9733 89
all 9734
imp 9735 89
imp 9736 89
imp 272 9737
imp 9738 89
= 4987 736
imp 9740 89
all 9741
imp 9742 89
imp 9743 89
imp 735 9744
imp 9745 89
imp 9746 104
imp 9739 9747
all 9748
all 9749
all 9750
spec 749 842 1758
spec 9751 809 9752
spec 9732 273 9753
spec 9701 112 9754
spec 9671 1 9755
mp 9642 9756 1758
mp 9615 9757 1758
subst 9630 112 1 9758 1758
intro 9759
* 6 2119
s 9761
= 169 9762
imp 9763 89
all 9764
imp 9765 89
* 1 9762
+ 9767 17
= 3149 9768
imp 9769 89
all 9770
imp 9771 89
imp 9772 89
imp 9766 9773
imp 9774 89
= 1 634
refl 273
law 9777
subst 9776 273 5 9600 9778
subst 9775 5 273 9779 1758
mp 9615 9760 9780
subst 9599 273 5 9600 9781
mp 8938 1758 9782
intro 9783
mp 9514 9584 9784
intro 9785
dne 9786
intro 9787
intro 9788
gen 9789
gen 9790
mp 9285 9512 9791
intro 9792
intro 9793
mp 9304 1758 1758
intro 9795
intro 9796
mp 9306 1758 9797
intro 9798
dne 9799
mp 9304 9794 9800
intro 9801
mp 9300 1758 1758
intro 9803
intro 9804
mp 9306 1758 9805
intro 9806
dne 9807
mp 9300 9802 9808
intro 9809
mp 9307 9810 1758
mp 9511 1758 9811
intro 9812
gen 9813
mp 9309 9500 9814
intro 9815
dne 9816
mp 9288 1758 9817
intro 9818
gen 9819
mp 9260 9277 9820
intro 9821
dne 9822
mp 9258 1758 9823
intro 9824
gen 9825
mp 9165 9247 9826
intro 9827
dne 9828
intro 9829
= 25 168
imp 9831 89
all 9832
imp 9833 89
imp 186 108
imp 9834 9835
spec 124 193 3104
spec 9836 17 9837
spec 102 1 1758
mp 102 9838 9839
mp 560 9840 1758
mp 460 9830 9841
intro 9842
intro 9843
gen 9844
mp 9189 9246 9845
mp 9168 9176 9846
intro 9847
intro 9848
intro 9849
gen 9850
gen 9851
gen 9852
gen 9853
mp 783 9155 9854
intro 9855
+ 592 5
= 9857 273
imp 9858 89
all 9859
imp 9860 89
imp 9861 89
imp 735 9862
imp 9863 89
+ 592 17
= 9865 273
imp 9866 89
all 9867
imp 9868 89
imp 9869 89
imp 272 9870
imp 9871 89
= 784 7714
imp 9873 89
all 9874
imp 9875 89
* 7714 1
+ 9877 112
= 9878 634
imp 9879 89
all 9880
imp 9881 89
imp 9882 89
imp 9876 9883
imp 9884 89
+ 9877 5
= 9886 634
imp 9887 89
all 9888
imp 9889 89
imp 9890 89
imp 7718 9891
imp 9892 89
imp 9893 3593
imp 9885 9894
* 9322 1
+ 9896 17
= 9897 641
imp 9898 89
all 9899
imp 9900 89
imp 9901 89
imp 9326 9902
imp 9903 89
= 7 9322
imp 9905 89
all 9906
imp 9907 89
+ 9896 5
= 9909 641
imp 9910 89
all 9911
imp 9912 89
imp 9913 89
imp 9908 9914
imp 9915 89
imp 9916 104
imp 9904 9917
all 9918
= 706 809
imp 9920 89
all 9921
imp 9922 89
imp 9923 89
imp 705 9924
imp 9925 89
= 370 809
imp 9927 89
all 9928
imp 9929 89
imp 9930 89
imp 368 9931
imp 9932 89
imp 9933 104
imp 9926 9934
all 9935
all 9936
spec 725 127 1758
spec 9937 383 9938
spec 9919 5 9939
spec 9895 1 9940
imp 7727 9893
* 636 1
+ 9943 5
= 9944 641
imp 9945 89
all 9946
imp 9947 89
imp 9948 89
imp 640 9949
imp 9950 89
imp 650 9951
all 9952
= 809 399
imp 9954 89
all 9955
imp 9956 89
imp 9957 89
imp 388 9958
imp 9959 89
= 390 809
imp 9961 89
all 9962
imp 9963 89
imp 9964 89
imp 388 9965
imp 9966 89
imp 9960 9967
all 9968
all 9969
spec 730 127 1758
spec 9970 112 9971
spec 9953 17 9972
spec 9942 5 9973
mp 282 9974 1758
mp 9872 9941 9975
spec 9942 1 9973
mp 743 9977 1758
mp 9864 9976 9978
intro 9979
intro 9980
gen 9981
gen 9982
gen 9983
gen 9984
gen 9985
mp 750 9856 9986
intro 9987
mp 388 1758 1758
intro 9989
intro 9990
mp 405 1758 9991
intro 9992
dne 9993
mp 388 1758 9994
mp 403 1758 1758
intro 9996
intro 9997
mp 405 1758 9998
intro 9999
dne 10000
spec 9867 1 1758
* 268 5
+ 10003 17
= 10004 1
subst 4897 127 399 1758 4899
= 10004 42
= 592 274
spec 66 384 1758
spec 10008 1 10009
refl 390
law 10011
subst 10007 389 398 10010 10012
subst 10005 399 127 10006 10013
mp 391 10002 10014
intro 10015
mp 9869 1758 10016
intro 10017
gen 10018
mp 402 10001 10019
intro 10020
dne 10021
mp 394 9995 10022
intro 10023
intro 10024
gen 10025
gen 10026
gen 10027
gen 10028
mp 731 9988 10029
intro 10030
imp 692 89
all 10032
+ 687 17
= 688 10034
= 2348 2419
imp 10036 4892
= 3968 13
= 273 5
imp 10038 10039
all 10040
spec 46 112 1758
spec 10041 17 10042
spec 10037 687 10043
+ 5332 127
= 10045 1
* 682 1
+ 10047 112
+ 5332 112
= 10048 10049
imp 460 3593
imp 121 10051
spec 214 5 1758
spec 10052 1 10053
= 784 682
imp 10055 89
all 10056
imp 10057 89
= 681 1147
imp 10059 89
all 10060
imp 10061 89
+ 925 112
= 10063 634
+ 10047 127
= 10065 634
imp 10066 204
imp 10064 10067
imp 10062 10068
= 1374 877
imp 10070 89
all 10071
imp 10072 89
+ 1148 127
= 10074 641
* 1147 1
+ 10076 273
= 10077 641
imp 10078 204
imp 10075 10079
imp 10073 10080
all 10081
= 1681 955
imp 10083 89
all 10084
imp 10085 89
+ 2128 273
= 10087 809
* 877 1
+ 10089 17
= 10090 809
imp 10091 204
imp 10088 10092
imp 10086 10093
all 10094
all 10095
= 681 1178
imp 10097 89
all 10098
imp 10099 89
+ 3158 112
= 10101 842
* 955 1
+ 10103 17
= 10104 842
imp 10105 204
imp 10102 10106
imp 10100 10107
all 10108
all 10109
all 10110
= 688 2119
= 691 2119
imp 10113 204
imp 10112 10114
imp 686 10115
all 10116
all 10117
all 10118
all 10119
spec 700 273 1758
spec 10120 127 10121
spec 10111 17 10122
spec 10096 112 10123
spec 10082 1 10124
spec 10069 5 10125
mp 10058 10126 1758
mp 692 10127 1758
mp 689 10128 1758
mp 108 10054 10129
= 1374 1147
imp 10131 89
all 10132
imp 10133 89
= 10045 634
= 10048 634
imp 10136 460
imp 10135 10137
imp 10134 10138
= 1681 877
imp 10140 89
all 10141
imp 10142 89
+ 1148 273
= 10144 641
+ 10076 127
= 10146 641
imp 10147 204
imp 10145 10148
imp 10143 10149
all 10150
= 1712 955
imp 10152 89
all 10153
imp 10154 89
+ 2128 634
= 10156 809
imp 10157 10092
imp 10155 10158
all 10159
all 10160
spec 10111 112 10122
spec 10161 17 10162
spec 10151 5 10163
spec 10139 1 10164
mp 686 10165 1758
mp 689 10166 1758
mp 692 10167 1758
mp 204 10130 10168
subst 4100 5 1 10169 4132
subst 2886 1 5 10170 2890
refl 10034
law 10172
subst 10050 5 1 10171 10173
= 1 10063
refl 691
law 10176
subst 10175 691 273 1758 10177
subst 4894 691 10034 10174 10178
subst 10046 273 10034 10179 1758
mp 10035 10044 10180
mp 4683 1758 10181
intro 10182
gen 10183
mp 10033 1758 10184
intro 10185
dne 10186
mp 37 1758 10187
intro 10188
gen 10189
mp 709 1758 10190
intro 10191
dne 10192
intro 10193
mp 717 1758 1758
intro 10195
intro 10196
mp 719 1758 10197
intro 10198
dne 10199
mp 717 10194 10200
intro 10201
mp 368 1758 1758
intro 10203
intro 10204
mp 719 1758 10205
intro 10206
dne 10207
mp 368 10202 10208
intro 10209
mp 720 10210 1758
intro 10211
mp 710 1758 1758
intro 10213
intro 10214
mp 712 1758 10215
intro 10216
dne 10217
mp 710 10212 10218
intro 10219
mp 705 1758 1758
intro 10221
intro 10222
mp 712 1758 10223
intro 10224
dne 10225
mp 705 10220 10226
intro 10227
mp 713 10228 1758
intro 10229
intro 10230
gen 10231
gen 10232
gen 10233
gen 10234
mp 726 10031 10235
intro 10236
s 10045
+ 10238 1
= 10239 10045
imp 10240 89
all 10241
imp 10242 89
spec 181 688 1758
+ 10063 1
= 10245 10045
imp 10246 89
all 10247
imp 10248 89
= 10239 10063
imp 10250 89
all 10251
imp 10252 89
+ 5604 273
s 10254
+ 10255 1
* 1147 17
+ 10257 127
= 10256 10258
imp 10259 89
all 10260
imp 10261 89
+ 10258 1
= 10263 5
imp 10264 89
all 10265
imp 10266 89
= 10256 5
imp 10268 89
all 10269
imp 10270 89
imp 10267 10271
imp 10262 10272
+ 6126 634
s 10274
+ 10275 1
= 10276 17
imp 10277 89
all 10278
imp 10279 89
= 10276 5
imp 10281 89
all 10282
imp 10283 89
imp 108 10284
imp 10280 10285
all 10286
s 688
spec 125 10288 1758
spec 10287 691 10289
spec 10273 688 10290
+ 5332 682
+ 10292 1
= 10293 10063
imp 10294 89
all 10295
imp 10296 89
= 10239 10292
imp 10298 89
all 10299
imp 10300 89
+ 5604 1147
= 10256 10302
imp 10303 89
all 10304
imp 10305 89
+ 10302 1
= 10307 5
imp 10308 89
all 10309
imp 10310 89
imp 10311 10271
imp 10306 10312
+ 687 680
spec 10287 10314 10289
spec 10313 691 10315
+ 5332 680
+ 10317 1
= 10318 10292
imp 10319 89
all 10320
imp 10321 89
= 10239 10317
imp 10323 89
all 10324
imp 10325 89
+ 5604 682
= 10256 10327
imp 10328 89
all 10329
imp 10330 89
+ 10327 1
= 10332 5
imp 10333 89
all 10334
imp 10335 89
imp 10336 10271
imp 10331 10337
+ 687 260
spec 10287 10339 10289
spec 10338 10314 10340
= 10288 10339
= 10238 1
imp 10343 10271
spec 110 10288 1758
spec 10344 10339 10345
= 1 10317
addS 687 112
law 10348
refl 10339
law 10350
subst 10347 10339 10288 10349 10351
mp 10342 10346 10352
mp 10326 10341 10353
+ 5332 1
= 10355 5332
imp 10356 89
all 10357
imp 10358 89
+ 5604 1
= 10360 5604
imp 10361 89
all 10362
imp 10363 89
+ 5604 5
= 10332 10365
imp 10366 89
all 10367
imp 10368 89
imp 1545 10369
imp 10364 10370
+ 6126 1
= 10372 6126
imp 10373 89
all 10374
imp 10375 89
+ 6126 17
+ 10377 1
+ 6126 5
= 10378 10379
imp 10380 89
all 10381
imp 10382 89
imp 108 10383
imp 10376 10384
all 10385
+ 6176 1
= 10387 112
imp 10388 89
all 10389
imp 10390 89
+ 6176 17
+ 10392 1
= 10393 135
imp 10394 89
all 10395
imp 10396 89
imp 108 10397
imp 10391 10398
all 10399
all 10400
spec 144 687 1758
spec 10401 687 10402
spec 10386 260 10403
spec 10371 680 10404
spec 92 687 1758
mp 10359 10405 10406
mp 686 10407 1758
mp 10322 10354 10408
mp 10301 10316 10409
+ 925 1
= 10411 10063
imp 10412 89
all 10413
imp 10414 89
= 10293 925
imp 10416 89
all 10417
imp 10418 89
= 10307 10257
imp 10420 89
all 10421
imp 10422 89
+ 10257 1
= 10424 5
imp 10425 89
all 10426
imp 10427 89
imp 10428 10311
imp 10423 10429
+ 6126 877
+ 10431 1
= 10432 17
imp 10433 89
all 10434
imp 10435 89
= 10432 5
imp 10437 89
all 10438
imp 10439 89
imp 108 10440
imp 10436 10441
all 10442
spec 125 10314 1758
spec 10443 690 10444
spec 10430 691 10445
* 682 168
+ 10447 1
= 10448 925
imp 10449 89
all 10450
imp 10451 89
= 10293 10447
imp 10453 89
all 10454
imp 10455 89
* 1147 260
= 10307 10457
imp 10458 89
all 10459
imp 10460 89
+ 10457 1
= 10462 5
imp 10463 89
all 10464
imp 10465 89
imp 10466 10311
imp 10461 10467
* 680 6
spec 10443 10469 10444
spec 10468 690 10470
= 10314 10469
= 10292 1
imp 10473 10311
spec 110 10314 1758
spec 10474 10469 10475
= 1 10447
mulS 680 5
law 10478
refl 10469
law 10480
subst 10477 10469 10314 10479 10481
mp 10472 10476 10482
mp 10456 10471 10483
= 1374 682
imp 10485 89
all 10486
imp 10487 89
= 1681 1147
imp 10489 89
all 10490
imp 10491 89
= 10462 1148
imp 10493 89
all 10494
imp 10495 89
imp 1634 10496
imp 10492 10497
= 1712 877
imp 10499 89
all 10500
imp 10501 89
* 877 17
+ 10503 1
= 10504 2128
imp 10505 89
all 10506
imp 10507 89
imp 108 10508
imp 10502 10509
all 10510
= 1744 112
imp 10512 89
all 10513
imp 10514 89
* 955 17
+ 10516 1
= 10517 148
imp 10518 89
all 10519
imp 10520 89
imp 108 10521
imp 10515 10522
all 10523
all 10524
spec 157 680 1758
spec 10525 680 10526
spec 10511 6 10527
spec 10498 1 10528
spec 92 680 1758
mp 10488 10529 10530
mp 186 10531 1758
mp 10452 10484 10532
mp 10419 10446 10533
= 691 691
spec 10413 17 1758
mp 10535 10536 10177
intro 10537
mp 10415 10534 10538
mp 10297 10410 10539
mp 10253 10291 10540
= 691 688
= 10063 1
imp 10543 10267
spec 110 691 1758
spec 10544 688 10545
= 1 10045
refl 688
law 10548
subst 10547 688 273 1758 10549
subst 10543 273 688 10550 1758
mp 10542 10546 10551
mp 10249 10541 10552
mp 10243 10244 10553
intro 10554
imp 204 89
spec 220 5 1868
mp 10556 10557 1758
mp 186 10555 10558
intro 10559
dne 10560
intro 10561
intro 10562
intro 10563
gen 10564
gen 10565
gen 10566
gen 10567
gen 10568
gen 10569
mp 701 10237 10570
intro 10571
+ 5 398
= 10573 127
spec 3099 398 1758
* 5 268
+ 17 10576
= 10577 1
= 25 42
spec 15 5 1758
spec 10579 398 10580
subst 10578 399 127 10006 10581
mp 10574 10575 10582
intro 10583
mp 3101 1758 10584
intro 10585
gen 10586
mp 402 10001 10587
intro 10588
dne 10589
intro 10590
gen 10591
gen 10592
gen 10593
gen 10594
mp 679 10572 10595
intro 10596
* 8229 1
* 7714 17
s 10599
= 10598 10600
imp 10601 89
all 10602
imp 10603 89
imp 2213 10604
all 10605
imp 10606 89
all 10607
imp 204 509
imp 425 10609
all 10610
* 6 634
s 10612
* 10613 1
* 5554 17
s 10615
= 10614 10616
imp 10617 89
all 10618
imp 10619 89
imp 560 10620
all 10621
imp 10622 89
all 10623
imp 10624 89
imp 10611 10625
imp 501 10626
spec 577 17 1758
spec 10627 5 10628
mp 615 10629 1758
mp 622 10630 1758
+ 7719 112
= 5 10632
imp 10633 89
all 10634
imp 10635 89
imp 10636 89
imp 9876 10637
imp 10638 89
imp 818 8938
imp 802 10640
all 10641
all 10642
imp 10643 89
imp 10639 10644
imp 10645 89
imp 10646 89
all 10647
imp 10648 89
s 10003
* 267 273
+ 10651 17
* 10650 10652
+ 273 10653
= 10654 275
imp 10655 89
all 10656
imp 10657 89
imp 10658 89
imp 272 10659
imp 10660 89
* 9322 112
s 10662
* 9321 641
+ 10664 127
* 10663 10665
+ 641 10666
= 10667 643
imp 10668 89
all 10669
imp 10670 89
imp 10671 89
imp 640 10672
imp 10673 89
imp 650 10674
imp 633 10675
all 10676
all 10677
imp 10678 89
imp 10661 10679
imp 10680 89
s 389
* 383 127
+ 10683 5
* 10682 10684
+ 127 10685
spec 10647 10686 1758
= 25 267
imp 10688 89
all 10689
imp 10690 89
spec 2061 383 2062
= 128 267
imp 10693 89
all 10694
imp 10695 89
= 113 273
imp 10697 89
all 10698
imp 10699 89
imp 2093 121
imp 10700 10701
spec 2239 112 2240
spec 10702 383 10703
mp 1771 10704 1758
+ 7302 1
= 10706 267
imp 10707 89
all 10708
imp 10709 89
= 128 7302
imp 10711 89
all 10712
imp 10713 89
= 1643 7325
imp 10715 89
all 10716
imp 10717 89
+ 7325 1
= 10719 5
imp 10720 89
all 10721
imp 10722 89
imp 10723 2093
imp 10718 10724
spec 3696 5523 3697
spec 10725 383 10726
= 112 5523
imp 4984 2093
spec 110 112 1758
spec 10729 5523 10730
= 1 7302
spec 56 112 1758
refl 5523
law 10734
subst 10732 5523 112 10733 10735
mp 10728 10731 10736
mp 10714 10727 10737
= 227 680
imp 10739 89
all 10740
imp 10741 89
= 10719 687
imp 10743 89
all 10744
imp 10745 89
imp 2093 10746
imp 10742 10747
= 227 682
imp 10749 89
all 10750
imp 10751 89
+ 6465 1
= 10753 925
imp 10754 89
all 10755
imp 10756 89
imp 108 10757
imp 10752 10758
all 10759
= 10753 148
imp 10761 89
all 10762
imp 10763 89
imp 108 10764
imp 615 10765
all 10766
all 10767
spec 157 51 1758
spec 10768 168 10769
spec 10760 112 10770
spec 10748 112 10771
spec 340 17 1758
mp 2251 10772 10773
mp 2426 10774 2468
mp 10710 10738 10775
mp 10696 10705 10776
mp 10691 10692 10777
mp 272 1758 10778
* 1 10684
+ 10780 127
* 10781 384
+ 10782 5
= 10686 10783
spec 10656 10781 1758
s 592
* 10786 10652
+ 273 10787
* 1 10652
+ 10789 273
* 10790 268
+ 10791 17
= 10788 10792
s 9877
* 7713 634
+ 10795 5
* 10794 10796
+ 634 10797
* 1 10796
+ 10799 634
* 10800 7714
+ 10801 5
= 10798 10802
all 10803
s 9896
* 9321 17
+ 10806 5
* 10805 10807
+ 17 10808
* 1 10807
+ 10810 17
* 10811 9322
+ 10812 5
= 10809 10813
all 10814
all 10815
spec 590 383 1758
spec 10816 127 10817
spec 10804 5 10818
spec 10793 1 10819
mp 10784 10785 10820
intro 10821
mp 10658 10779 10822
intro 10823
mp 10661 1758 10824
= 9943 10666
imp 10826 89
all 10827
imp 10828 89
* 7510 1
= 10830 5
imp 10831 89
all 10832
imp 10833 89
+ 809 5
= 10835 7516
imp 10836 89
all 10837
imp 10838 89
imp 10839 89
imp 7514 10840
imp 10841 89
imp 10834 10842
imp 7523 10843
+ 10795 112
* 10600 10845
= 169 7529
imp 10847 89
all 10848
imp 10849 89
+ 7534 17
= 842 10851
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
imp 10850 10856
imp 10857 89
* 7529 1
= 10859 5
imp 10860 89
all 10861
imp 10862 89
+ 842 5
= 10864 10851
imp 10865 89
all 10866
imp 10867 89
imp 10868 89
imp 10850 10869
imp 10870 89
imp 10863 10871
imp 10858 10872
all 10873
* 5745 1
= 10875 5
imp 10876 89
all 10877
imp 10878 89
+ 2119 5
= 10880 5751
imp 10881 89
all 10882
imp 10883 89
imp 10884 89
imp 5749 10885
imp 10886 89
imp 10879 10887
imp 5758 10888
all 10889
all 10890
= 3149 275
imp 10892 89
all 10893
imp 10894 89
imp 10895 89
imp 272 10896
imp 10897 89
+ 3149 5
= 10899 275
imp 10900 89
all 10901
imp 10902 89
imp 10903 89
imp 272 10904
imp 10905 89
imp 596 10906
imp 10898 10907
all 10908
all 10909
all 10910
spec 610 634 1758
spec 10911 273 10912
spec 10891 5 10913
spec 10874 1 10914
spec 10844 10846 10915
mp 650 10916 1758
= 9943 10663
imp 10918 89
all 10919
imp 10920 89
* 1147 641
s 10922
* 10923 127
s 10924
= 10830 10925
imp 10926 89
all 10927
imp 10928 89
* 10925 5
= 10830 10930
imp 10931 89
all 10932
imp 10933 89
imp 10929 10934
= 10859 17
imp 10936 89
all 10937
imp 10938 89
= 10859 69
imp 10940 89
all 10941
imp 10942 89
imp 10939 10943
all 10944
spec 445 8229 1758
spec 10945 10600 10946
spec 10935 10845 10947
= 7 634
imp 10949 89
all 10950
imp 10951 89
* 6 641
s 10953
* 10954 1
= 10955 10925
imp 10956 89
all 10957
imp 10958 89
imp 10952 10959
spec 10960 5 1758
mp 633 10961 1758
mp 10921 10948 10962
mp 10829 10917 10963
intro 10964
intro 10965
gen 10966
gen 10967
mp 10678 10825 10968
intro 10969
mp 10681 10687 10970
intro 10971
mp 10649 1758 10972
intro 10973
gen 10974
mp 10608 10631 10975
intro 10976
dne 10977
intro 10978
intro 10979
intro 10980
gen 10981
gen 10982
gen 10983
gen 10984
mp 674 10597 10985
intro 10986
mp 272 1758 1758
intro 10988
intro 10989
mp 281 1758 10990
intro 10991
dne 10992
mp 272 1758 10993
mp 279 1758 1758
intro 10995
intro 10996
mp 281 1758 10997
intro 10998
dne 10999
+ 634 17
= 11001 10632
imp 11002 89
all 11003
imp 11004 89
= 9877 17
imp 11006 89
all 11007
+ 9327 127
= 3314 11009
imp 11010 89
all 11011
imp 11012 89
* 8 7714
+ 11014 112
= 11001 11015
spec 11011 8 1758
* 18 9322
+ 11018 127
= 2419 11019
* 5 7714
+ 11021 112
= 1 641
refl 634
law 11024
subst 11023 634 11022 1758 11025
* 17 9322
+ 11027 127
+ 11028 1
= 11029 11019
* 9322 5
= 1 11031
refl 9877
law 11033
subst 11032 9877 17 1758 11034
subst 2476 17 9877 11035 2768
+ 11028 11031
= 11037 1
* 127 273
* 1 11039
* 1 273
* 5 11039
* 5 273
+ 11043 112
+ 11042 11044
+ 5 11045
+ 11041 11046
+ 11040 11047
+ 1 11048
= 1 11019
= 11019 1
+ 11042 11043
+ 5 11052
+ 11041 11053
+ 11040 11054
+ 1 11055
+ 11056 112
* 273 634
* 5 11058
* 5 634
* 17 11058
* 17 634
+ 11061 11062
+ 17 11063
+ 11060 11064
+ 11059 11065
+ 5 11066
+ 11067 127
= 11068 1
+ 11055 112
+ 1 11070
+ 11066 127
+ 5 11072
= 11073 8
= 11072 1
+ 11054 112
+ 11040 11076
+ 11065 127
+ 11059 11078
+ 11059 1
= 11079 11080
= 11078 1
+ 11053 112
+ 11041 11083
+ 11064 127
+ 11060 11085
+ 11060 1
= 11086 11087
= 11085 1
+ 11052 112
+ 5 11090
+ 11063 127
+ 17 11092
= 11093 25
+ 11063 1
+ 11062 1
+ 11061 11096
= 11095 11097
* 634 641
* 112 11099
+ 11100 5
+ 11101 1
+ 11100 8
= 11102 11103
all 11104
spec 23 11042 1758
spec 11105 11043 11106
spec 11098 112 11107
refl 11091
law 11109
subst 11094 11090 11045 11108 11110
+ 11064 1
+ 17 11095
= 11112 11113
+ 112 8
= 159 11115
all 11116
spec 23 5 1758
spec 11117 11052 11118
spec 11114 112 11119
subst 11089 11091 11046 11111 11120
refl 11084
law 11122
subst 11088 11083 11046 11121 11123
+ 11065 1
+ 11060 11112
= 11125 11126
* 17 641
+ 11128 5
+ 11129 1
+ 11128 8
= 11130 11131
all 11132
spec 23 11041 1758
spec 11133 11053 11134
spec 11127 112 11135
subst 11082 11084 11047 11124 11136
refl 11077
law 11138
subst 11081 11076 11047 11137 11139
+ 11066 1
+ 11059 11125
= 11141 11142
* 17 11099
+ 11144 5
+ 11145 1
+ 11144 8
= 11146 11147
all 11148
spec 23 11040 1758
spec 11149 11054 11150
spec 11143 112 11151
subst 11075 11077 11048 11140 11152
refl 11071
law 11154
subst 11074 11070 11048 11153 11155
+ 11067 1
+ 5 11141
= 11157 11158
spec 23 1 1758
spec 22 11055 11160
spec 11159 112 11161
subst 11069 11071 11049 11156 11162
= 11019 2348
= 11018 1
+ 11039 273
+ 51 11166
* 13 11167
+ 11058 634
+ 51 11169
* 8013 11170
= 11171 1
+ 11040 11041
+ 1 11173
+ 11174 11053
+ 11059 11060
+ 5 11176
+ 11177 11064
= 11178 1
+ 11173 11053
+ 1 11180
+ 11176 11064
+ 5 11182
= 11183 8
+ 11176 1
+ 11059 11087
= 11185 11186
spec 11149 11041 11150
spec 11187 11053 11188
refl 11181
law 11190
subst 11184 11180 11055 11189 11191
+ 11177 1
+ 5 11185
= 11193 11194
spec 22 11173 11160
spec 11195 11053 11196
subst 11179 11181 11056 11192 11197
* 1 11167
* 5 11167
+ 11199 11200
* 5 11170
* 17 11170
+ 11202 11203
= 11204 1
+ 11174 11200
+ 11177 11203
= 11207 11193
= 11203 1
* 5 51
* 5 11166
+ 11210 11211
* 17 51
* 17 11169
+ 11213 11214
= 11215 1
+ 5 11211
+ 17 11214
= 11218 25
+ 11058 1
* 17 11220
+ 11061 70
= 11221 11222
* 112 8
+ 148 434
= 11224 11225
all 11226
spec 74 5 1758
spec 11227 11039 11228
spec 11223 273 11229
refl 11217
law 11231
subst 11219 11211 11052 11230 11232
+ 1 11214
= 11215 11234
spec 53 5 1758
refl 11212
law 11237
subst 11235 11210 5 11236 11238
subst 11216 11217 11053 11233 11239
* 17 227
+ 11213 70
= 11241 11242
spec 11227 51 11228
spec 11243 11166 11244
subst 11209 11212 11053 11240 11245
refl 11206
law 11247
subst 11208 11200 11053 11246 11248
+ 1 11203
= 11204 11250
= 11202 1
* 1 11166
+ 52 11253
* 5 11169
+ 11210 11255
= 11256 1
+ 1 11253
+ 5 11255
= 11259 8
* 5 11220
+ 11059 59
= 11261 11262
spec 74 1 1758
spec 73 11039 11264
spec 11263 273 11265
refl 11258
law 11267
subst 11260 11253 11173 11266 11268
+ 1 11255
= 11256 11270
spec 53 1 1758
refl 11254
law 11273
subst 11271 52 1 11272 11274
subst 11257 11258 11174 11269 11275
* 5 227
+ 11210 59
= 11277 11278
spec 73 51 11264
spec 11279 11166 11280
subst 11252 11254 11174 11276 11281
refl 11201
law 11283
subst 11251 11199 11174 11282 11284
subst 11205 11206 11175 11249 11285
* 8013 1
+ 59 70
= 11287 11288
spec 80 1 1758
spec 79 5 11290
spec 11289 11167 11291
subst 11172 11201 11175 11286 11292
subst 11172 11175 11056 11198 11293
* 13 7714
* 8013 9322
= 11296 11287
= 9322 1
+ 11166 51
+ 11169 51
= 11300 1
+ 51 273
+ 11039 11302
+ 11058 227
+ 51 11220
= 11304 11305
+ 11099 8
+ 11099 1
+ 5 11308
= 11307 11309
all 11310
spec 34 11039 1758
spec 11311 51 11312
spec 11306 273 11313
+ 11039 3965
+ 634 51
+ 11058 11316
= 11317 11220
+ 1 634
= 1701 11319
spec 15 273 1758
spec 11320 51 11321
refl 11315
law 11323
subst 11318 3965 11302 11322 11324
+ 11169 1
+ 11058 1701
= 11326 11327
+ 11099 5
+ 11329 1
= 11330 11307
all 11331
spec 23 11039 1758
spec 11332 273 11333
spec 11328 51 11334
subst 11301 11315 11303 11325 11335
subst 11301 11303 11167 11314 11336
s 11166
= 1 11300
+ 11166 0
s 11340
+ 11169 0
s 11342
= 11343 193
add0 11166
law 11345
refl 11341
law 11347
subst 11344 11340 11166 11346 11348
addS 11166 0
law 11350
subst 11301 11341 11338 11349 11351
refl 11299
law 11353
subst 11339 11299 11338 11352 11354
= 9322 193
= 9321 1
* 3952 273
* 11302 634
= 11359 1
+ 273 11039
spec 11320 11039 11321
+ 7325 11039
* 51 634
+ 11364 11058
+ 1 11058
= 11365 11366
spec 56 273 1758
refl 11363
law 11369
subst 11367 7325 273 11368 11370
* 11302 1
* 273 1
+ 55 11373
= 11372 11374
+ 51 5
* 11376 1
+ 55 59
= 11377 11378
all 11379
spec 80 51 1758
spec 11380 127 11381
spec 11375 273 11382
subst 11360 11363 11361 11371 11383
subst 11360 11361 11166 11362 11384
* 1 634
= 9321 11386
= 682 1
= 1 3965
= 3965 1
= 3559 193
add0 127
law 11392
refl 2358
law 11394
subst 11391 2357 127 11393 11395
addS 127 0
law 11397
subst 11390 2358 680 11396 11398
refl 2352
law 11400
subst 11389 2352 680 11399 11401
subst 11388 2352 3952 3971 11402
refl 7713
law 11404
subst 11387 680 3952 11403 11405
subst 11357 11358 11166 11385 11406
refl 7714
law 11408
subst 11356 7713 11166 11407 11409
subst 11298 11338 11299 11355 11410
subst 11298 11299 11167 11337 11411
refl 11295
law 11413
subst 11297 7714 11167 11412 11414
= 11018 9327
spec 10579 1 10580
refl 11014
law 11418
subst 11416 8 13 11417 11419
subst 11165 11295 11168 11415 11420
subst 11165 11168 11056 11294 11421
refl 11015
law 11423
subst 11164 11014 11056 11422 11424
subst 11051 11057 11049 11163 11425
subst 11050 11015 11049 11426 11424
+ 11046 11174
+ 11062 127
+ 11061 11429
+ 17 11430
+ 11431 11177
= 11432 1
+ 11041 11045
+ 11040 11434
+ 1 11435
+ 5 11436
+ 11060 11430
+ 11059 11438
+ 5 11439
+ 17 11440
= 11441 1
+ 5 11435
+ 1 11443
+ 17 11439
+ 5 11445
= 11446 8
= 11445 1
+ 5 11434
+ 11040 11449
+ 17 11438
+ 11059 11451
= 11452 11080
+ 17 11087
+ 11060 25
= 11454 11455
+ 5 113
= 11115 11457
all 11458
spec 34 5 1758
spec 11459 11041 11460
spec 11456 11045 11461
refl 11450
law 11463
subst 11453 11449 11047 11462 11464
+ 17 11080
+ 11059 25
= 11466 11467
spec 11459 11040 11460
spec 11468 11434 11469
subst 11448 11450 11048 11465 11470
refl 11444
law 11472
subst 11447 11443 11048 11471 11473
spec 11459 1 11460
spec 32 11435 11475
subst 11442 11444 11049 11474 11476
+ 11045 11174
+ 5 11478
+ 11430 11177
+ 17 11480
= 11481 25
= 11480 1
+ 11041 11044
+ 11040 11484
+ 1 11485
+ 11042 11486
+ 11060 11429
+ 11059 11488
+ 5 11489
+ 11061 11490
= 11491 1
+ 11042 11485
+ 1 11493
+ 11061 11489
+ 5 11495
= 11496 8
= 11495 1
+ 11042 11484
+ 11040 11499
+ 11061 11488
+ 11059 11501
= 11502 11080
+ 11061 11087
+ 11061 1
+ 11060 11505
= 11504 11506
+ 11100 1
+ 5 11508
= 11103 11509
all 11510
spec 34 11042 1758
spec 11511 11041 11512
spec 11507 11044 11513
refl 11500
law 11515
subst 11503 11499 11434 11514 11516
+ 11061 11080
+ 11059 11505
= 11518 11519
spec 11511 11040 11512
spec 11520 11484 11521
subst 11498 11500 11435 11517 11522
refl 11494
law 11524
subst 11497 11493 11435 11523 11525
+ 11061 8
+ 5 11505
= 11527 11528
spec 11511 1 11512
spec 11529 11485 11530
subst 11492 11494 11436 11526 11531
+ 11044 11174
+ 11042 11533
+ 11429 11177
+ 11061 11535
= 11536 11505
= 11535 1
+ 11041 112
+ 11040 11539
+ 1 11540
+ 11043 11541
+ 11060 127
+ 11059 11543
+ 5 11544
+ 11062 11545
= 11546 1
+ 11043 11540
+ 1 11548
+ 11062 11544
+ 5 11550
= 11551 8
= 11550 1
+ 11043 11539
+ 11040 11554
+ 11062 11543
+ 11059 11556
= 11557 11080
+ 11062 11087
+ 11060 11096
= 11559 11560
* 112 641
+ 11562 8
+ 11562 1
+ 5 11564
= 11563 11565
all 11566
spec 34 11043 1758
spec 11567 11041 11568
spec 11561 112 11569
refl 11555
law 11571
subst 11558 11554 11484 11570 11572
+ 11062 11080
+ 11059 11096
= 11574 11575
spec 11567 11040 11568
spec 11576 11539 11577
subst 11553 11555 11485 11573 11578
refl 11549
law 11580
subst 11552 11548 11485 11579 11581
+ 11062 8
+ 5 11096
= 11583 11584
spec 11567 1 11568
spec 11585 11540 11586
subst 11547 11549 11486 11582 11587
+ 112 11174
+ 11043 11589
+ 127 11177
+ 11062 11591
= 11592 11096
= 11591 1
+ 112 11173
+ 1 11595
+ 127 11176
+ 5 11597
= 11598 8
= 11597 1
+ 112 11041
+ 11040 11601
+ 127 11060
+ 11059 11603
= 11604 11080
spec 2349 11041 2350
refl 11602
law 11607
subst 11605 11601 11539 11606 11608
+ 127 11080
+ 11059 128
= 11610 11611
+ 273 8
+ 5 1643
= 11613 11614
all 11615
spec 34 112 1758
spec 11616 11040 11617
spec 11612 11041 11618
subst 11600 11602 11540 11609 11619
refl 11596
law 11621
subst 11599 11595 11540 11620 11622
spec 11616 1 11617
spec 3959 11173 11624
subst 11594 11596 11541 11623 11625
refl 11590
law 11627
subst 11593 11589 11541 11626 11628
+ 11429 1
+ 11062 128
= 11630 11631
+ 11562 5
+ 11633 1
= 11634 11563
all 11635
spec 23 11043 1758
spec 11636 112 11637
spec 11632 11174 11638
subst 11538 11590 11542 11629 11639
subst 11538 11542 11486 11588 11640
refl 11534
law 11642
subst 11537 11533 11486 11641 11643
+ 11430 1
+ 11061 11630
= 11645 11646
spec 11105 11044 11106
spec 11647 11174 11648
subst 11483 11534 11487 11644 11649
subst 11483 11487 11436 11532 11650
refl 11479
law 11652
subst 11482 11478 11436 11651 11653
+ 11431 1
+ 17 11645
= 11655 11656
spec 11117 11045 11118
spec 11657 11174 11658
subst 11433 11479 11437 11654 11659
subst 11433 11437 11049 11477 11660
+ 11046 9877
+ 11431 11031
= 11663 11655
= 11031 1
* 11167 1
* 11170 5
= 11667 1
* 11166 1
+ 55 11669
* 11169 5
+ 228 11671
= 11672 1
+ 1 11669
+ 5 11671
= 11675 8
= 11671 1
* 11039 1
+ 11678 11373
* 11058 5
* 634 5
+ 11680 11681
= 11682 1
+ 11040 11373
+ 11059 11681
= 11685 11080
* 634 1
= 11687 11386
spec 66 273 1758
spec 11688 1 11689
refl 11684
law 11691
subst 11686 11373 11041 11690 11692
+ 1 11681
= 11682 11694
= 11680 1
* 127 11041
* 273 11060
= 11698 1
* 1 127
* 11700 273
* 11043 1
* 5 11373
= 11702 11703
spec 86 1 1758
spec 85 127 11705
spec 11704 273 11706
* 127 1
* 11708 273
* 273 5
* 11710 634
= 11711 11386
= 11373 11041
spec 66 127 1758
spec 11713 1 11714
refl 11709
law 11716
subst 11712 11708 11700 11715 11717
= 1 11711
* 11710 1
* 273 59
= 11720 11721
* 11681 1
* 634 59
= 11723 11724
all 11725
spec 86 127 1758
spec 11726 1 11727
spec 11722 273 11728
subst 11719 11709 11697 11729 11717
subst 11699 11709 11701 11718 11730
subst 11699 11701 11040 11707 11731
* 127 11373
* 273 11681
= 11734 11373
refl 11733
law 11736
subst 11735 11373 11041 11690 11737
* 11058 1
* 273 11687
= 11739 11740
spec 11726 273 11727
spec 11741 1 11742
subst 11696 11733 11697 11738 11743
subst 11696 11697 11040 11732 11744
refl 11679
law 11746
subst 11695 11678 11040 11745 11747
subst 11683 11684 11173 11693 11748
* 11169 1
+ 11739 11687
= 11750 11751
* 11329 1
* 11099 1
+ 11754 59
= 11753 11755
all 11756
spec 80 11039 1758
spec 11757 273 11758
spec 11752 1 11759
subst 11677 11679 11173 11749 11760
refl 11674
law 11762
subst 11676 11669 11173 11761 11763
+ 1 11671
= 11672 11765
spec 56 1 1758
refl 11670
law 11768
subst 11766 55 1 11767 11769
subst 11673 11674 11174 11764 11770
* 11170 1
+ 55 11750
= 11772 11773
spec 11380 11166 11381
spec 11774 1 11775
subst 11668 11670 11174 11771 11776
= 11031 64
subst 11778 7714 11167 11412 11034
subst 11665 11666 11174 11777 11779
refl 11662
law 11781
subst 11664 9877 11174 11780 11782
+ 1 11031
= 11037 11784
= 11028 1
= 11028 2348
= 11027 1
= 11027 70
refl 11021
law 11790
subst 11789 7714 11167 11412 11791
subst 11788 11200 11053 11246 11792
refl 11022
law 11794
subst 11787 11021 11053 11793 11795
subst 11786 11083 11046 11121 11796
+ 11022 9877
refl 11798
law 11799
subst 11785 11022 11046 11797 11800
subst 11038 11662 11428 11783 11801
subst 11038 11428 11049 11661 11802
subst 11038 11049 11015 11427 11803
subst 11030 9877 17 11036 11804
subst 11020 11022 634 11026 11805
mp 11016 11017 11806
intro 11807
mp 11013 1758 11808
intro 11809
gen 11810
mp 11008 1758 11811
intro 11812
dne 11813
mp 11005 1758 11814
intro 11815
gen 11816
mp 278 11000 11817
intro 11818
dne 11819
mp 601 10994 11820
intro 11821
intro 11822
intro 11823
gen 11824
gen 11825
gen 11826
gen 11827
gen 11828
mp 611 10987 11829
intro 11830
* 127 112
+ 11832 17
* 785 11833
+ 112 11834
= 11835 1
* 5 112
* 1 11837
* 17 112
* 1 11839
* 112 112
* 17 11841
* 1 11842
+ 17 11839
+ 5 11844
+ 11843 11845
+ 11840 11846
+ 11838 11847
+ 64 11848
* 5 11833
+ 11850 112
* 11851 680
+ 11852 17
= 1 11853
= 11853 1
+ 11843 11844
+ 11840 11856
+ 11838 11857
+ 64 11858
+ 11859 5
* 5 17
* 17 127
* 5 11862
* 112 127
* 5 11864
* 127 127
* 112 11866
* 5 11867
+ 112 11864
+ 11868 11869
+ 11865 11870
+ 11863 11871
+ 11861 11872
+ 11873 17
= 11874 1
+ 11858 5
+ 64 11876
+ 11872 17
+ 11861 11878
+ 11861 1
= 11879 11880
= 11878 1
+ 11857 5
+ 11838 11883
+ 11871 17
+ 11863 11885
+ 11863 1
= 11886 11887
= 11885 1
+ 11856 5
+ 11840 11890
+ 11870 17
+ 11865 11892
+ 11865 1
= 11893 11894
= 11892 1
+ 11844 5
+ 11843 11897
+ 11869 17
+ 11868 11899
+ 11868 1
= 11900 11901
= 11899 1
+ 5 11839
+ 17 11904
+ 112 25
+ 17 113
= 11906 11907
spec 3960 5 3961
spec 11908 11839 11909
+ 11839 5
+ 17 11911
+ 11864 17
+ 112 11913
= 11914 113
+ 11864 1
+ 1 11864
= 11916 11917
spec 15 11839 1758
spec 11918 5 11919
refl 11912
law 11921
subst 11915 11911 11904 11920 11922
+ 11869 1
+ 112 11916
= 11924 11925
spec 3980 11839 3981
spec 11926 5 11927
subst 11903 11912 11905 11923 11928
subst 11903 11905 11845 11910 11929
refl 11898
law 11931
subst 11902 11897 11845 11930 11932
+ 11870 1
+ 11868 11924
= 11934 11935
* 273 273
* 127 11937
* 17 11938
+ 11939 5
+ 11940 1
+ 11939 8
= 11941 11942
all 11943
spec 23 11843 1758
spec 11944 11844 11945
spec 11936 5 11946
subst 11896 11898 11846 11933 11947
refl 11891
law 11949
subst 11895 11890 11846 11948 11950
+ 11871 1
+ 11865 11934
= 11952 11953
* 17 11039
+ 11955 5
+ 11956 1
+ 11955 8
= 11957 11958
all 11959
spec 23 11840 1758
spec 11960 11856 11961
spec 11954 5 11962
subst 11889 11891 11847 11951 11963
refl 11884
law 11965
subst 11888 11883 11847 11964 11966
+ 11872 1
+ 11863 11952
= 11968 11969
* 112 273
* 17 11971
+ 11972 5
+ 11973 1
+ 11972 8
= 11974 11975
all 11976
spec 23 11838 1758
spec 11977 11857 11978
spec 11970 5 11979
subst 11882 11884 11848 11967 11980
refl 11877
law 11982
subst 11881 11876 11848 11981 11983
+ 11873 1
+ 11861 11968
= 11985 11986
+ 11911 1
+ 11839 8
= 11988 11989
all 11990
spec 23 64 1758
spec 11991 11858 11992
spec 11987 5 11993
subst 11875 11877 11849 11984 11994
= 11853 42
= 11852 1
+ 11840 17
+ 64 11998
* 11999 2344
+ 11865 112
+ 11861 12001
* 12002 3952
= 12003 1
+ 64 11838
+ 12005 11857
+ 11861 11863
+ 12007 1
+ 11861 11887
= 12008 12009
spec 11991 11838 11992
spec 12010 11857 12011
* 64 2344
* 11998 2344
+ 12013 12014
* 11861 3952
* 12001 3952
+ 12016 12017
= 12018 1
+ 12005 12014
+ 12007 12017
= 12021 12008
= 12017 1
+ 11840 11843
+ 12024 11844
+ 11865 11868
+ 12026 1
+ 11865 11901
= 12027 12028
spec 11960 11843 11961
spec 12029 11844 12030
* 11840 2344
* 17 2344
+ 12032 12033
* 11865 3952
* 112 3952
+ 12035 12036
= 12037 1
+ 12024 12033
+ 12026 12036
= 12040 12027
= 12036 1
+ 11213 11839
* 112 51
+ 12044 11864
= 12045 11917
spec 53 17 1758
refl 12043
law 12048
subst 12046 11213 17 12047 12049
* 112 227
+ 12044 434
= 12051 12052
* 127 8
* 127 5
+ 12055 11708
= 12054 12056
all 12057
spec 74 17 1758
spec 12058 51 12059
spec 12053 112 12060
subst 12042 12043 11844 12050 12061
refl 12039
law 12063
subst 12041 12033 11844 12062 12064
+ 1 12036
= 12037 12066
= 12035 1
* 11840 51
* 11840 112
+ 12069 12070
* 11865 51
* 11865 127
+ 12072 12073
= 12074 1
+ 11840 12070
+ 11865 12073
= 12077 11894
= 12073 1
* 11839 112
* 1 12080
* 11864 127
* 5 12082
= 12083 59
* 11864 1
* 112 11708
= 12085 12086
* 12055 1
* 127 59
= 12088 12089
all 12090
spec 86 17 1758
spec 12091 112 12092
spec 12087 112 12093
refl 12081
law 12095
subst 12084 12080 11842 12094 12096
* 11865 1
* 5 12085
= 12098 12099
spec 85 11839 11705
spec 12100 112 12101
subst 12079 12081 11843 12097 12102
refl 12076
law 12104
subst 12078 12070 11843 12103 12105
+ 1 12073
= 12074 12107
spec 53 11840 1758
refl 12071
law 12110
subst 12108 12069 11840 12109 12111
subst 12075 12076 12024 12106 12112
* 11865 227
+ 12072 12098
= 12114 12115
* 11955 8
* 11955 5
* 11955 1
+ 12118 12119
= 12117 12120
all 12121
spec 74 11840 1758
spec 12122 51 12123
spec 12116 112 12124
subst 12068 12071 12024 12113 12125
refl 12034
law 12127
subst 12067 12032 12024 12126 12128
subst 12038 12039 12025 12065 12129
* 12001 1
+ 12098 434
= 12131 12132
* 11956 1
+ 12119 59
= 12134 12135
all 12136
spec 80 11840 1758
spec 12137 17 12138
spec 12133 2344 12139
subst 12023 12034 12025 12130 12140
subst 12023 12025 11857 12031 12141
refl 12020
law 12143
subst 12022 12014 11857 12142 12144
+ 1 12017
= 12018 12146
= 12016 1
* 64 51
* 64 112
+ 12149 12150
* 11861 51
* 11861 127
+ 12152 12153
= 12154 1
+ 64 12150
+ 11861 12153
= 12157 11880
* 11861 1
* 5 70
= 12159 12160
spec 85 5 11705
spec 12161 112 12162
refl 12156
law 12164
subst 12158 12150 11838 12163 12165
+ 1 12153
= 12154 12167
spec 53 64 1758
refl 12151
law 12170
subst 12168 12149 64 12169 12171
subst 12155 12156 12005 12166 12172
* 11861 227
+ 12152 12159
= 12174 12175
* 11839 8
* 11839 5
* 11839 1
+ 12178 12179
= 12177 12180
all 12181
spec 74 64 1758
spec 12182 51 12183
spec 12176 112 12184
subst 12148 12151 12005 12173 12185
refl 12015
law 12187
subst 12147 12013 12005 12186 12188
subst 12019 12020 12006 12145 12189
* 12002 1
+ 12159 12131
= 12191 12192
* 11911 1
+ 12179 59
= 12194 12195
all 12196
spec 80 64 1758
spec 12197 11998 12198
spec 12193 2344 12199
subst 12004 12015 12006 12190 12200
subst 12004 12006 11859 12012 12201
* 11999 260
* 12002 680
= 12204 12191
refl 12203
law 12206
subst 12205 260 2344 2379 12207
* 1 680
= 11852 12209
= 11851 1
+ 64 11840
+ 12212 17
+ 11861 11865
+ 12214 1
+ 11861 11894
= 12215 12216
spec 11991 11840 11992
spec 12217 17 12218
= 11851 2419
= 11850 1
* 1 11904
* 5 25
+ 11861 59
= 12223 12224
spec 73 5 11264
spec 12225 11839 12226
= 11850 59
= 11833 1
= 11833 42
= 11708 11700
spec 66 112 1758
spec 12231 17 12232
refl 580
law 12234
subst 12230 490 11839 12233 12235
subst 12229 11911 11904 11920 12236
refl 583
law 12238
subst 12228 580 11904 12237 12239
subst 12221 12222 12212 12227 12240
refl 584
law 12242
subst 12220 583 12212 12241 12243
subst 12211 12213 11999 12219 12244
refl 585
law 12246
subst 12210 584 11999 12245 12247
subst 11997 12203 12000 12208 12248
subst 11997 12000 11859 12202 12249
refl 586
law 12251
subst 11996 585 11859 12250 12252
subst 11855 11860 11849 11995 12253
subst 11854 586 11849 12254 12252
+ 11843 11904
+ 11840 12256
+ 11838 12257
+ 64 12258
+ 17 12259
+ 17 11864
+ 11868 12261
+ 11865 12262
+ 11863 12263
+ 11861 12264
+ 112 12265
= 12266 1
+ 17 12258
+ 64 12268
+ 112 12264
+ 11861 12270
= 12271 11880
= 12270 1
+ 17 12257
+ 11838 12274
+ 112 12263
+ 11863 12276
= 12277 11887
= 12276 1
+ 17 12256
+ 11840 12280
+ 112 12262
+ 11865 12282
= 12283 11894
= 12282 1
+ 11843 11905
+ 112 12261
+ 11868 12287
= 12288 11901
refl 12286
law 12290
subst 12289 11905 11845 11910 12291
+ 112 11901
+ 11868 113
= 12293 12294
spec 3960 11843 3961
spec 12295 11904 12296
subst 12285 12286 11846 12292 12297
refl 12281
law 12299
subst 12284 12280 11846 12298 12300
+ 112 11894
+ 11865 113
= 12302 12303
spec 3960 11840 3961
spec 12304 12256 12305
subst 12279 12281 11847 12301 12306
refl 12275
law 12308
subst 12278 12274 11847 12307 12309
+ 112 11887
+ 11863 113
= 12311 12312
spec 3960 11838 3961
spec 12313 12257 12314
subst 12273 12275 11848 12310 12315
refl 12269
law 12317
subst 12272 12268 11848 12316 12318
+ 112 11880
+ 11861 113
= 12320 12321
spec 3960 64 3961
spec 12322 12258 12323
subst 12267 12269 11849 12319 12324
= 11835 113
= 11834 1
* 1 112
+ 1 12328
+ 51 12329
* 12330 11904
* 5 127
+ 5 12332
+ 51 12333
* 12334 12261
= 12335 1
+ 11838 12024
+ 64 12337
+ 11904 12338
+ 11863 12026
+ 11861 12340
+ 12261 12341
= 12342 1
+ 11843 11839
+ 11840 12344
+ 11838 12345
+ 64 12346
+ 5 12347
+ 11868 11864
+ 11865 12349
+ 11863 12350
+ 11861 12351
+ 17 12352
= 12353 1
+ 5 12346
+ 64 12355
+ 17 12351
+ 11861 12357
= 12358 11880
= 12357 1
+ 5 12345
+ 11838 12361
+ 17 12350
+ 11863 12363
= 12364 11887
= 12363 1
+ 5 12344
+ 11840 12367
+ 17 12349
+ 11865 12369
= 12370 11894
+ 17 11901
+ 11868 25
= 12372 12373
spec 11459 11843 11460
spec 12374 11839 12375
refl 12368
law 12377
subst 12371 12367 12256 12376 12378
+ 17 11894
+ 11865 25
= 12380 12381
spec 11459 11840 11460
spec 12382 12344 12383
subst 12366 12368 12257 12379 12384
refl 12362
law 12386
subst 12365 12361 12257 12385 12387
+ 17 11887
+ 11863 25
= 12389 12390
spec 11459 11838 11460
spec 12391 12345 12392
subst 12360 12362 12258 12388 12393
refl 12356
law 12395
subst 12359 12355 12258 12394 12396
+ 17 11880
+ 11861 25
= 12398 12399
spec 11459 64 11460
spec 12400 12346 12401
subst 12354 12356 12259 12397 12402
+ 11839 12338
+ 5 12404
+ 11864 12341
+ 17 12406
= 12407 25
= 12406 1
+ 11839 12337
+ 64 12410
+ 11864 12340
+ 11861 12412
= 12413 11880
= 12412 1
+ 11839 12024
+ 11838 12416
+ 11864 12026
+ 11863 12418
= 12419 11887
= 12418 1
+ 11839 11843
+ 11840 12422
+ 11864 11868
+ 11865 12424
= 12425 11894
spec 11918 11843 11919
refl 12423
law 12428
subst 12426 12422 12344 12427 12429
+ 11864 11894
+ 11865 11916
= 12431 12432
+ 11039 8
+ 11039 1
+ 5 12435
= 12434 12436
all 12437
spec 34 11839 1758
spec 12438 11840 12439
spec 12433 11843 12440
subst 12421 12423 12345 12430 12441
refl 12417
law 12443
subst 12420 12416 12345 12442 12444
+ 11864 11887
+ 11863 11916
= 12446 12447
spec 12438 11838 12439
spec 12448 12024 12449
subst 12415 12417 12346 12445 12450
refl 12411
law 12452
subst 12414 12410 12346 12451 12453
+ 11864 11880
+ 11861 11916
= 12455 12456
spec 12438 64 12439
spec 12457 12337 12458
subst 12409 12411 12347 12454 12459
refl 12405
law 12461
subst 12408 12404 12347 12460 12462
+ 12261 1
+ 17 11916
= 12464 12465
spec 11117 11839 11118
spec 12466 12338 12467
subst 12343 12405 12348 12463 12468
subst 12343 12348 12259 12403 12469
* 51 11904
* 12329 11904
+ 12471 12472
* 51 12261
* 12333 12261
+ 12474 12475
= 12476 1
+ 11904 12472
+ 12261 12475
= 12479 12464
= 12475 1
+ 11838 11843
+ 12212 12482
+ 11863 11868
+ 12214 12484
= 12485 1
+ 11840 12482
+ 64 12487
+ 11865 12484
+ 11861 12489
= 12490 11880
+ 11865 11887
+ 11863 11894
= 12492 12493
+ 11955 1
+ 5 12495
= 11958 12496
all 12497
spec 34 11840 1758
spec 12498 11838 12499
spec 12494 11843 12500
refl 12488
law 12502
subst 12491 12487 12337 12501 12503
spec 12217 12482 12218
subst 12486 12488 12338 12504 12505
* 12328 11904
+ 12222 12507
* 5 12261
* 12332 12261
+ 12509 12510
= 12511 1
+ 12212 12507
+ 12214 12510
= 12514 12215
= 12510 1
* 12328 5
* 12328 11839
+ 12517 12518
* 12332 17
* 12332 11864
+ 12520 12521
= 12522 1
+ 11838 12518
+ 11863 12521
= 12525 11887
= 12521 1
* 112 11839
* 1 12528
* 127 11864
* 5 12530
= 12531 59
= 12530 1
* 490 112
* 11832 127
= 12535 11700
refl 12534
law 12537
subst 12536 490 11839 12233 12538
= 1 12535
* 11832 1
* 127 434
= 12541 12542
all 11722
spec 86 112 1758
spec 12544 17 12545
spec 12543 112 12546
subst 12540 12534 12528 12547 12538
subst 12533 12534 12080 12539 12548
subst 12533 12080 11842 12094 12549
refl 12529
law 12551
subst 12532 12528 11842 12550 12552
* 12332 1
* 5 11708
= 12554 12555
spec 85 112 11705
spec 12556 11839 12557
subst 12527 12529 11843 12553 12558
refl 12524
law 12560
subst 12526 12518 11843 12559 12561
+ 1 12521
= 12522 12563
= 12520 1
* 1 148
* 5 146
= 12567 59
spec 12231 5 12232
refl 12566
law 12570
subst 12568 148 11837 12569 12571
spec 12556 5 12557
subst 12565 12566 11838 12572 12573
refl 12519
law 12575
subst 12564 12517 11838 12574 12576
subst 12523 12524 12482 12562 12577
* 12332 25
+ 12520 12554
= 12579 12580
* 17 273
* 12582 8
* 12582 5
* 12582 1
+ 12584 12585
= 12583 12586
all 12587
spec 74 12328 1758
spec 12588 5 12589
spec 12581 11839 12590
subst 12516 12519 12482 12578 12591
refl 12513
law 12593
subst 12515 12507 12482 12592 12594
+ 1 12510
= 12511 12596
refl 12508
law 12598
subst 12597 12222 12212 12227 12599
subst 12512 12513 12483 12595 12600
* 12333 1
+ 59 12554
= 12602 12603
spec 79 12328 11290
spec 12604 11904 12605
subst 12481 12508 12483 12601 12606
subst 12481 12483 12338 12506 12607
refl 12478
law 12609
subst 12480 12472 12338 12608 12610
+ 1 12475
= 12476 12612
= 12474 1
* 51 11839
+ 228 12615
* 51 11864
+ 6465 12617
= 12618 1
+ 5 12615
+ 17 12617
= 12621 25
spec 56 11839 1758
refl 12620
law 12624
subst 12622 12615 11839 12623 12625
+ 1 12617
= 12618 12627
spec 56 5 1758
refl 12616
law 12630
subst 12628 228 5 12629 12631
subst 12619 12620 11904 12626 12632
* 51 25
+ 6465 55
= 12634 12635
* 51 8
+ 228 55
= 12637 12638
all 12639
spec 74 51 1758
spec 12640 5 12641
spec 12636 11839 12642
subst 12614 12616 11904 12633 12643
refl 12473
law 12645
subst 12613 12471 11904 12644 12646
subst 12477 12478 12339 12611 12647
* 12334 1
+ 55 12602
= 12649 12650
spec 11380 12329 11381
spec 12651 11904 12652
subst 12336 12473 12339 12648 12653
subst 12336 12339 12259 12470 12654
* 12330 580
* 12334 11833
= 12657 12649
refl 12656
law 12659
subst 12658 580 11904 12237 12660
* 1 11833
= 11834 12662
= 785 1
+ 12329 51
+ 12333 51
= 12666 1
+ 51 12328
+ 1 12668
+ 5 227
+ 51 8
= 12670 12671
spec 34 1 1758
spec 33 51 12673
spec 12672 12328 12674
+ 12328 51
+ 1 12676
+ 12332 51
+ 5 12678
= 12679 8
+ 12332 1
+ 1 12332
= 12681 12682
spec 15 12328 1758
spec 12683 51 12684
refl 12677
law 12686
subst 12680 12676 12668 12685 12687
+ 12333 1
+ 5 12681
= 12689 12690
spec 22 12328 11160
spec 12691 51 12692
subst 12667 12677 12669 12688 12693
subst 12667 12669 12330 12675 12694
s 12329
= 1 12666
+ 12329 0
s 12698
+ 12333 0
s 12700
= 12701 193
add0 12329
law 12703
refl 12699
law 12705
subst 12702 12698 12329 12704 12706
addS 12329 0
law 12708
subst 12667 12699 12696 12707 12709
refl 12665
law 12711
subst 12697 12665 12696 12710 12712
= 785 193
= 687 1
* 2344 1
* 3952 5
= 12717 1
+ 55 434
+ 228 12055
= 12720 1
+ 1 434
+ 5 12055
= 12723 8
spec 12231 1 12232
refl 12722
law 12726
subst 12724 434 12328 12725 12727
+ 1 12055
= 12720 12729
refl 12719
law 12731
subst 12730 55 1 11767 12732
subst 12721 12722 12329 12728 12733
* 3952 1
+ 55 11708
= 12735 12736
spec 11380 112 11381
spec 12737 1 12738
subst 12718 12719 12329 12734 12739
= 687 64
refl 369
law 12742
subst 12741 260 2344 2379 12743
subst 12715 12716 12329 12740 12744
refl 579
law 12746
subst 12714 369 12329 12745 12747
subst 12664 12696 12665 12713 12748
subst 12664 12665 12330 12695 12749
refl 581
law 12751
subst 12663 579 12330 12750 12752
subst 12327 12656 12331 12661 12753
subst 12327 12331 12259 12655 12754
refl 582
law 12756
subst 12326 581 12259 12755 12757
subst 11836 12260 11849 12325 12758
subst 11836 11849 586 12255 12759
gen 12760
gen 12761
gen 12762
gen 12763
mp 591 11831 12764
intro 12765
imp 560 10604
all 12767
imp 12768 89
all 12769
imp 12770 89
imp 204 12771
all 12772
spec 12772 1 1758
spec 92 1 1758
mp 92 12774 12775
intro 12776
imp 368 10604
all 12778
imp 12779 89
all 12780
imp 12781 89
imp 219 12782
imp 12772 12783
all 12784
= 7 0
imp 12786 89
all 12787
imp 12788 89
imp 12789 569
all 12790
imp 12791 89
all 12792
imp 12793 89
imp 97 12794
ind 12772
* 6 112
s 12797
* 12798 1
* 384 0
s 12800
= 12799 12801
imp 12802 89
all 12803
imp 12804 89
imp 12789 12805
all 12806
spec 12792 0 1758
spec 181 1 1758
imp 97 186
imp 9197 12810
imp 108 1634
imp 2301 12812
all 12813
spec 125 193 1758
spec 12814 0 12815
spec 12811 1 12816
mp 12789 12817 1758
mp 97 12818 4134
mp 180 12809 12819
intro 12820
dne 12821
intro 12822
gen 12823
mp 12807 12808 12824
intro 12825
intro 12826
mp 12795 12796 12827
spec 9836 5 9837
mp 102 12829 9839
mp 219 12830 1758
mp 204 1758 12831
= 7 680
imp 12833 89
all 12834
imp 12835 89
* 9322 17
s 12837
= 10614 12838
imp 12839 89
all 12840
imp 12841 89
imp 12836 12842
all 12843
imp 12844 89
all 12845
imp 12846 89
* 521 5
= 12848 10794
imp 12849 89
all 12850
imp 12851 89
imp 12852 89
all 12853
= 113 112
imp 12855 89
all 12856
imp 12857 89
* 636 5
= 12859 10805
imp 12860 89
all 12861
imp 12862 89
imp 12863 89
all 12864
imp 12865 89
imp 2213 12866
imp 2426 12867
imp 9320 12868
imp 9313 12869
imp 1678 9370
imp 425 12871
all 12872
* 804 5
s 10830
= 12874 12875
imp 12876 89
all 12877
imp 12878 89
imp 12879 89
all 12880
imp 12881 89
imp 219 12882
imp 3101 12883
imp 12873 12884
imp 9366 12885
all 12886
= 227 641
imp 12888 89
all 12889
imp 12890 89
= 59 809
imp 12892 89
all 12893
imp 12894 89
imp 505 12895
imp 425 12896
all 12897
* 837 5
* 7014 1
s 12900
= 12899 12901
imp 12902 89
all 12903
imp 12904 89
imp 12905 89
all 12906
imp 12907 89
imp 219 12908
imp 516 12909
imp 12898 12910
imp 12891 12911
all 12912
all 12913
spec 537 112 1758
spec 12914 17 12915
spec 12887 17 12916
spec 12870 5 12917
mp 501 12918 1758
mp 512 12919 1758
spec 92 17 1758
mp 12858 12920 12921
mp 859 12922 1758
= 7 682
imp 12924 89
all 12925
imp 12926 89
* 10923 17
s 12928
= 10955 12929
imp 12930 89
all 12931
imp 12932 89
imp 12927 12933
all 12934
imp 12935 89
all 12936
imp 12937 89
= 7 1147
imp 12939 89
all 12940
imp 12941 89
* 9586 1
* 9617 17
s 12944
= 12943 12945
imp 12946 89
all 12947
imp 12948 89
imp 12942 12949
all 12950
imp 12951 89
all 12952
imp 12953 89
* 127 12929
+ 12955 17
* 10923 12956
s 12957
= 10955 12958
imp 12959 89
all 12960
imp 12961 89
imp 12927 12962
all 12963
* 17 10794
+ 12965 1
spec 12952 12966 1758
* 837 1
= 12968 5
imp 12969 89
all 12970
imp 12971 89
s 11031
* 10663 12973
* 112 12973
+ 12975 5
* 9322 12976
s 12977
= 1 12958
* 10923 1
s 12980
* 127 12981
+ 12982 1
* 10923 12983
s 12984
* 10925 12981
= 12985 12986
* 9617 1
s 12988
* 5 12989
+ 12990 1
* 9617 12991
s 12992
* 9617 5
s 12994
* 12995 12989
= 12993 12996
all 12997
spec 548 9322 1758
spec 12998 112 12999
spec 12987 5 13000
refl 12978
law 13002
subst 12979 12978 12974 13001 13003
imp 4902 89
* 10925 12929
= 10955 13006
imp 13007 89
all 13008
imp 13009 89
* 9617 273
s 13011
= 12968 13012
imp 13013 89
all 13014
imp 13015 89
* 13012 5
= 12968 13017
imp 13018 89
all 13019
imp 13020 89
imp 13016 13021
= 10875 17
imp 13023 89
all 13024
imp 13025 89
= 10875 69
imp 13027 89
all 13028
imp 13029 89
imp 13026 13030
all 13031
* 193 634
s 13033
spec 445 13034 1758
spec 13032 10663 13035
spec 13022 12973 13036
= 7 273
imp 13038 89
all 13039
imp 13040 89
= 12943 13012
imp 13042 89
all 13043
imp 13044 89
imp 10952 13045
spec 13046 1 1758
spec 210 1 1758
spec 209 127 13048
spec 448 1 1758
spec 447 127 13050
mp 12927 13051 1758
mp 1539 13049 13052
mp 13005 13053 1758
mp 13041 13047 13054
mp 10959 13037 13055
mp 13010 1758 13056
intro 13057
* 9617 112
s 13059
* 13012 13060
= 12943 13061
imp 13062 89
all 13063
imp 13064 89
subst 2886 1 127 1758 2890
* 1147 809
s 13067
* 13068 1
= 13069 5
imp 13070 89
all 13071
imp 13072 89
* 12973 10663
= 1 13006
* 10925 1
* 1 10925
= 13076 13077
spec 66 10663 1758
spec 13078 12973 13079
refl 12974
law 13081
subst 13075 12974 13074 13080 13082
* 6965 1
= 13084 12929
imp 13085 89
all 13086
imp 13087 89
= 13069 13060
imp 13089 89
all 13090
imp 13091 89
* 13060 5
= 13069 13093
imp 13094 89
all 13095
imp 13096 89
imp 13092 13097
* 877 842
s 13099
* 13100 1
= 13101 17
imp 13102 89
all 13103
imp 13104 89
= 13101 69
imp 13106 89
all 13107
imp 13108 89
imp 13105 13109
all 13110
spec 445 6913 1758
spec 13111 12973 13112
spec 13098 10663 13113
* 6913 17
= 13115 12973
spec 13086 17 1758
mp 13116 13117 1758
intro 13118
mp 13088 13114 13119
subst 13073 13074 12974 13083 13120
subst 13065 127 1 13066 13121
mp 13010 1758 13122
intro 13123
mp 13005 13058 13124
intro 13125
dne 13126
subst 12972 12974 12978 13004 13127
intro 13128
gen 13129
mp 12964 12967 13130
intro 13131
mp 12954 1758 13132
intro 13133
gen 13134
mp 12851 1758 13135
intro 13136
dne 13137
mp 12938 1758 13138
intro 13139
gen 13140
mp 12854 12923 13141
intro 13142
dne 13143
mp 12847 1758 13144
intro 13145
gen 13146
mp 12770 12832 13147
intro 13148
dne 13149
intro 13150
intro 13151
gen 13152
mp 12785 12828 13153
mp 12773 12777 13154
intro 13155
intro 13156
gen 13157
gen 13158
mp 578 12766 13159
intro 13160
s 148
* 17 13162
+ 13163 5
* 112 13164
s 13165
= 13166 1
* 17 17
* 5 13168
* 1 13169
* 1 17
+ 13171 11861
+ 13170 13172
+ 51 13173
s 490
* 13175 13162
= 1 13176
= 13176 1
+ 51 11861
+ 51 13171
* 13179 13180
+ 51 11839
+ 51 11837
* 13182 13183
= 13184 1
+ 13170 11861
+ 13180 13186
* 5 11842
+ 13188 11839
+ 13183 13189
= 13190 1
+ 13171 13186
+ 51 13192
+ 11837 13189
+ 51 13194
= 13195 227
+ 13188 1
+ 11837 13197
+ 11837 1
+ 13188 13199
= 13198 13200
+ 11862 8
+ 11862 1
+ 5 13203
= 13202 13204
all 13205
spec 34 13171 1758
spec 13206 13170 13207
spec 13201 11861 13208
refl 13193
law 13210
subst 13196 13192 13173 13209 13211
+ 13183 1
+ 51 13199
= 13213 13214
+ 11376 1
= 13216 12671
all 13217
spec 23 51 1758
spec 13218 13171 13219
spec 13215 13186 13220
subst 13191 13193 13174 13212 13221
* 51 13180
* 11861 13180
+ 13223 13224
* 51 13183
* 11839 13183
+ 13226 13227
= 13228 1
+ 13180 13224
+ 13183 13227
= 13231 13213
= 13227 1
+ 11861 13170
+ 11839 1
+ 1 11839
= 13235 13236
spec 15 11861 1758
spec 13237 13170 13238
* 11861 13171
+ 12152 13240
* 11839 51
* 11839 11837
+ 13242 13243
= 13244 1
+ 11861 13240
+ 11839 13243
= 13247 13235
= 13243 1
* 1 13168
* 5 13250
* 5 11841
* 17 13252
= 13253 1
* 64 13168
spec 12161 13168 12162
* 59 13168
* 69 11841
* 1 11841
= 13258 13259
= 70 13171
spec 66 5 1758
spec 13261 1 13262
refl 13257
law 13264
subst 13260 59 64 13263 13265
= 1 13258
* 148 1
* 112 59
= 13268 13269
all 13270
spec 86 5 1758
spec 13271 1 13272
spec 84 13168 13273
subst 13267 13257 13251 13274 13265
subst 13254 13257 13255 13266 13275
subst 13254 13255 13170 13256 13276
* 17 13171
* 5 13278
* 112 11837
* 17 13280
= 13281 70
= 13280 1
* 13171 17
* 11837 1
* 5 434
= 13285 13286
spec 85 17 11705
spec 13287 17 13288
* 70 17
* 148 112
= 13291 12328
= 434 12328
spec 66 17 1758
spec 13293 1 13294
refl 13290
law 13296
subst 13292 70 13171 13295 13297
= 1 13291
spec 12091 1 12092
spec 13270 17 13300
subst 13299 13290 13278 13301 13297
subst 13283 13290 13284 13298 13302
subst 13283 13284 13250 13289 13303
refl 13279
law 13305
subst 13282 13278 13250 13304 13306
* 17 434
= 12179 13308
spec 13271 17 13272
spec 13309 13171 13310
subst 13249 13279 13251 13307 13311
subst 13249 13251 13170 13277 13312
refl 13246
law 13314
subst 13248 13240 13170 13313 13315
+ 1 13243
= 13244 13317
spec 53 11861 1758
refl 13241
law 13320
subst 13318 12152 11861 13319 13321
subst 13245 13246 13234 13316 13322
* 11839 227
+ 13242 12179
= 13324 13325
* 11864 8
* 11864 5
+ 13328 12085
= 13327 13329
all 13330
spec 74 11861 1758
spec 13331 51 13332
spec 13326 13171 13333
subst 13233 13241 13234 13323 13334
subst 13233 13234 13186 13239 13335
refl 13230
law 13337
subst 13232 13224 13186 13336 13338
+ 1 13227
= 13228 13340
= 13226 1
* 51 51
* 51 13171
+ 13343 13344
* 51 11837
+ 13343 13346
= 13347 1
+ 51 13344
+ 51 13346
= 13350 227
spec 56 13171 1758
refl 13349
law 13353
subst 13351 13344 13171 13352 13354
+ 1 13346
= 13347 13356
spec 56 51 1758
refl 13345
law 13359
subst 13357 13343 51 13358 13360
subst 13348 13349 13180 13355 13361
* 51 227
+ 13343 55
= 13363 13364
spec 12640 51 12641
spec 13365 13171 13366
subst 13342 13345 13180 13362 13367
refl 13225
law 13369
subst 13341 13223 13180 13368 13370
subst 13229 13230 13187 13339 13371
* 13182 1
+ 55 12179
= 13373 13374
spec 11380 11861 11381
spec 13375 13180 13376
subst 13185 13225 13187 13372 13377
subst 13185 13187 13174 13222 13378
* 13179 539
* 13182 13162
= 13381 13373
= 13162 1
+ 13171 51
+ 1 11837
= 13199 13385
spec 15 13171 1758
spec 13386 51 13387
s 13171
+ 11837 51
= 1 13390
= 13390 1
+ 13171 0
s 13393
+ 11837 0
s 13395
= 13396 193
add0 13171
law 13398
refl 13394
law 13400
subst 13397 13393 13171 13399 13401
addS 13171 0
law 13403
subst 13392 13394 13389 13402 13404
refl 13384
law 13406
subst 13391 13384 13389 13405 13407
= 13162 193
refl 539
law 13410
subst 13409 70 13171 13295 13411
subst 13383 13389 13384 13408 13412
subst 13383 13384 13180 13388 13413
refl 13380
law 13415
subst 13382 539 13180 13414 13416
* 1 13162
= 13176 13418
= 13175 1
+ 11861 51
spec 13237 51 13238
s 11861
+ 11839 51
= 1 13424
= 13424 1
+ 11861 0
s 13427
+ 11839 0
s 13429
= 13430 193
add0 11861
law 13432
refl 13428
law 13434
subst 13431 13427 11861 13433 13435
addS 11861 0
law 13437
subst 13426 13428 13423 13436 13438
refl 13421
law 13440
subst 13425 13421 13423 13439 13441
= 13175 193
spec 13293 5 13294
refl 544
law 13445
subst 13443 69 11861 13444 13446
subst 13420 13423 13421 13442 13447
subst 13420 13421 13179 13422 13448
refl 545
law 13450
subst 13419 544 13179 13449 13451
subst 13178 13380 13181 13417 13452
subst 13178 13181 13174 13379 13453
subst 13177 545 13174 13454 13451
+ 13173 51
+ 11837 11839
+ 13188 13457
+ 13458 51
= 13459 1
+ 51 13172
+ 13170 13461
+ 13188 227
+ 51 13197
= 13463 13464
* 17 11867
+ 13466 8
+ 13466 1
+ 5 13468
= 13467 13469
all 13470
spec 34 13170 1758
spec 13471 51 13472
spec 13465 13172 13473
+ 13172 51
+ 13170 13475
+ 13457 51
+ 13188 13477
= 13478 13197
= 13477 1
+ 13171 13179
+ 11837 227
= 13482 13214
spec 13206 51 13207
spec 13483 11861 13484
+ 13171 13421
+ 11837 13424
= 13487 13199
refl 13486
law 13489
subst 13488 13421 13179 13422 13490
+ 13457 1
+ 11837 13235
= 13492 13493
+ 11862 5
+ 13495 1
= 13496 13202
all 13497
spec 23 13171 1758
spec 13498 11861 13499
spec 13494 51 13500
subst 13480 13486 13481 13491 13501
subst 13480 13481 13461 13485 13502
refl 13476
law 13504
subst 13479 13475 13461 13503 13505
+ 13458 1
+ 13188 13492
= 13507 13508
+ 13466 5
+ 13510 1
= 13511 13467
all 13512
spec 23 13170 1758
spec 13513 13172 13514
spec 13509 51 13515
subst 13460 13476 13462 13506 13516
subst 13460 13462 13174 13474 13517
s 13173
= 1 13459
+ 13173 0
s 13521
+ 13458 0
s 13523
= 13524 193
add0 13173
law 13526
refl 13522
law 13528
subst 13525 13521 13173 13527 13529
addS 13173 0
law 13531
subst 13460 13522 13519 13530 13532
refl 13456
law 13534
subst 13520 13456 13519 13533 13535
= 13166 193
= 13165 1
* 1 11861
+ 13539 5
+ 1 13540
* 17 13541
* 5 11839
+ 13543 17
+ 5 13544
* 112 13545
= 13546 1
* 17 13540
+ 70 13548
* 112 13544
+ 148 13550
= 13551 1
+ 13171 13548
+ 11837 13550
= 13554 13199
= 13550 1
* 17 13539
+ 13557 69
* 112 13543
+ 13559 490
= 13560 1
+ 13170 69
+ 13188 490
= 13563 13197
refl 13562
law 13565
subst 13564 69 11861 13444 13566
+ 1 490
= 13560 13568
= 13559 1
* 17 11861
* 1 13571
* 5 12528
= 13573 59
= 12528 1
* 11861 17
spec 13309 17 13310
* 69 17
= 12534 12328
refl 13578
law 13580
subst 13579 69 11861 13444 13581
= 1 12534
* 490 1
* 112 70
= 13584 13585
spec 12091 5 12092
spec 13586 17 13587
subst 13583 13578 13571 13588 13581
subst 13575 13578 13576 13582 13589
subst 13575 13576 13169 13577 13590
refl 13572
law 13592
subst 13574 13571 13169 13591 13593
* 13171 11861
spec 13287 11861 13288
* 70 11861
* 148 11839
= 13598 11840
refl 13597
law 13600
subst 13599 70 13171 13295 13601
= 1 13598
spec 13270 11861 13300
subst 13603 13597 13557 13604 13601
subst 13570 13597 13595 13602 13605
subst 13570 13595 13572 13596 13606
subst 13570 13572 13170 13594 13607
refl 13558
law 13609
subst 13569 13557 13170 13608 13610
subst 13561 13562 13186 13567 13611
+ 13543 1
* 112 13613
+ 13559 434
= 13614 13615
spec 12058 13539 12059
spec 13616 5 13617
subst 13556 13558 13186 13612 13618
refl 13553
law 13620
subst 13555 13548 13186 13619 13621
+ 1 13550
= 13551 13623
refl 13549
law 13625
subst 13624 70 13171 13295 13626
subst 13552 13553 13192 13622 13627
spec 12058 1 12059
spec 11226 13540 13629
subst 13547 13549 13192 13628 13630
subst 13547 13192 13173 13209 13631
= 13165 434
= 13164 1
+ 13540 1
+ 13544 5
= 13636 1
+ 13539 13
+ 13543 8
+ 5 13613
= 13639 13640
* 17 11864
+ 13642 8
+ 13642 1
+ 5 13644
= 13643 13645
all 13646
spec 34 13539 1758
spec 13647 1 13648
spec 13641 5 13649
+ 13539 8
+ 13543 18
= 13652 13613
refl 13651
law 13654
subst 13653 8 13 11417 13655
+ 13544 1
+ 13543 25
= 13657 13658
+ 13642 5
+ 13660 1
= 13661 13643
all 13662
spec 23 13539 1758
spec 13663 5 13664
spec 13659 1 13665
subst 13637 13651 13638 13656 13666
subst 13637 13638 13541 13650 13667
= 13164 13
= 13163 1
* 5 13180
* 17 13183
= 13672 1
+ 5 13539
spec 10579 13539 10580
* 5 13171
+ 11210 13676
* 17 11837
+ 11213 13678
= 13679 1
+ 5 13676
+ 17 13678
= 13682 25
= 13678 1
* 64 17
spec 12161 17 12162
* 59 17
* 69 112
= 13688 12328
refl 13687
law 13690
subst 13689 59 64 13263 13691
= 1 13688
spec 84 17 13273
subst 13693 13687 13676 13694 13691
subst 13684 13687 13685 13692 13695
subst 13684 13685 13539 13686 13696
refl 13681
law 13698
subst 13683 13676 13539 13697 13699
+ 1 13678
= 13679 13701
refl 13677
law 13703
subst 13702 11210 5 11236 13704
subst 13680 13681 13674 13700 13705
spec 11243 13171 11244
subst 13673 13677 13674 13706 13707
subst 13673 13674 13540 13675 13708
= 13163 70
refl 540
law 13711
subst 13710 539 13180 13414 13712
subst 13670 13671 13540 13709 13713
refl 541
law 13715
subst 13669 540 13540 13714 13716
subst 13634 13635 13541 13668 13717
refl 542
law 13719
subst 13633 541 13541 13718 13720
subst 13538 13542 13173 13632 13721
refl 543
law 13723
subst 13537 542 13173 13722 13724
subst 13167 13519 13456 13536 13725
subst 13167 13456 13174 13518 13726
subst 13167 13174 545 13455 13727
gen 13728
gen 13729
gen 13730
mp 549 13161 13731
intro 13732
* 5554 5
* 6913 1
s 13735
= 13734 13736
imp 13737 89
all 13738
imp 13739 89
imp 13740 89
all 13741
imp 13742 89
= 58 273
imp 13744 89
all 13745
spec 9319 193 1758
spec 340 1 1758
mp 340 13747 13748
= 113 127
imp 13750 89
all 13751
imp 13752 89
imp 754 186
imp 9159 13754
spec 12814 17 12815
spec 13755 112 13756
+ 193 5
= 13758 17
spec 558 5 1758
+ 6 17
= 13761 1
+ 51 13
+ 168 5
= 1 13764
= 13764 1
+ 4012 5
= 13767 1
+ 51 18
= 13769 227
refl 12671
law 13771
subst 13770 8 13 11417 13772
+ 4012 1
+ 51 25
= 13774 13775
spec 13218 5 13219
spec 13776 1 13777
subst 13768 12671 13763 13773 13778
= 13764 13
spec 10579 51 10580
= 1 1963
= 1963 1
= 4040 193
add0 5
law 13785
refl 2000
law 13787
subst 13784 1999 5 13786 13788
addS 5 0
law 13790
subst 13783 2000 6 13789 13791
refl 1602
law 13793
subst 13782 1602 6 13792 13794
subst 1946 1602 11376 13781 13795
refl 7
law 13797
subst 13780 6 11376 13796 13798
subst 13766 13216 13763 13779 13799
subst 13765 7 13763 13800 13798
+ 227 5
spec 13218 1 13219
spec 13217 5 13803
= 13761 42
refl 13758
law 13806
subst 13805 193 227 2013 13807
subst 13762 13802 13763 13804 13808
subst 13762 13763 7 13801 13809
subst 13762 7 17 1758 13810
mp 13759 13760 13811
intro 13812
mp 560 13757 13813
mp 13753 13814 1758
mp 2213 13749 13815
* 5637 5
s 13084
= 13817 13818
imp 13819 89
all 13820
imp 13821 89
imp 13822 89
all 13823
imp 13824 89
* 5554 1
* 5553 5553
* 5553 13827
s 13828
= 13826 13829
imp 13830 89
all 13831
= 227 5553
imp 13833 89
all 13834
imp 13835 89
spec 488 517 1758
= 227 687
imp 13838 89
all 13839
imp 13840 89
imp 425 13841
imp 10742 13842
spec 432 168 1758
spec 13843 273 13844
mp 2251 13845 10773
mp 9366 13846 1758
mp 13836 13837 13847
* 5691 5
s 13069
= 13849 13850
imp 13851 89
all 13852
imp 13853 89
imp 13854 89
all 13855
imp 13856 89
* 680 17
* 680 5636
* 13858 13859
+ 13860 5
* 5637 13861
= 13862 13818
imp 13863 89
all 13864
imp 13865 89
* 260 5553
* 2701 13867
+ 13868 1
spec 13855 13869 1758
* 5554 13869
* 6913 13868
s 13872
= 13871 13873
spec 13864 13868 1758
= 13862 1
* 5554 13868
+ 13877 13826
* 5637 13860
+ 13879 13817
= 13880 1
+ 13877 13829
* 5636 5636
* 5636 13883
s 13884
+ 13879 13885
= 13886 1
* 635 13868
s 13888
+ 13877 13889
* 7509 13860
s 13891
+ 13879 13892
= 13893 1
+ 5554 635
* 13895 13868
s 13896
+ 5637 7509
* 13898 13860
s 13899
* 1 13860
s 13901
= 13900 13902
= 1 6965
= 6965 1
+ 260 168
* 13906 634
s 13907
+ 680 260
* 13909 641
s 13910
= 13911 1
+ 5553 635
s 13913
= 1 13898
+ 5637 1
+ 5636 1
s 13917
= 13916 13918
spec 11 5553 1758
spec 13919 635 13920
refl 13895
law 13922
subst 13915 13895 13914 13921 13923
= 13911 193
* 13909 1
+ 690 369
= 13926 13927
+ 682 5
* 13929 1
+ 10047 59
= 13930 13931
all 13932
spec 80 260 1758
spec 13933 168 13934
spec 13928 634 13935
refl 13908
law 13937
subst 13925 13907 13913 13936 13938
subst 13912 13914 13895 13924 13939
* 1 641
s 13941
= 6965 13942
+ 260 17
s 13944
= 1 13909
addS 260 17
law 13947
refl 13906
law 13949
subst 13946 13906 13945 13948 13950
+ 680 112
= 1 13952
refl 13944
law 13954
subst 13953 13944 127 1758 13955
subst 2761 127 13944 13956 2763
subst 11388 13945 13906 13951 13957
refl 6913
law 13959
subst 13943 680 13906 13958 13960
subst 13905 13908 13895 13940 13961
subst 13904 6913 13895 13962 13960
refl 13897
law 13964
subst 13903 13895 6913 13963 13965
+ 13877 13888
s 13967
+ 13879 13891
s 13969
= 13970 193
= 1 13899
* 13898 1
* 5637 1
* 7509 1
+ 13974 13975
= 13973 13976
+ 5691 5
* 13978 1
* 5691 1
+ 13980 59
= 13979 13981
all 13982
spec 80 5554 1758
spec 13983 635 13984
spec 13977 13868 13985
refl 13896
law 13987
subst 13972 13896 13967 13986 13988
refl 13968
law 13990
subst 13971 13967 13896 13989 13991
addS 13877 13888
law 13993
subst 13894 13968 13897 13992 13994
subst 13894 13897 13873 13966 13995
+ 13879 193
= 13886 13997
= 1 13891
= 13891 1
* 168 2701
* 634 13867
* 14001 14002
* 641 13859
* 1 14004
= 14005 13884
* 260 13858
= 1 14007
= 14007 1
* 168 5
* 260 14010
* 260 17
* 680 14012
= 14013 690
refl 14011
law 14015
subst 14014 14010 634 1758 14016
+ 13543 11837
+ 11861 14018
+ 5 14019
= 1 14013
= 14013 1
+ 5 11861
* 2344 14023
* 3952 11844
= 14025 1
+ 14023 14018
+ 11844 1
+ 17 13235
= 14028 14029
spec 11117 11861 11118
spec 14030 14018 14031
* 51 14023
* 112 14023
+ 14033 14034
* 51 11844
* 127 11844
+ 14036 14037
= 14038 1
+ 14023 14034
+ 11844 14037
= 14041 14028
= 14037 1
+ 11837 13543
+ 1 11862
= 13203 14045
spec 15 11837 1758
spec 14046 13543 14047
* 112 11861
+ 148 14049
* 127 11839
+ 146 14051
= 14052 1
+ 11837 14049
+ 11862 14051
= 14055 13203
= 14051 1
* 5 490
* 17 11832
= 14059 70
refl 14058
law 14061
subst 14060 490 11839 12233 14062
* 11837 17
* 11862 1
* 17 11708
= 14065 14066
spec 13271 112 13272
spec 14067 17 14068
* 148 17
* 146 112
= 14071 12328
refl 14070
law 14073
subst 14072 148 11837 12569 14074
= 1 14071
* 146 1
* 127 70
= 14077 14078
spec 12544 5 12545
spec 14079 17 14080
subst 14076 14070 14049 14081 14074
subst 14057 14070 14064 14075 14082
subst 14057 14064 14058 14069 14083
subst 14057 14058 13543 14063 14084
refl 14054
law 14086
subst 14056 14049 13543 14085 14087
+ 1 14051
= 14052 14089
refl 14050
law 14091
subst 14090 148 11837 12569 14092
subst 14053 14054 14044 14088 14093
* 127 25
+ 146 11708
= 14095 14096
* 273 8
+ 11710 11373
= 14098 14099
all 14100
spec 74 112 1758
spec 14101 5 14102
spec 14097 11861 14103
subst 14043 14050 14044 14094 14104
subst 14043 14044 14018 14048 14105
refl 14040
law 14107
subst 14042 14034 14018 14106 14108
+ 1 14037
= 14038 14110
= 14036 1
* 51 11861
+ 228 14113
+ 6465 12615
= 14115 1
+ 5 14113
+ 17 12615
= 14118 25
spec 56 11861 1758
refl 14117
law 14121
subst 14119 14113 11861 14120 14122
+ 1 12615
= 14115 14124
refl 14114
law 14126
subst 14125 228 5 12629 14127
subst 14116 14117 14023 14123 14128
spec 12636 11861 12642
subst 14112 14114 14023 14129 14130
refl 14035
law 14132
subst 14111 14033 14023 14131 14133
subst 14039 14040 14027 14109 14134
spec 12737 14023 12738
subst 14026 14035 14027 14135 14136
subst 14026 14027 14020 14032 14137
* 2344 14010
* 3952 14012
= 14140 12735
= 14012 1
* 4012 5
* 2344 17
= 14144 1
+ 228 69
+ 6465 490
= 14147 1
+ 5 69
+ 17 490
= 14150 25
refl 14149
law 14152
subst 14151 69 11861 13444 14153
= 14147 13568
refl 14146
law 14156
subst 14155 228 5 12629 14157
subst 14148 14149 14023 14154 14158
= 12716 12719
spec 11380 17 11381
spec 14160 5 14161
subst 14145 14146 14023 14159 14162
= 14012 13171
refl 14010
law 14165
subst 14164 168 4012 4051 14166
subst 14142 14143 14023 14163 14167
refl 14139
law 14169
subst 14141 14010 14023 14168 14170
* 1 14012
= 14013 14172
subst 14173 260 2344 2379 14016
subst 14022 14139 14024 14171 14174
subst 14022 14024 14020 14138 14175
subst 14021 14011 14020 14176 14016
+ 5 11837
* 4012 14178
+ 17 11862
* 2344 14180
= 14181 1
+ 11861 13543
+ 14178 14183
+ 11839 13642
+ 14180 14185
= 14186 1
+ 11837 14183
+ 5 14188
+ 11862 14185
+ 17 14190
= 14191 25
= 14190 1
+ 11861 14044
+ 11862 13642
+ 11839 14195
= 14196 13235
refl 14194
law 14198
subst 14197 14044 14018 14048 14199
+ 11862 13235
+ 11839 13203
= 14201 14202
+ 11971 8
+ 11971 1
+ 5 14205
= 14204 14206
all 14207
spec 34 11837 1758
spec 14208 11861 14209
spec 14203 13543 14210
subst 14193 14194 14019 14200 14211
refl 14189
law 14213
subst 14192 14188 14019 14212 14214
+ 14180 1
+ 17 13203
= 14216 14217
spec 11117 11837 11118
spec 14218 14183 14219
subst 14187 14189 14020 14215 14220
* 51 14178
* 17 14178
+ 14222 14223
* 51 14180
* 112 14180
+ 14225 14226
= 14227 1
+ 14178 14223
+ 14180 14226
= 14230 14216
= 14226 1
+ 69 13678
* 112 11862
+ 490 14234
= 14235 1
+ 11861 13678
+ 11839 14234
= 14238 13235
= 14234 1
* 11861 112
spec 13309 112 13310
* 490 127
= 14243 11700
refl 13688
law 14245
subst 14244 69 11861 13444 14246
= 1 14243
spec 13586 112 13587
subst 14248 13688 13678 14249 14246
subst 14240 13688 14241 14247 14250
subst 14240 14241 13543 14242 14251
refl 14237
law 14253
subst 14239 13678 13543 14252 14254
+ 1 14234
= 14235 14256
refl 14233
law 14258
subst 14257 69 11861 13444 14259
subst 14236 14237 14183 14255 14260
* 112 25
+ 490 434
= 14262 14263
spec 12058 5 12059
spec 14264 11837 14265
subst 14232 14233 14183 14261 14266
refl 14229
law 14268
subst 14231 14223 14183 14267 14269
+ 1 14226
= 14227 14271
= 14225 1
+ 228 13346
* 51 11862
+ 6465 14275
= 14276 1
+ 5 13346
+ 17 14275
= 14279 25
spec 56 11837 1758
refl 14278
law 14282
subst 14280 13346 11837 14281 14283
+ 1 14275
= 14276 14285
refl 14274
law 14287
subst 14286 228 5 12629 14288
subst 14277 14278 14178 14284 14289
spec 12636 11837 12642
subst 14273 14274 14178 14290 14291
refl 14224
law 14293
subst 14272 14222 14178 14292 14294
subst 14228 14229 14184 14270 14295
spec 14160 14178 14161
subst 14182 14224 14184 14296 14297
subst 14182 14184 14020 14221 14298
* 4012 2701
* 2344 13858
= 14301 12716
= 13858 1
* 2344 5
* 3952 17
= 14305 1
+ 228 148
+ 6465 146
= 14308 1
+ 5 148
+ 17 146
= 14311 25
refl 14310
law 14313
subst 14312 148 11837 12569 14314
+ 1 146
= 14308 14316
refl 14307
law 14318
subst 14317 228 5 12629 14319
subst 14309 14310 14178 14315 14320
spec 12737 5 12738
subst 14306 14307 14178 14321 14322
= 13858 13171
refl 2701
law 14325
subst 14324 260 2344 2379 14326
subst 14303 14304 14178 14323 14327
refl 14300
law 14329
subst 14302 2701 14178 14328 14330
* 1 13858
= 14007 14332
refl 14001
law 14334
subst 14333 168 4012 4051 14335
subst 14009 14300 14179 14331 14336
subst 14009 14179 14020 14299 14337
subst 14009 14020 14011 14177 14338
subst 14009 14011 5553 14017 14339
subst 14008 14001 5553 14340 14335
* 5636 1
= 14342 13884
= 1 14004
= 14004 1
* 634 260
* 14346 5553
* 641 680
* 14348 5636
* 1 5636
= 14349 14350
* 641 1
= 14352 13941
spec 66 634 1758
spec 14353 260 14354
refl 14347
law 14356
subst 14351 14346 5553 14355 14357
= 1 14349
* 14348 1
* 641 690
= 14360 14361
* 809 5
* 14363 1
* 809 59
= 14364 14365
all 14366
spec 86 634 1758
spec 14367 260 14368
spec 14362 5553 14369
subst 14359 14347 14002 14370 14357
subst 14345 14347 13827 14358 14371
refl 14002
law 14373
subst 14344 14002 13827 14372 14374
refl 13828
law 14376
subst 14343 13827 14002 14375 14377
subst 14006 5553 14001 14341 14378
* 13858 1
* 7509 14380
* 14007 14352
= 14381 14382
* 7528 59
* 809 1
* 687 14385
= 14384 14386
all 14387
* 5332 59
* 925 70
= 14389 14390
all 14391
all 14392
spec 496 168 1758
spec 14393 634 14394
spec 14388 2701 14395
spec 14383 13867 14396
subst 14000 14003 13828 14379 14397
refl 13888
law 14399
subst 13999 13888 13828 14398 14400
refl 13882
law 14402
subst 13998 13828 13888 14401 14403
subst 13887 13890 13873 13996 14404
+ 13879 1
= 13880 14406
refl 13878
law 14408
subst 14407 13826 13829 1758 14409
subst 13881 13882 13873 14405 14410
+ 13860 1
* 5637 14412
+ 13879 13974
= 14413 14414
* 5691 8
+ 13849 13980
= 14416 14417
all 14418
spec 74 5554 1758
spec 14419 13868 14420
spec 14415 1 14421
subst 13876 13878 13873 14411 14422
mp 13874 13875 14423
intro 14424
mp 13866 13870 14425
intro 14426
mp 13857 1758 14427
intro 14428
gen 14429
mp 13832 13848 14430
intro 14431
dne 14432
mp 13825 1758 14433
intro 14434
gen 14435
mp 13746 13816 14436
intro 14437
dne 14438
mp 13743 1758 14439
intro 14440
gen 14441
mp 218 1758 14442
intro 14443
dne 14444
intro 14445
intro 14446
intro 14447
intro 14448
gen 14449
gen 14450
gen 14451
gen 14452
mp 538 13733 14453
intro 14454
* 11832 69
= 14456 1
* 112 83
* 112 69
* 127 14459
= 14460 1
* 112 12160
* 146 148
= 1 14463
spec 14079 70 14080
refl 492
law 14466
subst 14464 492 14462 14465 14467
= 14460 11708
= 14459 1
* 17 148
= 1 14471
= 14471 1
= 14471 70
refl 12160
law 14475
subst 14474 70 13171 13295 14476
subst 14473 13676 13539 13697 14477
subst 14472 12160 13539 14478 14476
* 17 64
= 14049 1
* 1 69
= 14058 59
refl 14482
law 14484
subst 14483 69 11861 13444 14485
* 13171 5
spec 13287 5 13288
* 70 5
= 14070 13171
refl 14489
law 14491
subst 14490 70 13171 13295 14492
= 1 14070
spec 13270 5 13300
subst 14494 14489 14480 14495 14492
subst 14481 14489 14487 14493 14496
subst 14481 14487 14482 14488 14497
subst 14481 14482 13539 14486 14498
= 14459 434
refl 83
law 14501
subst 14500 59 64 13263 14502
subst 14470 14480 13539 14499 14503
subst 14470 13539 12160 14479 14504
refl 14458
law 14506
subst 14469 83 12160 14505 14507
subst 14461 14462 492 14468 14508
spec 12543 59 12546
subst 14457 14458 492 14509 14510
gen 14511
gen 14512
gen 14513
gen 14514
mp 497 14455 14515
intro 14516
spec 479 1 1758
mp 425 14518 1758
* 168 1
* 17 13168
s 14521
= 14520 14522
imp 14523 89
all 14524
imp 14525 89
s 59
* 6 14527
= 14528 483
spec 14524 14527 1758
s 64
* 193 14531
* 1 1
* 1 14533
s 14534
= 14532 14535
subst 4100 5 193 1758 4132
* 6 5
s 14538
* 2760 14539
= 14540 1
+ 14533 14534
+ 14533 14542
+ 14533 14543
+ 1 14544
+ 1 14545
+ 1 14546
+ 51 14547
+ 51 14548
* 193 193
* 193 14550
s 14551
* 6 6
* 6 14553
s 14554
= 1 14555
= 14555 1
+ 14548 51
+ 481 482
+ 481 14559
+ 481 14560
+ 5 14561
+ 5 14562
+ 5 14563
+ 51 14564
+ 14565 51
= 14566 1
+ 14547 51
+ 51 14568
+ 14564 51
+ 51 14570
= 14571 227
= 14570 1
+ 51 14546
+ 1 14574
spec 12672 14546 12674
+ 14546 51
+ 1 14577
+ 14563 51
+ 5 14579
= 14580 8
= 14579 1
+ 51 14545
+ 1 14583
spec 12672 14545 12674
+ 14545 51
+ 1 14586
+ 14562 51
+ 5 14588
= 14589 8
= 14588 1
+ 51 14544
+ 1 14592
spec 12672 14544 12674
+ 14544 51
+ 1 14595
+ 14561 51
+ 5 14597
= 14598 8
= 14597 1
+ 51 14543
+ 14533 14601
+ 481 227
+ 481 1
+ 51 14604
= 14603 14605
+ 13168 8
+ 13168 1
+ 5 14608
= 14607 14609
all 14610
spec 34 14533 1758
spec 14611 51 14612
spec 14606 14543 14613
+ 14543 51
+ 14533 14615
+ 14560 51
+ 481 14617
= 14618 14604
= 14617 1
+ 51 14542
+ 14533 14621
spec 14606 14542 14613
+ 14542 51
+ 14533 14624
+ 14559 51
+ 481 14626
= 14627 14604
= 14626 1
+ 51 14534
+ 14533 14630
spec 14606 14534 14613
+ 14534 51
+ 14533 14633
+ 482 51
+ 481 14635
= 14636 14604
+ 482 1
+ 1 482
= 14638 14639
spec 15 14534 1758
spec 14640 51 14641
refl 14634
law 14643
subst 14637 14633 14630 14642 14644
+ 14559 1
+ 481 14638
= 14646 14647
+ 13168 5
+ 14649 1
= 14650 14607
all 14651
spec 23 14533 1758
spec 14652 14534 14653
spec 14648 51 14654
subst 14629 14634 14631 14645 14655
subst 14629 14631 14621 14632 14656
refl 14625
law 14658
subst 14628 14624 14621 14657 14659
+ 14560 1
+ 481 14646
= 14661 14662
spec 14652 14542 14653
spec 14663 51 14664
subst 14620 14625 14622 14660 14665
subst 14620 14622 14601 14623 14666
refl 14616
law 14668
subst 14619 14615 14601 14667 14669
+ 14561 1
+ 481 14661
= 14671 14672
spec 14652 14543 14653
spec 14673 51 14674
subst 14600 14616 14602 14670 14675
subst 14600 14602 14592 14614 14676
refl 14596
law 14678
subst 14599 14595 14592 14677 14679
+ 14562 1
+ 5 14671
= 14681 14682
spec 22 14544 11160
spec 14683 51 14684
subst 14591 14596 14593 14680 14685
subst 14591 14593 14583 14594 14686
refl 14587
law 14688
subst 14590 14586 14583 14687 14689
+ 14563 1
+ 5 14681
= 14691 14692
spec 22 14545 11160
spec 14693 51 14694
subst 14582 14587 14584 14690 14695
subst 14582 14584 14574 14585 14696
refl 14578
law 14698
subst 14581 14577 14574 14697 14699
+ 14564 1
+ 5 14691
= 14701 14702
spec 22 14546 11160
spec 14703 51 14704
subst 14573 14578 14575 14700 14705
subst 14573 14575 14548 14576 14706
refl 14569
law 14708
subst 14572 14568 14548 14707 14709
+ 14565 1
+ 51 14701
= 14711 14712
spec 13218 14547 13219
spec 14713 51 14714
subst 14567 14569 14549 14710 14715
s 14548
= 1 14566
+ 14548 0
s 14719
+ 14565 0
s 14721
= 14722 193
add0 14548
law 14724
refl 14720
law 14726
subst 14723 14719 14548 14725 14727
addS 14548 0
law 14729
subst 14567 14720 14717 14728 14730
refl 14558
law 14732
subst 14718 14558 14717 14731 14733
= 14555 193
= 14554 1
+ 1 14533
+ 1 14737
+ 51 14738
* 227 14739
+ 5 481
+ 5 14741
+ 51 14742
* 11376 14743
= 14744 1
+ 1 14543
+ 14739 14746
+ 5 14560
+ 14743 14748
= 14749 1
+ 14738 14746
+ 51 14751
+ 14742 14748
+ 51 14753
= 14754 227
= 14753 1
+ 14737 14746
+ 1 14757
+ 14741 14748
+ 5 14759
= 14760 8
= 14759 1
+ 14533 14746
+ 1 14763
+ 481 14748
+ 5 14765
= 14766 8
+ 481 8
+ 5 14604
= 14768 14769
spec 14611 1 14612
spec 14770 14543 14771
refl 14764
law 14773
subst 14767 14763 14545 14772 14774
+ 14741 1
= 14776 14769
spec 22 14533 11160
spec 14777 14746 14778
subst 14762 14764 14546 14775 14779
refl 14758
law 14781
subst 14761 14757 14546 14780 14782
+ 14742 1
+ 5 14776
= 14784 14785
spec 22 14737 11160
spec 14786 14746 14787
subst 14756 14758 14547 14783 14788
refl 14752
law 14790
subst 14755 14751 14547 14789 14791
+ 14743 1
+ 51 14784
= 14793 14794
spec 13218 14738 13219
spec 14795 14746 14796
subst 14750 14752 14548 14792 14797
* 51 14739
* 1 14739
+ 14799 14800
* 51 14743
* 5 14743
+ 14802 14803
= 14804 1
+ 14739 14800
+ 14743 14803
= 14807 14793
= 14803 1
* 1 14738
+ 52 14810
* 5 14742
+ 11210 14812
= 14813 1
+ 1 14810
+ 5 14812
= 14816 8
= 14812 1
* 1 14737
+ 14533 14819
* 5 14741
+ 481 14821
= 14822 14604
* 5 8
+ 481 59
= 14824 14825
spec 73 1 11264
spec 14826 14533 14827
refl 14820
law 14829
subst 14823 14819 14542 14828 14830
spec 14826 14737 14827
subst 14818 14820 14543 14831 14832
refl 14815
law 14834
subst 14817 14810 14543 14833 14835
+ 1 14812
= 14813 14837
refl 14811
law 14839
subst 14838 52 1 11272 14840
subst 14814 14815 14746 14836 14841
spec 11279 14738 11280
subst 14809 14811 14746 14842 14843
refl 14806
law 14845
subst 14808 14800 14746 14844 14846
+ 1 14803
= 14804 14848
= 14802 1
* 51 14738
+ 13343 14851
* 51 14742
+ 13343 14853
= 14854 1
+ 51 14851
+ 51 14853
= 14857 227
= 14853 1
* 51 14737
+ 55 14860
* 51 14741
+ 228 14862
= 14863 1
+ 1 14860
+ 5 14862
= 14866 8
= 14862 1
* 51 14533
+ 55 14869
* 51 481
+ 228 14871
= 14872 1
+ 1 14869
+ 5 14871
= 14875 8
spec 56 14533 1758
refl 14874
law 14878
subst 14876 14869 14533 14877 14879
+ 1 14871
= 14872 14881
refl 14870
law 14883
subst 14882 55 1 11767 14884
subst 14873 14874 14737 14880 14885
spec 12640 1 12641
spec 12639 14533 14887
subst 14868 14870 14737 14886 14888
refl 14865
law 14890
subst 14867 14860 14737 14889 14891
+ 1 14862
= 14863 14893
refl 14861
law 14895
subst 14894 55 1 11767 14896
subst 14864 14865 14738 14892 14897
spec 12639 14737 14887
subst 14859 14861 14738 14898 14899
refl 14856
law 14901
subst 14858 14851 14738 14900 14902
+ 1 14853
= 14854 14904
refl 14852
law 14906
subst 14905 13343 51 13358 14907
subst 14855 14856 14739 14903 14908
spec 13365 14738 13366
subst 14850 14852 14739 14909 14910
refl 14801
law 14912
subst 14849 14799 14739 14911 14913
subst 14805 14806 14747 14847 14914
spec 11380 1 11381
spec 11379 14739 14916
subst 14745 14801 14747 14915 14917
subst 14745 14747 14548 14798 14918
* 227 14550
* 11376 14553
= 14921 11377
= 14553 1
* 227 227
* 11376 11376
= 14925 1
+ 227 14737
spec 13217 14737 13803
* 1 227
+ 13363 14929
* 51 11376
* 5 11376
+ 14931 14932
= 14933 1
+ 227 14929
+ 11376 14932
= 14936 13216
= 14932 1
+ 52 14533
+ 11210 481
+ 1 481
= 14940 14941
refl 14939
law 14943
subst 14942 52 1 11272 14944
spec 11279 1 11280
subst 14938 14939 14737 14945 14946
refl 14935
law 14948
subst 14937 14929 14737 14947 14949
+ 1 14932
= 14933 14951
= 14931 1
+ 13343 228
= 14954 1
+ 51 55
+ 51 228
= 14957 227
refl 14956
law 14959
subst 14958 55 1 11767 14960
+ 1 228
= 14954 14962
refl 13364
law 14964
subst 14963 13343 51 13358 14965
subst 14955 14956 227 14961 14966
spec 13365 1 13366
subst 14953 13364 227 14967 14968
refl 14930
law 14970
subst 14952 13363 227 14969 14971
subst 14934 14935 14927 14950 14972
spec 11379 227 14916
subst 14926 14930 14927 14973 14974
subst 14926 14927 14739 14928 14975
* 227 193
* 11376 6
= 14978 11377
refl 14977
law 14980
subst 14979 193 227 2013 14981
* 1 6
= 14553 14983
refl 14550
law 14985
subst 14984 193 227 2013 14986
subst 14923 14977 14924 14982 14987
subst 14923 14924 14739 14976 14988
refl 14920
law 14990
subst 14922 14550 14739 14989 14991
* 1 14553
= 14554 14993
refl 14551
law 14995
subst 14994 193 227 2013 14996
subst 14736 14920 14740 14992 14997
subst 14736 14740 14548 14919 14998
refl 14552
law 15000
subst 14735 14551 14548 14999 15001
subst 14557 14717 14558 14734 15002
subst 14557 14558 14549 14716 15003
subst 14556 14552 14549 15004 15001
+ 51 227
+ 51 14737
* 15006 15007
+ 51 11376
+ 51 14741
* 15009 15010
= 15011 1
+ 1 14746
+ 51 15013
+ 15007 15014
+ 5 14748
+ 51 15016
+ 15010 15017
= 15018 1
+ 14737 15014
+ 51 15020
+ 14741 15017
+ 51 15022
= 15023 227
= 15022 1
+ 14533 15014
+ 1 15026
+ 481 15017
+ 5 15028
= 15029 8
= 15028 1
+ 14533 15013
+ 51 15032
+ 481 15016
+ 51 15034
= 15035 227
= 15034 1
spec 14770 14746 14771
subst 15037 14764 14546 14775 15038
refl 15033
law 15040
subst 15036 15032 14546 15039 15041
spec 14606 15013 14613
subst 15031 15033 14574 15042 15043
refl 15027
law 15045
subst 15030 15026 14574 15044 15046
spec 14777 15014 14778
subst 15025 15027 14575 15047 15048
subst 15025 14575 14548 14576 15049
refl 15021
law 15051
subst 15024 15020 14548 15050 15052
+ 15010 1
+ 51 14776
= 15054 15055
spec 13218 14737 13219
spec 15056 15014 15057
subst 15019 15021 14549 15053 15058
* 51 15007
* 227 15007
+ 15060 15061
* 51 15010
* 11376 15010
+ 15063 15064
= 15065 1
+ 15007 15061
+ 15010 15064
= 15068 15054
= 15064 1
+ 1 14542
+ 15007 15071
+ 5 14559
+ 15010 15073
= 15074 1
+ 14737 15071
+ 51 15076
+ 14741 15073
+ 51 15078
= 15079 227
= 15078 1
+ 14533 15071
+ 1 15082
+ 481 15073
+ 5 15084
= 15085 8
spec 14770 14542 14771
refl 15083
law 15088
subst 15086 15082 14746 15087 15089
spec 14777 15071 14778
subst 15081 15083 15013 15090 15091
refl 15077
law 15093
subst 15080 15076 15013 15092 15094
spec 15056 15071 15057
subst 15075 15077 15014 15095 15096
* 1 15007
+ 15060 15098
* 5 15010
+ 15063 15100
= 15101 1
+ 15007 15098
+ 15010 15100
= 15104 15054
= 15100 1
+ 52 14819
+ 11210 14821
= 15108 1
+ 1 14819
+ 5 14821
= 15111 8
refl 15110
law 15113
subst 15112 14819 14542 14828 15114
+ 1 14821
= 15108 15116
refl 15107
law 15118
subst 15117 52 1 11272 15119
subst 15109 15110 15071 15115 15120
spec 11279 14737 11280
subst 15106 15107 15071 15121 15122
refl 15103
law 15124
subst 15105 15098 15071 15123 15125
+ 1 15100
= 15101 15127
= 15063 1
+ 13343 14860
+ 13343 14862
= 15131 1
+ 51 14860
+ 51 14862
= 15134 227
refl 15133
law 15136
subst 15135 14860 14737 14889 15137
= 15131 14893
refl 15130
law 15140
subst 15139 13343 51 13358 15141
subst 15132 15133 15007 15138 15142
spec 13365 14737 13366
subst 15129 15130 15007 15143 15144
refl 15099
law 15146
subst 15128 15060 15007 15145 15147
subst 15102 15103 15072 15126 15148
spec 11379 15007 14916
subst 15070 15099 15072 15149 15150
subst 15070 15072 15014 15097 15151
refl 15067
law 15153
subst 15069 15061 15014 15152 15154
+ 1 15064
= 15065 15156
refl 15062
law 15158
subst 15157 15060 15007 15145 15159
subst 15066 15067 15015 15155 15160
* 15009 1
+ 55 11377
= 15162 15163
spec 11380 227 11381
spec 15164 15007 15165
subst 15012 15062 15015 15161 15166
subst 15012 15015 14549 15059 15167
* 193 1
s 15169
* 15006 15170
* 15009 14539
= 15172 15162
= 14539 1
+ 14737 51
+ 14741 51
= 15176 1
+ 51 14533
+ 1 15178
spec 12672 14533 12674
+ 14533 51
+ 1 15181
+ 481 51
+ 5 15183
= 15184 8
= 14604 14941
spec 15 14533 1758
spec 15186 51 15187
refl 15182
law 15189
subst 15185 15181 15178 15188 15190
spec 14777 51 14778
subst 15177 15182 15179 15191 15192
subst 15177 15179 15007 15180 15193
s 14737
= 1 15176
+ 14737 0
s 15197
+ 14741 0
s 15199
= 15200 193
add0 14737
law 15202
refl 15198
law 15204
subst 15201 15197 14737 15203 15205
addS 14737 0
law 15207
subst 15177 15198 15195 15206 15208
refl 15175
law 15210
subst 15196 15175 15195 15209 15211
= 14539 193
= 14538 1
* 227 1
* 11376 5
= 15216 1
+ 55 14533
+ 228 481
= 15219 14941
refl 15218
law 15221
subst 15220 55 1 11767 15222
spec 11379 1 14916
subst 15217 15218 14737 15223 15224
= 14538 64
refl 15169
law 15227
subst 15226 193 227 2013 15228
subst 15214 15215 14737 15225 15229
refl 15170
law 15231
subst 15213 15169 14737 15230 15232
subst 15174 15195 15175 15212 15233
subst 15174 15175 15007 15194 15234
refl 15171
law 15236
subst 15173 15170 15007 15235 15237
* 1 14539
= 14540 15239
s 193
= 2760 1
+ 227 51
+ 11376 51
= 15244 1
+ 51 1975
+ 51 1602
= 15247 227
refl 15246
law 15249
subst 15248 1975 227 1995 15250
spec 13217 51 13803
subst 15245 15246 15006 15251 15252
s 227
= 1 15244
+ 227 0
s 15256
+ 11376 0
s 15258
= 15259 193
add0 227
law 15261
refl 15257
law 15263
subst 15260 15256 227 15262 15264
addS 227 0
law 15266
subst 15245 15257 15254 15265 15267
refl 15243
law 15269
subst 15255 15243 15254 15268 15270
= 2760 193
refl 15241
law 15273
subst 15272 193 227 2013 15274
subst 15242 15254 15243 15271 15275
subst 15242 15243 15006 15253 15276
* 15241 15170
refl 15278
law 15279
subst 15240 15241 15006 15277 15280
subst 14541 15171 15008 15238 15281
subst 14541 15008 14549 15168 15282
subst 14541 14549 14552 15005 15283
subst 14536 193 5 14537 15284
mp 14529 14530 15285
intro 15286
mp 14526 1758 15287
intro 15288
gen 15289
mp 196 14519 15290
intro 15291
dne 15292
intro 15293
gen 15294
mp 489 14517 15295
intro 15296
spec 198 1 1758
= 0 1
imp 15299 89
imp 425 15300
spec 189 0 1758
spec 15301 1 15302
mp 425 15303 1758
subst 2886 1 0 1758 2890
mp 15299 15304 15305
intro 15306
mp 192 15298 15307
intro 15308
gen 15309
mp 480 15297 15310
intro 15311
imp 1810 464
imp 425 15313
all 15314
imp 15315 468
imp 15316 89
imp 15317 89
imp 425 15318
imp 15319 89
imp 15320 89
all 15321
imp 15322 89
imp 476 15323
all 15324
= 8 0
imp 15326 89
all 15327
imp 15328 89
imp 15329 464
imp 425 15330
all 15331
imp 15332 200
imp 15333 89
imp 15334 89
imp 425 15335
imp 15336 89
imp 15337 89
all 15338
imp 15339 89
ind 476
= 59 168
imp 15342 89
all 15343
imp 15344 89
imp 15329 15345
imp 425 15346
all 15347
imp 102 89
imp 15348 15349
imp 15350 89
imp 15351 89
imp 340 15352
imp 15353 89
spec 15338 193 1758
mp 340 1758 13748
= 227 0
imp 15357 89
all 15358
imp 15359 89
spec 181 0 1758
spec 2289 0 2900
mp 425 15362 1758
mp 15329 15363 1758
mp 15360 15361 15364
intro 15365
dne 15366
intro 15367
intro 15368
gen 15369
mp 15348 1758 15370
mp 102 15371 9839
intro 15372
mp 15351 15356 15373
intro 15374
mp 15354 15355 15375
intro 15376
mp 15340 15341 15377
imp 1829 464
imp 425 15379
all 15380
imp 15381 2209
imp 15382 89
imp 15383 89
imp 425 15384
imp 15385 89
imp 15386 89
all 15387
imp 15388 89
* 5 168
= 227 15390
imp 15391 89
all 15392
imp 15393 89
* 17 260
= 59 15395
imp 15396 89
all 15397
imp 15398 89
imp 1810 15399
imp 425 15400
all 15401
= 113 15390
imp 15403 89
all 15404
imp 15405 89
imp 15406 89
imp 15402 15407
imp 15408 89
imp 15409 89
imp 15394 15410
imp 15411 89
spec 15387 14983 1758
spec 432 1 1758
spec 431 6 15414
mp 425 15415 1758
mp 2247 15416 2256
mp 15394 1758 15417
= 1 168
imp 15419 89
= 70 112
imp 15421 89
all 15422
imp 15423 89
= 70 148
imp 15425 89
all 15426
imp 15427 89
imp 15424 15428
spec 445 1 1758
spec 444 5 15430
spec 15429 168 15431
imp 505 553
imp 425 15433
spec 15434 1 1758
mp 425 15435 1758
spec 447 17 13050
spec 209 168 13048
mp 1810 15438 1758
mp 15420 15439 1758
mp 368 15437 15440
mp 460 15436 15441
mp 464 15432 15442
mp 15399 1758 15443
intro 15444
= 64 15390
spec 15397 5 1758
= 13171 15395
subst 2886 1 168 1758 2890
* 1 260
= 369 15450
spec 66 168 1758
spec 15451 5 15452
subst 15448 168 1 15449 15453
mp 15446 15447 15454
intro 15455
mp 15399 1758 15456
intro 15457
mp 15420 15445 15458
intro 15459
dne 15460
intro 15461
intro 15462
gen 15463
mp 15402 1758 15464
= 8 15390
imp 15466 89
all 15467
imp 15468 89
spec 2096 1 2097
spec 2238 14983 15470
mp 121 15471 1758
spec 455 1 1758
spec 454 6 15473
mp 2247 15474 2256
mp 15469 15472 15475
mp 15406 15465 15476
intro 15477
mp 15409 15418 15478
intro 15479
mp 15412 15413 15480
intro 15481
intro 15482
mp 121 1758 1758
intro 15484
intro 15485
mp 469 1758 15486
intro 15487
dne 15488
mp 121 15483 15489
intro 15490
mp 467 1758 1758
intro 15492
intro 15493
mp 469 1758 15494
intro 15495
dne 15496
mp 467 15491 15497
intro 15498
mp 470 1758 1758
intro 15500
intro 15501
mp 472 1758 15502
intro 15503
dne 15504
mp 470 15499 15505
intro 15506
mp 472 1758 9137
intro 15508
dne 15509
mp 425 15507 15510
intro 15511
mp 473 15512 1758
mp 15389 1758 15513
intro 15514
gen 15515
mp 475 1758 15516
intro 15517
dne 15518
intro 15519
gen 15520
mp 15325 15378 15521
gen 15522
mp 478 15312 15523
intro 15524
+ 11213 1
= 15526 69
imp 15527 89
all 15528
imp 15529 89
= 25 11213
imp 15531 89
all 15532
imp 15533 89
= 113 12044
imp 15535 89
all 15536
imp 15537 89
+ 12044 1
= 15539 5
imp 15540 89
all 15541
imp 15542 89
imp 15543 121
imp 15538 15544
spec 2239 11210 2240
spec 15545 59 15546
= 5 11210
spec 3594 11210 3595
= 1 11213
refl 11210
law 15551
subst 15550 11210 5 11236 15552
mp 15548 15549 15553
mp 15534 15547 15554
= 15539 148
imp 15556 89
all 15557
imp 15558 89
imp 425 15559
imp 12858 15560
= 147 12055
imp 15562 89
all 15563
imp 15564 89
imp 108 15565
imp 2426 15566
all 15567
= 1643 112
imp 15569 89
all 15570
imp 15571 89
* 273 17
+ 15573 1
= 15574 148
imp 15575 89
all 15576
imp 15577 89
imp 108 15578
imp 15572 15579
all 15580
all 15581
spec 157 5 1758
spec 15582 5 15583
spec 15568 51 15584
spec 15561 1 15585
mp 9172 15586 9174
mp 425 15587 1758
mp 15530 15555 15588
intro 15589
gen 15590
gen 15591
mp 456 15525 15592
intro 15593
= 1968 1602
imp 15595 89
all 15596
imp 15597 89
= 3978 18
imp 15599 89
all 15600
imp 15601 89
imp 15602 2236
all 15603
spec 166 5 1758
spec 15604 1 15605
spec 164 51 15606
= 1968 168
imp 15608 89
all 15609
imp 15610 89
+ 2347 1
= 15612 260
imp 15613 89
all 15614
imp 15615 89
= 15612 5
imp 15617 89
all 15618
imp 15619 89
imp 1634 15620
imp 15616 15621
+ 2352 1
= 15623 17
imp 15624 89
all 15625
imp 15626 89
= 15623 5
imp 15628 89
all 15629
imp 15630 89
imp 108 15631
imp 15627 15632
all 15633
spec 125 1602 1758
spec 15634 6 15635
spec 15622 1975 15636
= 1602 6
imp 13783 15620
spec 110 1602 1758
spec 15639 6 15640
subst 15419 6 11376 13796 1951
subst 13783 11376 6 15642 13781
mp 15638 15641 15643
mp 15611 15637 15644
= 7 1602
imp 15646 89
all 15647
imp 15648 89
spec 1922 1975 1931
mp 173 15650 1758
= 193 1975
imp 1993 186
spec 110 193 1758
spec 15653 1975 15654
mp 15652 15655 2056
mp 15649 15651 15656
mp 1962 15645 15657
mp 15598 15607 15658
intro 15659
gen 15660
gen 15661
mp 449 15594 15662
intro 15663
= 11708 490
imp 15665 89
all 15666
imp 15667 89
* 112 64
= 15669 69
spec 15666 64 1758
* 127 11861
= 15672 1
* 434 5
* 12055 17
= 15675 13171
refl 15674
law 15677
subst 15676 434 17 1758 15678
= 1 15675
spec 12544 1 12545
spec 12090 5 15681
subst 15680 15674 15669 15682 15678
subst 15673 15674 69 15679 15683
mp 15670 15671 15684
intro 15685
mp 15668 1758 15686
intro 15687
gen 15688
mp 437 1758 15689
intro 15690
dne 15691
intro 15692
gen 15693
gen 15694
gen 15695
mp 446 15664 15696
intro 15697
+ 13343 1
= 15699 69
imp 15700 89
all 15701
imp 15702 89
= 227 13343
imp 15704 89
all 15705
imp 15706 89
= 15699 5
imp 15708 89
all 15709
imp 15710 89
imp 15711 425
imp 15707 15712
spec 2290 13343 2291
spec 15713 59 15714
= 51 13343
= 51 1
imp 15717 425
spec 110 51 1758
spec 15718 13343 15719
= 1 13343
refl 13343
law 15722
subst 15721 13343 51 13358 15723
mp 15716 15720 15724
mp 15707 15715 15725
= 15699 148
imp 15727 89
all 15728
imp 15729 89
imp 425 15730
imp 615 15731
= 10753 12055
imp 15733 89
all 15734
imp 15735 89
imp 108 15736
imp 501 15737
all 15738
spec 10768 5 10769
spec 15739 51 15740
spec 15732 1 15741
mp 421 15742 1758
mp 425 15743 1758
mp 15703 15726 15744
intro 15745
intro 15746
gen 15747
gen 15748
mp 433 15698 15749
intro 15750
imp 397 89
all 15752
= 9857 17
imp 15754 89
all 15755
imp 15756 89
imp 15757 89
imp 735 15758
imp 15759 89
imp 15760 89
all 15761
imp 15762 89
* 193 5
spec 381 15764 1758
spec 15763 17 15765
imp 743 89
all 15767
imp 15768 89
spec 15767 1 1758
imp 9864 743
* 518 1
+ 15772 5
= 15773 634
imp 15774 89
all 15775
imp 15776 89
imp 15777 89
imp 8848 15778
imp 15779 89
imp 15780 9212
all 15781
= 390 641
imp 15783 89
all 15784
imp 15785 89
imp 15786 89
imp 388 15787
imp 15788 89
= 641 399
imp 15790 89
all 15791
imp 15792 89
imp 15793 89
imp 388 15794
imp 15795 89
imp 15789 15796
all 15797
all 15798
spec 410 112 1758
spec 15799 17 15800
spec 15782 5 15801
spec 15771 1 15802
mp 397 15803 1758
mp 406 15770 15804
intro 15805
mp 15769 1758 15806
intro 15807
gen 15808
mp 15753 15766 15809
intro 15810
dne 15811
gen 15812
gen 15813
gen 15814
mp 417 15751 15815
intro 15816
mp 396 1758 9991
intro 15818
dne 15819
mp 388 1758 15820
mp 394 1758 1758
intro 15822
intro 15823
mp 396 1758 15824
intro 15825
dne 15826
spec 277 1 1758
= 1 10004
subst 15829 390 127 1758 10012
subst 6049 390 399 10013 15830
mp 400 15828 15831
intro 15832
mp 279 1758 15833
intro 15834
gen 15835
mp 393 15827 15836
intro 15837
dne 15838
mp 403 15821 15839
intro 15840
intro 15841
gen 15842
gen 15843
gen 15844
gen 15845
mp 411 15817 15846
intro 15847
= 370 168
imp 15849 89
all 15850
imp 15851 89
imp 15852 89
imp 368 15853
imp 15854 89
imp 15855 89
all 15856
imp 15857 89
imp 380 15858
all 15859
= 7 168
imp 15861 89
all 15862
imp 15863 89
+ 14520 5
= 15865 0
imp 15866 89
all 15867
imp 15868 89
imp 15869 89
imp 15864 15870
imp 15871 89
imp 15872 89
all 15873
imp 15874 89
ind 380
+ 58 0
= 15877 0
imp 15878 89
all 15879
imp 15880 89
imp 15881 89
imp 340 15882
imp 15883 89
spec 15873 0 1758
* 193 0
+ 15886 0
= 15887 0
spec 15879 0 1758
* 6 0
+ 15890 0
= 15891 1
mul0 193
law 15893
add0 15886
law 15895
subst 15892 15886 0 15894 15896
mp 15888 15889 15897
intro 15898
mp 15881 15356 15899
intro 15900
mp 15884 15885 15901
intro 15902
mp 15875 15876 15903
+ 690 5
= 15905 260
imp 15906 89
all 15907
imp 15908 89
imp 15909 89
imp 12836 15910
imp 15911 89
imp 15912 89
all 15913
imp 15914 89
mp 374 1758 1758
intro 15916
intro 15917
mp 376 1758 15918
intro 15919
dne 15920
+ 10047 5
= 15922 680
imp 15923 89
all 15924
imp 15925 89
imp 15926 89
imp 12927 15927
imp 15928 89
imp 15929 89
all 15930
imp 15931 89
= 6 260
imp 15933 89
+ 5828 1
= 15935 680
imp 15936 89
all 15937
imp 15938 89
+ 690 168
= 15940 260
imp 15941 89
all 15942
imp 15943 89
imp 15944 89
imp 15939 15945
imp 15946 89
spec 15930 6 1758
imp 1946 89
= 262 5
imp 15950 89
all 15951
imp 15952 89
imp 15949 15953
imp 1634 15954
spec 210 6 1758
spec 15955 260 15956
mp 9180 15957 1758
mp 15934 15958 1758
mp 15939 1758 15959
+ 369 6
= 15961 168
spec 15942 1 1758
+ 687 168
= 15964 1
s 370
s 10034
= 15967 193
refl 15966
law 15969
subst 15968 370 17 1758 15970
addS 369 5
law 15972
subst 15965 15966 168 15971 15973
mp 15962 15963 15974
intro 15975
mp 15944 15960 15976
intro 15977
mp 15947 15948 15978
intro 15979
mp 15932 1758 15980
intro 15981
+ 690 0
= 15983 260
imp 15984 89
all 15985
imp 15986 89
imp 15987 89
imp 10742 15988
imp 15989 89
spec 15930 0 1758
spec 340 112 1758
mp 10742 1758 15992
* 260 193
+ 15994 0
= 15995 168
spec 15985 193 1758
+ 10469 0
= 15998 1
+ 369 260
= 10314 1
+ 64 1
+ 64 168
= 16002 16003
= 1 680
subst 15419 6 260 1758 1951
refl 260
law 16007
subst 16005 260 6 16006 16008
+ 58 6
refl 16010
law 16011
subst 16004 6 260 16009 16012
subst 16001 15961 168 15974 16013
mulS 260 1
law 16015
add0 15994
law 16017
subst 15999 15994 16000 16016 16018
subst 15999 16000 168 16014 16019
mp 15996 15997 16020
intro 16021
mp 15987 15993 16022
intro 16023
mp 15990 15991 16024
intro 16025
mp 15932 1758 16026
intro 16027
mp 15934 15982 16028
intro 16029
dne 16030
mp 15932 1758 16031
intro 16032
gen 16033
mp 373 15921 16034
intro 16035
dne 16036
intro 16037
mp 376 1758 10205
intro 16039
dne 16040
mp 368 16038 16041
mp 15915 1758 16042
intro 16043
gen 16044
mp 379 1758 16045
intro 16046
dne 16047
intro 16048
gen 16049
mp 15860 15904 16050
gen 16051
mp 382 15848 16052
intro 16053
s 243
s 16055
= 16056 235
imp 16057 89
all 16058
imp 16059 89
imp 16060 89
imp 233 16061
imp 16062 89
= 16056 252
imp 16064 89
all 16065
imp 16066 89
imp 16067 89
imp 250 16068
imp 16069 89
= 16056 275
imp 16071 89
all 16072
imp 16073 89
imp 16074 89
imp 272 16075
imp 16076 89
= 16056 290
imp 16078 89
all 16079
imp 16080 89
imp 16081 89
imp 288 16082
imp 16083 89
= 16056 308
imp 16085 89
all 16086
imp 16087 89
imp 16088 89
imp 306 16089
imp 16090 89
imp 16084 16091
imp 16077 16092
imp 345 16093
all 16094
all 16095
all 16096
imp 16070 89
imp 16097 16098
imp 16099 89
imp 16100 89
imp 16070 16101
imp 16102 89
imp 16103 89
imp 16063 16104
imp 16105 89
imp 16106 89
all 16107
imp 16108 89
spec 362 16056 1758
s 13343
= 227 16111
imp 16112 89
all 16113
imp 16114 89
* 1 16111
+ 16116 0
= 16056 16117
imp 16118 89
all 16119
imp 16120 89
imp 16121 89
imp 16115 16122
imp 16123 89
* 243 51
s 16125
= 244 16126
imp 16127 89
all 16128
imp 16129 89
* 1 16126
+ 16131 51
= 16056 16132
imp 16133 89
all 16134
imp 16135 89
imp 16136 89
imp 16130 16137
imp 16138 89
* 260 51
s 16140
= 169 16141
imp 16142 89
all 16143
imp 16144 89
* 1 16141
+ 16146 17
= 16056 16147
imp 16148 89
all 16149
imp 16150 89
imp 16151 89
imp 16145 16152
imp 16153 89
* 261 51
s 16155
= 7 16156
imp 16157 89
all 16158
imp 16159 89
* 1 16156
+ 16161 5
= 16056 16162
imp 16163 89
all 16164
imp 16165 89
imp 16166 89
imp 16160 16167
imp 16168 89
* 300 51
s 16170
= 299 16171
imp 16172 89
all 16173
imp 16174 89
* 1 16171
+ 16176 18
= 16056 16177
imp 16178 89
all 16179
imp 16180 89
imp 16181 89
imp 16175 16182
imp 16183 89
imp 16169 16184
imp 16154 16185
imp 345 16186
all 16187
all 16188
all 16189
imp 16139 89
imp 16190 16191
imp 16192 89
imp 16193 89
imp 16139 16194
imp 16195 89
imp 16196 89
imp 16124 16197
imp 16198 89
spec 16107 51 1758
+ 51 51
= 16201 16111
spec 16113 51 1758
= 1 16111
= 16111 1
= 1 16201
= 16201 1
+ 51 0
s 16208
= 16209 193
add0 51
law 16211
refl 16209
law 16213
subst 16210 16208 51 16212 16214
addS 51 0
law 16216
subst 16207 16209 243 16215 16217
refl 16201
law 16219
subst 16206 16201 243 16218 16220
= 16111 193
refl 16111
law 16223
subst 16222 13343 51 13358 16224
subst 16205 243 16201 16221 16225
subst 16204 16111 16201 16226 16224
mp 16202 16203 16227
intro 16228
mp 16115 1758 16229
* 243 16111
+ 16231 0
= 16056 16232
spec 16119 243 1758
= 16056 1
+ 51 16201
+ 51 16236
= 1 16232
= 16232 1
+ 16237 0
add0 16237
law 16241
= 16232 1997
= 16231 1
* 16201 16201
= 16245 1
+ 16201 16201
+ 16201 1
= 16248 15006
spec 13218 51 13219
spec 16249 16201 16250
* 51 16201
+ 16252 16252
= 16253 1
+ 16201 16252
= 16255 16248
= 16252 1
+ 13343 13343
= 16258 1
+ 51 13343
= 16260 227
refl 16260
law 16262
subst 16261 13343 51 13358 16263
+ 1 13343
= 16258 16265
refl 16258
law 16267
subst 16266 13343 51 13358 16268
subst 16259 16260 16201 16264 16269
spec 13365 51 13366
subst 16257 16258 16201 16270 16271
refl 16255
law 16273
subst 16256 16252 16201 16272 16274
+ 1 16252
= 16253 16276
refl 16253
law 16278
subst 16277 16252 16201 16272 16279
subst 16254 16255 16247 16275 16280
* 16201 1
+ 55 55
= 16282 16283
spec 11380 51 11381
spec 16284 16201 16285
subst 16246 16253 16247 16281 16286
subst 16246 16247 16237 16251 16287
* 16201 16111
= 16289 16282
refl 16289
law 16291
subst 16290 16111 16201 16226 16292
= 16231 16116
refl 16231
law 16295
subst 16294 243 16201 16221 16296
subst 16244 16289 16245 16293 16297
subst 16244 16245 16237 16288 16298
refl 16232
law 16300
subst 16243 16231 16237 16299 16301
subst 16239 16240 16237 16242 16302
subst 16238 16232 16237 16303 16301
+ 16236 51
= 16305 1
+ 16201 51
+ 51 16307
= 16308 227
spec 16249 51 16250
refl 16308
law 16311
subst 16309 16307 16236 16310 16312
+ 16236 1
+ 51 16248
= 16314 16315
spec 13218 16201 13219
spec 16316 51 16317
subst 16306 16308 16237 16313 16318
s 16236
= 1 16305
+ 16236 0
s 16322
= 16323 193
add0 16236
law 16325
refl 16323
law 16327
subst 16324 16322 16236 16326 16328
addS 16236 0
law 16330
subst 16306 16323 16320 16329 16331
refl 16305
law 16333
subst 16321 16305 16320 16332 16334
= 16056 193
= 16055 1
s 16201
= 1 16307
= 16307 1
+ 16201 0
s 16341
= 16342 193
add0 16201
law 16344
refl 16342
law 16346
subst 16343 16341 16201 16345 16347
addS 16201 0
law 16349
subst 16340 16342 16338 16348 16350
refl 16307
law 16352
subst 16339 16307 16338 16351 16353
= 16055 193
refl 16055
law 16356
subst 16355 243 16201 16221 16357
subst 16337 16338 16307 16354 16358
subst 16337 16307 16236 16310 16359
refl 16056
law 16361
subst 16336 16055 16236 16360 16362
subst 16235 16320 16305 16335 16363
subst 16235 16305 16237 16319 16364
subst 16235 16237 16232 16304 16365
mp 16233 16234 16366
intro 16367
mp 16121 16230 16368
intro 16369
mp 16124 1758 16370
+ 243 51
= 16372 16126
spec 16128 51 1758
= 16372 1
= 1 16126
= 16126 1
= 16126 193
= 16125 1
* 16201 51
= 16380 1
spec 16284 51 16285
subst 16381 16258 16201 16270 16382
= 16125 52
refl 16125
law 16385
subst 16384 243 16201 16221 16386
subst 16379 16380 16201 16383 16387
refl 16126
law 16389
subst 16378 16125 16201 16388 16390
subst 16377 16338 16307 16354 16391
subst 16377 16307 16236 16310 16392
subst 16376 16126 16236 16393 16390
= 16372 1975
refl 16372
law 16396
subst 16395 243 16201 16221 16397
subst 16375 16307 16236 16310 16398
subst 16375 16236 16126 16394 16399
mp 16373 16374 16400
intro 16401
mp 16130 1758 16402
* 51 16126
+ 16404 51
= 16056 16405
spec 16134 51 1758
= 1 16405
= 16405 1
= 16405 1975
= 16404 1
* 51 16236
= 16412 1
+ 13343 16252
= 16414 1
+ 51 16252
= 16416 227
refl 16416
law 16418
subst 16417 16252 16201 16272 16419
= 16414 16276
refl 16414
law 16422
subst 16421 13343 51 13358 16423
subst 16415 16416 16236 16420 16424
spec 13365 16201 13366
subst 16413 16414 16236 16425 16426
= 16404 55
refl 16404
law 16429
subst 16428 16126 16236 16393 16430
subst 16411 16412 16236 16427 16431
refl 16405
law 16433
subst 16410 16404 16236 16432 16434
subst 16409 16305 16237 16319 16435
subst 16408 16405 16237 16436 16434
subst 16235 16237 16405 16437 16365
mp 16406 16407 16438
intro 16439
mp 16136 16403 16440
intro 16441
mp 16139 1758 16442
= 262 260
imp 16444 89
all 16445
imp 16446 89
spec 181 168 1758
= 5631 51
imp 16449 89
all 16450
imp 16451 89
imp 425 5814
imp 16452 16453
spec 5827 51 5829
spec 16454 168 16455
mp 345 16456 1758
mp 2251 16457 10773
mp 16447 16448 16458
intro 16459
dne 16460
intro 16461
intro 16462
intro 16463
gen 16464
gen 16465
gen 16466
mp 16190 1758 16467
mp 16139 16468 16442
intro 16469
mp 16193 16443 16470
intro 16471
mp 16196 16371 16472
intro 16473
mp 16199 16200 16474
intro 16475
mp 16109 16110 16476
intro 16477
mp 364 16054 16478
intro 16479
imp 97 340
spec 175 0 1758
spec 16481 1 16482
mp 97 16483 4134
gen 16484
mp 341 16480 16485
intro 16486
imp 266 16093
all 16488
all 16489
all 16490
imp 16063 89
imp 16491 16492
imp 16493 89
imp 16494 89
imp 16070 16495
imp 16496 89
imp 16497 89
imp 16063 16498
imp 16499 89
imp 16500 89
all 16501
imp 16502 89
spec 334 16056 1758
imp 266 16186
all 16505
all 16506
all 16507
imp 16124 89
imp 16508 16509
imp 16510 89
imp 16511 89
imp 16139 16512
imp 16513 89
imp 16514 89
imp 16124 16515
imp 16516 89
spec 16501 51 1758
= 2 260
imp 16519 89
all 16520
imp 16521 89
= 5631 0
imp 16523 89
all 16524
imp 16525 89
imp 97 5814
imp 16526 16527
spec 5827 0 5829
spec 16528 168 16529
mp 266 16530 1758
spec 97 168 1758
mp 16522 16531 16532
mp 16447 16448 16533
intro 16534
dne 16535
intro 16536
intro 16537
intro 16538
gen 16539
gen 16540
gen 16541
mp 16508 1758 16542
mp 16124 16543 16370
intro 16544
mp 16511 16443 16545
intro 16546
mp 16514 16371 16547
intro 16548
mp 16517 16518 16549
intro 16550
mp 16503 16504 16551
intro 16552
mp 336 16487 16553
intro 16554
mp 186 1758 10558
intro 16556
dne 16557
intro 16558
gen 16559
gen 16560
mp 226 16555 16561
intro 16562
imp 2886 89
spec 209 5 13048
imp 468 460
spec 206 5 1758
spec 16566 1 16567
mp 200 16568 1758
mp 204 16565 16569
subst 2886 1 5 1758 2890
mp 104 3596 16571
mp 108 1758 16572
intro 16573
mp 16564 16570 16574
intro 16575
gen 16576
gen 16577
mp 222 16563 16578
intro 16579
spec 1929 1 1930
spec 12813 5 16581
spec 9573 1 9574
mp 108 16583 1758
mp 187 16584 1758
mp 186 16582 16585
mp 204 16586 1758
mp 1873 1874 16587
intro 16588
dne 16589
intro 16590
intro 16591
gen 16592
gen 16593
mp 215 16580 16594
intro 16595
mp 192 15298 1758
spec 1570 1 1758
+ 680 5
= 16599 1
= 1 133
refl 135
law 16602
subst 16601 135 17 1758 16603
subst 2476 17 135 16604 2768
= 16599 128
+ 51 2419
+ 112 193
+ 127 6
= 1 16609
= 16609 1
+ 127 11376
= 16612 1
+ 51 3022
= 16614 227
refl 3955
law 16616
subst 16615 113 2419 4082 16617
+ 127 227
+ 51 128
= 16619 16620
spec 11616 51 11617
spec 16621 1 16622
subst 16613 3955 16607 16618 16623
= 16609 128
refl 16608
law 16626
subst 16625 193 227 2013 16627
subst 16611 3954 16607 16624 16628
subst 16610 16608 16607 16629 16627
+ 2344 1
+ 3952 5
= 16632 1
+ 3952 1
= 16634 16620
spec 13218 112 13219
spec 16635 1 16636
subst 16633 3955 16607 16618 16637
= 16599 13
refl 784
law 16640
subst 16639 260 2344 2379 16641
subst 16600 16631 16607 16638 16642
subst 16600 16607 16608 16630 16643
subst 16606 193 5 14537 16644
subst 16600 135 17 16605 16645
mp 2298 16598 16646
intro 16647
mp 1572 1758 16648
intro 16649
gen 16650
mp 196 16597 16651
intro 16652
dne 16653
mp 2301 1758 16654
intro 16655
= 112 113
= 1 2355
refl 3633
law 16659
subst 16658 3633 17 3635 16660
subst 16657 0 1 15305 16661
subst 5197 25 5 1758 16662
mp 37 1758 16663
intro 16664
dne 16665
mp 2301 1758 16666
intro 16667
mp 192 16656 16668
intro 16669
dne 16670
mp 2301 1758 16671
intro 16672
gen 16673
mp 107 1758 16674
intro 16675
dne 16676
intro 16677
intro 16678
gen 16679
gen 16680
mp 211 16596 16681
intro 16682
imp 223 1613
all 16684
imp 206 16685
all 16686
imp 97 89
imp 16688 15329
all 16689
ind 206
mp 97 1758 4134
intro 16692
dne 16693
intro 16694
gen 16695
mp 16690 16691 16696
imp 2209 505
spec 16698 1 1758
imp 754 7979
spec 175 17 1758
spec 16700 1 16701
mp 121 16702 1758
subst 1556 193 5 14537 16703
mp 2301 1758 16704
intro 16705
mp 468 16699 16706
mp 460 2023 16707
subst 1829 193 5 14537 16708
mp 1898 1758 16709
intro 16710
gen 16711
mp 196 16597 16712
intro 16713
dne 16714
mp 1613 1758 16715
intro 16716
spec 97 6 1758
subst 1810 0 1 15305 16718
mp 1613 1758 16719
intro 16720
mp 192 16717 16721
intro 16722
dne 16723
intro 16724
gen 16725
intro 16726
gen 16727
mp 16687 16697 16728
mp 207 16683 16729
intro 16730
= 193 0
imp 16732 89
= 6 193
imp 16734 89
all 16735
imp 16736 89
imp 16733 16737
imp 198 16738
all 16739
= 0 0
imp 16741 89
= 0 193
imp 16743 89
all 16744
imp 16745 89
imp 16742 16746
ind 198
refl 0
law 16749
mp 16741 1758 16750
intro 16751
dne 16752
intro 16753
mp 16747 16748 16754
= 193 193
spec 16735 1 1758
mp 16756 16757 2015
intro 16758
intro 16759
intro 16760
gen 16761
mp 16740 16755 16762
mp 199 16731 16763
intro 16764
mp 186 16582 1758
spec 110 1 1758
spec 109 5 16767
subst 4100 5 1 1758 4132
mp 2886 16768 16769
mp 204 16766 16770
mp 1873 1874 16771
intro 16772
intro 16773
gen 16774
gen 16775
mp 190 16765 16776
intro 16777
nz 1
law 16779
+ 5 193
= 16781 1999
+ 1 6
= 16783 1997
= 6 0
imp 16784 16785
+ 1 168
= 16787 13
= 168 5
imp 16788 16789
all 16790
spec 46 193 1758
spec 16791 0 16792
spec 16786 5 16793
+ 17 6
= 16795 1
= 1 3633
refl 1999
law 16798
subst 16797 1999 5 13786 16799
subst 13766 5 1999 16800 1758
+ 17 11376
= 16802 1
+ 17 227
= 16804 13775
spec 11459 51 11460
spec 16805 1 16806
subst 16803 12671 13763 13773 16807
= 16795 25
refl 16781
law 16810
subst 16809 193 227 2013 16811
subst 16796 12670 13763 16808 16812
subst 16796 13763 7 13801 16813
subst 16796 7 1999 16801 16814
mp 16782 16794 16815
mp 16732 16780 16816
mp 89 1758 16817
intro 16818
gen 16819
mp 179 1758 16820
intro 16821
dne 16822
intro 16823
gen 16824
mp 182 16778 16825
intro 16826
spec 1918 1 1758
= 2998 193
= 1 135
refl 25
law 16831
subst 16830 25 5 1758 16832
subst 4100 5 25 16833 4132
= 2998 1
+ 51 42
s 25
= 1 2999
= 2999 1
+ 42 51
+ 5 112
+ 16841 51
= 16842 1
+ 1 4012
spec 12672 17 12674
+ 1 1963
+ 5 2347
= 16847 8
refl 16846
law 16849
subst 16848 1963 4012 4037 16850
+ 16841 1
= 16852 11457
spec 22 17 11160
spec 16853 51 16854
subst 16843 16846 16844 16851 16855
subst 16843 16844 16836 16845 16856
s 42
= 1 16842
+ 42 0
s 16860
+ 16841 0
s 16862
= 16863 193
add0 42
law 16865
refl 16861
law 16867
subst 16864 16860 42 16866 16868
addS 42 0
law 16870
subst 16843 16861 16858 16869 16871
refl 16840
law 16873
subst 16859 16840 16858 16872 16874
= 2999 193
spec 4035 1 4036
refl 16837
law 16878
subst 16876 25 42 16877 16879
subst 16839 16858 16840 16875 16880
subst 16839 16840 16836 16857 16881
subst 16838 16837 16836 16882 16879
+ 2344 5
= 16884 1
+ 51 135
= 16886 227
refl 13775
law 16888
subst 16887 25 42 16877 16889
= 16631 3955
spec 13218 17 13219
spec 16891 1 16892
subst 16885 13775 16836 16890 16893
= 2998 13
refl 169
law 16896
subst 16895 168 4012 4051 16897
subst 16835 13774 16836 16894 16898
subst 16835 16836 16837 16883 16899
subst 16829 25 5 16834 16900
mp 170 16828 16901
intro 16902
mp 1920 1758 16903
intro 16904
gen 16905
mp 107 1758 16906
intro 16907
dne 16908
intro 16909
gen 16910
gen 16911
mp 176 16827 16912
intro 16913
+ 113 5
= 16915 18
= 3978 113
= 3022 112
imp 16917 16918
= 8687 8
= 8686 5
imp 16920 16921
all 16922
spec 40 113 1758
spec 16923 17 16924
spec 16919 5 16925
+ 3022 17
= 16927 1
+ 1 16841
+ 133 5
= 1 16930
= 16930 1
+ 3944 5
= 16933 1
+ 5 2419
spec 32 112 11475
+ 17 3022
= 16937 25
refl 11457
law 16939
subst 16938 113 2419 4082 16940
+ 3944 1
+ 17 128
= 16942 16943
spec 11117 112 11118
spec 16944 1 16945
subst 16934 11457 16935 16941 16946
subst 16934 16935 16929 16936 16947
= 16930 13
spec 2349 5 2350
refl 159
law 16951
subst 16949 135 16841 16950 16952
subst 16932 16852 16929 16948 16953
subst 16931 159 16929 16954 16952
+ 2419 5
+ 2383 17
= 16957 1
+ 1 135
+ 5 133
= 16960 8
refl 16959
law 16962
subst 16961 135 16841 16950 16963
= 2384 3958
spec 22 112 11160
spec 16965 5 16966
subst 16958 16959 16929 16964 16967
= 16927 42
refl 16915
law 16970
subst 16969 113 2419 4082 16971
subst 16928 16956 16929 16968 16972
subst 16928 16929 159 16955 16973
subst 16928 159 18 1758 16974
mp 16916 16926 16975
mp 114 4080 16976
intro 16977
mp 132 1758 16978
intro 16979
gen 16980
mp 162 1758 16981
intro 16982
dne 16983
intro 16984
gen 16985
gen 16986
gen 16987
mp 167 16914 16988
intro 16989
* 273 112
+ 16991 1
= 16992 146
imp 16993 89
all 16994
imp 16995 89
* 634 127
+ 16997 1
= 16998 16991
imp 16999 89
all 17000
imp 17001 89
+ 11837 11708
+ 16991 17003
= 17004 146
spec 17000 17003 1758
+ 11862 64
+ 16997 17007
= 17008 12328
= 1 11001
refl 597
law 17011
subst 17010 597 127 1758 17012
subst 4897 127 597 17013 4899
* 11001 5
+ 11862 17015
+ 16997 17016
* 11001 1
= 17017 17018
= 1 3022
refl 113
law 17021
subst 17020 113 17 1758 17022
subst 2476 17 113 17023 2768
= 17017 1
+ 11837 11971
+ 11041 17026
+ 64 17027
* 597 113
* 11001 3022
= 1 17030
= 17030 1
+ 5 273
* 17033 2419
+ 17 634
* 17035 2383
= 17036 1
+ 64 11837
+ 11041 11971
+ 17038 17039
+ 11861 11862
* 127 634
+ 11060 17042
+ 17041 17043
= 17044 1
+ 11837 17039
+ 64 17046
+ 11862 17043
+ 11861 17048
= 17049 11880
+ 11862 11087
+ 11060 13203
= 17051 17052
spec 14208 11041 14209
spec 17053 11971 17054
refl 17047
law 17056
subst 17050 17046 17027 17055 17057
+ 17041 1
+ 11861 13203
= 17059 17060
spec 11991 11837 11992
spec 17061 17039 17062
subst 17045 17047 17028 17058 17063
* 5 2419
* 273 2419
+ 17065 17066
* 17 2383
* 634 2383
+ 17068 17069
= 17070 1
+ 17038 17066
+ 17041 17069
= 17073 17059
= 17069 1
+ 11373 16991
+ 11681 16997
= 17077 1
+ 11041 16991
+ 11060 16997
= 17080 11087
spec 11688 112 11689
refl 17079
law 17083
subst 17081 16991 11971 17082 17084
+ 1 16997
= 17077 17086
refl 17076
law 17088
subst 17087 11373 11041 11690 17089
subst 17078 17079 17039 17085 17090
* 634 8
+ 11681 11687
= 17092 17093
* 641 8
* 641 5
+ 17096 14352
= 17095 17097
all 17098
spec 74 273 1758
spec 17099 1 17100
spec 17094 112 17101
subst 17075 17076 17039 17091 17102
refl 17072
law 17104
subst 17074 17066 17039 17103 17105
+ 1 17069
= 17070 17107
= 17068 1
+ 59 11837
+ 69 11862
= 17111 14045
refl 17110
law 17113
subst 17112 59 64 13263 17114
spec 11227 1 11228
spec 72 112 17116
subst 17109 17110 17038 17115 17117
refl 17067
law 17119
subst 17108 17065 17038 17118 17120
subst 17071 17072 17040 17106 17121
* 17035 1
+ 70 11687
= 17123 17124
* 135 1
+ 434 59
= 17126 17127
all 17128
spec 80 5 1758
spec 17129 273 17130
spec 17125 2419 17131
subst 17037 17067 17040 17122 17132
subst 17037 17040 17028 17064 17133
* 17033 113
* 17035 3022
= 17136 17123
refl 17135
law 17138
subst 17137 113 2419 4082 17139
* 1 3022
= 17030 17141
spec 11320 5 11321
refl 17029
law 17144
subst 17142 597 17033 17143 17145
subst 17032 17135 17034 17140 17146
subst 17032 17034 17028 17134 17147
subst 17031 17029 17028 17148 17145
+ 11041 11837
+ 64 17150
+ 11971 17151
+ 11060 11862
+ 11861 17153
+ 17042 17154
= 17155 1
+ 11971 17150
+ 64 17157
+ 17042 17153
+ 11861 17159
= 17160 11880
= 17159 1
+ 11971 11837
+ 11041 17163
+ 17042 11862
+ 11060 17165
= 17166 11087
+ 17042 1
+ 1 17042
= 17168 17169
spec 15 11971 1758
spec 17170 11837 17171
refl 17164
law 17173
subst 17167 17163 17026 17172 17174
+ 17042 11087
+ 11060 17168
= 17176 17177
* 273 641
+ 17179 8
+ 17179 1
+ 5 17181
= 17180 17182
all 17183
spec 34 11971 1758
spec 17184 11041 17185
spec 17178 11837 17186
subst 17162 17164 17027 17175 17187
refl 17158
law 17189
subst 17161 17157 17027 17188 17190
+ 17042 11880
+ 11861 17168
= 17192 17193
spec 17184 64 17185
spec 17194 17150 17195
subst 17156 17158 17028 17191 17196
* 597 1
+ 11837 17198
+ 11971 17199
+ 17042 17016
= 17201 17168
= 17016 1
+ 64 11041
+ 11837 17204
+ 11861 11060
+ 11862 17206
= 17207 1
+ 11837 11041
+ 64 17209
+ 11862 11060
+ 11861 17211
= 17212 11880
spec 14046 11041 14047
refl 17210
law 17215
subst 17213 17209 17150 17214 17216
+ 11862 11880
= 17218 17060
spec 14208 64 14209
spec 17219 11041 17220
subst 17208 17210 17151 17217 17221
= 17016 13203
= 17015 1
* 17033 1
* 17035 5
= 17226 1
+ 59 11373
+ 69 11681
= 17229 1
+ 64 11373
+ 11861 11681
= 17232 11880
refl 17231
law 17234
subst 17233 11373 11041 11690 17235
= 17229 11694
refl 17228
law 17238
subst 17237 59 64 13263 17239
subst 17230 17231 17204 17236 17240
spec 17125 1 17131
subst 17227 17228 17204 17241 17242
= 17015 64
refl 17198
law 17245
subst 17244 597 17033 17143 17246
subst 17224 17225 17204 17243 17247
refl 17199
law 17249
subst 17223 17198 17204 17248 17250
subst 17203 17205 17151 17222 17251
refl 17200
law 17253
subst 17202 17199 17151 17252 17254
+ 1 17016
= 17017 17256
+ 16991 17199
refl 17258
law 17259
subst 17257 16991 11971 17082 17260
subst 17025 17200 17152 17255 17261
subst 17025 17152 17028 17197 17262
subst 17025 17028 17029 17149 17263
subst 17019 113 17 17024 17264
subst 17009 597 127 17014 17265
mp 17005 17006 17266
intro 17267
mp 17002 1758 17268
intro 17269
gen 17270
mp 116 1758 17271
intro 17272
dne 17273
mp 16996 1758 17274
intro 17275
gen 17276
mp 131 1758 17277
intro 17278
dne 17279
intro 17280
intro 17281
gen 17282
gen 17283
gen 17284
gen 17285
mp 158 16990 17286
intro 17287
+ 2967 1
= 17289 133
imp 17290 89
all 17291
imp 17292 89
+ 1491 1
= 17294 2967
imp 17295 89
all 17296
imp 17297 89
+ 2967 8
= 17299 133
spec 17296 8 1758
+ 1491 18
= 17302 2419
+ 11001 1
= 17302 17304
= 17302 1
+ 5 3949
+ 1 17307
+ 597 113
+ 11001 3022
= 1 17310
= 17310 1
+ 17033 2419
+ 17035 2383
= 17314 1
+ 1 3949
+ 5 17316
spec 32 3949 11475
+ 273 2419
+ 5 17319
+ 634 2383
+ 17 17321
= 17322 25
= 17321 1
+ 1 2967
+ 5 1491
= 17326 8
spec 11320 112 11321
refl 17325
law 17329
subst 17327 2967 3949 17328 17330
+ 641 8
+ 5 1733
= 17332 17333
all 17334
spec 34 273 1758
spec 17335 1 17336
spec 4027 112 17337
subst 17324 17325 17316 17331 17338
refl 17320
law 17340
subst 17323 17319 17316 17339 17341
+ 17035 1
+ 17 1701
= 17343 17344
spec 11117 273 11118
spec 17345 2419 17346
subst 17315 17320 17317 17342 17347
subst 17315 17317 17308 17318 17348
+ 17033 113
+ 17035 3022
= 17351 17343
refl 17350
law 17353
subst 17352 113 2419 4082 17354
+ 1 3022
= 17310 17356
refl 17309
law 17358
subst 17357 597 17033 17143 17359
subst 17312 17350 17313 17355 17360
subst 17312 17313 17308 17349 17361
subst 17311 17309 17308 17362 17359
+ 3949 13
+ 127 634
+ 17365 8013
= 17366 1
+ 1 17033
+ 112 17368
+ 5 17035
+ 127 17370
= 17371 1
+ 112 17033
+ 1 17373
+ 127 17035
+ 5 17375
= 17376 8
+ 127 25
= 17378 16943
spec 11616 5 11617
spec 17379 273 17380
refl 17374
law 17382
subst 17377 17373 17307 17381 17383
spec 3959 17033 11624
subst 17372 17374 17308 17384 17385
+ 273 13
+ 112 17387
+ 634 8013
+ 127 17389
= 17390 128
= 17389 1
+ 1 597
+ 5 11001
= 17394 8
refl 17393
law 17396
subst 17395 597 17033 17143 17397
spec 4027 5 17337
subst 17392 17393 17368 17398 17399
refl 17388
law 17401
subst 17391 17387 17368 17400 17402
+ 17365 1
+ 127 1701
= 17404 17405
+ 597 1
= 17407 11613
all 17408
spec 23 112 1758
spec 17409 273 17410
spec 17406 13 17411
subst 17367 17388 17369 17403 17412
subst 17367 17369 17308 17386 17413
+ 3949 8
+ 17365 18
= 17416 17404
refl 17415
law 17418
subst 17417 8 13 11417 17419
+ 1 18
= 17302 17421
refl 17299
law 17423
subst 17422 2967 3949 17328 17424
subst 17306 17415 17364 17420 17425
subst 17306 17364 17308 17414 17426
subst 17306 17308 17309 17363 17427
subst 17305 113 17 17024 17428
subst 17303 597 127 17014 17429
mp 17300 17301 17430
intro 17431
mp 17298 1758 17432
intro 17433
gen 17434
mp 116 1758 17435
intro 17436
dne 17437
mp 17293 1758 17438
intro 17439
gen 17440
mp 131 1758 17441
intro 17442
dne 17443
intro 17444
intro 17445
gen 17446
gen 17447
gen 17448
gen 17449
mp 145 17288 17450
intro 17451
= 3957 17
spec 15570 8 1758
+ 273 18
= 17455 1
= 17455 13
= 1 8686
subst 17458 3022 112 1758 8807
subst 4902 112 3022 17459 5140
+ 1 2383
+ 8686 5
= 1 17462
= 17462 1
+ 2393 5
= 17465 1
+ 5 2348
spec 32 127 11475
+ 17 597
= 17469 25
spec 3969 1 3970
refl 3958
law 17472
subst 17470 128 2348 17471 17473
+ 17 1643
= 2398 17475
spec 11117 127 11118
spec 17476 1 17477
subst 17466 3958 17467 17474 17478
subst 17466 17467 17461 17468 17479
= 17462 13
spec 3969 5 3970
refl 3978
law 17483
subst 17481 3022 2383 17482 17484
subst 17464 2384 17461 17480 17485
subst 17463 3978 17461 17486 17484
+ 127 13
+ 273 8013
= 17489 1
+ 5 8686
= 17491 8
refl 17356
law 17493
subst 17492 3022 2383 17482 17494
spec 4028 1 4029
spec 11615 5 17496
subst 17490 17356 17461 17495 17497
= 17455 1643
refl 3957
law 17500
subst 17499 8 13 11417 17501
subst 17456 17488 17461 17498 17502
subst 17456 17461 3978 17487 17503
subst 17457 3022 112 17460 17504
subst 17456 113 17 17024 17505
mp 17453 17454 17506
intro 17507
mp 15572 1758 17508
intro 17509
gen 17510
mp 116 1758 17511
intro 17512
dne 17513
mp 2236 1758 17514
intro 17515
gen 17516
mp 116 1758 17517
intro 17518
dne 17519
intro 17520
intro 17521
gen 17522
gen 17523
gen 17524
mp 126 17452 17525
intro 17526
= 1999 1
spec 106 0 1758
= 3633 1
subst 17530 5 1 1758 13786
mp 17528 17529 17531
intro 17532
intro 17533
gen 17534
gen 17535
mp 111 17527 17536
intro 17537
spec 100 51 1758
mp 1987 17539 2017
intro 17540
gen 17541
mp 103 17538 17542
intro 17543
spec 95 1 1758
spec 3 1 1758
mp 3 17545 17546
intro 17547
gen 17548
mp 98 17544 17549
intro 17550
= 1997 1
spec 90 0 1758
mp 17552 17553 2003
intro 17554
gen 17555
mp 93 17551 17556
intro 17557
* 69 193
* 5 193
* 17 17560
= 17559 17561
imp 84 17562
all 17563
* 59 0
* 1 0
* 5 17566
= 17565 17567
ind 84
* 69 0
= 17570 1
* 5 0
* 17 0
= 17573 70
= 1 17572
mul0 1
law 17576
refl 17566
law 17578
subst 17575 17566 0 17577 17579
refl 17572
law 17581
subst 17574 0 17566 17580 17582
= 1 17573
mul0 5
law 17585
subst 17584 17572 0 17586 17582
subst 15299 17572 17567 17583 17587
mul0 59
law 17589
subst 17571 0 17567 17588 17590
mp 17568 17569 17591
* 490 6
= 17593 1
+ 82 69
* 490 5
+ 17596 490
= 17597 1
+ 83 69
+ 14459 490
= 17600 1
+ 59 5
* 17 17602
+ 69 17
* 112 17604
= 17605 434
* 17 6
= 1 17607
mulS 5 1
law 17609
refl 17560
law 17611
subst 17608 17560 17602 17610 17612
refl 17603
law 17614
subst 17606 17602 17560 17613 17615
= 1 17605
+ 69 1
* 112 17618
+ 14459 434
= 17619 17620
spec 12058 59 12059
spec 17621 5 17622
subst 17617 17603 17599 17623 17615
subst 17601 17603 17561 17616 17624
= 17597 13568
refl 17595
law 17627
subst 17626 82 83 1758 17628
subst 17598 17599 17561 17625 17629
mulS 69 1
law 17631
subst 17594 17595 17561 17630 17632
intro 17633
gen 17634
mp 17564 17592 17635
gen 17636
gen 17637
mp 87 17558 17638
intro 17639
* 4895 5
= 17641 1
* 1 18
* 5 4895
= 17644 1
+ 13171 64
+ 11837 11861
= 17647 1
+ 70 64
+ 148 11861
+ 148 1
= 17650 17651
spec 66 1 1758
spec 65 5 17653
refl 17649
law 17655
subst 17652 64 59 17654 17656
+ 1 11861
= 17647 17658
spec 65 17 17653
refl 17646
law 17661
subst 17659 13171 70 17660 17662
subst 17648 17649 77 17657 17663
* 5 113
+ 11837 59
= 17665 17666
spec 73 17 11264
spec 17667 5 17668
subst 17645 17646 77 17664 17669
* 4895 1
* 1 4895
= 17671 17672
spec 66 18 1758
spec 17673 1 17674
subst 17642 17643 77 17670 17675
gen 17676
gen 17677
gen 17678
mp 81 17640 17679
intro 17680
* 17 16781
* 17 193
+ 69 17683
= 17682 17684
imp 72 17685
all 17686
* 5 1997
+ 59 17572
= 17688 17689
ind 72
* 17 1999
= 17692 1
= 69 1
+ 59 0
+ 69 0
= 17696 17618
refl 17695
law 17698
subst 17697 0 17572 17587 17699
= 1 17696
add0 59
law 17702
subst 17701 17695 59 17703 17699
subst 17694 17695 17689 17700 17704
= 17692 70
refl 17688
law 17707
subst 17706 1997 1 2003 17708
subst 17693 59 17689 17705 17709
mp 17690 17691 17710
* 112 16795
= 17712 1
* 17 9
* 112 298
= 17715 1
+ 68 17
* 112 18
+ 17718 112
= 17719 1
+ 71 17
+ 490 148
+ 17722 112
= 17723 1
+ 70 17
+ 69 17725
+ 148 112
+ 490 17727
+ 490 1
= 17728 17729
* 112 6
= 1 17731
mulS 17 1
law 17733
refl 17683
law 17735
subst 17732 17683 17725 17734 17736
refl 17726
law 17738
subst 17730 17725 17683 17737 17739
+ 17722 1
+ 490 17651
= 17741 17742
+ 11832 5
+ 17744 1
+ 11832 8
= 17745 17746
all 17747
spec 23 69 1758
spec 17748 70 17749
spec 17743 17 17750
subst 17724 17726 17684 17740 17751
= 17719 2419
refl 17717
law 17754
subst 17753 68 71 1758 17755
subst 17720 17721 17684 17752 17756
mulS 17 8
law 17758
subst 17716 17717 17684 17757 17759
= 17712 434
addS 5 1
law 17762
refl 17682
law 17764
subst 17761 16781 9 17763 17765
subst 17713 17714 17684 17760 17766
intro 17767
gen 17768
mp 17687 17711 17769
gen 17770
gen 17771
mp 75 17681 17772
intro 17773
= 17560 15764
imp 65 17775
all 17776
= 17566 48
ind 65
= 17572 1
* 0 5
= 1 17781
spec 49 1 1758
refl 48
law 17784
subst 17782 48 0 17783 17785
subst 17780 0 48 17786 17577
mp 17778 17779 17787
= 17607 1
= 17604 1
+ 64 5
* 6 17
= 1 17792
spec 62 1 1758
spec 61 5 17794
refl 15764
law 17796
subst 17793 15764 17791 17795 17797
= 17604 42
refl 17602
law 17800
subst 17799 59 64 1758 17801
subst 17790 17791 15764 17798 17802
subst 17789 17602 15764 17803 17610
intro 17804
gen 17805
mp 17777 17788 17806
gen 17807
mp 67 17774 17808
intro 17809
* 6 193
+ 17560 193
= 17811 17812
imp 61 17813
all 17814
+ 17566 0
= 15886 17816
ind 61
= 15890 1
+ 17572 0
= 1 17820
add0 17566
law 17822
refl 17816
law 17824
subst 17821 17816 17566 17823 17825
subst 15299 17566 17816 17826 17580
subst 17819 0 17816 17827 15894
mp 17817 17818 17828
* 168 6
= 17830 1
+ 14010 168
= 17832 1
+ 60 6
+ 69 5
+ 17835 168
= 17836 1
+ 60 5
s 17838
+ 17835 17
s 17840
= 17841 1
+ 17602 1
s 17843
+ 17604 5
s 17845
= 17846 1
+ 17602 193
+ 17604 6
= 17849 16783
refl 17848
law 17851
subst 17850 17602 17560 17613 17852
= 1 17849
addS 17602 1
law 17855
subst 17854 17848 17844 17856 17852
subst 17847 17848 17812 17853 17857
= 17841 193
+ 17835 1
+ 17618 5
= 17860 17861
+ 580 1
+ 17729 5
= 17863 17864
all 17865
spec 29 59 1758
spec 17866 1 17867
spec 17862 5 17868
refl 17839
law 17870
subst 17859 17838 17843 17869 17871
subst 17842 17844 17812 17858 17872
addS 60 5
law 17874
subst 17837 17839 17812 17873 17875
= 17832 16787
subst 17877 58 60 1758 16012
subst 17833 17834 17812 17876 17878
mulS 6 1
law 17880
subst 17831 16010 17812 17879 17881
intro 17882
gen 17883
mp 17815 17829 17884
gen 17885
mp 63 17810 17886
intro 17887
* 51 193
= 17889 193
imp 56 17890
all 17891
* 51 0
= 17893 0
ind 56
mul0 51
law 17896
mp 17894 17895 17897
* 51 6
= 17899 1
+ 55 51
+ 228 51
= 17902 1
+ 55 0
s 17904
+ 228 0
s 17906
= 17907 1
s 55
= 229 193
refl 17909
law 17911
subst 17910 55 1 1758 17912
= 17907 193
add0 55
law 17915
refl 17905
law 17917
subst 17914 17904 55 17916 17918
subst 17908 17909 193 17913 17919
addS 55 0
law 17921
subst 17903 17905 193 17920 17922
mulS 51 1
law 17924
subst 17900 17901 193 17923 17925
intro 17926
gen 17927
mp 17892 17898 17928
mp 57 17888 17929
intro 17930
= 11210 1
+ 17566 1
+ 17572 5
= 17934 1
= 17934 13
refl 17933
law 17937
subst 17936 17566 0 17577 17938
subst 17935 2 1 17546 17939
mulS 1 0
law 17941
subst 17932 17933 1 17940 17942
gen 17943
mp 54 17931 17944
intro 17945
* 0 193
= 17947 0
imp 49 17948
all 17949
* 0 0
= 17951 0
ind 49
mul0 0
law 17954
mp 17952 17953 17955
* 0 6
= 17957 1
+ 48 0
+ 17781 0
= 17960 1
add0 48
law 17962
subst 17961 48 0 1758 17963
mulS 0 1
law 17965
subst 17958 17959 0 17964 17966
intro 17967
gen 17968
mp 17950 17956 17969
mp 50 17946 17970
intro 17971
= 113 25
imp 17973 4683
= 128 8
= 127 5
imp 17975 17976
all 17977
spec 40 17 1758
spec 17978 5 17979
spec 17974 1 17980
= 135 1
= 16841 1
spec 14 5 1994
subst 17983 13 8 17984 1758
subst 17982 42 8 17985 16877
mp 36 17981 17986
intro 17987
gen 17988
gen 17989
gen 17990
mp 47 17972 17991
intro 17992
+ 17 193
= 17994 16781
imp 17995 37
imp 38 17996
all 17997
= 1999 1997
imp 17999 104
ind 38
subst 17530 1997 1 2003 1758
subst 3593 1999 1 18002 16800
intro 18003
mp 18000 18001 18004
= 16837 9
inj 25 8
law 18007
+ 112 6
= 18009 1
subst 18010 16781 9 17763 1758
= 1 18009
addS 17 1
law 18013
refl 17994
law 18015
subst 18012 17994 16837 18014 18016
subst 16839 17994 9 18011 18017
mp 18006 18008 18018
mp 36 1758 18019
intro 18020
intro 18021
gen 18022
mp 17998 18005 18023
gen 18024
gen 18025
mp 41 17993 18026
intro 18027
+ 112 18
= 18029 1
+ 4895 5
= 18031 1
+ 8013 1
+ 17 112
+ 18034 1
= 18035 11907
spec 11117 17 11118
spec 18036 1 18037
= 18031 13
spec 4035 5 4036
refl 19
law 18041
subst 18039 18 8013 18040 18042
subst 18032 18033 31 18038 18043
= 1 18031
+ 4895 1
= 18046 11906
spec 3980 5 3981
spec 18047 1 18048
subst 18045 19 20 18049 18042
subst 18030 19 31 18044 18050
gen 18051
gen 18052
gen 18053
mp 35 18028 18054
intro 18055
+ 17 13
+ 135 17
= 1 18058
spec 3980 1 3981
spec 11116 5 18060
refl 26
law 18062
subst 18059 26 18057 18061 18063
= 18029 113
refl 20
law 18066
subst 18065 8 13 11417 18067
subst 18030 18057 26 18064 18068
subst 18032 20 26 18069 18049
gen 18070
gen 18071
gen 18072
mp 30 18056 18073
intro 18074
+ 18 193
+ 17 16781
= 18076 18077
imp 21 18078
all 18079
+ 8 0
+ 5 1997
= 18081 18082
ind 21
+ 18 0
= 18085 1
= 18 25
= 1 1999
refl 1997
law 18089
subst 18088 1997 1 2003 18090
subst 18087 1 1997 18091 5212
add0 8
law 18093
subst 18086 8 18082 18092 18094
mp 18083 18084 18095
+ 4895 6
= 18097 1
s 19
s 18031
= 18100 1
s 20
s 18029
= 18103 1
+ 17 9
+ 112 298
= 18106 113
= 1 16795
subst 18108 16781 9 17763 16811
refl 18105
law 18110
subst 18107 9 16781 18109 18111
= 1 18106
addS 17 8
law 18114
subst 18113 18105 18102 18115 18111
subst 18104 18105 18077 18112 18116
= 18100 193
refl 18099
law 18119
subst 18118 19 20 1758 18120
subst 18101 18102 18077 18117 18121
addS 18 1
law 18123
subst 18098 18099 18077 18122 18124
intro 18125
gen 18126
mp 18080 18096 18127
gen 18128
gen 18129
mp 24 18075 18130
intro 18131
= 16781 13758
imp 14 18133
all 18134
= 1997 2
ind 14
+ 0 5
= 1 18138
refl 2
law 18140
subst 18139 2 1 17546 18141
subst 17528 1 2 18142 2003
mp 18136 18137 18143
= 298 1
s 13
= 1 13761
spec 11 1 1758
spec 10 5 18148
subst 18147 13758 18146 18149 13807
= 298 193
refl 9
law 18152
subst 18151 8 13 1758 18153
subst 18145 18146 13758 18150 18154
subst 16796 9 13758 18155 17763
intro 18156
gen 18157
mp 18135 18144 18158
gen 18159
mp 16 18132 18160
intro 18161
+ 6 193
s 16781
= 18163 18164
imp 10 18165
all 18166
+ 193 0
= 18168 1998
ind 10
+ 6 0
= 18171 1
subst 16734 1 1997 18091 2015
add0 193
law 18174
subst 18172 193 1998 18173 18175
mp 18169 18170 18176
+ 168 6
= 18178 1
s 7
s 13764
= 18181 1
s 9
s 298
= 18184 193
refl 18183
law 18186
subst 18185 9 16781 18109 18187
= 18181 193
refl 18180
law 18190
subst 18189 7 9 1758 18191
subst 18182 18183 18164 18188 18192
addS 6 1
law 18194
subst 18179 18180 18164 18193 18195
intro 18196
gen 18197
mp 18167 18177 18198
gen 18199
mp 12 18162 18200
intro 18201
+ 0 193
= 18203 193
imp 3 18204
all 18205
+ 0 0
= 18207 0
ind 3
add0 0
law 18210
mp 18208 18209 18211
+ 0 6
= 18213 1
s 2
s 18138
= 18216 193
refl 18215
law 18218
subst 18217 2 1 1758 18219
addS 0 1
law 18221
subst 18214 18215 193 18220 18222
intro 18223
gen 18224
mp 18206 18212 18225
mp 4 18202 18226"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 5
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 7
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 2 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 5 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 5 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 7 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (((((∀ n4 : Nat, (((n2 + n4) = (Nat.succ n0)) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ n7)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))) → False)) → False) → False)) → False))))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n4 + n5) = n0) → False)) → False))) → ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ (Nat.succ n8)) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))) → False)) → False) → False)) → False))))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((n4 + n6) = (Nat.succ n0)) → False)) → False) → (((∀ n6 : Nat, (((n5 + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((n4 + n6) = n2) → False)) → False)))))) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = (Nat.succ n1)) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ n7)) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))) → False)) → False) → False)) → False))))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False))) → ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ (Nat.succ n8)) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))) → False)) → False) → False)) → False))))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((n4 + n6) = (Nat.succ n1)) → False)) → False) → (((∀ n6 : Nat, (((n5 + n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((n4 + n6) = n3) → False)) → False)))))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((n0 + n4) = n1)) → (((∃ n4 : Nat, ((n2 + n4) = (Nat.succ n0))) ∧ ((∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ n7)) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4))))))))) → (∃ n5 : Nat, ((n4 + n5) = n0)))) ∧ (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ (Nat.succ n8)) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5))))))))) → ((∃ n6 : Nat, ((n4 + n6) = (Nat.succ n0))) → ((∃ n6 : Nat, ((n5 + n6) = n0)) → (∃ n6 : Nat, ((n4 + n6) = n2))))))))) → (((∃ n4 : Nat, ((n3 + n4) = (Nat.succ n1))) ∧ ((∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ n7)) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4))))))))) → (∃ n5 : Nat, ((n4 + n5) = n1)))) ∧ (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ (Nat.succ n8)) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5))))))))) → ((∃ n6 : Nat, ((n4 + n6) = (Nat.succ n1))) → ((∃ n6 : Nat, ((n5 + n6) = n1)) → (∃ n6 : Nat, ((n4 + n6) = n3))))))))) → (∃ n4 : Nat, ((n2 + n4) = n3))))))))) :=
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
