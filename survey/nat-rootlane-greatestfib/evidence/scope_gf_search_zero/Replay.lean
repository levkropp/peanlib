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
  peanis_table% "v n1
v n0
+ 0 1
v n2
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
z
s 10
+ 11 1
* 11 0
s 13
= 12 14
imp 15 6
all 16
imp 17 6
* 1 14
+ 19 10
= 3 20
imp 21 6
all 22
imp 23 6
imp 24 6
imp 18 25
imp 26 6
s 11
+ 28 1
* 28 0
s 30
= 29 31
imp 32 6
all 33
imp 34 6
* 1 31
+ 36 11
= 3 37
imp 38 6
all 39
imp 40 6
imp 41 6
imp 35 42
imp 43 6
v n3
s 45
s 46
+ 47 1
v n7
= 48 49
imp 50 6
all 51
imp 52 6
+ 4 1
v n4
* 46 55
s 56
= 54 57
imp 58 6
all 59
imp 60 6
v n5
* 1 57
+ 63 3
= 62 64
imp 65 6
all 66
imp 67 6
imp 68 6
imp 61 69
imp 70 6
s 0
+ 72 1
* 47 55
s 74
= 73 75
imp 76 6
all 77
imp 78 6
* 1 75
+ 80 0
= 62 81
imp 82 6
all 83
imp 84 6
imp 85 6
imp 79 86
imp 87 6
+ 3 0
s 89
+ 90 1
s 47
* 92 55
s 93
= 91 94
imp 95 6
all 96
imp 97 6
* 1 94
+ 99 89
= 62 100
imp 101 6
all 102
imp 103 6
imp 104 6
imp 98 105
imp 106 6
imp 88 107
imp 71 108
imp 53 109
all 110
all 111
all 112
+ 46 1
s 55
* 115 0
s 116
= 114 117
imp 118 6
all 119
imp 120 6
* 1 117
+ 122 45
= 3 123
imp 124 6
all 125
imp 126 6
imp 127 6
imp 121 128
imp 129 6
imp 130 6
imp 113 131
imp 132 6
imp 133 6
imp 44 134
imp 135 6
imp 136 6
imp 27 137
imp 138 6
imp 139 6
all 140
imp 141 6
imp 142 6
all 143
imp 144 6
= 2 45
imp 146 6
all 147
imp 148 6
imp 145 149
all 150
+ 3 1
= 152 115
imp 153 6
all 154
imp 155 6
= 2 55
imp 157 6
all 158
imp 159 6
= 152 45
imp 161 6
all 162
imp 163 6
imp 160 164
imp 156 165
imp 145 166
all 167
all 168
imp 169 6
imp 151 170
imp 171 6
imp 172 6
imp 9 173
imp 174 6
= 1 10
= 0 10
imp 176 177
imp 177 176
imp 179 6
imp 178 180
imp 181 6
imp 175 182
all 183
all 184"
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
= 8 0
imp 216 89
all 217
imp 218 89
imp 219 191
all 220
imp 173 108
all 222
all 223
+ 51 1
= 225 6
imp 226 89
all 227
imp 228 89
all 229
* 51 5
s 231
= 225 232
imp 233 89
all 234
imp 235 89
* 1 232
+ 237 0
= 17 238
imp 239 89
all 240
imp 241 89
imp 242 89
imp 236 243
imp 244 89
s 51
+ 246 1
* 246 5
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
s 112
s 263
+ 264 1
= 265 51
imp 266 89
all 267
imp 268 89
* 263 127
s 270
= 169 271
imp 272 89
all 273
imp 274 89
v n5
* 1 271
+ 277 17
= 276 278
imp 279 89
all 280
imp 281 89
imp 282 89
imp 275 283
imp 284 89
* 264 127
s 286
= 7 287
imp 288 89
all 289
imp 290 89
* 1 287
+ 292 5
= 276 293
imp 294 89
all 295
imp 296 89
imp 297 89
imp 291 298
imp 299 89
s 18
+ 301 1
s 264
* 303 127
s 304
= 302 305
imp 306 89
all 307
imp 308 89
* 1 305
+ 310 18
= 276 311
imp 312 89
all 313
imp 314 89
imp 315 89
imp 309 316
imp 317 89
imp 300 318
imp 285 319
imp 269 320
all 321
all 322
all 323
imp 262 89
imp 324 325
imp 326 89
imp 327 89
imp 262 328
imp 329 89
imp 330 89
imp 245 331
imp 332 89
imp 333 89
all 334
imp 335 89
imp 336 89
all 337
imp 338 89
= 265 0
imp 340 89
all 341
imp 342 89
imp 343 320
all 344
all 345
all 346
imp 245 89
imp 347 348
imp 349 89
imp 350 89
imp 262 351
imp 352 89
imp 353 89
imp 245 354
imp 355 89
imp 356 89
all 357
imp 358 89
imp 359 89
all 360
imp 361 89
= 7 263
imp 363 89
all 364
imp 365 89
* 263 1
+ 367 5
= 368 17
imp 369 89
all 370
imp 371 89
imp 372 89
imp 366 373
imp 374 89
imp 375 89
all 376
imp 377 89
all 378
all 379
* 168 112
s 381
= 7 382
imp 383 89
all 384
imp 385 89
* 382 1
+ 387 5
= 388 127
imp 389 89
all 390
imp 391 89
imp 392 89
imp 386 393
imp 394 89
* 1 382
+ 396 5
= 127 397
imp 398 89
all 399
imp 400 89
imp 401 89
imp 386 402
imp 403 89
imp 395 404
all 405
all 406
all 407
all 408
imp 404 89
all 410
imp 411 89
all 412
all 413
all 414
= 225 17
imp 416 89
all 417
imp 418 89
= 225 5
imp 420 89
all 421
imp 422 89
= 225 69
imp 424 89
all 425
imp 426 89
imp 423 427
imp 419 428
all 429
all 430
* 112 1
= 432 17
imp 433 89
all 434
imp 435 89
= 432 69
imp 437 89
all 438
imp 439 89
imp 436 440
all 441
all 442
all 443
= 25 69
imp 445 89
all 446
imp 447 89
imp 423 448
all 449
all 450
= 8 112
imp 452 89
all 453
imp 454 89
= 59 17
imp 456 89
all 457
imp 458 89
imp 455 459
imp 423 460
all 461
imp 121 89
imp 462 463
imp 464 89
imp 465 89
imp 423 466
imp 467 89
imp 468 89
all 469
imp 470 89
all 471
all 472
imp 423 197
all 474
* 5 5
* 5 476
s 477
= 58 478
imp 479 89
all 480
imp 481 89
imp 423 482
all 483
* 112 17
* 485 59
* 148 70
= 486 487
all 488
all 489
all 490
all 491
= 225 127
imp 493 89
all 494
imp 495 89
= 8 127
imp 497 89
all 498
imp 499 89
= 59 276
imp 501 89
all 502
imp 503 89
imp 500 504
imp 423 505
all 506
= 25 112
imp 508 89
all 509
imp 510 89
= 7 17
imp 512 89
all 513
imp 514 89
* 168 276
s 516
* 517 5
* 263 276
s 519
* 520 1
s 521
= 518 522
imp 523 89
all 524
imp 525 89
imp 526 89
all 527
imp 528 89
imp 515 529
imp 511 530
imp 507 531
imp 496 532
all 533
all 534
all 535
all 536
s 70
* 5 538
+ 539 1
* 17 540
s 541
s 69
* 543 538
= 542 544
all 545
all 546
all 547
= 59 112
imp 549 89
all 550
imp 551 89
imp 204 552
imp 423 553
all 554
= 7 112
imp 556 89
all 557
imp 558 89
* 6 127
s 560
* 561 1
* 271 17
s 563
= 562 564
imp 565 89
all 566
imp 567 89
imp 559 568
all 569
imp 570 89
all 571
imp 572 89
imp 555 573
imp 419 574
all 575
all 576
s 367
+ 485 5
* 578 579
+ 17 580
* 1 579
+ 582 17
* 583 263
+ 584 5
= 581 585
all 586
all 587
all 588
all 589
* 271 1
= 591 5
imp 592 89
all 593
imp 594 89
+ 276 5
= 596 278
imp 597 89
all 598
imp 599 89
imp 600 89
imp 275 601
imp 602 89
imp 595 603
imp 285 604
all 605
all 606
all 607
all 608
all 609
= 225 112
imp 611 89
all 612
imp 613 89
= 59 127
imp 615 89
all 616
imp 617 89
imp 455 618
imp 423 619
all 620
= 5 278
imp 622 89
all 623
imp 624 89
imp 625 89
imp 275 626
imp 627 89
= 169 276
imp 629 89
all 630
imp 631 89
v n6
* 168 633
s 634
= 7 635
imp 636 89
all 637
imp 638 89
v n7
* 1 635
+ 641 5
= 640 642
imp 643 89
all 644
imp 645 89
imp 646 89
imp 639 647
imp 648 89
= 112 642
imp 650 89
all 651
imp 652 89
imp 653 89
imp 639 654
imp 655 89
imp 649 656
imp 632 657
all 658
all 659
imp 660 89
imp 628 661
imp 662 89
imp 663 89
all 664
imp 665 89
imp 455 666
imp 621 667
imp 614 668
all 669
all 670
all 671
all 672
imp 404 500
all 674
all 675
all 676
all 677
imp 200 515
all 679
all 680
s 127
+ 682 1
s 276
= 683 684
imp 685 89
all 686
imp 687 89
* 682 5
+ 689 112
= 690 276
* 682 1
+ 692 17
= 693 276
imp 694 204
imp 691 695
imp 688 696
all 697
all 698
all 699
all 700
all 701
all 702
= 169 263
imp 704 89
all 705
imp 706 89
+ 367 17
= 708 127
imp 709 89
all 710
imp 711 89
imp 712 89
imp 707 713
imp 714 89
= 368 127
imp 716 89
all 717
imp 718 89
imp 719 89
imp 366 720
imp 721 89
imp 722 104
imp 715 723
all 724
all 725
all 726
all 727
imp 404 395
all 729
all 730
all 731
all 732
= 7 271
imp 734 89
all 735
imp 736 89
+ 277 5
= 276 738
imp 739 89
all 740
imp 741 89
imp 742 89
imp 737 743
imp 744 89
imp 745 104
imp 285 746
all 747
all 748
all 749
all 750
all 751
= 128 5
imp 753 89
all 754
imp 755 89
* 168 127
s 757
= 7 758
imp 759 89
all 760
imp 761 89
* 1 758
+ 763 5
= 112 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 762 769
imp 770 89
imp 649 771
imp 632 772
all 773
all 774
imp 775 89
all 776
imp 777 89
imp 756 778
imp 462 779
imp 423 780
all 781
all 782
all 783
all 784
+ 263 1
s 689
= 786 787
imp 788 89
all 789
imp 790 89
* 1 787
+ 792 112
= 17 793
imp 794 89
all 795
imp 796 89
imp 797 89
imp 791 798
imp 799 89
= 169 633
imp 801 89
all 802
imp 803 89
* 168 640
s 805
= 7 806
imp 807 89
all 808
imp 809 89
v n8
* 1 806
+ 812 5
= 811 813
imp 814 89
all 815
imp 816 89
imp 817 89
imp 810 818
imp 819 89
imp 820 404
imp 804 821
all 822
all 823
imp 824 89
imp 800 825
imp 826 89
imp 827 89
all 828
imp 829 89
imp 830 89
all 831
imp 832 89
all 833
all 834
all 835
all 836
* 168 811
s 838
= 7 839
imp 840 89
all 841
imp 842 89
v n9
* 1 839
+ 845 5
= 844 846
imp 847 89
all 848
imp 849 89
imp 850 89
imp 843 851
imp 852 89
imp 853 649
imp 632 854
all 855
all 856
= 169 112
imp 858 89
all 859
imp 860 89
= 276 764
imp 862 89
all 863
imp 864 89
imp 865 89
imp 762 866
imp 867 89
imp 868 649
imp 861 869
imp 857 870
all 871
all 872
all 873
all 874
all 875
all 876
all 877
s 640
= 265 879
imp 880 89
all 881
imp 882 89
imp 883 320
all 884
all 885
all 886
s 682
* 888 5
s 889
= 786 890
imp 891 89
all 892
imp 893 89
* 1 890
+ 895 112
= 17 896
imp 897 89
all 898
imp 899 89
imp 900 89
imp 894 901
imp 902 89
imp 903 89
imp 887 904
imp 905 89
imp 906 89
imp 262 907
imp 908 89
imp 909 89
imp 245 910
imp 911 89
imp 912 89
all 913
imp 914 89
imp 915 89
all 916
imp 917 89
= 265 811
imp 919 89
all 920
imp 921 89
imp 922 320
all 923
all 924
all 925
* 684 5
s 927
= 786 928
imp 929 89
all 930
imp 931 89
* 1 928
+ 933 112
= 17 934
imp 935 89
all 936
imp 937 89
imp 938 89
imp 932 939
imp 940 89
imp 941 89
imp 926 942
imp 943 89
imp 944 89
imp 262 945
imp 946 89
imp 947 89
imp 245 948
imp 949 89
imp 950 89
all 951
imp 952 89
imp 953 89
all 954
imp 955 89
s 811
s 957
= 265 958
imp 959 89
all 960
imp 961 89
imp 962 320
all 963
all 964
all 965
+ 112 127
s 967
+ 968 1
s 684
s 970
* 971 5
s 972
= 969 973
imp 974 89
all 975
imp 976 89
* 1 973
+ 978 967
= 17 979
imp 980 89
all 981
imp 982 89
imp 983 89
imp 977 984
imp 985 89
imp 986 89
imp 966 987
imp 988 89
imp 989 89
imp 262 990
imp 991 89
imp 992 89
imp 245 993
imp 994 89
imp 995 89
all 996
imp 997 89
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 956 1002
imp 1003 89
imp 1004 89
all 1005
imp 1006 89
imp 918 1007
all 1008
all 1009
imp 918 89
all 1011
imp 1012 89
all 1013
= 265 640
imp 1015 89
all 1016
imp 1017 89
imp 1018 320
all 1019
all 1020
all 1021
imp 800 89
imp 1022 1023
imp 1024 89
imp 1025 89
imp 262 1026
imp 1027 89
imp 1028 89
imp 245 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
all 1040
= 786 249
imp 1042 89
all 1043
imp 1044 89
+ 254 112
= 17 1046
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 1045 1051
imp 1052 89
imp 1053 89
imp 324 1054
imp 1055 89
imp 1056 89
imp 262 1057
imp 1058 89
imp 1059 89
imp 245 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
all 1066
imp 1067 89
= 1 51
imp 1068 1069
all 1070
= 786 232
imp 1072 89
all 1073
imp 1074 89
+ 237 112
= 17 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
imp 1075 1081
imp 1082 89
imp 1083 89
imp 347 1084
imp 1085 89
imp 1086 89
imp 262 1087
imp 1088 89
imp 1089 89
imp 245 1090
imp 1091 89
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
all 1096
imp 1097 89
imp 1098 191
all 1099
s 879
= 265 1101
imp 1102 89
all 1103
imp 1104 89
imp 1105 320
all 1106
all 1107
all 1108
s 888
* 1110 5
s 1111
= 786 1112
imp 1113 89
all 1114
imp 1115 89
* 1 1112
+ 1117 112
= 17 1118
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
imp 1116 1123
imp 1124 89
imp 1125 89
imp 1109 1126
imp 1127 89
imp 1128 89
imp 262 1129
imp 1130 89
imp 1131 89
imp 245 1132
imp 1133 89
imp 1134 89
all 1135
imp 1136 89
imp 1137 89
all 1138
imp 1139 89
= 265 844
imp 1141 89
all 1142
imp 1143 89
imp 1144 320
all 1145
all 1146
all 1147
s 633
* 1149 5
s 1150
= 683 1151
imp 1152 89
all 1153
imp 1154 89
* 1 1151
+ 1156 127
= 17 1157
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
imp 1155 1162
imp 1163 89
imp 1164 89
imp 1148 1165
imp 1166 89
imp 1167 89
imp 262 1168
imp 1169 89
imp 1170 89
imp 245 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
s 844
= 265 1180
imp 1181 89
all 1182
imp 1183 89
imp 1184 320
all 1185
all 1186
all 1187
s 1149
* 1189 5
s 1190
= 786 1191
imp 1192 89
all 1193
imp 1194 89
* 1 1191
+ 1196 112
= 17 1197
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
imp 1195 1202
imp 1203 89
imp 1204 89
imp 1188 1205
imp 1206 89
imp 1207 89
imp 262 1208
imp 1209 89
imp 1210 89
imp 245 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
= 17 8
imp 1220 89
imp 1219 1221
imp 1222 89
imp 1223 89
imp 1179 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1140 1232
all 1233
all 1234
= 683 928
imp 1236 89
all 1237
imp 1238 89
+ 933 127
= 17 1240
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
imp 1239 1245
imp 1246 89
imp 1247 89
imp 926 1248
imp 1249 89
imp 1250 89
imp 262 1251
imp 1252 89
imp 1253 89
imp 245 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
imp 956 104
imp 1262 1263
all 1264
all 1265
= 265 957
imp 1267 89
all 1268
imp 1269 89
imp 1270 320
all 1271
all 1272
all 1273
* 970 5
s 1275
= 683 1276
imp 1277 89
all 1278
imp 1279 89
* 1 1276
+ 1281 127
= 17 1282
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
imp 1280 1287
imp 1288 89
imp 1289 89
imp 1274 1290
imp 1291 89
imp 1292 89
imp 262 1293
imp 1294 89
imp 1295 89
imp 245 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
= 786 1276
imp 1305 89
all 1306
imp 1307 89
+ 1281 112
= 17 1309
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
imp 1308 1314
imp 1315 89
imp 1316 89
imp 1274 1317
imp 1318 89
imp 1319 89
imp 262 1320
imp 1321 89
imp 1322 89
imp 245 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
all 1329
imp 1330 89
imp 1331 104
imp 1304 1332
all 1333
all 1334
imp 1335 89
imp 1266 1336
imp 1337 89
all 1338
all 1266
+ 127 112
s 1341
+ 1342 1
= 1343 973
imp 1344 89
all 1345
imp 1346 89
+ 978 1341
= 17 1348
imp 1349 89
all 1350
imp 1351 89
imp 1352 89
imp 1347 1353
imp 1354 89
imp 1355 89
imp 966 1356
imp 1357 89
imp 1358 89
imp 262 1359
imp 1360 89
imp 1361 89
imp 245 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
all 1368
imp 1369 89
imp 1331 1370
imp 1262 1371
all 1372
all 1373
all 1374
+ 684 1
= 1376 1151
imp 1377 89
all 1378
imp 1379 89
+ 1156 276
= 17 1381
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
imp 1380 1386
imp 1387 89
imp 1388 89
imp 1148 1389
imp 1390 89
imp 1391 89
imp 262 1392
imp 1393 89
imp 1394 89
imp 245 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
= 683 1191
imp 1404 89
all 1405
imp 1406 89
+ 1196 127
= 17 1408
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
imp 1407 1413
imp 1414 89
imp 1415 89
imp 1188 1416
imp 1417 89
imp 1418 89
imp 262 1419
imp 1420 89
imp 1421 89
imp 245 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
s 1180
= 265 1431
imp 1432 89
all 1433
imp 1434 89
imp 1435 320
all 1436
all 1437
all 1438
s 1189
* 1440 5
s 1441
= 786 1442
imp 1443 89
all 1444
imp 1445 89
* 1 1442
+ 1447 112
= 17 1448
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
imp 1446 1453
imp 1454 89
imp 1455 89
imp 1439 1456
imp 1457 89
imp 1458 89
imp 262 1459
imp 1460 89
imp 1461 89
imp 245 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
= 1 18
imp 1470 1471
imp 1430 1472
imp 1403 1473
all 1474
all 1475
all 1476
all 1477
imp 1331 108
imp 1262 1479
all 1480
all 1481
all 1482
imp 918 423
all 1484
all 1485
imp 1037 423
imp 419 1487
all 1488
all 1489
imp 1037 455
all 1491
= 786 5
imp 1493 89
all 1494
imp 1495 89
imp 918 1496
all 1497
imp 1498 89
imp 1492 1499
imp 1500 89
= 5 0
imp 191 1502
imp 1502 191
imp 1504 89
imp 1503 1505
imp 1506 89
imp 1501 1507
all 1508
all 1509
= 683 112
imp 1511 89
all 1512
imp 1513 89
s 133
+ 1515 1
= 1516 135
imp 1517 89
all 1518
imp 1519 89
imp 108 1520
imp 1514 1521
all 1522
all 1523
all 1524
all 1525
= 247 112
imp 1527 89
all 1528
imp 1529 89
imp 1331 186
imp 1262 1531
imp 1530 1532
all 1533
all 1534
all 1535
+ 5 51
= 25 1537
imp 1538 89
all 1539
imp 1540 89
imp 1037 1541
all 1542
all 1543
= 8 168
imp 1545 89
all 1546
imp 1547 89
= 25 682
imp 1549 89
all 1550
imp 1551 89
imp 500 511
imp 1552 1553
imp 1037 1554
all 1555
all 1556
imp 1557 89
imp 1492 1558
imp 1559 89
imp 1560 89
imp 1548 1561
imp 1562 89
imp 1563 1501
all 1564
all 1565
imp 1037 500
all 1567
= 683 5
imp 1569 89
all 1570
imp 1571 89
imp 918 1572
all 1573
imp 1574 89
imp 1568 1575
imp 1576 89
= 17 0
imp 191 1578
imp 1578 191
imp 1580 89
imp 1579 1581
imp 1582 89
imp 1577 1583
hyp
spec 1509 5 1585
spec 1584 1 1586
= 8 263
imp 1588 89
all 1589
imp 1590 89
= 25 684
imp 1592 89
all 1593
imp 1594 89
= 8 276
imp 1596 89
all 1597
imp 1598 89
imp 1599 511
imp 1595 1600
imp 1037 1601
all 1602
all 1603
imp 1604 89
imp 1568 1605
imp 1606 89
imp 1607 89
imp 1591 1608
imp 1609 89
imp 1610 1577
spec 1565 5 1585
spec 1611 1 1612
mp 1563 1613 1585
mp 1501 1587 1614
intro 1615
gen 1616
gen 1617
intro 1618
mp 1560 1585 1585
intro 1620
intro 1621
mp 1562 1585 1622
intro 1623
dne 1624
mp 1492 1585 1585
intro 1626
intro 1627
mp 1559 1625 1628
intro 1629
dne 1630
mp 1492 1585 1631
imp 455 89
spec 680 1 1585
spec 679 17 1634
= 169 17
imp 1636 89
all 1637
imp 1638 89
spec 181 5 1585
= 786 682
imp 1641 89
all 1642
imp 1643 89
= 786 112
imp 1645 89
all 1646
imp 1647 89
imp 500 1648
imp 1644 1649
imp 1331 1650
= 25 127
imp 1652 89
all 1653
imp 1654 89
imp 1599 1655
imp 1595 1656
imp 1037 1657
all 1658
imp 956 500
all 1660
all 1659
imp 1662 89
imp 1661 1663
= 25 263
imp 1665 89
all 1666
imp 1667 89
imp 1664 89
imp 1669 89
imp 1668 1670
mp 1669 1585 1585
intro 1672
intro 1673
mp 1671 1585 1674
intro 1675
dne 1676
mp 1662 1585 1585
intro 1678
intro 1679
mp 1664 1677 1680
intro 1681
dne 1682
spec 1659 6 1683
spec 1651 1 1684
mp 918 1685 1585
= 786 168
imp 1687 89
all 1688
imp 1689 89
imp 186 1496
imp 1690 1691
= 683 17
imp 1693 89
all 1694
imp 1695 89
imp 108 1572
imp 1696 1697
all 1698
spec 125 6 1585
spec 1699 193 1700
spec 1692 168 1701
= 169 168
imp 1703 89
all 1704
imp 1705 89
= 786 263
imp 1707 89
all 1708
imp 1709 89
imp 1496 1496
imp 1710 1711
spec 1699 6 1700
spec 1712 193 1713
= 6 6
= 168 1
imp 1716 1496
spec 110 6 1585
spec 1717 6 1718
refl 6
law 1720
mp 1715 1719 1721
mp 1706 1714 1722
+ 1537 1
= 1724 6
imp 1725 89
all 1726
imp 1727 89
= 169 1537
imp 1729 89
all 1730
imp 1731 89
+ 17 51
= 786 1733
imp 1734 89
all 1735
imp 1736 89
+ 1733 1
= 1738 5
imp 1739 89
all 1740
imp 1741 89
imp 1742 1496
imp 1737 1743
+ 1 51
spec 1699 1745 1700
spec 1744 193 1746
= 786 1537
imp 1748 89
all 1749
imp 1750 89
imp 1331 1751
spec 1543 6 1585
spec 1752 1 1753
mp 918 1754 1585
mp 1732 1747 1755
= 1745 193
= 1537 1
imp 1758 1742
spec 110 1745 1585
spec 1759 193 1760
= 1 6
= 6 1
spec 15 1 1585
spec 14 51 1764
= 1 1537
+ 1 0
s 1767
+ 5 0
s 1769
= 1770 193
add0 1
law 1772
refl 1768
law 1774
subst 1771 1767 1 1773 1775
addS 1 0
law 1777
subst 1758 1768 193 1776 1778
refl 1745
law 1780
subst 1766 1745 193 1779 1781
subst 1763 1745 225 1765 1782
refl 193
law 1784
subst 1762 193 225 1783 1785
subst 1758 225 193 1786 1765
mp 1757 1761 1787
mp 1728 1756 1788
mp 173 1723 1789
mp 173 1702 1790
spec 175 1 1585
spec 174 17 1792
mp 455 1793 1585
mp 366 1791 1794
mp 707 1686 1795
mp 455 1796 1585
mp 1639 1640 1797
intro 1798
mp 1633 1635 1799
intro 1800
gen 1801
mp 1498 1632 1802
intro 1803
intro 1804
gen 1805
gen 1806
mp 1566 1619 1807
intro 1808
imp 918 1732
all 1810
imp 1543 1811
all 1812
= 2 1537
imp 1814 89
all 1815
imp 1816 89
imp 1098 1817
all 1818
ind 1543
spec 97 1745 1585
intro 1821
gen 1822
mp 1819 1820 1823
subst 1766 1745 225 1765 1781
subst 1763 225 1745 1825 1783
= 786 6
imp 1827 89
all 1828
imp 1829 89
imp 121 1830
spec 175 5 1585
spec 1831 1 1832
= 25 51
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
imp 956 89
all 1839
spec 1040 5 1585
= 1724 17
imp 1842 89
all 1843
imp 1844 89
= 113 1537
imp 1846 89
all 1847
imp 1848 89
= 128 1733
imp 1850 89
all 1851
imp 1852 89
imp 1742 756
imp 1853 1854
+ 276 1
= 1856 17
imp 1857 89
all 1858
imp 1859 89
= 1856 5
imp 1861 89
all 1862
imp 1863 89
imp 108 1864
imp 1860 1865
all 1866
spec 125 17 1585
spec 1867 1745 1868
spec 1855 5 1869
= 786 1151
imp 1871 89
all 1872
imp 1873 89
+ 1156 112
= 17 1875
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
imp 1874 1880
imp 1881 89
imp 1882 89
imp 1148 1883
imp 1884 89
imp 1885 89
imp 262 1886
imp 1887 89
imp 1888 89
imp 245 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
= 128 1537
imp 1898 89
all 1899
imp 1900 89
imp 1897 1901
spec 1902 1 1585
mp 956 1903 1585
mp 1849 1870 1904
= 247 127
imp 1906 89
all 1907
imp 1908 89
imp 1219 186
imp 1179 1910
imp 1909 1911
= 247 276
imp 1913 89
all 1914
imp 1915 89
v n10
= 265 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 320
all 1922
all 1923
all 1924
* 879 5
s 1926
= 683 1927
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
imp 1925 1941
imp 1942 89
imp 1943 89
imp 262 1944
imp 1945 89
imp 1946 89
imp 245 1947
imp 1948 89
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
s 1917
= 265 1956
imp 1957 89
all 1958
imp 1959 89
imp 1960 320
all 1961
all 1962
all 1963
* 1101 5
s 1965
= 786 1966
imp 1967 89
all 1968
imp 1969 89
* 1 1966
+ 1971 112
= 17 1972
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
imp 1970 1977
imp 1978 89
imp 1979 89
imp 1964 1980
imp 1981 89
imp 1982 89
imp 262 1983
imp 1984 89
imp 1985 89
imp 245 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1994 186
imp 1955 1995
imp 1916 1996
all 1997
spec 1535 17 1585
spec 1998 1 1999
spec 1912 5 2000
= 113 51
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
imp 756 89
= 7 127
imp 2008 89
all 2009
imp 2010 89
imp 2007 2011
spec 680 17 1585
spec 2012 51 2013
mp 2006 2014 1585
mp 1530 2001 2015
mp 956 2016 1585
mp 1304 2017 1585
subst 455 193 1745 1826 2018
mp 1845 1905 2019
mp 117 1585 2020
intro 2021
gen 2022
mp 1840 1841 2023
intro 2024
dne 2025
mp 108 1585 2026
intro 2027
imp 423 121
imp 2005 2029
= 128 17
imp 2031 89
all 2032
imp 2033 89
imp 108 756
imp 2034 2035
all 2036
spec 125 5 1585
spec 2037 51 2038
spec 2030 1 2039
mp 1837 2040 1585
= 225 168
imp 2042 89
all 2043
imp 2044 89
= 225 263
imp 2046 89
all 2047
imp 2048 89
imp 1331 423
imp 2049 2050
spec 1489 6 1585
spec 2051 1 2052
spec 229 5 1585
mp 2045 2053 2054
mp 918 2055 1585
mp 423 2041 2056
mp 108 1585 2057
intro 2058
mp 1838 2028 2059
intro 2060
dne 2061
mp 108 1833 2062
subst 1496 193 1745 1826 2063
intro 2064
gen 2065
intro 2066
gen 2067
mp 1813 1824 2068
mp 1544 1809 2069
intro 2070
= 112 193
imp 2072 89
all 2073
spec 474 17 1585
= 225 246
imp 2076 89
all 2077
imp 2078 89
= 247 5
imp 2080 89
all 2081
imp 2082 89
imp 2083 423
imp 2079 2084
imp 108 423
imp 419 2086
all 2087
spec 125 51 1585
spec 2088 246 2089
spec 2085 17 2090
spec 102 51 1585
mp 2079 2091 2092
mp 1530 2093 1585
mp 614 2075 2094
= 786 17
imp 2096 89
all 2097
imp 2098 89
spec 1040 1 1585
+ 0 127
s 2101
+ 2102 1
= 2103 112
imp 2104 89
all 2105
imp 2106 89
= 683 2102
imp 2108 89
all 2109
imp 2110 89
+ 0 276
s 2112
= 1376 2113
imp 2114 89
all 2115
imp 2116 89
+ 2113 1
= 2118 5
imp 2119 89
all 2120
imp 2121 89
= 1376 5
imp 2123 89
all 2124
imp 2125 89
imp 2122 2126
imp 2117 2127
+ 1149 1
= 2129 17
imp 2130 89
all 2131
imp 2132 89
= 2129 5
imp 2134 89
all 2135
imp 2136 89
imp 108 2137
imp 2133 2138
all 2139
+ 0 112
s 2141
spec 125 263 1585
spec 2140 2142 2143
spec 2128 17 2144
= 263 2142
= 682 1
imp 2147 2126
spec 110 263 1585
spec 2148 2142 2149
+ 51 112
= 1 2102
= 2102 1
+ 112 51
+ 1 127
= 128 2155
spec 15 112 1585
spec 2156 51 2157
+ 127 51
= 1 2159
= 2159 1
+ 112 0
s 2162
+ 127 0
s 2164
= 2165 193
add0 112
law 2167
refl 2163
law 2169
subst 2166 2162 112 2168 2170
addS 112 0
law 2172
subst 2161 2163 263 2171 2173
refl 2154
law 2175
subst 2160 2154 263 2174 2176
= 2102 193
spec 3 112 1585
refl 2142
law 2180
subst 2178 2141 112 2179 2181
subst 2153 263 2154 2177 2182
subst 2153 2154 2151 2158 2183
subst 2152 2142 2151 2184 2181
subst 2147 2154 2151 2158 2177
subst 2147 2151 2142 2185 2186
mp 2146 2150 2187
mp 2111 2145 2188
+ 5 127
+ 2190 1
= 2191 112
imp 2192 89
all 2193
imp 2194 89
= 2103 2190
imp 2196 89
all 2197
imp 2198 89
+ 17 276
= 2118 2200
imp 2201 89
all 2202
imp 2203 89
+ 2200 1
= 2205 5
imp 2206 89
all 2207
imp 2208 89
imp 2209 2122
imp 2204 2210
+ 0 633
s 2212
+ 2213 1
= 2214 17
imp 2215 89
all 2216
imp 2217 89
= 2214 5
imp 2219 89
all 2220
imp 2221 89
imp 108 2222
imp 2218 2223
all 2224
+ 1 112
spec 125 2142 1585
spec 2225 2226 2227
spec 2211 17 2228
= 128 127
imp 2230 89
all 2231
imp 2232 89
= 2118 18
imp 2234 89
all 2235
imp 2236 89
imp 1864 2237
imp 419 2238
+ 0 17
s 2240
+ 2241 1
= 2242 135
imp 2243 89
all 2244
imp 2245 89
imp 108 2246
imp 614 2247
all 2248
all 2249
spec 1525 0 1585
spec 2250 1 2251
spec 2249 112 2252
spec 2239 112 2253
imp 956 423
imp 614 2255
spec 1489 5 1585
spec 2256 1 2257
= 247 168
imp 2259 89
all 2260
imp 2261 89
= 247 6
imp 2263 89
all 2264
imp 2265 89
imp 2266 423
spec 223 51 1585
spec 2267 5 2268
subst 2083 127 6 1585 1585
mp 2262 2269 2270
mp 419 2258 2271
mp 1037 2272 1585
mp 423 2254 2273
spec 92 112 1585
mp 2233 2274 2275
mp 2199 2229 2276
= 2226 17
= 2190 1
imp 2279 2209
spec 110 2226 1585
spec 2280 17 2281
= 1 112
= 1376 1112
imp 2284 89
all 2285
imp 2286 89
+ 1117 276
= 17 2288
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
imp 2287 2293
imp 2294 89
imp 2295 89
imp 1109 2296
imp 2297 89
imp 2298 89
imp 262 2299
imp 2300 89
imp 2301 89
imp 245 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
= 2129 890
imp 2311 89
all 2312
imp 2313 89
+ 895 633
= 17 2315
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
imp 2314 2320
imp 2321 89
imp 2322 89
imp 887 2323
imp 2324 89
imp 2325 89
imp 262 2326
imp 2327 89
imp 2328 89
imp 245 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
+ 879 1
= 2338 1276
imp 2339 89
all 2340
imp 2341 89
+ 1281 640
= 17 2343
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
imp 2342 2348
imp 2349 89
imp 2350 89
imp 1274 2351
imp 2352 89
imp 2353 89
imp 262 2354
imp 2355 89
imp 2356 89
imp 245 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
= 786 973
imp 2366 89
all 2367
imp 2368 89
+ 978 112
= 17 2370
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
imp 2369 2375
imp 2376 89
imp 2377 89
imp 966 2378
imp 2379 89
imp 2380 89
imp 262 2381
imp 2382 89
imp 2383 89
imp 245 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
= 1 2190
imp 2392 2393
imp 2365 2394
imp 1262 2395
= 1376 1927
imp 2397 89
all 2398
imp 2399 89
+ 1932 276
= 17 2401
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
imp 2400 2406
imp 2407 89
imp 2408 89
imp 1925 2409
imp 2410 89
imp 2411 89
imp 262 2412
imp 2413 89
imp 2414 89
imp 245 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
= 683 1966
imp 2424 89
all 2425
imp 2426 89
+ 1971 127
= 17 2428
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 2427 2433
imp 2434 89
imp 2435 89
imp 1964 2436
imp 2437 89
imp 2438 89
imp 262 2439
imp 2440 89
imp 2441 89
imp 245 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
s 1956
= 265 2451
imp 2452 89
all 2453
imp 2454 89
imp 2455 320
all 2456
all 2457
all 2458
s 1101
* 2460 5
s 2461
= 786 2462
imp 2463 89
all 2464
imp 2465 89
* 1 2462
+ 2467 112
= 17 2468
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
imp 2466 2473
imp 2474 89
imp 2475 89
imp 2459 2476
imp 2477 89
imp 2478 89
imp 262 2479
imp 2480 89
imp 2481 89
imp 245 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2490 1471
imp 2450 2491
imp 2423 2492
all 2493
all 2494
spec 1477 5 1585
spec 2495 1 2496
spec 1475 112 2497
spec 2396 17 2498
mp 1037 2499 1585
= 265 633
imp 2501 89
all 2502
imp 2503 89
imp 2504 320
all 2505
all 2506
all 2507
* 263 5
s 2509
= 2338 2510
imp 2511 89
all 2512
imp 2513 89
* 1 2510
+ 2515 640
= 17 2516
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
imp 2514 2521
imp 2522 89
imp 2523 89
imp 2508 2524
imp 2525 89
imp 2526 89
imp 262 2527
imp 2528 89
imp 2529 89
imp 245 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
subst 2538 127 6 1585 1585
mp 2337 2500 2539
= 2129 2510
imp 2541 89
all 2542
imp 2543 89
+ 2515 633
= 17 2545
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
imp 2544 2550
imp 2551 89
imp 2552 89
imp 2508 2553
imp 2554 89
imp 2555 89
imp 262 2556
imp 2557 89
imp 2558 89
imp 245 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
s 6
= 684 193
refl 682
law 2570
subst 2569 127 6 1585 2571
subst 2567 682 2568 2572 1585
mp 2310 2540 2573
refl 17
law 2575
subst 2283 17 2226 2574 2576
mp 2278 2282 2577
mp 2195 2277 2578
mp 2107 2189 2579
mp 1514 1585 2580
intro 2581
gen 2582
mp 1039 2100 2583
intro 2584
dne 2585
mp 2099 1585 2586
intro 2587
gen 2588
mp 2074 2095 2589
intro 2590
dne 2591
intro 2592
intro 2593
intro 2594
gen 2595
gen 2596
gen 2597
mp 1536 2071 2598
intro 2599
+ 682 17
+ 2601 1
= 2602 135
imp 2603 89
all 2604
imp 2605 89
= 1516 2601
imp 2607 89
all 2608
imp 2609 89
+ 276 112
s 2611
+ 2612 1
+ 684 112
= 2613 2614
imp 2615 89
all 2616
imp 2617 89
+ 2614 1
= 2619 5
imp 2620 89
all 2621
imp 2622 89
= 2613 5
imp 2624 89
all 2625
imp 2626 89
imp 2623 2627
imp 2618 2628
+ 633 127
s 2630
+ 2631 1
= 2632 17
imp 2633 89
all 2634
imp 2635 89
= 2632 5
imp 2637 89
all 2638
imp 2639 89
imp 108 2640
imp 2636 2641
all 2642
+ 263 5
s 135
spec 125 2645 1585
spec 2643 2644 2646
spec 2629 25 2647
= 2645 2644
= 1515 1
imp 2650 2627
spec 110 2645 1585
spec 2651 2644 2652
= 1 2601
s 128
= 683 2655
spec 11 112 1585
spec 2656 5 2657
refl 2644
law 2659
subst 2654 2644 2645 2658 2660
mp 2649 2653 2661
mp 2610 2648 2662
= 1376 127
imp 2664 89
all 2665
imp 2666 89
+ 127 5
= 2619 2668
imp 2669 89
all 2670
imp 2671 89
imp 121 2672
imp 2667 2673
= 2129 276
imp 2675 89
all 2676
imp 2677 89
+ 1149 17
+ 2679 1
= 2680 596
imp 2681 89
all 2682
imp 2683 89
imp 108 2684
imp 2678 2685
all 2686
= 2338 112
imp 2688 89
all 2689
imp 2690 89
+ 879 17
+ 2692 1
= 2693 135
imp 2694 89
all 2695
imp 2696 89
imp 108 2697
imp 2691 2698
all 2699
all 2700
spec 144 263 1585
spec 2701 17 2702
spec 2687 5 2703
spec 2674 1 2704
mp 1514 2705 1585
mp 108 2706 1585
mp 2606 2663 2707
intro 2708
intro 2709
gen 2710
gen 2711
gen 2712
gen 2713
mp 1526 2600 2714
intro 2715
= 25 0
imp 2717 89
all 2718
imp 2719 89
spec 220 5 1585
= 169 51
imp 2722 89
all 2723
imp 2724 89
imp 1830 121
spec 223 5 1585
spec 2726 0 2727
= 265 1149
imp 2729 89
all 2730
imp 2731 89
imp 2732 320
all 2733
all 2734
all 2735
* 264 5
s 2737
= 247 2738
imp 2739 89
all 2740
imp 2741 89
* 1 2738
+ 2743 51
= 17 2744
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
imp 2742 2749
imp 2750 89
imp 2751 89
imp 2736 2752
imp 2753 89
imp 2754 89
imp 262 2755
imp 2756 89
imp 2757 89
imp 245 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
mp 1498 1585 1585
intro 2767
intro 2768
mp 1500 1585 2769
intro 2770
dne 2771
spec 1497 51 2772
= 247 2510
imp 2774 89
all 2775
imp 2776 89
+ 2515 51
= 17 2778
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
imp 2777 2783
imp 2784 89
imp 2785 89
imp 2508 2786
imp 2787 89
imp 2788 89
imp 262 2789
imp 2790 89
imp 2791 89
imp 245 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
= 51 193
= 1 5
refl 1
law 2803
subst 2802 1 0 1585 2804
refl 51
law 2806
subst 2801 0 1 2805 2807
subst 2800 51 193 2808 1585
mp 2766 2773 2809
mp 2725 2728 2810
mp 2720 2721 2811
intro 2812
mp 1503 1585 2813
= 225 0
imp 2815 89
all 2816
imp 2817 89
spec 181 0 1585
spec 2088 1 2089
spec 2087 0 2820
= 0 5
imp 2822 89
= 2 17
imp 2824 89
all 2825
imp 2826 89
= 0 1
imp 2828 89
imp 2829 423
imp 97 2830
spec 210 0 1585
spec 2831 5 2832
spec 97 5 1585
mp 2827 2833 2834
refl 0
law 2836
subst 191 0 5 1585 2837
mp 1502 1585 2838
intro 2839
mp 2823 2835 2840
mp 419 2258 2841
mp 1037 2842 1585
mp 423 2821 2843
imp 1331 1572
all 2845
imp 2846 89
imp 1661 2847
mp 1661 1585 1585
intro 2849
intro 2850
mp 2848 1585 2851
intro 2852
dne 2853
spec 1660 1 2854
mp 1037 2855 1585
subst 108 17 0 1585 2856
mp 219 2844 2857
mp 2818 2819 2858
mp 89 1585 2859
intro 2860
gen 2861
mp 1039 2100 2862
intro 2863
dne 2864
intro 2865
dne 2866
intro 2867
mp 1504 2814 2868
intro 2869
intro 2870
gen 2871
gen 2872
mp 1510 2716 2873
intro 2874
= 17 193
imp 2876 89
all 2877
spec 474 5 1585
mp 419 2879 1585
= 683 2738
imp 2881 89
all 2882
imp 2883 89
+ 2743 127
= 17 2885
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
imp 2884 2890
imp 2891 89
imp 2892 89
imp 2736 2893
imp 2894 89
imp 2895 89
imp 262 2896
imp 2897 89
imp 2898 89
imp 245 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
spec 1485 1 1585
spec 1484 5 2908
= 1376 2510
imp 2910 89
all 2911
imp 2912 89
+ 2515 276
= 17 2914
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
imp 2913 2919
imp 2920 89
imp 2921 89
imp 2508 2922
imp 2923 89
imp 2924 89
imp 262 2925
imp 2926 89
imp 2927 89
imp 245 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
subst 2936 17 193 1585 1585
mp 2907 2909 2937
mp 419 1585 2938
intro 2939
gen 2940
mp 2878 2880 2941
intro 2942
dne 2943
intro 2944
intro 2945
gen 2946
gen 2947
mp 1490 2875 2948
intro 2949
imp 1140 423
all 2951
imp 1485 2952
all 2953
imp 1068 423
all 2955
ind 1485
spec 1070 1 1585
mp 1068 2958 1585
subst 2802 1 51 2959 2804
spec 92 51 1585
subst 423 51 1 2960 2961
intro 2962
gen 2963
mp 2956 2957 2964
imp 1331 89
all 2966
spec 1040 6 1585
spec 2087 5 2820
imp 1219 423
spec 2970 1 1585
mp 1331 2971 1585
mp 423 2969 2972
= 683 973
imp 2974 89
all 2975
imp 2976 89
+ 978 127
= 17 2978
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
imp 2977 2983
imp 2984 89
imp 2985 89
imp 966 2986
imp 2987 89
imp 2988 89
imp 262 2989
imp 2990 89
imp 2991 89
imp 245 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 1470 108
imp 1430 3001
imp 2490 108
imp 2450 3003
all 3004
spec 1482 168 1585
spec 3005 1 3006
spec 3002 5 3007
mp 1331 3008 1585
mp 3000 3009 1585
mp 204 2973 3010
mp 419 1585 3011
intro 3012
gen 3013
mp 2967 2968 3014
intro 3015
dne 3016
intro 3017
gen 3018
intro 3019
gen 3020
mp 2954 2965 3021
mp 1486 2950 3022
intro 3023
imp 1578 89
spec 198 17 1585
mp 3025 3026 1585
spec 130 1 1585
= 2668 1
spec 2156 1 2157
subst 3029 2226 17 2577 3030
mp 114 3028 3031
intro 3032
mp 132 1585 3033
intro 3034
gen 3035
mp 1039 2100 3036
intro 3037
dne 3038
mp 117 1585 3039
intro 3040
gen 3041
mp 2074 3027 3042
intro 3043
dne 3044
mp 108 1585 3045
intro 3046
= 1 17
= 683 232
imp 3049 89
all 3050
imp 3051 89
+ 237 127
= 17 3053
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
imp 3052 3058
imp 3059 89
imp 3060 89
imp 347 3061
imp 3062 89
imp 3063 89
imp 262 3064
imp 3065 89
imp 3066 89
imp 245 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
spec 1099 5 1585
subst 2936 17 0 1585 1585
mp 3075 3076 3077
refl 5
law 3079
subst 3048 5 0 3078 3080
spec 97 1 1585
subst 204 0 5 3081 3082
mp 108 1585 3083
intro 3084
mp 3025 3047 3085
intro 3086
dne 3087
intro 3088
intro 3089
gen 3090
gen 3091
gen 3092
mp 1483 3024 3093
intro 3094
+ 276 127
s 3096
+ 3097 1
= 3098 1442
imp 3099 89
all 3100
imp 3101 89
+ 1447 3096
= 17 3103
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
imp 3102 3108
imp 3109 89
imp 3110 89
imp 1439 3111
imp 3112 89
imp 3113 89
imp 262 3114
imp 3115 89
imp 3116 89
imp 245 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
= 683 2462
imp 3126 89
all 3127
imp 3128 89
+ 2467 127
= 17 3130
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
imp 3129 3135
imp 3136 89
imp 3137 89
imp 2459 3138
imp 3139 89
imp 3140 89
imp 262 3141
imp 3142 89
imp 3143 89
imp 245 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
imp 2490 104
imp 3152 3153
v n11
s 3155
s 3156
= 265 3157
imp 3158 89
all 3159
imp 3160 89
imp 3161 320
all 3162
all 3163
all 3164
s 958
* 3166 5
s 3167
= 683 3168
imp 3169 89
all 3170
imp 3171 89
* 1 3168
+ 3173 127
= 17 3174
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
imp 3172 3179
imp 3180 89
imp 3181 89
imp 3165 3182
imp 3183 89
imp 3184 89
imp 262 3185
imp 3186 89
imp 3187 89
imp 245 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
= 786 3168
imp 3197 89
all 3198
imp 3199 89
+ 3173 112
= 17 3201
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
imp 3200 3206
imp 3207 89
imp 3208 89
imp 3165 3209
imp 3210 89
imp 3211 89
imp 262 3212
imp 3213 89
imp 3214 89
imp 245 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3223 104
imp 3196 3224
all 3225
spec 1266 264 1585
spec 3226 1 3227
spec 3154 18 3228
mp 1470 3229 1585
= 2129 1927
imp 3231 89
all 3232
imp 3233 89
+ 1932 633
= 17 3235
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
imp 3234 3240
imp 3241 89
imp 3242 89
imp 1925 3243
imp 3244 89
imp 3245 89
imp 262 3246
imp 3247 89
imp 3248 89
imp 245 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
+ 633 112
s 3258
+ 3259 1
= 3260 2462
imp 3261 89
all 3262
imp 3263 89
+ 2467 3258
= 17 3265
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
imp 3264 3270
imp 3271 89
imp 3272 89
imp 2459 3273
imp 3274 89
imp 3275 89
imp 262 3276
imp 3277 89
imp 3278 89
imp 245 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 1994 3287
imp 3257 3288
= 265 3155
imp 3290 89
all 3291
imp 3292 89
imp 3293 320
all 3294
all 3295
all 3296
* 957 5
s 3298
= 683 3299
imp 3300 89
all 3301
imp 3302 89
* 1 3299
+ 3304 127
= 17 3305
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
imp 3303 3310
imp 3311 89
imp 3312 89
imp 3297 3313
imp 3314 89
imp 3315 89
imp 262 3316
imp 3317 89
imp 3318 89
imp 245 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
= 265 3156
imp 3328 89
all 3329
imp 3330 89
imp 3331 320
all 3332
all 3333
all 3334
* 958 5
s 3336
= 786 3337
imp 3338 89
all 3339
imp 3340 89
* 1 3337
+ 3342 112
= 17 3343
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
imp 3341 3348
imp 3349 89
imp 3350 89
imp 3335 3351
imp 3352 89
imp 3353 89
imp 262 3354
imp 3355 89
imp 3356 89
imp 245 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
= 1343 3168
imp 3366 89
all 3367
imp 3368 89
+ 3173 1341
= 17 3370
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
imp 3369 3375
imp 3376 89
imp 3377 89
imp 3165 3378
imp 3379 89
imp 3380 89
imp 262 3381
imp 3382 89
imp 3383 89
imp 245 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3365 3392
imp 3327 3393
all 3394
spec 1374 112 1585
spec 3395 17 3396
spec 3289 5 3397
mp 1403 3398 1585
mp 1430 3399 1585
mp 3125 3230 3400
intro 3401
intro 3402
intro 3403
gen 3404
gen 3405
gen 3406
gen 3407
mp 1478 3095 3408
intro 3409
= 969 1442
imp 3411 89
all 3412
imp 3413 89
+ 1447 967
= 17 3415
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
imp 3414 3420
imp 3421 89
imp 3422 89
imp 1439 3423
imp 3424 89
imp 3425 89
imp 262 3426
imp 3427 89
imp 3428 89
imp 245 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
imp 1897 3438
imp 3439 89
imp 3440 89
all 3441
= 786 1927
imp 3443 89
all 3444
imp 3445 89
+ 1932 112
= 17 3447
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
imp 3446 3452
imp 3453 89
imp 3454 89
imp 1925 3455
imp 3456 89
imp 3457 89
imp 262 3458
imp 3459 89
imp 3460 89
imp 245 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
= 969 2462
imp 3470 89
all 3471
imp 3472 89
+ 2467 967
= 17 3474
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
imp 3473 3479
imp 3480 89
imp 3481 89
imp 2459 3482
imp 3483 89
imp 3484 89
imp 262 3485
imp 3486 89
imp 3487 89
imp 245 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
imp 3469 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 1219 3502
spec 1009 17 1585
spec 3503 1 3504
mp 1331 3505 1585
+ 112 276
s 3507
+ 3508 1
= 3509 2462
imp 3510 89
all 3511
imp 3512 89
+ 2467 3507
= 17 3514
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 3513 3519
imp 3520 89
imp 3521 89
imp 2459 3522
imp 3523 89
imp 3524 89
imp 262 3525
imp 3526 89
imp 3527 89
imp 245 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 3469 104
imp 1955 3537
= 786 3299
imp 3539 89
all 3540
imp 3541 89
+ 3304 112
= 17 3543
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
imp 3542 3548
imp 3549 89
imp 3550 89
imp 3297 3551
imp 3552 89
imp 3553 89
imp 262 3554
imp 3555 89
imp 3556 89
imp 245 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 3565 104
imp 3327 3566
all 3567
spec 1266 112 1585
spec 3568 1 3569
spec 3538 17 3570
mp 1897 1585 1585
intro 3572
intro 3573
mp 3439 1585 3574
intro 3575
dne 3576
mp 1897 3571 3577
mp 1403 3578 1585
mp 3437 1585 1585
intro 3580
intro 3581
mp 3439 1585 3582
intro 3583
dne 3584
subst 3536 1 17 3579 3585
mp 3125 1585 3586
intro 3587
gen 3588
mp 3442 3506 3589
intro 3590
dne 3591
intro 3592
intro 3593
gen 3594
gen 3595
gen 3596
mp 1375 3410 3597
intro 3598
spec 1338 1 1585
mp 1266 1585 1585
intro 3601
intro 3602
mp 1337 3600 3603
intro 3604
dne 3605
gen 3606
mp 1340 3599 3607
intro 3608
imp 2392 104
imp 3000 3610
all 3611
all 3612
imp 3613 89
imp 1335 3614
imp 3615 89
imp 1338 3616
all 3617
imp 1098 104
imp 3075 3619
all 3620
all 3621
= 683 249
imp 3623 89
all 3624
imp 3625 89
+ 254 127
= 17 3627
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
imp 3626 3632
imp 3633 89
imp 3634 89
imp 324 3635
imp 3636 89
imp 3637 89
imp 262 3638
imp 3639 89
imp 3640 89
imp 245 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 1068 104
imp 3649 3650
all 3651
all 3652
imp 3653 89
imp 3622 3654
imp 3655 89
ind 1338
= 17 1
spec 1099 1 1585
mp 1098 3659 1585
subst 2802 1 0 3660 2804
mp 3075 3076 1585
subst 3658 0 1 3661 3662
intro 3663
intro 3664
gen 3665
gen 3666
mp 3622 1585 3667
spec 1070 5 1585
mp 3649 3669 1585
subst 3658 51 1 2960 3670
intro 3671
intro 3672
gen 3673
gen 3674
mp 3653 3668 3675
intro 3676
mp 3656 3657 3677
mp 1335 1585 1585
intro 3679
intro 3680
mp 1337 1585 3681
intro 3682
dne 3683
mp 1335 1585 3684
= 112 8
imp 3686 89
imp 1994 3687
imp 3688 89
imp 3689 89
imp 1955 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
all 3696
imp 3365 1221
imp 3698 89
imp 3699 89
imp 3327 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 1470 3708
spec 1234 17 1585
spec 3709 5 3710
mp 3000 3711 1585
= 112 17
v n12
= 265 3714
imp 3715 89
all 3716
imp 3717 89
imp 3718 320
all 3719
all 3720
all 3721
* 1180 5
s 3723
= 683 3724
imp 3725 89
all 3726
imp 3727 89
* 1 3724
+ 3729 127
= 17 3730
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
imp 3728 3735
imp 3736 89
imp 3737 89
imp 3722 3738
imp 3739 89
imp 3740 89
imp 262 3741
imp 3742 89
imp 3743 89
imp 245 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
s 3714
= 265 3753
imp 3754 89
all 3755
imp 3756 89
imp 3757 320
all 3758
all 3759
all 3760
* 1431 5
s 3762
= 786 3763
imp 3764 89
all 3765
imp 3766 89
* 1 3763
+ 3768 112
= 17 3769
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
imp 3767 3774
imp 3775 89
imp 3776 89
imp 3761 3777
imp 3778 89
imp 3779 89
imp 262 3780
imp 3781 89
imp 3782 89
imp 245 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
= 127 8
imp 3792 89
imp 3791 3793
imp 3794 89
imp 3795 89
imp 3752 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
all 3802
= 1376 2462
imp 3804 89
all 3805
imp 3806 89
+ 2467 276
= 17 3808
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
imp 3807 3813
imp 3814 89
imp 3815 89
imp 2459 3816
imp 3817 89
imp 3818 89
imp 262 3819
imp 3820 89
imp 3821 89
imp 245 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
v n13
= 265 3831
imp 3832 89
all 3833
imp 3834 89
imp 3835 320
all 3836
all 3837
all 3838
* 1956 5
s 3840
= 683 3841
imp 3842 89
all 3843
imp 3844 89
* 1 3841
+ 3846 127
= 17 3847
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
imp 3845 3852
imp 3853 89
imp 3854 89
imp 3839 3855
imp 3856 89
imp 3857 89
imp 262 3858
imp 3859 89
imp 3860 89
imp 245 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
s 3831
= 265 3870
imp 3871 89
all 3872
imp 3873 89
imp 3874 320
all 3875
all 3876
all 3877
* 2451 5
s 3879
= 786 3880
imp 3881 89
all 3882
imp 3883 89
* 1 3880
+ 3885 112
= 17 3886
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
imp 3884 3891
imp 3892 89
imp 3893 89
imp 3878 3894
imp 3895 89
imp 3896 89
imp 262 3897
imp 3898 89
imp 3899 89
imp 245 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
imp 3908 1221
imp 3909 89
imp 3910 89
imp 3869 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 3223 3919
spec 1234 127 1585
spec 3920 17 3921
mp 3830 3922 1585
= 127 112
= 276 127
= 633 1
+ 112 17
= 1341 1
= 1 276
refl 127
law 3930
subst 3929 127 8 1585 3931
= 2226 18
= 1 127
= 2129 3724
imp 3935 89
all 3936
imp 3937 89
+ 3729 633
= 17 3939
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
imp 3938 3944
imp 3945 89
imp 3946 89
imp 3722 3947
imp 3948 89
imp 3949 89
imp 262 3950
imp 3951 89
imp 3952 89
imp 245 3953
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
= 2338 3841
imp 3962 89
all 3963
imp 3964 89
+ 3846 640
= 17 3966
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
imp 3965 3971
imp 3972 89
imp 3973 89
imp 3839 3974
imp 3975 89
imp 3976 89
imp 262 3977
imp 3978 89
imp 3979 89
imp 245 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
= 786 3841
imp 3989 89
all 3990
imp 3991 89
+ 3846 112
= 17 3993
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
imp 3992 3998
imp 3999 89
imp 4000 89
imp 3839 4001
imp 4002 89
imp 4003 89
imp 262 4004
imp 4005 89
imp 4006 89
imp 245 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
= 127 1
imp 4015 4016
imp 3988 4017
v n14
= 265 4019
imp 4020 89
all 4021
imp 4022 89
imp 4023 320
all 4024
all 4025
all 4026
* 3156 5
s 4028
= 683 4029
imp 4030 89
all 4031
imp 4032 89
* 1 4029
+ 4034 127
= 17 4035
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
imp 4033 4040
imp 4041 89
imp 4042 89
imp 4027 4043
imp 4044 89
imp 4045 89
imp 262 4046
imp 4047 89
imp 4048 89
imp 245 4049
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
= 786 4029
imp 4058 89
all 4059
imp 4060 89
+ 4034 112
= 17 4062
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
imp 4061 4067
imp 4068 89
imp 4069 89
imp 4027 4070
imp 4071 89
imp 4072 89
imp 262 4073
imp 4074 89
imp 4075 89
imp 245 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 104
imp 4057 4085
all 4086
all 4087
s 4019
= 265 4089
imp 4090 89
all 4091
imp 4092 89
imp 4093 320
all 4094
all 4095
all 4096
* 3157 5
s 4098
= 683 4099
imp 4100 89
all 4101
imp 4102 89
* 1 4099
+ 4104 127
= 17 4105
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
imp 4103 4110
imp 4111 89
imp 4112 89
imp 4097 4113
imp 4114 89
imp 4115 89
imp 262 4116
imp 4117 89
imp 4118 89
imp 245 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
= 786 4099
imp 4128 89
all 4129
imp 4130 89
+ 4104 112
= 17 4132
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
imp 4131 4137
imp 4138 89
imp 4139 89
imp 4097 4140
imp 4141 89
imp 4142 89
imp 262 4143
imp 4144 89
imp 4145 89
imp 245 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 4154 104
imp 4127 4155
all 4156
all 4157
imp 4158 89
imp 4088 4159
mp 4088 1585 1585
intro 4161
intro 4162
mp 4160 1585 4163
intro 4164
dne 4165
spec 4087 112 4166
spec 4018 5 4167
mp 3961 4168 1585
mp 3752 4169 1585
refl 112
law 4171
subst 3934 112 5 4170 4172
= 25 18
= 1376 3763
imp 4175 89
all 4176
imp 4177 89
+ 3768 276
= 17 4179
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
imp 4178 4184
imp 4185 89
imp 4186 89
imp 3761 4187
imp 4188 89
imp 4189 89
imp 262 4190
imp 4191 89
imp 4192 89
imp 245 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
= 2129 3880
imp 4202 89
all 4203
imp 4204 89
+ 3885 633
= 17 4206
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
imp 4205 4211
imp 4212 89
imp 4213 89
imp 3878 4214
imp 4215 89
imp 4216 89
imp 262 4217
imp 4218 89
imp 4219 89
imp 245 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
= 112 1
imp 3908 4229
imp 4228 4230
mp 4158 1585 1585
intro 4232
intro 4233
mp 4160 1585 4234
intro 4235
dne 4236
spec 4157 17 4237
spec 4231 1 4238
mp 4201 4239 1585
mp 3791 4240 1585
subst 2283 17 1 4241 2576
refl 8
law 4243
subst 4174 1 17 4242 4244
subst 3933 5 112 4173 4245
subst 3928 8 127 3932 4246
subst 3926 3927 127 4247 1585
intro 4248
mp 3792 1585 1585
intro 4250
intro 4251
mp 3794 1585 4252
intro 4253
dne 4254
mp 3792 4249 4255
intro 4256
mp 3791 1585 1585
intro 4258
intro 4259
mp 3794 1585 4260
intro 4261
dne 4262
mp 3791 4257 4263
intro 4264
mp 3795 1585 1585
intro 4266
intro 4267
mp 3797 1585 4268
intro 4269
dne 4270
mp 3795 4265 4271
intro 4272
mp 3752 1585 1585
intro 4274
intro 4275
mp 3797 1585 4276
intro 4277
dne 4278
mp 3752 4273 4279
intro 4280
mp 3798 4281 1585
mp 3925 1585 4282
intro 4283
gen 4284
mp 3800 1585 4285
intro 4286
dne 4287
mp 3924 1585 4288
intro 4289
gen 4290
mp 3803 3923 4291
intro 4292
dne 4293
intro 4294
mp 3686 1585 1585
intro 4296
intro 4297
mp 3688 1585 4298
intro 4299
dne 4300
mp 3686 4295 4301
intro 4302
mp 1994 1585 1585
intro 4304
intro 4305
mp 3688 1585 4306
intro 4307
dne 4308
mp 1994 4303 4309
intro 4310
mp 3689 1585 1585
intro 4312
intro 4313
mp 3691 1585 4314
intro 4315
dne 4316
mp 3689 4311 4317
intro 4318
mp 1955 1585 1585
intro 4320
intro 4321
mp 3691 1585 4322
intro 4323
dne 4324
mp 1955 4319 4325
intro 4326
mp 3692 4327 1585
mp 3713 1585 4328
intro 4329
gen 4330
mp 3694 1585 4331
intro 4332
dne 4333
mp 37 1585 4334
intro 4335
gen 4336
mp 3697 3712 4337
intro 4338
dne 4339
intro 4340
intro 4341
gen 4342
gen 4343
mp 3613 3685 4344
intro 4345
intro 4346
gen 4347
mp 3618 3678 4348
mp 1339 3609 4349
intro 4350
imp 3697 89
imp 3365 3793
imp 4353 89
imp 4354 89
imp 3327 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
* 684 17
s 4364
= 7 4365
imp 4366 89
all 4367
imp 4368 89
* 1 4365
+ 4370 5
= 112 4371
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
imp 4369 4376
imp 4377 89
imp 4378 89
all 4379
= 276 397
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
imp 386 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
all 4390
spec 414 5 1585
spec 4391 1 4392
spec 412 112 4393
= 276 8
imp 4395 89
imp 3791 4396
imp 4397 89
imp 4398 89
imp 3752 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
* 1189 112
s 4408
= 7 4409
imp 4410 89
all 4411
imp 4412 89
* 1 4409
+ 4414 5
= 127 4415
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
imp 4413 4420
imp 4421 89
imp 4422 89
all 4423
imp 868 89
all 4425
imp 4426 89
= 633 397
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
imp 386 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
all 4437
spec 414 17 1585
spec 4438 5 4439
spec 4427 682 4440
= 633 8
imp 4442 89
imp 3908 4443
imp 4444 89
imp 4445 89
imp 3869 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
= 1376 3724
imp 4455 89
all 4456
imp 4457 89
+ 3729 276
= 17 4459
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
imp 4458 4464
imp 4465 89
imp 4466 89
imp 3722 4467
imp 4468 89
imp 4469 89
imp 262 4470
imp 4471 89
imp 4472 89
imp 245 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
= 276 25
imp 4482 89
imp 3791 4483
imp 4484 89
imp 4485 89
imp 4481 4486
imp 4487 89
imp 4488 89
all 4489
imp 4490 89
spec 4452 5 1585
spec 4489 1 1585
= 276 238
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
imp 236 4498
imp 4499 89
= 276 255
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
imp 253 4505
imp 4506 89
= 811 278
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
imp 275 4512
imp 4513 89
= 811 293
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
imp 291 4519
imp 4520 89
= 811 311
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
imp 309 4526
imp 4527 89
imp 4521 4528
imp 4514 4529
imp 1921 4530
all 4531
all 4532
all 4533
= 276 3447
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
imp 3446 4539
imp 4540 89
imp 4541 89
imp 4534 4542
imp 4543 89
imp 4544 89
imp 4507 4545
imp 4546 89
imp 4547 89
imp 4500 4548
imp 4549 89
imp 4550 89
all 4551
imp 4552 89
spec 3325 112 1585
* 51 112
s 4555
= 225 4556
imp 4557 89
all 4558
imp 4559 89
* 1 4556
+ 4561 0
= 127 4562
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
imp 4560 4567
imp 4568 89
* 246 112
s 4570
= 247 4571
imp 4572 89
all 4573
imp 4574 89
* 1 4571
+ 4576 51
= 127 4577
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
imp 4575 4582
imp 4583 89
* 263 633
s 4585
= 169 4586
imp 4587 89
all 4588
imp 4589 89
* 1 4586
+ 4591 17
= 640 4592
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
imp 4590 4597
imp 4598 89
* 264 633
s 4600
= 7 4601
imp 4602 89
all 4603
imp 4604 89
* 1 4601
+ 4606 5
= 640 4607
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
imp 4605 4612
imp 4613 89
* 303 633
s 4615
= 302 4616
imp 4617 89
all 4618
imp 4619 89
* 1 4616
+ 4621 18
= 640 4622
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
imp 4620 4627
imp 4628 89
imp 4614 4629
imp 4599 4630
imp 1144 4631
all 4632
all 4633
all 4634
* 1149 112
s 4636
= 169 4637
imp 4638 89
all 4639
imp 4640 89
* 1 4637
+ 4642 17
= 127 4643
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
imp 4641 4648
imp 4649 89
imp 4650 89
imp 4635 4651
imp 4652 89
imp 4653 89
imp 4584 4654
imp 4655 89
imp 4656 89
imp 4569 4657
imp 4658 89
spec 4551 17 1585
mp 4569 1585 1585
mp 4584 1585 1585
+ 888 1
= 4663 2451
imp 4664 89
all 4665
imp 4666 89
* 682 640
s 4668
= 786 4669
imp 4670 89
all 4671
imp 4672 89
* 1 4669
+ 4674 112
= 811 4675
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
imp 4673 4680
imp 4681 89
* 888 640
s 4683
= 7 4684
imp 4685 89
all 4686
imp 4687 89
* 1 4684
+ 4689 5
= 811 4690
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
imp 4688 4695
imp 4696 89
+ 2645 1
* 1110 640
s 4699
= 4698 4700
imp 4701 89
all 4702
imp 4703 89
* 1 4700
+ 4705 135
= 811 4706
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
imp 4704 4711
imp 4712 89
imp 4697 4713
imp 4682 4714
imp 4667 4715
+ 970 1
= 4717 3157
imp 4718 89
all 4719
imp 4720 89
* 684 811
s 4722
= 169 4723
imp 4724 89
all 4725
imp 4726 89
* 1 4723
+ 4728 17
= 844 4729
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
imp 4727 4734
imp 4735 89
* 970 811
s 4737
= 7 4738
imp 4739 89
all 4740
imp 4741 89
* 1 4738
+ 4743 5
= 844 4744
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
imp 4742 4749
imp 4750 89
* 971 811
s 4752
= 302 4753
imp 4754 89
all 4755
imp 4756 89
* 1 4753
+ 4758 18
= 844 4759
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
imp 4757 4764
imp 4765 89
imp 4751 4766
imp 4736 4767
imp 4721 4768
all 4769
s 3753
= 265 4771
imp 4772 89
all 4773
imp 4774 89
* 263 844
s 4776
= 169 4777
imp 4778 89
all 4779
imp 4780 89
* 1 4777
+ 4782 17
= 1917 4783
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
imp 4781 4788
imp 4789 89
* 264 844
s 4791
= 7 4792
imp 4793 89
all 4794
imp 4795 89
* 1 4792
+ 4797 5
= 1917 4798
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
imp 4796 4803
imp 4804 89
* 303 844
s 4806
= 302 4807
imp 4808 89
all 4809
imp 4810 89
* 1 4807
+ 4812 18
= 1917 4813
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
imp 4811 4818
imp 4819 89
imp 4805 4820
imp 4790 4821
imp 4775 4822
all 4823
all 4824
spec 4825 17 1585
spec 4770 5 4826
spec 4716 1 4827
+ 844 1
= 4829 1431
imp 4830 89
all 4831
imp 4832 89
= 4663 1917
imp 4834 89
all 4835
imp 4836 89
+ 1917 1
= 4838 5
imp 4839 89
all 4840
imp 4841 89
= 4663 5
imp 4843 89
all 4844
imp 4845 89
imp 4842 4846
imp 4837 4847
= 4717 17
imp 4849 89
all 4850
imp 4851 89
= 4717 5
imp 4853 89
all 4854
imp 4855 89
imp 108 4856
imp 4852 4857
all 4858
s 168
spec 125 4860 1585
spec 4859 811 4861
spec 4848 958 4862
mp 1144 4863 1585
+ 1180 1
= 4865 1431
imp 4866 89
all 4867
imp 4868 89
= 4829 1180
imp 4870 89
all 4871
imp 4872 89
= 4838 1956
imp 4874 89
all 4875
imp 4876 89
+ 1956 1
= 4878 5
imp 4879 89
all 4880
imp 4881 89
imp 4882 4842
imp 4877 4883
+ 3155 1
= 4885 17
imp 4886 89
all 4887
imp 4888 89
= 4885 5
imp 4890 89
all 4891
imp 4892 89
imp 108 4893
imp 4889 4894
all 4895
spec 125 811 1585
spec 4896 957 4897
spec 4884 958 4898
spec 102 811 1585
mp 4873 4899 4900
= 4865 1180
imp 4902 89
all 4903
imp 4904 89
= 4878 1956
imp 4906 89
all 4907
imp 4908 89
imp 4882 4882
imp 4909 4910
+ 3156 1
= 4912 17
imp 4913 89
all 4914
imp 4915 89
= 4912 5
imp 4917 89
all 4918
imp 4919 89
imp 108 4920
imp 4916 4921
all 4922
spec 125 957 1585
spec 4923 957 4924
spec 4911 958 4925
spec 92 957 1585
mp 4905 4926 4927
spec 102 957 1585
mp 4869 4928 4929
mp 4869 4901 4930
mp 4833 4864 4931
mp 1435 4828 4932
mp 4599 4933 1585
mp 4614 4934 1585
intro 4935
intro 4936
intro 4937
gen 4938
gen 4939
gen 4940
mp 4635 1585 4941
mp 4650 4942 1585
intro 4943
mp 4653 4662 4944
intro 4945
mp 4656 4661 4946
intro 4947
mp 4659 4660 4948
intro 4949
mp 4553 4554 4950
intro 4951
mp 3327 1585 4952
imp 1960 4530
all 4954
all 4955
all 4956
= 169 1966
imp 4958 89
all 4959
imp 4960 89
+ 1971 17
= 276 4962
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
imp 4961 4967
imp 4968 89
imp 4969 89
imp 4957 4970
imp 4971 89
imp 4972 89
imp 4507 4973
imp 4974 89
imp 4975 89
imp 4500 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
spec 3363 112 1585
imp 1184 4631
all 4983
all 4984
all 4985
imp 4986 4423
imp 4987 89
imp 4988 89
imp 4584 4989
imp 4990 89
imp 4991 89
imp 4569 4992
imp 4993 89
spec 4979 17 1585
= 4663 1956
imp 4996 89
all 4997
imp 4998 89
imp 4882 4846
imp 4999 5000
spec 4859 957 4861
spec 5001 958 5002
mp 1184 5003 1585
mp 4869 5004 4929
mp 1435 4828 5005
mp 4599 5006 1585
mp 4614 5007 1585
intro 5008
intro 5009
intro 5010
gen 5011
gen 5012
gen 5013
mp 4986 1585 5014
mp 4422 5015 1585
intro 5016
mp 4988 4662 5017
intro 5018
mp 4991 4661 5019
intro 5020
mp 4994 4995 5021
intro 5022
mp 4981 4982 5023
intro 5024
mp 3365 1585 5025
* 1440 112
s 5027
= 302 5028
imp 5029 89
all 5030
imp 5031 89
* 1 5028
+ 5033 18
= 127 5034
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
imp 5032 5039
imp 5040 89
= 1376 5028
imp 5042 89
all 5043
imp 5044 89
+ 5033 276
= 127 5046
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
imp 5045 5051
imp 5052 89
* 2460 127
s 5054
= 2129 5055
imp 5056 89
all 5057
imp 5058 89
* 1 5055
+ 5060 633
= 276 5061
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
imp 5059 5066
imp 5067 89
= 7 5055
imp 5069 89
all 5070
imp 5071 89
+ 5060 5
= 276 5073
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
imp 5072 5078
imp 5079 89
= 276 1
imp 5080 5081
imp 5068 5082
* 3166 276
s 5084
= 169 5085
imp 5086 89
all 5087
imp 5088 89
* 1 5085
+ 5090 17
= 633 5091
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
imp 5089 5096
imp 5097 89
= 7 5085
imp 5099 89
all 5100
imp 5101 89
+ 5090 5
= 633 5103
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
imp 5102 5108
imp 5109 89
imp 5110 104
imp 5098 5111
all 5112
= 7 4586
imp 5114 89
all 5115
imp 5116 89
+ 4591 5
= 640 5118
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
imp 5117 5123
imp 5124 89
imp 5125 104
imp 4599 5126
all 5127
all 5128
= 811 738
imp 5130 89
all 5131
imp 5132 89
imp 5133 89
imp 737 5134
imp 5135 89
imp 5136 104
imp 4514 5137
all 5138
all 5139
all 5140
spec 751 112 1585
spec 5141 17 5142
spec 5129 970 5143
spec 5113 127 5144
spec 5083 8 5145
mp 5053 5146 1585
+ 1189 1
= 5148 1189
imp 5149 89
all 5150
imp 5151 89
+ 1101 1
= 5153 1101
imp 5154 89
all 5155
imp 5156 89
* 879 127
s 5158
= 786 5159
imp 5160 89
all 5161
imp 5162 89
* 1 5159
+ 5164 112
= 276 5165
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
imp 5163 5170
imp 5171 89
* 1101 127
s 5173
= 7 5174
imp 5175 89
all 5176
imp 5177 89
* 1 5174
+ 5179 5
= 276 5180
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
imp 5178 5185
imp 5186 89
= 4698 5055
imp 5188 89
all 5189
imp 5190 89
+ 5060 135
= 276 5192
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
imp 5191 5197
imp 5198 89
imp 5187 5199
imp 5172 5200
imp 5157 5201
+ 958 1
= 5203 958
imp 5204 89
all 5205
imp 5206 89
* 957 276
s 5208
= 169 5209
imp 5210 89
all 5211
imp 5212 89
* 1 5209
+ 5214 17
= 633 5215
imp 5216 89
all 5217
imp 5218 89
imp 5219 89
imp 5213 5220
imp 5221 89
* 958 276
s 5223
= 7 5224
imp 5225 89
all 5226
imp 5227 89
* 1 5224
+ 5229 5
= 633 5230
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
imp 5228 5235
imp 5236 89
= 302 5085
imp 5238 89
all 5239
imp 5240 89
+ 5090 18
= 633 5242
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
imp 5241 5247
imp 5248 89
imp 5237 5249
imp 5222 5250
imp 5207 5251
all 5252
imp 1435 4631
all 5254
all 5255
spec 5256 276 1585
spec 5253 5 5257
spec 5202 1 5258
spec 92 970 1585
mp 5152 5259 5260
mp 4650 5261 1585
mp 4422 5262 1585
mp 5041 5147 5263
mp 3792 5026 5264
intro 5265
mp 4354 4953 5266
intro 5267
mp 4357 4493 5268
intro 5269
mp 4491 4492 5270
intro 5271
mp 4454 1585 5272
intro 5273
gen 5274
mp 4424 4441 5275
intro 5276
dne 5277
mp 4407 1585 5278
intro 5279
gen 5280
mp 4380 4394 5281
intro 5282
dne 5283
intro 5284
mp 1125 1585 1585
intro 5286
intro 5287
mp 1127 1585 5288
intro 5289
dne 5290
mp 1125 5285 5291
intro 5292
mp 1109 1585 1585
intro 5294
intro 5295
mp 1127 1585 5296
intro 5297
dne 5298
mp 1109 5293 5299
intro 5300
mp 1128 1585 1585
intro 5302
intro 5303
mp 1130 1585 5304
intro 5305
dne 5306
mp 1128 5301 5307
intro 5308
mp 262 1585 1585
intro 5310
intro 5311
mp 1130 1585 5312
intro 5313
dne 5314
mp 262 5309 5315
intro 5316
mp 1131 1585 1585
intro 5318
intro 5319
mp 1133 1585 5320
intro 5321
dne 5322
mp 1131 5317 5323
intro 5324
mp 245 1585 1585
intro 5326
intro 5327
mp 1133 1585 5328
intro 5329
dne 5330
mp 245 5325 5331
intro 5332
mp 1134 5333 1585
mp 4363 1585 5334
intro 5335
gen 5336
mp 1136 1585 5337
intro 5338
dne 5339
mp 4352 1585 5340
intro 5341
gen 5342
mp 1139 1585 5343
intro 5344
dne 5345
intro 5346
gen 5347
gen 5348
mp 1235 4351 5349
intro 5350
* 51 17
s 5352
= 683 5353
imp 5354 89
all 5355
imp 5356 89
* 1 5353
+ 5358 127
= 112 5359
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
imp 5357 5364
imp 5365 89
= 7 5353
imp 5367 89
all 5368
imp 5369 89
+ 5358 5
= 112 5371
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
imp 5370 5376
imp 5377 89
imp 5378 4229
imp 5366 5379
= 169 4556
imp 5381 89
all 5382
imp 5383 89
+ 4561 17
= 127 5385
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
imp 5384 5390
imp 5391 89
= 7 4556
imp 5393 89
all 5394
imp 5395 89
+ 4561 5
= 127 5397
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
imp 5396 5402
imp 5403 89
imp 5404 104
imp 5392 5405
all 5406
= 633 278
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
imp 275 5412
imp 5413 89
= 633 738
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
imp 737 5419
imp 5420 89
imp 5421 104
imp 5414 5422
all 5423
all 5424
all 5425
spec 751 5 1585
spec 5426 1 5427
spec 749 0 5428
spec 5407 17 5429
spec 5380 0 5430
mp 1083 5431 1585
mp 245 5432 1585
intro 5433
mp 1083 1585 1585
intro 5435
intro 5436
mp 1085 1585 5437
intro 5438
dne 5439
mp 1083 5434 5440
intro 5441
mp 347 1585 1585
intro 5443
intro 5444
mp 1085 1585 5445
intro 5446
dne 5447
mp 347 5442 5448
intro 5449
mp 1086 1585 1585
intro 5451
intro 5452
mp 1088 1585 5453
intro 5454
dne 5455
mp 1086 5450 5456
intro 5457
mp 1088 1585 5312
intro 5459
dne 5460
mp 262 5458 5461
intro 5462
mp 1089 1585 1585
intro 5464
intro 5465
mp 1091 1585 5466
intro 5467
dne 5468
mp 1089 5463 5469
intro 5470
mp 1091 1585 5328
intro 5472
dne 5473
mp 245 5471 5474
intro 5475
mp 1092 5476 1585
mp 1578 1585 5477
intro 5478
gen 5479
mp 1094 1585 5480
intro 5481
dne 5482
mp 1502 1585 5483
intro 5484
gen 5485
mp 1097 1585 5486
intro 5487
dne 5488
intro 5489
gen 5490
mp 1100 5351 5491
intro 5492
= 5 51
= 17 51
* 246 17
s 5496
= 683 5497
imp 5498 89
all 5499
imp 5500 89
* 1 5497
+ 5502 127
= 112 5503
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
imp 5501 5508
imp 5509 89
= 7 5497
imp 5511 89
all 5512
imp 5513 89
+ 5502 5
= 112 5515
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
imp 5514 5520
imp 5521 89
imp 5522 4229
imp 5510 5523
= 169 4571
imp 5525 89
all 5526
imp 5527 89
+ 4576 17
= 127 5529
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
imp 5528 5534
imp 5535 89
= 7 4571
imp 5537 89
all 5538
imp 5539 89
+ 4576 5
= 127 5541
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
imp 5540 5546
imp 5547 89
imp 5548 104
imp 5536 5549
all 5550
spec 749 51 5428
spec 5551 17 5552
spec 5524 51 5553
mp 1053 5554 1585
mp 262 5555 1585
intro 5556
mp 1053 1585 1585
intro 5558
intro 5559
mp 1055 1585 5560
intro 5561
dne 5562
mp 1053 5557 5563
intro 5564
mp 324 1585 1585
intro 5566
intro 5567
mp 1055 1585 5568
intro 5569
dne 5570
mp 324 5565 5571
intro 5572
mp 1056 1585 1585
intro 5574
intro 5575
mp 1058 1585 5576
intro 5577
dne 5578
mp 1056 5573 5579
intro 5580
mp 1058 1585 5312
intro 5582
dne 5583
mp 262 5581 5584
intro 5585
mp 1059 1585 1585
intro 5587
intro 5588
mp 1061 1585 5589
intro 5590
dne 5591
mp 1059 5586 5592
intro 5593
mp 1061 1585 5328
intro 5595
dne 5596
mp 245 5594 5597
intro 5598
mp 1062 5599 1585
mp 5495 1585 5600
intro 5601
gen 5602
mp 1064 1585 5603
intro 5604
dne 5605
mp 5494 1585 5606
intro 5607
gen 5608
mp 1067 1585 5609
intro 5610
dne 5611
intro 5612
gen 5613
mp 1071 5493 5614
intro 5615
imp 1040 1013
all 5617
imp 1098 89
all 5619
imp 5620 89
ind 1040
spec 5619 0 1585
mp 362 5623 1585
intro 5624
mp 5621 5622 5625
spec 1013 1 1585
intro 5627
gen 5628
mp 5618 5626 5629
mp 1041 5616 5630
intro 5631
imp 1140 89
all 5633
imp 5634 89
imp 1013 5635
all 5636
imp 1068 89
all 5638
imp 5639 89
ind 1013
spec 5638 51 1585
mp 339 5642 1585
intro 5643
mp 5640 5641 5644
imp 2392 89
all 5646
imp 5647 89
imp 3442 89
imp 1331 5649
spec 1009 5 1585
spec 5650 1 5651
mp 918 5652 1585
imp 1470 89
all 5654
imp 5655 89
spec 5654 13 1585
mp 1001 1585 1585
intro 5658
intro 5659
mp 1003 1585 5660
intro 5661
dne 5662
mp 1001 5657 5663
intro 5664
mp 5656 1585 5665
intro 5666
gen 5667
mp 1006 5653 5668
intro 5669
dne 5670
mp 5648 1585 5671
intro 5672
gen 5673
mp 1012 1585 5674
intro 5675
dne 5676
intro 5677
gen 5678
mp 5637 5645 5679
mp 1014 5632 5680
intro 5681
= 3509 1442
imp 5683 89
all 5684
imp 5685 89
+ 1447 3507
= 17 5687
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
imp 5686 5692
imp 5693 89
imp 5694 89
imp 1439 5695
imp 5696 89
imp 5697 89
imp 262 5698
imp 5699 89
imp 5700 89
imp 245 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
imp 1897 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
+ 112 633
s 5716
+ 5717 1
= 5718 2462
imp 5719 89
all 5720
imp 5721 89
+ 2467 5716
= 17 5723
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
imp 5722 5728
imp 5729 89
imp 5730 89
imp 2459 5731
imp 5732 89
imp 5733 89
imp 262 5734
imp 5735 89
imp 5736 89
imp 245 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
imp 3469 5746
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
+ 112 640
s 5752
+ 5753 1
= 5754 3168
imp 5755 89
all 5756
imp 5757 89
+ 3173 5752
= 17 5759
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
imp 5758 5764
imp 5765 89
imp 5766 89
imp 3165 5767
imp 5768 89
imp 5769 89
imp 262 5770
imp 5771 89
imp 5772 89
imp 245 5773
imp 5774 89
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
imp 5781 89
imp 3565 5782
imp 5783 89
imp 5784 89
all 5785
imp 5786 89
spec 5785 1 1585
= 127 238
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
imp 236 5793
imp 5794 89
= 127 255
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
imp 253 5800
imp 5801 89
= 640 278
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
imp 275 5807
imp 5808 89
= 640 293
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
imp 291 5814
imp 5815 89
= 640 311
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
imp 309 5821
imp 5822 89
imp 5816 5823
imp 5809 5824
imp 1144 5825
all 5826
all 5827
all 5828
= 169 1151
imp 5830 89
all 5831
imp 5832 89
+ 1156 17
= 127 5834
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
imp 5833 5839
imp 5840 89
imp 5841 89
imp 5829 5842
imp 5843 89
imp 5844 89
imp 5802 5845
imp 5846 89
imp 5847 89
imp 5795 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
spec 3467 17 1585
= 225 5353
imp 5855 89
all 5856
imp 5857 89
+ 5358 0
= 112 5859
imp 5860 89
all 5861
imp 5862 89
imp 5863 89
imp 5858 5864
imp 5865 89
= 247 5497
imp 5867 89
all 5868
imp 5869 89
+ 5502 51
= 112 5871
imp 5872 89
all 5873
imp 5874 89
imp 5875 89
imp 5870 5876
imp 5877 89
= 169 520
imp 5879 89
all 5880
imp 5881 89
* 1 520
+ 5883 17
= 633 5884
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
imp 5882 5889
imp 5890 89
* 264 276
s 5892
= 7 5893
imp 5894 89
all 5895
imp 5896 89
* 1 5893
+ 5898 5
= 633 5899
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
imp 5897 5904
imp 5905 89
* 303 276
s 5907
= 302 5908
imp 5909 89
all 5910
imp 5911 89
* 1 5908
+ 5913 18
= 633 5914
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
imp 5912 5919
imp 5920 89
imp 5906 5921
imp 5891 5922
imp 922 5923
all 5924
all 5925
all 5926
imp 5927 4379
imp 5928 89
imp 5929 89
imp 5878 5930
imp 5931 89
imp 5932 89
imp 5866 5933
imp 5934 89
spec 5851 5 1585
mp 5866 1585 1585
mp 5878 1585 1585
= 4663 1180
imp 5939 89
all 5940
imp 5941 89
* 682 633
s 5943
= 786 5944
imp 5945 89
all 5946
imp 5947 89
* 1 5944
+ 5949 112
= 640 5950
imp 5951 89
all 5952
imp 5953 89
imp 5954 89
imp 5948 5955
imp 5956 89
* 888 633
s 5958
= 7 5959
imp 5960 89
all 5961
imp 5962 89
* 1 5959
+ 5964 5
= 640 5965
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
imp 5963 5970
imp 5971 89
* 1110 633
s 5973
= 4698 5974
imp 5975 89
all 5976
imp 5977 89
* 1 5974
+ 5979 135
= 640 5980
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
imp 5978 5985
imp 5986 89
imp 5972 5987
imp 5957 5988
imp 5942 5989
= 4717 1956
imp 5991 89
all 5992
imp 5993 89
* 684 640
s 5995
= 169 5996
imp 5997 89
all 5998
imp 5999 89
* 1 5996
+ 6001 17
= 811 6002
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
imp 6000 6007
imp 6008 89
* 970 640
s 6010
= 7 6011
imp 6012 89
all 6013
imp 6014 89
* 1 6011
+ 6016 5
= 811 6017
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
imp 6015 6022
imp 6023 89
* 971 640
s 6025
= 302 6026
imp 6027 89
all 6028
imp 6029 89
* 1 6026
+ 6031 18
= 811 6032
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
imp 6030 6037
imp 6038 89
imp 6024 6039
imp 6009 6040
imp 5994 6041
all 6042
* 263 811
s 6044
= 169 6045
imp 6046 89
all 6047
imp 6048 89
* 1 6045
+ 6050 17
= 844 6051
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
imp 6049 6056
imp 6057 89
* 264 811
s 6059
= 7 6060
imp 6061 89
all 6062
imp 6063 89
* 1 6060
+ 6065 5
= 844 6066
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
imp 6064 6071
imp 6072 89
* 303 811
s 6074
= 302 6075
imp 6076 89
all 6077
imp 6078 89
* 1 6075
+ 6080 18
= 844 6081
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
imp 6079 6086
imp 6087 89
imp 6073 6088
imp 6058 6089
imp 3331 6090
all 6091
all 6092
spec 6093 17 1585
spec 6043 5 6094
spec 5990 1 6095
+ 811 1
= 6097 957
imp 6098 89
all 6099
imp 6100 89
= 4663 844
imp 6102 89
all 6103
imp 6104 89
= 4829 5
imp 6106 89
all 6107
imp 6108 89
imp 6109 4846
imp 6105 6110
spec 4859 640 4861
spec 6111 879 6112
mp 922 6113 1585
spec 102 640 1585
mp 6101 6114 6115
mp 1270 6096 6116
mp 5891 6117 1585
mp 5906 6118 1585
intro 6119
intro 6120
intro 6121
gen 6122
gen 6123
gen 6124
mp 5927 1585 6125
mp 4378 6126 1585
intro 6127
mp 5929 5938 6128
intro 6129
mp 5932 5937 6130
intro 6131
mp 5935 5936 6132
intro 6133
mp 5853 5854 6134
intro 6135
mp 3469 1585 6136
= 169 1431
imp 6138 89
all 6139
imp 6140 89
imp 649 404
imp 6141 6142
all 6143
all 6144
imp 6145 89
imp 5730 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
all 6152
= 169 2451
imp 6154 89
all 6155
imp 6156 89
imp 6157 821
all 6158
all 6159
imp 6160 89
imp 3208 6161
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
imp 853 404
imp 804 6170
all 6171
all 6172
imp 6173 89
imp 800 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
all 6180
imp 6181 89
all 6182
= 1917 813
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
imp 810 6188
imp 6189 89
imp 6190 404
imp 804 6191
all 6192
all 6193
imp 6194 89
imp 800 6195
imp 6196 89
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
all 6203
all 6204
spec 836 17 1585
spec 6205 5 6206
spec 6183 888 6207
spec 6169 2226 6208
+ 127 640
s 6210
+ 6211 1
= 6212 3168
imp 6213 89
all 6214
imp 6215 89
+ 3173 6210
= 17 6217
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
imp 6216 6222
imp 6223 89
imp 6224 89
imp 3165 6225
imp 6226 89
imp 6227 89
imp 262 6228
imp 6229 89
imp 6230 89
imp 245 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
imp 4775 320
all 6240
all 6241
all 6242
+ 276 811
s 6244
+ 6245 1
s 1431
* 6247 5
s 6248
= 6246 6249
imp 6250 89
all 6251
imp 6252 89
* 1 6249
+ 6254 6244
= 17 6255
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
imp 6253 6260
imp 6261 89
imp 6262 89
imp 6243 6263
imp 6264 89
imp 6265 89
imp 262 6266
imp 6267 89
imp 6268 89
imp 245 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
all 6275
imp 6276 89
= 112 238
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
imp 236 6282
imp 6283 89
= 112 255
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
imp 253 6289
imp 6290 89
= 633 293
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
imp 291 6296
imp 6297 89
= 633 311
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
imp 309 6303
imp 6304 89
imp 6298 6305
imp 5414 6306
imp 3161 6307
all 6308
all 6309
all 6310
= 112 6217
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
imp 6216 6316
imp 6317 89
imp 6318 89
imp 6311 6319
imp 6320 89
imp 6321 89
imp 6291 6322
imp 6323 89
imp 6324 89
imp 6284 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
spec 6275 5 1585
spec 6328 1 1585
* 51 127
s 6333
= 225 6334
imp 6335 89
all 6336
imp 6337 89
* 1 6334
+ 6339 0
= 276 6340
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
imp 6338 6345
imp 6346 89
= 225 1101
imp 6348 89
all 6349
imp 6350 89
= 225 958
imp 6352 89
all 6353
imp 6354 89
* 51 276
s 6356
= 7 6357
imp 6358 89
all 6359
imp 6360 89
* 1 6357
+ 6362 5
= 633 6363
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
imp 6361 6368
imp 6369 89
imp 6370 5378
imp 6355 6371
spec 6144 0 1585
spec 6372 0 6373
spec 229 1149 1585
mp 6351 6374 6375
mp 6347 6376 1585
mp 245 1585 6377
* 246 127
s 6379
= 247 6380
imp 6381 89
all 6382
imp 6383 89
* 1 6380
+ 6385 51
= 276 6386
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
imp 6384 6391
imp 6392 89
= 247 1101
imp 6394 89
all 6395
imp 6396 89
= 247 958
imp 6398 89
all 6399
imp 6400 89
* 246 276
s 6402
= 7 6403
imp 6404 89
all 6405
imp 6406 89
* 1 6403
+ 6408 5
= 633 6409
imp 6410 89
all 6411
imp 6412 89
imp 6413 89
imp 6407 6414
imp 6415 89
imp 6416 5522
imp 6401 6417
spec 6144 51 1585
spec 6418 51 6419
= 225 879
imp 6421 89
all 6422
imp 6423 89
imp 423 2266
spec 175 51 1585
spec 6425 1149 6426
spec 229 633 1585
mp 6424 6427 6428
mp 6397 6420 6429
mp 6393 6430 1585
mp 262 1585 6431
= 17 844
imp 6433 89
* 303 640
s 6435
= 302 6436
imp 6437 89
all 6438
imp 6439 89
* 1 6436
+ 6441 18
= 811 6442
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
imp 6440 6447
imp 6448 89
+ 303 1
= 6450 2451
imp 6451 89
all 6452
imp 6453 89
+ 1110 1
= 6455 3157
imp 6456 89
all 6457
imp 6458 89
* 1110 811
s 6460
= 7 6461
imp 6462 89
all 6463
imp 6464 89
* 1 6461
+ 6466 5
= 844 6467
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
imp 6465 6472
imp 6473 89
* 1110 276
s 6475
= 7 6476
imp 6477 89
all 6478
imp 6479 89
* 1 6476
+ 6481 5
= 633 6482
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
imp 6480 6487
imp 6488 89
imp 6474 6489
imp 6459 6490
= 169 4771
imp 6492 89
all 6493
imp 6494 89
* 168 844
s 6496
= 7 6497
imp 6498 89
all 6499
imp 6500 89
* 1 6497
+ 6502 5
= 1917 6503
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
imp 6501 6508
imp 6509 89
imp 6510 649
imp 6495 6511
all 6512
spec 6513 4860 1585
spec 6491 8 6514
= 6455 6
imp 6516 89
all 6517
imp 6518 89
imp 4846 6519
spec 175 4860 1585
spec 6520 1180 6521
mp 1960 6522 1585
mp 6454 6515 6523
* 264 640
s 6525
= 7 6526
imp 6527 89
all 6528
imp 6529 89
* 1 6526
+ 6531 5
= 811 6532
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
imp 6530 6537
imp 6538 89
* 263 640
s 6540
= 169 6541
imp 6542 89
all 6543
imp 6544 89
* 1 6541
+ 6546 17
= 811 6547
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
imp 6545 6552
imp 6553 89
= 4663 3156
imp 6555 89
all 6556
imp 6557 89
* 682 811
s 6559
= 786 6560
imp 6561 89
all 6562
imp 6563 89
* 1 6560
+ 6565 112
= 844 6566
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
imp 6564 6571
imp 6572 89
* 888 811
s 6574
= 7 6575
imp 6576 89
all 6577
imp 6578 89
* 1 6575
+ 6580 5
= 844 6581
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
imp 6579 6586
imp 6587 89
= 4698 6461
imp 6589 89
all 6590
imp 6591 89
+ 6466 135
= 844 6593
imp 6594 89
all 6595
imp 6596 89
imp 6597 89
imp 6592 6598
imp 6599 89
imp 6588 6600
imp 6573 6601
imp 6558 6602
= 4717 3753
imp 6604 89
all 6605
imp 6606 89
* 684 844
s 6608
= 169 6609
imp 6610 89
all 6611
imp 6612 89
* 1 6609
+ 6614 17
= 1917 6615
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
imp 6613 6620
imp 6621 89
* 970 844
s 6623
= 7 6624
imp 6625 89
all 6626
imp 6627 89
* 1 6624
+ 6629 5
= 1917 6630
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
imp 6628 6635
imp 6636 89
* 971 844
s 6638
= 302 6639
imp 6640 89
all 6641
imp 6642 89
* 1 6639
+ 6644 18
= 1917 6645
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
imp 6643 6650
imp 6651 89
imp 6637 6652
imp 6622 6653
imp 6607 6654
all 6655
* 263 1917
s 6657
= 169 6658
imp 6659 89
all 6660
imp 6661 89
* 1 6658
+ 6663 17
= 3155 6664
imp 6665 89
all 6666
imp 6667 89
imp 6668 89
imp 6662 6669
imp 6670 89
* 264 1917
s 6672
= 7 6673
imp 6674 89
all 6675
imp 6676 89
* 1 6673
+ 6678 5
= 3155 6679
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
imp 6677 6684
imp 6685 89
* 303 1917
s 6687
= 302 6688
imp 6689 89
all 6690
imp 6691 89
* 1 6688
+ 6693 18
= 3155 6694
imp 6695 89
all 6696
imp 6697 89
imp 6698 89
imp 6692 6699
imp 6700 89
imp 6686 6701
imp 6671 6702
imp 3874 6703
all 6704
all 6705
spec 6706 17 1585
spec 6656 5 6707
spec 6603 1 6708
mp 1960 6709 1585
= 786 2451
imp 6711 89
all 6712
imp 6713 89
all 6513
s 3870
= 169 6716
imp 6717 89
all 6718
imp 6719 89
* 168 1917
s 6721
= 7 6722
imp 6723 89
all 6724
imp 6725 89
* 1 6722
+ 6727 5
= 3155 6728
imp 6729 89
all 6730
imp 6731 89
imp 6732 89
imp 6726 6733
imp 6734 89
imp 6735 820
imp 6720 6736
all 6737
all 6738
= 683 3157
imp 6740 89
all 6741
imp 6742 89
* 682 276
s 6744
= 7 6745
imp 6746 89
all 6747
imp 6748 89
* 1 6745
+ 6750 5
= 633 6751
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
imp 6749 6756
imp 6757 89
= 7 6560
imp 6759 89
all 6760
imp 6761 89
+ 6565 5
= 844 6763
imp 6764 89
all 6765
imp 6766 89
imp 6767 89
imp 6762 6768
imp 6769 89
imp 6758 6770
imp 6743 6771
imp 6739 6772
s 4089
= 169 6774
imp 6775 89
all 6776
imp 6777 89
* 168 3155
s 6779
= 7 6780
imp 6781 89
all 6782
imp 6783 89
* 1 6780
+ 6785 5
= 3714 6786
imp 6787 89
all 6788
imp 6789 89
imp 6790 89
imp 6784 6791
imp 6792 89
imp 6793 853
imp 6778 6794
all 6795
all 6796
imp 649 6510
imp 6495 6798
imp 6797 6799
all 6800
* 168 3714
s 6802
= 7 6803
imp 6804 89
all 6805
imp 6806 89
* 1 6803
+ 6808 5
= 3831 6809
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
imp 6807 6814
imp 6815 89
imp 6816 6510
imp 632 6817
all 6818
all 6819
imp 820 6735
imp 861 6821
imp 6820 6822
all 6823
all 6824
* 168 3831
s 6826
= 7 6827
imp 6828 89
all 6829
imp 6830 89
* 1 6827
+ 6832 5
= 4019 6833
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
imp 6831 6838
imp 6839 89
= 3155 642
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
imp 639 6845
imp 6846 89
imp 6840 6847
imp 632 6848
all 6849
all 6850
= 844 764
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
imp 762 6856
imp 6857 89
imp 6858 6793
imp 861 6859
imp 6851 6860
all 6861
all 6862
all 6863
* 168 4019
s 6865
= 7 6866
imp 6867 89
all 6868
imp 6869 89
v n15
* 1 6866
+ 6872 5
= 6871 6873
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
imp 6870 6878
imp 6879 89
imp 6880 649
imp 632 6881
all 6882
all 6883
imp 868 6816
imp 861 6885
imp 6884 6886
all 6887
all 6888
all 6889
all 6890
v n16
= 6892 846
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
imp 843 6897
imp 6898 89
imp 6899 649
imp 632 6900
all 6901
all 6902
= 4019 642
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
imp 639 6908
imp 6909 89
imp 868 6910
imp 861 6911
imp 6903 6912
all 6913
all 6914
all 6915
all 6916
all 6917
spec 877 640 1585
spec 6918 633 6919
spec 6891 127 6920
spec 6864 112 6921
spec 6825 1431 6922
spec 6801 17 6923
spec 6773 5 6924
mp 6715 6925 1585
= 786 264
imp 6927 89
all 6928
imp 6929 89
= 683 888
imp 6931 89
all 6932
imp 6933 89
imp 4846 1572
imp 6934 6935
= 1376 17
imp 6937 89
all 6938
imp 6939 89
imp 108 2126
imp 6940 6941
all 6942
spec 125 168 1585
spec 6943 4860 6944
spec 6936 1431 6945
spec 102 168 1585
mp 6930 6946 6947
mp 2455 6948 1585
mp 6714 6926 6949
mp 285 6950 1585
mp 6554 6710 6951
= 4663 3157
imp 6953 89
all 6954
imp 6955 89
* 888 276
s 6957
= 7 6958
imp 6959 89
all 6960
imp 6961 89
* 1 6958
+ 6963 5
= 633 6964
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
imp 6962 6969
imp 6970 89
imp 6971 6588
imp 6956 6972
imp 6739 6973
spec 6801 168 6923
spec 6974 1 6975
mp 6715 6976 1585
mp 2455 6977 1585
mp 300 6978 1585
mp 6539 6952 6979
mp 6449 6524 6980
intro 6981
= 786 1917
imp 6983 89
all 6984
imp 6985 89
= 4663 6
imp 6987 89
all 6988
imp 6989 89
imp 1572 6990
spec 175 168 1585
spec 6991 844 6992
= 113 1917
imp 6994 89
all 6995
imp 6996 89
imp 4229 89
imp 6998 1572
imp 756 6999
spec 210 17 1585
spec 7000 844 7001
= 786 1956
imp 7003 89
all 7004
imp 7005 89
= 683 6
imp 7007 89
all 7008
imp 7009 89
imp 7010 756
spec 223 17 1585
spec 7011 844 7012
imp 6990 1572
spec 223 168 1585
spec 7014 1180 7015
mp 2455 7016 1585
mp 7006 7013 7017
mp 6997 7002 7018
mp 6434 7019 1585
mp 6986 6993 7020
mp 1960 6982 7021
mp 318 1585 7022
intro 7023
s 3927
+ 7025 1
s 2568
* 7027 276
s 7028
= 7026 7029
imp 7030 89
all 7031
imp 7032 89
* 1 7029
+ 7034 3927
= 633 7035
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
imp 7033 7040
imp 7041 89
subst 2283 17 844 1585 2576
+ 5 17
s 7044
+ 7045 1
s 3157
* 7047 276
s 7048
= 7046 7049
imp 7050 89
all 7051
imp 7052 89
* 1 7049
+ 7054 7044
= 633 7055
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
imp 7053 7060
imp 7061 89
* 1956 127
s 7063
= 169 7064
imp 7065 89
all 7066
imp 7067 89
* 1 7064
+ 7069 17
= 276 7070
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
imp 7068 7075
imp 7076 89
= 2129 7064
imp 7078 89
all 7079
imp 7080 89
+ 7069 633
= 276 7082
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
imp 7081 7087
imp 7088 89
* 3156 276
s 7090
= 2338 7091
imp 7092 89
all 7093
imp 7094 89
* 1 7091
+ 7096 640
= 633 7097
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
imp 7095 7102
imp 7103 89
= 7 7091
imp 7105 89
all 7106
imp 7107 89
+ 7096 5
= 633 7109
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
imp 7108 7114
imp 7115 89
imp 7116 3926
imp 7104 7117
* 3753 633
s 7119
= 169 7120
imp 7121 89
all 7122
imp 7123 89
* 1 7120
+ 7125 17
= 640 7126
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
imp 7124 7131
imp 7132 89
= 7 7120
imp 7134 89
all 7135
imp 7136 89
+ 7125 5
= 640 7138
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
imp 7137 7143
imp 7144 89
imp 7145 104
imp 7133 7146
all 7147
= 7 6541
imp 7149 89
all 7150
imp 7151 89
+ 6546 5
= 811 7153
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
imp 7152 7158
imp 7159 89
imp 7160 104
imp 6554 7161
all 7162
all 7163
= 844 278
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
imp 275 7169
imp 7170 89
= 844 738
imp 7172 89
all 7173
imp 7174 89
imp 7175 89
imp 737 7176
imp 7177 89
imp 7178 104
imp 7171 7179
all 7180
all 7181
all 7182
spec 751 127 1585
spec 7183 112 7184
spec 7164 844 7185
spec 7148 276 7186
spec 7118 5 7187
* 1956 640
s 7189
= 2129 7190
imp 7191 89
all 7192
imp 7193 89
* 1 7190
+ 7195 633
= 811 7196
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
imp 7194 7201
imp 7202 89
= 4878 2451
imp 7204 89
all 7205
imp 7206 89
= 4912 3157
imp 7208 89
all 7209
imp 7210 89
* 3156 811
s 7212
= 7 7213
imp 7214 89
all 7215
imp 7216 89
* 1 7213
+ 7218 5
= 844 7219
imp 7220 89
all 7221
imp 7222 89
imp 7223 89
imp 7217 7224
imp 7225 89
imp 7226 7116
imp 7211 7227
spec 6513 844 1585
spec 7228 276 7229
= 4912 3156
imp 7231 89
all 7232
imp 7233 89
imp 4920 4920
imp 7234 7235
+ 3753 1
= 7237 17
imp 7238 89
all 7239
imp 7240 89
= 7237 5
imp 7242 89
all 7243
imp 7244 89
imp 108 7245
imp 7241 7246
all 7247
spec 125 1180 1585
spec 7248 1180 7249
spec 7236 1431 7250
spec 92 1180 1585
mp 4909 7251 7252
spec 102 1180 1585
mp 7207 7253 7254
mp 7207 7230 7255
mp 7203 7256 1585
mp 7089 7188 7257
* 6 276
s 7259
= 786 7260
imp 7261 89
all 7262
imp 7263 89
* 1 7260
+ 7265 112
= 633 7266
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
imp 7264 7271
imp 7272 89
subst 7273 17 844 1585 1585
mp 7077 7258 7274
+ 640 5
s 7276
+ 7277 1
= 7278 7049
imp 7279 89
all 7280
imp 7281 89
+ 7054 7276
= 633 7283
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
imp 7282 7288
imp 7289 89
* 2451 127
s 7291
= 7 7292
imp 7293 89
all 7294
imp 7295 89
* 1 7292
+ 7297 5
= 276 7298
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
imp 7296 7303
imp 7304 89
= 4865 7292
imp 7306 89
all 7307
imp 7308 89
+ 7297 844
= 276 7310
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
imp 7309 7315
imp 7316 89
* 3157 276
s 7318
= 4878 7319
imp 7320 89
all 7321
imp 7322 89
* 1 7319
+ 7324 1917
= 633 7325
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
imp 7323 7330
imp 7331 89
= 7 7319
imp 7333 89
all 7334
imp 7335 89
+ 7324 5
= 633 7337
imp 7338 89
all 7339
imp 7340 89
imp 7341 89
imp 7336 7342
imp 7343 89
= 844 1
imp 7344 7345
imp 7332 7346
* 4771 633
s 7348
= 169 7349
imp 7350 89
all 7351
imp 7352 89
* 1 7349
+ 7354 17
= 640 7355
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
imp 7353 7360
imp 7361 89
= 7 7349
imp 7363 89
all 7364
imp 7365 89
+ 7354 5
= 640 7367
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
imp 7366 7372
imp 7373 89
imp 7374 104
imp 7362 7375
all 7376
spec 7164 1180 7185
spec 7377 811 7378
spec 7347 1 7379
* 2451 640
s 7381
= 4865 7382
imp 7383 89
all 7384
imp 7385 89
* 1 7382
+ 7387 844
= 811 7388
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
imp 7386 7393
imp 7394 89
+ 2451 1
= 7396 2451
imp 7397 89
all 7398
imp 7399 89
+ 3157 1
= 7401 3157
imp 7402 89
all 7403
imp 7404 89
* 3157 811
s 7406
= 7 7407
imp 7408 89
all 7409
imp 7410 89
* 1 7407
+ 7412 5
= 844 7413
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
imp 7411 7418
imp 7419 89
imp 7420 7344
imp 7405 7421
spec 6513 1180 1585
spec 7422 811 7423
spec 92 1431 1585
mp 7400 7424 7425
mp 7395 7426 1585
mp 7317 7380 7427
* 2568 276
s 7429
= 169 7430
imp 7431 89
all 7432
imp 7433 89
* 1 7430
+ 7435 17
= 633 7436
imp 7437 89
all 7438
imp 7439 89
imp 7440 89
imp 7434 7441
imp 7442 89
subst 7443 17 844 1585 1585
mp 7305 7428 7444
subst 7290 811 1 7445 1585
subst 7062 276 5 7275 7446
subst 7042 844 17 7043 7447
mp 318 1585 7448
intro 7449
mp 6434 7024 7450
intro 7451
dne 7452
intro 7453
intro 7454
intro 7455
gen 7456
gen 7457
gen 7458
mp 2459 1585 7459
mp 5730 7460 1585
intro 7461
mp 5733 6432 7462
intro 7463
mp 5736 6378 7464
intro 7465
mp 5739 6332 7466
intro 7467
mp 6330 6331 7468
intro 7469
intro 7470
mp 6145 1585 1585
intro 7472
intro 7473
mp 6147 1585 7474
intro 7475
dne 7476
mp 6145 7471 7477
intro 7478
mp 5730 1585 1585
intro 7480
intro 7481
mp 6147 1585 7482
intro 7483
dne 7484
mp 5730 7479 7485
intro 7486
mp 6148 7487 1585
mp 6277 1585 7488
intro 7489
gen 7490
mp 6150 1585 7491
intro 7492
dne 7493
mp 6239 1585 7494
intro 7495
gen 7496
mp 6153 6209 7497
intro 7498
dne 7499
mp 5745 6137 7500
intro 7501
mp 5748 5788 7502
intro 7503
mp 5787 1585 7504
intro 7505
gen 7506
mp 4380 4394 7507
intro 7508
dne 7509
intro 7510
mp 903 1585 1585
intro 7512
intro 7513
mp 905 1585 7514
intro 7515
dne 7516
mp 903 7511 7517
intro 7518
mp 887 1585 1585
intro 7520
intro 7521
mp 905 1585 7522
intro 7523
dne 7524
mp 887 7519 7525
intro 7526
mp 906 1585 1585
intro 7528
intro 7529
mp 908 1585 7530
intro 7531
dne 7532
mp 906 7527 7533
intro 7534
mp 908 1585 5312
intro 7536
dne 7537
mp 262 7535 7538
intro 7539
mp 909 1585 1585
intro 7541
intro 7542
mp 911 1585 7543
intro 7544
dne 7545
mp 909 7540 7546
intro 7547
mp 911 1585 5328
intro 7549
dne 7550
mp 245 7548 7551
intro 7552
mp 912 7553 1585
mp 5751 1585 7554
intro 7555
gen 7556
mp 914 1585 7557
intro 7558
dne 7559
mp 5715 1585 7560
intro 7561
gen 7562
mp 917 1585 7563
intro 7564
dne 7565
intro 7566
gen 7567
gen 7568
mp 1010 5682 7569
intro 7570
imp 7160 89
all 7572
imp 853 89
all 7574
imp 7575 89
= 1917 397
imp 7577 89
all 7578
imp 7579 89
imp 7580 89
imp 386 7581
imp 7582 89
imp 7583 89
all 7584
imp 7585 89
all 7586
spec 414 633 1585
spec 7587 276 7588
spec 7576 5 7589
= 7 520
imp 7591 89
all 7592
imp 7593 89
+ 5883 5
= 633 7595
imp 7596 89
all 7597
imp 7598 89
imp 7599 89
imp 7594 7600
imp 7601 89
= 169 5944
imp 7603 89
all 7604
imp 7605 89
+ 5949 17
= 640 7607
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
imp 7606 7612
imp 7613 89
= 7 5944
imp 7615 89
all 7616
imp 7617 89
+ 5949 5
= 640 7619
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
imp 7618 7624
imp 7625 89
imp 7626 104
imp 7614 7627
= 7 5996
imp 7629 89
all 7630
imp 7631 89
+ 6001 5
= 811 7633
imp 7634 89
all 7635
imp 7636 89
imp 7637 89
imp 7632 7638
imp 7639 89
imp 7640 104
imp 6009 7641
all 7642
= 7 6045
imp 7644 89
all 7645
imp 7646 89
+ 6050 5
= 844 7648
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
imp 7647 7653
imp 7654 89
imp 7655 104
imp 6058 7656
all 7657
all 7658
= 1917 278
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
imp 275 7664
imp 7665 89
= 1917 738
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
imp 737 7671
imp 7672 89
imp 7673 104
imp 7666 7674
all 7675
all 7676
all 7677
spec 751 276 1585
spec 7678 127 7679
spec 7659 17 7680
spec 7643 1 7681
spec 7628 5 7682
= 786 127
imp 7684 89
all 7685
imp 7686 89
= 683 276
imp 7688 89
all 7689
imp 7690 89
imp 6770 7626
imp 7691 7692
imp 6510 820
imp 804 7694
all 7695
spec 7696 17 1585
spec 7693 1 7697
mp 7687 7698 1585
mp 7160 7699 1585
mp 7602 7683 7700
mp 5891 7701 1585
subst 6770 1 5 7702 1585
mp 6554 1585 7703
intro 7704
gen 7705
mp 7573 7590 7706
intro 7707
dne 7708
intro 7709
intro 7710
intro 7711
gen 7712
gen 7713
gen 7714
gen 7715
gen 7716
gen 7717
gen 7718
mp 878 7571 7719
intro 7720
imp 500 459
imp 423 7722
all 7723
+ 276 17
+ 7725 1
= 7726 5
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
imp 7724 7731
imp 7732 89
imp 7733 89
imp 423 7734
imp 7735 89
imp 7736 89
all 7737
+ 3258 1
= 7739 5
imp 7740 89
all 7741
imp 7742 89
imp 7743 89
imp 462 7744
imp 7745 89
imp 7746 89
imp 423 7747
imp 7748 89
imp 7749 89
all 7750
imp 7751 89
spec 472 113 1585
spec 7752 5 7753
= 169 640
imp 7755 89
all 7756
imp 7757 89
imp 7758 6170
all 7759
all 7760
imp 7761 89
imp 1247 7762
imp 7763 89
imp 7764 89
all 7765
imp 7766 89
imp 7767 89
all 7768
imp 7769 89
imp 820 771
imp 804 7771
all 7772
all 7773
imp 7774 89
all 7775
imp 1599 459
imp 423 7777
all 7778
+ 633 1
= 7780 5
imp 7781 89
all 7782
imp 7783 89
imp 853 771
imp 7758 7785
all 7786
all 7787
imp 7788 89
all 7789
imp 7790 89
imp 7784 7791
imp 7779 7792
imp 423 7793
+ 640 1
= 7795 5
imp 7796 89
all 7797
imp 7798 89
imp 6510 771
imp 632 7800
all 7801
all 7802
imp 7803 89
all 7804
imp 7805 89
imp 7799 7806
imp 462 7807
imp 423 7808
all 7809
= 6097 5
imp 7811 89
all 7812
imp 7813 89
imp 6847 771
imp 632 7815
all 7816
all 7817
imp 7818 89
all 7819
imp 7820 89
imp 7814 7821
imp 462 7822
imp 423 7823
all 7824
all 7825
spec 784 127 1585
spec 7826 112 7827
spec 7810 17 7828
spec 7794 1 7829
mp 423 7830 1585
mp 7724 7831 1585
= 1856 7725
imp 7833 89
all 7834
imp 7835 89
= 7780 3258
imp 7837 89
all 7838
imp 7839 89
imp 7743 7784
imp 7840 7841
= 7795 17
imp 7843 89
all 7844
imp 7845 89
imp 108 7799
imp 7846 7847
all 7848
spec 125 127 1585
spec 7849 2668 7850
spec 7842 1 7851
= 2668 2668
spec 7834 5 1585
refl 2668
law 7855
mp 7853 7854 7856
intro 7857
mp 7836 7852 7858
mp 7730 7859 1585
mp 1864 7832 7860
= 169 811
imp 7862 89
all 7863
imp 7864 89
imp 6510 404
imp 7865 7866
all 7867
all 7868
imp 7869 89
imp 1388 7870
imp 7871 89
imp 7872 89
all 7873
imp 7874 89
imp 7875 89
all 7876
imp 7877 89
* 684 112
s 7879
= 683 7880
imp 7881 89
all 7882
imp 7883 89
* 1 7880
+ 7885 127
= 5 7886
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
imp 7884 7891
imp 7892 89
= 7 517
imp 7894 89
all 7895
imp 7896 89
* 1 517
+ 7898 5
= 127 7899
imp 7900 89
all 7901
imp 7902 89
imp 7903 89
imp 7897 7904
imp 7905 89
= 112 7899
imp 7907 89
all 7908
imp 7909 89
imp 7910 89
imp 7897 7911
imp 7912 89
imp 7906 7913
imp 7758 7914
all 7915
all 7916
imp 7917 89
imp 7893 7918
imp 7919 89
imp 7920 89
all 7921
imp 1599 552
imp 423 7923
all 7924
= 8 633
imp 7926 89
all 7927
imp 7928 89
imp 7929 618
imp 423 7930
all 7931
* 1149 127
s 7933
= 169 7934
imp 7935 89
all 7936
imp 7937 89
* 1 7934
+ 7939 17
= 5 7940
imp 7941 89
all 7942
imp 7943 89
imp 7944 89
imp 7938 7945
imp 7946 89
= 276 642
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
imp 639 7952
imp 7953 89
imp 7954 656
imp 7865 7955
all 7956
all 7957
imp 7958 89
imp 7947 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
imp 455 7964
imp 7932 7965
imp 614 7966
imp 455 504
imp 423 7968
all 7969
= 5 5884
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
imp 5882 7975
imp 7976 89
= 633 813
imp 7978 89
all 7979
imp 7980 89
imp 7981 89
imp 810 7982
imp 7983 89
= 112 813
imp 7985 89
all 7986
imp 7987 89
imp 7988 89
imp 810 7989
imp 7990 89
imp 7984 7991
imp 632 7992
all 7993
all 7994
imp 7995 89
imp 7977 7996
imp 7997 89
imp 7998 89
all 7999
imp 8000 89
imp 500 8001
imp 7970 8002
imp 496 8003
all 8004
spec 672 1 1585
spec 671 5 8006
spec 8005 112 8007
spec 7967 17 8008
mp 419 8009 1585
mp 7925 8010 1585
= 7739 17
imp 8012 89
all 8013
imp 8014 89
= 113 3258
imp 8016 89
all 8017
imp 8018 89
+ 640 127
= 128 8020
imp 8021 89
all 8022
imp 8023 89
+ 8020 1
= 8025 5
imp 8026 89
all 8027
imp 8028 89
imp 8029 756
imp 8024 8030
spec 1867 7725 1868
spec 8031 5 8032
= 2200 7725
spec 8017 276 1585
= 113 2226
spec 15 17 1585
spec 8036 276 8037
mp 8034 8035 8038
intro 8039
mp 8019 8033 8040
mp 8015 8041 1585
mp 117 8011 8042
= 169 844
imp 8044 89
all 8045
imp 8046 89
imp 6735 404
imp 8047 8048
all 8049
all 8050
imp 8051 89
imp 3242 8052
imp 8053 89
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
all 8058
imp 8059 89
spec 8058 1 1585
imp 853 7913
imp 7758 8062
all 8063
all 8064
imp 8065 89
imp 7893 8066
imp 8067 89
spec 7873 17 1585
mp 7893 1585 1585
= 786 811
imp 8071 89
all 8072
imp 8073 89
= 276 5118
imp 8075 89
all 8076
imp 8077 89
imp 8078 89
imp 5117 8079
imp 8080 89
= 127 5118
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
imp 5117 8086
imp 8087 89
imp 8081 8088
imp 8074 8089
= 276 813
imp 8091 89
all 8092
imp 8093 89
imp 8094 89
imp 810 8095
imp 8096 89
imp 7984 8097
imp 8047 8098
all 8099
spec 8100 5 1585
spec 8090 1 8101
mp 7758 8102 1585
= 7 4777
imp 8104 89
all 8105
imp 8106 89
+ 4782 5
= 1917 8108
imp 8109 89
all 8110
imp 8111 89
imp 8112 89
imp 8107 8113
imp 8114 89
imp 8115 8081
imp 8074 8116
imp 6735 7984
imp 8047 8118
all 8119
spec 8120 5 1585
spec 8117 1 8121
mp 7758 8122 1585
mp 853 8123 1585
mp 7906 8103 8124
intro 8125
intro 8126
gen 8127
gen 8128
mp 8065 8070 8129
intro 8130
mp 8068 8069 8131
intro 8132
mp 7875 8061 8133
intro 8134
intro 8135
mp 7917 1585 1585
intro 8137
intro 8138
mp 7919 1585 8139
intro 8140
dne 8141
mp 7917 8136 8142
intro 8143
intro 8070
intro 8145
mp 7919 1585 8146
intro 8147
dne 8148
mp 7893 8144 8149
intro 8150
mp 7920 8151 1585
mp 8060 1585 8152
intro 8153
gen 8154
mp 7922 8043 8155
intro 8156
dne 8157
mp 7878 1585 8158
intro 8159
gen 8160
mp 7776 7861 8161
intro 8162
dne 8163
intro 8164
mp 7730 1585 1585
intro 8166
intro 8167
mp 7732 1585 8168
intro 8169
dne 8170
mp 7730 8165 8171
intro 8172
mp 7724 1585 1585
intro 8174
intro 8175
mp 7732 1585 8176
intro 8177
dne 8178
mp 7724 8173 8179
intro 8180
mp 7733 1585 1585
intro 8182
intro 8183
mp 7735 1585 8184
intro 8185
dne 8186
mp 7733 8181 8187
intro 8188
mp 423 1585 1585
intro 8190
intro 8191
mp 7735 1585 8192
intro 8193
dne 8194
mp 423 8189 8195
intro 8196
mp 7736 8197 1585
mp 7770 1585 8198
intro 8199
gen 8200
mp 7738 7754 8201
intro 8202
dne 8203
gen 8204
gen 8205
gen 8206
gen 8207
mp 837 7721 8208
intro 8209
= 169 127
imp 8211 89
all 8212
imp 8213 89
imp 820 7913
imp 8214 8215
all 8216
all 8217
imp 8218 89
all 8219
imp 8220 89
imp 455 8221
all 8222
= 25 17
imp 8224 89
all 8225
imp 8226 89
spec 8222 5 1585
spec 92 5 1585
mp 8227 8228 8229
intro 8230
= 169 682
imp 8232 89
all 8233
imp 8234 89
imp 8235 8215
all 8236
all 8237
imp 8238 89
all 8239
imp 8240 89
imp 559 8241
imp 8222 8242
all 8243
= 169 0
imp 8245 89
all 8246
imp 8247 89
imp 8248 772
all 8249
all 8250
imp 8251 89
all 8252
imp 8253 89
imp 2827 8254
ind 8222
= 633 7899
imp 8257 89
all 8258
imp 8259 89
imp 8260 89
imp 7897 8261
imp 8262 89
= 0 397
imp 8264 89
all 8265
imp 8266 89
imp 8267 89
imp 386 8268
imp 8269 89
imp 8263 8270
imp 8248 8271
all 8272
all 8273
spec 8252 0 1585
= 786 0
imp 8276 89
all 8277
imp 8278 89
imp 97 1496
imp 8279 8280
spec 1699 0 1700
spec 8281 5 8282
mp 8248 8283 1585
mp 2827 8284 2834
mp 1639 1640 8285
intro 8286
dne 8287
intro 8288
intro 8289
gen 8290
gen 8291
mp 8274 8275 8292
intro 8293
intro 8294
mp 8255 8256 8295
mp 455 1585 1585
= 169 684
imp 8298 89
all 8299
imp 8300 89
imp 853 656
imp 8301 8302
all 8303
all 8304
imp 8305 89
all 8306
imp 8307 89
imp 5125 89
all 8309
imp 820 89
all 8311
imp 8312 89
= 844 397
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
imp 386 8318
imp 8319 89
imp 8320 89
all 8321
imp 8322 89
all 8323
spec 414 276 1585
spec 8324 127 8325
spec 8313 5 8326
= 169 1149
imp 8328 89
all 8329
imp 8330 89
imp 6510 7991
imp 8331 8332
all 8333
all 8334
imp 8335 89
all 8336
imp 8337 89
= 169 6745
imp 8339 89
all 8340
imp 8341 89
+ 6750 17
= 5 8343
imp 8344 89
all 8345
imp 8346 89
imp 8347 89
imp 8342 8348
imp 8349 89
imp 8097 7991
imp 804 8351
all 8352
all 8353
imp 8354 89
imp 8350 8355
imp 8356 89
imp 8357 89
all 8358
= 225 276
imp 8360 89
all 8361
imp 8362 89
= 59 633
imp 8364 89
all 8365
imp 8366 89
imp 1599 8367
imp 423 8368
all 8369
* 684 633
s 8371
= 169 8372
imp 8373 89
all 8374
imp 8375 89
* 1 8372
+ 8377 17
= 5 8378
imp 8379 89
all 8380
imp 8381 89
imp 8382 89
imp 8376 8383
imp 8384 89
= 633 846
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
imp 843 8390
imp 8391 89
= 112 846
imp 8393 89
all 8394
imp 8395 89
imp 8396 89
imp 843 8397
imp 8398 89
imp 8392 8399
imp 7758 8400
all 8401
all 8402
imp 8403 89
imp 8385 8404
imp 8405 89
imp 8406 89
all 8407
imp 8408 89
imp 1599 8409
imp 8370 8410
imp 8363 8411
= 225 633
imp 8413 89
all 8414
imp 8415 89
= 59 640
imp 8417 89
all 8418
imp 8419 89
imp 455 8420
imp 423 8421
all 8422
= 5 6547
imp 8424 89
all 8425
imp 8426 89
imp 8427 89
imp 6545 8428
imp 8429 89
= 640 6503
imp 8431 89
all 8432
imp 8433 89
imp 8434 89
imp 6501 8435
imp 8436 89
= 112 6503
imp 8438 89
all 8439
imp 8440 89
imp 8441 89
imp 6501 8442
imp 8443 89
imp 8437 8444
imp 632 8445
all 8446
all 8447
imp 8448 89
imp 8430 8449
imp 8450 89
imp 8451 89
all 8452
imp 8453 89
imp 7929 8454
imp 8423 8455
imp 8416 8456
all 8457
= 811 642
imp 8459 89
all 8460
imp 8461 89
imp 8462 89
imp 639 8463
imp 8464 89
imp 8465 656
imp 632 8466
all 8467
all 8468
imp 8469 89
imp 628 8470
imp 8471 89
imp 8472 89
all 8473
imp 8474 89
imp 455 8475
imp 621 8476
imp 614 8477
all 8478
all 8479
spec 672 5 1585
spec 8480 112 8481
spec 8458 17 8482
spec 8412 1 8483
mp 496 8484 1585
= 8 640
imp 8486 89
all 8487
imp 8488 89
imp 8489 8367
imp 423 8490
spec 8491 1 1585
mp 423 8492 1585
= 128 633
imp 8494 89
all 8495
imp 8496 89
= 25 276
imp 8498 89
all 8499
imp 8500 89
imp 1864 108
imp 8501 8502
spec 125 1 1585
spec 124 112 8504
spec 8503 276 8505
mp 500 8506 1585
mp 8497 8507 1585
mp 7929 8493 8508
intro 8509
intro 8510
gen 8511
mp 507 8485 8512
= 7795 127
imp 8514 89
all 8515
imp 8516 89
= 25 811
imp 8518 89
all 8519
imp 8520 89
imp 7814 108
imp 8521 8522
spec 124 633 8504
spec 8523 112 8524
= 7 4669
imp 8526 89
all 8527
imp 8528 89
+ 4674 5
= 811 8530
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
imp 8529 8535
imp 8536 89
= 8 811
imp 8538 89
all 8539
imp 8540 89
imp 8537 8541
= 8 844
imp 8543 89
all 8544
imp 8545 89
imp 853 8546
all 8547
= 8 1917
imp 8549 89
all 8550
imp 8551 89
imp 7583 8552
all 8553
all 8554
spec 677 633 1585
spec 8555 276 8556
spec 8548 17 8557
spec 8542 1 8558
mp 5125 8559 1585
mp 8489 8525 8560
mp 8517 8561 1585
mp 500 8513 8562
= 169 879
imp 8564 89
all 8565
imp 8566 89
imp 6735 8399
imp 8567 8568
all 8569
all 8570
imp 8571 89
all 8572
imp 8573 89
spec 8572 1 1585
= 5 276
imp 8576 89
= 786 640
imp 8578 89
all 8579
imp 8580 89
= 633 7648
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
imp 7647 8586
imp 8587 89
= 127 7648
imp 8589 89
all 8590
imp 8591 89
imp 8592 89
imp 7647 8593
imp 8594 89
imp 8588 8595
imp 8581 8596
= 276 6503
imp 8598 89
all 8599
imp 8600 89
imp 8601 89
imp 6501 8602
imp 8603 89
imp 8437 8604
imp 7865 8605
all 8606
spec 8607 5 1585
spec 8597 1 8608
mp 804 8609 1585
= 7 6658
imp 8611 89
all 8612
imp 8613 89
+ 6663 5
= 3155 8615
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
imp 8614 8620
imp 8621 89
imp 8622 8588
imp 8581 8623
imp 6793 8437
imp 7865 8625
all 8626
spec 8627 5 1585
spec 8624 1 8628
mp 804 8629 1585
mp 6510 8630 1585
mp 8097 8610 8631
intro 8632
= 25 633
imp 8634 89
all 8635
imp 8636 89
imp 3658 89
imp 8638 1496
imp 121 8639
spec 210 5 1585
spec 8640 276 8641
spec 2726 276 2727
mp 8331 8643 1585
mp 8637 8642 8644
mp 8577 8645 1585
mp 804 8633 8646
mp 7991 1585 8647
intro 8648
* 6 811
s 8650
= 169 8651
imp 8652 89
all 8653
imp 8654 89
* 1 8651
+ 8656 17
= 127 8657
imp 8658 89
all 8659
imp 8660 89
imp 8661 89
imp 8655 8662
imp 8663 89
subst 3048 5 276 1585 3080
* 1149 844
s 8666
= 7 8667
imp 8668 89
all 8669
imp 8670 89
* 1 8667
+ 8672 5
= 1917 8673
imp 8674 89
all 8675
imp 8676 89
imp 8677 89
imp 8671 8678
imp 8679 89
* 879 811
s 8681
= 7 8682
imp 8683 89
all 8684
imp 8685 89
* 1 8682
+ 8687 5
= 127 8688
imp 8689 89
all 8690
imp 8691 89
imp 8692 89
imp 8686 8693
imp 8694 89
= 683 8667
imp 8696 89
all 8697
imp 8698 89
+ 8672 127
= 1917 8700
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
imp 8699 8705
imp 8706 89
* 879 1917
s 8708
= 1376 8709
imp 8710 89
all 8711
imp 8712 89
* 1 8709
+ 8714 276
= 3155 8715
imp 8716 89
all 8717
imp 8718 89
imp 8719 89
imp 8713 8720
imp 8721 89
= 7 8709
imp 8723 89
all 8724
imp 8725 89
+ 8714 5
= 3155 8727
imp 8728 89
all 8729
imp 8730 89
imp 8731 89
imp 8726 8732
imp 8733 89
imp 8734 4016
imp 8722 8735
* 957 3155
s 8737
= 169 8738
imp 8739 89
all 8740
imp 8741 89
* 1 8738
+ 8743 17
= 3714 8744
imp 8745 89
all 8746
imp 8747 89
imp 8748 89
imp 8742 8749
imp 8750 89
= 7 8738
imp 8752 89
all 8753
imp 8754 89
+ 8743 5
= 3714 8756
imp 8757 89
all 8758
imp 8759 89
imp 8760 89
imp 8755 8761
imp 8762 89
imp 8763 104
imp 8751 8764
all 8765
* 263 3714
s 8767
= 169 8768
imp 8769 89
all 8770
imp 8771 89
* 1 8768
+ 8773 17
= 3831 8774
imp 8775 89
all 8776
imp 8777 89
imp 8778 89
imp 8772 8779
imp 8780 89
= 7 8768
imp 8782 89
all 8783
imp 8784 89
+ 8773 5
= 3831 8786
imp 8787 89
all 8788
imp 8789 89
imp 8790 89
imp 8785 8791
imp 8792 89
imp 8793 104
imp 8781 8794
all 8795
all 8796
= 4019 278
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
imp 275 8802
imp 8803 89
= 4019 738
imp 8805 89
all 8806
imp 8807 89
imp 8808 89
imp 737 8809
imp 8810 89
imp 8811 104
imp 8804 8812
all 8813
all 8814
all 8815
spec 751 844 1585
spec 8816 811 8817
spec 8797 276 8818
spec 8766 112 8819
spec 8736 1 8820
mp 8707 8821 1585
mp 8680 8822 1585
subst 8695 112 1 8823 1585
intro 8824
* 6 1917
s 8826
= 169 8827
imp 8828 89
all 8829
imp 8830 89
* 1 8827
+ 8832 17
= 3155 8833
imp 8834 89
all 8835
imp 8836 89
imp 8837 89
imp 8831 8838
imp 8839 89
= 1 633
refl 276
law 8842
subst 8841 276 5 8665 8843
subst 8840 5 276 8844 1585
mp 8680 8825 8845
subst 8664 276 5 8665 8846
mp 7991 1585 8847
intro 8848
mp 8577 8649 8849
intro 8850
dne 8851
intro 8852
intro 8853
gen 8854
gen 8855
mp 8335 8575 8856
intro 8857
intro 8858
mp 8354 1585 1585
intro 8860
intro 8861
mp 8356 1585 8862
intro 8863
dne 8864
mp 8354 8859 8865
intro 8866
mp 8350 1585 1585
intro 8868
intro 8869
mp 8356 1585 8870
intro 8871
dne 8872
mp 8350 8867 8873
intro 8874
mp 8357 8875 1585
mp 8574 1585 8876
intro 8877
gen 8878
mp 8359 8563 8879
intro 8880
dne 8881
mp 8338 1585 8882
intro 8883
gen 8884
mp 8310 8327 8885
intro 8886
dne 8887
mp 8308 1585 8888
intro 8889
gen 8890
mp 8220 8297 8891
intro 8892
dne 8893
intro 8894
= 25 168
imp 8896 89
all 8897
imp 8898 89
imp 186 108
imp 8899 8900
spec 124 193 8504
spec 8901 17 8902
spec 102 1 1585
mp 102 8903 8904
mp 559 8905 1585
mp 455 8895 8906
intro 8907
intro 8908
gen 8909
mp 8244 8296 8910
mp 8223 8231 8911
intro 8912
intro 8913
intro 8914
gen 8915
gen 8916
gen 8917
gen 8918
mp 785 8210 8919
intro 8920
+ 591 5
= 8922 276
imp 8923 89
all 8924
imp 8925 89
imp 8926 89
imp 737 8927
imp 8928 89
+ 591 17
= 8930 276
imp 8931 89
all 8932
imp 8933 89
imp 8934 89
imp 275 8935
imp 8936 89
= 786 6745
imp 8938 89
all 8939
imp 8940 89
* 6745 1
+ 8942 112
= 8943 633
imp 8944 89
all 8945
imp 8946 89
imp 8947 89
imp 8941 8948
imp 8949 89
+ 8942 5
= 8951 633
imp 8952 89
all 8953
imp 8954 89
imp 8955 89
imp 6749 8956
imp 8957 89
imp 8958 3658
imp 8950 8959
* 8372 1
+ 8961 17
= 8962 640
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
imp 8376 8967
imp 8968 89
= 7 8372
imp 8970 89
all 8971
imp 8972 89
+ 8961 5
= 8974 640
imp 8975 89
all 8976
imp 8977 89
imp 8978 89
imp 8973 8979
imp 8980 89
imp 8981 104
imp 8969 8982
all 8983
= 708 811
imp 8985 89
all 8986
imp 8987 89
imp 8988 89
imp 707 8989
imp 8990 89
= 368 811
imp 8992 89
all 8993
imp 8994 89
imp 8995 89
imp 366 8996
imp 8997 89
imp 8998 104
imp 8991 8999
all 9000
all 9001
spec 727 127 1585
spec 9002 381 9003
spec 8984 5 9004
spec 8960 1 9005
imp 6758 8958
* 635 1
+ 9008 5
= 9009 640
imp 9010 89
all 9011
imp 9012 89
imp 9013 89
imp 639 9014
imp 9015 89
imp 649 9016
all 9017
= 811 397
imp 9019 89
all 9020
imp 9021 89
imp 9022 89
imp 386 9023
imp 9024 89
= 388 811
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
imp 386 9030
imp 9031 89
imp 9025 9032
all 9033
all 9034
spec 732 127 1585
spec 9035 112 9036
spec 9018 17 9037
spec 9007 5 9038
mp 285 9039 1585
mp 8937 9006 9040
spec 9007 1 9038
mp 745 9042 1585
mp 8929 9041 9043
intro 9044
intro 9045
gen 9046
gen 9047
gen 9048
gen 9049
gen 9050
mp 752 8921 9051
intro 9052
mp 386 1585 1585
intro 9054
intro 9055
mp 403 1585 9056
intro 9057
dne 9058
mp 386 1585 9059
mp 401 1585 1585
intro 9061
intro 9062
mp 403 1585 9063
intro 9064
dne 9065
spec 8932 1 1585
* 271 5
+ 9068 17
= 9069 1
subst 3929 127 397 1585 3931
= 9069 42
= 591 277
spec 66 382 1585
spec 9073 1 9074
refl 388
law 9076
subst 9072 387 396 9075 9077
subst 9070 397 127 9071 9078
mp 389 9067 9079
intro 9080
mp 8934 1585 9081
intro 9082
gen 9083
mp 400 9066 9084
intro 9085
dne 9086
mp 392 9060 9087
intro 9088
intro 9089
gen 9090
gen 9091
gen 9092
gen 9093
mp 733 9053 9094
intro 9095
imp 694 89
all 9097
+ 689 17
= 690 9099
= 2155 2226
imp 9101 3924
+ 1 276
= 9103 13
= 276 5
imp 9104 9105
all 9106
spec 46 112 1585
spec 9107 17 9108
spec 9102 689 9109
+ 4364 127
= 9111 1
* 684 1
+ 9113 112
+ 4364 112
= 9114 9115
imp 455 3658
imp 121 9117
spec 214 5 1585
spec 9118 1 9119
= 786 684
imp 9121 89
all 9122
imp 9123 89
= 683 1149
imp 9125 89
all 9126
imp 9127 89
+ 927 112
= 9129 633
+ 9113 127
= 9131 633
imp 9132 204
imp 9130 9133
imp 9128 9134
= 1376 879
imp 9136 89
all 9137
imp 9138 89
+ 1150 127
= 9140 640
* 1149 1
+ 9142 276
= 9143 640
imp 9144 204
imp 9141 9145
imp 9139 9146
all 9147
= 2129 957
imp 9149 89
all 9150
imp 9151 89
+ 1926 276
= 9153 811
* 879 1
+ 9155 17
= 9156 811
imp 9157 204
imp 9154 9158
imp 9152 9159
all 9160
all 9161
= 683 1180
imp 9163 89
all 9164
imp 9165 89
+ 3298 112
= 9167 844
* 957 1
+ 9169 17
= 9170 844
imp 9171 204
imp 9168 9172
imp 9166 9173
all 9174
all 9175
all 9176
= 690 1917
= 693 1917
imp 9179 204
imp 9178 9180
imp 688 9181
all 9182
all 9183
all 9184
all 9185
spec 702 276 1585
spec 9186 127 9187
spec 9177 17 9188
spec 9162 112 9189
spec 9148 1 9190
spec 9135 5 9191
mp 9124 9192 1585
mp 694 9193 1585
mp 691 9194 1585
mp 108 9120 9195
= 1376 1149
imp 9197 89
all 9198
imp 9199 89
= 9111 633
= 9114 633
imp 9202 455
imp 9201 9203
imp 9200 9204
= 2129 879
imp 9206 89
all 9207
imp 9208 89
+ 1150 276
= 9210 640
+ 9142 127
= 9212 640
imp 9213 204
imp 9211 9214
imp 9209 9215
all 9216
= 2338 957
imp 9218 89
all 9219
imp 9220 89
+ 1926 633
= 9222 811
imp 9223 9158
imp 9221 9224
all 9225
all 9226
spec 9177 112 9188
spec 9227 17 9228
spec 9217 5 9229
spec 9205 1 9230
mp 688 9231 1585
mp 691 9232 1585
mp 694 9233 1585
mp 204 9196 9234
subst 3048 5 1 9235 3080
subst 2802 1 5 9236 2804
refl 9099
law 9238
subst 9116 5 1 9237 9239
= 1 9129
refl 693
law 9242
subst 9241 693 276 1585 9243
subst 3926 693 9099 9240 9244
subst 9112 276 9099 9245 1585
mp 9100 9110 9246
mp 3713 1585 9247
intro 9248
gen 9249
mp 9098 1585 9250
intro 9251
dne 9252
mp 37 1585 9253
intro 9254
gen 9255
mp 711 1585 9256
intro 9257
dne 9258
intro 9259
mp 719 1585 1585
intro 9261
intro 9262
mp 721 1585 9263
intro 9264
dne 9265
mp 719 9260 9266
intro 9267
mp 366 1585 1585
intro 9269
intro 9270
mp 721 1585 9271
intro 9272
dne 9273
mp 366 9268 9274
intro 9275
mp 722 9276 1585
intro 9277
mp 712 1585 1585
intro 9279
intro 9280
mp 714 1585 9281
intro 9282
dne 9283
mp 712 9278 9284
intro 9285
mp 707 1585 1585
intro 9287
intro 9288
mp 714 1585 9289
intro 9290
dne 9291
mp 707 9286 9292
intro 9293
mp 715 9294 1585
intro 9295
intro 9296
gen 9297
gen 9298
gen 9299
gen 9300
mp 728 9096 9301
intro 9302
s 9111
+ 9304 1
= 9305 9111
imp 9306 89
all 9307
imp 9308 89
spec 181 690 1585
+ 9129 1
= 9311 9111
imp 9312 89
all 9313
imp 9314 89
= 9305 9129
imp 9316 89
all 9317
imp 9318 89
+ 4636 276
s 9320
+ 9321 1
* 1149 17
+ 9323 127
= 9322 9324
imp 9325 89
all 9326
imp 9327 89
+ 9324 1
= 9329 5
imp 9330 89
all 9331
imp 9332 89
= 9322 5
imp 9334 89
all 9335
imp 9336 89
imp 9333 9337
imp 9328 9338
+ 5158 633
s 9340
+ 9341 1
= 9342 17
imp 9343 89
all 9344
imp 9345 89
= 9342 5
imp 9347 89
all 9348
imp 9349 89
imp 108 9350
imp 9346 9351
all 9352
s 690
spec 125 9354 1585
spec 9353 693 9355
spec 9339 690 9356
+ 4364 684
+ 9358 1
= 9359 9129
imp 9360 89
all 9361
imp 9362 89
= 9305 9358
imp 9364 89
all 9365
imp 9366 89
+ 4636 1149
= 9322 9368
imp 9369 89
all 9370
imp 9371 89
+ 9368 1
= 9373 5
imp 9374 89
all 9375
imp 9376 89
imp 9377 9337
imp 9372 9378
+ 689 682
spec 9353 9380 9355
spec 9379 693 9381
+ 4364 682
+ 9383 1
= 9384 9358
imp 9385 89
all 9386
imp 9387 89
= 9305 9383
imp 9389 89
all 9390
imp 9391 89
+ 4636 684
= 9322 9393
imp 9394 89
all 9395
imp 9396 89
+ 9393 1
= 9398 5
imp 9399 89
all 9400
imp 9401 89
imp 9402 9337
imp 9397 9403
+ 689 263
spec 9353 9405 9355
spec 9404 9380 9406
= 9354 9405
= 9304 1
imp 9409 9337
spec 110 9354 1585
spec 9410 9405 9411
= 1 9383
addS 689 112
law 9414
refl 9405
law 9416
subst 9413 9405 9354 9415 9417
mp 9408 9412 9418
mp 9392 9407 9419
+ 4364 1
= 9421 4364
imp 9422 89
all 9423
imp 9424 89
+ 4636 1
= 9426 4636
imp 9427 89
all 9428
imp 9429 89
+ 4636 5
= 9398 9431
imp 9432 89
all 9433
imp 9434 89
imp 2126 9435
imp 9430 9436
+ 5158 1
= 9438 5158
imp 9439 89
all 9440
imp 9441 89
+ 5158 17
+ 9443 1
+ 5158 5
= 9444 9445
imp 9446 89
all 9447
imp 9448 89
imp 108 9449
imp 9442 9450
all 9451
+ 5208 1
= 9453 112
imp 9454 89
all 9455
imp 9456 89
+ 5208 17
+ 9458 1
= 9459 135
imp 9460 89
all 9461
imp 9462 89
imp 108 9463
imp 9457 9464
all 9465
all 9466
spec 144 689 1585
spec 9467 689 9468
spec 9452 263 9469
spec 9437 682 9470
spec 92 689 1585
mp 9425 9471 9472
mp 688 9473 1585
mp 9388 9420 9474
mp 9367 9382 9475
+ 927 1
= 9477 9129
imp 9478 89
all 9479
imp 9480 89
= 9359 927
imp 9482 89
all 9483
imp 9484 89
= 9373 9323
imp 9486 89
all 9487
imp 9488 89
+ 9323 1
= 9490 5
imp 9491 89
all 9492
imp 9493 89
imp 9494 9377
imp 9489 9495
+ 5158 879
+ 9497 1
= 9498 17
imp 9499 89
all 9500
imp 9501 89
= 9498 5
imp 9503 89
all 9504
imp 9505 89
imp 108 9506
imp 9502 9507
all 9508
spec 125 9380 1585
spec 9509 692 9510
spec 9496 693 9511
* 684 168
+ 9513 1
= 9514 927
imp 9515 89
all 9516
imp 9517 89
= 9359 9513
imp 9519 89
all 9520
imp 9521 89
* 1149 263
= 9373 9523
imp 9524 89
all 9525
imp 9526 89
+ 9523 1
= 9528 5
imp 9529 89
all 9530
imp 9531 89
imp 9532 9377
imp 9527 9533
* 682 6
spec 9509 9535 9510
spec 9534 692 9536
= 9380 9535
= 9358 1
imp 9539 9377
spec 110 9380 1585
spec 9540 9535 9541
= 1 9513
mulS 682 5
law 9544
refl 9535
law 9546
subst 9543 9535 9380 9545 9547
mp 9538 9542 9548
mp 9522 9537 9549
= 1376 684
imp 9551 89
all 9552
imp 9553 89
= 2129 1149
imp 9555 89
all 9556
imp 9557 89
= 9528 1150
imp 9559 89
all 9560
imp 9561 89
imp 1496 9562
imp 9558 9563
= 2338 879
imp 9565 89
all 9566
imp 9567 89
* 879 17
+ 9569 1
= 9570 1926
imp 9571 89
all 9572
imp 9573 89
imp 108 9574
imp 9568 9575
all 9576
+ 957 1
= 9578 112
imp 9579 89
all 9580
imp 9581 89
* 957 17
+ 9583 1
= 9584 148
imp 9585 89
all 9586
imp 9587 89
imp 108 9588
imp 9582 9589
all 9590
all 9591
spec 157 682 1585
spec 9592 682 9593
spec 9577 6 9594
spec 9564 1 9595
spec 92 682 1585
mp 9554 9596 9597
mp 186 9598 1585
mp 9518 9550 9599
mp 9485 9512 9600
= 693 693
spec 9479 17 1585
mp 9602 9603 9243
intro 9604
mp 9481 9601 9605
mp 9363 9476 9606
mp 9319 9357 9607
= 693 690
= 9129 1
imp 9610 9333
spec 110 693 1585
spec 9611 690 9612
= 1 9111
refl 690
law 9615
subst 9614 690 276 1585 9616
subst 9610 276 690 9617 1585
mp 9609 9613 9618
mp 9315 9608 9619
mp 9309 9310 9620
intro 9621
imp 204 89
spec 679 5 1634
mp 9623 9624 1585
mp 186 9622 9625
intro 9626
dne 9627
intro 9628
intro 9629
intro 9630
gen 9631
gen 9632
gen 9633
gen 9634
gen 9635
gen 9636
mp 703 9303 9637
intro 9638
imp 2802 89
spec 210 1 1585
spec 209 5 9641
imp 463 455
spec 206 5 1585
spec 9643 1 9644
mp 200 9645 1585
mp 204 9642 9646
imp 3658 121
spec 110 5 1585
spec 9648 1 9649
subst 2802 1 5 1585 2804
mp 104 9650 9651
mp 108 1585 9652
intro 9653
mp 9640 9647 9654
intro 9655
gen 9656
gen 9657
mp 681 9639 9658
intro 9659
+ 5 396
= 9661 127
spec 8499 396 1585
* 5 271
+ 17 9664
= 9665 1
= 25 42
spec 15 5 1585
spec 9667 396 9668
subst 9666 397 127 9071 9669
mp 9662 9663 9670
intro 9671
mp 8501 1585 9672
intro 9673
gen 9674
mp 400 9066 9675
intro 9676
dne 9677
intro 9678
gen 9679
gen 9680
gen 9681
gen 9682
mp 678 9660 9683
intro 9684
* 7260 1
* 6745 17
s 9687
= 9686 9688
imp 9689 89
all 9690
imp 9691 89
imp 2011 9692
all 9693
imp 9694 89
all 9695
imp 204 504
imp 423 9697
all 9698
* 6 633
s 9700
* 9701 1
* 4586 17
s 9703
= 9702 9704
imp 9705 89
all 9706
imp 9707 89
imp 559 9708
all 9709
imp 9710 89
all 9711
imp 9712 89
imp 9699 9713
imp 496 9714
spec 576 17 1585
spec 9715 5 9716
mp 614 9717 1585
mp 621 9718 1585
+ 6750 112
= 5 9720
imp 9721 89
all 9722
imp 9723 89
imp 9724 89
imp 8941 9725
imp 9726 89
imp 820 7991
imp 804 9728
all 9729
all 9730
imp 9731 89
imp 9727 9732
imp 9733 89
imp 9734 89
all 9735
imp 9736 89
s 9068
* 270 276
+ 9739 17
* 9738 9740
+ 276 9741
= 9742 278
imp 9743 89
all 9744
imp 9745 89
imp 9746 89
imp 275 9747
imp 9748 89
* 8372 112
s 9750
* 8371 640
+ 9752 127
* 9751 9753
+ 640 9754
= 9755 642
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
imp 639 9760
imp 9761 89
imp 649 9762
imp 632 9763
all 9764
all 9765
imp 9766 89
imp 9749 9767
imp 9768 89
s 387
* 381 127
+ 9771 5
* 9770 9772
+ 127 9773
spec 9735 9774 1585
= 25 270
imp 9776 89
all 9777
imp 9778 89
spec 1831 381 1832
= 128 270
imp 9781 89
all 9782
imp 9783 89
= 113 276
imp 9785 89
all 9786
imp 9787 89
imp 1864 121
imp 9788 9789
spec 2037 112 2038
spec 9790 381 9791
mp 1655 9792 1585
+ 6333 1
= 9794 270
imp 9795 89
all 9796
imp 9797 89
= 128 6333
imp 9799 89
all 9800
imp 9801 89
= 1856 6356
imp 9803 89
all 9804
imp 9805 89
+ 6356 1
= 9807 5
imp 9808 89
all 9809
imp 9810 89
imp 9811 1864
imp 9806 9812
= 7780 17
imp 9814 89
all 9815
imp 9816 89
imp 108 7784
imp 9817 9818
all 9819
spec 125 112 1585
spec 9820 4555 9821
spec 9813 381 9822
= 112 4555
imp 4016 1864
spec 110 112 1585
spec 9825 4555 9826
= 1 6333
spec 56 112 1585
refl 4555
law 9830
subst 9828 4555 112 9829 9831
mp 9824 9827 9832
mp 9802 9823 9833
= 225 682
imp 9835 89
all 9836
imp 9837 89
= 9807 689
imp 9839 89
all 9840
imp 9841 89
imp 1864 9842
imp 9838 9843
= 225 684
imp 9845 89
all 9846
imp 9847 89
+ 5352 1
= 9849 927
imp 9850 89
all 9851
imp 9852 89
imp 108 9853
imp 9848 9854
all 9855
= 9849 148
imp 9857 89
all 9858
imp 9859 89
imp 108 9860
imp 614 9861
all 9862
all 9863
spec 157 51 1585
spec 9864 168 9865
spec 9856 112 9866
spec 9844 112 9867
spec 229 17 1585
mp 2049 9868 9869
mp 2233 9870 2275
mp 9798 9834 9871
mp 9784 9793 9872
mp 9779 9780 9873
mp 275 1585 9874
* 1 9772
+ 9876 127
* 9877 382
+ 9878 5
= 9774 9879
spec 9744 9877 1585
s 591
* 9882 9740
+ 276 9883
* 1 9740
+ 9885 276
* 9886 271
+ 9887 17
= 9884 9888
s 8942
* 6744 633
+ 9891 5
* 9890 9892
+ 633 9893
* 1 9892
+ 9895 633
* 9896 6745
+ 9897 5
= 9894 9898
all 9899
s 8961
* 8371 17
+ 9902 5
* 9901 9903
+ 17 9904
* 1 9903
+ 9906 17
* 9907 8372
+ 9908 5
= 9905 9909
all 9910
all 9911
spec 589 381 1585
spec 9912 127 9913
spec 9900 5 9914
spec 9889 1 9915
mp 9880 9881 9916
intro 9917
mp 9746 9875 9918
intro 9919
mp 9749 1585 9920
= 9008 9754
imp 9922 89
all 9923
imp 9924 89
* 6541 1
= 9926 5
imp 9927 89
all 9928
imp 9929 89
+ 811 5
= 9931 6547
imp 9932 89
all 9933
imp 9934 89
imp 9935 89
imp 6545 9936
imp 9937 89
imp 9930 9938
imp 6554 9939
+ 9891 112
* 9688 9941
= 169 6560
imp 9943 89
all 9944
imp 9945 89
+ 6565 17
= 844 9947
imp 9948 89
all 9949
imp 9950 89
imp 9951 89
imp 9946 9952
imp 9953 89
* 6560 1
= 9955 5
imp 9956 89
all 9957
imp 9958 89
+ 844 5
= 9960 9947
imp 9961 89
all 9962
imp 9963 89
imp 9964 89
imp 9946 9965
imp 9966 89
imp 9959 9967
imp 9954 9968
all 9969
* 4777 1
= 9971 5
imp 9972 89
all 9973
imp 9974 89
+ 1917 5
= 9976 4783
imp 9977 89
all 9978
imp 9979 89
imp 9980 89
imp 4781 9981
imp 9982 89
imp 9975 9983
imp 4790 9984
all 9985
all 9986
= 3155 278
imp 9988 89
all 9989
imp 9990 89
imp 9991 89
imp 275 9992
imp 9993 89
+ 3155 5
= 9995 278
imp 9996 89
all 9997
imp 9998 89
imp 9999 89
imp 275 10000
imp 10001 89
imp 595 10002
imp 9994 10003
all 10004
all 10005
all 10006
spec 609 633 1585
spec 10007 276 10008
spec 9987 5 10009
spec 9970 1 10010
spec 9940 9942 10011
mp 649 10012 1585
= 9008 9751
imp 10014 89
all 10015
imp 10016 89
* 1149 640
s 10018
* 10019 127
s 10020
= 9926 10021
imp 10022 89
all 10023
imp 10024 89
* 10021 5
= 9926 10026
imp 10027 89
all 10028
imp 10029 89
imp 10025 10030
= 9955 17
imp 10032 89
all 10033
imp 10034 89
= 9955 69
imp 10036 89
all 10037
imp 10038 89
imp 10035 10039
all 10040
spec 443 7260 1585
spec 10041 9688 10042
spec 10031 9941 10043
= 7 633
imp 10045 89
all 10046
imp 10047 89
* 6 640
s 10049
* 10050 1
= 10051 10021
imp 10052 89
all 10053
imp 10054 89
imp 10048 10055
spec 10056 5 1585
mp 632 10057 1585
mp 10017 10044 10058
mp 9925 10013 10059
intro 10060
intro 10061
gen 10062
gen 10063
mp 9766 9921 10064
intro 10065
mp 9769 9775 10066
intro 10067
mp 9737 1585 10068
intro 10069
gen 10070
mp 9696 9719 10071
intro 10072
dne 10073
intro 10074
intro 10075
intro 10076
gen 10077
gen 10078
gen 10079
gen 10080
mp 673 9685 10081
intro 10082
mp 275 1585 1585
intro 10084
intro 10085
mp 284 1585 10086
intro 10087
dne 10088
mp 275 1585 10089
mp 282 1585 1585
intro 10091
intro 10092
mp 284 1585 10093
intro 10094
dne 10095
+ 633 17
= 10097 9720
imp 10098 89
all 10099
imp 10100 89
= 8942 17
imp 10102 89
all 10103
+ 640 112
+ 8377 127
= 10105 10106
imp 10107 89
all 10108
imp 10109 89
* 8 6745
+ 10111 112
= 10097 10112
spec 10108 8 1585
* 18 8372
+ 10115 127
= 2226 10116
* 5 6745
+ 10118 112
= 1 640
refl 633
law 10121
subst 10120 633 10119 1585 10122
* 17 8372
+ 10124 127
+ 10125 1
= 10126 10116
* 8372 5
= 1 10128
refl 8942
law 10130
subst 10129 8942 17 1585 10131
subst 2283 17 8942 10132 2576
+ 10125 10128
= 10134 1
* 127 276
* 1 10136
* 1 276
* 5 10136
* 5 276
+ 10140 112
+ 10139 10141
+ 5 10142
+ 10138 10143
+ 10137 10144
+ 1 10145
= 1 10116
= 10116 1
+ 10139 10140
+ 5 10149
+ 10138 10150
+ 10137 10151
+ 1 10152
+ 10153 112
* 276 633
* 5 10155
* 5 633
* 17 10155
* 17 633
+ 10158 10159
+ 17 10160
+ 10157 10161
+ 10156 10162
+ 5 10163
+ 10164 127
= 10165 1
+ 10152 112
+ 1 10167
+ 10163 127
+ 5 10169
= 10170 8
= 10169 1
+ 10151 112
+ 10137 10173
+ 10162 127
+ 10156 10175
+ 10156 1
= 10176 10177
= 10175 1
+ 10150 112
+ 10138 10180
+ 10161 127
+ 10157 10182
+ 10157 1
= 10183 10184
= 10182 1
+ 10149 112
+ 5 10187
+ 10160 127
+ 17 10189
= 10190 25
+ 10160 1
+ 10159 1
+ 10158 10193
= 10192 10194
* 633 640
* 112 10196
+ 10197 5
+ 10198 1
+ 10197 8
= 10199 10200
all 10201
spec 23 10139 1585
spec 10202 10140 10203
spec 10195 112 10204
refl 10188
law 10206
subst 10191 10187 10142 10205 10207
+ 10161 1
+ 17 10192
= 10209 10210
+ 112 8
= 159 10212
all 10213
spec 23 5 1585
spec 10214 10149 10215
spec 10211 112 10216
subst 10186 10188 10143 10208 10217
refl 10181
law 10219
subst 10185 10180 10143 10218 10220
+ 10162 1
+ 10157 10209
= 10222 10223
* 17 640
+ 10225 5
+ 10226 1
+ 10225 8
= 10227 10228
all 10229
spec 23 10138 1585
spec 10230 10150 10231
spec 10224 112 10232
subst 10179 10181 10144 10221 10233
refl 10174
law 10235
subst 10178 10173 10144 10234 10236
+ 10163 1
+ 10156 10222
= 10238 10239
* 17 10196
+ 10241 5
+ 10242 1
+ 10241 8
= 10243 10244
all 10245
spec 23 10137 1585
spec 10246 10151 10247
spec 10240 112 10248
subst 10172 10174 10145 10237 10249
refl 10168
law 10251
subst 10171 10167 10145 10250 10252
+ 10164 1
+ 5 10238
= 10254 10255
spec 23 1 1585
spec 22 10152 10257
spec 10256 112 10258
subst 10166 10168 10146 10253 10259
= 10116 2155
= 10115 1
+ 10136 276
+ 51 10263
* 13 10264
+ 10155 633
+ 51 10266
* 7044 10267
= 10268 1
+ 10137 10138
+ 1 10270
+ 10271 10150
+ 10156 10157
+ 5 10273
+ 10274 10161
= 10275 1
+ 10270 10150
+ 1 10277
+ 10273 10161
+ 5 10279
= 10280 8
+ 10273 1
+ 10156 10184
= 10282 10283
spec 10246 10138 10247
spec 10284 10150 10285
refl 10278
law 10287
subst 10281 10277 10152 10286 10288
+ 10274 1
+ 5 10282
= 10290 10291
spec 22 10270 10257
spec 10292 10150 10293
subst 10276 10278 10153 10289 10294
* 1 10264
* 5 10264
+ 10296 10297
* 5 10267
* 17 10267
+ 10299 10300
= 10301 1
+ 10271 10297
+ 10274 10300
= 10304 10290
= 10300 1
* 5 51
* 5 10263
+ 10307 10308
* 17 51
* 17 10266
+ 10310 10311
= 10312 1
+ 5 10308
+ 17 10311
= 10315 25
+ 10155 1
* 17 10317
+ 10158 70
= 10318 10319
* 112 8
+ 148 432
= 10321 10322
all 10323
spec 74 5 1585
spec 10324 10136 10325
spec 10320 276 10326
refl 10314
law 10328
subst 10316 10308 10149 10327 10329
+ 1 10311
= 10312 10331
spec 53 5 1585
refl 10309
law 10334
subst 10332 10307 5 10333 10335
subst 10313 10314 10150 10330 10336
* 17 225
+ 10310 70
= 10338 10339
spec 10324 51 10325
spec 10340 10263 10341
subst 10306 10309 10150 10337 10342
refl 10303
law 10344
subst 10305 10297 10150 10343 10345
+ 1 10300
= 10301 10347
= 10299 1
* 1 10263
+ 52 10350
* 5 10266
+ 10307 10352
= 10353 1
+ 1 10350
+ 5 10352
= 10356 8
* 5 10317
+ 10156 59
= 10358 10359
spec 74 1 1585
spec 73 10136 10361
spec 10360 276 10362
refl 10355
law 10364
subst 10357 10350 10270 10363 10365
+ 1 10352
= 10353 10367
spec 53 1 1585
refl 10351
law 10370
subst 10368 52 1 10369 10371
subst 10354 10355 10271 10366 10372
* 5 225
+ 10307 59
= 10374 10375
spec 73 51 10361
spec 10376 10263 10377
subst 10349 10351 10271 10373 10378
refl 10298
law 10380
subst 10348 10296 10271 10379 10381
subst 10302 10303 10272 10346 10382
* 7044 1
+ 59 70
= 10384 10385
spec 80 1 1585
spec 79 5 10387
spec 10386 10264 10388
subst 10269 10298 10272 10383 10389
subst 10269 10272 10153 10295 10390
* 13 6745
* 7044 8372
= 10393 10384
= 8372 1
+ 10263 51
+ 10266 51
= 10397 1
+ 51 276
+ 10136 10399
+ 10155 225
+ 51 10317
= 10401 10402
+ 10196 8
+ 10196 1
+ 5 10405
= 10404 10406
all 10407
spec 34 10136 1585
spec 10408 51 10409
spec 10403 276 10410
+ 276 51
+ 10136 10412
+ 633 51
+ 10155 10414
= 10415 10317
+ 1 633
= 7780 10417
spec 15 276 1585
spec 10418 51 10419
refl 10413
law 10421
subst 10416 10412 10399 10420 10422
+ 10266 1
+ 10155 7780
= 10424 10425
+ 10196 5
+ 10427 1
= 10428 10404
all 10429
spec 23 10136 1585
spec 10430 276 10431
spec 10426 51 10432
subst 10398 10413 10400 10423 10433
subst 10398 10400 10264 10411 10434
s 10263
= 1 10397
+ 10263 0
s 10438
+ 10266 0
s 10440
= 10441 193
add0 10263
law 10443
refl 10439
law 10445
subst 10442 10438 10263 10444 10446
addS 10263 0
law 10448
subst 10398 10439 10436 10447 10449
refl 10396
law 10451
subst 10437 10396 10436 10450 10452
= 8372 193
= 8371 1
+ 51 127
* 10456 276
* 10399 633
= 10458 1
+ 276 10136
spec 10418 10136 10419
+ 6356 10136
* 51 633
+ 10463 10155
+ 1 10155
= 10464 10465
spec 56 276 1585
refl 10462
law 10468
subst 10466 6356 276 10467 10469
* 10399 1
* 276 1
+ 55 10472
= 10471 10473
+ 51 5
* 10475 1
+ 55 59
= 10476 10477
all 10478
spec 80 51 1585
spec 10479 127 10480
spec 10474 276 10481
subst 10459 10462 10460 10470 10482
subst 10459 10460 10263 10461 10483
* 1 633
= 8371 10485
= 684 1
= 1856 9103
spec 15 127 1585
spec 10488 51 10489
= 1 10412
= 10412 1
+ 276 0
s 10493
= 10494 193
add0 127
law 10496
refl 2165
law 10498
subst 10495 2164 127 10497 10499
addS 127 0
law 10501
subst 10492 2165 682 10500 10502
refl 2159
law 10504
subst 10491 2159 682 10503 10505
subst 10487 2159 10456 10490 10506
refl 6744
law 10508
subst 10486 682 10456 10507 10509
subst 10455 10457 10263 10484 10510
refl 6745
law 10512
subst 10454 6744 10263 10511 10513
subst 10395 10436 10396 10453 10514
subst 10395 10396 10264 10435 10515
refl 10392
law 10517
subst 10394 6745 10264 10516 10518
= 10115 8377
spec 9667 1 9668
refl 10111
law 10522
subst 10520 8 13 10521 10523
subst 10262 10392 10265 10519 10524
subst 10262 10265 10153 10391 10525
refl 10112
law 10527
subst 10261 10111 10153 10526 10528
subst 10148 10154 10146 10260 10529
subst 10147 10112 10146 10530 10528
+ 10143 10271
+ 10159 127
+ 10158 10533
+ 17 10534
+ 10535 10274
= 10536 1
+ 10138 10142
+ 10137 10538
+ 1 10539
+ 5 10540
+ 10157 10534
+ 10156 10542
+ 5 10543
+ 17 10544
= 10545 1
+ 5 10539
+ 1 10547
+ 17 10543
+ 5 10549
= 10550 8
= 10549 1
+ 5 10538
+ 10137 10553
+ 17 10542
+ 10156 10555
= 10556 10177
+ 17 10184
+ 10157 25
= 10558 10559
+ 5 113
= 10212 10561
all 10562
spec 34 5 1585
spec 10563 10138 10564
spec 10560 10142 10565
refl 10554
law 10567
subst 10557 10553 10144 10566 10568
+ 17 10177
+ 10156 25
= 10570 10571
spec 10563 10137 10564
spec 10572 10538 10573
subst 10552 10554 10145 10569 10574
refl 10548
law 10576
subst 10551 10547 10145 10575 10577
spec 10563 1 10564
spec 32 10539 10579
subst 10546 10548 10146 10578 10580
+ 10142 10271
+ 5 10582
+ 10534 10274
+ 17 10584
= 10585 25
= 10584 1
+ 10138 10141
+ 10137 10588
+ 1 10589
+ 10139 10590
+ 10157 10533
+ 10156 10592
+ 5 10593
+ 10158 10594
= 10595 1
+ 10139 10589
+ 1 10597
+ 10158 10593
+ 5 10599
= 10600 8
= 10599 1
+ 10139 10588
+ 10137 10603
+ 10158 10592
+ 10156 10605
= 10606 10177
+ 10158 10184
+ 10158 1
+ 10157 10609
= 10608 10610
+ 10197 1
+ 5 10612
= 10200 10613
all 10614
spec 34 10139 1585
spec 10615 10138 10616
spec 10611 10141 10617
refl 10604
law 10619
subst 10607 10603 10538 10618 10620
+ 10158 10177
+ 10156 10609
= 10622 10623
spec 10615 10137 10616
spec 10624 10588 10625
subst 10602 10604 10539 10621 10626
refl 10598
law 10628
subst 10601 10597 10539 10627 10629
+ 10158 8
+ 5 10609
= 10631 10632
spec 10615 1 10616
spec 10633 10589 10634
subst 10596 10598 10540 10630 10635
+ 10141 10271
+ 10139 10637
+ 10533 10274
+ 10158 10639
= 10640 10609
= 10639 1
+ 10138 112
+ 10137 10643
+ 1 10644
+ 10140 10645
+ 10157 127
+ 10156 10647
+ 5 10648
+ 10159 10649
= 10650 1
+ 10140 10644
+ 1 10652
+ 10159 10648
+ 5 10654
= 10655 8
= 10654 1
+ 10140 10643
+ 10137 10658
+ 10159 10647
+ 10156 10660
= 10661 10177
+ 10159 10184
+ 10157 10193
= 10663 10664
* 112 640
+ 10666 8
+ 10666 1
+ 5 10668
= 10667 10669
all 10670
spec 34 10140 1585
spec 10671 10138 10672
spec 10665 112 10673
refl 10659
law 10675
subst 10662 10658 10588 10674 10676
+ 10159 10177
+ 10156 10193
= 10678 10679
spec 10671 10137 10672
spec 10680 10643 10681
subst 10657 10659 10589 10677 10682
refl 10653
law 10684
subst 10656 10652 10589 10683 10685
+ 10159 8
+ 5 10193
= 10687 10688
spec 10671 1 10672
spec 10689 10644 10690
subst 10651 10653 10590 10686 10691
+ 112 10271
+ 10140 10693
+ 127 10274
+ 10159 10695
= 10696 10193
= 10695 1
+ 112 10270
+ 1 10699
+ 127 10273
+ 5 10701
= 10702 8
= 10701 1
+ 112 10138
+ 10137 10705
+ 127 10157
+ 10156 10707
= 10708 10177
spec 2156 10138 2157
refl 10706
law 10711
subst 10709 10705 10643 10710 10712
+ 127 10177
+ 10156 128
= 10714 10715
+ 276 8
+ 5 1856
= 10717 10718
all 10719
spec 34 112 1585
spec 10720 10137 10721
spec 10716 10138 10722
subst 10704 10706 10644 10713 10723
refl 10700
law 10725
subst 10703 10699 10644 10724 10726
+ 127 8
+ 5 128
= 10728 10729
spec 10720 1 10721
spec 10730 10270 10731
subst 10698 10700 10645 10727 10732
refl 10694
law 10734
subst 10697 10693 10645 10733 10735
+ 10533 1
+ 10159 128
= 10737 10738
+ 10666 5
+ 10740 1
= 10741 10667
all 10742
spec 23 10140 1585
spec 10743 112 10744
spec 10739 10271 10745
subst 10642 10694 10646 10736 10746
subst 10642 10646 10590 10692 10747
refl 10638
law 10749
subst 10641 10637 10590 10748 10750
+ 10534 1
+ 10158 10737
= 10752 10753
spec 10202 10141 10203
spec 10754 10271 10755
subst 10587 10638 10591 10751 10756
subst 10587 10591 10540 10636 10757
refl 10583
law 10759
subst 10586 10582 10540 10758 10760
+ 10535 1
+ 17 10752
= 10762 10763
spec 10214 10142 10215
spec 10764 10271 10765
subst 10537 10583 10541 10761 10766
subst 10537 10541 10146 10581 10767
+ 10143 8942
+ 10535 10128
= 10770 10762
= 10128 1
* 10264 1
* 10267 5
= 10774 1
* 10263 1
+ 55 10776
* 10266 5
+ 231 10778
= 10779 1
+ 1 10776
+ 5 10778
= 10782 8
= 10778 1
* 10136 1
+ 10785 10472
* 10155 5
* 633 5
+ 10787 10788
= 10789 1
+ 10137 10472
+ 10156 10788
= 10792 10177
* 633 1
= 10794 10485
spec 66 276 1585
spec 10795 1 10796
refl 10791
law 10798
subst 10793 10472 10138 10797 10799
+ 1 10788
= 10789 10801
= 10787 1
* 127 10138
* 276 10157
= 10805 1
* 1 127
* 10807 276
* 10140 1
* 5 10472
= 10809 10810
spec 86 1 1585
spec 85 127 10812
spec 10811 276 10813
* 127 1
* 10815 276
* 276 5
* 10817 633
= 10818 10485
= 10472 10138
spec 66 127 1585
spec 10820 1 10821
refl 10816
law 10823
subst 10819 10815 10807 10822 10824
= 1 10818
* 10817 1
* 276 59
= 10827 10828
* 10788 1
* 633 59
= 10830 10831
all 10832
spec 86 127 1585
spec 10833 1 10834
spec 10829 276 10835
subst 10826 10816 10804 10836 10824
subst 10806 10816 10808 10825 10837
subst 10806 10808 10137 10814 10838
* 127 10472
* 276 10788
= 10841 10472
refl 10840
law 10843
subst 10842 10472 10138 10797 10844
* 10155 1
* 276 10794
= 10846 10847
spec 10833 276 10834
spec 10848 1 10849
subst 10803 10840 10804 10845 10850
subst 10803 10804 10137 10839 10851
refl 10786
law 10853
subst 10802 10785 10137 10852 10854
subst 10790 10791 10270 10800 10855
* 10266 1
+ 10846 10794
= 10857 10858
* 10427 1
* 10196 1
+ 10861 59
= 10860 10862
all 10863
spec 80 10136 1585
spec 10864 276 10865
spec 10859 1 10866
subst 10784 10786 10270 10856 10867
refl 10781
law 10869
subst 10783 10776 10270 10868 10870
+ 1 10778
= 10779 10872
spec 56 1 1585
refl 10777
law 10875
subst 10873 55 1 10874 10876
subst 10780 10781 10271 10871 10877
* 10267 1
+ 55 10857
= 10879 10880
spec 10479 10263 10480
spec 10881 1 10882
subst 10775 10777 10271 10878 10883
= 10128 64
subst 10885 6745 10264 10516 10131
subst 10772 10773 10271 10884 10886
refl 10769
law 10888
subst 10771 8942 10271 10887 10889
+ 1 10128
= 10134 10891
= 10125 1
= 10125 2155
= 10124 1
= 10124 70
refl 10118
law 10897
subst 10896 6745 10264 10516 10898
subst 10895 10297 10150 10343 10899
refl 10119
law 10901
subst 10894 10118 10150 10900 10902
subst 10893 10180 10143 10218 10903
+ 10119 8942
refl 10905
law 10906
subst 10892 10119 10143 10904 10907
subst 10135 10769 10532 10890 10908
subst 10135 10532 10146 10768 10909
subst 10135 10146 10112 10531 10910
subst 10127 8942 17 10133 10911
subst 10117 10119 633 10123 10912
mp 10113 10114 10913
intro 10914
mp 10110 1585 10915
intro 10916
gen 10917
mp 10104 1585 10918
intro 10919
dne 10920
mp 10101 1585 10921
intro 10922
gen 10923
mp 281 10096 10924
intro 10925
dne 10926
mp 600 10090 10927
intro 10928
intro 10929
intro 10930
gen 10931
gen 10932
gen 10933
gen 10934
gen 10935
mp 610 10083 10936
intro 10937
* 127 112
+ 10939 17
* 787 10940
+ 112 10941
= 10942 1
* 5 112
* 1 10944
* 17 112
* 1 10946
* 112 112
* 17 10948
* 1 10949
+ 17 10946
+ 5 10951
+ 10950 10952
+ 10947 10953
+ 10945 10954
+ 64 10955
* 5 10940
+ 10957 112
* 10958 682
+ 10959 17
= 1 10960
= 10960 1
+ 10950 10951
+ 10947 10963
+ 10945 10964
+ 64 10965
+ 10966 5
* 5 17
* 17 127
* 5 10969
* 112 127
* 5 10971
* 127 127
* 112 10973
* 5 10974
+ 112 10971
+ 10975 10976
+ 10972 10977
+ 10970 10978
+ 10968 10979
+ 10980 17
= 10981 1
+ 10965 5
+ 64 10983
+ 10979 17
+ 10968 10985
+ 10968 1
= 10986 10987
= 10985 1
+ 10964 5
+ 10945 10990
+ 10978 17
+ 10970 10992
+ 10970 1
= 10993 10994
= 10992 1
+ 10963 5
+ 10947 10997
+ 10977 17
+ 10972 10999
+ 10972 1
= 11000 11001
= 10999 1
+ 10951 5
+ 10950 11004
+ 10976 17
+ 10975 11006
+ 10975 1
= 11007 11008
= 11006 1
+ 5 10946
+ 17 11011
+ 112 25
+ 17 113
= 11013 11014
all 10730
spec 34 17 1585
spec 11016 5 11017
spec 11015 10946 11018
+ 10946 5
+ 17 11020
+ 10971 17
+ 112 11022
= 11023 113
+ 10971 1
+ 1 10971
= 11025 11026
spec 15 10946 1585
spec 11027 5 11028
refl 11021
law 11030
subst 11024 11020 11011 11029 11031
+ 10976 1
+ 112 11025
= 11033 11034
+ 2668 1
= 11036 10728
all 11037
spec 23 17 1585
spec 11038 10946 11039
spec 11035 5 11040
subst 11010 11021 11012 11032 11041
subst 11010 11012 10952 11019 11042
refl 11005
law 11044
subst 11009 11004 10952 11043 11045
+ 10977 1
+ 10975 11033
= 11047 11048
* 276 276
* 127 11050
* 17 11051
+ 11052 5
+ 11053 1
+ 11052 8
= 11054 11055
all 11056
spec 23 10950 1585
spec 11057 10951 11058
spec 11049 5 11059
subst 11003 11005 10953 11046 11060
refl 10998
law 11062
subst 11002 10997 10953 11061 11063
+ 10978 1
+ 10972 11047
= 11065 11066
* 17 10136
+ 11068 5
+ 11069 1
+ 11068 8
= 11070 11071
all 11072
spec 23 10947 1585
spec 11073 10963 11074
spec 11067 5 11075
subst 10996 10998 10954 11064 11076
refl 10991
law 11078
subst 10995 10990 10954 11077 11079
+ 10979 1
+ 10970 11065
= 11081 11082
* 112 276
* 17 11084
+ 11085 5
+ 11086 1
+ 11085 8
= 11087 11088
all 11089
spec 23 10945 1585
spec 11090 10964 11091
spec 11083 5 11092
subst 10989 10991 10955 11080 11093
refl 10984
law 11095
subst 10988 10983 10955 11094 11096
+ 10980 1
+ 10968 11081
= 11098 11099
+ 11020 1
+ 10946 8
= 11101 11102
all 11103
spec 23 64 1585
spec 11104 10965 11105
spec 11100 5 11106
subst 10982 10984 10956 11097 11107
= 10960 42
= 10959 1
+ 10947 17
+ 64 11111
* 11112 2151
+ 10972 112
+ 10968 11114
* 11115 10456
= 11116 1
+ 64 10945
+ 11118 10964
+ 10968 10970
+ 11120 1
+ 10968 10994
= 11121 11122
spec 11104 10945 11105
spec 11123 10964 11124
* 64 2151
* 11111 2151
+ 11126 11127
* 10968 10456
* 11114 10456
+ 11129 11130
= 11131 1
+ 11118 11127
+ 11120 11130
= 11134 11121
= 11130 1
+ 10947 10950
+ 11137 10951
+ 10972 10975
+ 11139 1
+ 10972 11008
= 11140 11141
spec 11073 10950 11074
spec 11142 10951 11143
* 10947 2151
* 17 2151
+ 11145 11146
* 10972 10456
* 112 10456
+ 11148 11149
= 11150 1
+ 11137 11146
+ 11139 11149
= 11153 11140
= 11149 1
+ 10310 10946
* 112 51
+ 11157 10971
= 11158 11026
spec 53 17 1585
refl 11156
law 11161
subst 11159 10310 17 11160 11162
* 112 225
+ 11157 432
= 11164 11165
* 127 8
* 127 5
+ 11168 10815
= 11167 11169
all 11170
spec 74 17 1585
spec 11171 51 11172
spec 11166 112 11173
subst 11155 11156 10951 11163 11174
refl 11152
law 11176
subst 11154 11146 10951 11175 11177
+ 1 11149
= 11150 11179
= 11148 1
* 10947 51
* 10947 112
+ 11182 11183
* 10972 51
* 10972 127
+ 11185 11186
= 11187 1
+ 10947 11183
+ 10972 11186
= 11190 11001
= 11186 1
* 10946 112
* 1 11193
* 10971 127
* 5 11195
= 11196 59
* 10971 1
* 112 10815
= 11198 11199
* 11168 1
* 127 59
= 11201 11202
all 11203
spec 86 17 1585
spec 11204 112 11205
spec 11200 112 11206
refl 11194
law 11208
subst 11197 11193 10949 11207 11209
* 10972 1
* 5 11198
= 11211 11212
spec 85 10946 10812
spec 11213 112 11214
subst 11192 11194 10950 11210 11215
refl 11189
law 11217
subst 11191 11183 10950 11216 11218
+ 1 11186
= 11187 11220
spec 53 10947 1585
refl 11184
law 11223
subst 11221 11182 10947 11222 11224
subst 11188 11189 11137 11219 11225
* 10972 225
+ 11185 11211
= 11227 11228
* 11068 8
* 11068 5
* 11068 1
+ 11231 11232
= 11230 11233
all 11234
spec 74 10947 1585
spec 11235 51 11236
spec 11229 112 11237
subst 11181 11184 11137 11226 11238
refl 11147
law 11240
subst 11180 11145 11137 11239 11241
subst 11151 11152 11138 11178 11242
* 11114 1
+ 11211 432
= 11244 11245
* 11069 1
+ 11232 59
= 11247 11248
all 11249
spec 80 10947 1585
spec 11250 17 11251
spec 11246 2151 11252
subst 11136 11147 11138 11243 11253
subst 11136 11138 10964 11144 11254
refl 11133
law 11256
subst 11135 11127 10964 11255 11257
+ 1 11130
= 11131 11259
= 11129 1
* 64 51
* 64 112
+ 11262 11263
* 10968 51
* 10968 127
+ 11265 11266
= 11267 1
+ 64 11263
+ 10968 11266
= 11270 10987
* 10968 1
* 5 70
= 11272 11273
spec 85 5 10812
spec 11274 112 11275
refl 11269
law 11277
subst 11271 11263 10945 11276 11278
+ 1 11266
= 11267 11280
spec 53 64 1585
refl 11264
law 11283
subst 11281 11262 64 11282 11284
subst 11268 11269 11118 11279 11285
* 10968 225
+ 11265 11272
= 11287 11288
* 10946 8
* 10946 5
* 10946 1
+ 11291 11292
= 11290 11293
all 11294
spec 74 64 1585
spec 11295 51 11296
spec 11289 112 11297
subst 11261 11264 11118 11286 11298
refl 11128
law 11300
subst 11260 11126 11118 11299 11301
subst 11132 11133 11119 11258 11302
* 11115 1
+ 11272 11244
= 11304 11305
* 11020 1
+ 11292 59
= 11307 11308
all 11309
spec 80 64 1585
spec 11310 11111 11311
spec 11306 2151 11312
subst 11117 11128 11119 11303 11313
subst 11117 11119 10966 11125 11314
* 11112 263
* 11115 682
= 11317 11304
refl 11316
law 11319
subst 11318 263 2151 2186 11320
* 1 682
= 10959 11322
= 10958 1
+ 64 10947
+ 11325 17
+ 10968 10972
+ 11327 1
+ 10968 11001
= 11328 11329
spec 11104 10947 11105
spec 11330 17 11331
= 10958 2226
= 10957 1
* 1 11011
* 5 25
+ 10968 59
= 11336 11337
spec 73 5 10361
spec 11338 10946 11339
= 10957 59
= 10940 1
= 10940 42
= 10815 10807
spec 66 112 1585
spec 11344 17 11345
refl 579
law 11347
subst 11343 485 10946 11346 11348
subst 11342 11020 11011 11029 11349
refl 582
law 11351
subst 11341 579 11011 11350 11352
subst 11334 11335 11325 11340 11353
refl 583
law 11355
subst 11333 582 11325 11354 11356
subst 11324 11326 11112 11332 11357
refl 584
law 11359
subst 11323 583 11112 11358 11360
subst 11110 11316 11113 11321 11361
subst 11110 11113 10966 11315 11362
refl 585
law 11364
subst 11109 584 10966 11363 11365
subst 10962 10967 10956 11108 11366
subst 10961 585 10956 11367 11365
+ 10950 11011
+ 10947 11369
+ 10945 11370
+ 64 11371
+ 17 11372
+ 17 10971
+ 10975 11374
+ 10972 11375
+ 10970 11376
+ 10968 11377
+ 112 11378
= 11379 1
+ 17 11371
+ 64 11381
+ 112 11377
+ 10968 11383
= 11384 10987
= 11383 1
+ 17 11370
+ 10945 11387
+ 112 11376
+ 10970 11389
= 11390 10994
= 11389 1
+ 17 11369
+ 10947 11393
+ 112 11375
+ 10972 11395
= 11396 11001
= 11395 1
+ 10950 11012
+ 112 11374
+ 10975 11400
= 11401 11008
refl 11399
law 11403
subst 11402 11012 10952 11019 11404
+ 112 11008
+ 10975 113
= 11406 11407
spec 11016 10950 11017
spec 11408 11011 11409
subst 11398 11399 10953 11405 11410
refl 11394
law 11412
subst 11397 11393 10953 11411 11413
+ 112 11001
+ 10972 113
= 11415 11416
spec 11016 10947 11017
spec 11417 11369 11418
subst 11392 11394 10954 11414 11419
refl 11388
law 11421
subst 11391 11387 10954 11420 11422
+ 112 10994
+ 10970 113
= 11424 11425
spec 11016 10945 11017
spec 11426 11370 11427
subst 11386 11388 10955 11423 11428
refl 11382
law 11430
subst 11385 11381 10955 11429 11431
+ 112 10987
+ 10968 113
= 11433 11434
spec 11016 64 11017
spec 11435 11371 11436
subst 11380 11382 10956 11432 11437
= 10942 113
= 10941 1
* 1 112
+ 1 11441
+ 51 11442
* 11443 11011
* 5 127
+ 5 11445
+ 51 11446
* 11447 11374
= 11448 1
+ 10945 11137
+ 64 11450
+ 11011 11451
+ 10970 11139
+ 10968 11453
+ 11374 11454
= 11455 1
+ 10950 10946
+ 10947 11457
+ 10945 11458
+ 64 11459
+ 5 11460
+ 10975 10971
+ 10972 11462
+ 10970 11463
+ 10968 11464
+ 17 11465
= 11466 1
+ 5 11459
+ 64 11468
+ 17 11464
+ 10968 11470
= 11471 10987
= 11470 1
+ 5 11458
+ 10945 11474
+ 17 11463
+ 10970 11476
= 11477 10994
= 11476 1
+ 5 11457
+ 10947 11480
+ 17 11462
+ 10972 11482
= 11483 11001
+ 17 11008
+ 10975 25
= 11485 11486
spec 10563 10950 10564
spec 11487 10946 11488
refl 11481
law 11490
subst 11484 11480 11369 11489 11491
+ 17 11001
+ 10972 25
= 11493 11494
spec 10563 10947 10564
spec 11495 11457 11496
subst 11479 11481 11370 11492 11497
refl 11475
law 11499
subst 11478 11474 11370 11498 11500
+ 17 10994
+ 10970 25
= 11502 11503
spec 10563 10945 10564
spec 11504 11458 11505
subst 11473 11475 11371 11501 11506
refl 11469
law 11508
subst 11472 11468 11371 11507 11509
+ 17 10987
+ 10968 25
= 11511 11512
spec 10563 64 10564
spec 11513 11459 11514
subst 11467 11469 11372 11510 11515
+ 10946 11451
+ 5 11517
+ 10971 11454
+ 17 11519
= 11520 25
= 11519 1
+ 10946 11450
+ 64 11523
+ 10971 11453
+ 10968 11525
= 11526 10987
= 11525 1
+ 10946 11137
+ 10945 11529
+ 10971 11139
+ 10970 11531
= 11532 10994
= 11531 1
+ 10946 10950
+ 10947 11535
+ 10971 10975
+ 10972 11537
= 11538 11001
spec 11027 10950 11028
refl 11536
law 11541
subst 11539 11535 11457 11540 11542
+ 10971 11001
+ 10972 11025
= 11544 11545
+ 10136 8
+ 10136 1
+ 5 11548
= 11547 11549
all 11550
spec 34 10946 1585
spec 11551 10947 11552
spec 11546 10950 11553
subst 11534 11536 11458 11543 11554
refl 11530
law 11556
subst 11533 11529 11458 11555 11557
+ 10971 10994
+ 10970 11025
= 11559 11560
spec 11551 10945 11552
spec 11561 11137 11562
subst 11528 11530 11459 11558 11563
refl 11524
law 11565
subst 11527 11523 11459 11564 11566
+ 10971 10987
+ 10968 11025
= 11568 11569
spec 11551 64 11552
spec 11570 11450 11571
subst 11522 11524 11460 11567 11572
refl 11518
law 11574
subst 11521 11517 11460 11573 11575
+ 11374 1
+ 17 11025
= 11577 11578
spec 10214 10946 10215
spec 11579 11451 11580
subst 11456 11518 11461 11576 11581
subst 11456 11461 11372 11516 11582
* 51 11011
* 11442 11011
+ 11584 11585
* 51 11374
* 11446 11374
+ 11587 11588
= 11589 1
+ 11011 11585
+ 11374 11588
= 11592 11577
= 11588 1
+ 10945 10950
+ 11325 11595
+ 10970 10975
+ 11327 11597
= 11598 1
+ 10947 11595
+ 64 11600
+ 10972 11597
+ 10968 11602
= 11603 10987
+ 10972 10994
+ 10970 11001
= 11605 11606
+ 11068 1
+ 5 11608
= 11071 11609
all 11610
spec 34 10947 1585
spec 11611 10945 11612
spec 11607 10950 11613
refl 11601
law 11615
subst 11604 11600 11450 11614 11616
spec 11330 11595 11331
subst 11599 11601 11451 11617 11618
* 11441 11011
+ 11335 11620
* 5 11374
* 11445 11374
+ 11622 11623
= 11624 1
+ 11325 11620
+ 11327 11623
= 11627 11328
= 11623 1
* 11441 5
* 11441 10946
+ 11630 11631
* 11445 17
* 11445 10971
+ 11633 11634
= 11635 1
+ 10945 11631
+ 10970 11634
= 11638 10994
= 11634 1
* 112 10946
* 1 11641
* 127 10971
* 5 11643
= 11644 59
= 11643 1
* 485 112
* 10939 127
= 11648 10807
refl 11647
law 11650
subst 11649 485 10946 11346 11651
= 1 11648
* 10939 1
* 127 432
= 11654 11655
all 10829
spec 86 112 1585
spec 11657 17 11658
spec 11656 112 11659
subst 11653 11647 11641 11660 11651
subst 11646 11647 11193 11652 11661
subst 11646 11193 10949 11207 11662
refl 11642
law 11664
subst 11645 11641 10949 11663 11665
* 11445 1
* 5 10815
= 11667 11668
spec 85 112 10812
spec 11669 10946 11670
subst 11640 11642 10950 11666 11671
refl 11637
law 11673
subst 11639 11631 10950 11672 11674
+ 1 11634
= 11635 11676
= 11633 1
* 1 148
* 5 146
= 11680 59
spec 11344 5 11345
refl 11679
law 11683
subst 11681 148 10944 11682 11684
spec 11669 5 11670
subst 11678 11679 10945 11685 11686
refl 11632
law 11688
subst 11677 11630 10945 11687 11689
subst 11636 11637 11595 11675 11690
* 11445 25
+ 11633 11667
= 11692 11693
* 17 276
* 11695 8
* 11695 5
* 11695 1
+ 11697 11698
= 11696 11699
all 11700
spec 74 11441 1585
spec 11701 5 11702
spec 11694 10946 11703
subst 11629 11632 11595 11691 11704
refl 11626
law 11706
subst 11628 11620 11595 11705 11707
+ 1 11623
= 11624 11709
refl 11621
law 11711
subst 11710 11335 11325 11340 11712
subst 11625 11626 11596 11708 11713
* 11446 1
+ 59 11667
= 11715 11716
spec 79 11441 10387
spec 11717 11011 11718
subst 11594 11621 11596 11714 11719
subst 11594 11596 11451 11619 11720
refl 11591
law 11722
subst 11593 11585 11451 11721 11723
+ 1 11588
= 11589 11725
= 11587 1
* 51 10946
+ 231 11728
* 51 10971
+ 5352 11730
= 11731 1
+ 5 11728
+ 17 11730
= 11734 25
spec 56 10946 1585
refl 11733
law 11737
subst 11735 11728 10946 11736 11738
+ 1 11730
= 11731 11740
spec 56 5 1585
refl 11729
law 11743
subst 11741 231 5 11742 11744
subst 11732 11733 11011 11739 11745
* 51 25
+ 5352 55
= 11747 11748
* 51 8
+ 231 55
= 11750 11751
all 11752
spec 74 51 1585
spec 11753 5 11754
spec 11749 10946 11755
subst 11727 11729 11011 11746 11756
refl 11586
law 11758
subst 11726 11584 11011 11757 11759
subst 11590 11591 11452 11724 11760
* 11447 1
+ 55 11715
= 11762 11763
spec 10479 11442 10480
spec 11764 11011 11765
subst 11449 11586 11452 11761 11766
subst 11449 11452 11372 11583 11767
* 11443 579
* 11447 10940
= 11770 11762
refl 11769
law 11772
subst 11771 579 11011 11350 11773
* 1 10940
= 10941 11775
= 787 1
+ 11442 51
+ 11446 51
= 11779 1
+ 51 11441
+ 1 11781
+ 5 225
+ 51 8
= 11783 11784
spec 34 1 1585
spec 33 51 11786
spec 11785 11441 11787
+ 11441 51
+ 1 11789
+ 11445 51
+ 5 11791
= 11792 8
+ 11445 1
+ 1 11445
= 11794 11795
spec 15 11441 1585
spec 11796 51 11797
refl 11790
law 11799
subst 11793 11789 11781 11798 11800
+ 11446 1
+ 5 11794
= 11802 11803
spec 22 11441 10257
spec 11804 51 11805
subst 11780 11790 11782 11801 11806
subst 11780 11782 11443 11788 11807
s 11442
= 1 11779
+ 11442 0
s 11811
+ 11446 0
s 11813
= 11814 193
add0 11442
law 11816
refl 11812
law 11818
subst 11815 11811 11442 11817 11819
addS 11442 0
law 11821
subst 11780 11812 11809 11820 11822
refl 11778
law 11824
subst 11810 11778 11809 11823 11825
= 787 193
= 689 1
* 2151 1
* 10456 5
= 11830 1
+ 55 432
+ 231 11168
= 11833 1
+ 1 432
+ 5 11168
= 11836 8
spec 11344 1 11345
refl 11835
law 11839
subst 11837 432 11441 11838 11840
+ 1 11168
= 11833 11842
refl 11832
law 11844
subst 11843 55 1 10874 11845
subst 11834 11835 11442 11841 11846
* 10456 1
+ 55 10815
= 11848 11849
spec 10479 112 10480
spec 11850 1 11851
subst 11831 11832 11442 11847 11852
= 689 64
refl 367
law 11855
subst 11854 263 2151 2186 11856
subst 11828 11829 11442 11853 11857
refl 578
law 11859
subst 11827 367 11442 11858 11860
subst 11777 11809 11778 11826 11861
subst 11777 11778 11443 11808 11862
refl 580
law 11864
subst 11776 578 11443 11863 11865
subst 11440 11769 11444 11774 11866
subst 11440 11444 11372 11768 11867
refl 581
law 11869
subst 11439 580 11372 11868 11870
subst 10943 11373 10956 11438 11871
subst 10943 10956 585 11368 11872
gen 11873
gen 11874
gen 11875
gen 11876
mp 590 10938 11877
intro 11878
imp 559 9692
all 11880
imp 11881 89
all 11882
imp 11883 89
imp 204 11884
all 11885
spec 11885 1 1585
spec 92 1 1585
mp 92 11887 11888
intro 11889
imp 366 9692
all 11891
imp 11892 89
all 11893
imp 11894 89
imp 515 11895
imp 11885 11896
all 11897
= 7 0
imp 11899 89
all 11900
imp 11901 89
imp 11902 568
all 11903
imp 11904 89
all 11905
imp 11906 89
imp 97 11907
ind 11885
* 6 112
s 11910
* 11911 1
* 382 0
s 11913
= 11912 11914
imp 11915 89
all 11916
imp 11917 89
imp 11902 11918
all 11919
spec 11905 0 1585
spec 181 1 1585
imp 97 186
imp 8248 11923
imp 108 1496
imp 2099 11925
all 11926
spec 125 193 1585
spec 11927 0 11928
spec 11924 1 11929
mp 11902 11930 1585
mp 97 11931 3082
mp 180 11922 11932
intro 11933
dne 11934
intro 11935
gen 11936
mp 11920 11921 11937
intro 11938
intro 11939
mp 11908 11909 11940
spec 8901 5 8902
mp 102 11942 8904
mp 515 11943 1585
mp 204 1585 11944
= 7 682
imp 11946 89
all 11947
imp 11948 89
* 8372 17
s 11950
= 9702 11951
imp 11952 89
all 11953
imp 11954 89
imp 11949 11955
all 11956
imp 11957 89
all 11958
imp 11959 89
* 520 5
= 11961 9890
imp 11962 89
all 11963
imp 11964 89
imp 11965 89
all 11966
= 113 112
imp 11968 89
all 11969
imp 11970 89
* 635 5
= 11972 9901
imp 11973 89
all 11974
imp 11975 89
imp 11976 89
all 11977
imp 11978 89
imp 2011 11979
imp 2233 11980
imp 8370 11981
imp 8363 11982
imp 7929 8420
imp 423 11984
all 11985
* 806 5
s 9926
= 11987 11988
imp 11989 89
all 11990
imp 11991 89
imp 11992 89
all 11993
imp 11994 89
imp 515 11995
imp 8501 11996
imp 11986 11997
imp 8416 11998
all 11999
= 225 640
imp 12001 89
all 12002
imp 12003 89
= 59 811
imp 12005 89
all 12006
imp 12007 89
imp 500 12008
imp 423 12009
all 12010
* 839 5
* 6045 1
s 12013
= 12012 12014
imp 12015 89
all 12016
imp 12017 89
imp 12018 89
all 12019
imp 12020 89
imp 515 12021
imp 511 12022
imp 12011 12023
imp 12004 12024
all 12025
all 12026
spec 536 112 1585
spec 12027 17 12028
spec 12000 17 12029
spec 11983 5 12030
mp 496 12031 1585
mp 507 12032 1585
spec 92 17 1585
mp 11971 12033 12034
mp 861 12035 1585
= 7 684
imp 12037 89
all 12038
imp 12039 89
* 10019 17
s 12041
= 10051 12042
imp 12043 89
all 12044
imp 12045 89
imp 12040 12046
all 12047
imp 12048 89
all 12049
imp 12050 89
= 7 1149
imp 12052 89
all 12053
imp 12054 89
* 8651 1
* 8682 17
s 12057
= 12056 12058
imp 12059 89
all 12060
imp 12061 89
imp 12055 12062
all 12063
imp 12064 89
all 12065
imp 12066 89
* 127 12042
+ 12068 17
* 10019 12069
s 12070
= 10051 12071
imp 12072 89
all 12073
imp 12074 89
imp 12040 12075
all 12076
* 17 9890
+ 12078 1
spec 12065 12079 1585
* 839 1
= 12081 5
imp 12082 89
all 12083
imp 12084 89
s 10128
* 9751 12086
* 112 12086
+ 12088 5
* 8372 12089
s 12090
= 1 12071
* 10019 1
s 12093
* 127 12094
+ 12095 1
* 10019 12096
s 12097
* 10021 12094
= 12098 12099
* 8682 1
s 12101
* 5 12102
+ 12103 1
* 8682 12104
s 12105
* 8682 5
s 12107
* 12108 12102
= 12106 12109
all 12110
spec 547 8372 1585
spec 12111 112 12112
spec 12100 5 12113
refl 12091
law 12115
subst 12092 12091 12087 12114 12116
imp 3934 89
* 10021 12042
= 10051 12119
imp 12120 89
all 12121
imp 12122 89
* 8682 276
s 12124
= 12081 12125
imp 12126 89
all 12127
imp 12128 89
* 12125 5
= 12081 12130
imp 12131 89
all 12132
imp 12133 89
imp 12129 12134
= 9971 17
imp 12136 89
all 12137
imp 12138 89
= 9971 69
imp 12140 89
all 12141
imp 12142 89
imp 12139 12143
all 12144
* 193 633
s 12146
spec 443 12147 1585
spec 12145 9751 12148
spec 12135 12086 12149
= 7 276
imp 12151 89
all 12152
imp 12153 89
= 12056 12125
imp 12155 89
all 12156
imp 12157 89
imp 10048 12158
spec 12159 1 1585
spec 209 127 9641
spec 223 1 1585
spec 222 127 12162
mp 12040 12163 1585
mp 1599 12161 12164
mp 12118 12165 1585
mp 12154 12160 12166
mp 10055 12150 12167
mp 12123 1585 12168
intro 12169
* 8682 112
s 12171
* 12125 12172
= 12056 12173
imp 12174 89
all 12175
imp 12176 89
subst 2802 1 127 1585 2804
* 1149 811
s 12179
* 12180 1
= 12181 5
imp 12182 89
all 12183
imp 12184 89
* 12086 9751
= 1 12119
* 10021 1
* 1 10021
= 12188 12189
spec 66 9751 1585
spec 12190 12086 12191
refl 12087
law 12193
subst 12187 12087 12186 12192 12194
* 5996 1
= 12196 12042
imp 12197 89
all 12198
imp 12199 89
= 12181 12172
imp 12201 89
all 12202
imp 12203 89
* 12172 5
= 12181 12205
imp 12206 89
all 12207
imp 12208 89
imp 12204 12209
* 879 844
s 12211
* 12212 1
= 12213 17
imp 12214 89
all 12215
imp 12216 89
= 12213 69
imp 12218 89
all 12219
imp 12220 89
imp 12217 12221
all 12222
spec 443 5944 1585
spec 12223 12086 12224
spec 12210 9751 12225
* 5944 17
= 12227 12086
spec 12198 17 1585
mp 12228 12229 1585
intro 12230
mp 12200 12226 12231
subst 12185 12186 12087 12195 12232
subst 12177 127 1 12178 12233
mp 12123 1585 12234
intro 12235
mp 12118 12170 12236
intro 12237
dne 12238
subst 12085 12087 12091 12117 12239
intro 12240
gen 12241
mp 12077 12080 12242
intro 12243
mp 12067 1585 12244
intro 12245
gen 12246
mp 11964 1585 12247
intro 12248
dne 12249
mp 12051 1585 12250
intro 12251
gen 12252
mp 11967 12036 12253
intro 12254
dne 12255
mp 11960 1585 12256
intro 12257
gen 12258
mp 11883 11945 12259
intro 12260
dne 12261
intro 12262
intro 12263
gen 12264
mp 11898 11941 12265
mp 11886 11890 12266
intro 12267
intro 12268
gen 12269
gen 12270
mp 577 11879 12271
intro 12272
s 148
* 17 12274
+ 12275 5
* 112 12276
s 12277
= 12278 1
* 17 17
* 5 12280
* 1 12281
* 1 17
+ 12283 10968
+ 12282 12284
+ 51 12285
s 485
* 12287 12274
= 1 12288
= 12288 1
+ 51 10968
+ 51 12283
* 12291 12292
+ 51 10946
+ 51 10944
* 12294 12295
= 12296 1
+ 12282 10968
+ 12292 12298
* 5 10949
+ 12300 10946
+ 12295 12301
= 12302 1
+ 12283 12298
+ 51 12304
+ 10944 12301
+ 51 12306
= 12307 225
+ 12300 1
+ 10944 12309
+ 10944 1
+ 12300 12311
= 12310 12312
+ 10969 8
+ 10969 1
+ 5 12315
= 12314 12316
all 12317
spec 34 12283 1585
spec 12318 12282 12319
spec 12313 10968 12320
refl 12305
law 12322
subst 12308 12304 12285 12321 12323
+ 12295 1
+ 51 12311
= 12325 12326
+ 10475 1
= 12328 11784
all 12329
spec 23 51 1585
spec 12330 12283 12331
spec 12327 12298 12332
subst 12303 12305 12286 12324 12333
* 51 12292
* 10968 12292
+ 12335 12336
* 51 12295
* 10946 12295
+ 12338 12339
= 12340 1
+ 12292 12336
+ 12295 12339
= 12343 12325
= 12339 1
+ 10968 12282
+ 10946 1
+ 1 10946
= 12347 12348
spec 15 10968 1585
spec 12349 12282 12350
* 10968 12283
+ 11265 12352
* 10946 51
* 10946 10944
+ 12354 12355
= 12356 1
+ 10968 12352
+ 10946 12355
= 12359 12347
= 12355 1
* 1 12280
* 5 12362
* 5 10948
* 17 12364
= 12365 1
* 64 12280
spec 11274 12280 11275
* 59 12280
* 69 10948
* 1 10948
= 12370 12371
= 70 12283
spec 66 5 1585
spec 12373 1 12374
refl 12369
law 12376
subst 12372 59 64 12375 12377
= 1 12370
* 148 1
* 112 59
= 12380 12381
all 12382
spec 86 5 1585
spec 12383 1 12384
spec 84 12280 12385
subst 12379 12369 12363 12386 12377
subst 12366 12369 12367 12378 12387
subst 12366 12367 12282 12368 12388
* 17 12283
* 5 12390
* 112 10944
* 17 12392
= 12393 70
= 12392 1
* 12283 17
* 10944 1
* 5 432
= 12397 12398
spec 85 17 10812
spec 12399 17 12400
* 70 17
* 148 112
= 12403 11441
= 432 11441
spec 66 17 1585
spec 12405 1 12406
refl 12402
law 12408
subst 12404 70 12283 12407 12409
= 1 12403
spec 11204 1 11205
spec 12382 17 12412
subst 12411 12402 12390 12413 12409
subst 12395 12402 12396 12410 12414
subst 12395 12396 12362 12401 12415
refl 12391
law 12417
subst 12394 12390 12362 12416 12418
* 17 432
= 11292 12420
spec 12383 17 12384
spec 12421 12283 12422
subst 12361 12391 12363 12419 12423
subst 12361 12363 12282 12389 12424
refl 12358
law 12426
subst 12360 12352 12282 12425 12427
+ 1 12355
= 12356 12429
spec 53 10968 1585
refl 12353
law 12432
subst 12430 11265 10968 12431 12433
subst 12357 12358 12346 12428 12434
* 10946 225
+ 12354 11292
= 12436 12437
* 10971 8
* 10971 5
+ 12440 11198
= 12439 12441
all 12442
spec 74 10968 1585
spec 12443 51 12444
spec 12438 12283 12445
subst 12345 12353 12346 12435 12446
subst 12345 12346 12298 12351 12447
refl 12342
law 12449
subst 12344 12336 12298 12448 12450
+ 1 12339
= 12340 12452
= 12338 1
* 51 51
* 51 12283
+ 12455 12456
* 51 10944
+ 12455 12458
= 12459 1
+ 51 12456
+ 51 12458
= 12462 225
spec 56 12283 1585
refl 12461
law 12465
subst 12463 12456 12283 12464 12466
+ 1 12458
= 12459 12468
spec 56 51 1585
refl 12457
law 12471
subst 12469 12455 51 12470 12472
subst 12460 12461 12292 12467 12473
* 51 225
+ 12455 55
= 12475 12476
spec 11753 51 11754
spec 12477 12283 12478
subst 12454 12457 12292 12474 12479
refl 12337
law 12481
subst 12453 12335 12292 12480 12482
subst 12341 12342 12299 12451 12483
* 12294 1
+ 55 11292
= 12485 12486
spec 10479 10968 10480
spec 12487 12292 12488
subst 12297 12337 12299 12484 12489
subst 12297 12299 12286 12334 12490
* 12291 538
* 12294 12274
= 12493 12485
= 12274 1
+ 12283 51
+ 1 10944
= 12311 12497
spec 15 12283 1585
spec 12498 51 12499
s 12283
+ 10944 51
= 1 12502
= 12502 1
+ 12283 0
s 12505
+ 10944 0
s 12507
= 12508 193
add0 12283
law 12510
refl 12506
law 12512
subst 12509 12505 12283 12511 12513
addS 12283 0
law 12515
subst 12504 12506 12501 12514 12516
refl 12496
law 12518
subst 12503 12496 12501 12517 12519
= 12274 193
refl 538
law 12522
subst 12521 70 12283 12407 12523
subst 12495 12501 12496 12520 12524
subst 12495 12496 12292 12500 12525
refl 12492
law 12527
subst 12494 538 12292 12526 12528
* 1 12274
= 12288 12530
= 12287 1
+ 10968 51
spec 12349 51 12350
s 10968
+ 10946 51
= 1 12536
= 12536 1
+ 10968 0
s 12539
+ 10946 0
s 12541
= 12542 193
add0 10968
law 12544
refl 12540
law 12546
subst 12543 12539 10968 12545 12547
addS 10968 0
law 12549
subst 12538 12540 12535 12548 12550
refl 12533
law 12552
subst 12537 12533 12535 12551 12553
= 12287 193
spec 12405 5 12406
refl 543
law 12557
subst 12555 69 10968 12556 12558
subst 12532 12535 12533 12554 12559
subst 12532 12533 12291 12534 12560
refl 544
law 12562
subst 12531 543 12291 12561 12563
subst 12290 12492 12293 12529 12564
subst 12290 12293 12286 12491 12565
subst 12289 544 12286 12566 12563
+ 12285 51
+ 10944 10946
+ 12300 12569
+ 12570 51
= 12571 1
+ 51 12284
+ 12282 12573
+ 12300 225
+ 51 12309
= 12575 12576
* 17 10974
+ 12578 8
+ 12578 1
+ 5 12580
= 12579 12581
all 12582
spec 34 12282 1585
spec 12583 51 12584
spec 12577 12284 12585
+ 12284 51
+ 12282 12587
+ 12569 51
+ 12300 12589
= 12590 12309
= 12589 1
+ 12283 12291
+ 10944 225
= 12594 12326
spec 12318 51 12319
spec 12595 10968 12596
+ 12283 12533
+ 10944 12536
= 12599 12311
refl 12598
law 12601
subst 12600 12533 12291 12534 12602
+ 12569 1
+ 10944 12347
= 12604 12605
+ 10969 5
+ 12607 1
= 12608 12314
all 12609
spec 23 12283 1585
spec 12610 10968 12611
spec 12606 51 12612
subst 12592 12598 12593 12603 12613
subst 12592 12593 12573 12597 12614
refl 12588
law 12616
subst 12591 12587 12573 12615 12617
+ 12570 1
+ 12300 12604
= 12619 12620
+ 12578 5
+ 12622 1
= 12623 12579
all 12624
spec 23 12282 1585
spec 12625 12284 12626
spec 12621 51 12627
subst 12572 12588 12574 12618 12628
subst 12572 12574 12286 12586 12629
s 12285
= 1 12571
+ 12285 0
s 12633
+ 12570 0
s 12635
= 12636 193
add0 12285
law 12638
refl 12634
law 12640
subst 12637 12633 12285 12639 12641
addS 12285 0
law 12643
subst 12572 12634 12631 12642 12644
refl 12568
law 12646
subst 12632 12568 12631 12645 12647
= 12278 193
= 12277 1
* 1 10968
+ 12651 5
+ 1 12652
* 17 12653
* 5 10946
+ 12655 17
+ 5 12656
* 112 12657
= 12658 1
* 17 12652
+ 70 12660
* 112 12656
+ 148 12662
= 12663 1
+ 12283 12660
+ 10944 12662
= 12666 12311
= 12662 1
* 17 12651
+ 12669 69
* 112 12655
+ 12671 485
= 12672 1
+ 12282 69
+ 12300 485
= 12675 12309
refl 12674
law 12677
subst 12676 69 10968 12556 12678
+ 1 485
= 12672 12680
= 12671 1
* 17 10968
* 1 12683
* 5 11641
= 12685 59
= 11641 1
* 10968 17
spec 12421 17 12422
* 69 17
= 11647 11441
refl 12690
law 12692
subst 12691 69 10968 12556 12693
= 1 11647
* 485 1
* 112 70
= 12696 12697
spec 11204 5 11205
spec 12698 17 12699
subst 12695 12690 12683 12700 12693
subst 12687 12690 12688 12694 12701
subst 12687 12688 12281 12689 12702
refl 12684
law 12704
subst 12686 12683 12281 12703 12705
* 12283 10968
spec 12399 10968 12400
* 70 10968
* 148 10946
= 12710 10947
refl 12709
law 12712
subst 12711 70 12283 12407 12713
= 1 12710
spec 12382 10968 12412
subst 12715 12709 12669 12716 12713
subst 12682 12709 12707 12714 12717
subst 12682 12707 12684 12708 12718
subst 12682 12684 12282 12706 12719
refl 12670
law 12721
subst 12681 12669 12282 12720 12722
subst 12673 12674 12298 12679 12723
+ 12655 1
* 112 12725
+ 12671 432
= 12726 12727
spec 11171 12651 11172
spec 12728 5 12729
subst 12668 12670 12298 12724 12730
refl 12665
law 12732
subst 12667 12660 12298 12731 12733
+ 1 12662
= 12663 12735
refl 12661
law 12737
subst 12736 70 12283 12407 12738
subst 12664 12665 12304 12734 12739
spec 11171 1 11172
spec 10323 12652 12741
subst 12659 12661 12304 12740 12742
subst 12659 12304 12285 12321 12743
= 12277 432
= 12276 1
+ 12652 1
+ 12656 5
= 12748 1
+ 12651 13
+ 12655 8
+ 5 12725
= 12751 12752
* 17 10971
+ 12754 8
+ 12754 1
+ 5 12756
= 12755 12757
all 12758
spec 34 12651 1585
spec 12759 1 12760
spec 12753 5 12761
+ 12651 8
+ 12655 18
= 12764 12725
refl 12763
law 12766
subst 12765 8 13 10521 12767
+ 12656 1
+ 12655 25
= 12769 12770
+ 12754 5
+ 12772 1
= 12773 12755
all 12774
spec 23 12651 1585
spec 12775 5 12776
spec 12771 1 12777
subst 12749 12763 12750 12768 12778
subst 12749 12750 12653 12762 12779
= 12276 13
= 12275 1
* 5 12292
* 17 12295
= 12784 1
+ 5 12651
spec 9667 12651 9668
* 5 12283
+ 10307 12788
* 17 10944
+ 10310 12790
= 12791 1
+ 5 12788
+ 17 12790
= 12794 25
= 12790 1
* 64 17
spec 11274 17 11275
* 59 17
* 69 112
= 12800 11441
refl 12799
law 12802
subst 12801 59 64 12375 12803
= 1 12800
spec 84 17 12385
subst 12805 12799 12788 12806 12803
subst 12796 12799 12797 12804 12807
subst 12796 12797 12651 12798 12808
refl 12793
law 12810
subst 12795 12788 12651 12809 12811
+ 1 12790
= 12791 12813
refl 12789
law 12815
subst 12814 10307 5 10333 12816
subst 12792 12793 12786 12812 12817
spec 10340 12283 10341
subst 12785 12789 12786 12818 12819
subst 12785 12786 12652 12787 12820
= 12275 70
refl 539
law 12823
subst 12822 538 12292 12526 12824
subst 12782 12783 12652 12821 12825
refl 540
law 12827
subst 12781 539 12652 12826 12828
subst 12746 12747 12653 12780 12829
refl 541
law 12831
subst 12745 540 12653 12830 12832
subst 12650 12654 12285 12744 12833
refl 542
law 12835
subst 12649 541 12285 12834 12836
subst 12279 12631 12568 12648 12837
subst 12279 12568 12286 12630 12838
subst 12279 12286 544 12567 12839
gen 12840
gen 12841
gen 12842
mp 548 12273 12843
intro 12844
* 4586 5
* 5944 1
s 12847
= 12846 12848
imp 12849 89
all 12850
imp 12851 89
imp 12852 89
all 12853
imp 12854 89
= 58 276
imp 12856 89
all 12857
spec 8369 193 1585
spec 229 1 1585
mp 229 12859 12860
= 113 127
imp 12862 89
all 12863
imp 12864 89
imp 756 186
imp 8214 12866
spec 11927 17 11928
spec 12867 112 12868
+ 193 5
= 12870 17
spec 557 5 1585
+ 6 17
= 12873 1
+ 51 13
+ 168 5
= 1 12876
= 12876 1
+ 51 17
+ 12879 5
= 12880 1
+ 51 18
= 12882 225
refl 11784
law 12884
subst 12883 8 13 10521 12885
+ 12879 1
+ 51 25
= 12887 12888
spec 12330 5 12331
spec 12889 1 12890
subst 12881 11784 12875 12886 12891
= 12876 13
spec 9667 51 9668
= 1 1733
= 1733 1
+ 17 0
s 12897
= 12898 193
add0 5
law 12900
refl 1770
law 12902
subst 12899 1769 5 12901 12903
addS 5 0
law 12905
subst 12896 1770 6 12904 12906
refl 1537
law 12908
subst 12895 1537 6 12907 12909
subst 1716 1537 10475 12894 12910
refl 7
law 12912
subst 12893 6 10475 12911 12913
subst 12878 12328 12875 12892 12914
subst 12877 7 12875 12915 12913
+ 225 5
spec 12330 1 12331
spec 12329 5 12918
= 12873 42
refl 12870
law 12921
subst 12920 193 225 1783 12922
subst 12874 12917 12875 12919 12923
subst 12874 12875 7 12916 12924
subst 12874 7 17 1585 12925
mp 12871 12872 12926
intro 12927
mp 559 12869 12928
mp 12865 12929 1585
mp 2011 12861 12930
* 4669 5
s 12196
= 12932 12933
imp 12934 89
all 12935
imp 12936 89
imp 12937 89
all 12938
imp 12939 89
* 4586 1
* 4585 4585
* 4585 12942
s 12943
= 12941 12944
imp 12945 89
all 12946
= 225 4585
imp 12948 89
all 12949
imp 12950 89
spec 483 516 1585
= 225 689
imp 12953 89
all 12954
imp 12955 89
imp 423 12956
imp 9838 12957
spec 430 168 1585
spec 12958 276 12959
mp 2049 12960 9869
mp 8416 12961 1585
mp 12951 12952 12962
* 4723 5
s 12181
= 12964 12965
imp 12966 89
all 12967
imp 12968 89
imp 12969 89
all 12970
imp 12971 89
* 682 17
* 682 4668
* 12973 12974
+ 12975 5
* 4669 12976
= 12977 12933
imp 12978 89
all 12979
imp 12980 89
* 263 4585
* 2509 12982
+ 12983 1
spec 12970 12984 1585
* 4586 12984
* 5944 12983
s 12987
= 12986 12988
spec 12979 12983 1585
= 12977 1
* 4586 12983
+ 12992 12941
* 4669 12975
+ 12994 12932
= 12995 1
+ 12992 12944
* 4668 4668
* 4668 12998
s 12999
+ 12994 13000
= 13001 1
* 634 12983
s 13003
+ 12992 13004
* 6540 12975
s 13006
+ 12994 13007
= 13008 1
+ 4586 634
* 13010 12983
s 13011
+ 4669 6540
* 13013 12975
s 13014
* 1 12975
s 13016
= 13015 13017
= 1 5996
= 5996 1
+ 263 168
* 13021 633
s 13022
+ 682 263
* 13024 640
s 13025
= 13026 1
+ 4585 634
s 13028
= 1 13013
+ 4669 1
+ 4668 1
s 13032
= 13031 13033
spec 11 4585 1585
spec 13034 634 13035
refl 13010
law 13037
subst 13030 13010 13029 13036 13038
= 13026 193
* 13024 1
+ 692 367
= 13041 13042
+ 684 5
* 13044 1
+ 9113 59
= 13045 13046
all 13047
spec 80 263 1585
spec 13048 168 13049
spec 13043 633 13050
refl 13023
law 13052
subst 13040 13022 13028 13051 13053
subst 13027 13029 13010 13039 13054
* 1 640
s 13056
= 5996 13057
+ 263 17
s 13059
= 1 13024
addS 263 17
law 13062
refl 13021
law 13064
subst 13061 13021 13060 13063 13065
+ 682 112
= 1 13067
refl 13059
law 13069
subst 13068 13059 127 1585 13070
subst 2569 127 13059 13071 2571
subst 10487 13060 13021 13066 13072
refl 5944
law 13074
subst 13058 682 13021 13073 13075
subst 13020 13023 13010 13055 13076
subst 13019 5944 13010 13077 13075
refl 13012
law 13079
subst 13018 13010 5944 13078 13080
+ 12992 13003
s 13082
+ 12994 13006
s 13084
= 13085 193
= 1 13014
* 13013 1
* 4669 1
* 6540 1
+ 13089 13090
= 13088 13091
+ 4723 5
* 13093 1
* 4723 1
+ 13095 59
= 13094 13096
all 13097
spec 80 4586 1585
spec 13098 634 13099
spec 13092 12983 13100
refl 13011
law 13102
subst 13087 13011 13082 13101 13103
refl 13083
law 13105
subst 13086 13082 13011 13104 13106
addS 12992 13003
law 13108
subst 13009 13083 13012 13107 13109
subst 13009 13012 12988 13081 13110
+ 12994 193
= 13001 13112
= 1 13006
= 13006 1
* 168 2509
* 633 12982
* 13116 13117
* 640 12974
* 1 13119
= 13120 12999
* 263 12973
= 1 13122
= 13122 1
* 168 5
* 263 13125
* 263 17
* 682 13127
= 13128 692
refl 13126
law 13130
subst 13129 13125 633 1585 13131
+ 12655 10944
+ 10968 13133
+ 5 13134
= 1 13128
= 13128 1
+ 5 10968
* 2151 13138
* 10456 10951
= 13140 1
+ 13138 13133
+ 10951 1
+ 17 12347
= 13143 13144
spec 10214 10968 10215
spec 13145 13133 13146
* 51 13138
* 112 13138
+ 13148 13149
* 51 10951
* 127 10951
+ 13151 13152
= 13153 1
+ 13138 13149
+ 10951 13152
= 13156 13143
= 13152 1
+ 10944 12655
+ 1 10969
= 12315 13160
spec 15 10944 1585
spec 13161 12655 13162
* 112 10968
+ 148 13164
* 127 10946
+ 146 13166
= 13167 1
+ 10944 13164
+ 10969 13166
= 13170 12315
= 13166 1
* 5 485
* 17 10939
= 13174 70
refl 13173
law 13176
subst 13175 485 10946 11346 13177
* 10944 17
* 10969 1
* 17 10815
= 13180 13181
spec 12383 112 12384
spec 13182 17 13183
* 148 17
* 146 112
= 13186 11441
refl 13185
law 13188
subst 13187 148 10944 11682 13189
= 1 13186
* 146 1
* 127 70
= 13192 13193
spec 11657 5 11658
spec 13194 17 13195
subst 13191 13185 13164 13196 13189
subst 13172 13185 13179 13190 13197
subst 13172 13179 13173 13184 13198
subst 13172 13173 12655 13178 13199
refl 13169
law 13201
subst 13171 13164 12655 13200 13202
+ 1 13166
= 13167 13204
refl 13165
law 13206
subst 13205 148 10944 11682 13207
subst 13168 13169 13159 13203 13208
* 127 25
+ 146 10815
= 13210 13211
* 276 8
+ 10817 10472
= 13213 13214
all 13215
spec 74 112 1585
spec 13216 5 13217
spec 13212 10968 13218
subst 13158 13165 13159 13209 13219
subst 13158 13159 13133 13163 13220
refl 13155
law 13222
subst 13157 13149 13133 13221 13223
+ 1 13152
= 13153 13225
= 13151 1
* 51 10968
+ 231 13228
+ 5352 11728
= 13230 1
+ 5 13228
+ 17 11728
= 13233 25
spec 56 10968 1585
refl 13232
law 13236
subst 13234 13228 10968 13235 13237
+ 1 11728
= 13230 13239
refl 13229
law 13241
subst 13240 231 5 11742 13242
subst 13231 13232 13138 13238 13243
spec 11749 10968 11755
subst 13227 13229 13138 13244 13245
refl 13150
law 13247
subst 13226 13148 13138 13246 13248
subst 13154 13155 13142 13224 13249
spec 11850 13138 11851
subst 13141 13150 13142 13250 13251
subst 13141 13142 13135 13147 13252
* 2151 13125
* 10456 13127
= 13255 11848
= 13127 1
* 12879 5
* 2151 17
= 13259 1
+ 231 69
+ 5352 485
= 13262 1
+ 5 69
+ 17 485
= 13265 25
refl 13264
law 13267
subst 13266 69 10968 12556 13268
= 13262 12680
refl 13261
law 13271
subst 13270 231 5 11742 13272
subst 13263 13264 13138 13269 13273
= 11829 11832
spec 10479 17 10480
spec 13275 5 13276
subst 13260 13261 13138 13274 13277
= 13127 12283
= 263 1
spec 8036 51 8037
= 1 2154
= 2154 1
= 2163 193
add0 17
law 13285
refl 12898
law 13287
subst 13284 12897 17 13286 13288
addS 17 0
law 13290
subst 13283 12898 168 13289 13291
refl 1733
law 13293
subst 13282 1733 168 13292 13294
subst 13280 1733 12879 13281 13295
refl 13125
law 13297
subst 13279 168 12879 13296 13298
subst 13257 13258 13138 13278 13299
refl 13254
law 13301
subst 13256 13125 13138 13300 13302
* 1 13127
= 13128 13304
subst 13305 263 2151 2186 13131
subst 13137 13254 13139 13303 13306
subst 13137 13139 13135 13253 13307
subst 13136 13126 13135 13308 13131
+ 5 10944
* 12879 13310
+ 17 10969
* 2151 13312
= 13313 1
+ 10968 12655
+ 13310 13315
+ 10946 12754
+ 13312 13317
= 13318 1
+ 10944 13315
+ 5 13320
+ 10969 13317
+ 17 13322
= 13323 25
= 13322 1
+ 10968 13159
+ 10969 12754
+ 10946 13327
= 13328 12347
refl 13326
law 13330
subst 13329 13159 13133 13163 13331
+ 10969 12347
+ 10946 12315
= 13333 13334
+ 11084 8
+ 11084 1
+ 5 13337
= 13336 13338
all 13339
spec 34 10944 1585
spec 13340 10968 13341
spec 13335 12655 13342
subst 13325 13326 13134 13332 13343
refl 13321
law 13345
subst 13324 13320 13134 13344 13346
+ 13312 1
+ 17 12315
= 13348 13349
spec 10214 10944 10215
spec 13350 13315 13351
subst 13319 13321 13135 13347 13352
* 51 13310
* 17 13310
+ 13354 13355
* 51 13312
* 112 13312
+ 13357 13358
= 13359 1
+ 13310 13355
+ 13312 13358
= 13362 13348
= 13358 1
+ 69 12790
* 112 10969
+ 485 13366
= 13367 1
+ 10968 12790
+ 10946 13366
= 13370 12347
= 13366 1
* 10968 112
spec 12421 112 12422
* 485 127
= 13375 10807
refl 12800
law 13377
subst 13376 69 10968 12556 13378
= 1 13375
spec 12698 112 12699
subst 13380 12800 12790 13381 13378
subst 13372 12800 13373 13379 13382
subst 13372 13373 12655 13374 13383
refl 13369
law 13385
subst 13371 12790 12655 13384 13386
+ 1 13366
= 13367 13388
refl 13365
law 13390
subst 13389 69 10968 12556 13391
subst 13368 13369 13315 13387 13392
* 112 25
+ 485 432
= 13394 13395
spec 11171 5 11172
spec 13396 10944 13397
subst 13364 13365 13315 13393 13398
refl 13361
law 13400
subst 13363 13355 13315 13399 13401
+ 1 13358
= 13359 13403
= 13357 1
+ 231 12458
* 51 10969
+ 5352 13407
= 13408 1
+ 5 12458
+ 17 13407
= 13411 25
spec 56 10944 1585
refl 13410
law 13414
subst 13412 12458 10944 13413 13415
+ 1 13407
= 13408 13417
refl 13406
law 13419
subst 13418 231 5 11742 13420
subst 13409 13410 13310 13416 13421
spec 11749 10944 11755
subst 13405 13406 13310 13422 13423
refl 13356
law 13425
subst 13404 13354 13310 13424 13426
subst 13360 13361 13316 13402 13427
spec 13275 13310 13276
subst 13314 13356 13316 13428 13429
subst 13314 13316 13135 13353 13430
* 12879 2509
* 2151 12973
= 13433 11829
= 12973 1
* 2151 5
* 10456 17
= 13437 1
+ 231 148
+ 5352 146
= 13440 1
+ 5 148
+ 17 146
= 13443 25
refl 13442
law 13445
subst 13444 148 10944 11682 13446
+ 1 146
= 13440 13448
refl 13439
law 13450
subst 13449 231 5 11742 13451
subst 13441 13442 13310 13447 13452
spec 11850 5 11851
subst 13438 13439 13310 13453 13454
= 12973 12283
refl 2509
law 13457
subst 13456 263 2151 2186 13458
subst 13435 13436 13310 13455 13459
refl 13432
law 13461
subst 13434 2509 13310 13460 13462
* 1 12973
= 13122 13464
refl 13116
law 13466
subst 13465 168 12879 13296 13467
subst 13124 13432 13311 13463 13468
subst 13124 13311 13135 13431 13469
subst 13124 13135 13126 13309 13470
subst 13124 13126 4585 13132 13471
subst 13123 13116 4585 13472 13467
* 4668 1
= 13474 12999
= 1 13119
= 13119 1
* 633 263
* 13478 4585
* 640 682
* 13480 4668
* 1 4668
= 13481 13482
* 640 1
= 13484 13056
spec 66 633 1585
spec 13485 263 13486
refl 13479
law 13488
subst 13483 13478 4585 13487 13489
= 1 13481
* 13480 1
* 640 692
= 13492 13493
* 811 5
* 13495 1
* 811 59
= 13496 13497
all 13498
spec 86 633 1585
spec 13499 263 13500
spec 13494 4585 13501
subst 13491 13479 13117 13502 13489
subst 13477 13479 12942 13490 13503
refl 13117
law 13505
subst 13476 13117 12942 13504 13506
refl 12943
law 13508
subst 13475 12942 13117 13507 13509
subst 13121 4585 13116 13473 13510
* 12973 1
* 6540 13512
* 13122 13484
= 13513 13514
* 6559 59
* 811 1
* 689 13517
= 13516 13518
all 13519
* 4364 59
* 927 70
= 13521 13522
all 13523
all 13524
spec 491 168 1585
spec 13525 633 13526
spec 13520 2509 13527
spec 13515 12982 13528
subst 13115 13118 12943 13511 13529
refl 13003
law 13531
subst 13114 13003 12943 13530 13532
refl 12997
law 13534
subst 13113 12943 13003 13533 13535
subst 13002 13005 12988 13111 13536
+ 12994 1
= 12995 13538
refl 12993
law 13540
subst 13539 12941 12944 1585 13541
subst 12996 12997 12988 13537 13542
+ 12975 1
* 4669 13544
+ 12994 13089
= 13545 13546
* 4723 8
+ 12964 13095
= 13548 13549
all 13550
spec 74 4586 1585
spec 13551 12983 13552
spec 13547 1 13553
subst 12991 12993 12988 13543 13554
mp 12989 12990 13555
intro 13556
mp 12981 12985 13557
intro 13558
mp 12972 1585 13559
intro 13560
gen 13561
mp 12947 12963 13562
intro 13563
dne 13564
mp 12940 1585 13565
intro 13566
gen 13567
mp 12858 12931 13568
intro 13569
dne 13570
mp 12855 1585 13571
intro 13572
gen 13573
mp 514 1585 13574
intro 13575
dne 13576
intro 13577
intro 13578
intro 13579
intro 13580
gen 13581
gen 13582
gen 13583
gen 13584
mp 537 12845 13585
intro 13586
* 10939 69
= 13588 1
* 112 83
* 112 69
* 127 13591
= 13592 1
* 112 11273
* 146 148
= 1 13595
spec 13194 70 13195
refl 487
law 13598
subst 13596 487 13594 13597 13599
= 13592 10815
= 13591 1
* 17 148
= 1 13603
= 13603 1
= 13603 70
refl 11273
law 13607
subst 13606 70 12283 12407 13608
subst 13605 12788 12651 12809 13609
subst 13604 11273 12651 13610 13608
* 17 64
= 13164 1
* 1 69
= 13173 59
refl 13614
law 13616
subst 13615 69 10968 12556 13617
* 12283 5
spec 12399 5 12400
* 70 5
= 13185 12283
refl 13621
law 13623
subst 13622 70 12283 12407 13624
= 1 13185
spec 12382 5 12412
subst 13626 13621 13612 13627 13624
subst 13613 13621 13619 13625 13628
subst 13613 13619 13614 13620 13629
subst 13613 13614 12651 13618 13630
= 13591 432
refl 83
law 13633
subst 13632 59 64 12375 13634
subst 13602 13612 12651 13631 13635
subst 13602 12651 11273 13611 13636
refl 13590
law 13638
subst 13601 83 11273 13637 13639
subst 13593 13594 487 13600 13640
spec 11656 59 11659
subst 13589 13590 487 13641 13642
gen 13643
gen 13644
gen 13645
gen 13646
mp 492 13587 13647
intro 13648
spec 474 1 1585
mp 423 13650 1585
* 168 1
* 17 12280
s 13653
= 13652 13654
imp 13655 89
all 13656
imp 13657 89
s 59
* 6 13659
= 13660 478
spec 13656 13659 1585
s 64
* 193 13663
* 1 1
* 1 13665
s 13666
= 13664 13667
subst 3048 5 193 1585 3080
* 6 5
s 13670
* 2568 13671
= 13672 1
+ 13665 13666
+ 13665 13674
+ 13665 13675
+ 1 13676
+ 1 13677
+ 1 13678
+ 51 13679
+ 51 13680
* 193 193
* 193 13682
s 13683
* 6 6
* 6 13685
s 13686
= 1 13687
= 13687 1
+ 13680 51
+ 476 477
+ 476 13691
+ 476 13692
+ 5 13693
+ 5 13694
+ 5 13695
+ 51 13696
+ 13697 51
= 13698 1
+ 13679 51
+ 51 13700
+ 13696 51
+ 51 13702
= 13703 225
= 13702 1
+ 51 13678
+ 1 13706
spec 11785 13678 11787
+ 13678 51
+ 1 13709
+ 13695 51
+ 5 13711
= 13712 8
= 13711 1
+ 51 13677
+ 1 13715
spec 11785 13677 11787
+ 13677 51
+ 1 13718
+ 13694 51
+ 5 13720
= 13721 8
= 13720 1
+ 51 13676
+ 1 13724
spec 11785 13676 11787
+ 13676 51
+ 1 13727
+ 13693 51
+ 5 13729
= 13730 8
= 13729 1
+ 51 13675
+ 13665 13733
+ 476 225
+ 476 1
+ 51 13736
= 13735 13737
+ 12280 8
+ 12280 1
+ 5 13740
= 13739 13741
all 13742
spec 34 13665 1585
spec 13743 51 13744
spec 13738 13675 13745
+ 13675 51
+ 13665 13747
+ 13692 51
+ 476 13749
= 13750 13736
= 13749 1
+ 51 13674
+ 13665 13753
spec 13738 13674 13745
+ 13674 51
+ 13665 13756
+ 13691 51
+ 476 13758
= 13759 13736
= 13758 1
+ 51 13666
+ 13665 13762
spec 13738 13666 13745
+ 13666 51
+ 13665 13765
+ 477 51
+ 476 13767
= 13768 13736
+ 477 1
+ 1 477
= 13770 13771
spec 15 13666 1585
spec 13772 51 13773
refl 13766
law 13775
subst 13769 13765 13762 13774 13776
+ 13691 1
+ 476 13770
= 13778 13779
+ 12280 5
+ 13781 1
= 13782 13739
all 13783
spec 23 13665 1585
spec 13784 13666 13785
spec 13780 51 13786
subst 13761 13766 13763 13777 13787
subst 13761 13763 13753 13764 13788
refl 13757
law 13790
subst 13760 13756 13753 13789 13791
+ 13692 1
+ 476 13778
= 13793 13794
spec 13784 13674 13785
spec 13795 51 13796
subst 13752 13757 13754 13792 13797
subst 13752 13754 13733 13755 13798
refl 13748
law 13800
subst 13751 13747 13733 13799 13801
+ 13693 1
+ 476 13793
= 13803 13804
spec 13784 13675 13785
spec 13805 51 13806
subst 13732 13748 13734 13802 13807
subst 13732 13734 13724 13746 13808
refl 13728
law 13810
subst 13731 13727 13724 13809 13811
+ 13694 1
+ 5 13803
= 13813 13814
spec 22 13676 10257
spec 13815 51 13816
subst 13723 13728 13725 13812 13817
subst 13723 13725 13715 13726 13818
refl 13719
law 13820
subst 13722 13718 13715 13819 13821
+ 13695 1
+ 5 13813
= 13823 13824
spec 22 13677 10257
spec 13825 51 13826
subst 13714 13719 13716 13822 13827
subst 13714 13716 13706 13717 13828
refl 13710
law 13830
subst 13713 13709 13706 13829 13831
+ 13696 1
+ 5 13823
= 13833 13834
spec 22 13678 10257
spec 13835 51 13836
subst 13705 13710 13707 13832 13837
subst 13705 13707 13680 13708 13838
refl 13701
law 13840
subst 13704 13700 13680 13839 13841
+ 13697 1
+ 51 13833
= 13843 13844
spec 12330 13679 12331
spec 13845 51 13846
subst 13699 13701 13681 13842 13847
s 13680
= 1 13698
+ 13680 0
s 13851
+ 13697 0
s 13853
= 13854 193
add0 13680
law 13856
refl 13852
law 13858
subst 13855 13851 13680 13857 13859
addS 13680 0
law 13861
subst 13699 13852 13849 13860 13862
refl 13690
law 13864
subst 13850 13690 13849 13863 13865
= 13687 193
= 13686 1
+ 1 13665
+ 1 13869
+ 51 13870
* 225 13871
+ 5 476
+ 5 13873
+ 51 13874
* 10475 13875
= 13876 1
+ 1 13675
+ 13871 13878
+ 5 13692
+ 13875 13880
= 13881 1
+ 13870 13878
+ 51 13883
+ 13874 13880
+ 51 13885
= 13886 225
= 13885 1
+ 13869 13878
+ 1 13889
+ 13873 13880
+ 5 13891
= 13892 8
= 13891 1
+ 13665 13878
+ 1 13895
+ 476 13880
+ 5 13897
= 13898 8
+ 476 8
+ 5 13736
= 13900 13901
spec 13743 1 13744
spec 13902 13675 13903
refl 13896
law 13905
subst 13899 13895 13677 13904 13906
+ 13873 1
= 13908 13901
spec 22 13665 10257
spec 13909 13878 13910
subst 13894 13896 13678 13907 13911
refl 13890
law 13913
subst 13893 13889 13678 13912 13914
+ 13874 1
+ 5 13908
= 13916 13917
spec 22 13869 10257
spec 13918 13878 13919
subst 13888 13890 13679 13915 13920
refl 13884
law 13922
subst 13887 13883 13679 13921 13923
+ 13875 1
+ 51 13916
= 13925 13926
spec 12330 13870 12331
spec 13927 13878 13928
subst 13882 13884 13680 13924 13929
* 51 13871
* 1 13871
+ 13931 13932
* 51 13875
* 5 13875
+ 13934 13935
= 13936 1
+ 13871 13932
+ 13875 13935
= 13939 13925
= 13935 1
* 1 13870
+ 52 13942
* 5 13874
+ 10307 13944
= 13945 1
+ 1 13942
+ 5 13944
= 13948 8
= 13944 1
* 1 13869
+ 13665 13951
* 5 13873
+ 476 13953
= 13954 13736
* 5 8
+ 476 59
= 13956 13957
spec 73 1 10361
spec 13958 13665 13959
refl 13952
law 13961
subst 13955 13951 13674 13960 13962
spec 13958 13869 13959
subst 13950 13952 13675 13963 13964
refl 13947
law 13966
subst 13949 13942 13675 13965 13967
+ 1 13944
= 13945 13969
refl 13943
law 13971
subst 13970 52 1 10369 13972
subst 13946 13947 13878 13968 13973
spec 10376 13870 10377
subst 13941 13943 13878 13974 13975
refl 13938
law 13977
subst 13940 13932 13878 13976 13978
+ 1 13935
= 13936 13980
= 13934 1
* 51 13870
+ 12455 13983
* 51 13874
+ 12455 13985
= 13986 1
+ 51 13983
+ 51 13985
= 13989 225
= 13985 1
* 51 13869
+ 55 13992
* 51 13873
+ 231 13994
= 13995 1
+ 1 13992
+ 5 13994
= 13998 8
= 13994 1
* 51 13665
+ 55 14001
* 51 476
+ 231 14003
= 14004 1
+ 1 14001
+ 5 14003
= 14007 8
spec 56 13665 1585
refl 14006
law 14010
subst 14008 14001 13665 14009 14011
+ 1 14003
= 14004 14013
refl 14002
law 14015
subst 14014 55 1 10874 14016
subst 14005 14006 13869 14012 14017
spec 11753 1 11754
spec 11752 13665 14019
subst 14000 14002 13869 14018 14020
refl 13997
law 14022
subst 13999 13992 13869 14021 14023
+ 1 13994
= 13995 14025
refl 13993
law 14027
subst 14026 55 1 10874 14028
subst 13996 13997 13870 14024 14029
spec 11752 13869 14019
subst 13991 13993 13870 14030 14031
refl 13988
law 14033
subst 13990 13983 13870 14032 14034
+ 1 13985
= 13986 14036
refl 13984
law 14038
subst 14037 12455 51 12470 14039
subst 13987 13988 13871 14035 14040
spec 12477 13870 12478
subst 13982 13984 13871 14041 14042
refl 13933
law 14044
subst 13981 13931 13871 14043 14045
subst 13937 13938 13879 13979 14046
spec 10479 1 10480
spec 10478 13871 14048
subst 13877 13933 13879 14047 14049
subst 13877 13879 13680 13930 14050
* 225 13682
* 10475 13685
= 14053 10476
= 13685 1
* 225 225
* 10475 10475
= 14057 1
+ 225 13869
spec 12329 13869 12918
* 1 225
+ 12475 14061
* 51 10475
* 5 10475
+ 14063 14064
= 14065 1
+ 225 14061
+ 10475 14064
= 14068 12328
= 14064 1
+ 52 13665
+ 10307 476
+ 1 476
= 14072 14073
refl 14071
law 14075
subst 14074 52 1 10369 14076
spec 10376 1 10377
subst 14070 14071 13869 14077 14078
refl 14067
law 14080
subst 14069 14061 13869 14079 14081
+ 1 14064
= 14065 14083
= 14063 1
+ 12455 231
= 14086 1
+ 51 55
+ 51 231
= 14089 225
refl 14088
law 14091
subst 14090 55 1 10874 14092
+ 1 231
= 14086 14094
refl 12476
law 14096
subst 14095 12455 51 12470 14097
subst 14087 14088 225 14093 14098
spec 12477 1 12478
subst 14085 12476 225 14099 14100
refl 14062
law 14102
subst 14084 12475 225 14101 14103
subst 14066 14067 14059 14082 14104
spec 10478 225 14048
subst 14058 14062 14059 14105 14106
subst 14058 14059 13871 14060 14107
* 225 193
* 10475 6
= 14110 10476
refl 14109
law 14112
subst 14111 193 225 1783 14113
* 1 6
= 13685 14115
refl 13682
law 14117
subst 14116 193 225 1783 14118
subst 14055 14109 14056 14114 14119
subst 14055 14056 13871 14108 14120
refl 14052
law 14122
subst 14054 13682 13871 14121 14123
* 1 13685
= 13686 14125
refl 13683
law 14127
subst 14126 193 225 1783 14128
subst 13868 14052 13872 14124 14129
subst 13868 13872 13680 14051 14130
refl 13684
law 14132
subst 13867 13683 13680 14131 14133
subst 13689 13849 13690 13866 14134
subst 13689 13690 13681 13848 14135
subst 13688 13684 13681 14136 14133
+ 51 225
+ 51 13869
* 14138 14139
+ 51 10475
+ 51 13873
* 14141 14142
= 14143 1
+ 1 13878
+ 51 14145
+ 14139 14146
+ 5 13880
+ 51 14148
+ 14142 14149
= 14150 1
+ 13869 14146
+ 51 14152
+ 13873 14149
+ 51 14154
= 14155 225
= 14154 1
+ 13665 14146
+ 1 14158
+ 476 14149
+ 5 14160
= 14161 8
= 14160 1
+ 13665 14145
+ 51 14164
+ 476 14148
+ 51 14166
= 14167 225
= 14166 1
spec 13902 13878 13903
subst 14169 13896 13678 13907 14170
refl 14165
law 14172
subst 14168 14164 13678 14171 14173
spec 13738 14145 13745
subst 14163 14165 13706 14174 14175
refl 14159
law 14177
subst 14162 14158 13706 14176 14178
spec 13909 14146 13910
subst 14157 14159 13707 14179 14180
subst 14157 13707 13680 13708 14181
refl 14153
law 14183
subst 14156 14152 13680 14182 14184
+ 14142 1
+ 51 13908
= 14186 14187
spec 12330 13869 12331
spec 14188 14146 14189
subst 14151 14153 13681 14185 14190
* 51 14139
* 225 14139
+ 14192 14193
* 51 14142
* 10475 14142
+ 14195 14196
= 14197 1
+ 14139 14193
+ 14142 14196
= 14200 14186
= 14196 1
+ 1 13674
+ 14139 14203
+ 5 13691
+ 14142 14205
= 14206 1
+ 13869 14203
+ 51 14208
+ 13873 14205
+ 51 14210
= 14211 225
= 14210 1
+ 13665 14203
+ 1 14214
+ 476 14205
+ 5 14216
= 14217 8
spec 13902 13674 13903
refl 14215
law 14220
subst 14218 14214 13878 14219 14221
spec 13909 14203 13910
subst 14213 14215 14145 14222 14223
refl 14209
law 14225
subst 14212 14208 14145 14224 14226
spec 14188 14203 14189
subst 14207 14209 14146 14227 14228
* 1 14139
+ 14192 14230
* 5 14142
+ 14195 14232
= 14233 1
+ 14139 14230
+ 14142 14232
= 14236 14186
= 14232 1
+ 52 13951
+ 10307 13953
= 14240 1
+ 1 13951
+ 5 13953
= 14243 8
refl 14242
law 14245
subst 14244 13951 13674 13960 14246
+ 1 13953
= 14240 14248
refl 14239
law 14250
subst 14249 52 1 10369 14251
subst 14241 14242 14203 14247 14252
spec 10376 13869 10377
subst 14238 14239 14203 14253 14254
refl 14235
law 14256
subst 14237 14230 14203 14255 14257
+ 1 14232
= 14233 14259
= 14195 1
+ 12455 13992
+ 12455 13994
= 14263 1
+ 51 13992
+ 51 13994
= 14266 225
refl 14265
law 14268
subst 14267 13992 13869 14021 14269
= 14263 14025
refl 14262
law 14272
subst 14271 12455 51 12470 14273
subst 14264 14265 14139 14270 14274
spec 12477 13869 12478
subst 14261 14262 14139 14275 14276
refl 14231
law 14278
subst 14260 14192 14139 14277 14279
subst 14234 14235 14204 14258 14280
spec 10478 14139 14048
subst 14202 14231 14204 14281 14282
subst 14202 14204 14146 14229 14283
refl 14199
law 14285
subst 14201 14193 14146 14284 14286
+ 1 14196
= 14197 14288
refl 14194
law 14290
subst 14289 14192 14139 14277 14291
subst 14198 14199 14147 14287 14292
* 14141 1
+ 55 10476
= 14294 14295
spec 10479 225 10480
spec 14296 14139 14297
subst 14144 14194 14147 14293 14298
subst 14144 14147 13681 14191 14299
* 193 1
s 14301
* 14138 14302
* 14141 13671
= 14304 14294
= 13671 1
+ 13869 51
+ 13873 51
= 14308 1
+ 51 13665
+ 1 14310
spec 11785 13665 11787
+ 13665 51
+ 1 14313
+ 476 51
+ 5 14315
= 14316 8
= 13736 14073
spec 15 13665 1585
spec 14318 51 14319
refl 14314
law 14321
subst 14317 14313 14310 14320 14322
spec 13909 51 13910
subst 14309 14314 14311 14323 14324
subst 14309 14311 14139 14312 14325
s 13869
= 1 14308
+ 13869 0
s 14329
+ 13873 0
s 14331
= 14332 193
add0 13869
law 14334
refl 14330
law 14336
subst 14333 14329 13869 14335 14337
addS 13869 0
law 14339
subst 14309 14330 14327 14338 14340
refl 14307
law 14342
subst 14328 14307 14327 14341 14343
= 13671 193
= 13670 1
* 225 1
* 10475 5
= 14348 1
+ 55 13665
+ 231 476
= 14351 14073
refl 14350
law 14353
subst 14352 55 1 10874 14354
spec 10478 1 14048
subst 14349 14350 13869 14355 14356
= 13670 64
refl 14301
law 14359
subst 14358 193 225 1783 14360
subst 14346 14347 13869 14357 14361
refl 14302
law 14363
subst 14345 14301 13869 14362 14364
subst 14306 14327 14307 14344 14365
subst 14306 14307 14139 14326 14366
refl 14303
law 14368
subst 14305 14302 14139 14367 14369
* 1 13671
= 13672 14371
s 193
= 2568 1
+ 225 51
+ 10475 51
= 14376 1
+ 51 1745
+ 51 1537
= 14379 225
refl 14378
law 14381
subst 14380 1745 225 1765 14382
spec 12329 51 12918
subst 14377 14378 14138 14383 14384
s 225
= 1 14376
+ 225 0
s 14388
+ 10475 0
s 14390
= 14391 193
add0 225
law 14393
refl 14389
law 14395
subst 14392 14388 225 14394 14396
addS 225 0
law 14398
subst 14377 14389 14386 14397 14399
refl 14375
law 14401
subst 14387 14375 14386 14400 14402
= 2568 193
refl 14373
law 14405
subst 14404 193 225 1783 14406
subst 14374 14386 14375 14403 14407
subst 14374 14375 14138 14385 14408
* 14373 14302
refl 14410
law 14411
subst 14372 14373 14138 14409 14412
subst 13673 14303 14140 14370 14413
subst 13673 14140 13681 14300 14414
subst 13673 13681 13684 14137 14415
subst 13668 193 5 13669 14416
mp 13661 13662 14417
intro 14418
mp 13658 1585 14419
intro 14420
gen 14421
mp 196 13651 14422
intro 14423
dne 14424
intro 14425
gen 14426
mp 484 13649 14427
intro 14428
spec 198 1 1585
imp 423 2829
spec 189 0 1585
spec 14431 1 14432
mp 423 14433 1585
mp 2828 14434 2805
intro 14435
mp 192 14430 14436
intro 14437
gen 14438
mp 475 14429 14439
intro 14440
imp 1591 459
imp 423 14442
all 14443
imp 14444 463
imp 14445 89
imp 14446 89
imp 423 14447
imp 14448 89
imp 14449 89
all 14450
imp 14451 89
imp 471 14452
all 14453
imp 219 459
imp 423 14455
all 14456
imp 14457 200
imp 14458 89
imp 14459 89
imp 423 14460
imp 14461 89
imp 14462 89
all 14463
imp 14464 89
ind 471
= 59 168
imp 14467 89
all 14468
imp 14469 89
imp 219 14470
imp 423 14471
all 14472
imp 102 89
imp 14473 14474
imp 14475 89
imp 14476 89
imp 229 14477
imp 14478 89
spec 14463 193 1585
mp 229 1585 12860
mp 423 2821 1585
mp 219 14482 1585
mp 2818 2819 14483
intro 14484
dne 14485
intro 14486
intro 14487
gen 14488
mp 14473 1585 14489
mp 102 14490 8904
intro 14491
mp 14476 14481 14492
intro 14493
mp 14479 14480 14494
intro 14495
mp 14465 14466 14496
= 8 682
imp 14498 89
all 14499
imp 14500 89
imp 14501 459
imp 423 14502
all 14503
imp 14504 2007
imp 14505 89
imp 14506 89
imp 423 14507
imp 14508 89
imp 14509 89
all 14510
imp 14511 89
* 5 168
= 225 14513
imp 14514 89
all 14515
imp 14516 89
* 17 263
= 59 14518
imp 14519 89
all 14520
imp 14521 89
imp 1591 14522
imp 423 14523
all 14524
= 113 14513
imp 14526 89
all 14527
imp 14528 89
imp 14529 89
imp 14525 14530
imp 14531 89
imp 14532 89
imp 14517 14533
imp 14534 89
spec 14510 14115 1585
spec 430 1 1585
spec 429 6 14537
mp 423 14538 1585
mp 2045 14539 2054
mp 14517 1585 14540
= 1 168
imp 14542 89
= 70 112
imp 14544 89
all 14545
imp 14546 89
= 70 148
imp 14548 89
all 14549
imp 14550 89
imp 14547 14551
spec 443 1 1585
spec 442 5 14553
spec 14552 168 14554
imp 500 552
imp 423 14556
spec 14557 1 1585
mp 423 14558 1585
spec 222 17 12162
spec 209 168 9641
mp 1591 14561 1585
mp 14543 14562 1585
mp 366 14560 14563
mp 455 14559 14564
mp 459 14555 14565
mp 14522 1585 14566
intro 14567
= 64 14513
spec 14520 5 1585
= 12283 14518
subst 2802 1 168 1585 2804
* 1 263
= 367 14573
spec 66 168 1585
spec 14574 5 14575
subst 14571 168 1 14572 14576
mp 14569 14570 14577
intro 14578
mp 14522 1585 14579
intro 14580
mp 14543 14568 14581
intro 14582
dne 14583
intro 14584
intro 14585
gen 14586
mp 14525 1585 14587
= 8 14513
imp 14589 89
all 14590
imp 14591 89
spec 1867 1 1868
spec 2036 14115 14593
mp 121 14594 1585
spec 450 1 1585
spec 449 6 14596
mp 2045 14597 2054
mp 14592 14595 14598
mp 14529 14588 14599
intro 14600
mp 14532 14541 14601
intro 14602
mp 14535 14536 14603
intro 14604
intro 14605
mp 121 1585 1585
intro 14607
intro 14608
mp 464 1585 14609
intro 14610
dne 14611
mp 121 14606 14612
intro 14613
mp 462 1585 1585
intro 14615
intro 14616
mp 464 1585 14617
intro 14618
dne 14619
mp 462 14614 14620
intro 14621
mp 465 1585 1585
intro 14623
intro 14624
mp 467 1585 14625
intro 14626
dne 14627
mp 465 14622 14628
intro 14629
mp 467 1585 8192
intro 14631
dne 14632
mp 423 14630 14633
intro 14634
mp 468 14635 1585
mp 14512 1585 14636
intro 14637
gen 14638
mp 470 1585 14639
intro 14640
dne 14641
intro 14642
gen 14643
mp 14454 14497 14644
gen 14645
mp 473 14441 14646
intro 14647
+ 10310 1
= 14649 69
imp 14650 89
all 14651
imp 14652 89
= 25 10310
imp 14654 89
all 14655
imp 14656 89
= 113 11157
imp 14658 89
all 14659
imp 14660 89
+ 11157 1
= 14662 5
imp 14663 89
all 14664
imp 14665 89
imp 14666 121
imp 14661 14667
spec 2037 10307 2038
spec 14668 59 14669
= 5 10307
spec 9648 10307 9649
= 1 10310
refl 10307
law 14674
subst 14673 10307 5 10333 14675
mp 14671 14672 14676
mp 14657 14670 14677
= 14662 148
imp 14679 89
all 14680
imp 14681 89
imp 423 14682
imp 11971 14683
= 147 11168
imp 14685 89
all 14686
imp 14687 89
imp 108 14688
imp 2233 14689
all 14690
= 1856 112
imp 14692 89
all 14693
imp 14694 89
* 276 17
+ 14696 1
= 14697 148
imp 14698 89
all 14699
imp 14700 89
imp 108 14701
imp 14695 14702
all 14703
all 14704
spec 157 5 1585
spec 14705 5 14706
spec 14691 51 14707
spec 14684 1 14708
mp 8227 14709 8229
mp 423 14710 1585
mp 14653 14678 14711
intro 14712
gen 14713
gen 14714
mp 451 14648 14715
intro 14716
= 10815 485
imp 14718 89
all 14719
imp 14720 89
* 112 64
= 14722 69
spec 14719 64 1585
* 127 10968
= 14725 1
* 432 5
* 11168 17
= 14728 12283
refl 14727
law 14730
subst 14729 432 17 1585 14731
= 1 14728
spec 11657 1 11658
spec 11203 5 14734
subst 14733 14727 14722 14735 14731
subst 14726 14727 69 14732 14736
mp 14723 14724 14737
intro 14738
mp 14721 1585 14739
intro 14740
gen 14741
mp 435 1585 14742
intro 14743
dne 14744
intro 14745
gen 14746
gen 14747
gen 14748
mp 444 14717 14749
intro 14750
+ 12455 1
= 14752 69
imp 14753 89
all 14754
imp 14755 89
= 225 12455
imp 14757 89
all 14758
imp 14759 89
= 14752 5
imp 14761 89
all 14762
imp 14763 89
imp 14764 423
imp 14760 14765
spec 2088 12455 2089
spec 14766 59 14767
= 51 12455
= 51 1
imp 14770 423
spec 110 51 1585
spec 14771 12455 14772
= 1 12455
refl 12455
law 14775
subst 14774 12455 51 12470 14776
mp 14769 14773 14777
mp 14760 14768 14778
= 14752 148
imp 14780 89
all 14781
imp 14782 89
imp 423 14783
imp 614 14784
= 9849 11168
imp 14786 89
all 14787
imp 14788 89
imp 108 14789
imp 496 14790
all 14791
spec 9864 5 9865
spec 14792 51 14793
spec 14785 1 14794
mp 419 14795 1585
mp 423 14796 1585
mp 14756 14779 14797
intro 14798
intro 14799
gen 14800
gen 14801
mp 431 14751 14802
intro 14803
imp 395 89
all 14805
= 8922 17
imp 14807 89
all 14808
imp 14809 89
imp 14810 89
imp 737 14811
imp 14812 89
imp 14813 89
all 14814
imp 14815 89
* 193 5
spec 379 14817 1585
spec 14816 17 14818
imp 745 89
all 14820
imp 14821 89
spec 14820 1 1585
imp 8929 745
* 517 1
+ 14825 5
= 14826 633
imp 14827 89
all 14828
imp 14829 89
imp 14830 89
imp 7897 14831
imp 14832 89
imp 14833 8263
all 14834
= 388 640
imp 14836 89
all 14837
imp 14838 89
imp 14839 89
imp 386 14840
imp 14841 89
= 640 397
imp 14843 89
all 14844
imp 14845 89
imp 14846 89
imp 386 14847
imp 14848 89
imp 14842 14849
all 14850
all 14851
spec 408 112 1585
spec 14852 17 14853
spec 14835 5 14854
spec 14824 1 14855
mp 395 14856 1585
mp 404 14823 14857
intro 14858
mp 14822 1585 14859
intro 14860
gen 14861
mp 14806 14819 14862
intro 14863
dne 14864
gen 14865
gen 14866
gen 14867
mp 415 14804 14868
intro 14869
mp 394 1585 9056
intro 14871
dne 14872
mp 386 1585 14873
mp 392 1585 1585
intro 14875
intro 14876
mp 394 1585 14877
intro 14878
dne 14879
spec 280 1 1585
= 1 9069
subst 14882 388 127 1585 9077
subst 5081 388 397 9078 14883
mp 398 14881 14884
intro 14885
mp 282 1585 14886
intro 14887
gen 14888
mp 391 14880 14889
intro 14890
dne 14891
mp 401 14874 14892
intro 14893
intro 14894
gen 14895
gen 14896
gen 14897
gen 14898
mp 409 14870 14899
intro 14900
= 368 168
imp 14902 89
all 14903
imp 14904 89
imp 14905 89
imp 366 14906
imp 14907 89
imp 14908 89
all 14909
imp 14910 89
imp 378 14911
all 14912
= 7 168
imp 14914 89
all 14915
imp 14916 89
+ 13652 5
= 14918 0
imp 14919 89
all 14920
imp 14921 89
imp 14922 89
imp 14917 14923
imp 14924 89
imp 14925 89
all 14926
imp 14927 89
ind 378
+ 58 0
= 14930 0
imp 14931 89
all 14932
imp 14933 89
imp 14934 89
imp 229 14935
imp 14936 89
spec 14926 0 1585
* 193 0
+ 14939 0
= 14940 0
spec 14932 0 1585
* 6 0
+ 14943 0
= 14944 1
mul0 193
law 14946
add0 14939
law 14948
subst 14945 14939 0 14947 14949
mp 14941 14942 14950
intro 14951
mp 14934 14481 14952
intro 14953
mp 14937 14938 14954
intro 14955
mp 14928 14929 14956
+ 692 5
= 14958 263
imp 14959 89
all 14960
imp 14961 89
imp 14962 89
imp 11949 14963
imp 14964 89
imp 14965 89
all 14966
imp 14967 89
mp 372 1585 1585
intro 14969
intro 14970
mp 374 1585 14971
intro 14972
dne 14973
+ 9113 5
= 14975 682
imp 14976 89
all 14977
imp 14978 89
imp 14979 89
imp 12040 14980
imp 14981 89
imp 14982 89
all 14983
imp 14984 89
= 6 263
imp 14986 89
+ 4860 1
= 14988 682
imp 14989 89
all 14990
imp 14991 89
+ 692 168
= 14993 263
imp 14994 89
all 14995
imp 14996 89
imp 14997 89
imp 14992 14998
imp 14999 89
spec 14983 6 1585
imp 1716 89
= 265 5
imp 15003 89
all 15004
imp 15005 89
imp 15002 15006
imp 1496 15007
spec 210 6 1585
spec 15008 263 15009
mp 8235 15010 1585
mp 14987 15011 1585
mp 14992 1585 15012
+ 367 6
= 15014 168
spec 14995 1 1585
+ 689 168
= 15017 1
s 368
s 9099
= 15020 193
refl 15019
law 15022
subst 15021 368 17 1585 15023
addS 367 5
law 15025
subst 15018 15019 168 15024 15026
mp 15015 15016 15027
intro 15028
mp 14997 15013 15029
intro 15030
mp 15000 15001 15031
intro 15032
mp 14985 1585 15033
intro 15034
+ 692 0
= 15036 263
imp 15037 89
all 15038
imp 15039 89
imp 15040 89
imp 9838 15041
imp 15042 89
spec 14983 0 1585
spec 229 112 1585
mp 9838 1585 15045
* 263 193
+ 15047 0
= 15048 168
spec 15038 193 1585
+ 9535 0
= 15051 1
+ 367 263
= 9380 1
+ 64 1
+ 64 168
= 15055 15056
= 1 682
subst 14542 6 263 1585 1721
refl 263
law 15060
subst 15058 263 6 15059 15061
+ 58 6
refl 15063
law 15064
subst 15057 6 263 15062 15065
subst 15054 15014 168 15027 15066
mulS 263 1
law 15068
add0 15047
law 15070
subst 15052 15047 15053 15069 15071
subst 15052 15053 168 15067 15072
mp 15049 15050 15073
intro 15074
mp 15040 15046 15075
intro 15076
mp 15043 15044 15077
intro 15078
mp 14985 1585 15079
intro 15080
mp 14987 15035 15081
intro 15082
dne 15083
mp 14985 1585 15084
intro 15085
gen 15086
mp 371 14974 15087
intro 15088
dne 15089
intro 15090
mp 374 1585 9271
intro 15092
dne 15093
mp 366 15091 15094
mp 14968 1585 15095
intro 15096
gen 15097
mp 377 1585 15098
intro 15099
dne 15100
intro 15101
gen 15102
mp 14913 14957 15103
gen 15104
mp 380 14901 15105
intro 15106
s 246
s 15108
= 15109 238
imp 15110 89
all 15111
imp 15112 89
imp 15113 89
imp 236 15114
imp 15115 89
= 15109 255
imp 15117 89
all 15118
imp 15119 89
imp 15120 89
imp 253 15121
imp 15122 89
= 15109 278
imp 15124 89
all 15125
imp 15126 89
imp 15127 89
imp 275 15128
imp 15129 89
= 15109 293
imp 15131 89
all 15132
imp 15133 89
imp 15134 89
imp 291 15135
imp 15136 89
= 15109 311
imp 15138 89
all 15139
imp 15140 89
imp 15141 89
imp 309 15142
imp 15143 89
imp 15137 15144
imp 15130 15145
imp 343 15146
all 15147
all 15148
all 15149
imp 15116 89
imp 15150 15151
imp 15152 89
imp 15153 89
imp 15123 15154
imp 15155 89
imp 15156 89
imp 15116 15157
imp 15158 89
imp 15159 89
all 15160
imp 15161 89
spec 360 15109 1585
s 12455
= 225 15164
imp 15165 89
all 15166
imp 15167 89
* 1 15164
+ 15169 0
= 15109 15170
imp 15171 89
all 15172
imp 15173 89
imp 15174 89
imp 15168 15175
imp 15176 89
* 246 51
s 15178
= 247 15179
imp 15180 89
all 15181
imp 15182 89
* 1 15179
+ 15184 51
= 15109 15185
imp 15186 89
all 15187
imp 15188 89
imp 15189 89
imp 15183 15190
imp 15191 89
* 263 51
s 15193
= 169 15194
imp 15195 89
all 15196
imp 15197 89
* 1 15194
+ 15199 17
= 15109 15200
imp 15201 89
all 15202
imp 15203 89
imp 15204 89
imp 15198 15205
imp 15206 89
* 264 51
s 15208
= 7 15209
imp 15210 89
all 15211
imp 15212 89
* 1 15209
+ 15214 5
= 15109 15215
imp 15216 89
all 15217
imp 15218 89
imp 15219 89
imp 15213 15220
imp 15221 89
* 303 51
s 15223
= 302 15224
imp 15225 89
all 15226
imp 15227 89
* 1 15224
+ 15229 18
= 15109 15230
imp 15231 89
all 15232
imp 15233 89
imp 15234 89
imp 15228 15235
imp 15236 89
imp 15222 15237
imp 15207 15238
imp 343 15239
all 15240
all 15241
all 15242
imp 15177 89
imp 15243 15244
imp 15245 89
imp 15246 89
imp 15192 15247
imp 15248 89
imp 15249 89
imp 15177 15250
imp 15251 89
spec 15160 51 1585
+ 51 51
= 15254 15164
spec 15166 51 1585
= 1 15164
= 15164 1
= 1 15254
= 15254 1
+ 51 0
s 15261
= 15262 193
add0 51
law 15264
refl 15262
law 15266
subst 15263 15261 51 15265 15267
addS 51 0
law 15269
subst 15260 15262 246 15268 15270
refl 15254
law 15272
subst 15259 15254 246 15271 15273
= 15164 193
refl 15164
law 15276
subst 15275 12455 51 12470 15277
subst 15258 246 15254 15274 15278
subst 15257 15164 15254 15279 15277
mp 15255 15256 15280
intro 15281
mp 15168 1585 15282
* 246 15164
+ 15284 0
= 15109 15285
spec 15172 246 1585
= 15109 1
+ 51 15254
+ 51 15289
= 1 15285
= 15285 1
+ 15290 0
add0 15290
law 15294
= 15285 1767
= 15284 1
* 15254 15254
= 15298 1
+ 15254 15254
+ 15254 1
= 15301 14138
spec 12330 51 12331
spec 15302 15254 15303
* 51 15254
+ 15305 15305
= 15306 1
+ 15254 15305
= 15308 15301
= 15305 1
+ 12455 12455
= 15311 1
+ 51 12455
= 15313 225
refl 15313
law 15315
subst 15314 12455 51 12470 15316
+ 1 12455
= 15311 15318
refl 15311
law 15320
subst 15319 12455 51 12470 15321
subst 15312 15313 15254 15317 15322
spec 12477 51 12478
subst 15310 15311 15254 15323 15324
refl 15308
law 15326
subst 15309 15305 15254 15325 15327
+ 1 15305
= 15306 15329
refl 15306
law 15331
subst 15330 15305 15254 15325 15332
subst 15307 15308 15300 15328 15333
* 15254 1
+ 55 55
= 15335 15336
spec 10479 51 10480
spec 15337 15254 15338
subst 15299 15306 15300 15334 15339
subst 15299 15300 15290 15304 15340
* 15254 15164
= 15342 15335
refl 15342
law 15344
subst 15343 15164 15254 15279 15345
= 15284 15169
refl 15284
law 15348
subst 15347 246 15254 15274 15349
subst 15297 15342 15298 15346 15350
subst 15297 15298 15290 15341 15351
refl 15285
law 15353
subst 15296 15284 15290 15352 15354
subst 15292 15293 15290 15295 15355
subst 15291 15285 15290 15356 15354
+ 15289 51
= 15358 1
+ 15254 51
+ 51 15360
= 15361 225
spec 15302 51 15303
refl 15361
law 15364
subst 15362 15360 15289 15363 15365
+ 15289 1
+ 51 15301
= 15367 15368
spec 12330 15254 12331
spec 15369 51 15370
subst 15359 15361 15290 15366 15371
s 15289
= 1 15358
+ 15289 0
s 15375
= 15376 193
add0 15289
law 15378
refl 15376
law 15380
subst 15377 15375 15289 15379 15381
addS 15289 0
law 15383
subst 15359 15376 15373 15382 15384
refl 15358
law 15386
subst 15374 15358 15373 15385 15387
= 15109 193
= 15108 1
s 15254
= 1 15360
= 15360 1
+ 15254 0
s 15394
= 15395 193
add0 15254
law 15397
refl 15395
law 15399
subst 15396 15394 15254 15398 15400
addS 15254 0
law 15402
subst 15393 15395 15391 15401 15403
refl 15360
law 15405
subst 15392 15360 15391 15404 15406
= 15108 193
refl 15108
law 15409
subst 15408 246 15254 15274 15410
subst 15390 15391 15360 15407 15411
subst 15390 15360 15289 15363 15412
refl 15109
law 15414
subst 15389 15108 15289 15413 15415
subst 15288 15373 15358 15388 15416
subst 15288 15358 15290 15372 15417
subst 15288 15290 15285 15357 15418
mp 15286 15287 15419
intro 15420
mp 15174 15283 15421
intro 15422
mp 15177 1585 15423
+ 246 51
= 15425 15179
spec 15181 51 1585
= 15425 1
= 1 15179
= 15179 1
= 15179 193
= 15178 1
* 15254 51
= 15433 1
spec 15337 51 15338
subst 15434 15311 15254 15323 15435
= 15178 52
refl 15178
law 15438
subst 15437 246 15254 15274 15439
subst 15432 15433 15254 15436 15440
refl 15179
law 15442
subst 15431 15178 15254 15441 15443
subst 15430 15391 15360 15407 15444
subst 15430 15360 15289 15363 15445
subst 15429 15179 15289 15446 15443
= 15425 1745
refl 15425
law 15449
subst 15448 246 15254 15274 15450
subst 15428 15360 15289 15363 15451
subst 15428 15289 15179 15447 15452
mp 15426 15427 15453
intro 15454
mp 15183 1585 15455
* 51 15179
+ 15457 51
= 15109 15458
spec 15187 51 1585
= 1 15458
= 15458 1
= 15458 1745
= 15457 1
* 51 15289
= 15465 1
+ 12455 15305
= 15467 1
+ 51 15305
= 15469 225
refl 15469
law 15471
subst 15470 15305 15254 15325 15472
= 15467 15329
refl 15467
law 15475
subst 15474 12455 51 12470 15476
subst 15468 15469 15289 15473 15477
spec 12477 15254 12478
subst 15466 15467 15289 15478 15479
= 15457 55
refl 15457
law 15482
subst 15481 15179 15289 15446 15483
subst 15464 15465 15289 15480 15484
refl 15458
law 15486
subst 15463 15457 15289 15485 15487
subst 15462 15358 15290 15372 15488
subst 15461 15458 15290 15489 15487
subst 15288 15290 15458 15490 15418
mp 15459 15460 15491
intro 15492
mp 15189 15456 15493
intro 15494
mp 15192 1585 15495
= 265 263
imp 15497 89
all 15498
imp 15499 89
spec 181 168 1585
= 2 263
imp 15502 89
all 15503
imp 15504 89
= 4663 0
imp 15506 89
all 15507
imp 15508 89
imp 97 4846
imp 15509 15510
spec 4859 0 4861
spec 15511 168 15512
mp 343 15513 1585
spec 97 168 1585
mp 15505 15514 15515
mp 15500 15501 15516
intro 15517
dne 15518
intro 15519
intro 15520
intro 15521
gen 15522
gen 15523
gen 15524
mp 15243 1585 15525
mp 15177 15526 15423
intro 15527
mp 15246 15496 15528
intro 15529
mp 15249 15424 15530
intro 15531
mp 15252 15253 15532
intro 15533
mp 15162 15163 15534
intro 15535
mp 362 15107 15536
intro 15537
imp 269 15146
all 15539
all 15540
all 15541
imp 15123 89
imp 15542 15543
imp 15544 89
imp 15545 89
imp 15123 15546
imp 15547 89
imp 15548 89
imp 15116 15549
imp 15550 89
imp 15551 89
all 15552
imp 15553 89
spec 337 15109 1585
imp 269 15239
all 15556
all 15557
all 15558
imp 15192 89
imp 15559 15560
imp 15561 89
imp 15562 89
imp 15192 15563
imp 15564 89
imp 15565 89
imp 15177 15566
imp 15567 89
spec 15552 51 1585
= 4663 51
imp 15570 89
all 15571
imp 15572 89
imp 423 4846
imp 15573 15574
spec 4859 51 4861
spec 15575 168 15576
mp 269 15577 1585
mp 2049 15578 9869
mp 15500 15501 15579
intro 15580
dne 15581
intro 15582
intro 15583
intro 15584
gen 15585
gen 15586
gen 15587
mp 15559 1585 15588
mp 15192 15589 15495
intro 15590
mp 15562 15496 15591
intro 15592
mp 15565 15424 15593
intro 15594
mp 15568 15569 15595
intro 15596
mp 15554 15555 15597
intro 15598
mp 339 15538 15599
intro 15600
imp 97 229
spec 175 0 1585
spec 15602 1 15603
mp 97 15604 3082
gen 15605
mp 230 15601 15606
intro 15607
= 1738 1537
imp 15609 89
all 15610
imp 15611 89
= 11036 18
imp 15613 89
all 15614
imp 15615 89
imp 15616 2034
all 15617
spec 166 5 1585
spec 15618 1 15619
spec 164 51 15620
= 1738 168
imp 15622 89
all 15623
imp 15624 89
+ 2154 1
= 15626 263
imp 15627 89
all 15628
imp 15629 89
= 15626 5
imp 15631 89
all 15632
imp 15633 89
imp 1496 15634
imp 15630 15635
+ 2159 1
= 15637 17
imp 15638 89
all 15639
imp 15640 89
= 15637 5
imp 15642 89
all 15643
imp 15644 89
imp 108 15645
imp 15641 15646
all 15647
spec 125 1537 1585
spec 15648 6 15649
spec 15636 1745 15650
= 1537 6
imp 12896 15634
spec 110 1537 1585
spec 15653 6 15654
subst 14542 6 10475 12911 1721
subst 12896 10475 6 15656 12894
mp 15652 15655 15657
mp 15625 15651 15658
= 7 1537
imp 15660 89
all 15661
imp 15662 89
spec 1692 1745 1701
mp 173 15664 1585
= 193 1745
imp 1763 186
spec 110 193 1585
spec 15667 1745 15668
mp 15666 15669 1826
mp 15663 15665 15670
mp 1732 15659 15671
mp 15612 15621 15672
intro 15673
gen 15674
gen 15675
mp 224 15608 15676
intro 15677
spec 214 1 1585
spec 213 0 15679
mp 219 15680 1585
mp 97 15681 3082
intro 15682
gen 15683
mp 221 15678 15684
intro 15685
spec 1699 1 1700
spec 11926 5 15687
spec 8640 1 8641
mp 108 15689 1585
mp 187 15690 1585
mp 186 15688 15691
mp 204 15692 1585
mp 1639 1640 15693
intro 15694
dne 15695
intro 15696
intro 15697
gen 15698
gen 15699
mp 215 15686 15700
intro 15701
mp 192 14430 1585
spec 1512 1 1585
+ 682 5
= 15705 1
= 1 133
refl 135
law 15708
subst 15707 135 17 1585 15709
subst 2283 17 135 15710 2576
= 15705 128
+ 51 2226
+ 112 193
+ 127 6
= 1 15715
= 15715 1
+ 112 225
+ 127 10475
= 15719 1
+ 51 113
+ 51 2668
= 15722 225
refl 15721
law 15724
subst 15723 113 2226 3030 15725
+ 127 225
+ 51 128
= 15727 15728
spec 10720 51 10721
spec 15729 1 15730
subst 15720 15721 15713 15726 15731
= 15715 128
refl 15714
law 15734
subst 15733 193 225 1783 15735
subst 15717 15718 15713 15732 15736
subst 15716 15714 15713 15737 15735
+ 2151 1
+ 10456 5
= 15740 1
+ 10456 1
= 15742 15728
spec 12330 112 12331
spec 15743 1 15744
subst 15741 15721 15713 15726 15745
= 15705 13
refl 786
law 15748
subst 15747 263 2151 2186 15749
subst 15706 15739 15713 15746 15750
subst 15706 15713 15714 15738 15751
subst 15712 193 5 13669 15752
subst 15706 135 17 15711 15753
mp 2096 15704 15754
intro 15755
mp 1514 1585 15756
intro 15757
gen 15758
mp 196 15703 15759
intro 15760
dne 15761
mp 2099 1585 15762
intro 15763
= 112 113
= 1 2162
refl 12897
law 15767
subst 15766 12897 17 13286 15768
subst 15765 0 1 2805 15769
subst 4229 25 5 1585 15770
mp 37 1585 15771
intro 15772
dne 15773
mp 2099 1585 15774
intro 15775
mp 192 15764 15776
intro 15777
dne 15778
mp 2099 1585 15779
intro 15780
gen 15781
mp 107 1585 15782
intro 15783
dne 15784
intro 15785
intro 15786
gen 15787
gen 15788
mp 211 15702 15789
intro 15790
imp 186 89
imp 15792 1548
all 15793
imp 206 15794
all 15795
imp 97 89
imp 15797 219
all 15798
ind 206
mp 97 1585 3082
intro 15801
dne 15802
intro 15803
gen 15804
mp 15799 15800 15805
imp 2007 500
spec 15807 1 1585
imp 756 7010
spec 175 17 1585
spec 15809 1 15810
mp 121 15811 1585
subst 1572 193 5 13669 15812
mp 2099 1585 15813
intro 15814
mp 463 15808 15815
mp 455 1793 15816
subst 14501 193 5 13669 15817
mp 1668 1585 15818
intro 15819
gen 15820
mp 196 15703 15821
intro 15822
dne 15823
mp 1548 1585 15824
intro 15825
spec 97 6 1585
subst 1591 0 1 2805 15827
mp 1548 1585 15828
intro 15829
mp 192 15826 15830
intro 15831
dne 15832
intro 15833
gen 15834
intro 15835
gen 15836
mp 15796 15806 15837
mp 207 15791 15838
intro 15839
= 193 0
imp 15841 89
= 6 193
imp 15843 89
all 15844
imp 15845 89
imp 15842 15846
imp 198 15847
all 15848
= 0 0
imp 15850 89
= 0 193
imp 15852 89
all 15853
imp 15854 89
imp 15851 15855
ind 198
mp 15850 1585 2837
intro 15858
dne 15859
intro 15860
mp 15856 15857 15861
= 193 193
spec 15844 1 1585
mp 15863 15864 1785
intro 15865
intro 15866
intro 15867
gen 15868
mp 15849 15862 15869
mp 199 15840 15870
intro 15871
mp 186 15688 1585
spec 110 1 1585
spec 109 5 15874
subst 3048 5 1 1585 3080
mp 2802 15875 15876
mp 204 15873 15877
mp 1639 1640 15878
intro 15879
intro 15880
gen 15881
gen 15882
mp 190 15872 15883
intro 15884
nz 1
law 15886
+ 5 193
= 15888 1769
+ 1 6
= 15890 1767
= 6 0
imp 15891 15892
+ 1 168
= 15894 13
= 168 5
imp 15895 15896
all 15897
spec 46 193 1585
spec 15898 0 15899
spec 15893 5 15900
+ 17 6
= 15902 1
= 1 12897
refl 1769
law 15905
subst 15904 1769 5 12901 15906
subst 12878 5 1769 15907 1585
+ 17 10475
= 15909 1
+ 17 225
= 15911 12888
spec 10563 51 10564
spec 15912 1 15913
subst 15910 11784 12875 12886 15914
= 15902 25
refl 15888
law 15917
subst 15916 193 225 1783 15918
subst 15903 11783 12875 15915 15919
subst 15903 12875 7 12916 15920
subst 15903 7 1769 15908 15921
mp 15889 15901 15922
mp 15841 15887 15923
mp 89 1585 15924
intro 15925
gen 15926
mp 179 1585 15927
intro 15928
dne 15929
intro 15930
gen 15931
mp 182 15885 15932
intro 15933
spec 1688 1 1585
= 2644 193
= 1 135
refl 25
law 15938
subst 15937 25 5 1585 15939
subst 3048 5 25 15940 3080
= 2644 1
+ 51 42
s 25
= 1 2645
= 2645 1
+ 42 51
+ 5 112
+ 15948 51
= 15949 1
+ 1 12879
spec 11785 17 11787
+ 1 1733
+ 5 2154
= 15954 8
refl 15953
law 15956
subst 15955 1733 12879 13281 15957
+ 15948 1
= 15959 10561
spec 22 17 10257
spec 15960 51 15961
subst 15950 15953 15951 15958 15962
subst 15950 15951 15943 15952 15963
s 42
= 1 15949
+ 42 0
s 15967
+ 15948 0
s 15969
= 15970 193
add0 42
law 15972
refl 15968
law 15974
subst 15971 15967 42 15973 15975
addS 42 0
law 15977
subst 15950 15968 15965 15976 15978
refl 15947
law 15980
subst 15966 15947 15965 15979 15981
= 2645 193
spec 8036 1 8037
refl 15944
law 15985
subst 15983 25 42 15984 15986
subst 15946 15965 15947 15982 15987
subst 15946 15947 15943 15964 15988
subst 15945 15944 15943 15989 15986
+ 2151 5
= 15991 1
+ 51 135
= 15993 225
refl 12888
law 15995
subst 15994 25 42 15984 15996
= 15739 15721
spec 12330 17 12331
spec 15998 1 15999
subst 15992 12888 15943 15997 16000
= 2644 13
refl 169
law 16003
subst 16002 168 12879 13296 16004
subst 15942 12887 15943 16001 16005
subst 15942 15943 15944 15990 16006
subst 15936 25 5 15941 16007
mp 170 15935 16008
intro 16009
mp 1690 1585 16010
intro 16011
gen 16012
mp 107 1585 16013
intro 16014
dne 16015
intro 16016
gen 16017
gen 16018
mp 176 15934 16019
intro 16020
+ 113 5
= 16022 18
= 11036 113
= 2668 112
imp 16024 16025
= 7726 8
= 7725 5
imp 16027 16028
all 16029
spec 40 113 1585
spec 16030 17 16031
spec 16026 5 16032
+ 2668 17
= 16034 1
+ 1 15948
+ 133 5
= 1 16037
= 16037 1
+ 17 127
+ 16040 5
= 16041 1
+ 5 2226
spec 32 112 10579
+ 17 2668
= 16045 25
refl 10561
law 16047
subst 16046 113 2226 3030 16048
+ 16040 1
+ 17 128
= 16050 16051
spec 10214 112 10215
spec 16052 1 16053
subst 16042 10561 16043 16049 16054
subst 16042 16043 16036 16044 16055
= 16037 13
spec 2156 5 2157
refl 159
law 16059
subst 16057 135 15948 16058 16060
subst 16039 15959 16036 16056 16061
subst 16038 159 16036 16062 16060
+ 2226 5
+ 2190 17
= 16065 1
+ 1 135
+ 5 133
= 16068 8
refl 16067
law 16070
subst 16069 135 15948 16058 16071
= 2191 10729
spec 22 112 10257
spec 16073 5 16074
subst 16066 16067 16036 16072 16075
= 16034 42
refl 16022
law 16078
subst 16077 113 2226 3030 16079
subst 16035 16064 16036 16076 16080
subst 16035 16036 159 16063 16081
subst 16035 159 18 1585 16082
mp 16023 16033 16083
mp 114 3028 16084
intro 16085
mp 132 1585 16086
intro 16087
gen 16088
mp 162 1585 16089
intro 16090
dne 16091
intro 16092
gen 16093
gen 16094
gen 16095
mp 167 16021 16096
intro 16097
* 276 112
+ 16099 1
= 16100 146
imp 16101 89
all 16102
imp 16103 89
* 633 127
+ 16105 1
= 16106 16099
imp 16107 89
all 16108
imp 16109 89
+ 10944 10815
+ 16099 16111
= 16112 146
spec 16108 16111 1585
+ 10969 64
+ 16105 16115
= 16116 11441
= 1 10097
refl 596
law 16119
subst 16118 596 127 1585 16120
subst 3929 127 596 16121 3931
* 10097 5
+ 10969 16123
+ 16105 16124
* 10097 1
= 16125 16126
= 1 2668
refl 113
law 16129
subst 16128 113 17 1585 16130
subst 2283 17 113 16131 2576
= 16125 1
+ 10944 11084
+ 10138 16134
+ 64 16135
* 596 113
* 10097 2668
= 1 16138
= 16138 1
+ 5 276
* 16141 2226
+ 17 633
* 16143 2190
= 16144 1
+ 64 10944
+ 10138 11084
+ 16146 16147
+ 10968 10969
* 127 633
+ 10157 16150
+ 16149 16151
= 16152 1
+ 10944 16147
+ 64 16154
+ 10969 16151
+ 10968 16156
= 16157 10987
+ 10969 10184
+ 10157 12315
= 16159 16160
spec 13340 10138 13341
spec 16161 11084 16162
refl 16155
law 16164
subst 16158 16154 16135 16163 16165
+ 16149 1
+ 10968 12315
= 16167 16168
spec 11104 10944 11105
spec 16169 16147 16170
subst 16153 16155 16136 16166 16171
* 5 2226
* 276 2226
+ 16173 16174
* 17 2190
* 633 2190
+ 16176 16177
= 16178 1
+ 16146 16174
+ 16149 16177
= 16181 16167
= 16177 1
+ 10472 16099
+ 10788 16105
= 16185 1
+ 10138 16099
+ 10157 16105
= 16188 10184
spec 10795 112 10796
refl 16187
law 16191
subst 16189 16099 11084 16190 16192
+ 1 16105
= 16185 16194
refl 16184
law 16196
subst 16195 10472 10138 10797 16197
subst 16186 16187 16147 16193 16198
* 633 8
+ 10788 10794
= 16200 16201
* 640 8
* 640 5
+ 16204 13484
= 16203 16205
all 16206
spec 74 276 1585
spec 16207 1 16208
spec 16202 112 16209
subst 16183 16184 16147 16199 16210
refl 16180
law 16212
subst 16182 16174 16147 16211 16213
+ 1 16177
= 16178 16215
= 16176 1
+ 59 10944
+ 69 10969
= 16219 13160
refl 16218
law 16221
subst 16220 59 64 12375 16222
spec 10324 1 10325
spec 72 112 16224
subst 16217 16218 16146 16223 16225
refl 16175
law 16227
subst 16216 16173 16146 16226 16228
subst 16179 16180 16148 16214 16229
* 16143 1
+ 70 10794
= 16231 16232
* 135 1
+ 432 59
= 16234 16235
all 16236
spec 80 5 1585
spec 16237 276 16238
spec 16233 2226 16239
subst 16145 16175 16148 16230 16240
subst 16145 16148 16136 16172 16241
* 16141 113
* 16143 2668
= 16244 16231
refl 16243
law 16246
subst 16245 113 2226 3030 16247
* 1 2668
= 16138 16249
spec 10418 5 10419
refl 16137
law 16252
subst 16250 596 16141 16251 16253
subst 16140 16243 16142 16248 16254
subst 16140 16142 16136 16242 16255
subst 16139 16137 16136 16256 16253
+ 10138 10944
+ 64 16258
+ 11084 16259
+ 10157 10969
+ 10968 16261
+ 16150 16262
= 16263 1
+ 11084 16258
+ 64 16265
+ 16150 16261
+ 10968 16267
= 16268 10987
= 16267 1
+ 11084 10944
+ 10138 16271
+ 16150 10969
+ 10157 16273
= 16274 10184
+ 16150 1
+ 1 16150
= 16276 16277
spec 15 11084 1585
spec 16278 10944 16279
refl 16272
law 16281
subst 16275 16271 16134 16280 16282
+ 16150 10184
+ 10157 16276
= 16284 16285
* 276 640
+ 16287 8
+ 16287 1
+ 5 16289
= 16288 16290
all 16291
spec 34 11084 1585
spec 16292 10138 16293
spec 16286 10944 16294
subst 16270 16272 16135 16283 16295
refl 16266
law 16297
subst 16269 16265 16135 16296 16298
+ 16150 10987
+ 10968 16276
= 16300 16301
spec 16292 64 16293
spec 16302 16258 16303
subst 16264 16266 16136 16299 16304
* 596 1
+ 10944 16306
+ 11084 16307
+ 16150 16124
= 16309 16276
= 16124 1
+ 64 10138
+ 10944 16312
+ 10968 10157
+ 10969 16314
= 16315 1
+ 10944 10138
+ 64 16317
+ 10969 10157
+ 10968 16319
= 16320 10987
spec 13161 10138 13162
refl 16318
law 16323
subst 16321 16317 16258 16322 16324
+ 10969 10987
= 16326 16168
spec 13340 64 13341
spec 16327 10138 16328
subst 16316 16318 16259 16325 16329
= 16124 12315
= 16123 1
* 16141 1
* 16143 5
= 16334 1
+ 59 10472
+ 69 10788
= 16337 1
+ 64 10472
+ 10968 10788
= 16340 10987
refl 16339
law 16342
subst 16341 10472 10138 10797 16343
= 16337 10801
refl 16336
law 16346
subst 16345 59 64 12375 16347
subst 16338 16339 16312 16344 16348
spec 16233 1 16239
subst 16335 16336 16312 16349 16350
= 16123 64
refl 16306
law 16353
subst 16352 596 16141 16251 16354
subst 16332 16333 16312 16351 16355
refl 16307
law 16357
subst 16331 16306 16312 16356 16358
subst 16311 16313 16259 16330 16359
refl 16308
law 16361
subst 16310 16307 16259 16360 16362
+ 1 16124
= 16125 16364
+ 16099 16307
refl 16366
law 16367
subst 16365 16099 11084 16190 16368
subst 16133 16308 16260 16363 16369
subst 16133 16260 16136 16305 16370
subst 16133 16136 16137 16257 16371
subst 16127 113 17 16132 16372
subst 16117 596 127 16122 16373
mp 16113 16114 16374
intro 16375
mp 16110 1585 16376
intro 16377
gen 16378
mp 116 1585 16379
intro 16380
dne 16381
mp 16104 1585 16382
intro 16383
gen 16384
mp 131 1585 16385
intro 16386
dne 16387
intro 16388
intro 16389
gen 16390
gen 16391
gen 16392
gen 16393
mp 158 16098 16394
intro 16395
+ 2611 1
= 16397 133
imp 16398 89
all 16399
imp 16400 89
+ 2630 1
= 16402 2611
imp 16403 89
all 16404
imp 16405 89
+ 2611 8
= 16407 133
spec 16404 8 1585
+ 2630 18
= 16410 2226
+ 10097 1
= 16410 16412
= 16410 1
+ 5 3507
+ 1 16415
+ 596 113
+ 10097 2668
= 1 16418
= 16418 1
+ 16141 2226
+ 16143 2190
= 16422 1
+ 1 3507
+ 5 16424
spec 32 3507 10579
+ 276 2226
+ 5 16427
+ 633 2190
+ 17 16429
= 16430 25
= 16429 1
+ 1 2611
+ 5 2630
= 16434 8
spec 10418 112 10419
refl 16433
law 16437
subst 16435 2611 3507 16436 16438
+ 633 8
+ 5 7780
= 16440 16441
+ 640 8
+ 5 7795
= 16443 16444
all 16445
spec 34 276 1585
spec 16446 1 16447
spec 16442 112 16448
subst 16432 16433 16424 16439 16449
refl 16428
law 16451
subst 16431 16427 16424 16450 16452
+ 16143 1
+ 17 7780
= 16454 16455
spec 10214 276 10215
spec 16456 2226 16457
subst 16423 16428 16425 16453 16458
subst 16423 16425 16416 16426 16459
+ 16141 113
+ 16143 2668
= 16462 16454
refl 16461
law 16464
subst 16463 113 2226 3030 16465
+ 1 2668
= 16418 16467
refl 16417
law 16469
subst 16468 596 16141 16251 16470
subst 16420 16461 16421 16466 16471
subst 16420 16421 16416 16460 16472
subst 16419 16417 16416 16473 16470
+ 3507 13
+ 127 633
+ 16476 7044
= 16477 1
+ 1 16141
+ 112 16479
+ 5 16143
+ 127 16481
= 16482 1
+ 112 16141
+ 1 16484
+ 127 16143
+ 5 16486
= 16487 8
+ 127 25
= 16489 16051
spec 10720 5 10721
spec 16490 276 16491
refl 16485
law 16493
subst 16488 16484 16415 16492 16494
spec 10730 16141 10731
subst 16483 16485 16416 16495 16496
+ 276 13
+ 112 16498
+ 633 7044
+ 127 16500
= 16501 128
= 16500 1
+ 1 596
+ 5 10097
= 16505 8
refl 16504
law 16507
subst 16506 596 16141 16251 16508
spec 16442 5 16448
subst 16503 16504 16479 16509 16510
refl 16499
law 16512
subst 16502 16498 16479 16511 16513
+ 16476 1
+ 127 7780
= 16515 16516
+ 596 1
= 16518 10717
all 16519
spec 23 112 1585
spec 16520 276 16521
spec 16517 13 16522
subst 16478 16499 16480 16514 16523
subst 16478 16480 16416 16497 16524
+ 3507 8
+ 16476 18
= 16527 16515
refl 16526
law 16529
subst 16528 8 13 10521 16530
+ 1 18
= 16410 16532
refl 16407
law 16534
subst 16533 2611 3507 16436 16535
subst 16414 16526 16475 16531 16536
subst 16414 16475 16416 16525 16537
subst 16414 16416 16417 16474 16538
subst 16413 113 17 16132 16539
subst 16411 596 127 16122 16540
mp 16408 16409 16541
intro 16542
mp 16406 1585 16543
intro 16544
gen 16545
mp 116 1585 16546
intro 16547
dne 16548
mp 16401 1585 16549
intro 16550
gen 16551
mp 131 1585 16552
intro 16553
dne 16554
intro 16555
intro 16556
gen 16557
gen 16558
gen 16559
gen 16560
mp 145 16396 16561
intro 16562
= 10728 17
spec 14693 8 1585
+ 276 18
= 16566 1
= 16566 13
= 1 7725
subst 16569 2668 112 1585 7856
subst 3934 112 2668 16570 4172
+ 1 2190
+ 7725 5
= 1 16573
= 16573 1
+ 2200 5
= 16576 1
+ 5 2155
spec 32 127 10579
+ 17 596
= 16580 25
spec 10488 1 10489
refl 10729
law 16583
subst 16581 128 2155 16582 16584
+ 17 1856
= 2205 16586
spec 10214 127 10215
spec 16587 1 16588
subst 16577 10729 16578 16585 16589
subst 16577 16578 16572 16579 16590
= 16573 13
spec 10488 5 10489
refl 11036
law 16594
subst 16592 2668 2190 16593 16595
subst 16575 2191 16572 16591 16596
subst 16574 11036 16572 16597 16595
+ 127 13
+ 276 7044
= 16600 1
+ 5 7725
= 16602 8
refl 16467
law 16604
subst 16603 2668 2190 16593 16605
all 16442
spec 34 127 1585
spec 16607 1 16608
spec 10719 5 16609
subst 16601 16467 16572 16606 16610
= 16566 1856
refl 10728
law 16613
subst 16612 8 13 10521 16614
subst 16567 16599 16572 16611 16615
subst 16567 16572 11036 16598 16616
subst 16568 2668 112 16571 16617
subst 16567 113 17 16132 16618
mp 16564 16565 16619
intro 16620
mp 14695 1585 16621
intro 16622
gen 16623
mp 116 1585 16624
intro 16625
dne 16626
mp 2034 1585 16627
intro 16628
gen 16629
mp 116 1585 16630
intro 16631
dne 16632
intro 16633
intro 16634
gen 16635
gen 16636
gen 16637
mp 126 16563 16638
intro 16639
= 1769 1
spec 106 0 1585
= 12897 1
subst 16643 5 1 1585 12901
mp 16641 16642 16644
intro 16645
intro 16646
gen 16647
gen 16648
mp 111 16640 16649
intro 16650
spec 100 51 1585
mp 1757 16652 1787
intro 16653
gen 16654
mp 103 16651 16655
intro 16656
spec 95 1 1585
spec 3 1 1585
mp 3 16658 16659
intro 16660
gen 16661
mp 98 16657 16662
intro 16663
= 1767 1
spec 90 0 1585
mp 16665 16666 1773
intro 16667
gen 16668
mp 93 16664 16669
intro 16670
* 69 193
* 5 193
* 17 16673
= 16672 16674
imp 84 16675
all 16676
* 59 0
* 1 0
* 5 16679
= 16678 16680
ind 84
* 69 0
= 16683 1
* 5 0
* 17 0
= 16686 70
= 1 16685
mul0 1
law 16689
refl 16679
law 16691
subst 16688 16679 0 16690 16692
refl 16685
law 16694
subst 16687 0 16679 16693 16695
= 1 16686
mul0 5
law 16698
subst 16697 16685 0 16699 16695
subst 2828 16685 16680 16696 16700
mul0 59
law 16702
subst 16684 0 16680 16701 16703
mp 16681 16682 16704
* 485 6
= 16706 1
+ 82 69
* 485 5
+ 16709 485
= 16710 1
+ 83 69
+ 13591 485
= 16713 1
+ 59 5
* 17 16715
+ 69 17
* 112 16717
= 16718 432
* 17 6
= 1 16720
mulS 5 1
law 16722
refl 16673
law 16724
subst 16721 16673 16715 16723 16725
refl 16716
law 16727
subst 16719 16715 16673 16726 16728
= 1 16718
+ 69 1
* 112 16731
+ 13591 432
= 16732 16733
spec 11171 59 11172
spec 16734 5 16735
subst 16730 16716 16712 16736 16728
subst 16714 16716 16674 16729 16737
= 16710 12680
refl 16708
law 16740
subst 16739 82 83 1585 16741
subst 16711 16712 16674 16738 16742
mulS 69 1
law 16744
subst 16707 16708 16674 16743 16745
intro 16746
gen 16747
mp 16677 16705 16748
gen 16749
gen 16750
mp 87 16671 16751
intro 16752
* 3927 5
= 16754 1
* 1 18
* 5 3927
= 16757 1
+ 12283 64
+ 10944 10968
= 16760 1
+ 70 64
+ 148 10968
+ 148 1
= 16763 16764
spec 66 1 1585
spec 65 5 16766
refl 16762
law 16768
subst 16765 64 59 16767 16769
+ 1 10968
= 16760 16771
spec 65 17 16766
refl 16759
law 16774
subst 16772 12283 70 16773 16775
subst 16761 16762 77 16770 16776
* 5 113
+ 10944 59
= 16778 16779
spec 73 17 10361
spec 16780 5 16781
subst 16758 16759 77 16777 16782
* 3927 1
* 1 3927
= 16784 16785
spec 66 18 1585
spec 16786 1 16787
subst 16755 16756 77 16783 16788
gen 16789
gen 16790
gen 16791
mp 81 16753 16792
intro 16793
* 17 15888
* 17 193
+ 69 16796
= 16795 16797
imp 72 16798
all 16799
* 5 1767
+ 59 16685
= 16801 16802
ind 72
* 17 1769
= 16805 1
= 69 1
+ 59 0
+ 69 0
= 16809 16731
refl 16808
law 16811
subst 16810 0 16685 16700 16812
= 1 16809
add0 59
law 16815
subst 16814 16808 59 16816 16812
subst 16807 16808 16802 16813 16817
= 16805 70
refl 16801
law 16820
subst 16819 1767 1 1773 16821
subst 16806 59 16802 16818 16822
mp 16803 16804 16823
* 112 15902
= 16825 1
* 17 9
* 112 301
= 16828 1
+ 68 17
* 112 18
+ 16831 112
= 16832 1
+ 71 17
+ 485 148
+ 16835 112
= 16836 1
+ 70 17
+ 69 16838
+ 148 112
+ 485 16840
+ 485 1
= 16841 16842
* 112 6
= 1 16844
mulS 17 1
law 16846
refl 16796
law 16848
subst 16845 16796 16838 16847 16849
refl 16839
law 16851
subst 16843 16838 16796 16850 16852
+ 16835 1
+ 485 16764
= 16854 16855
+ 10939 5
+ 16857 1
+ 10939 8
= 16858 16859
all 16860
spec 23 69 1585
spec 16861 70 16862
spec 16856 17 16863
subst 16837 16839 16797 16853 16864
= 16832 2226
refl 16830
law 16867
subst 16866 68 71 1585 16868
subst 16833 16834 16797 16865 16869
mulS 17 8
law 16871
subst 16829 16830 16797 16870 16872
= 16825 432
addS 5 1
law 16875
refl 16795
law 16877
subst 16874 15888 9 16876 16878
subst 16826 16827 16797 16873 16879
intro 16880
gen 16881
mp 16800 16824 16882
gen 16883
gen 16884
mp 75 16794 16885
intro 16886
= 16673 14817
imp 65 16888
all 16889
= 16679 48
ind 65
= 16685 1
* 0 5
= 1 16894
spec 49 1 1585
refl 48
law 16897
subst 16895 48 0 16896 16898
subst 16893 0 48 16899 16690
mp 16891 16892 16900
= 16720 1
= 16717 1
+ 64 5
* 6 17
= 1 16905
spec 62 1 1585
spec 61 5 16907
refl 14817
law 16909
subst 16906 14817 16904 16908 16910
= 16717 42
refl 16715
law 16913
subst 16912 59 64 1585 16914
subst 16903 16904 14817 16911 16915
subst 16902 16715 14817 16916 16723
intro 16917
gen 16918
mp 16890 16901 16919
gen 16920
mp 67 16887 16921
intro 16922
* 6 193
+ 16673 193
= 16924 16925
imp 61 16926
all 16927
+ 16679 0
= 14939 16929
ind 61
= 14943 1
+ 16685 0
= 1 16933
add0 16679
law 16935
refl 16929
law 16937
subst 16934 16929 16679 16936 16938
subst 2828 16679 16929 16939 16693
subst 16932 0 16929 16940 14947
mp 16930 16931 16941
* 168 6
= 16943 1
+ 13125 168
= 16945 1
+ 60 6
+ 69 5
+ 16948 168
= 16949 1
+ 60 5
s 16951
+ 16948 17
s 16953
= 16954 1
+ 16715 1
s 16956
+ 16717 5
s 16958
= 16959 1
+ 16715 193
+ 16717 6
= 16962 15890
refl 16961
law 16964
subst 16963 16715 16673 16726 16965
= 1 16962
addS 16715 1
law 16968
subst 16967 16961 16957 16969 16965
subst 16960 16961 16925 16966 16970
= 16954 193
+ 16948 1
+ 16731 5
= 16973 16974
+ 579 1
+ 16842 5
= 16976 16977
all 16978
spec 29 59 1585
spec 16979 1 16980
spec 16975 5 16981
refl 16952
law 16983
subst 16972 16951 16956 16982 16984
subst 16955 16957 16925 16971 16985
addS 60 5
law 16987
subst 16950 16952 16925 16986 16988
= 16945 15894
subst 16990 58 60 1585 15065
subst 16946 16947 16925 16989 16991
mulS 6 1
law 16993
subst 16944 15063 16925 16992 16994
intro 16995
gen 16996
mp 16928 16942 16997
gen 16998
mp 63 16923 16999
intro 17000
* 51 193
= 17002 193
imp 56 17003
all 17004
* 51 0
= 17006 0
ind 56
mul0 51
law 17009
mp 17007 17008 17010
* 51 6
= 17012 1
+ 55 51
+ 231 51
= 17015 1
+ 55 0
s 17017
+ 231 0
s 17019
= 17020 1
s 55
= 232 193
refl 17022
law 17024
subst 17023 55 1 1585 17025
= 17020 193
add0 55
law 17028
refl 17018
law 17030
subst 17027 17017 55 17029 17031
subst 17021 17022 193 17026 17032
addS 55 0
law 17034
subst 17016 17018 193 17033 17035
mulS 51 1
law 17037
subst 17013 17014 193 17036 17038
intro 17039
gen 17040
mp 17005 17011 17041
mp 57 17001 17042
intro 17043
= 10307 1
+ 16679 1
+ 16685 5
= 17047 1
= 17047 13
refl 17046
law 17050
subst 17049 16679 0 16690 17051
subst 17048 2 1 16659 17052
mulS 1 0
law 17054
subst 17045 17046 1 17053 17055
gen 17056
mp 54 17044 17057
intro 17058
* 0 193
= 17060 0
imp 49 17061
all 17062
* 0 0
= 17064 0
ind 49
mul0 0
law 17067
mp 17065 17066 17068
* 0 6
= 17070 1
+ 48 0
+ 16894 0
= 17073 1
add0 48
law 17075
subst 17074 48 0 1585 17076
mulS 0 1
law 17078
subst 17071 17072 0 17077 17079
intro 17080
gen 17081
mp 17063 17069 17082
mp 50 17059 17083
intro 17084
= 113 25
imp 17086 3713
= 128 8
= 127 5
imp 17088 17089
all 17090
spec 40 17 1585
spec 17091 5 17092
spec 17087 1 17093
= 135 1
= 15948 1
spec 14 5 1764
subst 17096 13 8 17097 1585
subst 17095 42 8 17098 15984
mp 36 17094 17099
intro 17100
gen 17101
gen 17102
gen 17103
mp 47 17085 17104
intro 17105
+ 17 193
= 17107 15888
imp 17108 37
imp 38 17109
all 17110
= 1769 1767
imp 17112 104
ind 38
subst 16643 1767 1 1773 1585
subst 3658 1769 1 17115 15907
intro 17116
mp 17113 17114 17117
= 15944 9
inj 25 8
law 17120
+ 112 6
= 17122 1
subst 17123 15888 9 16876 1585
= 1 17122
addS 17 1
law 17126
refl 17107
law 17128
subst 17125 17107 15944 17127 17129
subst 15946 17107 9 17124 17130
mp 17119 17121 17131
mp 36 1585 17132
intro 17133
intro 17134
gen 17135
mp 17111 17118 17136
gen 17137
gen 17138
mp 41 17106 17139
intro 17140
+ 112 18
= 17142 1
+ 3927 5
= 17144 1
+ 7044 1
+ 17 112
+ 17147 1
= 17148 11014
spec 10214 17 10215
spec 17149 1 17150
= 17144 13
spec 8036 5 8037
refl 19
law 17154
subst 17152 18 7044 17153 17155
subst 17145 17146 31 17151 17156
= 1 17144
+ 3927 1
= 17159 11013
spec 11038 5 11039
spec 17160 1 17161
subst 17158 19 20 17162 17155
subst 17143 19 31 17157 17163
gen 17164
gen 17165
gen 17166
mp 35 17141 17167
intro 17168
+ 17 13
+ 135 17
= 1 17171
spec 11038 1 11039
spec 10213 5 17173
refl 26
law 17175
subst 17172 26 17170 17174 17176
= 17142 113
refl 20
law 17179
subst 17178 8 13 10521 17180
subst 17143 17170 26 17177 17181
subst 17145 20 26 17182 17162
gen 17183
gen 17184
gen 17185
mp 30 17169 17186
intro 17187
+ 18 193
+ 17 15888
= 17189 17190
imp 21 17191
all 17192
+ 8 0
+ 5 1767
= 17194 17195
ind 21
+ 18 0
= 17198 1
= 18 25
= 1 1769
refl 1767
law 17202
subst 17201 1767 1 1773 17203
subst 17200 1 1767 17204 4244
add0 8
law 17206
subst 17199 8 17195 17205 17207
mp 17196 17197 17208
+ 3927 6
= 17210 1
s 19
s 17144
= 17213 1
s 20
s 17142
= 17216 1
+ 17 9
+ 112 301
= 17219 113
= 1 15902
subst 17221 15888 9 16876 15918
refl 17218
law 17223
subst 17220 9 15888 17222 17224
= 1 17219
addS 17 8
law 17227
subst 17226 17218 17215 17228 17224
subst 17217 17218 17190 17225 17229
= 17213 193
refl 17212
law 17232
subst 17231 19 20 1585 17233
subst 17214 17215 17190 17230 17234
addS 18 1
law 17236
subst 17211 17212 17190 17235 17237
intro 17238
gen 17239
mp 17193 17209 17240
gen 17241
gen 17242
mp 24 17188 17243
intro 17244
= 15888 12870
imp 14 17246
all 17247
= 1767 2
ind 14
+ 0 5
= 1 17251
refl 2
law 17253
subst 17252 2 1 16659 17254
subst 16641 1 2 17255 1773
mp 17249 17250 17256
= 301 1
s 13
= 1 12873
spec 11 1 1585
spec 10 5 17261
subst 17260 12870 17259 17262 12922
= 301 193
refl 9
law 17265
subst 17264 8 13 1585 17266
subst 17258 17259 12870 17263 17267
subst 15903 9 12870 17268 16876
intro 17269
gen 17270
mp 17248 17257 17271
gen 17272
mp 16 17245 17273
intro 17274
+ 6 193
s 15888
= 17276 17277
imp 10 17278
all 17279
+ 193 0
= 17281 1768
ind 10
+ 6 0
= 17284 1
subst 15843 1 1767 17204 1785
add0 193
law 17287
subst 17285 193 1768 17286 17288
mp 17282 17283 17289
+ 168 6
= 17291 1
s 7
s 12876
= 17294 1
s 9
s 301
= 17297 193
refl 17296
law 17299
subst 17298 9 15888 17222 17300
= 17294 193
refl 17293
law 17303
subst 17302 7 9 1585 17304
subst 17295 17296 17277 17301 17305
addS 6 1
law 17307
subst 17292 17293 17277 17306 17308
intro 17309
gen 17310
mp 17280 17290 17311
gen 17312
mp 12 17275 17313
intro 17314
+ 0 193
= 17316 193
imp 3 17317
all 17318
+ 0 0
= 17320 0
ind 3
add0 0
law 17323
mp 17321 17322 17324
+ 0 6
= 17326 1
s 2
s 17251
= 17329 193
refl 17328
law 17331
subst 17330 2 1 1585 17332
addS 0 1
law 17334
subst 17327 17328 193 17333 17335
intro 17336
gen 17337
mp 17319 17325 17338
mp 4 17315 17339"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 4
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 4
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 1 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 4 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 5 result9
    (link Peanis.Theory.pa target part9.rest 9 result10
    (link Peanis.Theory.pa target part10.rest 4 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((n1 + n2) = (Nat.succ n0)) → False)) → False) → ((((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False))) → ((∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((n2 + n4) = (Nat.succ n0)) → False)) → False) → (((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n1) → False)) → False)))))) → False)) → False) → False)) → False) → ((((n1 = 0) → (n0 = 0)) → (((n0 = 0) → (n1 = 0)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, ((n1 + n2) = (Nat.succ n0))) ∧ ((∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))) → (∃ n3 : Nat, ((n2 + n3) = n0)))) ∧ (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3))))))))) → ((∃ n4 : Nat, ((n2 + n4) = (Nat.succ n0))) → ((∃ n4 : Nat, ((n3 + n4) = n0)) → (∃ n4 : Nat, ((n2 + n4) = n1))))))))) → (((n1 = 0) → (n0 = 0)) ∧ ((n0 = 0) → (n1 = 0)))))) :=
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
