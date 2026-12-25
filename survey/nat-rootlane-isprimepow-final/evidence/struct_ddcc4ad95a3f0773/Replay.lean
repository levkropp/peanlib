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
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
= 2 9
imp 10 5
all 11
imp 12 5
z
s 14
s 15
+ 16 1
= 17 3
imp 18 5
all 19
imp 20 5
* 0 1
= 22 9
imp 23 5
all 24
imp 25 5
= 1 15
imp 27 5
= 1 3
imp 28 29
imp 26 30
all 31
imp 32 5
imp 21 33
imp 34 5
+ 15 1
= 36 0
imp 37 5
all 38
imp 39 5
* 15 0
s 41
= 17 42
imp 43 5
all 44
imp 45 5
* 1 42
+ 47 15
= 3 48
imp 49 5
all 50
imp 51 5
imp 52 5
imp 46 53
imp 54 5
s 3
+ 56 1
v n5
= 57 58
imp 59 5
all 60
imp 61 5
s 0
+ 63 1
* 56 9
s 65
= 64 66
imp 67 5
all 68
imp 69 5
v n4
* 1 66
+ 72 0
= 71 73
imp 74 5
all 75
imp 76 5
imp 77 5
imp 70 78
imp 79 5
v n6
* 0 81
s 82
+ 83 1
s 56
* 85 9
s 86
= 84 87
imp 88 5
all 89
imp 90 5
* 1 87
+ 92 82
= 71 93
imp 94 5
all 95
imp 96 5
imp 97 5
imp 91 98
imp 99 5
imp 80 100
imp 62 101
all 102
all 103
s 58
+ 105 1
s 9
* 107 0
s 108
= 106 109
imp 110 5
all 111
imp 112 5
* 1 109
+ 114 58
= 3 115
imp 116 5
all 117
imp 118 5
imp 119 5
imp 113 120
imp 121 5
imp 122 5
imp 104 123
imp 124 5
imp 125 5
imp 55 126
imp 127 5
imp 128 5
all 129
imp 130 5
imp 131 5
all 132
imp 133 5
imp 134 5
imp 40 135
imp 136 5
imp 137 5
imp 35 138
imp 139 5
imp 140 5
imp 13 141
imp 142 5
imp 143 5
all 144
imp 145 5
imp 146 5
imp 8 147
imp 148 5
imp 149 5
all 150
imp 151 5
= 17 0
imp 153 5
all 154
imp 155 5
= 22 3
imp 157 5
all 158
imp 159 5
= 1 0
imp 28 161
imp 160 162
all 163
imp 164 5
imp 156 165
imp 166 5
imp 160 5
imp 167 168
imp 169 5
imp 26 5
imp 167 171
imp 172 5
imp 173 161
all 174
imp 175 5
imp 170 176
imp 177 5
imp 178 5
all 179
imp 180 5
imp 152 181
imp 181 152
imp 183 5
imp 182 184
imp 185 5
all 186"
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
s 51
+ 246 1
* 51 5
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
= 184 0
imp 263 89
all 264
imp 265 89
* 183 127
s 267
= 7 268
imp 269 89
all 270
imp 271 89
* 1 268
+ 273 5
= 142 274
imp 275 89
all 276
imp 277 89
imp 278 89
imp 272 279
imp 280 89
v n5
* 5 282
s 283
+ 284 1
s 183
* 286 127
s 287
= 285 288
imp 289 89
all 290
imp 291 89
* 1 288
+ 293 283
= 142 294
imp 295 89
all 296
imp 297 89
imp 298 89
imp 292 299
imp 300 89
imp 281 301
imp 266 302
all 303
all 304
imp 262 89
imp 305 306
imp 307 89
imp 308 89
imp 262 309
imp 310 89
imp 311 89
all 312
imp 313 89
imp 314 89
all 315
imp 316 89
all 317
+ 51 1
= 319 6
imp 320 89
all 321
imp 322 89
all 323
= 319 17
imp 325 89
all 326
imp 327 89
= 319 5
imp 329 89
all 330
imp 331 89
= 319 69
imp 333 89
all 334
imp 335 89
imp 332 336
imp 328 337
all 338
all 339
* 127 1
= 341 17
imp 342 89
all 343
imp 344 89
= 341 69
imp 346 89
all 347
imp 348 89
imp 345 349
all 350
all 351
all 352
imp 188 123
all 354
all 355
= 25 69
imp 357 89
all 358
imp 359 89
imp 332 360
all 361
all 362
= 8 127
imp 364 89
all 365
imp 366 89
= 59 17
imp 368 89
all 369
imp 370 89
imp 367 371
imp 332 372
all 373
imp 136 89
imp 374 375
imp 376 89
imp 377 89
imp 332 378
imp 379 89
imp 380 89
all 381
imp 382 89
all 383
all 384
s 127
= 7 386
imp 387 89
all 388
imp 389 89
* 386 1
+ 391 5
= 392 17
imp 393 89
all 394
imp 395 89
imp 396 89
imp 390 397
imp 398 89
imp 399 89
all 400
imp 401 89
all 402
all 403
* 268 1
+ 405 5
= 406 142
imp 407 89
all 408
imp 409 89
imp 410 89
imp 272 411
imp 412 89
imp 413 281
all 414
all 415
all 416
all 417
imp 281 89
all 419
imp 420 89
all 421
all 422
all 423
imp 332 212
all 425
* 5 5
* 5 427
s 428
= 58 429
imp 430 89
all 431
imp 432 89
imp 332 433
all 434
* 127 17
* 436 59
* 163 70
= 437 438
all 439
all 440
all 441
all 442
= 319 142
imp 444 89
all 445
imp 446 89
= 8 142
imp 448 89
all 449
imp 450 89
= 59 282
imp 452 89
all 453
imp 454 89
imp 451 455
imp 332 456
all 457
= 25 127
imp 459 89
all 460
imp 461 89
= 7 17
imp 463 89
all 464
imp 465 89
* 183 282
s 467
* 468 5
* 386 282
s 470
* 471 1
s 472
= 469 473
imp 474 89
all 475
imp 476 89
imp 477 89
all 478
imp 479 89
imp 466 480
imp 462 481
imp 458 482
imp 447 483
all 484
all 485
all 486
all 487
s 70
* 5 489
+ 490 1
* 17 491
s 492
s 69
* 494 489
= 493 495
all 496
all 497
all 498
= 59 127
imp 500 89
all 501
imp 502 89
imp 219 503
imp 332 504
all 505
= 7 127
imp 507 89
all 508
imp 509 89
* 6 142
s 511
* 512 1
* 386 142
s 514
* 515 17
s 516
= 513 517
imp 518 89
all 519
imp 520 89
imp 510 521
all 522
imp 523 89
all 524
imp 525 89
imp 506 526
imp 328 527
all 528
all 529
s 391
+ 436 5
* 531 532
+ 17 533
* 1 532
+ 535 17
* 536 386
+ 537 5
= 534 538
all 539
all 540
all 541
all 542
= 184 515
imp 544 89
all 545
imp 546 89
* 1 515
+ 548 17
= 282 549
imp 550 89
all 551
imp 552 89
imp 553 89
imp 547 554
imp 555 89
* 515 1
= 557 5
imp 558 89
all 559
imp 560 89
+ 282 5
= 562 549
imp 563 89
all 564
imp 565 89
imp 566 89
imp 547 567
imp 568 89
imp 561 569
imp 556 570
all 571
all 572
all 573
all 574
all 575
= 319 127
imp 577 89
all 578
imp 579 89
= 59 142
imp 581 89
all 582
imp 583 89
imp 367 584
imp 332 585
all 586
= 5 549
imp 588 89
all 589
imp 590 89
imp 591 89
imp 547 592
imp 593 89
= 184 282
imp 595 89
all 596
imp 597 89
v n6
* 183 599
s 600
= 7 601
imp 602 89
all 603
imp 604 89
v n7
* 1 601
+ 607 5
= 606 608
imp 609 89
all 610
imp 611 89
imp 612 89
imp 605 613
imp 614 89
= 127 608
imp 616 89
all 617
imp 618 89
imp 619 89
imp 605 620
imp 621 89
imp 615 622
imp 598 623
all 624
all 625
imp 626 89
imp 594 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 367 632
imp 587 633
imp 580 634
all 635
all 636
all 637
all 638
imp 281 451
all 640
all 641
all 642
all 643
imp 215 466
all 645
all 646
s 142
+ 648 1
s 282
= 649 650
imp 651 89
all 652
imp 653 89
* 648 5
+ 655 127
= 656 282
* 648 1
+ 658 17
= 659 282
imp 660 219
imp 657 661
imp 654 662
all 663
all 664
all 665
all 666
all 667
all 668
= 184 386
imp 670 89
all 671
imp 672 89
+ 391 17
= 674 142
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
= 392 142
imp 682 89
all 683
imp 684 89
imp 685 89
imp 390 686
imp 687 89
imp 688 119
imp 681 689
all 690
all 691
all 692
all 693
imp 281 413
all 695
all 696
all 697
all 698
= 7 515
imp 700 89
all 701
imp 702 89
+ 548 5
= 282 704
imp 705 89
all 706
imp 707 89
imp 708 89
imp 703 709
imp 710 89
imp 711 119
imp 556 712
all 713
all 714
all 715
all 716
all 717
= 143 5
imp 719 89
all 720
imp 721 89
* 183 142
s 723
= 7 724
imp 725 89
all 726
imp 727 89
* 1 724
+ 729 5
= 127 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 728 735
imp 736 89
imp 615 737
imp 598 738
all 739
all 740
imp 741 89
all 742
imp 743 89
imp 722 744
imp 374 745
imp 332 746
all 747
all 748
all 749
all 750
+ 386 1
s 655
= 752 753
imp 754 89
all 755
imp 756 89
* 1 753
+ 758 127
= 17 759
imp 760 89
all 761
imp 762 89
imp 763 89
imp 757 764
imp 765 89
= 184 599
imp 767 89
all 768
imp 769 89
* 183 606
s 771
= 7 772
imp 773 89
all 774
imp 775 89
v n8
* 1 772
+ 778 5
= 777 779
imp 780 89
all 781
imp 782 89
imp 783 89
imp 776 784
imp 785 89
imp 786 281
imp 770 787
all 788
all 789
imp 790 89
imp 766 791
imp 792 89
imp 793 89
all 794
imp 795 89
imp 796 89
all 797
imp 798 89
all 799
all 800
all 801
all 802
* 183 777
s 804
= 7 805
imp 806 89
all 807
imp 808 89
v n9
* 1 805
+ 811 5
= 810 812
imp 813 89
all 814
imp 815 89
imp 816 89
imp 809 817
imp 818 89
imp 819 615
imp 598 820
all 821
all 822
= 184 127
imp 824 89
all 825
imp 826 89
= 282 730
imp 828 89
all 829
imp 830 89
imp 831 89
imp 728 832
imp 833 89
imp 834 615
imp 827 835
imp 823 836
all 837
all 838
all 839
all 840
all 841
all 842
all 843
* 5 606
s 845
+ 846 1
= 847 288
imp 848 89
all 849
imp 850 89
+ 293 845
= 142 852
imp 853 89
all 854
imp 855 89
imp 856 89
imp 851 857
imp 858 89
imp 281 859
imp 770 860
all 861
all 862
imp 766 89
imp 863 864
imp 865 89
imp 866 89
imp 262 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 872 89
all 873
imp 874 89
s 599
= 184 876
imp 877 89
all 878
imp 879 89
imp 880 860
all 881
all 882
* 127 282
s 884
+ 885 1
s 648
* 887 5
s 888
= 886 889
imp 890 89
all 891
imp 892 89
* 1 889
+ 894 884
= 17 895
imp 896 89
all 897
imp 898 89
imp 899 89
imp 893 900
imp 901 89
imp 902 89
imp 883 903
imp 904 89
imp 905 89
imp 262 906
imp 907 89
imp 908 89
all 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 875 914
all 915
all 916
all 917
imp 875 89
all 919
imp 920 89
all 921
all 922
* 5 599
s 924
+ 925 1
= 926 288
imp 927 89
all 928
imp 929 89
+ 293 924
= 142 931
imp 932 89
all 933
imp 934 89
imp 935 89
imp 930 936
imp 937 89
imp 281 938
imp 266 939
all 940
all 941
= 752 249
imp 943 89
all 944
imp 945 89
+ 254 127
= 17 947
imp 948 89
all 949
imp 950 89
imp 951 89
imp 946 952
imp 953 89
imp 954 89
imp 942 955
imp 956 89
imp 957 89
imp 262 958
imp 959 89
imp 960 89
all 961
imp 962 89
imp 963 89
all 964
imp 965 89
= 1 51
imp 966 967
all 968
all 969
= 752 889
imp 971 89
all 972
imp 973 89
+ 894 127
= 17 975
imp 976 89
all 977
imp 978 89
imp 979 89
imp 974 980
imp 981 89
imp 982 89
imp 883 983
imp 984 89
imp 985 89
imp 262 986
imp 987 89
imp 988 89
all 989
imp 990 89
imp 991 89
all 992
imp 993 89
= 184 606
imp 995 89
all 996
imp 997 89
* 5 777
s 999
+ 1000 1
= 1001 288
imp 1002 89
all 1003
imp 1004 89
+ 293 999
= 142 1006
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
imp 1005 1011
imp 1012 89
imp 281 1013
imp 998 1014
all 1015
all 1016
* 650 5
s 1018
= 752 1019
imp 1020 89
all 1021
imp 1022 89
* 1 1019
+ 1024 127
= 17 1025
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
imp 1023 1030
imp 1031 89
imp 1032 89
imp 1017 1033
imp 1034 89
imp 1035 89
imp 262 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
* 1 127
= 5 1045
imp 1046 89
imp 1044 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
imp 994 1052
all 1053
all 1054
all 1055
= 649 1019
imp 1057 89
all 1058
imp 1059 89
+ 1024 142
= 17 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1060 1066
imp 1067 89
imp 1068 89
imp 1017 1069
imp 1070 89
imp 1071 89
imp 262 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 1044 119
imp 1080 1081
all 1082
all 1083
all 1084
all 1085
* 5 810
s 1087
+ 1088 1
= 1089 288
imp 1090 89
all 1091
imp 1092 89
+ 293 1087
= 142 1094
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
imp 1093 1099
imp 1100 89
imp 281 1101
imp 770 1102
all 1103
all 1104
imp 1105 864
imp 1106 89
imp 1107 89
imp 262 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
+ 777 599
= 184 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 1102
all 1122
all 1123
* 282 127
s 1125
+ 1126 1
+ 599 142
s 1128
* 1129 5
s 1130
= 1127 1131
imp 1132 89
all 1133
imp 1134 89
* 1 1131
+ 1136 1125
= 17 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1135 1142
imp 1143 89
imp 1144 89
imp 1124 1145
imp 1146 89
imp 1147 89
imp 262 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 1116 1156
all 1157
all 1158
imp 875 1159
all 1160
all 1161
all 1162
= 184 777
imp 1164 89
all 1165
imp 1166 89
imp 1167 1102
all 1168
all 1169
* 876 5
s 1171
= 649 1172
imp 1173 89
all 1174
imp 1175 89
* 1 1172
+ 1177 142
= 17 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1176 1183
imp 1184 89
imp 1185 89
imp 1170 1186
imp 1187 89
imp 1188 89
imp 262 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 998 1102
all 1198
all 1199
imp 1200 1033
imp 1201 89
imp 1202 89
imp 262 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
= 70 5
imp 1212 89
all 1213
imp 1214 89
imp 1211 1215
imp 1197 1216
imp 147 1217
all 1218
all 1219
all 1220
all 1221
all 1222
= 184 51
imp 1224 89
all 1225
imp 1226 89
imp 1227 302
all 1228
all 1229
* 246 5
s 1231
= 752 1232
imp 1233 89
all 1234
imp 1235 89
* 1 1232
+ 1237 127
= 17 1238
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
imp 1236 1243
imp 1244 89
imp 1245 89
imp 1230 1246
imp 1247 89
imp 1248 89
imp 262 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
all 1257
= 247 17
imp 1259 89
all 1260
imp 1261 89
imp 967 89
= 1 17
imp 1263 1264
imp 503 1265
all 1266
imp 1267 89
imp 1262 1268
imp 1269 89
= 247 5
imp 1271 89
all 1272
imp 1273 89
= 1 5
imp 1263 1275
imp 371 1276
all 1277
imp 1278 89
imp 1274 1279
imp 1280 89
imp 1215 119
imp 119 1215
imp 1283 89
imp 1282 1284
imp 1285 89
imp 1281 1286
imp 1270 1287
all 1288
all 1289
imp 207 123
imp 1215 1291
all 1292
all 1293
= 48 5
imp 1295 89
all 1296
imp 1297 89
imp 1298 206
all 1299
imp 371 119
imp 1215 1301
all 1302
all 1303
= 59 51
imp 1305 89
all 1306
imp 1307 89
imp 1308 967
all 1309
imp 231 89
all 1311
imp 1312 89
imp 1313 206
all 1314
imp 371 371
imp 102 1316
all 1317
imp 1318 89
imp 92 1319
imp 1320 89
imp 1321 89
imp 102 1322
imp 1323 89
all 1324
+ 69 1
= 1326 127
imp 1327 89
imp 510 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
imp 332 1336
all 1337
all 1338
= 17 0
= 1 127
imp 1340 1341
+ 341 5
= 1343 142
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
imp 510 1348
imp 1349 89
imp 580 1350
imp 1351 89
imp 1342 1352
imp 1353 89
imp 1330 1354
all 1355
all 1356
all 1357
all 1358
= 5 0
imp 1360 1264
+ 70 5
= 1362 127
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
imp 466 1367
imp 1368 89
imp 328 1369
imp 1370 89
imp 1361 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
all 1376
all 1377
imp 503 371
imp 584 1379
all 1380
imp 1381 89
imp 371 1382
imp 1383 89
imp 1384 89
imp 503 1385
imp 1386 89
imp 584 371
imp 503 1388
all 1389
imp 1390 89
imp 503 1391
imp 1392 89
imp 1393 89
imp 371 1394
imp 1395 89
imp 1387 1396
all 1397
all 1398
all 1399
= 341 18
imp 1401 89
all 1402
imp 1403 89
= 341 5
imp 1405 89
all 1406
imp 1407 89
imp 1404 1408
imp 345 1409
all 1410
all 1411
all 1412
imp 1404 345
imp 1408 1414
all 1415
all 1416
all 1417
+ 17 163
+ 0 341
= 1419 1420
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
imp 1427 1215
all 1428
all 1429
* 282 5
+ 142 1431
* 282 1
+ 127 1433
= 1432 1434
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
+ 127 1431
+ 17 1433
= 1442 1443
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
= 1432 1443
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
imp 1450 1457
imp 1441 1458
all 1459
all 1460
all 1461
all 1462
* 142 5
+ 127 1464
* 142 1
+ 17 1466
= 1465 1467
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
all 1472
imp 1473 89
+ 17 1464
+ 127 1466
= 1475 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
imp 1474 1483
all 1484
all 1485
all 1486
= 1466 127
imp 1488 89
all 1489
imp 1490 89
imp 1474 1450
imp 1491 1492
all 1493
all 1494
all 1495
all 1496
imp 1215 1427
all 1498
all 1499
imp 455 371
imp 584 1501
all 1502
imp 1503 89
imp 584 1504
imp 1505 89
imp 1506 89
imp 503 1507
imp 1508 89
imp 503 1501
all 1510
imp 1511 89
imp 584 1512
imp 1513 89
imp 1514 89
imp 371 1515
imp 1516 89
imp 1509 1517
imp 1441 1518
all 1519
all 1520
all 1521
all 1522
imp 1340 1360
= 7 142
imp 1525 89
all 1526
imp 1527 89
+ 436 1
= 1529 142
imp 1530 89
imp 1528 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 580 1536
imp 1537 89
imp 1524 1538
imp 1539 89
imp 1330 1540
all 1541
all 1542
all 1543
all 1544
imp 1360 206
imp 328 1333
imp 1547 89
imp 1546 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
all 1553
all 1554
= 752 282
imp 1556 89
all 1557
imp 1558 89
* 142 127
+ 1560 17
= 1561 282
imp 1562 89
imp 1559 1563
imp 1564 89
= 7 282
imp 1566 89
all 1567
imp 1568 89
+ 1464 1
= 1570 282
imp 1571 89
imp 1569 1572
imp 1573 89
= 127 5
= 17 1
imp 1576 89
imp 1575 1577
imp 1578 89
imp 1574 1579
imp 1565 1580
all 1581
all 1582
all 1583
all 1584
all 1585
all 1586
imp 1354 1330
imp 1540 1588
imp 580 1589
all 1590
all 1591
all 1592
all 1593
imp 1354 1327
imp 1540 1595
all 1596
all 1597
all 1598
all 1599
+ 142 341
= 1419 1601
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 1373 1608
all 1609
all 1610
all 1611
= 127 0
= 5 17
imp 1613 1614
= 184 142
imp 1616 89
all 1617
imp 1618 89
+ 1466 17
= 1620 127
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
imp 1619 1625
imp 1626 89
imp 447 1627
imp 1628 89
imp 1615 1629
imp 1630 89
imp 455 1388
all 1632
imp 1633 89
imp 503 1634
imp 1635 89
imp 1636 89
imp 584 1637
imp 1638 89
imp 1517 1639
imp 1631 1640
all 1641
all 1642
all 1643
all 1644
imp 1387 89
all 1646
imp 1647 89
imp 462 1648
all 1649
all 1650
all 1651
all 1648
all 1653
imp 1215 1408
imp 345 1655
all 1656
all 1657
all 1658
* 436 1
= 1660 163
imp 1661 89
all 1662
imp 1663 89
imp 1215 1664
all 1665
all 1666
all 1667
imp 1340 89
imp 1664 1215
imp 1669 1670
all 1671
all 1672
all 1673
= 341 282
imp 1675 89
all 1676
imp 1677 89
= 341 142
imp 1679 89
all 1680
imp 1681 89
= 59 599
imp 1683 89
all 1684
imp 1685 89
imp 455 584
imp 1686 1687
all 1688
imp 1689 89
imp 1682 1690
imp 1691 89
imp 1692 89
imp 1678 1693
imp 1694 89
* 17 282
= 59 1696
imp 1697 89
all 1698
imp 1699 89
* 17 142
= 59 1701
imp 1702 89
all 1703
imp 1704 89
* 17 127
= 59 1706
imp 1707 89
all 1708
imp 1709 89
imp 1705 1710
imp 1700 1711
imp 1695 1712
all 1713
all 1714
all 1715
all 1716
all 1717
all 1283
all 1719
imp 371 967
imp 503 1721
all 1722
= 55 17
imp 1724 89
all 1725
imp 1726 89
imp 371 1308
imp 503 1728
all 1729
imp 1730 89
imp 97 1731
imp 1732 89
imp 1733 89
imp 1727 1734
imp 1735 89
imp 1723 1736
all 1737
all 1738
imp 503 967
imp 371 1740
all 1741
= 59 436
imp 1743 89
all 1744
imp 1745 89
imp 1746 503
imp 503 1746
imp 1748 89
imp 1747 1749
imp 1750 89
imp 1742 1751
all 1752
all 1753
all 1754
imp 584 967
imp 371 1756
all 1757
imp 1746 371
imp 371 1746
imp 1760 89
imp 1759 1761
imp 1762 89
imp 1758 1763
all 1764
all 1765
all 1766
= 247 127
imp 1768 89
all 1769
imp 1770 89
imp 1263 1341
imp 584 1772
all 1773
imp 1774 89
imp 1771 1775
imp 1776 89
imp 345 89
imp 1778 1408
imp 349 1779
imp 1779 349
imp 1781 89
imp 1780 1782
imp 1783 89
imp 1777 1784
all 1785
all 1786
all 1787
s 606
= 184 1789
imp 1790 89
all 1791
imp 1792 89
imp 1793 1014
all 1794
all 1795
s 650
* 1797 5
s 1798
= 752 1799
imp 1800 89
all 1801
imp 1802 89
* 1 1799
+ 1804 127
= 17 1805
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
imp 1803 1810
imp 1811 89
imp 1812 89
imp 1796 1813
imp 1814 89
imp 1815 89
imp 262 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
* 5 127
= 1 1825
imp 1824 1826
imp 1080 1827
all 1828
all 1829
all 1830
all 1831
= 1466 5
imp 1833 89
all 1834
imp 1835 89
imp 1836 1491
imp 875 1837
all 1838
all 1839
imp 1270 1840
all 1841
all 1842
= 649 127
imp 1844 89
all 1845
imp 1846 89
s 161
+ 1848 1
= 1849 163
imp 1850 89
all 1851
imp 1852 89
imp 123 1853
imp 328 1854
imp 1847 1855
all 1856
all 1857
all 1858
all 1859
= 143 51
imp 1861 89
all 1862
imp 1863 89
imp 1864 1360
= 64 127
imp 1866 89
imp 1211 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
= 247 142
imp 1873 89
all 1874
imp 1875 89
imp 1836 89
imp 1669 1877
imp 1876 1878
imp 1879 89
imp 1872 1880
imp 1881 89
imp 1882 89
imp 1524 1883
imp 1884 89
imp 1885 89
imp 1865 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
all 1894
all 1895
= 128 51
imp 1897 89
all 1898
imp 1899 89
imp 1900 1360
imp 1613 1360
= 64 142
imp 1903 89
imp 1044 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 1613 89
imp 1408 89
imp 1910 1911
imp 1771 1912
imp 1913 89
imp 1909 1914
imp 1915 89
imp 1916 89
imp 1902 1917
imp 1918 89
imp 1919 89
imp 1901 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
imp 1270 1925
imp 1270 89
imp 1927 206
imp 1928 89
imp 1926 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
all 1934
all 1935
= 1529 5
imp 1937 89
all 1938
imp 1939 89
imp 875 1940
all 1941
all 1942
imp 1263 1943
all 1944
imp 598 939
all 1946
all 1947
+ 650 1
* 386 5
s 1950
= 1949 1951
imp 1952 89
all 1953
imp 1954 89
* 1 1951
+ 1956 282
= 17 1957
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
imp 1955 1962
imp 1963 89
imp 1964 89
imp 1948 1965
imp 1966 89
imp 1967 89
imp 262 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
imp 332 1977
imp 1978 89
imp 1979 89
imp 1270 1980
imp 1981 89
imp 1982 89
imp 367 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
imp 219 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 875 1994
imp 328 1995
imp 1777 1996
all 1997
all 1998
all 1999
+ 282 1
= 2001 51
imp 2002 89
all 2003
imp 2004 89
imp 2005 1340
imp 1613 1340
v n10
* 5 2008
s 2009
+ 2010 1
= 2011 288
imp 2012 89
all 2013
imp 2014 89
+ 293 2009
= 142 2016
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
imp 2015 2021
imp 2022 89
imp 281 2023
imp 1167 2024
all 2025
all 2026
= 752 1172
imp 2028 89
all 2029
imp 2030 89
+ 1177 127
= 17 2032
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
imp 2031 2037
imp 2038 89
imp 2039 89
imp 2027 2040
imp 2041 89
imp 2042 89
imp 262 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
* 1 17
= 2052 142
imp 2053 89
imp 2051 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
= 247 282
imp 2060 89
all 2061
imp 2062 89
= 1433 17
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
imp 1910 2068
imp 2063 2069
imp 2070 89
imp 2059 2071
imp 2072 89
imp 2073 89
imp 2007 2074
imp 2075 89
imp 2076 89
imp 2006 2077
imp 2078 89
imp 1211 1866
imp 2079 2080
all 2081
all 2082
all 2083
all 2084
all 2085
imp 1864 1340
= 142 0
imp 2088 1340
imp 1170 2040
imp 2090 89
imp 2091 89
imp 262 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
= 64 282
imp 2101 89
imp 2100 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2088 89
imp 2108 1877
imp 1876 2109
imp 2110 89
imp 2107 2111
imp 2112 89
imp 2113 89
imp 2089 2114
imp 2115 89
imp 2116 89
imp 2087 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 1777 2122
imp 1777 89
imp 2124 1360
imp 2125 89
imp 2123 2126
imp 2127 89
imp 875 584
imp 2128 2129
all 2130
all 2131
all 2132
all 2133
imp 1340 206
+ 163 1
= 2136 142
imp 2137 89
imp 1528 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 580 2143
imp 2144 89
imp 2135 2145
imp 2146 89
imp 2147 119
imp 1540 2148
all 2149
all 2150
all 2151
all 2152
imp 875 332
all 2154
all 2155
imp 332 2156
all 2157
imp 2128 2154
all 2159
all 2160
all 2161
all 2162
= 1 142
imp 1263 2164
imp 455 2165
all 2166
imp 2167 89
imp 1876 2168
imp 2169 89
imp 2005 1613
= 282 0
imp 2172 1613
= 184 810
imp 2174 89
all 2175
imp 2176 89
imp 2177 2024
all 2178
all 2179
* 1789 5
s 2181
= 752 2182
imp 2183 89
all 2184
imp 2185 89
* 1 2182
+ 2187 127
= 17 2188
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
imp 2186 2193
imp 2194 89
imp 2195 89
imp 2180 2196
imp 2197 89
imp 2198 89
imp 262 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
= 64 599
imp 2208 89
imp 2207 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2172 89
= 1433 5
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
imp 2215 2220
imp 2063 2221
imp 2222 89
imp 2214 2223
imp 2224 89
imp 2225 89
imp 2173 2226
imp 2227 89
imp 2228 89
imp 2171 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2170 2234
imp 2170 89
imp 2236 1340
imp 2237 89
imp 2235 2238
imp 2239 89
= 1326 282
imp 2241 89
imp 510 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 328 2247
imp 2248 89
imp 1546 2249
imp 2250 89
imp 2251 581
imp 1080 2252
imp 2240 2253
all 2254
all 2255
all 2256
all 2257
all 2258
= 5 51
imp 2260 89
imp 2251 967
imp 1080 2262
imp 2240 2263
all 2264
all 2265
all 2266
+ 876 1
= 2268 1951
imp 2269 89
all 2270
imp 2271 89
+ 1956 599
= 17 2273
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
imp 2272 2278
imp 2279 89
imp 2280 89
imp 1948 2281
imp 2282 89
imp 2283 89
imp 262 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
imp 332 2293
imp 2294 89
imp 2295 89
imp 1270 2296
imp 2297 89
imp 2298 89
imp 451 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
imp 367 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 2267 2310
imp 1281 2311
imp 2261 2312
all 2313
all 2314
imp 1308 89
imp 1281 2316
all 2317
imp 1281 89
imp 1275 89
imp 2320 89
imp 1263 2321
imp 2322 89
imp 2323 89
imp 371 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2319 2329
imp 1274 2330
all 2331
imp 1360 89
imp 207 2333
imp 1215 2334
all 2335
all 2336
imp 466 89
imp 1274 2338
imp 2339 89
imp 2340 89
imp 371 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2319 2346
imp 1274 2347
all 2348
* 0 0
+ 2350 1
= 2351 0
imp 2352 89
all 2353
imp 2354 89
* 51 51
= 319 2356
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
imp 2355 2361
imp 2362 89
imp 201 89
imp 2364 219
all 2365
all 2366
s 427
+ 2368 1
* 6 6
= 2369 2370
imp 2371 89
all 2372
imp 2373 89
all 2374
+ 427 1
= 2376 427
imp 2377 89
all 2378
imp 2379 89
imp 2374 89
imp 2380 2381
imp 2382 89
all 2383
= 2376 17
imp 2385 89
all 2386
imp 2387 89
= 184 2370
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
imp 2388 2393
imp 2394 89
= 2376 386
imp 2396 89
all 2397
imp 2398 89
s 386
+ 2400 1
= 2401 2370
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
imp 2399 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 2395 2411
all 2412
all 2413
imp 2395 89
all 2415
imp 2416 89
all 2417
imp 202 2319
imp 2261 2419
imp 1215 2420
all 2421
all 2422
imp 201 2319
imp 1262 2424
imp 1215 2425
all 2426
all 2427
= 7 427
imp 2429 89
all 2430
imp 2431 89
imp 1274 2432
all 2433
imp 2395 466
imp 1262 2435
all 2436
all 2437
all 2435
imp 1274 2439
all 2440
* 17 17
+ 2442 1
= 2443 127
imp 2444 89
all 2445
imp 2446 89
= 2376 127
imp 2448 89
all 2449
imp 2450 89
= 752 2370
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
imp 2451 2456
imp 2457 89
imp 2458 123
imp 2447 2459
all 2460
all 2461
all 2462
all 2459
imp 371 89
imp 2464 2465
imp 1274 2466
all 2467
imp 2468 89
imp 1274 2469
imp 2470 89
imp 1281 2471
imp 2471 1281
imp 2473 89
imp 2472 2474
imp 2475 89
all 2476
imp 503 89
imp 219 2478
imp 1274 2479
all 2480
imp 2481 1270
imp 2392 2482
imp 1262 2483
all 2484
all 2485
= 247 246
imp 2487 89
all 2488
imp 2489 89
= 59 246
imp 2491 89
all 2492
imp 2493 89
= 1 246
imp 1263 2495
imp 2494 2496
all 2497
imp 2498 89
imp 2490 2499
imp 2500 89
imp 1281 2465
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 1263 2506
all 2507
imp 1888 1879
all 2509
all 2510
all 2511
all 2512
imp 2251 1877
imp 1080 2514
imp 2240 2515
all 2516
all 2517
all 2518
imp 2333 2519
imp 1281 2520
all 2521
all 2522
s 246
= 247 2524
imp 2525 89
all 2526
imp 2527 89
= 59 2524
imp 2529 89
all 2530
imp 2531 89
= 1 2524
imp 1263 2533
imp 2532 2534
all 2535
imp 2536 89
imp 2528 2537
imp 2538 89
imp 2251 455
imp 1080 2540
imp 2240 2541
all 2542
all 2543
all 2544
all 2545
all 2546
imp 1281 2478
imp 2548 89
imp 2549 1275
all 2550
imp 2551 89
imp 2503 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2557 1994
imp 1994 2557
hyp
imp 584 89
imp 1281 2561
imp 2562 89
imp 2563 1275
all 2564
imp 2565 89
imp 2549 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 455 89
imp 1281 2572
imp 2573 89
imp 2574 1275
all 2575
imp 2576 89
imp 2563 2577
imp 2578 89
imp 2579 89
all 2580
imp 2581 89
= 70 127
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
imp 1270 2587
imp 2588 89
imp 2563 1264
all 2590
imp 2591 89
imp 2589 2592
imp 2593 89
spec 2580 5 2560
mp 1270 2560 2560
imp 1227 939
all 2597
all 2598
= 649 1232
imp 2600 89
all 2601
imp 2602 89
+ 1237 142
= 17 2604
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
imp 2603 2609
imp 2610 89
imp 2611 89
imp 2599 2612
imp 2613 89
imp 2614 89
imp 262 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 1227 860
all 2624
all 2625
= 1949 1232
imp 2627 89
all 2628
imp 2629 89
+ 1237 282
= 17 2631
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
imp 2630 2636
imp 2637 89
imp 2638 89
imp 2626 2639
imp 2640 89
imp 2641 89
imp 262 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 875 1408
imp 2650 2651
imp 328 2652
imp 1227 1014
all 2654
all 2655
imp 2656 2612
imp 2657 89
imp 2658 89
imp 262 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 1044 1215
imp 2667 2668
imp 580 2669
all 2670
imp 1227 1102
all 2672
all 2673
imp 2674 2612
imp 2675 89
imp 2676 89
imp 262 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2685 1216
imp 580 2686
all 2687
all 2688
imp 2027 1186
imp 2690 89
imp 2691 89
imp 262 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 998 2024
all 2701
all 2702
imp 2703 1033
imp 2704 89
imp 2705 89
imp 262 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2714 1215
imp 2700 2715
imp 147 2716
all 2717
all 2718
all 2719
spec 1222 5 2560
spec 2720 51 2721
spec 2689 1 2722
spec 2671 5 2723
spec 2653 17 2724
mp 332 2725 2560
spec 1257 5 2560
mp 2623 2726 2727
mp 1976 2728 2560
mp 2586 2596 2729
intro 2730
mp 2589 2560 2731
imp 503 1264
imp 1264 503
imp 2734 89
imp 2733 2735
spec 1289 1 2560
spec 1288 17 2737
mp 1281 2738 2560
mp 1777 2739 2560
mp 2733 2560 2560
intro 2741
intro 2742
mp 2736 2740 2743
intro 2744
dne 2745
= 2268 753
imp 2747 89
all 2748
imp 2749 89
+ 758 599
= 17 2751
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
imp 2750 2756
imp 2757 89
imp 2758 89
imp 863 2759
imp 2760 89
imp 2761 89
imp 262 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
= 70 142
imp 2771 89
all 2772
imp 2773 89
imp 1215 2774
imp 1044 2775
imp 1408 1678
imp 1116 2777
all 2778
spec 1842 1 2560
spec 1841 17 2780
mp 1281 2781 2560
spec 2779 5 2782
spec 2776 127 2783
mp 2770 2784 2560
mp 584 2785 2560
mp 503 2746 2786
intro 2787
mp 584 2560 2560
intro 2789
intro 2790
mp 2562 2560 2791
intro 2792
dne 2793
mp 584 2788 2794
intro 2795
mp 1281 2560 2560
intro 2797
intro 2798
mp 2562 2560 2799
intro 2800
dne 2801
mp 1281 2796 2802
intro 2803
mp 2563 2804 2560
intro 2805
gen 2806
mp 2591 2732 2807
intro 2808
mp 2594 2595 2809
intro 2810
intro 2811
mp 1976 2560 2560
intro 2813
intro 2814
mp 1978 2560 2815
intro 2816
dne 2817
mp 1976 2812 2818
intro 2819
mp 332 2560 2560
intro 2821
intro 2822
mp 1978 2560 2823
intro 2824
dne 2825
mp 332 2820 2826
intro 2827
mp 1979 2560 2560
intro 2829
intro 2830
mp 1981 2560 2831
intro 2832
dne 2833
mp 1979 2828 2834
intro 2835
intro 2596
intro 2837
mp 1981 2560 2838
intro 2839
dne 2840
mp 1270 2836 2841
intro 2842
mp 1982 2560 2560
intro 2844
intro 2845
mp 1984 2560 2846
intro 2847
dne 2848
mp 1982 2843 2849
intro 2850
mp 367 2560 2560
intro 2852
intro 2853
mp 1984 2560 2854
intro 2855
dne 2856
mp 367 2851 2857
intro 2858
mp 1985 2859 2560
mp 2582 2560 2860
intro 2861
gen 2862
mp 1987 2560 2863
intro 2864
dne 2865
intro 2866
mp 1988 2560 2560
intro 2868
intro 2869
mp 1990 2560 2870
intro 2871
dne 2872
mp 1988 2867 2873
intro 2874
mp 219 2560 2560
intro 2876
intro 2877
mp 1990 2560 2878
intro 2879
dne 2880
mp 219 2875 2881
intro 2882
mp 1991 2883 2560
mp 2571 2560 2884
intro 2885
gen 2886
mp 1993 2560 2887
intro 2888
dne 2889
intro 2890
mp 2559 2560 2891
= 17 51
imp 2893 89
= 599 0
imp 2895 1613
= 64 606
imp 2897 89
imp 2207 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2895 89
imp 2904 2220
imp 2063 2905
imp 2906 89
imp 2903 2907
imp 2908 89
imp 2909 89
imp 2896 2910
imp 2911 89
imp 2912 89
imp 2171 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2170 2918
imp 2919 2238
imp 2920 89
= 1326 599
imp 2922 89
imp 510 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 328 2928
imp 2929 89
imp 1546 2930
imp 2931 89
imp 2932 967
imp 1080 2933
imp 2921 2934
all 2935
all 2936
all 2937
= 8 282
imp 2939 89
all 2940
imp 2941 89
+ 1789 1
= 2943 1951
imp 2944 89
all 2945
imp 2946 89
+ 1956 606
= 17 2948
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
imp 2947 2953
imp 2954 89
imp 2955 89
imp 1948 2956
imp 2957 89
imp 2958 89
imp 262 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
imp 332 2968
imp 2969 89
imp 2970 89
imp 1270 2971
imp 2972 89
imp 2973 89
imp 2942 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
imp 451 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2938 2985
imp 1281 2986
imp 2894 2987
spec 2314 5 2560
spec 2988 1 2989
spec 2317 1 2560
mp 1281 2991 2560
subst 1215 5 51 2560 2560
mp 1308 2992 2993
intro 2994
mp 2261 2990 2995
mp 1281 2996 2560
spec 2507 1 2560
mp 1263 2998 2560
= 1529 599
imp 3000 89
imp 1528 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 580 3006
imp 3007 89
imp 1524 3008
imp 3009 89
= 1949 1172
imp 3011 89
all 3012
imp 3013 89
+ 1177 282
= 17 3015
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
imp 3014 3020
imp 3021 89
imp 3022 89
imp 1170 3023
imp 3024 89
imp 3025 89
imp 262 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
= 1 282
imp 1263 3035
imp 1686 3036
all 3037
imp 3038 89
imp 2063 3039
imp 3040 89
+ 599 1
= 3042 51
imp 3043 89
all 3044
imp 3045 89
imp 3046 2088
imp 2895 2088
= 184 2008
imp 3049 89
all 3050
imp 3051 89
v n11
* 5 3053
s 3054
+ 3055 1
= 3056 288
imp 3057 89
all 3058
imp 3059 89
+ 293 3054
= 142 3061
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
imp 3060 3066
imp 3067 89
imp 281 3068
imp 3052 3069
all 3070
all 3071
s 777
* 3073 5
s 3074
= 752 3075
imp 3076 89
all 3077
imp 3078 89
* 1 3075
+ 3080 127
= 17 3081
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
imp 3079 3086
imp 3087 89
imp 3088 89
imp 3072 3089
imp 3090 89
imp 3091 89
imp 262 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3100 2898
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
= 247 599
imp 3106 89
all 3107
imp 3108 89
* 599 1
= 3110 5
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
imp 2904 3115
imp 3109 3116
imp 3117 89
imp 3105 3118
imp 3119 89
imp 3120 89
imp 3048 3121
imp 3122 89
imp 3123 89
imp 3047 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3041 3129
imp 3041 89
imp 3131 1613
imp 3132 89
imp 3130 3133
imp 3134 89
= 59 606
imp 3136 89
all 3137
imp 3138 89
= 1 599
imp 1263 3140
imp 3139 3141
all 3142
imp 3143 89
imp 3109 3144
imp 3145 89
+ 606 1
= 3147 51
imp 3148 89
all 3149
imp 3150 89
imp 3151 2172
= 606 0
imp 3153 2172
= 184 3053
imp 3155 89
all 3156
imp 3157 89
v n12
* 5 3159
s 3160
+ 3161 1
= 3162 288
imp 3163 89
all 3164
imp 3165 89
+ 293 3160
= 142 3167
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
imp 3166 3172
imp 3173 89
imp 281 3174
imp 3158 3175
all 3176
all 3177
s 810
* 3179 5
s 3180
= 752 3181
imp 3182 89
all 3183
imp 3184 89
* 1 3181
+ 3186 127
= 17 3187
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
imp 3185 3192
imp 3193 89
imp 3194 89
imp 3178 3195
imp 3196 89
imp 3197 89
imp 262 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
= 64 777
imp 3207 89
imp 3206 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
= 247 606
imp 3214 89
all 3215
imp 3216 89
imp 3153 89
* 606 1
= 3219 5
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
imp 3218 3224
imp 3217 3225
imp 3226 89
imp 3213 3227
imp 3228 89
imp 3229 89
imp 3154 3230
imp 3231 89
imp 3232 89
imp 3152 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
imp 3146 3238
imp 3146 89
imp 3240 2088
imp 3241 89
imp 3239 3242
imp 3243 89
= 2268 2182
imp 3245 89
all 3246
imp 3247 89
+ 2187 599
= 17 3249
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
imp 3248 3254
imp 3255 89
imp 3256 89
imp 2180 3257
imp 3258 89
imp 3259 89
imp 262 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 1613 206
= 1570 606
imp 3270 89
imp 1569 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
imp 447 3276
imp 3277 89
imp 3269 3278
imp 3279 89
imp 3280 3115
imp 3268 3281
imp 3244 3282
= 59 777
imp 3284 89
all 3285
imp 3286 89
= 1 606
imp 1263 3288
imp 3287 3289
all 3290
imp 3291 89
imp 3217 3292
imp 3293 89
+ 777 1
= 3295 51
imp 3296 89
all 3297
imp 3298 89
imp 3299 2895
= 777 0
imp 3301 2895
= 184 3159
imp 3303 89
all 3304
imp 3305 89
v n13
* 5 3307
s 3308
+ 3309 1
= 3310 288
imp 3311 89
all 3312
imp 3313 89
+ 293 3308
= 142 3315
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
imp 3314 3320
imp 3321 89
imp 281 3322
imp 3306 3323
all 3324
all 3325
s 2008
* 3327 5
s 3328
= 752 3329
imp 3330 89
all 3331
imp 3332 89
* 1 3329
+ 3334 127
= 17 3335
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 3333 3340
imp 3341 89
imp 3342 89
imp 3326 3343
imp 3344 89
imp 3345 89
imp 262 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
= 64 810
imp 3355 89
imp 3354 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
= 247 777
imp 3362 89
all 3363
imp 3364 89
imp 3301 89
* 777 1
= 3367 5
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
imp 3366 3372
imp 3365 3373
imp 3374 89
imp 3361 3375
imp 3376 89
imp 3377 89
imp 3302 3378
imp 3379 89
imp 3380 89
imp 3300 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 3294 3386
imp 3294 89
imp 3388 2172
imp 3389 89
imp 3387 3390
imp 3391 89
= 649 3075
imp 3393 89
all 3394
imp 3395 89
+ 3080 142
= 17 3397
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
imp 3396 3402
imp 3403 89
imp 3404 89
imp 3072 3405
imp 3406 89
imp 3407 89
imp 262 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
= 1326 777
imp 3417 89
imp 510 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 328 3423
imp 3424 89
imp 1546 3425
imp 3426 89
imp 3427 3224
imp 3416 3428
imp 3392 3429
all 3430
= 59 810
imp 3432 89
all 3433
imp 3434 89
= 1 777
imp 1263 3436
imp 3435 3437
all 3438
imp 3439 89
imp 3365 3440
imp 3441 89
+ 810 1
= 3443 51
imp 3444 89
all 3445
imp 3446 89
imp 3447 1613
= 810 0
imp 3449 1613
v n14
* 5 3451
s 3452
+ 3453 1
= 3454 288
imp 3455 89
all 3456
imp 3457 89
+ 293 3452
= 142 3459
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
imp 3458 3464
imp 3465 89
imp 281 3466
imp 2177 3467
all 3468
all 3469
imp 3470 2196
imp 3471 89
imp 3472 89
imp 262 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
= 64 2008
imp 3482 89
imp 3481 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
= 247 810
imp 3489 89
all 3490
imp 3491 89
imp 3449 89
* 810 1
= 3494 5
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
imp 3493 3499
imp 3492 3500
imp 3501 89
imp 3488 3502
imp 3503 89
imp 3504 89
imp 3450 3505
imp 3506 89
imp 3507 89
imp 3448 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3442 3513
imp 3442 89
imp 3515 1340
imp 3516 89
imp 3514 3517
imp 3518 89
imp 998 3175
all 3520
all 3521
imp 3522 1069
imp 3523 89
imp 3524 89
imp 262 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
= 1326 810
imp 3534 89
imp 510 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 328 3540
imp 3541 89
imp 1546 3542
imp 3543 89
imp 3544 3372
imp 3533 3545
imp 3519 3546
all 3547
all 3548
= 2008 0
imp 3550 1613
= 64 3053
imp 3552 89
imp 2207 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3550 89
imp 3559 2220
imp 2063 3560
imp 3561 89
imp 3558 3562
imp 3563 89
imp 3564 89
imp 3551 3565
imp 3566 89
imp 3567 89
imp 2171 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 2170 3573
imp 3574 2238
imp 3575 89
= 1326 2008
imp 3577 89
imp 510 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 328 3583
imp 3584 89
imp 1546 3585
imp 3586 89
imp 3587 1877
imp 1080 3588
imp 3576 3589
all 3590
all 3591
all 3592
imp 2904 3593
imp 1281 3594
spec 2522 282 2560
spec 3595 142 3596
mp 3041 3597 2560
= 246 2524
+ 2524 1
= 3600 2524
imp 3601 89
all 3602
imp 3603 89
= 3600 5
imp 3605 89
all 3606
imp 3607 89
= 246 1
imp 3609 89
imp 3608 3610
spec 204 246 2560
spec 3611 2524 3612
spec 107 2524 2560
mp 3604 3613 3614
* 2524 1
= 3616 599
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
imp 2539 3621
imp 3622 89
imp 3139 89
imp 1281 3624
imp 3625 89
imp 3626 3035
spec 3627 2524 2560
mp 2539 2560 2560
= 3616 5
imp 3630 89
all 3631
imp 3632 89
refl 282
law 3634
subst 3140 282 0 2560 3635
spec 102 2524 2560
subst 3633 0 282 3636 3637
mp 3620 3629 3638
intro 3639
mp 3623 3628 3640
refl 2524
law 3642
subst 2533 2524 142 3641 3643
* 246 1
= 3645 599
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
imp 2501 3650
imp 3651 89
spec 3627 246 2560
mp 2501 2560 2560
= 3645 5
imp 3655 89
all 3656
imp 3657 89
spec 102 246 2560
subst 3658 0 282 3636 3659
mp 3649 3654 3660
intro 3661
mp 3652 3653 3662
subst 3609 142 2524 3644 3663
mp 3599 3615 3664
intro 3665
mp 2215 3598 3666
spec 3549 127 3667
spec 3431 17 3668
spec 3283 5 3669
mp 3135 3670 2560
mp 3034 3671 2560
mp 3010 3672 2560
imp 1686 89
imp 1281 3674
imp 3675 89
spec 3627 1 2560
= 70 599
imp 3678 89
all 3679
imp 3680 89
imp 1408 1215
imp 2586 3682
spec 1658 1 2560
spec 1657 5 3684
spec 3683 282 3685
mp 371 3686 2560
imp 3280 3139
imp 3268 3688
imp 3244 3689
imp 3427 3287
imp 3416 3691
imp 3392 3692
all 3693
imp 3544 3435
imp 3533 3695
imp 3519 3696
all 3697
all 3698
= 59 2008
imp 3700 89
all 3701
imp 3702 89
imp 3587 3703
imp 1080 3704
imp 3576 3705
all 3706
all 3707
all 3708
spec 2546 282 2560
spec 3709 142 3710
spec 3699 127 3711
spec 3694 17 3712
spec 3690 5 3713
mp 3135 3714 2560
mp 3034 3715 2560
mp 3010 3716 2560
mp 3681 3687 3717
mp 1686 2797 3718
intro 3719
mp 3676 3677 3720
subst 503 1 142 3721 2560
mp 2067 3673 3722
intro 3723
mp 371 2560 2560
intro 3725
intro 3726
mp 2502 2560 3727
intro 3728
dne 3729
mp 371 3724 3730
intro 3731
mp 2502 2560 2799
intro 3733
dne 3734
mp 1281 3732 3735
intro 3736
mp 2503 3737 2560
mp 89 2560 3738
intro 3739
gen 3740
mp 2505 2999 3741
intro 3742
dne 3743
intro 3744
dne 3745
intro 3746
intro 3747
intro 3748
gen 3749
gen 3750
gen 3751
mp 2267 2997 3752
intro 3753
mp 371 3754 3730
intro 3755
mp 1281 3756 3735
intro 3757
mp 2503 3758 2560
intro 3759
mp 2551 2560 2560
intro 3761
intro 3762
mp 2553 2560 3763
intro 3764
dne 3765
mp 2551 3760 3766
intro 3767
mp 2503 2560 2560
intro 3769
intro 3770
mp 2553 2560 3771
intro 3772
dne 3773
mp 2503 3768 3774
intro 3775
mp 2554 3776 2560
mp 2310 2560 3777
intro 3778
gen 3779
mp 2556 2560 3780
intro 3781
dne 3782
intro 3783
mp 2558 2892 3784
intro 3785
gen 3786
intro 3787
spec 453 5 2560
* 5 17
= 3790 1
= 2136 599
imp 3792 89
imp 1528 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 580 3798
imp 3799 89
imp 2135 3800
imp 3801 89
= 70 282
imp 3802 3803
imp 3034 3804
imp 3135 3805
= 649 2182
imp 3807 89
all 3808
imp 3809 89
+ 2187 142
= 17 3811
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
imp 3810 3816
imp 3817 89
imp 3818 89
imp 2180 3819
imp 3820 89
imp 3821 89
imp 262 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
= 1326 606
imp 3831 89
imp 510 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 328 3837
imp 3838 89
imp 1546 3839
imp 3840 89
imp 3841 1683
imp 3830 3842
imp 3244 3843
all 3844
imp 3299 1613
imp 3301 1613
imp 2177 3323
all 3848
all 3849
imp 3850 2196
imp 3851 89
imp 3852 89
imp 262 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 3356
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 3866 3375
imp 3867 89
imp 3868 89
imp 3847 3869
imp 3870 89
imp 3871 89
imp 3846 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3294 3877
imp 3388 1340
imp 3879 89
imp 3878 3880
imp 3881 89
imp 998 3069
all 3883
all 3884
imp 3885 1069
imp 3886 89
imp 3887 89
imp 262 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3427 3136
imp 3896 3897
imp 3882 3898
all 3899
all 3900
imp 2207 3483
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3493 2220
imp 2063 3907
imp 3908 89
imp 3906 3909
imp 3910 89
imp 3911 89
imp 3450 3912
imp 3913 89
imp 3914 89
imp 2171 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 2170 3920
imp 3921 2238
imp 3922 89
imp 3544 3284
imp 1080 3924
imp 3923 3925
all 3926
all 3927
all 3928
spec 2258 142 2560
spec 3929 127 3930
spec 3901 17 3931
spec 3845 5 3932
spec 3806 1 3933
mp 2240 3934 2560
mp 1080 3935 2560
mp 2251 3936 2560
= 1 69
= 70 2052
spec 66 5 2560
spec 3939 1 3940
refl 59
law 3942
subst 3938 59 64 3941 3943
subst 3791 59 142 3937 3944
mp 1903 3789 3945
intro 3946
intro 3947
intro 3948
intro 3949
gen 3950
gen 3951
gen 3952
gen 3953
gen 3954
mp 2547 3788 3955
intro 3956
= 8 51
imp 3958 89
all 3959
imp 3960 89
imp 2532 89
imp 3961 3962
imp 1274 3963
all 3964
s 2524
+ 3966 1
* 246 246
= 3967 3968
imp 3969 89
all 3970
imp 3971 89
= 3967 2370
imp 3973 89
all 3974
imp 3975 89
imp 219 3962
imp 1274 3977
all 3978
imp 3979 2539
imp 3976 3980
imp 2528 3981
spec 2485 2524 2560
spec 3982 51 3983
+ 246 51
= 3985 2524
spec 2526 51 2560
= 3985 1
+ 51 51
+ 51 3989
= 2524 1
+ 3989 51
+ 3989 1
+ 51 319
= 3993 3994
+ 51 5
+ 3996 1
+ 51 8
= 3997 3998
all 3999
spec 23 51 2560
spec 4000 51 4001
spec 3995 51 4002
s 3989
= 1 3992
= 3992 1
+ 3989 0
s 4007
= 4008 208
add0 3989
law 4010
refl 4008
law 4012
subst 4009 4007 3989 4011 4013
addS 3989 0
law 4015
subst 4006 4008 4004 4014 4016
refl 3992
law 4018
subst 4005 3992 4004 4017 4019
= 2524 208
= 1 3989
= 3989 1
+ 51 0
s 4024
= 4025 208
add0 51
law 4027
refl 4025
law 4029
subst 4026 4024 51 4028 4030
addS 51 0
law 4032
subst 4023 4025 246 4031 4033
refl 3989
law 4035
subst 4022 3989 246 4034 4036
subst 4021 246 3989 4037 3643
subst 3991 4004 3992 4020 4038
subst 3991 3992 3990 4003 4039
subst 2533 2524 3990 4040 3643
+ 1 51
= 3985 4042
refl 3985
law 4044
subst 4043 246 3989 4037 4045
subst 3988 3992 3990 4003 4046
subst 3988 3990 2524 4041 4047
mp 3986 3987 4048
intro 4049
mp 2528 3984 4050
+ 3966 0
= 4052 3968
spec 3970 0 2560
= 4052 1
+ 51 3990
= 1 3968
= 3968 1
* 3989 3989
= 4059 1
+ 3989 3989
spec 3995 3989 4002
* 51 3989
+ 4063 4063
= 4064 1
+ 3989 4063
= 4066 3993
= 4063 1
+ 2356 2356
= 4069 1
+ 51 2356
= 4071 319
spec 56 51 2560
refl 4071
law 4074
subst 4072 2356 51 4073 4075
+ 1 2356
= 4069 4077
refl 4069
law 4079
subst 4078 2356 51 4073 4080
subst 4070 4071 3989 4076 4081
* 51 319
+ 2356 55
= 4083 4084
* 51 8
+ 248 55
= 4086 4087
all 4088
spec 74 51 2560
spec 4089 51 4090
spec 4085 51 4091
subst 4068 4069 3989 4082 4092
refl 4066
law 4094
subst 4067 4063 3989 4093 4095
+ 1 4063
= 4064 4097
refl 4064
law 4099
subst 4098 4063 3989 4093 4100
subst 4065 4066 4061 4096 4101
* 3989 1
+ 55 55
= 4103 4104
* 3996 1
+ 55 59
= 4106 4107
all 4108
spec 80 51 2560
spec 4109 51 4110
spec 4105 3989 4111
subst 4060 4064 4061 4102 4112
subst 4060 4061 4056 4062 4113
* 3989 246
= 4115 4103
refl 4115
law 4117
subst 4116 246 3989 4037 4118
* 1 246
= 3968 4120
refl 3968
law 4122
subst 4121 246 3989 4037 4123
subst 4058 4115 4059 4119 4124
subst 4058 4059 4056 4114 4125
subst 4057 3968 4056 4126 4123
+ 4056 0
add0 4056
law 4129
+ 1 0
= 4052 4131
= 3966 1
+ 3990 51
= 4134 1
+ 51 3992
= 4136 319
refl 4136
law 4138
subst 4137 3992 3990 4003 4139
+ 3990 1
+ 51 3993
= 4141 4142
spec 4000 3989 4001
spec 4143 51 4144
subst 4135 4136 4056 4140 4145
s 3990
= 1 4134
+ 3990 0
s 4149
= 4150 208
add0 3990
law 4152
refl 4150
law 4154
subst 4151 4149 3990 4153 4155
addS 3990 0
law 4157
subst 4135 4150 4147 4156 4158
refl 4134
law 4160
subst 4148 4134 4147 4159 4161
= 3966 208
refl 3966
law 4164
subst 4163 2524 3990 4040 4165
subst 4133 4147 4134 4162 4166
subst 4133 4134 4056 4146 4167
refl 4052
law 4169
subst 4132 3966 4056 4168 4170
subst 4055 4128 4056 4130 4171
subst 4055 4056 3968 4127 4172
mp 4053 4054 4173
intro 4174
mp 3972 4051 4175
= 247 51
imp 4177 89
all 4178
imp 4179 89
spec 196 51 2560
imp 123 1274
imp 1262 4182
all 4183
spec 140 246 2560
spec 4184 1 4185
spec 4183 51 4186
mp 1274 4187 2560
mp 3961 4188 2560
mp 4180 4181 4189
intro 4190
intro 4191
intro 4192
gen 4193
mp 3965 4176 4194
mp 2539 3957 4195
intro 4196
mp 2235 2560 2560
intro 4198
intro 4199
mp 2239 2560 4200
intro 4201
dne 4202
mp 2170 4203 2560
imp 3126 3117
imp 3151 1360
imp 3153 1360
imp 3522 1033
imp 4208 89
imp 4209 89
imp 262 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4218 3208
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 4223 3227
imp 4224 89
imp 4225 89
imp 4207 4226
imp 4227 89
imp 4228 89
imp 4206 4229
imp 4230 89
imp 4231 3226
all 4232
imp 3299 1360
imp 998 3323
all 4235
all 4236
imp 4237 1033
imp 4238 89
imp 4239 89
imp 262 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4248 1867
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 1669 3372
imp 3365 4254
imp 4255 89
imp 4253 4256
imp 4257 89
imp 4258 89
imp 1524 4259
imp 4260 89
imp 4261 89
imp 4234 4262
imp 4263 89
imp 4264 4255
all 4265
all 4266
spec 2512 142 2560
spec 4267 282 4268
spec 4233 127 4269
spec 4205 1 4270
mp 2231 4271 2560
mp 2063 2560 2560
intro 4273
intro 4274
mp 3040 2560 4275
intro 4276
dne 4277
mp 2063 4272 4278
mp 2215 4279 2560
= 127 208
imp 4281 89
all 4282
spec 213 17 2560
= 0 17
= 0 1
imp 4286 89
imp 332 4287
spec 204 0 2560
spec 4288 17 4289
imp 2207 332
imp 3244 4291
imp 3299 1340
imp 3301 1340
imp 1167 3323
all 4295
all 4296
imp 4297 2040
imp 4298 89
imp 4299 89
imp 262 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 3356
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4313 3375
imp 4314 89
imp 4315 89
imp 4294 4316
imp 4317 89
imp 4318 89
imp 4293 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 3294 4324
imp 3388 1360
imp 4326 89
imp 4325 4327
imp 4328 89
imp 770 3069
all 4330
all 4331
imp 4332 864
imp 4333 89
imp 4334 89
imp 262 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 4343 332
imp 4329 4344
all 4345
imp 3449 1340
imp 2100 3483
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
imp 3493 1877
imp 1876 4353
imp 4354 89
imp 4352 4355
imp 4356 89
imp 4357 89
imp 4347 4358
imp 4359 89
imp 4360 89
imp 2087 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 1777 4366
imp 4367 2126
imp 4368 89
imp 4369 2154
all 4370
all 4371
spec 2162 282 2560
spec 4372 142 4373
spec 4346 127 4374
spec 4292 17 4375
mp 3135 4376 2560
mp 3034 4377 2560
mp 580 4290 4378
refl 17
law 4380
subst 1341 17 0 2560 4381
mp 4285 4379 4382
intro 4383
mp 1669 4284 4384
* 127 208
= 4386 235
= 127 17
imp 4387 4388
* 142 208
= 4390 236
= 142 5
imp 4391 4392
all 4393
spec 244 17 2560
spec 4394 5 4395
spec 4389 1 4396
= 341 70
* 127 142
= 4399 1
= 1560 1
= 606 1
* 1 142
= 1466 4403
spec 66 127 2560
spec 4404 5 4405
= 1 161
= 2052 606
imp 4408 89
imp 3100 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
= 3110 17
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
imp 2904 4419
imp 3109 4420
imp 4421 89
imp 4414 4422
imp 4423 89
imp 4424 89
imp 3048 4425
imp 4426 89
imp 4427 89
imp 3047 4428
imp 4429 89
= 1045 777
imp 4431 89
imp 3206 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
= 3219 127
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
imp 3218 4442
imp 3217 4443
imp 4444 89
imp 4437 4445
imp 4446 89
imp 4447 89
imp 3154 4448
imp 4449 89
imp 4450 89
imp 3152 4451
imp 4452 89
imp 3100 4408
imp 4453 4454
= 2052 810
imp 4456 89
imp 3354 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
= 3367 17
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
imp 3366 4467
imp 3365 4468
imp 4469 89
imp 4462 4470
imp 4471 89
imp 4472 89
imp 3302 4473
imp 4474 89
imp 4475 89
imp 3300 4476
imp 4477 89
imp 3206 3207
imp 4478 4479
all 4480
imp 3447 1340
imp 1167 3467
all 4483
all 4484
imp 4485 2040
imp 4486 89
imp 4487 89
imp 262 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
= 2052 2008
imp 4497 89
imp 4496 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
= 3494 17
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
imp 3493 4508
imp 3492 4509
imp 4510 89
imp 4503 4511
imp 4512 89
imp 4513 89
imp 4347 4514
imp 4515 89
imp 4516 89
imp 4482 4517
imp 4518 89
imp 4248 3355
imp 4519 4520
all 4521
all 4522
+ 2008 1
= 4524 51
imp 4525 89
all 4526
imp 4527 89
imp 4528 1340
v n15
* 5 4530
s 4531
+ 4532 1
= 4533 288
imp 4534 89
all 4535
imp 4536 89
+ 293 4531
= 142 4538
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
imp 4537 4543
imp 4544 89
imp 281 4545
imp 1167 4546
all 4547
all 4548
imp 4549 2040
imp 4550 89
imp 4551 89
imp 262 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
imp 4560 2054
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
= 247 2008
imp 4566 89
all 4567
imp 4568 89
* 2008 1
= 4570 17
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
imp 1910 4575
imp 4569 4576
imp 4577 89
imp 4565 4578
imp 4579 89
imp 4580 89
imp 2007 4581
imp 4582 89
imp 4583 89
imp 4529 4584
imp 4585 89
imp 998 3467
all 4587
all 4588
imp 4589 1033
imp 4590 89
imp 4591 89
imp 262 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 4600 1866
imp 4586 4601
all 4602
all 4603
all 4604
spec 2085 282 2560
spec 4605 599 4606
spec 4523 142 4607
spec 4481 5 4608
spec 4455 127 4609
mp 4430 4610 2560
mp 3268 4611 2560
refl 163
law 4613
subst 4407 163 599 4612 4614
subst 4402 163 1825 4406 4615
+ 1560 1
= 4617 606
imp 4618 89
imp 1569 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 447 4624
imp 4625 89
imp 2007 4626
imp 4627 89
= 2943 3075
imp 4629 89
all 4630
imp 4631 89
+ 3080 606
= 17 4633
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
imp 4632 4638
imp 4639 89
imp 4640 89
imp 3072 4641
imp 4642 89
imp 4643 89
imp 262 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
imp 2088 206
= 319 282
imp 4654 89
all 4655
imp 4656 89
= 7 599
imp 4658 89
all 4659
imp 4660 89
+ 1431 1
= 4662 777
imp 4663 89
imp 4661 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4657 4669
imp 4670 89
imp 4653 4671
imp 4672 89
= 1466 606
imp 4673 4674
imp 4652 4675
imp 3392 4676
imp 3447 3153
imp 3449 3153
= 184 3307
imp 4680 89
all 4681
imp 4682 89
imp 4683 3467
all 4684
all 4685
s 3053
* 4687 5
s 4688
= 752 4689
imp 4690 89
all 4691
imp 4692 89
* 1 4689
+ 4694 127
= 17 4695
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
imp 4693 4700
imp 4701 89
imp 4702 89
imp 4686 4703
imp 4704 89
imp 4705 89
imp 262 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 4714 3483
imp 4715 89
imp 4716 89
all 4717
imp 4718 89
imp 4719 3502
imp 4720 89
imp 4721 89
imp 4679 4722
imp 4723 89
imp 4724 89
imp 4678 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 3442 4730
imp 3515 2895
imp 4732 89
imp 4731 4733
imp 4734 89
= 649 3181
imp 4736 89
all 4737
imp 4738 89
+ 3186 142
= 17 4740
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
imp 4739 4745
imp 4746 89
imp 4747 89
imp 3178 4748
imp 4749 89
imp 4750 89
imp 262 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4759 3924
imp 4735 4760
all 4761
= 1 810
imp 1263 4763
imp 3703 4764
all 4765
imp 4766 89
imp 3492 4767
imp 4768 89
imp 4528 1613
imp 2177 4546
all 4771
all 4772
imp 4773 2196
imp 4774 89
imp 4775 89
imp 262 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 3553
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
= 4570 5
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
imp 3559 4794
imp 4569 4795
imp 4796 89
imp 4789 4797
imp 4798 89
imp 4799 89
imp 3551 4800
imp 4801 89
imp 4802 89
imp 4770 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4769 4808
imp 4769 89
imp 4810 1340
imp 4811 89
imp 4809 4812
imp 4813 89
imp 4237 1069
imp 4815 89
imp 4816 89
imp 262 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
imp 3587 3432
imp 4825 4826
imp 4814 4827
all 4828
all 4829
= 3053 0
imp 4831 1613
= 64 3159
imp 4833 89
imp 2207 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
imp 4831 89
imp 4840 2220
imp 2063 4841
imp 4842 89
imp 4839 4843
imp 4844 89
imp 4845 89
imp 4832 4846
imp 4847 89
imp 4848 89
imp 2171 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 2170 4854
imp 4855 2238
imp 4856 89
= 1326 3053
imp 4858 89
imp 510 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 328 4864
imp 4865 89
imp 1546 4866
imp 4867 89
imp 4868 3700
imp 1080 4869
imp 4857 4870
all 4871
all 4872
all 4873
spec 2258 599 2560
spec 4874 282 4875
spec 4830 142 4876
spec 4762 127 4877
spec 4677 17 4878
mp 3244 4879 2560
mp 3268 4880 2560
mp 4628 4881 2560
subst 4401 599 1825 4616 4882
= 1 1560
spec 4404 17 4405
refl 436
law 4886
subst 4884 436 1706 4885 4887
subst 4400 436 1825 4883 4888
subst 4398 127 208 2560 4889
mp 237 4397 4890
mp 37 2560 4891
intro 4892
gen 4893
mp 4283 4385 4894
intro 4895
dne 4896
subst 3114 5 1 4897 2560
mp 2219 4280 4898
intro 4899
mp 2068 2560 4900
intro 4901
gen 4902
mp 2233 4204 4903
intro 4904
dne 4905
intro 4906
intro 4907
intro 4908
gen 4909
gen 4910
gen 4911
intro 4912
intro 4913
gen 4914
gen 4915
mp 2523 4197 4916
intro 4917
mp 1876 2560 2560
mp 1669 4919 2560
intro 4920
mp 1879 2560 2560
intro 4922
intro 4923
mp 1881 2560 4924
intro 4925
dne 4926
mp 1879 4921 4927
intro 4928
mp 1872 2560 2560
intro 4930
intro 4931
mp 1881 2560 4932
intro 4933
dne 4934
mp 1872 4929 4935
intro 4936
mp 1882 2560 2560
intro 4938
intro 4939
mp 1884 2560 4940
intro 4941
dne 4942
mp 1882 4937 4943
intro 4944
mp 1524 2560 2560
intro 4946
intro 4947
mp 1884 2560 4948
intro 4949
dne 4950
mp 1524 4945 4951
intro 4952
mp 1885 2560 2560
intro 4954
intro 4955
mp 1887 2560 4956
intro 4957
dne 4958
mp 1885 4953 4959
intro 4960
mp 1865 2560 2560
intro 4962
intro 4963
mp 1887 2560 4964
intro 4965
dne 4966
mp 1865 4961 4967
intro 4968
mp 1888 4969 2560
intro 4970
intro 4971
intro 4972
gen 4973
gen 4974
gen 4975
gen 4976
mp 2513 4918 4977
intro 4978
imp 466 2507
all 4980
all 4981
= 7 6
imp 4983 89
all 4984
imp 4985 89
= 7 183
imp 4987 89
all 4988
imp 4989 89
imp 4990 2507
spec 4981 208 2560
spec 4991 1 4992
spec 107 208 2560
mp 4986 4993 4994
gen 4995
intro 4996
all 4991
imp 4981 4998
all 4999
= 7 0
imp 5001 89
all 5002
imp 5003 89
imp 5004 2507
all 5005
ind 4981
spec 196 1 2560
imp 112 201
imp 266 5009
= 752 17
imp 5011 89
all 5012
imp 5013 89
= 752 5
imp 5015 89
all 5016
imp 5017 89
imp 123 5018
imp 5014 5019
all 5020
spec 140 208 2560
spec 5021 0 5022
spec 5010 1 5023
mp 5004 5024 2560
spec 112 1 2560
mp 112 5025 5026
mp 195 5008 5027
intro 5028
dne 5029
intro 5030
gen 5031
mp 5006 5007 5032
spec 2348 1 2560
= 51 1
imp 5035 89
imp 5036 1274
imp 332 5037
spec 225 51 2560
spec 5038 1 5039
imp 4287 332
imp 112 5041
spec 225 0 2560
spec 5042 1 5043
mp 112 5044 5026
refl 0
law 5046
subst 206 0 1 2560 5047
mp 206 2560 5048
intro 5049
mp 4287 5045 5050
mp 332 5040 5051
refl 51
law 5053
subst 967 51 1 2560 5054
mp 967 2560 5055
intro 5056
mp 5036 5052 5057
mp 1274 5034 5058
mp 2319 5059 2560
imp 2549 89
all 5061
imp 5062 89
imp 510 2507
spec 5064 1 2560
mp 466 5065 2560
imp 1274 5036
spec 204 51 2560
spec 5067 1 5068
mp 1274 5069 2560
refl 1
law 5071
subst 1275 1 51 2560 5072
mp 5035 5070 5073
intro 5074
mp 1263 5066 5075
imp 2563 89
all 5077
imp 5078 89
spec 5077 1 2560
spec 3683 17 3685
mp 371 5081 2560
mp 2586 5082 2560
mp 503 2797 5083
intro 5084
mp 2549 5080 5085
intro 5086
intro 5087
mp 371 5088 3730
intro 5089
mp 1281 5090 3735
intro 5091
mp 2503 5092 2560
mp 5079 2560 5093
intro 5094
gen 5095
mp 2505 5076 5096
intro 5097
dne 5098
intro 5099
mp 466 2560 2560
intro 5101
intro 5102
mp 2339 2560 5103
intro 5104
dne 5105
mp 466 5100 5106
intro 5107
mp 1274 2560 2560
intro 5109
intro 5110
mp 2339 2560 5111
intro 5112
dne 5113
mp 1274 5108 5114
intro 5115
mp 2340 2560 2560
intro 5117
intro 5118
mp 2342 2560 5119
intro 5120
dne 5121
mp 2340 5116 5122
intro 5123
mp 2342 2560 3727
intro 5125
dne 5126
mp 371 5124 5127
intro 5128
mp 2343 5129 2560
mp 5063 2560 5130
intro 5131
gen 5132
mp 2345 5060 5133
intro 5134
dne 5135
mp 2506 2560 5136
intro 5137
imp 92 89
imp 1281 5139
imp 5140 89
spec 2504 1 2560
spec 92 1 2560
mp 92 2797 5143
intro 5144
mp 5141 5142 5145
intro 5146
mp 2506 2560 5147
intro 5148
mp 2319 5138 5149
intro 5150
dne 5151
mp 2506 2560 5152
intro 5153
imp 3658 89
imp 2501 5155
imp 5156 89
spec 2504 246 2560
subst 1275 1 0 2560 5072
subst 3658 0 1 5159 3659
mp 3658 3654 5160
intro 5161
mp 5157 5158 5162
intro 5163
mp 2506 2560 5164
intro 5165
mp 207 5154 5166
intro 5167
dne 5168
intro 5169
intro 5170
imp 1528 2507
spec 5172 1 2560
imp 136 201
imp 827 5174
spec 5021 5 5022
spec 5175 17 5176
mp 466 5177 2560
= 752 6
imp 5179 89
all 5180
imp 5181 89
imp 5182 136
spec 355 5 2560
spec 5183 17 5184
mp 673 5185 2560
mp 462 5178 5186
mp 510 5173 5187
intro 5188
gen 5189
mp 4981 5171 5190
intro 5191
gen 5192
intro 5193
gen 5194
mp 5000 5033 5195
mp 4982 4997 5196
mp 2508 4979 5197
intro 5198
imp 2494 89
imp 3961 5200
imp 1274 5201
all 5202
= 3600 3968
imp 5204 89
all 5205
imp 5206 89
= 3600 2370
imp 5208 89
all 5209
imp 5210 89
imp 219 5200
imp 1274 5212
all 5213
imp 5214 2501
imp 5211 5215
imp 2490 5216
spec 2485 246 2560
spec 5217 51 5218
+ 246 0
= 5220 246
spec 2488 0 2560
= 5220 1
refl 246
law 5224
subst 2495 246 3989 4037 5225
= 5220 4131
refl 5220
law 5228
subst 5227 246 3989 4037 5229
subst 5223 4007 3989 4011 5230
subst 5223 3989 246 5226 5231
mp 5221 5222 5232
intro 5233
mp 2490 5219 5234
+ 2524 51
= 5236 3968
spec 5205 51 2560
= 5236 1
= 5236 4042
refl 5236
law 5241
subst 5240 2524 3990 4040 5242
subst 5239 4134 4056 4146 5243
subst 5239 4056 3968 4127 5244
mp 5237 5238 5245
intro 5246
mp 5207 5235 5247
mp 5203 5248 4194
mp 2501 5199 5249
intro 5250
= 2376 142
imp 5252 89
all 5253
imp 5254 89
= 649 2370
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
imp 5255 5260
imp 5261 89
imp 5262 123
all 5263
imp 5264 2478
imp 1274 5265
all 5266
imp 5267 89
imp 1262 5268
imp 5269 89
imp 1270 5270
imp 5270 1270
imp 5272 89
imp 5271 5273
spec 2476 5 2560
mp 5272 2560 2560
intro 5276
intro 5277
mp 5274 5275 5278
intro 5279
dne 5280
mp 1262 2560 2560
imp 367 2561
imp 1274 5283
spec 5284 1 2560
mp 1274 5285 2560
imp 5018 89
imp 5287 367
spec 2366 5 2560
spec 5288 1 5289
imp 5262 89
all 5291
spec 2417 17 2560
= 649 142
imp 5294 89
all 5295
imp 5296 89
spec 196 127 2560
* 386 386
+ 5299 1
= 5300 142
imp 5301 89
all 5302
imp 5303 89
= 649 5299
imp 5305 89
all 5306
imp 5307 89
* 648 648
= 1949 5309
imp 5310 89
all 5311
imp 5312 89
+ 5309 1
= 5314 5
imp 5315 89
all 5316
imp 5317 89
= 1949 5
imp 5319 89
all 5320
imp 5321 89
imp 5318 5322
imp 5313 5323
= 2268 17
imp 5325 89
all 5326
imp 5327 89
= 2268 5
imp 5329 89
all 5330
imp 5331 89
imp 123 5332
imp 5328 5333
all 5334
* 183 183
spec 140 386 2560
spec 5335 5336 5337
spec 5324 127 5338
mp 5308 5339 2560
= 5300 427
imp 5341 89
all 5342
imp 5343 89
= 5314 2442
imp 5345 89
all 5346
imp 5347 89
= 2443 5
imp 5349 89
all 5350
imp 5351 89
imp 5352 5318
imp 5348 5353
* 650 650
+ 5355 1
= 5356 17
imp 5357 89
all 5358
imp 5359 89
= 5356 5
imp 5361 89
all 5362
imp 5363 89
imp 123 5364
imp 5360 5365
all 5366
* 1 1
spec 140 5336 2560
spec 5367 5368 5369
spec 5354 127 5370
= 649 17
imp 5372 89
all 5373
imp 5374 89
= 649 5
imp 5376 89
all 5377
imp 5378 89
= 5314 69
imp 5380 89
all 5381
imp 5382 89
imp 5379 5383
imp 5375 5384
= 1949 127
imp 5386 89
all 5387
imp 5388 89
* 650 17
+ 5390 1
= 5391 163
imp 5392 89
all 5393
imp 5394 89
imp 123 5395
imp 5389 5396
all 5397
= 2268 127
imp 5399 89
all 5400
imp 5401 89
* 876 17
+ 5403 1
= 5404 163
imp 5405 89
all 5406
imp 5407 89
imp 123 5408
imp 5402 5409
all 5410
all 5411
spec 172 183 2560
spec 5412 1 5413
spec 5398 183 5414
spec 5385 1 5415
imp 136 5379
imp 1847 5417
= 1949 17
imp 5419 89
all 5420
imp 5421 89
imp 123 5322
imp 5422 5423
all 5424
spec 140 183 2560
spec 5425 5 5426
spec 5418 1 5427
mp 5014 5428 2560
= 2376 282
imp 5430 89
all 5431
imp 5432 89
= 1949 2370
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
imp 5433 5438
imp 5439 89
imp 5440 136
spec 5441 1 2560
mp 5262 5442 2560
mp 123 5429 5443
mp 5018 5416 5444
mp 5018 5445 5444
mp 5344 5371 5446
mp 5255 2560 2560
intro 5448
intro 5449
mp 5261 2560 5450
intro 5451
dne 5452
mp 5255 5447 5453
mp 5304 5340 5454
mp 5297 5298 5455
mp 89 2560 5456
intro 5457
gen 5458
mp 5292 5293 5459
intro 5460
dne 5461
intro 5462
mp 2364 5290 5463
mp 219 5286 5464
mp 503 5465 2560
intro 5466
intro 5467
intro 5468
gen 5469
mp 5267 5282 5470
intro 5471
mp 5270 5281 5472
intro 5473
intro 5474
intro 5475
gen 5476
gen 5477
mp 2486 5251 5478
intro 5479
mp 1280 2560 5111
intro 5481
dne 5482
mp 1274 2560 5483
imp 2458 89
all 5485
spec 2417 5 2560
imp 5018 2319
imp 1771 5488
imp 1408 5489
spec 2427 5 2560
spec 5490 17 5491
mp 2586 5492 2560
mp 1262 5493 2560
= 752 183
imp 5495 89
all 5496
imp 5497 89
imp 201 5018
imp 5498 5499
imp 123 5379
imp 5375 5501
all 5502
spec 140 6 2560
spec 5503 208 5504
spec 5500 17 5505
imp 136 5182
spec 190 5 2560
spec 5507 1 5508
imp 5262 136
spec 5510 1 2560
mp 2458 5511 2560
mp 123 5509 5512
mp 188 5506 5513
imp 5262 1528
spec 2440 17 2560
mp 1771 2560 2560
intro 5517
intro 5518
mp 1776 2560 5519
intro 5520
dne 5521
mp 1771 5516 5522
spec 5515 1 5523
mp 2458 5524 2560
mp 510 5514 5525
mp 827 5494 5526
mp 1777 5527 2560
mp 89 2560 5528
intro 5529
gen 5530
mp 5486 5487 5531
intro 5532
dne 5533
intro 5534
intro 5535
intro 5536
gen 5537
mp 2468 5484 5538
intro 5539
intro 5540
mp 2472 2560 5541
mp 1274 5034 2560
mp 2319 5543 2560
imp 5440 123
all 5545
imp 5546 2561
imp 1274 5547
spec 5548 1 2560
spec 2336 1 2560
spec 2335 17 5550
= 64 17
spec 501 5 2560
subst 3791 59 17 2560 3944
mp 5552 5553 5554
intro 5555
mp 503 5551 5556
= 319 246
imp 5558 89
all 5559
imp 5560 89
imp 1274 332
imp 5561 5562
imp 123 332
imp 328 5564
all 5565
spec 140 51 2560
spec 5566 246 5567
spec 5563 17 5568
spec 117 51 2560
mp 5561 5569 5570
mp 1771 5571 2560
mp 580 4290 5572
mp 4285 5573 4382
intro 5574
mp 1669 5557 5575
mp 206 5576 5048
intro 5577
mp 4287 5045 5578
mp 332 5040 5579
imp 5018 1577
spec 204 5 2560
spec 5581 17 5582
mp 827 5583 2560
= 70 17
spec 53 5 2560
subst 5585 51 1 5073 5586
subst 3938 59 5 5587 3943
subst 1576 59 17 2560 5588
mp 1614 5584 5589
intro 5590
mp 967 5591 5055
intro 5592
mp 5036 5580 5593
mp 1274 5549 5594
= 2443 142
imp 5596 89
all 5597
imp 5598 89
* 127 127
+ 5600 1
= 5601 282
imp 5602 89
all 5603
imp 5604 89
imp 5605 5441
= 2443 599
imp 5607 89
all 5608
imp 5609 89
= 2376 599
imp 5611 89
all 5612
imp 5613 89
= 2268 2370
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
imp 5614 5619
imp 5620 89
imp 5621 123
imp 5610 5622
all 5623
spec 2462 127 2560
spec 5624 5 5625
spec 5606 1 5626
all 1531
imp 5628 89
= 2443 436
imp 5630 89
all 5631
imp 5632 89
= 5601 1560
imp 5634 89
all 5635
imp 5636 89
= 4617 5
imp 5638 89
all 5639
imp 5640 89
= 5601 5
imp 5642 89
all 5643
imp 5644 89
imp 5641 5645
imp 5637 5646
* 142 142
+ 5648 1
= 5649 17
imp 5650 89
all 5651
imp 5652 89
= 5649 5
imp 5654 89
all 5655
imp 5656 89
imp 123 5657
imp 5653 5658
all 5659
spec 140 427 2560
spec 5660 69 5661
spec 5647 127 5662
= 25 17
imp 5664 89
all 5665
imp 5666 89
= 128 142
imp 5668 89
all 5669
imp 5670 89
= 5601 1464
imp 5672 89
all 5673
imp 5674 89
imp 136 5675
imp 5671 5676
= 143 282
imp 5678 89
all 5679
imp 5680 89
= 162 1431
imp 5682 89
all 5683
imp 5684 89
imp 123 5685
imp 5681 5686
all 5687
= 2001 127
imp 5689 89
all 5690
imp 5691 89
* 282 17
+ 5693 1
= 5694 163
imp 5695 89
all 5696
imp 5697 89
imp 123 5698
imp 5692 5699
all 5700
all 5701
spec 172 5 2560
spec 5702 17 5703
spec 5688 5 5704
spec 5677 5 5705
imp 132 89
imp 722 89
imp 5708 451
spec 221 17 2560
spec 5709 5 5710
mp 5707 5711 2560
mp 462 5706 5712
spec 107 5 2560
mp 5667 5713 5714
mp 5633 5663 5715
= 69 127
= 436 1
imp 5718 5641
spec 125 69 2560
spec 5719 127 5720
mp 5717 5721 2560
mp 5629 5716 5722
mp 5599 5627 5723
mp 5262 5724 2560
intro 5725
gen 5726
mp 5264 5595 5727
mp 503 5728 5556
mp 89 2560 5729
intro 5730
all 5510
spec 5548 5 2560
mp 1262 5733 2560
= 5601 142
imp 5735 89
all 5736
imp 5737 89
= 5649 282
imp 5739 89
all 5740
imp 5741 89
imp 5440 722
imp 5742 5743
spec 5624 17 5625
spec 5744 1 5745
= 5601 436
imp 5747 89
all 5748
imp 5749 89
= 5649 1560
imp 5751 89
all 5752
imp 5753 89
imp 5641 5657
imp 5754 5755
* 282 282
+ 5757 1
= 5758 17
imp 5759 89
all 5760
imp 5761 89
= 5758 5
imp 5763 89
all 5764
imp 5765 89
imp 123 5766
imp 5762 5767
all 5768
spec 140 2442 2560
spec 5769 69 5770
spec 5756 127 5771
= 128 127
imp 5773 89
all 5774
imp 5775 89
= 143 142
imp 5777 89
all 5778
imp 5779 89
= 5649 1464
imp 5781 89
all 5782
imp 5783 89
imp 722 5784
imp 5780 5785
= 2001 282
imp 5787 89
all 5788
imp 5789 89
= 5694 1431
imp 5791 89
all 5792
imp 5793 89
imp 123 5794
imp 5790 5795
all 5796
= 3042 127
imp 5798 89
all 5799
imp 5800 89
* 599 17
+ 5802 1
= 5803 163
imp 5804 89
all 5805
imp 5806 89
imp 123 5807
imp 5801 5808
all 5809
all 5810
spec 172 17 2560
spec 5811 17 5812
spec 5797 17 5813
spec 5786 5 5814
spec 107 17 2560
mp 5776 5815 5816
mp 132 5817 2560
mp 5750 5772 5818
mp 5629 5819 5722
mp 5738 5746 5820
mp 5262 5821 2560
intro 5822
gen 5823
mp 5732 5734 5824
mp 2586 5825 2560
mp 89 2560 5826
intro 5827
mp 215 5731 5828
intro 5829
dne 5830
mp 89 2560 5831
intro 5832
gen 5833
mp 370 2560 5834
intro 5835
dne 5836
intro 5837
mp 466 5838 5106
intro 5839
mp 1274 5840 5114
intro 5841
mp 2340 5842 5122
intro 5843
mp 371 5844 5127
intro 5845
mp 2343 5846 2560
mp 89 2560 5847
intro 5848
gen 5849
mp 2345 5544 5850
intro 5851
dne 5852
intro 5853
dne 5854
intro 5855
mp 2468 2560 2560
intro 5857
intro 5858
mp 2470 2560 5859
intro 5860
dne 5861
mp 2468 5856 5862
intro 5863
mp 2470 2560 5111
intro 5865
dne 5866
mp 1274 5864 5867
intro 5868
mp 2471 5869 2560
intro 5870
mp 2473 5542 5871
intro 5872
gen 5873
mp 2477 5480 5874
intro 5875
spec 2366 1 2560
spec 2365 5 5877
= 752 127
imp 5879 89
all 5880
imp 5881 89
spec 196 17 2560
+ 2370 1
= 5884 127
imp 5885 89
all 5886
imp 5887 89
= 649 5336
imp 5889 89
all 5890
imp 5891 89
+ 5336 1
= 5893 5
imp 5894 89
all 5895
imp 5896 89
imp 5897 5379
imp 5892 5898
* 208 208
spec 5425 5900 5426
spec 5899 17 5901
mp 2455 2560 2560
intro 5903
intro 5904
mp 2457 2560 5905
intro 5906
dne 5907
mp 2455 5902 5908
= 5884 2442
imp 5910 89
all 5911
imp 5912 89
= 5893 5600
imp 5914 89
all 5915
imp 5916 89
imp 5645 5897
imp 5917 5918
= 5300 17
imp 5920 89
all 5921
imp 5922 89
= 5300 5
imp 5924 89
all 5925
imp 5926 89
imp 123 5927
imp 5923 5928
all 5929
spec 140 5900 2560
spec 5930 427 5931
spec 5919 17 5932
= 5893 163
imp 5934 89
all 5935
imp 5936 89
imp 201 5937
imp 827 5938
= 752 142
imp 5940 89
all 5941
imp 5942 89
* 386 17
+ 5944 1
= 5945 1464
imp 5946 89
all 5947
imp 5948 89
imp 123 5949
imp 5943 5950
all 5951
* 648 17
+ 5953 1
= 5954 163
imp 5955 89
all 5956
imp 5957 89
imp 123 5958
imp 1847 5959
all 5960
all 5961
spec 172 208 2560
spec 5962 5 5963
spec 5952 208 5964
spec 5939 5 5965
mp 466 5966 2560
mp 466 5967 2560
mp 5913 5933 5968
mp 2447 5969 2560
mp 5888 5909 5970
mp 5882 5883 5971
intro 5972
mp 2338 5878 5973
intro 5974
intro 5975
gen 5976
gen 5977
gen 5978
mp 2463 5876 5979
intro 5980
imp 2458 510
imp 1771 5982
spec 2437 5 2560
spec 5983 1 5984
mp 1262 5985 2560
mp 2395 5986 2560
intro 5987
gen 5988
intro 5989
gen 5990
mp 2441 5981 5991
intro 5992
imp 375 510
spec 646 5 2560
spec 5994 1 5995
= 184 17
imp 5997 89
all 5998
imp 5999 89
spec 196 5 2560
= 2443 17
imp 6002 89
all 6003
imp 6004 89
= 184 2442
imp 6006 89
all 6007
imp 6008 89
= 752 5600
imp 6010 89
all 6011
imp 6012 89
imp 5645 5018
imp 6013 6014
spec 5503 427 5504
spec 6015 5 6016
spec 2433 5 2560
mp 1262 6018 2560
mp 6009 6017 6019
= 2443 427
imp 6021 89
all 6022
imp 6023 89
= 5601 2442
imp 6025 89
all 6026
imp 6027 89
imp 5352 5645
imp 6028 6029
spec 5660 5368 5661
spec 6030 5 6031
= 5601 69
imp 6033 89
all 6034
imp 6035 89
imp 136 6036
imp 132 6037
spec 5702 1 5703
spec 170 5 6039
spec 6038 1 6040
mp 123 6041 2560
mp 123 6042 2560
mp 6024 6032 6043
mp 2388 2560 2560
intro 6045
intro 6046
mp 2394 2560 6047
intro 6048
dne 6049
mp 2388 6044 6050
mp 6005 6020 6051
mp 6000 6001 6052
intro 6053
mp 215 5996 6054
intro 6055
intro 6056
gen 6057
gen 6058
mp 2438 5993 6059
intro 6060
+ 249 1
= 6062 427
imp 6063 89
all 6064
imp 6065 89
= 7 249
imp 6067 89
all 6068
imp 6069 89
* 51 17
s 6071
= 184 6072
imp 6073 89
all 6074
imp 6075 89
+ 6072 1
= 6077 5
imp 6078 89
all 6079
imp 6080 89
imp 6081 201
imp 6076 6082
s 55
spec 5021 6084 5022
spec 6083 5368 6085
= 208 6084
= 6 1
imp 6088 201
spec 125 208 2560
spec 6089 6084 6090
= 1 249
= 249 1
spec 15 1 2560
spec 14 51 6094
+ 5 51
= 1 6096
= 6096 1
s 4131
+ 5 0
s 6100
= 6101 208
add0 1
law 6103
refl 6099
law 6105
subst 6102 4131 1 6104 6106
addS 1 0
law 6108
subst 6098 6099 208 6107 6109
refl 4042
law 6111
subst 6097 4042 208 6110 6112
= 249 208
spec 56 1 2560
refl 6084
law 6116
subst 6114 55 1 6115 6117
subst 6093 208 4042 6113 6118
subst 6093 4042 319 6095 6119
subst 6092 6084 319 6120 6117
subst 6088 4042 319 6095 6113
subst 6088 319 6084 6121 6122
mp 6087 6091 6123
mp 6070 6086 6124
= 6077 2442
imp 6126 89
all 6127
imp 6128 89
imp 5352 6081
imp 6129 6130
* 51 127
s 6132
+ 6133 1
= 6134 17
imp 6135 89
all 6136
imp 6137 89
= 6134 5
imp 6139 89
all 6140
imp 6141 89
imp 123 6142
imp 6138 6143
all 6144
spec 140 6084 2560
spec 6145 5368 6146
spec 6131 5368 6147
= 6077 69
imp 6149 89
all 6150
imp 6151 89
imp 123 6152
imp 328 6153
imp 1262 6154
= 6077 163
imp 6156 89
all 6157
imp 6158 89
imp 123 6159
imp 328 6160
imp 1771 6161
all 6162
all 6163
spec 1859 51 2560
spec 6164 1 6165
spec 6163 1 6166
spec 6155 1 6167
mp 1274 6168 2560
spec 5563 1 5568
mp 5561 6170 5570
mp 1274 6171 2560
mp 332 6169 6172
spec 107 1 2560
mp 107 6173 6174
mp 6066 6148 6175
= 5368 5368
= 427 1
imp 6178 5352
spec 125 5368 2560
spec 6179 5368 6180
refl 5368
law 6182
mp 6177 6181 6183
mp 2380 6176 6184
mp 6066 6125 6185
intro 6186
gen 6187
mp 2434 6061 6188
intro 6189
imp 1577 2319
imp 2894 6191
imp 1408 6192
spec 2422 5 2560
spec 6193 1 6194
mp 1215 6195 2560
= 51 5
spec 5067 5 5068
mp 1262 6198 2560
refl 5
law 6200
subst 1264 5 51 2560 6201
mp 6197 6199 6202
intro 6203
mp 2261 6196 6204
spec 5581 1 5582
mp 201 6206 2560
mp 202 6205 6207
intro 6208
intro 6209
intro 6210
gen 6211
gen 6212
mp 2428 6190 6213
intro 6214
mp 1278 2560 2560
intro 6216
intro 6217
mp 1280 2560 6218
intro 6219
dne 6220
spec 1277 5 6221
mp 1215 6222 2560
mp 2261 6223 2560
mp 119 2560 6224
intro 6225
intro 6226
intro 6227
intro 6228
gen 6229
gen 6230
mp 2423 6215 6231
intro 6232
= 2376 183
imp 6234 89
all 6235
imp 6236 89
+ 286 1
= 6238 2370
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
imp 6237 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 2417 6248
all 6249
= 2376 0
imp 6251 89
all 6252
imp 6253 89
= 319 2370
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
imp 6254 6259
imp 6260 89
imp 6261 89
all 6262
imp 6263 89
ind 2417
spec 6262 0 2560
mp 2363 6266 2560
intro 6267
mp 6264 6265 6268
= 2376 648
imp 6270 89
all 6271
imp 6272 89
+ 887 1
= 6274 2370
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
imp 6273 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
imp 2458 6284
spec 2413 5 2560
spec 6285 1 6286
mp 2395 6287 2560
mp 2411 2560 6288
intro 6289
gen 6290
mp 2416 2560 6291
intro 6292
dne 6293
intro 6294
gen 6295
mp 6250 6269 6296
mp 2418 6233 6297
intro 6298
= 5884 183
imp 6300 89
all 6301
imp 6302 89
s 6
* 6304 6304
= 6238 6305
imp 6306 89
all 6307
imp 6308 89
imp 6309 89
imp 6303 6310
imp 6311 89
spec 2409 208 2560
* 286 286
= 7 6314
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
imp 5897 6319
imp 6320 89
= 8 5336
imp 6322 89
all 6323
imp 6324 89
= 2370 1
imp 6325 6326
imp 5897 6327
spec 229 5900 2560
spec 6328 6 6329
= 2401 5
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
= 8 386
imp 6336 89
all 6337
imp 6338 89
imp 6335 6339
spec 2366 6 2560
spec 6340 5900 6341
mp 6243 6342 2560
mp 6303 6330 6343
mp 2392 2560 2560
intro 6345
intro 6346
mp 2394 2560 6347
intro 6348
dne 6349
mp 2392 6344 6350
spec 2383 208 2560
subst 6321 5900 6 6351 6352
mp 6312 6313 6353
intro 6354
mp 2411 2560 6355
intro 6356
spec 2409 1 2560
= 25 183
imp 6359 89
all 6360
imp 6361 89
imp 136 5352
imp 2447 6363
= 5601 17
imp 6365 89
all 6366
imp 6367 89
imp 123 5645
imp 6368 6369
all 6370
spec 140 5368 2560
spec 6371 5 6372
spec 6364 6 6373
mp 2388 6374 6050
spec 117 5 2560
mp 6362 6375 6376
mp 6237 2560 6377
mp 6242 6378 2560
intro 6379
mp 6245 6358 6380
intro 6381
mp 2411 2560 6382
intro 6383
mp 6243 6357 6384
intro 6385
dne 6386
intro 6387
gen 6388
gen 6389
mp 2414 6299 6390
intro 6391
spec 107 5368 2560
mp 2380 2560 6393
spec 2374 1 2560
mp 2374 6394 6395
intro 6396
gen 6397
mp 2384 6392 6398
intro 6399
s 5368
+ 1 1
+ 6401 6402
= 6403 5900
spec 2372 6402 2560
+ 5 5
+ 2368 6406
= 6407 1
+ 1 5368
+ 1 6409
+ 51 6410
= 1 2370
* 319 319
* 3996 3996
= 6414 1
+ 319 6409
spec 4000 1 4001
spec 3999 6409 6417
* 1 319
+ 4083 6419
* 51 3996
* 5 3996
+ 6421 6422
= 6423 1
+ 319 6419
+ 3996 6422
= 6426 3997
= 6422 1
+ 52 5368
* 5 51
+ 6430 427
+ 1 427
= 6431 6432
spec 53 1 2560
refl 6429
law 6435
subst 6433 52 1 6434 6436
* 5 319
+ 6430 59
= 6438 6439
spec 74 1 2560
spec 73 51 6441
spec 6440 1 6442
subst 6428 6429 6409 6437 6443
refl 6425
law 6445
subst 6427 6419 6409 6444 6446
+ 1 6422
= 6423 6448
= 6421 1
+ 2356 248
= 6451 1
+ 51 55
+ 51 248
= 6454 319
refl 6453
law 6456
subst 6455 55 1 6115 6457
+ 1 248
= 6451 6459
refl 4084
law 6461
subst 6460 2356 51 4073 6462
subst 6452 6453 319 6458 6463
spec 4085 1 4091
subst 6450 4084 319 6464 6465
refl 6420
law 6467
subst 6449 4083 319 6466 6468
subst 6424 6425 6416 6447 6469
spec 4109 1 4110
spec 4108 319 6471
subst 6415 6420 6416 6470 6472
subst 6415 6416 6411 6418 6473
* 319 208
* 3996 6
= 6476 4106
refl 6475
law 6478
subst 6477 208 319 6122 6479
* 1 6
= 2370 6481
refl 5900
law 6483
subst 6482 208 319 6122 6484
subst 6326 6475 6413 6480 6485
subst 6326 6413 6411 6474 6486
subst 6412 5900 6411 6487 6484
+ 51 5368
+ 6489 6402
+ 51 427
+ 6491 6406
= 6492 1
+ 5368 6402
+ 51 6494
+ 427 6406
+ 51 6496
= 6497 319
= 6496 1
+ 5368 1
+ 1 6500
+ 427 5
+ 5 6502
= 6503 8
= 2376 6432
spec 15 5368 2560
spec 6505 1 6506
refl 6501
law 6508
subst 6504 6500 6409 6507 6509
+ 427 8
+ 5 2376
= 6511 6512
+ 2442 8
+ 5 2443
= 6514 6515
all 6516
spec 34 5368 2560
spec 6517 1 6518
spec 6513 1 6519
subst 6499 6501 6410 6510 6520
refl 6495
law 6522
subst 6498 6494 6410 6521 6523
+ 6491 1
+ 51 2376
= 6525 6526
spec 4000 5368 4001
spec 6527 6402 6528
subst 6493 6495 6411 6524 6529
+ 1 6406
= 6407 6531
= 2368 1
+ 5368 51
spec 6505 51 6506
+ 427 51
= 1 6536
= 6536 1
+ 5368 0
s 6539
+ 427 0
s 6541
= 6542 208
add0 5368
law 6544
refl 6540
law 6546
subst 6543 6539 5368 6545 6547
addS 5368 0
law 6549
subst 6538 6540 6401 6548 6550
refl 6534
law 6552
subst 6537 6534 6401 6551 6553
subst 6533 6534 6489 6535 6554
refl 6403
law 6556
subst 6532 6401 6489 6555 6557
subst 6408 6490 6411 6530 6558
subst 6408 6411 5900 6488 6559
mp 6404 6405 6560
intro 6561
gen 6562
mp 2375 6400 6563
intro 6564
imp 219 89
spec 646 1 2560
spec 645 5 6567
mp 6566 6568 2560
mp 201 2560 6569
intro 6570
dne 6571
intro 6572
gen 6573
gen 6574
mp 2367 6565 6575
intro 6576
+ 2350 0
= 6578 0
spec 2353 0 2560
= 6578 1
+ 0 0
add0 0
law 6583
= 6578 4131
mul0 0
law 6586
refl 6578
law 6588
subst 6585 2350 0 6587 6589
subst 6581 6582 0 6584 6590
mp 6579 6580 6591
intro 6592
mp 2355 2560 6593
= 4024 2356
spec 2358 0 2560
= 4024 1
= 1 2356
refl 2356
law 6599
subst 6598 2356 51 4073 6600
subst 6597 51 2356 6601 4028
mp 6595 6596 6602
intro 6603
mp 2360 6594 6604
intro 6605
mp 2363 6577 6606
intro 6607
spec 2331 1 2560
mp 1274 6609 2560
mp 2319 6610 2560
imp 510 89
imp 1274 6612
imp 6613 89
imp 6614 89
imp 503 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
spec 6618 1 2560
spec 2335 5 5550
mp 371 6622 2560
= 0 5
spec 4288 5 4289
spec 5563 5 5568
mp 5561 6626 5570
mp 1262 6627 2560
mp 328 6625 6628
subst 1264 5 0 2560 6201
mp 6624 6629 6630
intro 6631
mp 2333 6623 6632
mp 206 6633 5048
intro 6634
mp 4287 5045 6635
mp 332 5040 6636
mp 5036 6637 5057
mp 1274 2560 6638
spec 225 1 2560
spec 224 5 6640
spec 1293 1 2560
spec 1292 5 6642
mp 371 6643 2560
mp 2333 6644 6632
mp 219 6641 6645
mp 2320 6646 2560
mp 466 6639 6647
intro 6648
mp 2340 3725 6649
intro 6650
mp 2343 6621 6651
intro 6652
intro 6653
mp 2320 2560 2560
intro 6655
intro 6656
mp 2322 2560 6657
intro 6658
dne 6659
mp 2320 6654 6660
intro 6661
mp 1263 2560 2560
intro 6663
intro 6664
mp 2322 2560 6665
intro 6666
dne 6667
mp 1263 6662 6668
intro 6669
mp 2323 2560 2560
intro 6671
intro 6672
mp 2325 2560 6673
intro 6674
dne 6675
mp 2323 6670 6676
intro 6677
mp 2325 2560 3727
intro 6679
dne 6680
mp 371 6678 6681
intro 6682
mp 2326 6683 2560
mp 6620 2560 6684
intro 6685
gen 6686
mp 2328 6611 6687
intro 6688
dne 6689
intro 6690
intro 6691
gen 6692
mp 2349 6608 6693
intro 6694
spec 1299 1 2560
subst 371 5 0 2560 2560
mp 1298 6696 6697
mp 206 2560 6698
intro 6699
intro 6700
intro 6701
gen 6702
gen 6703
mp 2337 6695 6704
intro 6705
imp 1264 89
imp 6707 89
imp 1263 6708
imp 6709 89
imp 6710 89
imp 503 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
spec 6714 1 2560
mp 2320 6663 2560
intro 6718
mp 2323 3725 6719
intro 6720
mp 2326 6717 6721
intro 6722
mp 6716 2560 6723
intro 6724
dne 6725
intro 6726
intro 6727
gen 6728
mp 1278 5109 6729
intro 6730
mp 1281 2560 6731
intro 6732
dne 6733
intro 6734
intro 6735
gen 6736
mp 2332 6706 6737
intro 6738
mp 1274 5069 5483
mp 5035 6740 5073
intro 6741
spec 1309 1 2560
mp 1308 6743 2560
mp 967 6742 6744
intro 6745
intro 6746
gen 6747
mp 2318 6739 6748
intro 6749
imp 2088 1360
imp 1044 2102
imp 6752 89
imp 6753 89
all 6754
imp 6755 89
imp 2108 1911
imp 1771 6757
imp 6758 89
imp 6756 6759
imp 6760 89
imp 6761 89
imp 6751 6762
imp 6763 89
imp 6764 89
imp 1901 6765
imp 6766 89
imp 6767 89
all 6768
imp 6769 89
imp 1270 6770
imp 6771 1929
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
spec 1935 5 2560
spec 6776 1 6777
imp 770 1014
all 6779
all 6780
imp 6781 864
imp 6782 89
imp 6783 89
imp 262 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
spec 922 5 2560
spec 6795 1 6796
= 8 599
imp 6798 89
all 6799
imp 6800 89
+ 3073 1
= 6802 1951
imp 6803 89
all 6804
imp 6805 89
+ 1956 777
= 17 6807
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
imp 6806 6812
imp 6813 89
imp 6814 89
imp 1948 6815
imp 6816 89
imp 6817 89
imp 262 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
imp 332 6827
imp 6828 89
imp 6829 89
imp 1270 6830
imp 6831 89
imp 6832 89
imp 6801 6833
imp 6834 89
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
imp 2942 6839
imp 6840 89
imp 6841 89
all 6842
imp 6843 89
imp 2251 89
all 6845
imp 2932 89
all 6847
imp 6848 89
spec 1554 127 2560
spec 6849 1 6850
= 8 606
imp 6852 89
all 6853
imp 6854 89
+ 3179 1
= 6856 1951
imp 6857 89
all 6858
imp 6859 89
+ 1956 810
= 17 6861
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
imp 6860 6866
imp 6867 89
imp 6868 89
imp 1948 6869
imp 6870 89
imp 6871 89
imp 262 6872
imp 6873 89
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
all 6878
imp 6879 89
imp 6880 89
imp 332 6881
imp 6882 89
imp 6883 89
imp 1270 6884
imp 6885 89
imp 6886 89
imp 6855 6887
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
imp 6801 6893
imp 6894 89
imp 6895 89
all 6896
imp 6897 89
= 2943 1019
imp 6899 89
all 6900
imp 6901 89
+ 1024 606
= 17 6903
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
imp 6902 6908
imp 6909 89
imp 6910 89
imp 1017 6911
imp 6912 89
imp 6913 89
imp 262 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
imp 6919 89
all 6920
imp 6921 89
imp 2100 1994
imp 447 6923
imp 3041 6924
imp 770 2024
all 6926
all 6927
imp 6928 864
imp 6929 89
imp 6930 89
imp 262 6931
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
all 6937
imp 6938 89
imp 6939 1994
imp 328 6940
imp 3146 6941
all 6942
spec 1999 127 2560
spec 6943 17 6944
spec 6925 142 6945
mp 2170 6946 2560
imp 4285 89
= 2 127
imp 6949 89
all 6950
imp 6951 89
spec 5042 17 5043
spec 112 17 2560
mp 6952 6953 6954
= 142 51
imp 266 1014
all 6957
all 6958
= 2943 249
imp 6960 89
all 6961
imp 6962 89
+ 254 606
= 17 6964
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
imp 6963 6969
imp 6970 89
imp 6971 89
imp 6959 6972
imp 6973 89
imp 6974 89
imp 262 6975
imp 6976 89
imp 6977 89
all 6978
imp 6979 89
imp 6980 89
all 6981
imp 6982 89
imp 266 1102
all 6984
all 6985
imp 6986 955
imp 6987 89
imp 6988 89
imp 262 6989
imp 6990 89
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
all 6995
imp 6996 89
imp 6997 967
spec 969 127 2560
spec 6998 142 6999
imp 598 1102
all 7001
all 7002
imp 7003 6815
imp 7004 89
imp 7005 89
imp 262 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
all 7012
imp 7013 89
= 17 70
* 17 51
= 1 7016
refl 6430
law 7018
subst 7017 6430 5 5586 7019
subst 7015 51 1 5073 7020
subst 1576 59 142 3937 7021
subst 2100 5 142 7022 2560
subst 7014 17 0 2560 7023
mp 6983 7000 7024
mp 6956 2560 7025
intro 7026
subst 206 0 17 2560 5047
mp 1340 7027 7028
intro 7029
mp 6948 6955 7030
mp 580 6947 7031
mp 6922 7032 7023
intro 7033
imp 3802 967
imp 3034 7035
imp 3135 7036
imp 3841 967
imp 3830 7038
imp 3244 7039
all 7040
imp 3427 967
imp 3896 7042
imp 3882 7043
all 7044
all 7045
spec 7046 17 2560
spec 7041 5 7047
spec 7037 1 7048
mp 2240 7049 2560
mp 1080 7050 2560
mp 2251 7051 2560
mp 967 7034 7052
mp 6898 2560 7053
intro 7054
gen 7055
mp 6846 6851 7056
intro 7057
dne 7058
mp 6844 2560 7059
intro 7060
gen 7061
mp 920 6797 7062
intro 7063
dne 7064
mp 2985 2560 7065
intro 7066
gen 7067
mp 1933 6778 7068
intro 7069
dne 7070
intro 7071
intro 7072
intro 7073
gen 7074
gen 7075
mp 2315 6750 7076
intro 7077
imp 3803 89
all 7079
imp 2100 1686
imp 3135 7081
imp 3151 1340
imp 3153 1340
imp 1167 3175
all 7085
all 7086
imp 7087 2040
imp 7088 89
imp 7089 89
imp 262 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
all 7096
imp 7097 89
imp 7098 3208
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
imp 7103 3227
imp 7104 89
imp 7105 89
imp 7084 7106
imp 7107 89
imp 7108 89
imp 7083 7109
imp 7110 89
imp 7111 89
all 7112
imp 7113 89
imp 3146 7114
imp 3240 1360
imp 7116 89
imp 7115 7117
imp 7118 89
imp 6939 3139
imp 7119 7120
all 7121
imp 2100 3356
imp 7123 89
imp 7124 89
all 7125
imp 7126 89
imp 3366 1877
imp 1876 7128
imp 7129 89
imp 7127 7130
imp 7131 89
imp 7132 89
imp 4294 7133
imp 7134 89
imp 7135 89
imp 2087 7136
imp 7137 89
imp 7138 89
all 7139
imp 7140 89
imp 1777 7141
imp 7142 2126
imp 7143 89
imp 875 3287
imp 7144 7145
all 7146
all 7147
spec 2133 142 2560
spec 7148 127 7149
spec 7122 17 7150
spec 7082 5 7151
mp 2240 7152 2560
mp 1080 7153 2560
= 69 282
= 341 599
imp 3280 1576
imp 4628 7157
= 5694 777
imp 7159 89
imp 4661 7160
imp 7161 89
imp 7162 89
all 7163
imp 7164 89
imp 4657 7165
imp 7166 89
imp 6751 7167
imp 7168 89
imp 4673 119
imp 7169 7170
all 7171
= 1529 810
imp 7173 89
imp 1528 7174
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
imp 580 7179
imp 7180 89
imp 1524 7181
imp 7182 89
= 2136 810
imp 7184 89
imp 1528 7185
imp 7186 89
imp 7187 89
all 7188
imp 7189 89
imp 580 7190
imp 7191 89
imp 2135 7192
imp 7193 89
imp 7194 119
imp 7183 7195
all 7196
all 7197
spec 2152 282 2560
spec 7198 17 7199
spec 7172 5 7200
spec 7158 1 7201
mp 3010 7202 2560
+ 70 0
= 7204 282
imp 7205 89
imp 580 7206
imp 7207 89
= 162 606
imp 7209 89
imp 1569 7210
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
imp 447 7215
imp 7216 89
imp 1902 7217
imp 7218 89
imp 3795 7219
imp 3273 7169
all 7221
imp 3420 7183
all 7223
all 7224
spec 1544 282 2560
spec 7225 17 7226
spec 7222 1 7227
spec 7220 0 7228
mp 580 2560 4378
+ 163 0
= 7231 1
= 1 163
= 341 1045
spec 66 17 2560
spec 7234 1 7235
refl 70
law 7237
subst 7233 70 2052 7236 7238
+ 2052 0
add0 2052
law 7241
= 7231 4131
refl 7204
law 7244
subst 7243 70 2052 7236 7245
subst 7232 7240 2052 7242 7246
subst 7232 2052 70 7239 7247
subst 7232 70 282 2560 7248
mp 7205 7230 7249
intro 7250
mp 7208 7229 7251
mp 3802 7203 7252
subst 1264 5 1 7253 6201
subst 7156 1 5 7254 2560
mp 7155 2560 7255
intro 7256
gen 7257
mp 7080 7154 7258
intro 7259
dne 7260
intro 7261
intro 7262
intro 7263
gen 7264
gen 7265
gen 7266
gen 7267
gen 7268
mp 2259 7078 7269
intro 7270
imp 266 860
all 7272
all 7273
imp 7274 955
imp 7275 89
imp 7276 89
imp 262 7277
imp 7278 89
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
all 7283
imp 7284 89
imp 6959 955
imp 7286 89
imp 7287 89
imp 262 7288
imp 7289 89
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
all 7294
imp 7295 89
imp 7296 967
spec 969 17 2560
spec 7297 1 7298
imp 598 1014
all 7300
all 7301
= 649 1951
imp 7303 89
all 7304
imp 7305 89
+ 1956 142
= 17 7307
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
imp 7306 7312
imp 7313 89
imp 7314 89
imp 7302 7315
imp 7316 89
imp 7317 89
imp 262 7318
imp 7319 89
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
all 7324
imp 7325 89
mp 2125 2560 2560
intro 7327
intro 7328
mp 2127 2560 7329
intro 7330
dne 7331
mp 2124 7332 2560
subst 7326 5 0 7333 2560
mp 7285 7299 7334
subst 1275 1 51 7335 5072
spec 323 0 2560
subst 332 51 1 7336 7337
mp 332 2560 7338
intro 7339
imp 1044 332
imp 1116 332
all 7342
spec 2157 17 2560
mp 1771 5571 5522
mp 580 7344 7345
spec 7343 5 7346
spec 7341 1 7347
mp 875 7348 2560
mp 332 2560 7349
intro 7350
mp 2124 7340 7351
intro 7352
dne 7353
intro 7354
intro 7355
gen 7356
gen 7357
gen 7358
gen 7359
mp 2163 7271 7360
intro 7361
imp 994 332
all 7363
imp 2155 7364
all 7365
imp 966 332
all 7367
ind 2155
imp 7285 967
spec 969 5 2560
spec 7370 1 7371
mp 966 7372 2560
subst 1275 1 51 7373 5072
spec 107 51 2560
subst 332 51 1 7374 7375
intro 7376
gen 7377
mp 7368 7369 7378
= 5 4403
imp 7380 89
imp 2100 7381
imp 7382 89
imp 7383 89
all 7384
imp 7385 89
imp 1824 7386
imp 880 1102
all 7388
all 7389
imp 7390 983
imp 7391 89
imp 7392 89
imp 262 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
imp 7398 89
all 7399
imp 7400 89
* 1 282
= 5 7402
imp 7403 89
imp 2714 7404
imp 7405 89
imp 7406 89
all 7407
imp 7408 89
imp 7401 7409
all 7410
spec 1055 17 2560
spec 7411 5 7412
spec 7387 1 7413
mp 994 7414 2560
mp 1046 2560 2560
intro 7416
intro 7417
mp 1048 2560 7418
intro 7419
dne 7420
subst 1264 5 1045 7421 6201
spec 339 1 2560
spec 338 127 7423
imp 2100 332
spec 7425 1 2560
mp 1044 2560 2560
intro 7427
intro 7428
mp 1048 2560 7429
intro 7430
dne 7431
mp 1044 7426 7432
mp 332 7424 7433
mp 447 7434 2560
subst 332 1045 5 7422 7435
mp 328 2560 7436
intro 7437
gen 7438
mp 1051 7415 7439
intro 7440
dne 7441
intro 7442
gen 7443
intro 7444
gen 7445
mp 7366 7379 7446
intro 7447
gen 7448
mp 2158 7362 7449
intro 7450
mp 1537 2560 2560
intro 7452
intro 7453
mp 1539 2560 7454
intro 7455
dne 7456
mp 1340 2560 7028
intro 7458
mp 6948 6955 7459
mp 580 7457 7460
= 162 282
imp 7462 89
imp 1569 7463
imp 7464 89
imp 7465 89
all 7466
imp 7467 89
imp 447 7468
imp 7469 89
imp 1902 7470
mp 7469 2560 2560
intro 7472
intro 7473
mp 7471 2560 7474
intro 7475
dne 7476
= 0 127
imp 7478 89
= 2 142
imp 7480 89
all 7481
imp 7482 89
spec 5042 127 5043
spec 112 127 2560
mp 7483 7484 7485
subst 206 0 127 2560 5047
mp 1613 2560 7487
intro 7488
mp 7479 7486 7489
mp 447 7477 7490
imp 4388 202
+ 1560 5
= 7493 282
imp 7494 89
imp 598 7495
imp 7496 89
= 752 599
imp 7498 89
all 7499
imp 7500 89
* 282 142
+ 7502 17
= 7503 599
imp 7504 89
imp 7501 7505
imp 7506 89
+ 1125 1
= 7508 599
imp 7509 89
imp 4661 7510
imp 7511 89
= 142 127
imp 7513 1577
imp 7514 89
imp 7512 7515
imp 7507 7516
= 649 606
imp 7518 89
all 7519
imp 7520 89
* 599 282
+ 7522 127
= 7523 606
imp 7524 89
imp 7521 7525
imp 7526 89
= 7 606
imp 7528 89
all 7529
imp 7530 89
* 599 5
+ 7532 1
= 7533 606
imp 7534 89
imp 7531 7535
imp 7536 89
= 282 5
= 127 1
imp 7539 89
imp 7538 7540
imp 7541 89
imp 7537 7542
imp 7527 7543
all 7544
= 752 777
imp 7546 89
all 7547
imp 7548 89
* 606 599
+ 7550 17
= 7551 777
imp 7552 89
imp 7549 7553
imp 7554 89
= 7 777
imp 7556 89
all 7557
imp 7558 89
* 606 5
+ 7560 1
= 7561 777
imp 7562 89
imp 7559 7563
imp 7564 89
= 599 5
imp 7566 1577
imp 7567 89
imp 7565 7568
imp 7555 7569
all 7570
all 7571
= 752 810
imp 7573 89
all 7574
imp 7575 89
* 777 127
+ 7577 17
= 7578 810
imp 7579 89
imp 7576 7580
imp 7581 89
= 7 810
imp 7583 89
all 7584
imp 7585 89
* 777 5
+ 7587 1
= 7588 810
imp 7589 89
imp 7586 7590
imp 7591 89
imp 7592 1579
imp 7582 7593
all 7594
all 7595
all 7596
= 1561 2008
imp 7598 89
imp 1559 7599
imp 7600 89
= 1570 2008
imp 7602 89
imp 1569 7603
imp 7604 89
imp 7605 1579
imp 7601 7606
all 7607
all 7608
all 7609
all 7610
spec 1586 282 2560
spec 7611 142 7612
spec 7597 127 7613
spec 7572 5 7614
spec 7545 17 7615
spec 7517 1 7616
mp 7497 7617 2560
mp 7465 7618 2560
mp 4388 2560 2560
intro 7620
intro 7621
mp 7492 7619 7622
intro 7623
dne 7624
intro 7625
mp 7462 2560 2560
intro 7627
intro 7628
mp 7464 2560 7629
intro 7630
dne 7631
mp 7462 7626 7632
intro 7633
mp 1569 2560 2560
intro 7635
intro 7636
mp 7464 2560 7637
intro 7638
dne 7639
mp 1569 7634 7640
intro 7641
mp 7465 7642 2560
mp 4388 2560 7643
intro 7644
gen 7645
mp 7467 7491 7646
intro 7647
dne 7648
intro 7649
mp 1530 2560 2560
intro 7651
intro 7652
mp 1532 2560 7653
intro 7654
dne 7655
mp 1530 7650 7656
intro 7657
mp 1528 2560 2560
intro 7659
intro 7660
mp 1532 2560 7661
intro 7662
dne 7663
mp 1528 7658 7664
intro 7665
mp 1533 7666 2560
mp 37 2560 7667
intro 7668
gen 7669
mp 1535 7461 7670
intro 7671
dne 7672
mp 119 2560 7673
intro 7674
mp 2135 2560 2560
intro 7676
intro 7677
mp 2146 2560 7678
intro 7679
dne 7680
mp 1340 7681 2560
subst 1275 1 0 7682 5072
mp 1539 2560 4948
intro 7684
dne 7685
mp 1340 7686 2560
subst 1576 0 1 7683 7687
mp 119 2560 7688
intro 7689
mp 1669 7675 7690
intro 7691
dne 7692
intro 7693
intro 7694
gen 7695
gen 7696
gen 7697
gen 7698
mp 2153 7451 7699
intro 7700
spec 97 127 2560
subst 455 51 1 7336 7702
mp 584 2560 7703
intro 7704
mp 2123 2560 2560
intro 7706
intro 7707
mp 2127 2560 7708
intro 7709
dne 7710
mp 1777 7711 2560
imp 7080 89
spec 7079 1 2560
= 2052 599
imp 7715 89
imp 2207 7716
imp 7717 89
imp 7718 89
all 7719
imp 7720 89
imp 2215 2068
imp 2063 7722
imp 7723 89
imp 7721 7724
imp 7725 89
imp 7726 89
imp 2173 7727
imp 7728 89
imp 7729 89
imp 2171 7730
imp 7731 89
imp 2100 2101
imp 7732 7733
imp 2207 2208
imp 4430 7735
all 7736
= 2052 777
imp 7738 89
imp 7098 7739
imp 7740 89
imp 7741 89
all 7742
imp 7743 89
= 3219 17
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
imp 3218 7749
imp 3217 7750
imp 7751 89
imp 7744 7752
imp 7753 89
imp 7754 89
imp 7084 7755
imp 7756 89
imp 7757 89
imp 7083 7758
imp 7759 89
imp 3885 1033
imp 7761 89
imp 7762 89
imp 262 7763
imp 7764 89
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
all 7769
imp 7770 89
imp 7771 2897
imp 7760 7772
all 7773
all 7774
imp 4308 2054
imp 7776 89
imp 7777 89
all 7778
imp 7779 89
imp 1910 4467
imp 3365 7781
imp 7782 89
imp 7780 7783
imp 7784 89
imp 7785 89
imp 2007 7786
imp 7787 89
imp 7788 89
imp 4293 7789
imp 7790 89
imp 4218 1866
imp 7791 7792
all 7793
all 7794
all 7795
spec 2085 127 2560
spec 7796 142 7797
spec 7775 17 7798
spec 7737 1 7799
spec 7734 5 7800
mp 2119 7801 2560
mp 1080 7802 2560
mp 581 7714 7803
intro 7804
mp 7713 2560 7805
intro 7806
gen 7807
mp 2121 7712 7808
intro 7809
dne 7810
mp 584 2560 7811
intro 7812
mp 2124 7705 7813
intro 7814
dne 7815
intro 7816
intro 7817
gen 7818
gen 7819
gen 7820
gen 7821
mp 2134 7701 7822
intro 7823
= 3790 142
= 1045 282
imp 2177 3069
all 7827
all 7828
imp 7829 3819
imp 7830 89
imp 7831 89
imp 262 7832
imp 7833 89
imp 7834 89
all 7835
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
imp 7829 2196
imp 7841 89
imp 7842 89
imp 262 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
imp 7851 119
imp 7840 7852
imp 3052 3175
all 7854
all 7855
imp 7856 3405
imp 7857 89
imp 7858 89
imp 262 7859
imp 7860 89
imp 7861 89
all 7862
imp 7863 89
imp 7864 89
all 7865
imp 7866 89
imp 7856 3089
imp 7868 89
imp 7869 89
imp 262 7870
imp 7871 89
imp 7872 89
all 7873
imp 7874 89
imp 7875 89
all 7876
imp 7877 89
imp 7878 119
imp 7867 7879
all 7880
imp 4248 119
imp 4825 7882
all 7883
all 7884
spec 1085 282 2560
spec 7885 127 7886
spec 7881 1 7887
spec 7853 5 7888
mp 2051 7889 2560
mp 2700 7890 2560
subst 7826 1 5 7891 2560
intro 7892
mp 2053 2560 2560
intro 7894
intro 7895
mp 2055 2560 7896
intro 7897
dne 7898
mp 2053 7893 7899
intro 7900
mp 2051 2560 2560
intro 7902
intro 7903
mp 2055 2560 7904
intro 7905
dne 7906
mp 2051 7901 7907
intro 7908
mp 2056 7909 2560
mp 7825 2560 7910
intro 7911
gen 7912
mp 2058 2560 7913
intro 7914
dne 7915
intro 7916
mp 2070 2560 2560
intro 7918
intro 7919
mp 2072 2560 7920
intro 7921
dne 7922
mp 2070 7917 7923
intro 7924
mp 2059 2560 2560
intro 7926
intro 7927
mp 2072 2560 7928
intro 7929
dne 7930
mp 2059 7925 7931
intro 7932
mp 2073 2560 2560
intro 7934
intro 7935
mp 2075 2560 7936
intro 7937
dne 7938
mp 2073 7933 7939
intro 7940
mp 2007 2560 2560
intro 7942
intro 7943
mp 2075 2560 7944
intro 7945
dne 7946
mp 2007 7941 7947
intro 7948
mp 2076 2560 2560
intro 7950
intro 7951
mp 2078 2560 7952
intro 7953
dne 7954
mp 2076 7949 7955
intro 7956
mp 2006 2560 2560
intro 7958
intro 7959
mp 2078 2560 7960
intro 7961
dne 7962
mp 2006 7957 7963
intro 7964
mp 2079 7965 2560
intro 7966
intro 7967
gen 7968
gen 7969
gen 7970
gen 7971
gen 7972
mp 2086 7824 7973
intro 7974
imp 7326 89
imp 332 7976
imp 7977 89
imp 7978 89
imp 2170 7979
imp 7980 89
imp 7981 89
imp 219 7982
imp 7983 89
imp 7984 89
all 7985
imp 7986 89
imp 7987 89
imp 136 7988
imp 7989 89
spec 1992 17 2560
= 128 436
imp 7992 89
all 7993
imp 7994 89
= 143 1560
imp 7996 89
all 7997
imp 7998 89
imp 5641 722
imp 7999 8000
= 2001 17
imp 8002 89
all 8003
imp 8004 89
= 2001 5
imp 8006 89
all 8007
imp 8008 89
imp 123 8009
imp 8005 8010
all 8011
spec 140 17 2560
spec 8012 69 8013
spec 8001 1 8014
* 127 51
+ 8016 1
= 8017 436
imp 8018 89
all 8019
imp 8020 89
= 128 8016
imp 8022 89
all 8023
imp 8024 89
* 142 51
= 143 8026
imp 8027 89
all 8028
imp 8029 89
+ 8026 1
= 8031 5
imp 8032 89
all 8033
imp 8034 89
imp 8035 722
imp 8030 8036
spec 8012 7016 8013
spec 8037 69 8038
= 17 7016
imp 7539 722
spec 125 17 2560
spec 8041 7016 8042
= 1 8016
spec 53 17 2560
refl 7016
law 8046
subst 8044 7016 17 8045 8047
mp 8040 8043 8048
mp 8025 8039 8049
= 1529 436
imp 8051 89
all 8052
imp 8053 89
= 8031 1560
imp 8055 89
all 8056
imp 8057 89
imp 5641 8035
imp 8058 8059
* 282 51
+ 8061 1
= 8062 17
imp 8063 89
all 8064
imp 8065 89
= 8062 5
imp 8067 89
all 8068
imp 8069 89
imp 123 8070
imp 8066 8071
all 8072
spec 140 7016 2560
spec 8073 69 8074
spec 8060 69 8075
= 8031 1464
imp 8077 89
all 8078
imp 8079 89
imp 332 8080
imp 5780 8081
spec 5797 51 5813
spec 8082 5 8083
mp 5776 8084 5816
mp 328 8085 2560
mp 8021 8076 8086
= 69 69
spec 5719 69 5720
refl 69
law 8090
mp 8088 8089 8091
mp 8054 8087 8092
mp 8021 8050 8093
mp 7995 8015 8094
imp 1044 5641
= 5694 5
imp 8097 89
all 8098
imp 8099 89
imp 1116 8100
all 8101
spec 1944 17 2560
= 51 17
spec 5067 17 5068
mp 1771 8105 5522
subst 1341 17 51 2560 4381
mp 8104 8106 8107
intro 8108
mp 2894 8103 8109
spec 8102 5 8110
spec 8096 1 8111
mp 875 8112 2560
mp 1940 8095 8113
mp 136 2560 8114
imp 328 919
imp 8116 89
imp 8117 89
imp 1777 8118
imp 8119 89
imp 8120 89
imp 123 8121
imp 8122 89
spec 7985 5 2560
= 25 436
imp 8125 89
all 8126
imp 8127 89
= 128 1560
imp 8129 89
all 8130
imp 8131 89
imp 5641 136
imp 8132 8133
= 143 17
imp 8135 89
all 8136
imp 8137 89
imp 123 722
imp 8138 8139
all 8140
spec 140 5 2560
spec 8141 69 8142
spec 8134 1 8143
+ 6071 1
= 8145 436
imp 8146 89
all 8147
imp 8148 89
= 25 6071
imp 8150 89
all 8151
imp 8152 89
= 128 6132
imp 8154 89
all 8155
imp 8156 89
+ 6132 1
= 8158 5
imp 8159 89
all 8160
imp 8161 89
imp 8162 136
imp 8157 8163
spec 8141 248 8142
spec 8164 69 8165
= 5 248
imp 1576 136
spec 125 5 2560
spec 8168 248 8169
= 1 6071
spec 56 5 2560
refl 248
law 8173
subst 8171 248 5 8172 8174
mp 8167 8170 8175
mp 8153 8166 8176
= 8158 1560
imp 8178 89
all 8179
imp 8180 89
imp 5641 8162
imp 8181 8182
* 51 142
+ 8184 1
= 8185 17
imp 8186 89
all 8187
imp 8188 89
= 8185 5
imp 8190 89
all 8191
imp 8192 89
imp 123 8193
imp 8189 8194
all 8195
spec 140 248 2560
spec 8196 69 8197
spec 8183 69 8198
= 8158 1464
imp 8200 89
all 8201
imp 8202 89
imp 136 8203
imp 447 8204
= 8145 1431
imp 8206 89
all 8207
imp 8208 89
imp 123 8209
imp 4657 8210
all 8211
= 8145 163
imp 8213 89
all 8214
imp 8215 89
imp 123 8216
imp 580 8217
all 8218
all 8219
spec 172 51 2560
spec 8220 17 8221
spec 8212 5 8222
spec 8205 5 8223
mp 580 8224 7345
mp 5667 8225 5714
mp 8149 8199 8226
mp 8054 8227 8092
mp 8149 8177 8228
mp 8128 8144 8229
mp 1940 8230 8113
mp 123 2560 8231
mp 1777 2560 2560
mp 328 2560 2560
mp 875 8234 2560
intro 8235
mp 8117 8233 8236
intro 8237
mp 8120 8232 8238
intro 8239
mp 8123 8124 8240
intro 8241
mp 7987 8115 8242
intro 8243
mp 7990 7991 8244
intro 8245
intro 8246
intro 8247
intro 8248
gen 8249
gen 8250
gen 8251
mp 2000 7975 8252
intro 8253
* 127 183
+ 8255 1
= 8256 5
imp 8257 89
all 8258
imp 8259 89
imp 994 8260
all 8261
imp 1942 8262
all 8263
* 17 0
+ 8265 1
= 8266 5
imp 8267 89
all 8268
imp 8269 89
imp 966 8270
all 8271
ind 1942
= 8266 0
imp 8274 89
all 8275
imp 8276 89
* 127 0
+ 8278 1
= 8279 0
imp 8280 89
all 8281
imp 8282 89
= 8279 5
imp 8284 89
all 8285
imp 8286 89
imp 112 8287
imp 8283 8288
* 142 0
+ 8290 1
= 8291 17
imp 8292 89
all 8293
imp 8294 89
= 8291 5
imp 8296 89
all 8297
imp 8298 89
imp 123 8299
imp 8295 8300
all 8301
* 5 0
spec 140 8303 2560
spec 8302 0 8304
spec 8289 1 8305
= 8303 0
= 8265 1
imp 8308 8287
spec 125 8303 2560
spec 8309 0 8310
mul0 5
law 8312
mp 8307 8311 8313
mp 8277 8306 8314
= 2 17
imp 8316 89
all 8317
imp 8318 89
imp 123 112
imp 8319 8320
all 8321
spec 140 0 2560
spec 8322 1 8323
spec 8321 1 8324
mp 112 8325 5026
= 1 1
spec 125 1 2560
spec 124 1 8328
mp 8327 8329 5072
mp 107 8326 8330
mp 112 8315 8331
intro 8332
gen 8333
mp 8272 8273 8334
* 142 386
+ 8336 1
= 8337 17
imp 8338 89
all 8339
imp 8340 89
+ 1560 142
+ 8342 1
= 8343 17
imp 8344 89
all 8345
imp 8346 89
= 8337 8342
imp 8348 89
all 8349
imp 8350 89
* 282 648
+ 8352 1
+ 7502 282
= 8353 8354
imp 8355 89
all 8356
imp 8357 89
+ 8354 1
= 8359 5
imp 8360 89
all 8361
imp 8362 89
= 8353 5
imp 8364 89
all 8365
imp 8366 89
imp 8363 8367
imp 8358 8368
* 599 650
+ 8370 1
= 8371 17
imp 8372 89
all 8373
imp 8374 89
= 8371 5
imp 8376 89
all 8377
imp 8378 89
imp 123 8379
imp 8375 8380
all 8381
+ 436 127
spec 140 8255 2560
spec 8382 8383 8384
spec 8369 5 8385
= 8255 8383
= 8336 1
imp 8388 8367
spec 125 8255 2560
spec 8389 8383 8390
+ 1706 127
= 1 8342
+ 1 142
= 8342 8394
refl 8383
law 8396
subst 8395 436 1706 4885 8397
subst 8393 8383 8392 8398 8397
+ 51 17
* 127 8400
+ 51 127
* 142 8402
= 8403 1
+ 127 1706
= 143 8394
spec 15 127 2560
spec 8406 1706 8407
+ 8016 436
+ 8026 1560
= 8410 1
+ 127 436
+ 142 1560
= 8413 143
refl 8412
law 8415
subst 8414 436 1706 4885 8416
+ 1 1560
= 8410 8418
spec 53 127 2560
refl 8409
law 8421
subst 8419 8016 127 8420 8422
subst 8411 8412 8405 8417 8423
* 142 319
+ 8026 1466
= 8425 8426
* 282 8
+ 1431 1433
= 8428 8429
all 8430
spec 74 127 2560
spec 8431 51 8432
spec 8427 17 8433
subst 8404 8409 8405 8424 8434
subst 8404 8405 8392 8408 8435
= 8336 1466
= 386 1
+ 17 51
+ 1 127
= 128 8440
spec 15 17 2560
spec 8441 51 8442
+ 127 51
= 1 8444
= 8444 1
+ 17 0
s 8447
+ 127 0
s 8449
= 8450 208
add0 17
law 8452
refl 8448
law 8454
subst 8451 8447 17 8453 8455
addS 17 0
law 8457
subst 8446 8448 183 8456 8458
refl 8439
law 8460
subst 8445 8439 183 8459 8461
subst 8438 8439 8400 8443 8462
refl 8255
law 8464
subst 8437 183 8400 8463 8465
subst 8388 8401 8392 8436 8466
subst 8388 8392 8383 8399 8467
mp 8387 8391 8468
mp 8351 8386 8469
* 5 142
+ 8471 1
= 8472 17
imp 8473 89
all 8474
imp 8475 89
= 8343 8471
imp 8477 89
all 8478
imp 8479 89
= 8359 1696
imp 8481 89
all 8482
imp 8483 89
+ 1696 1
= 8485 5
imp 8486 89
all 8487
imp 8488 89
imp 8489 8363
imp 8484 8490
+ 7522 599
+ 8492 1
= 8493 17
imp 8494 89
all 8495
imp 8496 89
= 8493 5
imp 8498 89
all 8499
imp 8500 89
imp 123 8501
imp 8497 8502
all 8503
spec 140 8383 2560
spec 8504 1045 8505
spec 8491 5 8506
+ 6406 1
= 8508 8471
imp 8509 89
all 8510
imp 8511 89
= 8343 6406
imp 8513 89
all 8514
imp 8515 89
+ 17 17
= 8359 8517
imp 8518 89
all 8519
imp 8520 89
+ 8517 1
= 8522 5
imp 8523 89
all 8524
imp 8525 89
imp 8526 8363
imp 8521 8527
spec 8504 6402 8505
spec 8528 1045 8529
+ 7502 1
= 8531 17
imp 8532 89
all 8533
imp 8534 89
= 8359 18
imp 8536 89
all 8537
imp 8538 89
imp 8009 8539
imp 8535 8540
+ 7522 1
= 8542 127
imp 8543 89
all 8544
imp 8545 89
+ 7522 17
+ 8547 1
= 8548 150
imp 8549 89
all 8550
imp 8551 89
imp 123 8552
imp 8546 8553
all 8554
+ 7550 1
= 8556 127
imp 8557 89
all 8558
imp 8559 89
+ 7551 1
= 8561 150
imp 8562 89
all 8563
imp 8564 89
imp 123 8565
imp 8560 8566
all 8567
all 8568
spec 159 436 2560
spec 8569 1 8570
spec 8555 127 8571
spec 8541 1 8572
= 8531 5
imp 8574 89
all 8575
imp 8576 89
imp 2100 8577
spec 8578 1 2560
mp 1044 8579 2560
mp 5641 8573 8580
= 2001 7502
imp 8582 89
all 8583
imp 8584 89
imp 8577 8009
imp 8585 8586
= 3042 17
imp 8588 89
all 8589
imp 8590 89
= 3042 5
imp 8592 89
all 8593
imp 8594 89
imp 123 8595
imp 8591 8596
all 8597
spec 140 127 2560
spec 8598 436 8599
spec 8587 1 8600
= 2001 8061
imp 8602 89
all 8603
imp 8604 89
imp 8070 8009
imp 8605 8606
spec 8598 8016 8599
spec 8607 436 8608
= 127 8016
= 142 1
imp 8611 8009
spec 125 127 2560
spec 8612 8016 8613
= 1 8026
refl 8016
law 8616
subst 8615 8016 127 8420 8617
mp 8610 8614 8618
mp 8030 8609 8619
= 4617 1560
imp 8621 89
all 8622
imp 8623 89
= 8062 7502
imp 8625 89
all 8626
imp 8627 89
imp 8577 8070
imp 8628 8629
* 599 51
+ 8631 1
= 8632 17
imp 8633 89
all 8634
imp 8635 89
= 8632 5
imp 8637 89
all 8638
imp 8639 89
imp 123 8640
imp 8636 8641
all 8642
spec 140 8016 2560
spec 8643 436 8644
spec 8630 436 8645
= 8062 1431
imp 8647 89
all 8648
imp 8649 89
imp 332 8650
imp 5790 8651
= 3042 599
imp 8653 89
all 8654
imp 8655 89
= 5803 7532
imp 8657 89
all 8658
imp 8659 89
imp 123 8660
imp 8656 8661
all 8662
= 3147 127
imp 8664 89
all 8665
imp 8666 89
* 606 17
+ 8668 1
= 8669 163
imp 8670 89
all 8671
imp 8672 89
imp 123 8673
imp 8667 8674
all 8675
all 8676
spec 172 127 2560
spec 8677 127 8678
spec 8663 51 8679
spec 8652 17 8680
spec 107 127 2560
mp 5780 8681 8682
mp 580 8683 7460
mp 8058 8646 8684
= 436 436
imp 4401 8577
spec 125 436 2560
spec 8687 436 8688
mp 8686 8689 4887
mp 8624 8685 8690
mp 8058 8620 8691
mp 7999 8601 8692
mp 5641 8693 8580
mp 722 8581 8694
mp 8516 8530 8695
* 5 246
+ 8697 1
= 8698 8471
imp 8699 89
all 8700
imp 8701 89
= 8508 8697
imp 8703 89
all 8704
imp 8705 89
* 17 246
= 8522 8707
imp 8708 89
all 8709
imp 8710 89
+ 8707 1
= 8712 5
imp 8713 89
all 8714
imp 8715 89
imp 8716 8526
imp 8711 8717
+ 127 127
+ 8719 1
= 8720 17
imp 8721 89
all 8722
imp 8723 89
= 8720 5
imp 8725 89
all 8726
imp 8727 89
imp 123 8728
imp 8724 8729
all 8730
spec 140 6402 2560
spec 8731 4120 8732
spec 8718 1045 8733
= 6402 4120
= 6406 1
imp 8736 8526
spec 125 6402 2560
spec 8737 4120 8738
= 1 8697
= 8697 1
* 1 3989
* 5 3989
= 8743 1
+ 52 52
+ 6430 6430
= 8746 1
+ 1 52
+ 5 6430
= 8749 8
refl 8748
law 8751
subst 8750 52 1 6434 8752
+ 1 6430
= 8746 8754
refl 8745
law 8756
subst 8755 52 1 6434 8757
subst 8747 8748 6402 8753 8758
spec 6440 51 6442
subst 8744 8745 6402 8759 8760
= 8697 59
refl 4120
law 8763
subst 8762 246 3989 4037 8764
subst 8741 8742 6402 8761 8765
subst 8740 4120 6402 8766 8764
mp 8735 8739 8767
mp 8706 8734 8768
= 8472 8471
imp 8770 89
all 8771
imp 8772 89
= 8712 1696
imp 8774 89
all 8775
imp 8776 89
imp 8489 8716
imp 8777 8778
* 127 246
+ 8780 1
= 8781 17
imp 8782 89
all 8783
imp 8784 89
= 8781 5
imp 8786 89
all 8787
imp 8788 89
imp 123 8789
imp 8785 8790
all 8791
spec 140 4120 2560
spec 8792 1045 8793
spec 8779 1045 8794
= 8712 69
imp 8796 89
all 8797
imp 8798 89
imp 1274 8799
imp 5667 8800
= 1529 163
imp 8802 89
all 8803
imp 8804 89
imp 123 8805
imp 5776 8806
all 8807
spec 172 1 2560
spec 171 1 8809
spec 8808 246 8810
spec 8801 127 8811
mp 107 8812 6174
= 51 127
imp 8814 89
spec 5038 127 5039
mp 447 8816 7490
= 127 51
subst 967 51 127 2560 5054
mp 8818 2560 8819
intro 8820
mp 8815 8817 8821
mp 1876 8813 8822
mp 8702 8795 8823
= 1045 1045
= 8471 1
imp 8826 8489
spec 125 1045 2560
spec 8827 1045 8828
refl 1045
law 8830
mp 8825 8829 8831
mp 8773 8824 8832
mp 8702 8769 8833
mp 8512 8696 8834
mp 8480 8507 8835
= 1045 5
spec 8827 5 8828
subst 1264 5 1045 2560 6201
mp 8837 8838 8839
mp 8476 8836 8840
mp 8347 8470 8841
intro 8842
mp 1046 8843 7421
intro 8844
mp 1044 8845 7432
intro 8846
mp 1049 8847 2560
mp 8341 2560 8848
intro 8849
gen 8850
mp 1051 7415 8851
intro 8852
dne 8853
mp 8260 2560 8854
intro 8855
* 142 6
+ 8857 1
= 8858 17
imp 8859 89
all 8860
imp 8861 89
= 7016 1
= 8016 1
imp 8864 8035
spec 125 7016 2560
spec 8865 1 8866
imp 2626 1246
imp 8868 89
imp 8869 89
imp 262 8870
imp 8871 89
imp 8872 89
all 8873
imp 8874 89
imp 8875 89
all 8876
imp 8877 89
imp 2656 1246
imp 8879 89
imp 8880 89
imp 262 8881
imp 8882 89
imp 8883 89
all 8884
imp 8885 89
imp 8886 89
all 8887
imp 8888 89
imp 8889 119
imp 2667 8890
imp 2674 1246
imp 8892 89
imp 8893 89
imp 262 8894
imp 8895 89
imp 8896 89
all 8897
imp 8898 89
imp 8899 89
all 8900
imp 8901 89
imp 8902 119
imp 2685 8903
all 8904
imp 2703 1069
imp 8906 89
imp 8907 89
imp 262 8908
imp 8909 89
imp 8910 89
all 8911
imp 8912 89
imp 8913 89
all 8914
imp 8915 89
imp 2714 119
imp 8916 8917
all 8918
all 8919
spec 1085 17 2560
spec 8920 51 8921
spec 8905 1 8922
spec 8891 17 8923
= 208 51
subst 8925 0 5 6630 5054
subst 7326 6 51 8926 2560
mp 8878 8924 8927
spec 1257 17 2560
mp 2650 8928 8929
subst 1275 1 17 8930 5072
subst 8864 17 1 8931 8045
mp 8863 8867 8932
subst 8862 0 5 6630 8933
mp 8260 2560 8934
intro 8935
mp 2333 8856 8936
intro 8937
dne 8938
mp 8260 2560 8939
intro 8940
* 5 386
+ 8942 1
= 8943 17
imp 8944 89
all 8945
imp 8946 89
* 0 183
+ 8948 1
= 8949 0
imp 8950 89
all 8951
imp 8952 89
* 0 386
+ 8954 1
= 8955 0
imp 8956 89
all 8957
imp 8958 89
= 8955 5
imp 8960 89
all 8961
imp 8962 89
imp 112 8963
imp 8959 8964
* 0 648
+ 8966 1
= 8967 17
imp 8968 89
all 8969
imp 8970 89
= 8967 5
imp 8972 89
all 8973
imp 8974 89
imp 123 8975
imp 8971 8976
all 8977
* 0 6
spec 140 8979 2560
spec 8978 0 8980
spec 8965 1 8981
= 8979 0
= 8948 1
imp 8984 8963
spec 125 8979 2560
spec 8985 0 8986
* 0 3996
spec 49 3996 2560
= 8948 48
= 183 1
= 25 42
spec 15 5 2560
spec 8992 51 8993
= 1 8439
= 8439 1
= 8448 208
add0 5
law 8998
refl 6101
law 9000
subst 8997 6100 5 8999 9001
addS 5 0
law 9003
subst 8996 6101 6 9002 9004
refl 6096
law 9006
subst 8995 6096 6 9005 9007
subst 8991 6096 3996 8994 9008
refl 8979
law 9010
subst 8990 6 3996 9009 9011
subst 8984 8988 0 8989 9012
mp 8983 8987 9013
mp 8953 8982 9014
mp 112 9015 8331
subst 8947 0 17 4382 9016
mp 8260 2560 9017
intro 9018
mp 1669 8941 9019
intro 9020
dne 9021
intro 9022
gen 9023
intro 9024
gen 9025
mp 8264 8335 9026
intro 9027
gen 9028
mp 1945 8254 9029
intro 9030
= 25 51
imp 9032 89
all 9033
imp 9034 89
= 0 0
imp 9035 9036
imp 1340 9036
imp 7285 1867
imp 9039 89
imp 9040 89
all 9041
imp 9042 89
imp 1215 89
imp 1669 9044
imp 1262 9045
imp 9046 89
imp 9043 9047
imp 9048 89
imp 9049 89
imp 9038 9050
imp 9051 89
imp 9052 89
imp 9037 9053
imp 9054 89
imp 9055 89
all 9056
imp 9057 89
imp 1281 9058
imp 2319 9036
imp 9060 89
imp 9059 9061
imp 9062 89
spec 1932 0 2560
dne 2798
intro 9065
mp 9059 2560 9066
intro 5047
mp 9060 9067 9068
intro 9069
mp 9063 9064 9070
intro 9071
mp 1934 2560 9072
intro 9073
imp 1925 89
all 9075
spec 1895 1 2560
spec 1894 5 9077
imp 1211 2102
imp 9079 89
imp 9080 89
all 9081
imp 9082 89
imp 9083 2111
imp 9084 89
imp 9085 89
imp 6751 9086
imp 9087 89
imp 9088 89
imp 1865 9089
imp 9090 89
imp 9091 89
all 9092
imp 9093 89
imp 1777 9094
imp 2124 206
imp 9096 89
imp 9095 9097
imp 9098 89
imp 9099 89
all 9100
imp 9101 89
spec 9100 1 2560
intro 2560
mp 1926 2560 9104
dne 2837
intro 9106
mp 1928 9105 9107
intro 9108
mp 1931 9103 9109
intro 9110
mp 9102 2560 9111
intro 9112
gen 9113
mp 9076 9078 9114
intro 9115
dne 9116
mp 1934 2560 9117
intro 9118
mp 2319 9074 9119
intro 9120
dne 9121
gen 9122
gen 9123
mp 1936 9031 9124
intro 9125
imp 2005 1360
imp 2714 1867
imp 9128 89
imp 9129 89
all 9130
imp 9131 89
imp 1669 2220
imp 2063 9133
imp 9134 89
imp 9132 9135
imp 9136 89
imp 9137 89
imp 1524 9138
imp 9139 89
imp 9140 89
imp 9127 9141
imp 9142 89
imp 9143 89
all 9144
imp 9145 89
imp 9146 89
all 9147
imp 9148 89
spec 1895 5 2560
spec 9149 1 9150
imp 2714 1904
imp 9152 89
imp 9153 89
all 9154
imp 9155 89
imp 1910 2220
imp 2063 9157
imp 9158 89
imp 9156 9159
imp 9160 89
imp 9161 89
imp 1902 9162
imp 9163 89
imp 9164 89
imp 9127 9165
imp 9166 89
imp 9167 89
all 9168
imp 9169 89
imp 9170 89
all 9171
imp 9172 89
imp 3046 1360
imp 7771 2102
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
imp 2108 3115
imp 3109 9180
imp 9181 89
imp 9179 9182
imp 9183 89
imp 9184 89
imp 6751 9185
imp 9186 89
imp 9187 89
imp 9174 9188
imp 9189 89
imp 9190 89
all 9191
imp 9192 89
imp 9193 89
all 9194
imp 9195 89
imp 2051 1904
imp 9197 89
imp 9198 89
all 9199
imp 9200 89
imp 9201 9159
imp 9202 89
imp 9203 89
imp 2007 9204
imp 9205 89
imp 9206 89
imp 2006 9207
imp 9208 89
imp 9209 89
all 9210
imp 9211 89
spec 9194 5 2560
spec 9210 1 2560
mp 1888 9214 2560
intro 9215
mp 9212 9213 9216
intro 9217
mp 9196 2560 9218
intro 9219
gen 9220
mp 1890 2560 9221
intro 9222
dne 9223
mp 9173 2560 9224
intro 9225
gen 9226
mp 1893 9151 9227
intro 9228
dne 9229
gen 9230
gen 9231
mp 1896 9126 9232
intro 9233
imp 466 9149
all 9235
all 9236
imp 4990 9149
imp 7771 1867
imp 9239 89
imp 9240 89
all 9241
imp 9242 89
imp 1669 3115
imp 3109 9244
imp 9245 89
imp 9243 9246
imp 9247 89
imp 9248 89
imp 1524 9249
imp 9250 89
imp 9251 89
imp 9174 9252
imp 9253 89
imp 9254 89
all 9255
imp 9256 89
imp 9257 89
all 9258
imp 9259 89
imp 466 9260
all 9261
spec 9262 208 2560
spec 9238 1 9263
mp 4986 9264 4994
gen 9265
intro 9266
all 9238
imp 9236 9268
all 9269
imp 5004 1894
all 9271
ind 9236
mp 9272 9273 5032
imp 1900 89
imp 1864 9036
imp 1360 9036
imp 5552 89
imp 6997 9278
imp 9279 89
imp 9280 89
all 9281
imp 9282 89
imp 2333 1877
imp 1876 9284
imp 9285 89
imp 9283 9286
imp 9287 89
imp 9288 89
imp 9277 9289
imp 9290 89
imp 9291 89
imp 9276 9292
imp 9293 89
imp 9294 89
all 9295
imp 9296 89
spec 9147 0 2560
imp 1900 9036
imp 206 9036
= 64 5
imp 9301 89
imp 7296 9302
imp 9303 89
imp 9304 89
all 9305
imp 9306 89
imp 207 1911
imp 1771 9308
imp 9309 89
imp 9307 9310
imp 9311 89
imp 9312 89
imp 9300 9313
imp 9314 89
imp 9315 89
imp 9299 9316
imp 9317 89
spec 9295 1 2560
mp 9299 2560 9068
mp 9300 2560 9068
imp 7274 306
imp 9322 89
imp 9323 89
imp 262 9324
imp 9325 89
imp 9326 89
all 9327
imp 9328 89
imp 9329 89
all 9330
imp 9331 89
imp 56 89
imp 9332 9333
imp 9334 89
spec 9305 51 2560
spec 317 17 2560
mp 9332 2560 9337
mp 56 9338 6115
intro 9339
mp 9335 9336 9340
intro 9341
mp 9307 2560 9342
intro 9104
mp 9309 9343 9344
intro 9345
mp 9312 9321 9346
intro 9347
mp 9315 9320 9348
intro 9349
mp 9318 9319 9350
intro 9351
mp 9297 9298 9352
intro 9353
mp 9149 2560 9354
intro 9355
imp 7771 1904
imp 9357 89
imp 9358 89
all 9359
imp 9360 89
imp 1910 3115
imp 3109 9362
imp 9363 89
imp 9361 9364
imp 9365 89
imp 9366 89
imp 1902 9367
imp 9368 89
imp 9369 89
imp 9174 9370
imp 9371 89
imp 9372 89
all 9373
imp 9374 89
imp 9375 89
all 9376
imp 9377 89
imp 4218 1867
imp 9379 89
imp 9380 89
all 9381
imp 9382 89
imp 1669 3224
imp 3217 9384
imp 9385 89
imp 9383 9386
imp 9387 89
imp 9388 89
imp 1524 9389
imp 9390 89
imp 9391 89
imp 4206 9392
imp 9393 89
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
all 9398
imp 9399 89
imp 510 9400
spec 9401 1 2560
= 6062 17
imp 9403 89
all 9404
imp 9405 89
spec 6083 5 6085
mp 6070 9407 6124
= 1570 17
imp 9409 89
all 9410
imp 9411 89
= 6062 1464
imp 9413 89
all 9414
imp 9415 89
= 6077 5693
imp 9417 89
all 9418
imp 9419 89
imp 8100 6081
imp 9420 9421
spec 6145 341 6146
spec 9422 5 9423
= 6077 1431
imp 9425 89
all 9426
imp 9427 89
imp 123 9428
imp 328 9429
imp 2063 9430
= 6077 7532
imp 9432 89
all 9433
imp 9434 89
imp 123 9435
imp 328 9436
imp 3109 9437
all 9438
spec 6164 127 6165
spec 9439 1 9440
spec 9431 1 9441
imp 1864 89
imp 8009 89
imp 9444 1569
spec 646 127 2560
spec 9445 51 9446
mp 9443 9447 2560
mp 1876 9442 9448
= 1466 0
mul0 127
law 9451
subst 9450 0 1 5159 9452
= 1 1464
refl 341
law 9455
subst 9454 341 5 2560 9456
subst 1576 341 0 9453 9457
mp 1360 2560 9458
intro 9459
mp 206 9460 5048
intro 9461
mp 4287 5045 9462
mp 332 9449 9463
mp 107 9464 6174
mp 9416 9424 9465
= 1464 1
imp 9467 8100
spec 125 341 2560
spec 9468 5 9469
mp 1405 9470 2560
mp 9412 9466 9471
mp 9406 9408 9472
mp 466 9402 9473
imp 4218 2102
imp 9475 89
imp 9476 89
all 9477
imp 9478 89
imp 2108 3224
imp 3217 9480
imp 9481 89
imp 9479 9482
imp 9483 89
imp 9484 89
imp 6751 9485
imp 9486 89
imp 9487 89
imp 4206 9488
imp 9489 89
imp 9490 89
all 9491
imp 9492 89
imp 9493 89
all 9494
imp 9495 89
imp 2172 1360
imp 4248 2209
imp 9498 89
imp 9499 89
all 9500
imp 9501 89
imp 2215 3372
imp 3365 9503
imp 9504 89
imp 9502 9505
imp 9506 89
imp 9507 89
imp 9497 9508
imp 9509 89
imp 9510 89
imp 4234 9511
imp 9512 89
imp 9513 89
all 9514
imp 9515 89
imp 9516 89
all 9517
imp 9518 89
imp 3447 1360
imp 2895 1360
imp 4600 2898
imp 9522 89
imp 9523 89
all 9524
imp 9525 89
imp 2904 3499
imp 3492 9527
imp 9528 89
imp 9526 9529
imp 9530 89
imp 9531 89
imp 9521 9532
imp 9533 89
imp 9534 89
imp 9520 9535
imp 9536 89
imp 9537 89
all 9538
imp 9539 89
imp 9540 89
all 9541
imp 9542 89
= 386 0
imp 3299 9544
imp 2172 9544
= 184 3179
imp 9547 89
all 9548
imp 9549 89
imp 9550 3323
all 9551
all 9552
s 1789
* 9554 5
s 9555
= 752 9556
imp 9557 89
all 9558
imp 9559 89
* 1 9556
+ 9561 127
= 17 9562
imp 9563 89
all 9564
imp 9565 89
imp 9566 89
imp 9560 9567
imp 9568 89
imp 9569 89
imp 9553 9570
imp 9571 89
imp 9572 89
imp 262 9573
imp 9574 89
imp 9575 89
all 9576
imp 9577 89
imp 9578 89
all 9579
imp 9580 89
imp 9581 2209
imp 9582 89
imp 9583 89
all 9584
imp 9585 89
imp 9586 9505
imp 9587 89
imp 9588 89
imp 9546 9589
imp 9590 89
imp 9591 89
imp 9545 9592
imp 9593 89
imp 9594 89
all 9595
imp 9596 89
spec 9541 183 2560
= 183 0
imp 3151 9599
imp 2088 9599
= 184 3073
imp 9602 89
all 9603
imp 9604 89
imp 9605 3175
all 9606
all 9607
s 876
* 9609 5
s 9610
= 752 9611
imp 9612 89
all 9613
imp 9614 89
* 1 9611
+ 9616 127
= 17 9617
imp 9618 89
all 9619
imp 9620 89
imp 9621 89
imp 9615 9622
imp 9623 89
imp 9624 89
imp 9608 9625
imp 9626 89
imp 9627 89
imp 262 9628
imp 9629 89
imp 9630 89
all 9631
imp 9632 89
imp 9633 89
all 9634
imp 9635 89
= 2052 282
imp 9637 89
imp 9636 9638
imp 9639 89
imp 9640 89
all 9641
imp 9642 89
imp 2108 7749
imp 3217 9644
imp 9645 89
imp 9643 9646
imp 9647 89
imp 9648 89
imp 9601 9649
imp 9650 89
imp 9651 89
imp 9600 9652
imp 9653 89
spec 9595 5 2560
mp 3151 2560 2560
intro 9656
dne 9657
intro 9658
mp 9600 2560 9659
mp 2088 2560 2560
intro 9661
dne 9662
intro 9663
mp 9601 2560 9664
imp 1793 3069
all 9666
all 9667
* 127 810
s 9669
+ 9670 1
= 9671 1799
imp 9672 89
all 9673
imp 9674 89
+ 1804 9669
= 17 9676
imp 9677 89
all 9678
imp 9679 89
imp 9680 89
imp 9675 9681
imp 9682 89
imp 9683 89
imp 9668 9684
imp 9685 89
imp 9686 89
imp 262 9687
imp 9688 89
imp 9689 89
all 9690
imp 9691 89
imp 9692 89
all 9693
imp 9694 89
* 1 599
* 9696 5
= 9697 142
imp 9698 89
imp 9695 9699
imp 9700 89
spec 9641 9696 2560
* 127 2008
s 9703
+ 9704 1
= 9705 9611
imp 9706 89
all 9707
imp 9708 89
+ 9616 9703
= 17 9710
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
imp 9709 9715
imp 9716 89
imp 9717 89
imp 9608 9718
imp 9719 89
imp 9720 89
imp 262 9721
imp 9722 89
imp 9723 89
all 9724
imp 9725 89
imp 9726 89
all 9727
imp 9728 89
imp 7098 9729
imp 770 3323
all 9731
all 9732
imp 9733 864
imp 9734 89
imp 9735 89
imp 262 9736
imp 9737 89
imp 9738 89
all 9739
imp 9740 89
imp 9741 89
all 9742
imp 9743 89
imp 880 3323
all 9745
all 9746
* 127 3053
s 9748
+ 9749 1
= 9750 889
imp 9751 89
all 9752
imp 9753 89
+ 894 9748
= 17 9755
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
imp 9754 9760
imp 9761 89
imp 9762 89
imp 9747 9763
imp 9764 89
imp 9765 89
imp 262 9766
imp 9767 89
imp 9768 89
all 9769
imp 9770 89
imp 9771 89
all 9772
imp 9773 89
imp 9744 9774
all 9775
spec 917 599 2560
spec 9776 17 9777
spec 9730 1 9778
mp 7771 9779 2560
mp 9695 2560 9780
* 845 17
= 9782 1
* 599 64
* 606 3790
= 9785 1
* 599 127
= 9785 3219
refl 9784
law 9789
subst 9788 64 127 2560 9790
subst 9786 9787 142 2560 9791
* 1 924
= 1 9785
* 1 7532
* 5 8668
= 9796 59
* 1 606
= 3219 9798
spec 66 599 2560
spec 9799 5 9800
refl 9795
law 9802
subst 9797 7532 924 9801 9803
* 845 1
* 5 3219
= 9805 9806
spec 86 1 2560
spec 85 599 9808
spec 9807 5 9809
* 3110 5
* 7560 17
= 9812 2052
spec 9799 1 9800
refl 9811
law 9815
subst 9813 3110 9696 9814 9816
= 1 9812
* 7560 1
* 606 59
= 9819 9820
* 7587 1
* 777 59
= 9822 9823
all 9824
spec 86 599 2560
spec 9825 1 9826
spec 9821 5 9827
subst 9818 9811 9784 9828 9816
subst 9786 9811 9697 9817 9829
subst 9786 9697 9795 9810 9830
subst 9786 9795 9793 9804 9831
subst 9794 9784 9793 9832 9790
subst 9783 9795 9793 9804 9810
subst 9783 9793 9784 9833 9834
subst 9783 9784 142 9792 9835
mp 9698 9781 9836
intro 9837
mp 9701 9702 9838
intro 9839
mp 9643 2560 9840
mp 3217 2560 2560
= 282 1
= 3219 0
refl 127
law 9845
subst 2164 127 0 2560 9846
mul0 599
law 9848
subst 9844 0 127 9847 9849
* 606 142
= 1 9851
refl 9787
law 9853
subst 9852 9787 142 2560 9854
subst 9843 9787 0 9850 9855
mp 2088 2560 9856
intro 9857
mp 1910 9842 9858
intro 9859
intro 9860
mp 9645 9841 9861
intro 9862
mp 9648 9665 9863
intro 9864
mp 9651 9660 9865
intro 9866
mp 9654 9655 9867
intro 9868
mp 9597 9598 9869
intro 9870
intro 9871
mp 1866 2560 2560
intro 9873
intro 9874
mp 9239 2560 9875
intro 9876
dne 9877
mp 1866 9872 9878
intro 9879
mp 7771 2560 2560
intro 9881
intro 9882
mp 9239 2560 9883
intro 9884
dne 9885
mp 7771 9880 9886
intro 9887
mp 9240 9888 2560
mp 9543 2560 9889
intro 9890
gen 9891
mp 9242 2560 9892
intro 9893
dne 9894
intro 9895
mp 9245 2560 2560
intro 9897
intro 9898
mp 9247 2560 9899
intro 9900
dne 9901
mp 9245 9896 9902
intro 9903
mp 9243 2560 2560
intro 9905
intro 9906
mp 9247 2560 9907
intro 9908
dne 9909
mp 9243 9904 9910
intro 9911
mp 9248 2560 2560
intro 9913
intro 9914
mp 9250 2560 9915
intro 9916
dne 9917
mp 9248 9912 9918
intro 9919
mp 9250 2560 4948
intro 9921
dne 9922
mp 1524 9920 9923
intro 9924
mp 9251 2560 2560
intro 9926
intro 9927
mp 9253 2560 9928
intro 9929
dne 9930
mp 9251 9925 9931
intro 9932
mp 9174 2560 2560
intro 9934
intro 9935
mp 9253 2560 9936
intro 9937
dne 9938
mp 9174 9933 9939
intro 9940
mp 9254 9941 2560
mp 9519 2560 9942
intro 9943
gen 9944
mp 9256 2560 9945
intro 9946
dne 9947
mp 9496 2560 9948
intro 9949
gen 9950
mp 9259 9474 9951
intro 9952
dne 9953
mp 9378 2560 9954
intro 9955
gen 9956
mp 1407 2560 9957
intro 9958
dne 9959
mp 9149 2560 9960
intro 9961
mp 1911 9356 9962
intro 9963
dne 9964
mp 9149 2560 9965
intro 9966
mp 206 2560 2560
intro 9968
dne 9969
intro 9970
intro 9971
mp 9309 9343 9972
intro 9973
mp 9312 9321 9974
intro 9975
mp 9315 9320 9976
intro 9977
mp 9318 9319 9978
intro 9979
mp 9297 9298 9980
intro 9981
mp 9149 2560 9982
intro 9983
mp 207 9967 9984
intro 9985
dne 9986
mp 9149 2560 9987
intro 9988
imp 722 1274
imp 1876 9990
spec 4184 17 4185
spec 9991 51 9992
mp 1771 9993 2560
mp 1900 9994 2560
mp 4180 4181 9995
intro 9996
dne 9997
intro 9998
intro 9999
mp 9309 9343 10000
intro 10001
mp 9312 9321 10002
intro 10003
mp 9315 9320 10004
intro 10005
mp 9318 9319 10006
intro 10007
mp 9297 9298 10008
intro 10009
mp 9149 2560 10010
intro 10011
mp 9275 9989 10012
intro 10013
dne 10014
intro 10015
imp 1528 9400
spec 10017 1 2560
mp 510 10018 5187
intro 10019
gen 10020
mp 9262 10016 10021
intro 10022
gen 10023
intro 10024
gen 10025
mp 9270 9274 10026
mp 9237 9267 10027
gen 10028
mp 1896 9234 10029
intro 10030
= 1849 5953
imp 10032 89
all 10033
imp 10034 89
* 650 127
= 1127 10036
imp 10037 89
all 10038
imp 10039 89
+ 10036 1
= 10041 5
imp 10042 89
all 10043
imp 10044 89
= 1127 5
imp 10046 89
all 10047
imp 10048 89
imp 10045 10049
imp 10040 10050
* 599 142
s 10052
+ 10053 1
= 10054 17
imp 10055 89
all 10056
imp 10057 89
= 10054 5
imp 10059 89
all 10060
imp 10061 89
imp 123 10062
imp 10058 10063
all 10064
s 163
spec 140 10066 2560
spec 10065 1950 10067
spec 10051 70 10068
+ 161 51
+ 10070 1
= 10071 5953
imp 10072 89
all 10073
imp 10074 89
= 1849 10070
imp 10076 89
all 10077
imp 10078 89
+ 1125 51
= 1127 10080
imp 10081 89
all 10082
imp 10083 89
+ 10080 1
= 10085 5
imp 10086 89
all 10087
imp 10088 89
imp 10089 10049
imp 10084 10090
+ 163 51
spec 10065 10092 10067
spec 10091 1950 10093
= 10066 10092
= 1848 1
imp 10096 10049
spec 125 10066 2560
spec 10097 10092 10098
+ 51 1825
= 1 10070
= 10070 1
+ 1825 51
+ 1701 1
+ 1 1701
= 10104 10105
spec 15 1825 2560
spec 10106 51 10107
= 10070 4042
refl 10092
law 10110
subst 10109 163 1825 4406 10111
subst 10102 10103 10100 10108 10112
subst 10101 10092 10100 10113 10111
s 1825
+ 1701 51
= 1 10116
= 10116 1
+ 1825 0
s 10119
+ 1701 0
s 10121
= 10122 208
add0 1825
law 10124
refl 10120
law 10126
subst 10123 10119 1825 10125 10127
addS 1825 0
law 10129
subst 10118 10120 10115 10128 10130
refl 10103
law 10132
subst 10117 10103 10115 10131 10133
= 1848 208
refl 10066
law 10136
subst 10135 163 1825 4406 10137
subst 10096 10115 10103 10134 10138
subst 10096 10103 10100 10108 10139
subst 10096 10100 10092 10114 10140
mp 10095 10099 10141
mp 10079 10094 10142
+ 161 17
+ 10144 1
= 10145 5953
imp 10146 89
all 10147
imp 10148 89
= 10071 10144
imp 10150 89
all 10151
imp 10152 89
+ 1125 127
= 10085 10154
imp 10155 89
all 10156
imp 10157 89
+ 10154 1
= 10159 5
imp 10160 89
all 10161
imp 10162 89
imp 10163 10089
imp 10158 10164
+ 10052 51
+ 10166 1
= 10167 17
imp 10168 89
all 10169
imp 10170 89
= 10167 5
imp 10172 89
all 10173
imp 10174 89
imp 123 10175
imp 10171 10176
all 10177
+ 163 5
spec 140 10092 2560
spec 10178 10179 10180
spec 10165 1950 10181
= 162 161
imp 10183 89
all 10184
imp 10185 89
= 7508 1125
imp 10187 89
all 10188
imp 10189 89
+ 1125 5
= 10085 10191
imp 10192 89
all 10193
imp 10194 89
imp 332 10195
imp 10190 10196
+ 10052 1
= 10198 10052
imp 10199 89
all 10200
imp 10201 89
+ 10052 17
+ 10203 1
+ 10052 5
= 10204 10205
imp 10206 89
all 10207
imp 10208 89
imp 123 10209
imp 10202 10210
all 10211
* 606 282
+ 10213 1
= 10214 127
imp 10215 89
all 10216
imp 10217 89
+ 10213 17
+ 10219 1
= 10220 150
imp 10221 89
all 10222
imp 10223 89
imp 123 10224
imp 10218 10225
all 10226
all 10227
spec 159 163 2560
spec 10228 163 10229
spec 10212 51 10230
spec 10197 5 10231
spec 107 163 2560
mp 10186 10232 10233
mp 328 10234 2560
mp 10153 10182 10235
= 10179 1950
= 10144 1
imp 10238 10163
spec 125 10179 2560
spec 10239 1950 10240
+ 5 1825
= 1 5953
= 5953 1
* 8402 5
+ 51 142
* 10246 17
= 10247 1
+ 248 163
+ 6071 161
= 10250 1
+ 5 163
+ 17 161
= 10253 25
refl 10252
law 10255
subst 10254 163 1825 4406 10256
+ 1 161
= 10250 10258
refl 10249
law 10260
subst 10259 248 5 8172 10261
subst 10251 10252 10242 10257 10262
* 10246 1
+ 55 1466
= 10264 10265
spec 4109 127 4110
spec 10266 5 10267
subst 10248 10249 10242 10263 10268
= 5953 2052
= 648 1
spec 8406 51 8407
+ 142 51
= 1 10273
= 10273 1
+ 142 0
s 10276
= 10277 208
add0 127
law 10279
refl 8450
law 10281
subst 10278 8449 127 10280 10282
addS 127 0
law 10284
subst 10275 8450 386 10283 10285
refl 8444
law 10287
subst 10274 8444 386 10286 10288
subst 10271 8444 8402 10272 10289
refl 1950
law 10291
subst 10270 386 8402 10290 10292
subst 10244 10245 10242 10269 10293
subst 10243 1950 10242 10294 10292
+ 1825 5
spec 10106 5 10107
= 10144 42
refl 10179
law 10299
subst 10298 163 1825 4406 10300
subst 10238 10296 10242 10297 10301
subst 10238 10242 1950 10295 10302
mp 10237 10241 10303
mp 10149 10236 10304
mp 10075 10143 10305
mp 10035 10069 10306
= 1949 142
imp 10308 89
all 10309
imp 10310 89
= 10041 1464
imp 10312 89
all 10313
imp 10314 89
imp 136 10315
imp 10311 10316
= 2268 282
imp 10318 89
all 10319
imp 10320 89
= 5404 1431
imp 10322 89
all 10323
imp 10324 89
imp 123 10325
imp 10321 10326
all 10327
= 2943 127
imp 10329 89
all 10330
imp 10331 89
* 1789 17
+ 10333 1
= 10334 163
imp 10335 89
all 10336
imp 10337 89
imp 123 10338
imp 10332 10339
all 10340
all 10341
spec 172 386 2560
spec 10342 17 10343
spec 10328 5 10344
spec 10317 1 10345
mp 1847 10346 2560
mp 123 10347 2560
mp 5958 10307 10348
intro 10349
intro 10350
intro 10351
gen 10352
gen 10353
gen 10354
gen 10355
mp 1860 10031 10356
intro 10357
imp 994 1837
all 10359
imp 1839 10360
all 10361
imp 1408 345
imp 966 10363
all 10364
ind 1839
subst 1274 17 51 2560 5522
mp 4180 4181 10367
intro 10368
= 341 51
imp 10370 89
all 10371
imp 10372 89
spec 1309 17 2560
subst 1836 1 51 7373 2560
mp 10373 10374 10375
mp 2893 10369 10376
intro 10377
dne 10378
intro 10379
intro 10380
gen 10381
mp 10365 10366 10382
imp 1044 89
all 10384
imp 1116 89
all 10386
imp 10387 89
spec 922 17 2560
spec 10388 5 10389
= 1433 142
imp 10391 89
all 10392
imp 10393 89
imp 10394 89
= 1433 8471
imp 10396 89
all 10397
imp 10398 89
imp 2220 10394
imp 10399 10400
imp 10400 10399
imp 10402 89
imp 10401 10403
= 3110 69
imp 10405 89
all 10406
imp 10407 89
imp 4419 3114
imp 10408 10409
imp 10409 10408
imp 10411 89
imp 10410 10412
imp 10413 89
imp 3146 10414
= 3219 69
imp 10416 89
all 10417
imp 10418 89
imp 7749 3223
imp 10419 10420
imp 10420 10419
imp 10422 89
imp 10421 10423
imp 10424 89
imp 3294 10425
all 10426
spec 1787 142 2560
spec 10427 1 10428
spec 10415 127 10429
mp 3041 10430 2560
mp 10401 2560 2560
intro 10432
intro 10433
mp 10404 10431 10434
intro 10435
dne 10436
= 649 1799
imp 10438 89
all 10439
imp 10440 89
+ 1804 142
= 17 10442
imp 10443 89
all 10444
imp 10445 89
imp 10446 89
imp 10441 10447
imp 10448 89
imp 10449 89
imp 1796 10450
imp 10451 89
imp 10452 89
imp 262 10453
imp 10454 89
imp 10455 89
all 10456
imp 10457 89
imp 10458 89
all 10459
imp 10460 89
imp 9605 1102
all 10462
all 10463
imp 10464 9625
imp 10465 89
imp 10466 89
imp 262 10467
imp 10468 89
imp 10469 89
all 10470
imp 10471 89
imp 10472 89
all 10473
imp 10474 89
= 1 8471
imp 10475 10476
imp 1197 10477
imp 9550 2024
all 10479
all 10480
imp 10481 9570
imp 10482 89
imp 10483 89
imp 262 10484
imp 10485 89
imp 10486 89
all 10487
imp 10488 89
imp 10489 89
all 10490
imp 10491 89
= 1 283
imp 10492 10493
imp 3830 10494
all 10495
imp 9668 1813
imp 10497 89
imp 10498 89
imp 262 10499
imp 10500 89
imp 10501 89
all 10502
imp 10503 89
imp 10504 89
all 10505
imp 10506 89
= 1 924
imp 10507 10508
imp 3896 10509
all 10510
all 10511
spec 1831 127 2560
spec 10512 17 10513
spec 10496 1 10514
spec 10478 5 10515
mp 1044 10516 2560
mp 10461 10517 2560
subst 3114 5 1045 10518 2560
mp 10399 10437 10519
= 3110 282
imp 10521 89
all 10522
imp 10523 89
imp 3114 10524
imp 2100 10525
spec 10526 1 2560
mp 1044 10527 2560
mp 2219 10528 2560
mp 10394 2560 10529
intro 10530
mp 2220 10520 10531
mp 10394 2560 10532
intro 10533
mp 10394 2560 2560
intro 10535
mp 10395 10534 10536
intro 10537
dne 10538
mp 10394 2560 10539
intro 10540
gen 10541
mp 10385 10390 10542
intro 10543
dne 10544
intro 10545
intro 10546
gen 10547
intro 10548
gen 10549
mp 10362 10383 10550
intro 10551
gen 10552
gen 10553
mp 1843 10358 10554
intro 10555
* 142 599
s 10557
+ 10558 1
= 10559 1799
imp 10560 89
all 10561
imp 10562 89
+ 1804 10557
= 17 10564
imp 10565 89
all 10566
imp 10567 89
imp 10568 89
imp 10563 10569
imp 10570 89
imp 10571 89
imp 1796 10572
imp 10573 89
imp 10574 89
imp 262 10575
imp 10576 89
imp 10577 89
all 10578
imp 10579 89
imp 10580 89
all 10581
imp 10582 89
= 649 9611
imp 10584 89
all 10585
imp 10586 89
+ 9616 142
= 17 10588
imp 10589 89
all 10590
imp 10591 89
imp 10592 89
imp 10587 10593
imp 10594 89
imp 10595 89
imp 10464 10596
imp 10597 89
imp 10598 89
imp 262 10599
imp 10600 89
imp 10601 89
all 10602
imp 10603 89
imp 10604 89
all 10605
imp 10606 89
imp 10475 119
imp 10607 10608
= 649 9556
imp 10610 89
all 10611
imp 10612 89
+ 9561 142
= 17 10614
imp 10615 89
all 10616
imp 10617 89
imp 10618 89
imp 10613 10619
imp 10620 89
imp 10621 89
imp 10481 10622
imp 10623 89
imp 10624 89
imp 262 10625
imp 10626 89
imp 10627 89
all 10628
imp 10629 89
imp 10630 89
all 10631
imp 10632 89
imp 10492 119
imp 10633 10634
all 10635
imp 7771 119
imp 3896 10637
all 10638
all 10639
spec 1085 127 2560
spec 10640 183 10641
spec 10636 1 10642
spec 10609 1825 10643
mp 1824 10644 2560
* 127 606
s 10646
+ 10647 1
= 10648 9611
imp 10649 89
all 10650
imp 10651 89
+ 9616 10646
= 17 10653
imp 10654 89
all 10655
imp 10656 89
imp 10657 89
imp 10652 10658
imp 10659 89
imp 10660 89
imp 10464 10661
imp 10662 89
imp 10663 89
imp 262 10664
imp 10665 89
imp 10666 89
all 10667
imp 10668 89
imp 10669 89
all 10670
imp 10671 89
imp 2100 10672
imp 880 2024
all 10674
all 10675
* 127 777
s 10677
+ 10678 1
= 10679 889
imp 10680 89
all 10681
imp 10682 89
+ 894 10677
= 17 10684
imp 10685 89
all 10686
imp 10687 89
imp 10688 89
imp 10683 10689
imp 10690 89
imp 10691 89
imp 10676 10692
imp 10693 89
imp 10694 89
imp 262 10695
imp 10696 89
imp 10697 89
all 10698
imp 10699 89
imp 10700 89
all 10701
imp 10702 89
imp 6939 10703
all 10704
spec 917 127 2560
spec 10705 17 10706
spec 10673 5 10707
mp 1080 10708 2560
mp 10583 10645 10709
intro 10710
intro 10711
gen 10712
gen 10713
gen 10714
gen 10715
mp 1832 10556 10716
intro 10717
imp 349 1408
imp 1408 349
imp 10720 89
imp 10719 10721
imp 584 1740
all 10723
imp 455 967
imp 371 10725
all 10726
= 59 161
imp 10728 89
all 10729
imp 10730 89
imp 10731 371
imp 371 10731
imp 10733 89
imp 10732 10734
imp 10735 89
imp 10727 10736
all 10737
spec 1766 5 2560
spec 10738 1 10739
spec 1764 17 10740
mp 2167 2560 2560
intro 10742
intro 10743
mp 2169 2560 10744
intro 10745
dne 10746
spec 2166 1 10747
mp 584 10748 2560
mp 1263 10749 2560
subst 584 1 127 10750 2560
mp 1491 2560 10751
intro 10752
dne 10753
intro 10754
intro 10755
gen 10756
mp 10724 10741 10757
mp 10719 2560 2560
intro 10759
intro 10760
mp 10722 10758 10761
intro 10762
dne 10763
mp 349 10764 2560
intro 10765
intro 10766
mp 1780 2560 10767
= 1466 17
imp 10769 89
all 10770
imp 10771 89
= 1466 69
imp 10773 89
all 10774
imp 10775 89
imp 10772 10776
= 1433 69
imp 10778 89
all 10779
imp 10780 89
imp 2067 10781
all 10782
spec 352 17 2560
spec 10783 1 10784
spec 10777 5 10785
mp 1778 2560 2560
mp 1408 10786 10787
subst 1836 64 59 3944 10788
mp 349 2560 10789
intro 10790
= 1466 163
imp 10792 89
all 10793
imp 10794 89
imp 1491 10795
spec 10783 5 10784
spec 10796 1 10797
mp 345 10798 2560
mp 349 2560 10799
intro 10800
mp 1778 10791 10801
intro 10802
dne 10803
intro 10804
mp 1781 10768 10805
intro 10806
intro 10807
gen 10808
gen 10809
gen 10810
mp 1788 10718 10811
intro 10812
imp 1710 371
imp 371 1710
imp 10815 89
imp 10814 10816
= 59 4399
imp 10818 89
all 10819
imp 10820 89
imp 10821 503
imp 503 10821
imp 10823 89
imp 10822 10824
imp 10825 89
imp 10727 10826
imp 10731 584
imp 584 10731
imp 10829 89
imp 10828 10830
imp 10831 89
imp 1742 10832
all 10833
spec 1754 5 2560
spec 10834 17 10835
spec 10827 1 10836
mp 1758 10837 2560
mp 10814 2560 2560
intro 10839
intro 10840
mp 10817 10838 10841
intro 10842
dne 10843
spec 7234 5 7235
subst 1215 69 3790 10845 2560
mp 1710 10844 10846
intro 10847
mp 1759 2560 10848
= 1 436
subst 10850 69 3790 10845 8091
= 70 163
imp 10852 89
all 10853
imp 10854 89
imp 2586 10855
spec 352 1 2560
spec 351 5 10857
spec 10856 17 10858
mp 371 10859 2560
subst 1215 3790 69 10851 10860
intro 10861
mp 1760 10849 10862
intro 10863
intro 10864
gen 10865
gen 10866
gen 10867
mp 1767 10813 10868
intro 10869
= 59 163
imp 10871 89
all 10872
imp 10873 89
imp 503 1308
imp 371 10875
all 10876
imp 10877 89
imp 1727 10878
imp 10879 89
imp 10880 89
imp 97 10881
imp 10882 89
= 55 127
imp 10884 89
all 10885
imp 10886 89
imp 584 1308
imp 503 10888
all 10889
imp 10890 89
imp 10887 10891
imp 10892 89
imp 10893 89
imp 1727 10894
imp 10895 89
= 59 1560
imp 10897 89
all 10898
imp 10899 89
= 59 8026
imp 10901 89
all 10902
imp 10903 89
imp 10900 10904
imp 10731 10905
imp 10896 10906
= 55 142
imp 10908 89
all 10909
imp 10910 89
imp 455 1308
imp 584 10912
all 10913
imp 10914 89
imp 10911 10915
imp 10916 89
imp 10917 89
imp 10887 10918
imp 10919 89
= 59 7016
imp 10921 89
all 10922
imp 10923 89
imp 1705 10924
imp 1710 10925
imp 10920 10926
all 10927
imp 1686 584
imp 455 10929
all 10930
imp 10931 89
imp 1678 10932
imp 10933 89
imp 10934 89
imp 1682 10935
imp 10936 89
imp 1700 1710
imp 1705 10938
imp 10937 10939
all 10940
all 10941
spec 1717 1 2560
spec 1716 5 10943
spec 10942 51 10944
spec 10928 17 10945
spec 10907 1 10946
spec 1738 1 2560
spec 1737 5 10948
mp 1742 10949 2560
mp 10883 10947 10950
= 2052 70
spec 10872 17 2560
mp 10952 10953 7239
intro 10954
mp 10874 10951 10955
mp 1746 10956 2560
subst 1215 7016 17 8045 10957
intro 10958
mp 1747 2560 10959
= 70 1464
imp 10961 89
all 10962
imp 10963 89
imp 2774 10964
spec 351 17 10857
spec 10965 5 10966
mp 503 10967 2560
intro 10968
mp 1748 10960 10969
intro 10970
intro 10971
gen 10972
gen 10973
gen 10974
mp 1755 10870 10975
intro 10976
spec 97 5 2560
mp 1727 2560 10978
spec 97 1 2560
mp 97 2560 10980
spec 1719 1 2560
spec 1283 51 10982
spec 10723 1 2560
mp 503 10984 2560
mp 371 10985 2560
mp 967 10983 10986
intro 10987
intro 10988
gen 10989
mp 1730 10981 10990
intro 10991
mp 1733 10979 10992
intro 10993
intro 10994
gen 10995
gen 10996
mp 1739 10977 10997
intro 10998
spec 92 5 2560
subst 1408 5 1 2560 11000
intro 11001
gen 11002
gen 11003
mp 1720 10999 11004
intro 11005
* 127 599
= 59 11007
imp 11008 89
all 11009
imp 11010 89
= 59 884
imp 11012 89
all 11013
imp 11014 89
* 142 606
= 59 11016
imp 11017 89
all 11018
imp 11019 89
= 59 10557
imp 11021 89
all 11022
imp 11023 89
imp 11024 371
imp 11020 11025
all 11026
imp 11027 89
imp 11015 11028
imp 11029 89
imp 11030 89
imp 11011 11031
imp 11032 89
imp 11033 89
all 11034
* 282 777
= 59 11036
imp 11037 89
all 11038
imp 11039 89
imp 11040 1379
all 11041
imp 11042 89
imp 371 11043
imp 11044 89
imp 11045 89
imp 11020 11046
imp 11047 89
imp 11048 89
all 11049
imp 11050 89
spec 1653 8471 2560
spec 11051 1825 11052
= 70 4399
imp 11054 89
all 11055
imp 11056 89
= 341 884
imp 11058 89
all 11059
imp 11060 89
= 341 11007
imp 11062 89
all 11063
imp 11064 89
mp 11030 2560 2560
intro 11066
intro 11067
mp 11032 2560 11068
intro 11069
dne 11070
mp 11027 2560 2560
intro 11072
intro 11073
mp 11029 11071 11074
intro 11075
dne 11076
spec 11026 17 11077
= 1696 1696
spec 11063 282 2560
refl 1696
law 11081
mp 11079 11080 11082
intro 11083
mp 11065 11078 11084
= 1701 1701
spec 11059 142 2560
refl 1701
law 11088
mp 11086 11087 11089
intro 11090
mp 11061 11085 11091
* 142 282
= 341 11093
imp 11094 89
all 11095
imp 11096 89
= 70 11093
imp 11098 89
all 11099
imp 11100 89
imp 1408 1836
imp 1491 11102
imp 1215 2219
imp 2067 11104
all 11105
spec 1658 17 2560
spec 11106 5 11107
spec 11103 4399 11108
= 341 10557
imp 11110 89
all 11111
imp 11112 89
= 341 11016
imp 11114 89
all 11115
imp 11116 89
* 282 606
= 59 11118
imp 11119 89
all 11120
imp 11121 89
imp 11122 503
imp 11040 11123
= 70 10557
imp 11125 89
all 11126
imp 11127 89
all 11124
imp 11129 89
imp 11128 11130
= 70 11016
imp 11132 89
all 11133
imp 11134 89
imp 11131 89
imp 11136 89
imp 11135 11137
mp 11136 2560 2560
intro 11139
intro 11140
mp 11138 2560 11141
intro 11142
dne 11143
mp 11129 2560 2560
intro 11145
intro 11146
mp 11131 11144 11147
intro 11148
dne 11149
spec 11124 17 11150
mp 11117 11151 2560
mp 11113 11152 2560
mp 345 11109 11153
* 282 599
= 59 11155
imp 11156 89
all 11157
imp 11158 89
* 5693 1
= 11160 1431
imp 11161 89
all 11162
imp 11163 89
imp 1215 11164
* 5802 1
= 11166 7532
imp 11167 89
all 11168
imp 11169 89
imp 1215 11170
all 11171
spec 1667 127 2560
spec 11172 1 11173
spec 11165 142 11174
imp 3139 1686
imp 3287 11176
= 1433 599
imp 11178 89
all 11179
imp 11180 89
all 11177
imp 11182 89
imp 11181 11183
= 1433 606
imp 11185 89
all 11186
imp 11187 89
imp 11184 89
imp 11189 89
imp 11188 11190
mp 11189 2560 2560
intro 11192
intro 11193
mp 11191 2560 11194
intro 11195
dne 11196
mp 11182 2560 2560
intro 11198
intro 11199
mp 11184 11197 11200
intro 11201
dne 11202
spec 11177 1 11203
* 1464 1
= 11205 11016
imp 11206 89
all 11207
imp 11208 89
imp 11164 1215
imp 2108 11210
imp 11170 1215
imp 2215 11212
all 11213
spec 1673 127 2560
spec 11214 1 11215
spec 11211 599 11216
mp 1910 11217 2560
mp 11135 2560 2560
intro 11219
intro 11220
mp 11138 2560 11221
intro 11222
dne 11223
subst 11040 5 341 9457 11224
mp 11209 11218 11225
mp 3139 11204 11226
= 11205 10557
imp 11228 89
all 11229
imp 11230 89
spec 11211 282 11216
mp 1910 11232 2560
mp 11128 2560 2560
intro 11234
intro 11235
mp 11131 11144 11236
intro 11237
dne 11238
subst 11122 5 341 9457 11239
mp 11231 11233 11240
mp 1686 11227 11241
mp 455 11175 11242
subst 11159 341 5 2560 11243
mp 11101 11154 11244
mp 11097 2560 11245
intro 11246
gen 11247
mp 1407 11092 11248
intro 11249
dne 11250
mp 11057 2560 11251
intro 11252
gen 11253
mp 11035 11053 11254
intro 11255
dne 11256
mp 1710 2560 11257
intro 11258
= 1 1706
= 1045 0
spec 49 17 2560
subst 11261 0 5 6630 11262
refl 3790
law 11264
subst 11260 3790 0 11263 11265
spec 102 1 2560
subst 1215 0 3790 11266 11267
mp 1710 2560 11268
intro 11269
mp 2333 11259 11270
intro 11271
dne 11272
intro 11273
intro 11274
intro 11275
gen 11276
gen 11277
gen 11278
gen 11279
gen 11280
mp 1718 11006 11281
intro 11282
spec 343 1 2560
= 142 208
imp 11285 89
all 11286
spec 213 127 2560
mp 1910 11288 2560
= 163 17
* 163 208
= 11291 235
* 161 208
= 11293 4386
= 161 127
imp 11294 11295
* 1125 208
= 11297 236
= 1125 5
imp 11298 11299
all 11300
spec 244 163 2560
spec 11301 17 11302
spec 11296 1 11303
* 161 1
= 11305 341
* 161 282
= 11307 1
* 1560 5
* 7502 17
= 11310 1
= 1433 7402
spec 66 142 2560
spec 11312 17 11313
subst 11311 161 1701 11314 2560
* 5 4399
= 1 11310
* 4399 5
* 11093 17
= 11319 1
* 127 8471
* 142 1696
= 11322 1
* 1825 142
* 1701 1
* 17 1466
= 11325 11326
* 163 1
* 127 59
= 11328 11329
all 11330
spec 86 5 2560
spec 11331 127 11332
spec 11327 142 11333
* 163 142
= 11307 7402
refl 11335
law 11337
subst 11336 163 1825 4406 11338
= 1 11307
* 142 70
= 11305 11341
* 1431 1
* 282 59
= 11343 11344
all 11345
spec 86 127 2560
spec 11346 5 11347
spec 11342 142 11348
subst 11340 11335 11321 11349 11338
subst 11323 11335 11324 11339 11350
subst 11323 11324 11316 11334 11351
* 127 1464
* 142 5693
= 11354 1466
spec 11312 5 11313
refl 11353
law 11357
subst 11355 1464 8471 11356 11358
* 11093 1
* 142 1433
= 11360 11361
spec 11346 142 11347
spec 11362 5 11363
subst 11320 11353 11321 11359 11364
subst 11320 11321 11316 11352 11365
= 11310 2052
spec 11312 127 11313
refl 11309
law 11369
subst 11367 1560 4399 11368 11370
subst 11311 11318 11316 11366 11371
subst 11317 11309 11316 11372 11370
subst 11308 11324 11316 11334 11339
subst 11308 11316 11309 11373 11374
subst 11308 11309 1701 11315 11375
subst 11306 142 208 2560 11376
mp 11292 11304 11377
mp 11290 2560 11378
intro 11379
gen 11380
mp 11287 11289 11381
intro 11382
dne 11383
mp 1212 11284 11384
intro 11385
mp 345 2560 11386
intro 11387
gen 11388
mp 1663 2560 11389
intro 11390
dne 11391
intro 11392
intro 11393
gen 11394
gen 11395
gen 11396
mp 1674 11283 11397
intro 11398
* 1560 1
= 11400 161
imp 11401 89
all 11402
imp 11403 89
spec 11402 1 2560
= 11309 1
* 127 70
* 142 163
= 11408 1466
refl 11407
law 11410
subst 11409 70 5 2560 11411
* 1 1706
= 1 11408
= 11408 1
* 127 2052
* 142 1825
= 11417 1
* 1 436
* 5 1560
= 11420 59
refl 11419
law 11422
subst 11421 436 1706 4885 11423
* 1045 17
* 8471 1
* 5 1466
= 11426 11427
spec 85 127 9808
spec 11428 17 11429
* 341 17
* 1464 127
= 11432 1045
spec 4404 1 4405
refl 11431
law 11435
subst 11433 341 1045 11434 11436
= 1 11432
* 142 59
= 11205 11439
spec 11346 1 11347
spec 11440 17 11441
subst 11438 11431 11416 11442 11436
subst 11418 11431 11425 11437 11443
subst 11418 11425 11419 11430 11444
subst 11418 11419 11413 11424 11445
subst 11409 70 2052 7236 11411
subst 11415 11416 11413 11446 11447
subst 11414 11407 11413 11448 11411
* 1706 1
= 11318 1
* 17 1045
= 11321 1
* 2052 127
* 1825 1
* 5 341
= 11455 11456
spec 85 17 9808
spec 11457 127 11458
* 70 127
= 11335 4403
refl 11460
law 11462
subst 11461 70 2052 7236 11463
= 1 11335
all 11440
spec 86 17 2560
spec 11466 1 11467
spec 11330 127 11468
subst 11465 11460 11452 11469 11463
subst 11453 11460 11454 11464 11470
subst 11453 11454 11413 11459 11471
* 17 341
= 11353 341
refl 11473
law 11475
subst 11474 341 1045 11434 11476
* 4399 1
* 127 1466
= 11478 11479
spec 11466 127 11467
spec 11480 1 11481
subst 11451 11473 11452 11477 11482
subst 11451 11452 11413 11472 11483
= 11309 64
refl 1660
law 11486
subst 11485 436 1706 4885 11487
subst 11406 11450 11413 11484 11488
subst 11406 11413 11407 11449 11489
subst 11406 11407 163 11412 11490
mp 1661 11405 11491
intro 11492
mp 11404 2560 11493
intro 11494
gen 11495
mp 1214 2560 11496
intro 11497
dne 11498
intro 11499
gen 11500
gen 11501
gen 11502
mp 1668 11399 11503
intro 11504
= 1433 127
imp 11506 89
all 11507
imp 11508 89
= 11439 17
spec 11507 59 2560
* 282 69
= 11512 1
* 5693 5
= 11514 1
= 11514 64
refl 11205
law 11517
subst 11516 1464 127 2560 11518
subst 11515 341 17 2560 11519
= 1 11514
* 282 70
= 11160 11522
* 7532 1
* 599 59
= 11524 11525
all 11526
spec 86 142 2560
spec 11527 5 11528
spec 11523 1 11529
subst 11521 11205 11439 11530 11518
subst 11513 11205 17 11520 11531
mp 11510 11511 11532
intro 11533
mp 11509 2560 11534
intro 11535
gen 11536
mp 344 2560 11537
intro 11538
dne 11539
mp 10772 2560 11540
intro 11541
gen 11542
mp 344 2560 11543
intro 11544
dne 11545
intro 11546
intro 11547
gen 11548
gen 11549
gen 11550
mp 1659 11505 11551
intro 11552
imp 455 1379
all 11554
imp 11555 89
imp 371 11556
imp 11557 89
imp 11558 89
imp 584 11559
imp 11560 89
imp 11561 89
all 11562
imp 11563 89
imp 5776 11564
= 25 142
imp 11566 89
all 11567
imp 11568 89
imp 11569 1648
all 11570
spec 1651 5 2560
spec 11571 5 11572
spec 11565 1 11573
mp 5667 11574 5714
gen 11575
gen 11576
mp 1654 11553 11577
intro 11578
= 25 386
imp 11580 89
all 11581
imp 11582 89
imp 11583 1648
all 11584
all 11585
imp 1651 11586
all 11587
= 25 0
imp 11589 89
all 11590
imp 11591 89
imp 11592 1648
all 11593
all 11594
ind 1651
imp 503 1316
all 11597
imp 11598 89
imp 92 11599
imp 11600 89
imp 11601 89
imp 371 11602
imp 11603 89
spec 1646 1 2560
imp 5585 89
all 11606
imp 11607 89
imp 503 503
imp 371 11609
all 11610
imp 11611 89
imp 11608 11612
imp 11613 89
imp 11614 89
imp 1215 11615
imp 11616 89
spec 1314 5 2560
mp 11592 11618 2560
subst 1264 5 0 11619 6201
spec 1324 1 2560
subst 11617 0 5 11620 11621
mp 11604 11605 11622
intro 11623
intro 11624
gen 11625
gen 11626
mp 11595 11596 11627
imp 1340 1275
= 1343 17
imp 11630 89
all 11631
imp 11632 89
imp 11633 89
imp 510 11634
imp 11635 89
imp 580 11636
imp 11637 89
imp 11629 11638
imp 11639 89
imp 11640 89
all 11641
spec 1377 1 2560
spec 1376 5 11643
imp 1639 89
all 11645
imp 11646 89
imp 1517 89
all 11648
= 25 282
imp 11650 89
all 11651
imp 11652 89
imp 11653 1648
= 25 599
imp 11655 89
all 11656
imp 11657 89
imp 11658 1648
all 11659
spec 11660 1 2560
spec 11654 17 11661
= 7 648
imp 11663 89
all 11664
imp 11665 89
spec 355 1 2560
spec 354 127 11667
= 128 648
imp 11669 89
all 11670
imp 11671 89
imp 722 201
imp 1619 11673
spec 5021 17 5022
spec 11674 386 11675
mp 11637 2560 2560
intro 11677
intro 11678
mp 11639 2560 11679
intro 11680
dne 11681
mp 580 11682 7460
mp 510 2560 2560
intro 11684
intro 11685
mp 11635 11683 11686
intro 11687
dne 11688
mp 510 11676 11689
mp 11672 11690 2560
mp 11666 11668 11691
mp 451 11662 11692
imp 1686 1501
all 11694
imp 11695 89
imp 584 11696
imp 11697 89
imp 11698 89
imp 455 11699
imp 11700 89
imp 11701 89
all 11702
imp 11703 89
spec 11702 1 2560
= 17 127
imp 2088 11706
+ 1433 127
= 11708 142
imp 11709 89
all 11710
imp 11711 89
imp 11712 89
imp 1559 11713
imp 11714 89
imp 4657 11715
imp 11716 89
imp 11707 11717
imp 11718 89
imp 1686 371
imp 584 11720
all 11721
imp 11722 89
imp 455 11723
imp 11724 89
imp 11725 89
imp 503 11726
imp 11727 89
imp 11728 11701
imp 11719 11729
= 5 142
imp 2172 11731
= 319 599
imp 11733 89
all 11734
imp 11735 89
+ 3110 17
= 11737 282
imp 11738 89
all 11739
imp 11740 89
imp 11741 89
imp 770 11742
imp 11743 89
imp 11736 11744
imp 11745 89
imp 11732 11746
imp 11747 89
imp 3139 371
imp 503 11749
all 11750
imp 11751 89
imp 1686 11752
imp 11753 89
imp 11754 89
imp 371 11755
imp 11756 89
imp 3139 11720
all 11758
imp 11759 89
imp 455 11760
imp 11761 89
imp 11762 89
imp 1686 11763
imp 11764 89
imp 11757 11765
imp 11748 11766
all 11767
imp 2895 1614
= 319 606
imp 11770 89
all 11771
imp 11772 89
+ 3219 17
= 11774 127
imp 11775 89
all 11776
imp 11777 89
imp 11778 89
imp 998 11779
imp 11780 89
imp 11773 11781
imp 11782 89
imp 11769 11783
imp 11784 89
imp 3287 371
imp 503 11786
all 11787
imp 11788 89
imp 3139 11789
imp 11790 89
imp 11791 89
imp 371 11792
imp 11793 89
imp 3287 1388
all 11795
imp 11796 89
imp 503 11797
imp 11798 89
imp 11799 89
imp 3139 11800
imp 11801 89
imp 11794 11802
imp 11785 11803
all 11804
all 11805
spec 1644 127 2560
spec 11806 17 11807
spec 11768 5 11808
spec 11730 1 11809
mp 1631 11810 2560
mp 1517 11811 2560
mp 1639 11705 11812
intro 11813
mp 11704 2560 11814
intro 11815
gen 11816
mp 11649 11693 11817
intro 11818
dne 11819
mp 11647 2560 11820
intro 11821
gen 11822
mp 11642 11644 11823
intro 11824
dne 11825
mp 1648 2560 11826
intro 11827
subst 11617 0 5 6630 11621
mp 11604 11605 11829
intro 11830
mp 1648 2560 11831
intro 11832
mp 2333 11828 11833
intro 11834
dne 11835
intro 11836
gen 11837
gen 11838
intro 11839
gen 11840
mp 11588 11628 11841
mp 1652 11579 11842
intro 11843
imp 455 11720
all 11845
imp 11846 89
imp 455 11847
imp 11848 89
imp 11849 89
imp 584 11850
imp 11851 89
imp 11852 11701
imp 1686 1379
all 11854
imp 11855 89
imp 371 11856
imp 11857 89
imp 11858 89
imp 455 11859
imp 11860 89
imp 503 11720
all 11862
imp 11863 89
imp 455 11864
imp 11865 89
imp 11866 89
imp 371 11867
imp 11868 89
imp 11861 11869
all 11870
spec 1399 17 2560
spec 11871 127 11872
spec 11853 1 11873
+ 142 1433
= 1442 11875
imp 11876 89
all 11877
imp 11878 89
imp 11879 89
all 11880
imp 11881 89
+ 142 7532
+ 282 3110
= 11883 11884
imp 11885 89
all 11886
imp 11887 89
imp 11888 89
all 11889
imp 11890 89
imp 11728 11852
imp 11891 11892
+ 282 7560
+ 127 3219
= 11894 11895
imp 11896 89
all 11897
imp 11898 89
imp 11899 89
all 11900
imp 11901 89
imp 455 11749
all 11903
imp 11904 89
imp 1686 11905
imp 11906 89
imp 11907 89
imp 584 11908
imp 11909 89
imp 11910 11757
imp 11902 11911
all 11912
+ 142 7587
+ 127 3367
= 11914 11915
imp 11916 89
all 11917
imp 11918 89
imp 11919 89
all 11920
imp 11921 89
imp 584 11786
all 11923
imp 11924 89
imp 3139 11925
imp 11926 89
imp 11927 89
imp 503 11928
imp 11929 89
imp 11930 11794
imp 11922 11931
all 11932
all 11933
spec 1522 127 2560
spec 11934 5 11935
spec 11913 17 11936
spec 11893 1 11937
imp 2088 1341
+ 1433 5
= 11940 142
imp 11941 89
all 11942
imp 11943 89
imp 11944 89
imp 1569 11945
imp 11946 89
imp 4657 11947
imp 11948 89
imp 11939 11949
imp 11950 89
+ 17 7532
= 11952 11884
imp 11953 89
all 11954
imp 11955 89
imp 11956 89
all 11957
imp 11958 89
imp 11951 11959
imp 1360 2164
= 1362 282
imp 11962 89
all 11963
imp 11964 89
imp 11965 89
imp 466 11966
imp 11967 89
imp 328 11968
imp 11969 89
imp 11961 11970
imp 11971 89
+ 599 341
= 1419 11973
imp 11974 89
all 11975
imp 11976 89
imp 11977 89
all 11978
imp 11979 89
imp 11972 11980
all 11981
spec 1611 17 2560
spec 11982 127 11983
spec 11960 5 11984
mp 1631 11985 2560
mp 11882 11938 11986
mp 1517 11987 2560
mp 1509 11874 11988
intro 11989
intro 11990
gen 11991
gen 11992
gen 11993
gen 11994
mp 1645 11844 11995
intro 11996
imp 2147 89
all 11998
imp 6846 89
spec 1554 17 2560
spec 12000 5 12001
+ 282 1466
= 1465 12003
imp 12004 89
all 12005
imp 12006 89
imp 12007 89
all 12008
imp 12009 89
spec 12008 1 2560
+ 5 70
+ 127 8265
= 12012 12013
spec 1603 0 2560
= 1419 1
+ 163 17
= 12017 1
+ 142 8278
= 1 12019
= 12019 1
= 12019 143
mul0 17
law 12023
refl 12013
law 12025
subst 12022 8265 0 12024 12026
subst 12021 8449 127 10280 12027
subst 12020 12013 127 12028 12026
= 5 127
imp 1340 12030
+ 341 17
= 12032 142
imp 12033 89
all 12034
imp 12035 89
imp 12036 89
imp 827 12037
imp 12038 89
imp 580 12039
imp 12040 89
imp 12031 12041
imp 12042 89
imp 7471 89
imp 1613 2164
+ 1466 5
= 12046 282
imp 12047 89
all 12048
imp 12049 89
imp 12050 89
imp 1528 12051
imp 12052 89
imp 447 12053
imp 12054 89
imp 12045 12055
imp 12056 89
imp 12057 2137
imp 12044 12058
= 5694 599
imp 12060 89
imp 4661 12061
imp 12062 89
imp 12063 89
all 12064
imp 12065 89
imp 4657 12066
imp 12067 89
imp 6751 12068
imp 12069 89
imp 2088 3035
= 11940 599
imp 12072 89
all 12073
imp 12074 89
imp 12075 89
imp 1569 12076
imp 12077 89
imp 4657 12078
imp 12079 89
imp 12071 12080
imp 12081 89
imp 12082 1571
imp 12070 12083
all 12084
= 1529 606
imp 12086 89
imp 1528 12087
imp 12088 89
imp 12089 89
all 12090
imp 12091 89
imp 580 12092
imp 12093 89
imp 1524 12094
imp 12095 89
imp 1340 3140
= 1343 606
imp 12098 89
all 12099
imp 12100 89
imp 12101 89
imp 510 12102
imp 12103 89
imp 580 12104
imp 12105 89
imp 12097 12106
imp 12107 89
imp 12108 2922
imp 12096 12109
all 12110
all 12111
spec 1599 127 2560
spec 12112 17 12113
spec 12085 1 12114
spec 12059 5 12115
mp 2147 12116 2560
mp 12043 12117 2560
subst 12018 127 12013 12029 12118
+ 2052 5
= 1 12017
= 12017 42
refl 1362
law 12123
subst 12122 70 2052 7236 12124
subst 12121 1362 12120 12125 12124
+ 5 2052
spec 8992 2052 8993
= 1419 25
refl 12012
law 12130
subst 12129 70 2052 7236 12131
subst 12016 12127 12120 12128 12132
subst 12016 12120 1362 12126 12133
subst 12016 1362 12013 12119 12134
mp 12014 12015 12135
intro 12136
mp 1605 12011 12137
intro 12138
mp 12010 2560 12139
intro 12140
gen 12141
mp 11999 12002 12142
intro 12143
dne 12144
intro 12145
gen 12146
gen 12147
gen 12148
mp 1612 11997 12149
intro 12150
= 4617 282
imp 12152 89
imp 1569 12153
imp 12154 89
imp 12155 89
all 12156
imp 12157 89
imp 447 12158
imp 12159 89
imp 2007 12160
imp 12161 89
imp 12057 1533
imp 12162 12163
imp 447 12164
imp 12082 1574
imp 12070 12166
imp 4657 12167
all 12168
imp 12108 2925
imp 12096 12170
imp 580 12171
all 12172
all 12173
spec 1593 127 2560
spec 12174 17 12175
spec 12169 5 12176
spec 12165 1 12177
mp 580 12178 7460
mp 1540 12179 2560
mp 1354 12180 2560
mp 1327 2560 2560
intro 12182
intro 12183
mp 1329 12181 12184
intro 12185
dne 12186
mp 1327 2560 12187
intro 12188
= 532 1
mp 1342 2560 2560
intro 12191
intro 12192
mp 1353 2560 12193
intro 12194
dne 12195
mp 1340 12196 2560
spec 3 1 2560
= 532 13
* 0 5
spec 49 5 2560
= 436 2052
subst 12202 17 0 2560 8091
subst 5718 12200 0 12201 12203
refl 1326
law 12205
subst 12199 69 0 12204 12206
subst 12190 2 1 12198 12207
subst 12190 1 127 12197 12208
mp 1327 2560 12209
intro 12210
mp 1669 12189 12211
intro 12212
dne 12213
intro 12214
intro 12215
gen 12216
gen 12217
gen 12218
gen 12219
mp 1600 12151 12220
intro 12221
mp 580 7457 2560
= 532 142
imp 12224 89
imp 1619 12225
imp 12226 89
= 1620 282
imp 12228 89
all 12229
imp 12230 89
imp 12231 89
imp 1619 12232
imp 12233 89
imp 1559 12229
imp 12235 89
= 8531 599
imp 12237 89
imp 4661 12238
imp 12239 89
imp 1614 89
imp 7539 12241
= 4662 599
imp 12243 89
imp 4661 12244
imp 12245 89
imp 4392 1577
imp 12247 89
imp 12246 12248
imp 7507 12249
spec 7545 1 7615
spec 12250 17 12251
mp 7497 12252 2560
mp 12236 12253 2560
mp 1614 2560 2560
intro 12255
intro 12256
mp 12242 12254 12257
intro 12258
dne 12259
subst 12240 5 17 12260 2560
intro 12261
mp 1559 2560 2560
mp 12228 12263 2560
intro 12264
mp 12236 12262 12265
mp 1565 2560 12266
intro 12267
gen 12268
mp 12230 2560 12269
intro 12270
dne 12271
intro 12272
mp 12231 2560 2560
intro 12274
intro 12275
mp 12233 2560 12276
intro 12277
dne 12278
mp 12231 12273 12279
intro 12280
mp 1619 2560 2560
intro 12282
intro 12283
mp 12233 2560 12284
intro 12285
dne 12286
mp 1619 12281 12287
intro 12288
imp 1613 11731
imp 447 12234
imp 12291 89
imp 12290 12292
mp 12291 2560 2560
intro 12294
intro 12295
mp 12293 2560 12296
intro 12297
dne 12298
mp 447 12299 2560
mp 12234 12289 12300
intro 12301
mp 1530 12302 7656
intro 12303
mp 1528 12304 7664
intro 12305
mp 1533 12306 2560
mp 12227 2560 12307
intro 12308
gen 12309
mp 1535 12223 12310
intro 12311
dne 12312
intro 12313
intro 12314
intro 12315
gen 12316
gen 12317
gen 12318
gen 12319
mp 1594 12222 12320
intro 12321
= 282 208
imp 12323 89
all 12324
spec 425 142 2560
= 319 386
imp 12327 89
all 12328
imp 12329 89
= 319 648
imp 12331 89
all 12332
imp 12333 89
imp 5379 332
imp 12334 12335
spec 5566 183 5567
spec 12336 142 12337
imp 112 323
spec 190 0 2560
spec 12339 17 12340
mp 6952 12341 6954
mp 12330 12338 12342
intro 12263
intro 12344
mp 1564 2560 12345
intro 12346
dne 12347
mp 1559 12343 12348
mp 4657 12326 12349
= 142 17
imp 1575 89
imp 12351 12352
imp 12353 89
= 649 6
imp 12355 89
all 12356
imp 12357 89
* 208 142
+ 12359 127
= 12360 599
imp 12361 89
imp 12358 12362
imp 12363 89
* 208 17
+ 12365 5
= 12366 599
imp 12367 89
imp 188 12368
imp 12369 89
= 128 282
imp 12371 89
all 12372
imp 12373 89
imp 6801 9843
imp 8595 12375
spec 229 142 2560
spec 12376 17 12377
* 6 127
+ 12379 17
= 12380 606
+ 58 142
= 12382 606
imp 12383 451
imp 12381 12384
imp 5498 12385
= 649 386
imp 12387 89
all 12388
imp 12389 89
* 183 5
+ 12391 127
= 12392 777
* 183 1
+ 12394 282
= 12395 777
imp 12396 219
imp 12393 12397
imp 12390 12398
all 12399
= 1949 648
imp 12401 89
all 12402
imp 12403 89
+ 1950 142
= 12405 810
= 674 810
imp 12407 219
imp 12406 12408
imp 12404 12409
all 12410
all 12411
= 656 2008
= 659 2008
imp 12414 219
imp 12413 12415
imp 654 12416
all 12417
all 12418
all 12419
= 656 3053
= 659 3053
imp 12422 219
imp 12421 12423
imp 654 12424
all 12425
all 12426
all 12427
all 12428
spec 668 599 2560
spec 12429 1 12430
spec 12420 5 12431
spec 12412 127 12432
spec 12400 17 12433
spec 12386 142 12434
mp 188 12435 2560
mp 12367 12436 2560
mp 12361 12437 2560
mp 5692 12378 12438
= 1949 183
imp 12440 89
all 12441
imp 12442 89
* 6 282
+ 12444 142
= 12445 606
+ 58 17
= 12447 606
imp 12448 6801
imp 12446 12449
imp 12443 12450
= 2268 386
imp 12452 89
all 12453
imp 12454 89
+ 12391 282
= 12456 777
+ 12394 127
= 12458 777
imp 12459 219
imp 12457 12460
imp 12455 12461
all 12462
= 2943 648
imp 12464 89
all 12465
imp 12466 89
+ 1950 599
= 12468 810
imp 12469 12408
imp 12467 12470
all 12471
all 12472
spec 12420 127 12431
spec 12473 5 12474
spec 12463 142 12475
spec 12451 17 12476
mp 12358 12477 2560
mp 12361 12478 2560
mp 12367 12479 2560
mp 12374 12439 12480
mp 12351 2560 12481
+ 12359 5
= 12360 12483
= 8394 42
imp 12485 12351
+ 1 282
= 12487 13
imp 12488 7538
all 12489
spec 46 127 2560
spec 12490 5 12491
spec 12486 12359 12492
= 12445 1
= 12380 12447
refl 142
law 12496
subst 3035 142 17 12481 12497
refl 12366
law 12499
subst 12495 17 142 12498 12500
= 1 12380
subst 12502 12366 599 2560 12500
subst 4402 12366 12483 12501 12503
subst 12494 599 12483 12504 2560
mp 12484 12493 12505
mp 1575 12482 12506
intro 12507
intro 12508
mp 12367 2560 2560
intro 12510
intro 12511
mp 12369 2560 12512
intro 12513
dne 12514
mp 12367 12509 12515
intro 12516
mp 188 2560 2560
intro 12518
intro 12519
mp 12369 2560 12520
intro 12521
dne 12522
mp 188 12517 12523
intro 12524
+ 1045 17
= 12526 606
imp 12527 89
imp 5018 12528
imp 12529 89
subst 12530 282 208 2560 2560
mp 12370 12525 12531
intro 12532
mp 12361 2560 2560
intro 12534
intro 12535
mp 12363 2560 12536
intro 12537
dne 12538
mp 12361 12533 12539
intro 12540
mp 12358 2560 2560
intro 12542
intro 12543
mp 12363 2560 12544
intro 12545
dne 12546
mp 12358 12541 12547
intro 12548
+ 7402 142
= 12550 606
imp 12551 89
imp 5322 12552
imp 12553 89
subst 12554 282 208 2560 2560
mp 12364 12549 12555
mp 12354 2560 12556
intro 12557
gen 12558
mp 12325 12350 12559
intro 12560
dne 12561
intro 12562
intro 12563
gen 12564
gen 12565
gen 12566
gen 12567
gen 12568
gen 12569
mp 1587 12322 12570
intro 12571
= 1326 142
imp 12573 89
imp 510 12574
imp 12575 89
imp 12576 89
all 12577
imp 12578 89
imp 12579 89
all 12580
imp 12581 89
imp 332 12582
spec 1338 5 2560
spec 12583 1 12584
mp 332 12585 5051
imp 11999 89
imp 1574 89
all 12588
imp 12589 89
imp 447 12590
imp 12591 89
imp 3269 12592
imp 12593 89
imp 12594 89
all 12595
imp 12596 89
spec 12595 5 2560
imp 1533 12162
imp 1574 12070
all 12600
imp 2925 12096
all 12602
all 12603
spec 1544 127 2560
spec 12604 17 12605
spec 12601 5 12606
spec 12599 1 12607
mp 1330 12608 2560
mp 1540 12598 12609
intro 12610
mp 12597 2560 12611
intro 12612
gen 12613
mp 1332 2560 12614
intro 12615
dne 12616
mp 12587 2560 12617
intro 12618
gen 12619
mp 1335 12586 12620
intro 12621
dne 12622
mp 1553 2560 12623
intro 12624
+ 8303 1
= 12626 17
imp 12627 89
imp 466 12628
imp 12629 89
imp 12630 89
all 12631
imp 12632 89
imp 332 12633
imp 12634 89
imp 9300 12635
imp 12636 89
spec 1551 0 2560
spec 4288 1 4289
mp 332 12639 2560
mp 4286 12640 5159
intro 12641
dne 12642
intro 12643
mp 12634 9321 12644
intro 12645
mp 12637 12638 12646
intro 12647
mp 1553 2560 12648
intro 12649
mp 207 12625 12650
intro 12651
dne 12652
gen 12653
gen 12654
mp 1555 12572 12655
intro 12656
= 319 183
imp 12658 89
all 12659
imp 12660 89
imp 201 332
imp 12661 12662
spec 5566 208 5567
spec 12663 17 12664
spec 12339 1 12340
mp 112 12666 5026
mp 323 12665 12667
mp 1329 2560 11686
intro 12669
dne 12670
mp 510 12668 12671
mp 580 4290 12672
mp 4285 12673 4382
intro 12674
dne 12675
intro 12676
mp 1524 2560 12677
spec 1534 1 2560
mp 1330 12679 2560
intro 12680
intro 12681
mp 1537 12678 12682
intro 12683
intro 12684
gen 12685
gen 12686
gen 12687
gen 12688
mp 1545 12657 12689
intro 12690
+ 127 69
+ 0 70
= 12692 12693
imp 12694 89
all 12695
imp 12696 89
imp 12697 89
all 12698
imp 12699 89
spec 1429 1 2560
spec 1428 5 12701
+ 142 69
= 12703 12693
imp 12704 89
all 12705
imp 12706 89
imp 12707 89
all 12708
imp 12709 89
+ 142 70
= 12692 12711
imp 12712 89
all 12713
imp 12714 89
imp 12715 89
all 12716
imp 12717 89
+ 142 163
+ 282 341
= 12719 12720
imp 12721 89
all 12722
imp 12723 89
imp 12724 89
all 12725
imp 12726 89
+ 282 163
+ 17 341
= 12728 12729
imp 12730 89
all 12731
imp 12732 89
imp 12733 89
all 12734
imp 12735 89
= 12719 12729
imp 12737 89
all 12738
imp 12739 89
imp 12740 89
all 12741
imp 12742 89
imp 12736 12743
imp 12727 12744
+ 282 1464
= 12746 1476
imp 12747 89
all 12748
imp 12749 89
imp 12750 89
all 12751
imp 12752 89
= 12746 1467
imp 12754 89
all 12755
imp 12756 89
imp 12757 89
all 12758
imp 12759 89
imp 1474 12760
imp 12753 12761
all 12762
spec 1462 1 2560
spec 1461 5 12764
spec 12763 17 12765
spec 12745 0 12766
+ 127 70
= 12703 12768
imp 12769 89
all 12770
imp 12771 89
imp 12772 89
all 12773
imp 12774 89
= 1419 12720
imp 12776 89
all 12777
imp 12778 89
imp 12779 89
all 12780
imp 12781 89
imp 12736 12782
spec 1486 1 2560
spec 1485 17 12784
spec 12783 5 12785
+ 282 7532
+ 17 3110
= 12787 12788
imp 12789 89
all 12790
imp 12791 89
imp 12792 89
all 12793
imp 12794 89
imp 12795 12736
imp 7713 12796
imp 7156 89
all 12798
imp 12799 89
+ 127 7560
+ 17 3219
= 12801 12802
imp 12803 89
all 12804
imp 12805 89
imp 12806 89
all 12807
imp 12808 89
imp 12809 1474
imp 12800 12810
all 12811
spec 1496 1 2560
spec 1495 127 12813
spec 12812 17 12814
spec 12797 5 12815
mp 1506 2560 2560
intro 12817
intro 12818
mp 1508 2560 12819
intro 12820
dne 12821
mp 1505 12822 2791
intro 12823
dne 12824
mp 584 12816 12825
mp 1441 12826 2560
mp 12775 12786 12827
mp 12718 12767 12828
spec 1499 1 2560
spec 1498 17 12830
mp 503 2560 2560
intro 12832
intro 12833
mp 1508 2560 12834
intro 12835
dne 12836
mp 503 12831 12837
mp 12710 12829 12838
mp 12700 12702 12839
mp 371 2560 12840
mp 584 2560 12825
imp 1686 503
imp 455 12843
all 12844
imp 12845 89
imp 7713 12846
imp 12847 89
imp 12848 89
imp 2774 12849
mp 12848 2560 2560
intro 12851
intro 12852
mp 12850 2560 12853
intro 12854
dne 12855
mp 12845 2560 2560
intro 12857
intro 12858
mp 12847 12856 12859
intro 12860
dne 12861
spec 12844 1 12862
+ 282 69
= 12864 12693
imp 12865 89
all 12866
imp 12867 89
imp 12868 89
all 12869
imp 12870 89
spec 1428 127 12701
= 12864 12711
imp 12873 89
all 12874
imp 12875 89
imp 12876 89
all 12877
imp 12878 89
+ 599 163
= 12880 12720
imp 12881 89
all 12882
imp 12883 89
imp 12884 89
all 12885
imp 12886 89
= 12880 12729
imp 12888 89
all 12889
imp 12890 89
imp 12891 89
all 12892
imp 12893 89
imp 12736 12894
imp 12887 12895
+ 606 1464
= 12897 1476
imp 12898 89
all 12899
imp 12900 89
imp 12901 89
all 12902
imp 12903 89
= 12897 1467
imp 12905 89
all 12906
imp 12907 89
imp 12908 89
all 12909
imp 12910 89
imp 1474 12911
imp 12904 12912
all 12913
spec 1461 127 12764
spec 12914 17 12915
spec 12896 0 12916
+ 282 70
= 12703 12918
imp 12919 89
all 12920
imp 12921 89
imp 12922 89
all 12923
imp 12924 89
spec 12783 127 12785
= 11894 12802
imp 12927 89
all 12928
imp 12929 89
imp 12930 89
all 12931
imp 12932 89
imp 12933 12736
imp 3681 12934
= 341 606
imp 12936 89
all 12937
imp 12938 89
+ 127 7587
+ 17 3367
= 12940 12941
imp 12942 89
all 12943
imp 12944 89
imp 12945 89
all 12946
imp 12947 89
imp 12948 1474
imp 12939 12949
all 12950
spec 1495 142 12813
spec 12951 17 12952
spec 12935 127 12953
mp 455 12954 2560
+ 142 3110
= 12787 12956
imp 12957 89
all 12958
imp 12959 89
imp 12960 89
all 12961
imp 12962 89
+ 599 7560
= 12964 12802
imp 12965 89
all 12966
imp 12967 89
imp 12968 89
all 12969
imp 12970 89
+ 17 7560
+ 599 3219
= 12972 12973
imp 12974 89
all 12975
imp 12976 89
imp 12977 89
all 12978
imp 12979 89
imp 12971 12980
+ 17 7587
= 12982 11915
imp 12983 89
all 12984
imp 12985 89
imp 12986 89
all 12987
imp 12988 89
imp 12948 12989
all 12990
spec 1486 142 2560
spec 12991 127 12992
spec 12981 17 12993
mp 12963 12994 2560
mp 11891 12955 12995
mp 12925 12926 12996
mp 12879 12917 12997
mp 503 12831 2560
mp 12710 12998 12999
mp 12871 12872 13000
mp 584 12863 13001
mp 455 13002 2560
intro 13003
intro 13004
gen 13005
mp 1511 12842 13006
intro 13007
mp 1514 12841 13008
intro 13009
intro 13010
intro 13011
gen 13012
gen 13013
gen 13014
gen 13015
mp 1523 12691 13016
intro 13017
+ 0 1466
= 1465 13019
imp 13020 89
all 13021
imp 13022 89
imp 13023 89
all 13024
imp 13025 89
+ 17 8278
= 13027 1420
imp 13028 89
all 13029
imp 13030 89
spec 13024 0 2560
+ 5 8265
= 13033 12693
spec 13029 1 2560
= 13027 1
= 163 1
+ 0 163
= 1 13038
= 13038 1
+ 0 2052
spec 3 2052 2560
= 13038 2
refl 12693
law 13044
subst 13043 70 2052 7236 13045
subst 13040 13041 2052 13042 13046
subst 13039 12693 2052 13047 13045
subst 13037 2052 12693 13048 7236
subst 7233 70 5 2560 7238
subst 1576 70 12693 13049 13050
= 13027 25
refl 13033
law 13053
subst 13052 8265 0 12024 13054
subst 13036 6100 5 8999 13055
subst 13036 5 12693 13051 13056
mp 13034 13035 13057
intro 13058
mp 13031 13032 13059
intro 13060
mp 13026 2560 13061
intro 13062
gen 13063
mp 1214 2560 13064
intro 13065
dne 13066
intro 13067
gen 13068
gen 13069
mp 1500 13018 13070
intro 13071
+ 127 3110
= 11883 13073
imp 13074 89
all 13075
imp 13076 89
imp 13077 89
all 13078
imp 13079 89
+ 142 3219
= 11894 13081
imp 13082 89
all 13083
imp 13084 89
imp 13085 89
all 13086
imp 13087 89
+ 599 7587
+ 282 3367
= 13089 13090
imp 13091 89
all 13092
imp 13093 89
imp 13094 89
all 13095
imp 13096 89
* 606 436
+ 282 13098
= 13099 13081
imp 13100 89
all 13101
imp 13102 89
spec 13095 69 2560
* 599 69
+ 142 13105
* 599 70
+ 127 13107
= 13106 13108
spec 13101 70 2560
= 13099 1
* 5802 5
+ 142 13112
* 606 127
* 13114 17
+ 282 13115
= 13116 1
+ 282 5802
= 13118 1
= 11883 1
+ 127 11166
* 13114 5
+ 142 13122
= 13123 1
* 17 599
* 1 13125
+ 13126 127
* 606 163
+ 142 13128
= 1 13129
= 13129 1
+ 127 13126
spec 8406 13126 8407
= 13129 143
= 13128 1
* 599 2052
* 606 1825
= 13137 1
* 1 5802
* 5 13114
= 13140 59
spec 9799 17 9800
refl 13139
law 13143
subst 13141 5802 13125 13142 13144
* 9696 17
spec 9807 17 9809
* 3110 17
* 7560 127
= 13149 1045
refl 13148
law 13151
subst 13150 3110 9696 9814 13152
= 1 13149
spec 9821 17 9827
subst 13154 13148 13136 13155 13152
subst 13138 13148 13146 13153 13156
subst 13138 13146 13139 13147 13157
subst 13138 13139 13126 13145 13158
= 13128 3219
refl 13107
law 13161
subst 13160 70 2052 7236 13162
subst 13135 13136 13126 13159 13163
refl 13108
law 13165
subst 13134 13107 13126 13164 13166
subst 13131 13132 13127 13133 13167
subst 13130 13108 13127 13168 13166
= 13123 143
= 13122 1
* 13125 1
* 10646 5
= 13173 1
* 17 9696
* 127 845
= 13176 1
* 2052 599
spec 11457 599 11458
* 70 599
* 163 606
= 13181 9798
refl 13180
law 13183
subst 13182 70 2052 7236 13184
= 1 13181
spec 11330 599 11468
subst 13186 13180 13175 13187 13184
subst 13177 13180 13178 13185 13188
subst 13177 13178 13126 13179 13189
* 17 3110
* 127 7560
= 13192 341
refl 13191
law 13194
subst 13193 3110 9696 9814 13195
* 10646 1
* 127 3219
= 13197 13198
spec 11466 599 11467
spec 13199 1 13200
subst 13174 13191 13175 13196 13201
subst 13174 13175 13126 13190 13202
= 13122 64
refl 11166
law 13205
subst 13204 5802 13125 13142 13206
subst 13171 13172 13126 13203 13207
refl 13121
law 13209
subst 13170 11166 13126 13208 13210
subst 13124 13132 13127 13133 13211
subst 13124 13127 13108 13169 13212
+ 142 64
= 11883 13214
= 1 13114
refl 5802
law 13217
subst 13216 5802 282 2560 13218
refl 1434
law 13220
subst 13215 282 5802 13219 13221
subst 13120 13121 13108 13213 13222
subst 13119 1434 13108 13223 2560
+ 282 2052
= 13116 13225
refl 13113
law 13227
subst 13226 5802 282 2560 13228
subst 13117 1432 13108 13224 13229
* 5 13125
+ 13231 142
= 1 13116
+ 142 13231
= 2001 12487
spec 15 142 2560
spec 13235 13231 13236
= 13116 2001
= 13115 1
* 13125 5
* 10646 17
= 13241 1
* 17 924
* 17 606
* 127 13244
= 13245 1
* 3790 599
= 11450 11473
spec 11331 17 11332
spec 13248 599 13249
* 69 599
* 436 606
= 13252 9798
refl 13251
law 13254
subst 13253 69 3790 10845 13255
= 1 13252
= 1660 11407
spec 11466 5 11467
spec 13258 599 13259
subst 13257 13251 13243 13260 13255
subst 13246 13251 13247 13256 13261
subst 13246 13247 13231 13250 13262
* 17 7532
* 127 8668
= 13265 341
refl 13264
law 13267
subst 13266 7532 924 9801 13268
spec 13199 5 13200
subst 13242 13264 13243 13269 13270
subst 13242 13243 13231 13263 13271
= 13115 2052
refl 13112
law 13274
subst 13273 5802 13125 13142 13275
subst 13239 13240 13231 13272 13276
subst 13238 13112 13231 13277 13228
subst 13117 13234 13232 13237 13278
subst 13233 13113 13232 13279 13228
= 13099 2001
= 13098 1
* 599 3790
* 606 1706
= 13284 1
* 5 5802
* 17 13114
= 13287 70
refl 13286
law 13289
subst 13288 5802 13125 13142 13290
* 924 17
* 13244 1
* 17 3219
= 13293 13294
spec 11331 599 11332
spec 13295 17 13296
* 7532 17
* 8668 127
= 13299 1045
refl 13298
law 13301
subst 13300 7532 924 9801 13302
= 1 13299
* 8668 1
* 606 70
= 13305 13306
spec 9825 5 9826
spec 13307 17 13308
subst 13304 13298 13283 13309 13302
subst 13285 13298 13292 13303 13310
subst 13285 13292 13286 13297 13311
subst 13285 13286 13231 13291 13312
= 13098 3219
refl 13105
law 13315
subst 13314 69 3790 10845 13316
subst 13282 13283 13231 13313 13317
refl 13106
law 13319
subst 13281 13105 13231 13318 13320
subst 13111 13234 13232 13237 13321
subst 13111 13232 13113 13280 13322
subst 13111 13113 13108 13230 13323
mp 13109 13110 13324
intro 13325
mp 13103 13104 13326
intro 13327
mp 13097 2560 13328
intro 13329
gen 13330
mp 1437 2560 13331
intro 13332
dne 13333
mp 13088 2560 13334
intro 13335
gen 13336
mp 1440 2560 13337
intro 13338
dne 13339
mp 13080 2560 13340
intro 13341
gen 13342
mp 1490 2560 13343
intro 13344
dne 13345
intro 13346
intro 13347
gen 13348
gen 13349
gen 13350
gen 13351
mp 1497 13072 13352
intro 13353
spec 11889 1 2560
= 1467 1465
spec 11877 5 2560
+ 142 5693
= 1 13358
refl 1465
law 13360
subst 13359 1465 1467 2560 13361
mp 13356 13357 13362
intro 13363
mp 11879 13355 13364
intro 13365
mp 11891 2560 13366
intro 13367
gen 13368
mp 1470 2560 13369
intro 13370
dne 13371
mp 11882 2560 13372
intro 13373
gen 13374
mp 1473 2560 13375
intro 13376
dne 13377
intro 13378
gen 13379
gen 13380
gen 13381
mp 1487 13354 13382
intro 13383
= 12787 13073
imp 13385 89
all 13386
imp 13387 89
imp 13388 89
all 13389
imp 13390 89
= 12964 13081
imp 13392 89
all 13393
imp 13394 89
imp 13395 89
all 13396
imp 13397 89
+ 606 7587
= 13399 13090
imp 13400 89
all 13401
imp 13402 89
imp 13403 89
all 13404
imp 13405 89
* 810 5
+ 777 13407
+ 599 3494
= 13408 13409
imp 13410 89
all 13411
imp 13412 89
imp 13413 89
all 13414
imp 13415 89
* 777 148
+ 606 13417
= 13418 13090
imp 13419 89
all 13420
imp 13421 89
spec 13414 150 2560
* 606 150
+ 599 13424
* 606 25
+ 142 13426
= 13425 13427
spec 13420 25 2560
= 13418 1
+ 599 13114
+ 13431 7560
* 777 142
+ 606 13433
* 777 17
+ 13434 13435
= 13436 1
+ 282 8668
+ 13438 7560
+ 599 7577
+ 13440 13435
= 13441 1
+ 11894 8668
+ 599 13435
+ 13444 7577
= 13445 1
+ 13081 8668
+ 282 7587
+ 13448 7577
= 13449 1
+ 13244 142
+ 9798 13451
* 777 150
+ 282 13453
= 1 13454
= 13454 1
+ 9798 13244
+ 142 13457
+ 999 10677
+ 282 13459
= 13460 1
+ 142 13244
+ 9798 13462
+ 282 10677
+ 999 13464
+ 999 1
= 13465 13466
spec 13235 13244 13236
refl 13463
law 13469
subst 13467 13462 13451 13468 13470
+ 282 13466
+ 999 2001
= 13472 13473
+ 599 8
+ 5 3042
= 13475 13476
all 13477
spec 34 142 2560
spec 13478 9798 13479
spec 13474 13244 13480
subst 13461 13463 13452 13471 13481
= 13454 2001
= 13453 1
* 606 42
+ 5 127
* 777 13486
= 13487 1
+ 3219 8668
+ 7587 7577
= 13490 1
+ 9798 8668
+ 999 7577
= 13493 13466
* 1 777
= 3367 13495
spec 66 606 2560
spec 13496 17 13497
refl 13492
law 13499
subst 13494 8668 13244 13498 13500
+ 1 7577
= 13490 13502
spec 13496 1 13497
refl 13489
law 13505
subst 13503 3219 9798 13504 13506
subst 13491 13492 13457 13501 13507
* 777 8
+ 7587 3367
= 13509 13510
* 810 8
+ 13407 3494
= 13512 13513
all 13514
spec 74 606 2560
spec 13515 1 13516
spec 13511 17 13517
subst 13488 13489 13457 13508 13518
= 13453 3367
spec 8441 1 8442
refl 13426
law 13522
subst 13520 25 42 13521 13523
subst 13484 13485 13457 13519 13524
refl 13427
law 13526
subst 13483 13426 13457 13525 13527
subst 13456 13458 13452 13482 13528
subst 13455 13427 13452 13529 13527
+ 9798 142
+ 13531 13244
+ 999 282
+ 13533 10677
= 13534 1
+ 13533 1
= 13536 13473
* 17 810
+ 13538 5
+ 13539 1
+ 13538 8
= 13540 13541
all 13542
spec 23 9798 2560
spec 13543 142 13544
spec 13537 13244 13545
subst 13535 13463 13452 13471 13546
+ 13531 8668
+ 13533 7577
= 13549 13536
refl 13548
law 13551
subst 13550 8668 13244 13498 13552
= 13449 13502
= 13448 1
+ 142 9798
spec 13235 9798 13236
= 13448 2001
refl 13081
law 13559
subst 13558 3219 9798 13504 13560
subst 13555 13556 13531 13557 13561
refl 13447
law 13563
subst 13554 13081 13531 13562 13564
subst 13450 13548 13532 13553 13565
subst 13450 13532 13452 13547 13566
subst 13450 13452 13427 13530 13567
= 13445 13502
refl 13443
law 13570
subst 13569 11894 13081 2560 13571
subst 13446 13447 13427 13568 13572
+ 13244 282
+ 845 13574
= 1 13445
+ 845 282
+ 13577 13244
* 17 777
+ 13579 599
+ 13580 10677
= 13581 1
+ 282 13244
+ 845 13583
+ 599 10677
+ 13579 13585
+ 13579 1
= 13586 13587
+ 1 599
= 3042 13589
spec 15 282 2560
spec 13590 13244 13591
refl 13584
law 13593
subst 13588 13583 13574 13592 13594
+ 13580 1
+ 13579 3042
= 13596 13597
+ 9669 5
+ 13599 1
+ 9669 8
= 13600 13601
all 13602
spec 23 845 2560
spec 13603 282 13604
spec 13598 13244 13605
subst 13582 13584 13575 13595 13606
+ 13577 8668
+ 13580 7577
= 13609 13596
refl 13608
law 13611
subst 13610 8668 13244 13498 13612
= 13444 1
+ 282 845
spec 13590 845 13591
= 13444 3042
spec 13496 5 13497
refl 11894
law 13619
subst 13617 7560 845 13618 13620
subst 13614 13615 13577 13616 13621
subst 13569 11894 13577 13622 13571
subst 13446 13608 13578 13613 13623
subst 13446 13578 13575 13607 13624
subst 13576 13443 13575 13625 13571
+ 13574 845
+ 10677 599
+ 13628 13579
= 13629 1
+ 13244 13577
+ 10677 13587
+ 10677 1
+ 13579 13633
= 13632 13634
* 142 810
+ 13636 8
+ 13636 1
+ 5 13638
= 13637 13639
all 13640
spec 34 13244 2560
spec 13641 845 13642
spec 13635 282 13643
+ 13244 13615
+ 599 13579
+ 10677 13646
= 13647 13633
refl 13645
law 13649
subst 13648 13615 13577 13616 13650
+ 13628 1
+ 10677 3042
= 13652 13653
+ 13636 5
+ 13655 1
= 13656 13637
all 13657
spec 23 13244 2560
spec 13658 282 13659
spec 13654 845 13660
subst 13630 13645 13631 13651 13661
subst 13630 13631 13575 13644 13662
+ 13574 7560
+ 13628 13435
= 13665 13652
refl 13664
law 13667
subst 13666 7560 845 13618 13668
+ 1 13435
= 13441 13670
= 13440 1
= 13440 3042
refl 13438
law 13674
subst 13673 8668 13244 13498 13675
subst 13672 13583 13574 13592 13676
refl 13439
law 13678
subst 13671 13438 13574 13677 13679
subst 13442 13664 13627 13669 13680
subst 13442 13627 13575 13663 13681
subst 13442 13575 13443 13626 13682
subst 13442 13443 13427 13573 13683
= 13436 13670
refl 13432
law 13686
subst 13685 13431 13438 2560 13687
subst 13437 13439 13427 13684 13688
+ 10646 599
+ 845 13690
= 1 13436
+ 13690 845
* 142 777
+ 13694 606
+ 13695 13579
= 13696 1
+ 845 599
+ 10646 13698
+ 13694 13587
+ 13694 1
+ 13579 13701
= 13700 13702
* 282 810
+ 13704 8
+ 13704 1
+ 5 13706
= 13705 13707
all 13708
spec 34 10646 2560
spec 13709 845 13710
spec 13703 599 13711
+ 599 845
+ 10646 13713
+ 606 13579
+ 13694 13715
= 13716 13701
+ 1 606
= 3147 13718
spec 15 599 2560
spec 13719 845 13720
refl 13714
law 13722
subst 13717 13713 13698 13721 13723
+ 13695 1
+ 13694 3147
= 13725 13726
+ 13704 5
+ 13728 1
= 13729 13705
all 13730
spec 23 10646 2560
spec 13731 599 13732
spec 13727 845 13733
subst 13697 13714 13699 13724 13734
subst 13697 13699 13691 13712 13735
+ 13690 7560
+ 13695 13435
= 13738 13725
refl 13737
law 13740
subst 13739 7560 845 13618 13741
= 13434 1
+ 599 10646
spec 13719 10646 13720
= 13434 3147
spec 13496 127 13497
refl 13431
law 13748
subst 13746 13114 10646 13747 13749
subst 13743 13744 13690 13745 13750
subst 13685 13431 13690 13751 13687
subst 13437 13737 13693 13742 13752
subst 13437 13693 13691 13736 13753
subst 13692 13432 13691 13754 13687
+ 845 10646
+ 599 13756
+ 13579 13694
+ 606 13758
= 13759 1
+ 845 13744
+ 606 13694
+ 13579 13762
= 13763 13587
refl 13761
law 13765
subst 13764 13744 13690 13745 13766
+ 606 13587
+ 13579 3147
= 13768 13769
+ 777 8
+ 5 3295
= 13771 13772
all 13773
spec 34 599 2560
spec 13774 845 13775
spec 13770 10646 13776
subst 13760 13761 13691 13767 13777
= 13418 3147
= 13417 1
* 606 13486
+ 17 142
* 777 13782
= 13783 1
+ 7560 13114
+ 13435 13433
= 13786 1
+ 845 13114
+ 13579 13433
= 13789 13587
refl 13788
law 13791
subst 13790 13114 10646 13747 13792
+ 1 13433
= 13786 13794
refl 13785
law 13796
subst 13795 7560 845 13618 13797
subst 13787 13788 13756 13793 13798
* 777 25
+ 13435 3367
= 13800 13801
spec 13515 5 13516
spec 13802 127 13803
subst 13784 13785 13756 13799 13804
= 13417 3367
spec 8406 5 8407
refl 13424
law 13808
subst 13806 150 13486 13807 13809
subst 13780 13781 13756 13805 13810
refl 13425
law 13812
subst 13779 13424 13756 13811 13813
subst 13430 13757 13691 13778 13814
subst 13430 13691 13432 13755 13815
subst 13430 13432 13427 13689 13816
mp 13428 13429 13817
intro 13818
mp 13422 13423 13819
intro 13820
mp 13416 2560 13821
intro 13822
gen 13823
mp 13084 2560 13824
intro 13825
dne 13826
mp 13406 2560 13827
intro 13828
gen 13829
mp 13087 2560 13830
intro 13831
dne 13832
mp 13398 2560 13833
intro 13834
gen 13835
mp 1437 2560 13836
intro 13837
dne 13838
mp 13391 2560 13839
intro 13840
gen 13841
mp 1440 2560 13842
intro 13843
dne 13844
intro 13845
intro 13846
gen 13847
gen 13848
gen 13849
gen 13850
mp 1463 13384 13851
intro 13852
+ 127 161
= 1466 13854
imp 13855 89
all 13856
imp 13857 89
= 1466 161
imp 13859 89
all 13860
imp 13861 89
+ 142 5
= 1433 13863
imp 13864 89
all 13865
imp 13866 89
imp 13867 10394
imp 2219 13868
= 3110 18
imp 13870 89
all 13871
imp 13872 89
imp 13873 4418
imp 3114 13874
all 13875
spec 1417 127 2560
spec 13876 17 13877
spec 13869 163 13878
= 163 163
spec 13860 5 2560
mp 13880 13881 4614
intro 13882
mp 13862 13879 13883
= 341 1419
spec 13856 1 2560
= 1 13854
refl 1419
law 13888
subst 13887 1419 1420 2560 13889
+ 0 1464
= 1 13891
= 13891 1
+ 0 1045
spec 3 1045 2560
= 13891 2
refl 1420
law 13897
subst 13896 341 1045 11434 13898
subst 13893 13894 1045 13895 13899
subst 13892 1420 1045 13900 13898
subst 9467 1045 1420 13901 11434
subst 9467 1420 1419 13890 13902
mp 13885 13886 13903
intro 13904
mp 13858 13884 13905
mp 1491 2560 13906
intro 13907
gen 13908
mp 1423 2560 13909
intro 13910
dne 13911
mp 345 2560 13912
intro 13913
gen 13914
mp 1426 2560 13915
intro 13916
dne 13917
intro 13918
gen 13919
gen 13920
mp 1430 13853 13921
intro 13922
+ 5 17
= 341 13924
imp 13925 89
all 13926
imp 13927 89
= 1466 18
imp 13929 89
all 13930
imp 13931 89
imp 13932 1836
imp 10772 13933
= 1433 18
imp 13935 89
all 13936
imp 13937 89
imp 13938 2219
imp 2067 13939
all 13940
spec 1412 17 2560
spec 13941 1 13942
spec 13934 5 13943
mp 1408 13944 2560
spec 8992 1 8993
subst 1836 8 13 13946 2560
mp 13928 13945 13947
intro 13948
intro 13949
gen 13950
gen 13951
gen 13952
mp 1418 13923 13953
intro 13954
+ 127 17
= 1466 13956
imp 13957 89
all 13958
+ 142 127
+ 13960 1
= 13961 142
imp 13962 89
all 13963
imp 13964 89
spec 102 142 2560
subst 3114 0 17 4382 13966
intro 13967
= 128 0
imp 13969 89
all 13970
imp 13971 89
spec 1314 17 2560
+ 127 142
+ 13974 1
+ 0 142
= 13975 13976
imp 13977 89
all 13978
imp 13979 89
+ 13863 1
+ 0 5
= 13981 13982
imp 13983 89
all 13984
imp 13985 89
= 143 0
imp 13987 89
all 13988
imp 13989 89
imp 13986 13990
+ 562 1
= 13992 18
imp 13993 89
all 13994
imp 13995 89
imp 13996 8005
all 13997
spec 181 17 2560
spec 13998 0 13999
spec 13991 127 14000
= 13961 13976
imp 14002 89
all 14003
imp 14004 89
= 13975 13960
imp 14006 89
all 14007
imp 14008 89
+ 142 282
+ 14010 1
+ 282 142
= 14011 14012
imp 14013 89
all 14014
imp 14015 89
+ 14012 1
= 14017 5
imp 14018 89
all 14019
imp 14020 89
= 14011 5
imp 14022 89
all 14023
imp 14024 89
imp 14021 14025
imp 14016 14026
+ 0 127
+ 282 599
+ 14029 1
= 14030 17
imp 14031 89
all 14032
imp 14033 89
= 14030 5
imp 14035 89
all 14036
imp 14037 89
imp 123 14038
imp 14034 14039
all 14040
+ 17 127
spec 140 14042 2560
spec 14041 13956 14043
spec 14027 14028 14044
= 14042 13956
= 13974 1
imp 14047 14025
spec 125 14042 2560
spec 14048 13956 14049
= 1 13960
spec 8406 17 8407
refl 13956
law 14053
subst 14051 13956 14042 14052 14054
mp 14046 14050 14055
mp 14009 14045 14056
= 143 13976
imp 14058 89
all 14059
imp 14060 89
= 14017 282
imp 14062 89
all 14063
imp 14064 89
imp 8009 14021
imp 14065 14066
+ 599 282
+ 14068 1
= 14069 17
imp 14070 89
all 14071
imp 14072 89
= 14069 5
imp 14074 89
all 14075
imp 14076 89
imp 123 14077
imp 14073 14078
all 14079
spec 140 13956 2560
spec 14080 127 14081
spec 14067 14028 14082
mp 13965 14083 2560
= 127 14028
spec 8612 14028 8613
= 1 13976
spec 3 127 2560
refl 14028
law 14089
subst 14087 14028 127 14088 14090
mp 14085 14086 14091
mp 14061 14084 14092
mp 14005 14057 14093
mp 13980 14001 14094
mp 13972 13973 14095
mp 1340 13968 14096
intro 14097
= 4662 142
imp 14099 89
all 14100
imp 14101 89
= 13961 1431
imp 14103 89
all 14104
imp 14105 89
= 14017 5802
imp 14107 89
all 14108
imp 14109 89
= 5803 5
imp 14111 89
all 14112
imp 14113 89
imp 14114 14021
imp 14110 14115
spec 14080 1466 14081
spec 14116 127 14117
= 13956 1466
= 13960 1
imp 14120 14021
spec 125 13956 2560
spec 14121 1466 14122
= 1 1431
refl 1466
law 14125
subst 14124 1466 13956 2560 14126
mp 14119 14123 14127
mp 14106 14118 14128
= 5694 142
imp 14130 89
all 14131
imp 14132 89
= 4662 5693
imp 14134 89
all 14135
imp 14136 89
= 5803 9787
imp 14138 89
all 14139
imp 14140 89
+ 9787 1
= 14142 5
imp 14143 89
all 14144
imp 14145 89
imp 14146 14114
imp 14141 14147
+ 13114 1
= 14149 17
imp 14150 89
all 14151
imp 14152 89
= 14149 5
imp 14154 89
all 14155
imp 14156 89
imp 123 14157
imp 14153 14158
all 14159
spec 140 1466 2560
spec 14160 1464 14161
spec 14148 127 14162
= 3147 606
imp 14164 89
all 14165
imp 14166 89
= 8669 7560
imp 14168 89
all 14169
imp 14170 89
imp 123 14171
imp 14167 14172
all 14173
= 3295 127
imp 14175 89
all 14176
imp 14177 89
+ 13435 1
= 14179 163
imp 14180 89
all 14181
imp 14182 89
imp 123 14183
imp 14178 14184
all 14185
all 14186
spec 172 142 2560
spec 14187 142 14188
spec 14174 1 14189
spec 8662 5 14190
spec 107 142 2560
mp 5790 14191 14192
imp 375 367
spec 221 5 2560
spec 14194 1 14195
mp 215 14196 2560
mp 219 14193 14197
mp 14137 14163 14198
= 1464 127
= 5693 1
imp 14201 14146
spec 125 1464 2560
spec 14202 127 14203
mp 14200 14204 2560
mp 14133 14199 14205
mp 14102 14129 14206
mp 13965 14098 14207
mp 11509 2560 14208
intro 14209
= 3110 142
imp 14211 89
all 14212
imp 14213 89
spec 14212 1 2560
= 11875 13960
+ 1 7532
= 14217 8394
= 7532 142
imp 14218 14219
+ 1 8668
= 14221 13
= 8668 5
imp 14222 14223
all 14224
spec 46 1433 2560
spec 14225 127 14226
spec 14220 142 14227
= 12787 1
+ 5693 1433
+ 9787 7532
= 14231 1
* 282 25
* 599 150
= 14234 1
= 14234 3110
refl 14233
law 14237
subst 14236 25 5 2560 14238
subst 14235 1431 13960 2560 14239
= 1 14234
* 599 128
+ 9787 3110
= 14242 14243
* 606 8
+ 7560 3219
= 14245 14246
all 14247
spec 74 282 2560
spec 14248 17 14249
spec 14244 1 14250
subst 14241 14233 14230 14251 14238
subst 14232 14233 13960 14240 14252
= 12787 14217
= 1 9787
refl 5693
law 14256
subst 14255 5693 142 2560 14257
refl 11875
law 14259
subst 14254 142 5693 14258 14260
subst 14229 14230 13960 14253 14261
mp 14216 14228 14262
mp 11506 14215 14263
intro 14264
mp 14214 2560 14265
intro 14266
gen 14267
mp 122 2560 14268
intro 14269
dne 14270
mp 11509 2560 14271
intro 14272
mp 215 14210 14273
intro 14274
dne 14275
mp 11509 2560 14276
intro 14277
gen 14278
mp 13959 2560 14279
intro 14280
dne 14281
mp 10772 2560 14282
intro 14283
gen 14284
mp 344 2560 14285
intro 14286
dne 14287
intro 14288
intro 14289
gen 14290
gen 14291
gen 14292
mp 1413 13955 14293
intro 14294
mp 1384 2560 2560
intro 14296
intro 14297
mp 1386 2560 14298
intro 14299
dne 14300
mp 1383 14301 3727
intro 14302
dne 14303
mp 371 2560 14304
mp 1386 2560 12834
intro 14306
dne 14307
mp 503 2560 14308
imp 584 503
imp 455 14310
all 14311
imp 14312 89
imp 2586 14313
imp 14314 89
imp 14315 89
imp 2774 14316
mp 14315 2560 2560
intro 14318
intro 14319
mp 14317 2560 14320
intro 14321
dne 14322
mp 14312 2560 2560
intro 14324
intro 14325
mp 14314 14323 14326
intro 14327
dne 14328
spec 14311 1 14329
mp 584 14330 2560
mp 503 14331 2560
intro 14332
intro 14333
gen 14334
mp 1390 14309 14335
intro 14336
mp 1393 14305 14337
intro 14338
intro 14339
gen 14340
gen 14341
gen 14342
mp 1400 14295 14343
intro 14344
imp 1354 89
all 14346
imp 14347 89
imp 12057 89
all 14349
imp 14350 89
spec 14349 1 2560
imp 1533 12057
imp 1574 12082
all 14354
imp 2925 12108
all 14356
all 14357
spec 1358 127 2560
spec 14358 17 14359
spec 14355 5 14360
spec 14353 1 14361
mp 1330 14362 2560
mp 1354 14352 14363
intro 14364
mp 14351 2560 14365
intro 14366
gen 14367
mp 1332 2560 14368
intro 14369
dne 14370
mp 14348 2560 14371
intro 14372
gen 14373
mp 1335 12586 14374
intro 14375
dne 14376
mp 1376 2560 14377
intro 14378
= 5 5
imp 206 14380
+ 59 17
= 14382 17
imp 14383 89
all 14384
imp 14385 89
imp 14386 89
imp 201 14387
imp 14388 89
imp 332 14389
imp 14390 89
imp 14381 14391
imp 14392 89
spec 1374 5 2560
intro 6201
mp 14381 2560 14395
mp 14390 14396 12644
intro 14397
mp 14393 14394 14398
intro 14399
mp 1376 2560 14400
intro 14401
mp 207 14379 14402
intro 14403
dne 14404
gen 14405
gen 14406
mp 1378 14345 14407
intro 14408
mp 1342 2560 12677
mp 510 2560 12671
spec 1345 5 2560
mp 1329 2560 12184
intro 14413
dne 14414
mp 1327 14412 14415
intro 14416
mp 1347 14411 14417
intro 14418
intro 14419
mp 1351 14410 14420
intro 14421
intro 14422
gen 14423
gen 14424
gen 14425
gen 14426
mp 1359 14409 14427
intro 14428
spec 425 1 2560
mp 332 14430 2560
imp 2143 89
all 14432
imp 14433 89
imp 2247 89
all 14435
imp 14436 89
subst 1264 5 208 2560 6201
+ 12394 5
= 14439 142
imp 14440 89
all 14441
imp 14442 89
imp 14443 89
imp 4990 14444
imp 14445 89
imp 14446 89
all 14447
spec 403 1 2560
spec 402 17 14449
+ 1950 1
= 14451 282
imp 14452 89
imp 11666 14453
imp 14454 89
imp 14455 89
all 14456
imp 14457 89
imp 14458 89
all 14459
imp 14460 89
= 7 650
imp 14462 89
all 14463
imp 14464 89
+ 655 1
= 14466 599
imp 14467 89
imp 14465 14468
imp 14469 89
imp 14470 89
all 14471
imp 14472 89
imp 14473 89
all 14474
imp 14475 89
spec 14474 1 2560
imp 673 14441
imp 14478 89
spec 14456 5 2560
mp 673 2560 2560
mp 14440 14481 2560
intro 14482
mp 14479 14480 14483
intro 14484
mp 14458 14477 14485
intro 14486
mp 14476 2560 14487
intro 14488
gen 14489
mp 14442 2560 14490
intro 14491
dne 14492
intro 14493
mp 14443 2560 2560
intro 14495
intro 14496
mp 14445 2560 14497
intro 14498
dne 14499
mp 14443 14494 14500
intro 14501
mp 4990 2560 2560
intro 14503
intro 14504
mp 14445 2560 14505
intro 14506
dne 14507
mp 4990 14502 14508
intro 14509
mp 14446 14510 2560
mp 14461 2560 14511
intro 14512
gen 14513
mp 14448 14450 14514
intro 14515
dne 14516
subst 14437 208 5 14438 14517
mp 14434 2560 14518
intro 14519
gen 14520
mp 211 14431 14521
intro 14522
dne 14523
intro 14524
gen 14525
gen 14526
mp 1339 14429 14527
intro 14528
mp 102 2560 11267
mp 92 2560 5143
gen 9344
mp 1318 14531 14532
intro 14533
mp 1321 14530 14534
intro 14535
gen 14536
mp 1325 14529 14537
intro 14538
spec 229 1 2560
spec 228 0 14540
mp 1313 14541 2560
mp 112 14542 5026
intro 14543
gen 14544
mp 1315 14539 14545
intro 14546
spec 1303 1 2560
spec 1302 51 14548
mp 1308 14549 2560
mp 97 14550 10980
intro 14551
gen 14552
mp 1310 14547 14553
intro 14554
imp 367 1576
imp 136 14556
spec 229 5 2560
spec 14557 1 14558
imp 207 136
imp 1408 14560
spec 1293 5 2560
spec 14561 1 14562
mp 1215 14563 2560
mp 207 14564 2560
mp 123 14559 14565
mp 2333 6644 2560
mp 219 14566 14567
mp 119 2560 14568
intro 14569
subst 119 0 5 6630 2560
intro 14571
= 48 17
imp 14573 89
all 14574
imp 14575 89
spec 1299 5 2560
subst 503 1 0 2560 2560
mp 14576 14577 14578
mp 1360 14572 14579
subst 1275 1 5 14580 5072
mp 119 2560 14581
intro 14582
mp 207 14570 14583
intro 14584
dne 14585
mp 119 2560 14586
intro 14587
subst 1576 0 1 5159 2560
intro 14589
mp 206 14590 6698
mp 119 2560 14591
intro 14592
mp 2333 14588 14593
intro 14594
dne 14595
intro 14596
intro 14597
gen 14598
gen 14599
mp 1304 14555 14600
intro 14601
spec 49 1 2560
= 1 12200
refl 48
law 14605
subst 14604 48 5 2560 14606
subst 1576 48 0 14603 14607
mp 1360 2560 14608
intro 14609
gen 14610
mp 1297 2560 14611
intro 14612
dne 14613
intro 14614
gen 14615
mp 1300 14602 14616
intro 14617
= 2136 17
imp 14619 89
all 14620
imp 14621 89
= 128 163
imp 14623 89
all 14624
imp 14625 89
= 143 161
imp 14627 89
all 14628
imp 14629 89
= 162 5
imp 14631 89
all 14632
imp 14633 89
imp 14634 722
imp 14630 14635
spec 8012 70 8013
spec 14636 5 14637
= 143 1464
imp 14639 89
all 14640
imp 14641 89
imp 332 14642
spec 362 17 2560
spec 14643 1 14644
mp 332 14645 5051
mp 14626 14638 14646
imp 13037 14634
spec 125 70 2560
spec 14648 5 14649
mp 1212 14650 2560
mp 14622 14647 14651
intro 14652
= 163 341
subst 14654 1 0 2560 7238
subst 13037 8265 0 12024 14655
subst 1576 70 0 14656 13050
mp 1360 2560 14657
intro 14658
mp 207 14653 14659
mp 132 2560 14660
intro 14661
gen 14662
mp 1214 2560 14663
intro 14664
dne 14665
intro 14666
intro 14667
gen 14668
gen 14669
mp 1294 14618 14670
intro 14671
intro 5282
intro 14673
mp 1269 2560 14674
intro 14675
dne 14676
mp 1262 6198 14677
mp 6197 14678 6202
intro 14679
mp 2261 6223 14680
intro 14681
mp 1282 2560 14682
mp 1283 14683 11002
intro 14684
intro 14685
intro 14686
gen 14687
gen 14688
mp 1290 14672 14689
intro 14690
imp 2599 1246
imp 14692 89
imp 14693 89
imp 262 14694
imp 14695 89
imp 14696 89
all 14697
imp 14698 89
imp 14699 89
all 14700
imp 14701 89
s 4399
+ 14703 1
= 14704 1232
imp 14705 89
all 14706
imp 14707 89
+ 1237 4399
= 17 14709
imp 14710 89
all 14711
imp 14712 89
imp 14713 89
imp 14708 14714
imp 14715 89
imp 14716 89
imp 2599 14717
imp 14718 89
imp 14719 89
imp 262 14720
imp 14721 89
imp 14722 89
all 14723
imp 14724 89
imp 14725 89
all 14726
imp 14727 89
imp 966 14728
spec 917 1 2560
spec 916 0 14730
spec 14729 51 14731
spec 317 1 2560
mp 317 14732 14733
subst 14702 55 1 6115 14734
gen 14735
mp 1258 14691 14736
intro 14737
imp 4343 89
all 14739
imp 770 3175
all 14741
all 14742
imp 14743 864
imp 14744 89
imp 14745 89
imp 262 14746
imp 14747 89
imp 14748 89
all 14749
imp 14750 89
imp 14751 89
all 14752
imp 14753 89
imp 14754 89
all 14755
imp 14756 89
spec 922 282 2560
spec 14757 1 14758
= 1949 2182
imp 14760 89
all 14761
imp 14762 89
+ 2187 282
= 17 14764
imp 14765 89
all 14766
imp 14767 89
imp 14768 89
imp 14763 14769
imp 14770 89
imp 14771 89
imp 7829 14772
imp 14773 89
imp 14774 89
imp 262 14775
imp 14776 89
imp 14777 89
all 14778
imp 14779 89
imp 14780 89
all 14781
imp 14782 89
s 9787
+ 14784 1
= 14785 2182
imp 14786 89
all 14787
imp 14788 89
+ 2187 9787
= 17 14790
imp 14791 89
all 14792
imp 14793 89
imp 14794 89
imp 14789 14795
imp 14796 89
imp 14797 89
imp 7829 14798
imp 14799 89
imp 14800 89
imp 262 14801
imp 14802 89
imp 14803 89
all 14804
imp 14805 89
imp 14806 89
all 14807
imp 14808 89
s 9851
+ 14810 1
= 14811 3075
imp 14812 89
all 14813
imp 14814 89
+ 3080 9851
= 17 14816
imp 14817 89
all 14818
imp 14819 89
imp 14820 89
imp 14815 14821
imp 14822 89
imp 14823 89
imp 7856 14824
imp 14825 89
imp 14826 89
imp 262 14827
imp 14828 89
imp 14829 89
all 14830
imp 14831 89
imp 14832 89
all 14833
imp 14834 89
imp 7878 9467
imp 14835 14836
imp 3158 3323
all 14838
all 14839
imp 14840 4748
imp 14841 89
imp 14842 89
imp 262 14843
imp 14844 89
imp 14845 89
all 14846
imp 14847 89
imp 14848 89
all 14849
imp 14850 89
imp 14840 3195
imp 14852 89
imp 14853 89
imp 262 14854
imp 14855 89
imp 14856 89
all 14857
imp 14858 89
imp 14859 89
all 14860
imp 14861 89
imp 14862 119
imp 14851 14863
all 14864
imp 4589 1069
imp 14866 89
imp 14867 89
imp 262 14868
imp 14869 89
imp 14870 89
all 14871
imp 14872 89
imp 14873 89
all 14874
imp 14875 89
imp 4600 119
imp 14876 14877
all 14878
all 14879
spec 1085 599 2560
spec 14880 142 14881
spec 14865 341 14882
spec 14837 17 14883
imp 598 3175
all 14885
all 14886
= 14811 1951
imp 14888 89
all 14889
imp 14890 89
+ 1956 9851
= 17 14892
imp 14893 89
all 14894
imp 14895 89
imp 14896 89
imp 14891 14897
imp 14898 89
imp 14899 89
imp 14887 14900
imp 14901 89
imp 14902 89
imp 262 14903
imp 14904 89
imp 14905 89
all 14906
imp 14907 89
imp 14908 89
all 14909
imp 14910 89
+ 3053 606
= 184 14912
imp 14913 89
all 14914
imp 14915 89
imp 14916 3175
all 14917
all 14918
s 13114
+ 14920 1
+ 810 282
s 14922
* 14923 5
s 14924
= 14921 14925
imp 14926 89
all 14927
imp 14928 89
* 1 14925
+ 14930 13114
= 17 14931
imp 14932 89
all 14933
imp 14934 89
imp 14935 89
imp 14929 14936
imp 14937 89
imp 14938 89
imp 14919 14939
imp 14940 89
imp 14941 89
imp 262 14942
imp 14943 89
imp 14944 89
all 14945
imp 14946 89
imp 14947 89
all 14948
imp 14949 89
imp 4218 14950
+ 3159 599
= 184 14952
imp 14953 89
all 14954
imp 14955 89
imp 14956 3323
all 14957
all 14958
s 7577
+ 14960 1
+ 2008 142
s 14962
* 14963 5
s 14964
= 14961 14965
imp 14966 89
all 14967
imp 14968 89
* 1 14965
+ 14970 7577
= 17 14971
imp 14972 89
all 14973
imp 14974 89
imp 14975 89
imp 14969 14976
imp 14977 89
imp 14978 89
imp 14959 14979
imp 14980 89
imp 14981 89
imp 262 14982
imp 14983 89
imp 14984 89
all 14985
imp 14986 89
imp 14987 89
all 14988
imp 14989 89
imp 9744 14990
all 14991
= 2268 3075
imp 14993 89
all 14994
imp 14995 89
+ 3080 599
= 17 14997
imp 14998 89
all 14999
imp 15000 89
imp 15001 89
imp 14996 15002
imp 15003 89
imp 15004 89
imp 3072 15005
imp 15006 89
imp 15007 89
imp 262 15008
imp 15009 89
imp 15010 89
all 15011
imp 15012 89
imp 15013 89
all 15014
imp 15015 89
imp 770 3467
all 15017
all 15018
imp 15019 864
imp 15020 89
imp 15021 89
imp 262 15022
imp 15023 89
imp 15024 89
all 15025
imp 15026 89
imp 15027 89
all 15028
imp 15029 89
+ 3307 599
= 184 15031
imp 15032 89
all 15033
imp 15034 89
imp 15035 3467
all 15036
all 15037
+ 3053 142
s 15039
* 15040 5
s 15041
= 1127 15042
imp 15043 89
all 15044
imp 15045 89
* 1 15042
+ 15047 1125
= 17 15048
imp 15049 89
all 15050
imp 15051 89
imp 15052 89
imp 15046 15053
imp 15054 89
imp 15055 89
imp 15038 15056
imp 15057 89
imp 15058 89
imp 262 15059
imp 15060 89
imp 15061 89
all 15062
imp 15063 89
imp 15064 89
all 15065
imp 15066 89
imp 15030 15067
all 15068
all 15069
imp 3206 15070
imp 770 4546
all 15072
all 15073
imp 15074 864
imp 15075 89
imp 15076 89
imp 262 15077
imp 15078 89
imp 15079 89
all 15080
imp 15081 89
imp 15082 89
all 15083
imp 15084 89
imp 1121 4546
all 15086
all 15087
imp 15088 1145
imp 15089 89
imp 15090 89
imp 262 15091
imp 15092 89
imp 15093 89
all 15094
imp 15095 89
imp 15096 89
all 15097
imp 15098 89
imp 15085 15099
all 15100
all 15101
imp 9744 15102
all 15103
spec 1162 599 2560
spec 15104 282 15105
spec 15071 127 15106
mp 15016 15107 2560
spec 14992 5 15108
spec 14951 1 15109
mp 4343 15110 2560
subst 14911 562 142 2560 15111
mp 14809 14884 15112
mp 14783 15113 2560
= 341 341
= 1466 1464
imp 15116 89
spec 15117 1 2560
mp 15115 15118 9456
intro 15119
subst 2219 341 17 15114 15120
mp 1491 2560 15121
intro 15122
gen 15123
mp 14740 14759 15124
intro 15125
dne 15126
mp 345 2560 15127
intro 15128
gen 15129
mp 146 2560 15130
intro 15131
dne 15132
intro 15133
intro 15134
intro 15135
gen 15136
gen 15137
gen 15138
gen 15139
gen 15140
mp 1223 14738 15141
intro 15142
+ 777 876
= 184 15144
imp 15145 89
all 15146
imp 15147 89
imp 15148 1102
all 15149
all 15150
+ 599 648
s 15152
* 15153 5
s 15154
= 1127 15155
imp 15156 89
all 15157
imp 15158 89
* 1 15155
+ 15160 1125
= 17 15161
imp 15162 89
all 15163
imp 15164 89
imp 15165 89
imp 15159 15166
imp 15167 89
imp 15168 89
imp 15151 15169
imp 15170 89
imp 15171 89
imp 262 15172
imp 15173 89
imp 15174 89
all 15175
imp 15176 89
imp 15177 89
all 15178
imp 15179 89
imp 7401 15180
all 15181
imp 1158 15182
all 15183
+ 606 0
= 184 15185
imp 15186 89
all 15187
imp 15188 89
imp 15189 1014
all 15190
all 15191
s 1560
+ 15193 1
+ 282 0
s 15195
* 15196 5
s 15197
= 15194 15198
imp 15199 89
all 15200
imp 15201 89
* 1 15198
+ 15203 1560
= 17 15204
imp 15205 89
all 15206
imp 15207 89
imp 15208 89
imp 15202 15209
imp 15210 89
imp 15211 89
imp 15192 15212
imp 15213 89
imp 15214 89
imp 262 15215
imp 15216 89
imp 15217 89
all 15218
imp 15219 89
imp 15220 89
all 15221
imp 15222 89
imp 7296 15223
all 15224
ind 1158
+ 777 0
= 184 15227
imp 15228 89
all 15229
imp 15230 89
imp 15231 1102
all 15232
all 15233
+ 599 0
s 15235
* 15236 5
s 15237
= 752 15238
imp 15239 89
all 15240
imp 15241 89
* 1 15238
+ 15243 127
= 17 15244
imp 15245 89
all 15246
imp 15247 89
imp 15248 89
imp 15242 15249
imp 15250 89
imp 15251 89
imp 15234 15252
imp 15253 89
imp 15254 89
imp 262 15255
imp 15256 89
imp 15257 89
all 15258
imp 15259 89
imp 15260 89
all 15261
imp 15262 89
spec 6998 1 6999
mp 7296 15264 2560
subst 1275 1 51 15265 5072
subst 5585 51 1 15266 5586
subst 3938 59 5 15267 3943
imp 7003 1965
imp 15269 89
imp 15270 89
imp 262 15271
imp 15272 89
imp 15273 89
all 15274
imp 15275 89
imp 15276 89
all 15277
imp 15278 89
= 1 8449
refl 8447
law 15281
subst 15280 8447 17 8453 15282
subst 15279 17 8447 15283 2560
subst 15263 5 59 15268 15284
intro 15285
gen 15286
mp 15225 15226 15287
imp 1793 2024
all 15289
all 15290
imp 15291 1813
imp 15292 89
imp 15293 89
imp 262 15294
imp 15295 89
imp 15296 89
all 15297
imp 15298 89
imp 15299 89
all 15300
imp 15301 89
imp 1167 3069
all 15303
all 15304
imp 15305 2040
imp 15306 89
imp 15307 89
imp 262 15308
imp 15309 89
imp 15310 89
all 15311
imp 15312 89
imp 15313 89
all 15314
imp 15315 89
= 5 9696
imp 15317 89
imp 15316 15318
imp 15319 89
imp 15320 89
all 15321
imp 15322 89
imp 15302 15323
imp 880 3069
all 15325
all 15326
imp 15327 983
imp 15328 89
imp 15329 89
imp 262 15330
imp 15331 89
imp 15332 89
all 15333
imp 15334 89
imp 15335 89
all 15336
imp 15337 89
= 5 9798
imp 15339 89
imp 4218 15340
imp 15341 89
imp 15342 89
all 15343
imp 15344 89
imp 15338 15345
all 15346
spec 1055 142 2560
spec 15347 5 15348
spec 15324 1 15349
mp 7401 15350 2560
+ 810 1789
= 184 15352
imp 15353 89
all 15354
imp 15355 89
imp 15356 2024
all 15357
all 15358
+ 606 650
s 15360
* 15361 5
s 15362
= 10054 15363
imp 15364 89
all 15365
imp 15366 89
* 1 15363
+ 15368 10052
= 17 15369
imp 15370 89
all 15371
imp 15372 89
imp 15373 89
imp 15367 15374
imp 15375 89
imp 15376 89
imp 15359 15377
imp 15378 89
imp 15379 89
imp 262 15380
imp 15381 89
imp 15382 89
all 15383
imp 15384 89
imp 15385 89
all 15386
imp 15387 89
+ 2008 3073
= 184 15389
imp 15390 89
all 15391
imp 15392 89
imp 15393 3069
all 15394
all 15395
s 15144
* 15397 5
s 15398
= 752 15399
imp 15400 89
all 15401
imp 15402 89
* 1 15399
+ 15404 127
= 17 15405
imp 15406 89
all 15407
imp 15408 89
imp 15409 89
imp 15403 15410
imp 15411 89
imp 15412 89
imp 15396 15413
imp 15414 89
imp 15415 89
imp 262 15416
imp 15417 89
imp 15418 89
all 15419
imp 15420 89
imp 15421 89
all 15422
imp 15423 89
* 341 282
* 1464 599
= 15426 1
* 127 7402
* 142 924
= 15429 1466
subst 1264 5 7402 2560 6201
refl 15428
law 15432
subst 15430 7402 5 15431 15433
* 1 884
= 1 15429
= 15429 1
* 1045 282
spec 11428 282 11429
= 15426 9696
refl 15425
law 15441
subst 15440 341 1045 11434 15442
= 1 15426
spec 11440 282 11441
subst 15444 15425 15428 15445 15442
subst 15437 15425 15438 15443 15446
subst 15437 15438 15435 15439 15447
subst 15436 15428 15435 15448 15433
subst 15427 15438 15435 15439 15443
subst 15427 15435 15428 15449 15450
subst 15427 15428 163 15434 15451
imp 598 3069
all 15453
all 15454
* 9851 810
s 15456
+ 15457 1
= 15458 1951
imp 15459 89
all 15460
imp 15461 89
+ 1956 15456
= 17 15463
imp 15464 89
all 15465
imp 15466 89
imp 15467 89
imp 15462 15468
imp 15469 89
imp 15470 89
imp 15455 15471
imp 15472 89
imp 15473 89
imp 262 15474
imp 15475 89
imp 15476 89
all 15477
imp 15478 89
imp 15479 89
all 15480
imp 15481 89
s 148
+ 142 183
+ 282 127
s 15485
= 15486 1
+ 51 13782
+ 282 386
= 1 15489
= 15489 1
+ 142 8400
+ 282 8402
= 15493 1
+ 51 148
+ 51 15485
= 15496 319
spec 13235 17 13236
refl 15495
law 15499
subst 15497 148 13782 15498 15500
+ 282 319
+ 51 2001
= 15502 15503
spec 13478 51 13479
spec 15504 17 15505
subst 15494 15495 15488 15501 15506
= 15489 2001
refl 15484
law 15509
subst 15508 183 8400 8463 15510
subst 15491 15492 15488 15507 15511
subst 15490 15484 15488 15512 15510
+ 13782 51
+ 127 282
+ 15515 51
= 15516 1
+ 17 10246
+ 127 319
+ 51 128
= 15519 15520
+ 142 8
+ 5 143
= 15522 15523
all 15524
spec 34 17 2560
spec 15525 51 15526
spec 15521 142 15527
+ 17 10273
+ 282 51
+ 127 15530
= 15531 128
spec 13235 51 13236
refl 15529
law 15534
subst 15532 10273 10246 15533 15535
+ 15515 1
+ 127 2001
= 15537 15538
= 13981 15522
all 15540
spec 23 17 2560
spec 15541 142 15542
spec 15539 51 15543
subst 15517 15529 15518 15536 15544
subst 15517 15518 15488 15528 15545
s 13782
= 1 15516
+ 13782 0
s 15549
+ 15515 0
s 15551
= 15552 208
add0 13782
law 15554
refl 15550
law 15556
subst 15553 15549 13782 15555 15557
addS 13782 0
law 15559
subst 15517 15550 15547 15558 15560
refl 15514
law 15562
subst 15548 15514 15547 15561 15563
= 15486 208
refl 15483
law 15566
subst 15565 148 13782 15498 15567
subst 15487 15547 15514 15564 15568
subst 15487 15514 15488 15546 15569
subst 15487 15488 15484 15513 15570
+ 810 606
= 184 15572
imp 15573 89
all 15574
imp 15575 89
imp 15576 2024
all 15577
all 15578
+ 606 282
s 15580
* 15581 5
s 15582
= 14785 15583
imp 15584 89
all 15585
imp 15586 89
* 1 15583
+ 15588 9787
= 17 15589
imp 15590 89
all 15591
imp 15592 89
imp 15593 89
imp 15587 15594
imp 15595 89
imp 15596 89
imp 15579 15597
imp 15598 89
imp 15599 89
imp 262 15600
imp 15601 89
imp 15602 89
all 15603
imp 15604 89
imp 15605 89
all 15606
imp 15607 89
+ 2008 777
= 184 15609
imp 15610 89
all 15611
imp 15612 89
imp 15613 3069
all 15614
all 15615
s 1117
* 15617 5
s 15618
= 752 15619
imp 15620 89
all 15621
imp 15622 89
* 1 15619
+ 15624 127
= 17 15625
imp 15626 89
all 15627
imp 15628 89
imp 15629 89
imp 15623 15630
imp 15631 89
imp 15632 89
imp 15616 15633
imp 15634 89
imp 15635 89
imp 262 15636
imp 15637 89
imp 15638 89
all 15639
imp 15640 89
imp 15641 89
all 15642
imp 15643 89
s 15609
= 184 15645
imp 15646 89
all 15647
imp 15648 89
imp 15649 3069
all 15650
all 15651
s 15617
* 15653 5
s 15654
= 9671 15655
imp 15656 89
all 15657
imp 15658 89
* 1 15655
+ 15660 9669
= 17 15661
imp 15662 89
all 15663
imp 15664 89
imp 15665 89
imp 15659 15666
imp 15667 89
imp 15668 89
imp 15652 15669
imp 15670 89
imp 15671 89
imp 262 15672
imp 15673 89
imp 15674 89
all 15675
imp 15676 89
imp 15677 89
all 15678
imp 15679 89
imp 15644 15680
imp 880 3175
all 15682
all 15683
= 9705 889
imp 15685 89
all 15686
imp 15687 89
+ 894 9703
= 17 15689
imp 15690 89
all 15691
imp 15692 89
imp 15693 89
imp 15688 15694
imp 15695 89
imp 15696 89
imp 15684 15697
imp 15698 89
imp 15699 89
imp 262 15700
imp 15701 89
imp 15702 89
all 15703
imp 15704 89
imp 15705 89
all 15706
imp 15707 89
imp 14754 15708
all 15709
spec 917 282 2560
spec 15710 148 15711
spec 15681 341 15712
= 14921 15619
imp 15714 89
all 15715
imp 15716 89
+ 15624 13114
= 17 15718
imp 15719 89
all 15720
imp 15721 89
imp 15722 89
imp 15717 15723
imp 15724 89
imp 15725 89
imp 15616 15726
imp 15727 89
imp 15728 89
imp 262 15729
imp 15730 89
imp 15731 89
all 15732
imp 15733 89
imp 15734 89
all 15735
imp 15736 89
imp 15316 15737
spec 15738 1 2560
mp 2714 15739 2560
mp 15608 15713 15740
subst 15482 15483 15484 15571 15741
subst 15424 15425 163 15452 15742
intro 15743
mp 7403 2560 2560
intro 15745
intro 15746
mp 7405 2560 15747
intro 15748
dne 15749
mp 7403 15744 15750
intro 15751
mp 2714 2560 2560
intro 15753
intro 15754
mp 7405 2560 15755
intro 15756
dne 15757
mp 2714 15752 15758
intro 15759
mp 7406 15760 2560
mp 15388 2560 15761
intro 15762
gen 15763
mp 7408 15351 15764
intro 15765
dne 15766
intro 15767
gen 15768
intro 15769
gen 15770
mp 15184 15288 15771
intro 15772
gen 15773
gen 15774
gen 15775
mp 1163 15143 15776
intro 15777
imp 1824 119
imp 10461 15779
all 15780
all 15781
imp 1084 15782
all 15783
= 649 249
imp 15785 89
all 15786
imp 15787 89
+ 254 142
= 17 15789
imp 15790 89
all 15791
imp 15792 89
imp 15793 89
imp 15788 15794
imp 15795 89
imp 15796 89
imp 7274 15797
imp 15798 89
imp 15799 89
imp 262 15800
imp 15801 89
imp 15802 89
all 15803
imp 15804 89
imp 15805 89
all 15806
imp 15807 89
imp 7285 119
imp 15808 15809
all 15810
all 15811
ind 1084
mp 7285 7299 2560
subst 1275 1 51 15814 5072
spec 7297 5 7298
mp 15808 15816 2560
subst 1576 51 1 15815 15817
intro 15818
intro 15819
gen 15820
gen 15821
mp 15812 15813 15822
= 17 4403
imp 15824 89
imp 2100 15825
imp 15826 89
imp 15827 89
all 15828
imp 2207 7404
imp 15830 89
imp 15831 89
all 15832
imp 15833 89
imp 10475 15834
imp 10676 983
imp 15836 89
imp 15837 89
imp 262 15838
imp 15839 89
imp 15840 89
all 15841
imp 15842 89
imp 15843 89
all 15844
imp 15845 89
imp 7771 15318
imp 15847 89
imp 15848 89
all 15849
imp 15850 89
imp 15846 15851
all 15852
spec 1055 127 2560
spec 15853 17 15854
spec 15835 5 15855
mp 10461 15856 2560
= 17 7402
imp 15858 89
imp 2207 15859
imp 15860 89
imp 15861 89
all 15862
imp 3100 15318
imp 15864 89
imp 15865 89
all 15866
imp 15867 89
imp 10492 15868
spec 15347 127 15348
spec 15869 5 15870
mp 10607 15871 2560
= 13125 1
mp 15858 2560 2560
intro 15874
intro 15875
mp 15860 2560 15876
intro 15877
dne 15878
subst 1341 17 7402 15879 4381
= 13125 9696
= 1949 3075
imp 15882 89
all 15883
imp 15884 89
+ 3080 282
= 17 15886
imp 15887 89
all 15888
imp 15889 89
imp 15890 89
imp 15885 15891
imp 15892 89
imp 15893 89
imp 3072 15894
imp 15895 89
imp 15896 89
imp 262 15897
imp 15898 89
imp 15899 89
all 15900
imp 15901 89
imp 15902 89
all 15903
imp 15904 89
imp 3100 1576
imp 15905 15906
imp 3206 119
imp 4759 15908
all 15909
spec 15910 5 2560
spec 15907 1 15911
= 127 283
imp 15913 89
imp 3830 15914
mp 3830 2560 2560
intro 15916
intro 15917
mp 15915 2560 15918
intro 15919
dne 15920
mp 3830 15912 15921
mp 2207 2560 2560
intro 15923
intro 15924
mp 15860 2560 15925
intro 15926
dne 15927
mp 2207 15922 15928
refl 283
law 15930
subst 15881 5 1 15929 15931
subst 15873 7402 17 15880 15932
mp 15913 2560 2560
intro 15934
intro 15935
mp 15915 2560 15936
intro 15937
dne 15938
subst 8611 283 17 15933 15939
mp 4388 2560 15940
intro 15941
gen 15942
mp 15863 15872 15943
intro 15944
dne 15945
mp 37 2560 15946
intro 15947
gen 15948
mp 15829 15857 15949
intro 15950
dne 15951
intro 15952
intro 15953
gen 15954
gen 15955
intro 15956
gen 15957
mp 15784 15823 15958
gen 15959
mp 1086 15778 15960
intro 15961
imp 15829 89
= 127 7402
imp 15964 89
imp 2207 15965
imp 15966 89
imp 15967 89
all 15968
imp 15969 89
s 5390
= 7 15971
imp 15972 89
all 15973
imp 15974 89
* 1 15971
+ 15976 5
= 127 15977
imp 15978 89
all 15979
imp 15980 89
imp 15981 89
imp 15975 15982
imp 15983 89
imp 15984 89
all 15985
= 282 274
imp 15987 89
all 15988
imp 15989 89
imp 15990 89
imp 272 15991
imp 15992 89
imp 15993 89
all 15994
imp 15995 89
all 15996
spec 423 5 2560
spec 15997 1 15998
spec 421 127 15999
= 142 9696
imp 16001 89
imp 3100 16002
imp 16003 89
imp 16004 89
all 16005
imp 16006 89
spec 16005 1 2560
= 142 255
imp 16009 89
all 16010
imp 16011 89
imp 16012 89
imp 253 16013
imp 16014 89
= 599 274
imp 16016 89
all 16017
imp 16018 89
imp 16019 89
imp 272 16020
imp 16021 89
= 599 1094
imp 16023 89
all 16024
imp 16025 89
imp 16026 89
imp 1093 16027
imp 16028 89
imp 16022 16029
imp 1167 16030
all 16031
all 16032
= 184 1172
imp 16034 89
all 16035
imp 16036 89
+ 1177 17
= 142 16038
imp 16039 89
all 16040
imp 16041 89
imp 16042 89
imp 16037 16043
imp 16044 89
imp 16045 89
imp 16033 16046
imp 16047 89
imp 16048 89
imp 16015 16049
imp 16050 89
imp 16051 89
all 16052
imp 16053 89
spec 2205 17 2560
= 247 6072
imp 16056 89
all 16057
imp 16058 89
* 1 6072
+ 16060 51
= 127 16061
imp 16062 89
all 16063
imp 16064 89
imp 16065 89
imp 16059 16066
imp 16067 89
* 286 142
s 16069
= 1001 16070
imp 16071 89
all 16072
imp 16073 89
* 1 16070
+ 16075 999
= 282 16076
imp 16077 89
all 16078
imp 16079 89
imp 16080 89
imp 16074 16081
imp 16082 89
imp 834 16083
imp 998 16084
all 16085
all 16086
imp 16087 15985
imp 16088 89
imp 16089 89
imp 16068 16090
imp 16091 89
spec 16052 5 2560
mp 16068 2560 2560
= 752 3073
imp 16095 89
all 16096
imp 16097 89
= 7 471
imp 16099 89
all 16100
imp 16101 89
* 1 471
+ 16103 5
= 599 16104
imp 16105 89
all 16106
imp 16107 89
imp 16108 89
imp 16102 16109
imp 16110 89
* 2400 282
s 16112
= 1089 16113
imp 16114 89
all 16115
imp 16116 89
* 1 16113
+ 16118 1087
= 599 16119
imp 16120 89
all 16121
imp 16122 89
imp 16123 89
imp 16117 16124
imp 16125 89
imp 16111 16126
imp 16098 16127
* 286 599
s 16129
= 2011 16130
imp 16131 89
all 16132
imp 16133 89
* 1 16130
+ 16135 2009
= 606 16136
imp 16137 89
all 16138
imp 16139 89
imp 16140 89
imp 16134 16141
imp 16142 89
imp 615 16143
imp 9550 16144
all 16145
spec 16146 5 2560
spec 16128 1 16147
= 3147 1789
imp 16149 89
all 16150
imp 16151 89
= 3295 5
imp 16153 89
all 16154
imp 16155 89
imp 16156 5018
imp 7549 16157
spec 5503 599 5504
spec 16158 876 16159
mp 998 16160 2560
spec 117 599 2560
mp 16152 16161 16162
mp 1793 16148 16163
mp 834 16164 2560
intro 16165
intro 16166
gen 16167
gen 16168
mp 16087 2560 16169
mp 15984 16170 2560
intro 16171
mp 16089 16094 16172
intro 16173
mp 16092 16093 16174
intro 16175
mp 16054 16055 16176
intro 16177
mp 2207 2560 16178
* 1797 17
s 16180
= 926 16181
imp 16182 89
all 16183
imp 16184 89
* 1 16181
+ 16186 924
= 127 16187
imp 16188 89
all 16189
imp 16190 89
imp 16191 89
imp 16185 16192
imp 16193 89
= 649 16181
imp 16195 89
all 16196
imp 16197 89
+ 16186 142
= 127 16199
imp 16200 89
all 16201
imp 16202 89
imp 16203 89
imp 16198 16204
imp 16205 89
* 9609 127
s 16207
= 1949 16208
imp 16209 89
all 16210
imp 16211 89
* 1 16208
+ 16213 282
= 142 16214
imp 16215 89
all 16216
imp 16217 89
imp 16218 89
imp 16212 16219
imp 16220 89
= 7 16208
imp 16222 89
all 16223
imp 16224 89
+ 16213 5
= 142 16226
imp 16227 89
all 16228
imp 16229 89
imp 16230 89
imp 16225 16231
imp 16232 89
imp 16233 8611
imp 16221 16234
* 9554 142
s 16236
= 184 16237
imp 16238 89
all 16239
imp 16240 89
* 1 16237
+ 16242 17
= 282 16243
imp 16244 89
all 16245
imp 16246 89
imp 16247 89
imp 16241 16248
imp 16249 89
= 7 16237
imp 16251 89
all 16252
imp 16253 89
+ 16242 5
= 282 16255
imp 16256 89
all 16257
imp 16258 89
imp 16259 89
imp 16254 16260
imp 16261 89
imp 16262 119
imp 16250 16263
all 16264
= 184 471
imp 16266 89
all 16267
imp 16268 89
+ 16103 17
= 599 16270
imp 16271 89
all 16272
imp 16273 89
imp 16274 89
imp 16269 16275
imp 16276 89
imp 16111 119
imp 16277 16278
all 16279
all 16280
= 606 549
imp 16282 89
all 16283
imp 16284 89
imp 16285 89
imp 547 16286
imp 16287 89
= 606 704
imp 16289 89
all 16290
imp 16291 89
imp 16292 89
imp 703 16293
imp 16294 89
imp 16295 119
imp 16288 16296
all 16297
all 16298
all 16299
spec 717 17 2560
spec 16300 5 16301
spec 16281 648 16302
spec 16265 127 16303
spec 16235 7402 16304
mp 16206 16305 2560
= 1949 650
imp 16307 89
all 16308
imp 16309 89
= 2268 876
imp 16311 89
all 16312
imp 16313 89
* 876 127
s 16315
= 7 16316
imp 16317 89
all 16318
imp 16319 89
* 1 16316
+ 16321 5
= 142 16322
imp 16323 89
all 16324
imp 16325 89
imp 16326 89
imp 16320 16327
imp 16328 89
= 847 16208
imp 16330 89
all 16331
imp 16332 89
+ 16213 845
= 142 16334
imp 16335 89
all 16336
imp 16337 89
imp 16338 89
imp 16333 16339
imp 16340 89
imp 16329 16341
imp 16314 16342
imp 1793 16084
all 16344
spec 16345 142 2560
spec 16343 1 16346
spec 107 648 2560
mp 16310 16347 16348
mp 15984 16349 2560
mp 16194 16306 16350
mp 15964 16179 16351
intro 16352
mp 15967 16008 16353
intro 16354
mp 16007 2560 16355
intro 16356
gen 16357
mp 15986 16000 16358
intro 16359
dne 16360
intro 16361
mp 982 2560 2560
intro 16363
intro 16364
mp 984 2560 16365
intro 16366
dne 16367
mp 982 16362 16368
intro 16369
mp 883 2560 2560
intro 16371
intro 16372
mp 984 2560 16373
intro 16374
dne 16375
mp 883 16370 16376
intro 16377
mp 985 2560 2560
intro 16379
intro 16380
mp 987 2560 16381
intro 16382
dne 16383
mp 985 16378 16384
intro 16385
mp 262 2560 2560
intro 16387
intro 16388
mp 987 2560 16389
intro 16390
dne 16391
mp 262 16386 16392
intro 16393
mp 988 16394 2560
mp 15970 2560 16395
intro 16396
gen 16397
mp 990 2560 16398
intro 16399
dne 16400
mp 15963 2560 16401
intro 16402
gen 16403
mp 993 2560 16404
intro 16405
dne 16406
intro 16407
gen 16408
gen 16409
gen 16410
mp 1056 15962 16411
intro 16412
= 649 6072
imp 16414 89
all 16415
imp 16416 89
+ 16060 142
= 127 16418
imp 16419 89
all 16420
imp 16421 89
imp 16422 89
imp 16417 16423
imp 16424 89
= 7 6072
imp 16426 89
all 16427
imp 16428 89
+ 16060 5
= 127 16430
imp 16431 89
all 16432
imp 16433 89
imp 16434 89
imp 16429 16435
imp 16436 89
imp 16437 7539
imp 16425 16438
= 184 6133
imp 16440 89
all 16441
imp 16442 89
* 1 6133
+ 16444 17
= 142 16445
imp 16446 89
all 16447
imp 16448 89
imp 16449 89
imp 16443 16450
imp 16451 89
= 7 6133
imp 16453 89
all 16454
imp 16455 89
+ 16444 5
= 142 16457
imp 16458 89
all 16459
imp 16460 89
imp 16461 89
imp 16456 16462
imp 16463 89
imp 16464 119
imp 16452 16465
all 16466
= 599 549
imp 16468 89
all 16469
imp 16470 89
imp 16471 89
imp 547 16472
imp 16473 89
= 599 704
imp 16475 89
all 16476
imp 16477 89
imp 16478 89
imp 703 16479
imp 16480 89
imp 16481 119
imp 16474 16482
all 16483
all 16484
all 16485
spec 717 5 2560
spec 16486 1 16487
spec 715 0 16488
spec 16467 17 16489
spec 16439 51 16490
mp 954 16491 2560
mp 262 16492 2560
intro 16493
mp 954 2560 2560
intro 16495
intro 16496
mp 956 2560 16497
intro 16498
dne 16499
mp 954 16494 16500
intro 16501
mp 942 2560 2560
intro 16503
intro 16504
mp 956 2560 16505
intro 16506
dne 16507
mp 942 16502 16508
intro 16509
mp 957 2560 2560
intro 16511
intro 16512
mp 959 2560 16513
intro 16514
dne 16515
mp 957 16510 16516
intro 16517
mp 959 2560 16389
intro 16519
dne 16520
mp 262 16518 16521
intro 16522
mp 960 16523 2560
mp 2893 2560 16524
intro 16525
gen 16526
mp 962 2560 16527
intro 16528
dne 16529
mp 2260 2560 16530
intro 16531
gen 16532
mp 965 2560 16533
intro 16534
dne 16535
intro 16536
gen 16537
gen 16538
mp 970 16413 16539
intro 16540
imp 994 89
all 16542
imp 16543 89
imp 921 16544
all 16545
imp 966 89
all 16547
imp 16548 89
ind 921
spec 16547 51 2560
mp 317 16551 14733
intro 16552
mp 16549 16550 16553
imp 1824 89
all 16555
imp 16556 89
spec 16555 2052 2560
s 11007
+ 16559 1
= 16560 1799
imp 16561 89
all 16562
imp 16563 89
+ 1804 11007
= 17 16565
imp 16566 89
all 16567
imp 16568 89
imp 16569 89
imp 16564 16570
imp 16571 89
imp 16572 89
imp 1796 16573
imp 16574 89
imp 16575 89
imp 262 16576
imp 16577 89
imp 16578 89
all 16579
imp 16580 89
imp 16581 89
all 16582
imp 16583 89
imp 1044 16584
= 10648 889
imp 16586 89
all 16587
imp 16588 89
+ 894 10646
= 17 16590
imp 16591 89
all 16592
imp 16593 89
imp 16594 89
imp 16589 16595
imp 16596 89
imp 16597 89
imp 7390 16598
imp 16599 89
imp 16600 89
imp 262 16601
imp 16602 89
imp 16603 89
all 16604
imp 16605 89
imp 16606 89
all 16607
imp 16608 89
imp 1116 16609
all 16610
spec 917 17 2560
spec 16611 5 16612
spec 16585 1 16613
mp 875 16614 2560
mp 914 16558 16615
intro 16616
mp 16557 2560 16617
intro 16618
gen 16619
mp 920 2560 16620
intro 16621
dne 16622
intro 16623
gen 16624
mp 16546 16554 16625
gen 16626
mp 923 16541 16627
intro 16628
s 11118
+ 16630 1
= 16631 9611
imp 16632 89
all 16633
imp 16634 89
+ 9616 11118
= 17 16636
imp 16637 89
all 16638
imp 16639 89
imp 16640 89
imp 16635 16641
imp 16642 89
imp 16643 89
imp 10464 16644
imp 16645 89
imp 16646 89
imp 262 16647
imp 16648 89
imp 16649 89
all 16650
imp 16651 89
imp 16652 89
all 16653
imp 16654 89
= 7 468
imp 16656 89
all 16657
imp 16658 89
* 1 468
+ 16660 5
= 599 16661
imp 16662 89
all 16663
imp 16664 89
imp 16665 89
imp 16659 16666
imp 16667 89
imp 16668 281
imp 9605 16669
all 16670
all 16671
imp 16672 89
imp 16643 16673
imp 16674 89
imp 16675 89
all 16676
imp 16677 89
imp 16678 89
all 16679
imp 615 281
imp 9550 16681
all 16682
all 16683
imp 16684 89
imp 9569 16685
imp 16686 89
imp 16687 89
all 16688
imp 16689 89
imp 16690 89
all 16691
imp 16692 89
= 810 779
imp 16694 89
all 16695
imp 16696 89
imp 16697 89
imp 776 16698
imp 16699 89
imp 16700 281
imp 770 16701
all 16702
all 16703
imp 16704 89
imp 766 16705
imp 16706 89
imp 16707 89
all 16708
imp 16709 89
imp 16710 89
all 16711
imp 16712 89
all 16713
all 16714
spec 802 5 2560
spec 16715 1 16716
spec 800 386 16717
spec 16693 1701 16718
* 599 777
s 16720
+ 16721 1
= 16722 9556
imp 16723 89
all 16724
imp 16725 89
+ 9561 16720
= 17 16727
imp 16728 89
all 16729
imp 16730 89
imp 16731 89
imp 16726 16732
imp 16733 89
imp 16734 89
imp 10481 16735
imp 16736 89
imp 16737 89
imp 262 16738
imp 16739 89
imp 16740 89
all 16741
imp 16742 89
imp 16743 89
all 16744
imp 16745 89
= 184 3327
imp 16747 89
all 16748
imp 16749 89
imp 16750 3069
all 16751
all 16752
* 606 810
s 16754
+ 16755 1
s 3073
* 16757 5
s 16758
= 16756 16759
imp 16760 89
all 16761
imp 16762 89
* 1 16759
+ 16764 16754
= 17 16765
imp 16766 89
all 16767
imp 16768 89
imp 16769 89
imp 16763 16770
imp 16771 89
imp 16772 89
imp 16753 16773
imp 16774 89
imp 16775 89
imp 262 16776
imp 16777 89
imp 16778 89
all 16779
imp 16780 89
imp 16781 89
all 16782
imp 16783 89
= 127 255
imp 16785 89
all 16786
imp 16787 89
imp 16788 89
imp 253 16789
imp 16790 89
= 282 2016
imp 16792 89
all 16793
imp 16794 89
imp 16795 89
imp 2015 16796
imp 16797 89
imp 15993 16798
imp 9550 16799
all 16800
all 16801
= 127 16727
imp 16803 89
all 16804
imp 16805 89
imp 16806 89
imp 16726 16807
imp 16808 89
imp 16809 89
imp 16802 16810
imp 16811 89
imp 16812 89
imp 16791 16813
imp 16814 89
imp 16815 89
all 16816
imp 16817 89
spec 16782 5 2560
spec 16816 1 2560
= 247 6133
imp 16821 89
all 16822
imp 16823 89
+ 16444 51
= 142 16825
imp 16826 89
all 16827
imp 16828 89
imp 16829 89
imp 16824 16830
imp 16831 89
= 319 876
imp 16833 89
all 16834
imp 16835 89
= 319 1789
imp 16837 89
all 16838
imp 16839 89
s 8184
= 7 16841
imp 16842 89
all 16843
imp 16844 89
* 1 16841
+ 16846 5
= 282 16847
imp 16848 89
all 16849
imp 16850 89
imp 16851 89
imp 16845 16852
imp 16853 89
imp 16854 16437
imp 16840 16855
spec 16671 0 2560
spec 16856 51 16857
spec 323 282 2560
mp 16836 16858 16859
mp 16832 16860 2560
mp 262 2560 16861
= 5 606
imp 16863 89
* 286 282
s 16865
= 1089 16866
imp 16867 89
all 16868
imp 16869 89
* 1 16866
+ 16871 1087
= 599 16872
imp 16873 89
all 16874
imp 16875 89
imp 16876 89
imp 16870 16877
imp 16878 89
= 6238 3073
imp 16880 89
all 16881
imp 16882 89
= 2401 3179
imp 16884 89
all 16885
imp 16886 89
* 2400 599
s 16888
= 7 16889
imp 16890 89
all 16891
imp 16892 89
* 1 16889
+ 16894 5
= 606 16895
imp 16896 89
all 16897
imp 16898 89
imp 16899 89
imp 16893 16900
imp 16901 89
* 2400 142
s 16903
= 7 16904
imp 16905 89
all 16906
imp 16907 89
* 1 16904
+ 16909 5
= 282 16910
imp 16911 89
all 16912
imp 16913 89
imp 16914 89
imp 16908 16915
imp 16916 89
imp 16902 16917
imp 16887 16918
imp 786 16668
imp 16750 16920
all 16921
spec 16922 6 2560
spec 16919 13495 16923
= 2401 6
imp 16925 89
all 16926
imp 16927 89
imp 5018 16928
spec 190 6 2560
spec 16929 606 16930
mp 1167 16931 2560
mp 16883 16924 16932
* 386 599
s 16934
= 7 16935
imp 16936 89
all 16937
imp 16938 89
* 1 16935
+ 16940 5
= 606 16941
imp 16942 89
all 16943
imp 16944 89
imp 16945 89
imp 16939 16946
imp 16947 89
= 2011 16889
imp 16949 89
all 16950
imp 16951 89
+ 16894 2009
= 606 16953
imp 16954 89
all 16955
imp 16956 89
imp 16957 89
imp 16952 16958
imp 16959 89
imp 16948 16960
imp 7576 16961
* 286 606
s 16963
= 3056 16964
imp 16965 89
all 16966
imp 16967 89
* 1 16964
+ 16969 3054
= 777 16970
imp 16971 89
all 16972
imp 16973 89
imp 16974 89
imp 16968 16975
imp 16976 89
imp 786 16977
imp 3052 16978
all 16979
spec 16980 5 2560
spec 16962 1 16981
mp 1167 16982 2560
all 16922
= 184 4687
imp 16985 89
all 16986
imp 16987 89
imp 16988 820
all 16989
all 16990
= 752 3179
imp 16992 89
all 16993
imp 16994 89
imp 711 16948
imp 16995 16996
imp 16991 16997
s 3159
= 184 16999
imp 17000 89
all 17001
imp 17002 89
* 183 810
s 17004
= 7 17005
imp 17006 89
all 17007
imp 17008 89
* 1 17005
+ 17010 5
= 2008 17011
imp 17012 89
all 17013
imp 17014 89
imp 17015 89
imp 17009 17016
imp 17017 89
imp 17018 786
imp 17003 17019
all 17020
all 17021
imp 16668 786
imp 16750 17023
imp 17022 17024
all 17025
* 183 2008
s 17027
= 7 17028
imp 17029 89
all 17030
imp 17031 89
* 1 17028
+ 17033 5
= 3053 17034
imp 17035 89
all 17036
imp 17037 89
imp 17038 89
imp 17032 17039
imp 17040 89
imp 17041 819
imp 598 17042
all 17043
all 17044
imp 615 819
imp 827 17046
imp 17045 17047
all 17048
all 17049
* 183 3053
s 17051
= 7 17052
imp 17053 89
all 17054
imp 17055 89
* 1 17052
+ 17057 5
= 3159 17058
imp 17059 89
all 17060
imp 17061 89
imp 17062 89
imp 17056 17063
imp 17064 89
= 2008 608
imp 17066 89
all 17067
imp 17068 89
imp 17069 89
imp 605 17070
imp 17071 89
imp 17065 17072
imp 598 17073
all 17074
all 17075
= 777 730
imp 17077 89
all 17078
imp 17079 89
imp 17080 89
imp 728 17081
imp 17082 89
imp 17083 17018
imp 827 17084
imp 17076 17085
all 17086
all 17087
all 17088
* 183 3159
s 17090
= 7 17091
imp 17092 89
all 17093
imp 17094 89
* 1 17091
+ 17096 5
= 3307 17097
imp 17098 89
all 17099
imp 17100 89
imp 17101 89
imp 17095 17102
imp 17103 89
imp 17104 615
imp 598 17105
all 17106
all 17107
imp 834 17041
imp 827 17109
imp 17108 17110
all 17111
all 17112
all 17113
all 17114
= 3451 812
imp 17116 89
all 17117
imp 17118 89
imp 17119 89
imp 809 17120
imp 17121 89
imp 17122 615
imp 598 17123
all 17124
all 17125
= 3159 608
imp 17127 89
all 17128
imp 17129 89
imp 17130 89
imp 605 17131
imp 17132 89
imp 834 17133
imp 827 17134
imp 17126 17135
all 17136
all 17137
all 17138
all 17139
all 17140
spec 843 282 2560
spec 17141 142 17142
spec 17115 127 17143
spec 17089 17 17144
spec 17050 1789 17145
spec 17026 5 17146
spec 16998 1 17147
mp 16984 17148 2560
mp 9605 17149 2560
mp 281 17150 2560
mp 16668 16983 17151
mp 16879 16933 17152
intro 17153
= 25 777
imp 17155 89
all 17156
imp 17157 89
imp 1577 5018
imp 136 17159
spec 225 5 2560
spec 17160 606 17161
spec 5183 606 5184
mp 9605 17163 2560
mp 17158 17162 17164
mp 16864 17165 2560
mp 1167 17154 17166
mp 1101 2560 17167
intro 17168
* 17 2008
s 17170
+ 17171 1
* 6304 142
s 17173
= 17172 17174
imp 17175 89
all 17176
imp 17177 89
* 1 17174
+ 17179 17170
= 282 17180
imp 17181 89
all 17182
imp 17183 89
imp 17184 89
imp 17178 17185
imp 17186 89
subst 1264 5 606 2560 6201
s 3179
* 17189 142
s 17190
= 2011 17191
imp 17192 89
all 17193
imp 17194 89
* 1 17191
+ 17196 2009
= 282 17197
imp 17198 89
all 17199
imp 17200 89
imp 17201 89
imp 17195 17202
imp 17203 89
* 3073 127
s 17205
= 7 17206
imp 17207 89
all 17208
imp 17209 89
* 1 17206
+ 17211 5
= 142 17212
imp 17213 89
all 17214
imp 17215 89
imp 17216 89
imp 17210 17217
imp 17218 89
= 2943 17206
imp 17220 89
all 17221
imp 17222 89
+ 17211 606
= 142 17224
imp 17225 89
all 17226
imp 17227 89
imp 17228 89
imp 17223 17229
imp 17230 89
* 3179 142
s 17232
= 6802 17233
imp 17234 89
all 17235
imp 17236 89
* 1 17233
+ 17238 777
= 282 17239
imp 17240 89
all 17241
imp 17242 89
imp 17243 89
imp 17237 17244
imp 17245 89
= 7 17233
imp 17247 89
all 17248
imp 17249 89
+ 17238 5
= 282 17251
imp 17252 89
all 17253
imp 17254 89
imp 17255 89
imp 17250 17256
imp 17257 89
imp 17258 4402
imp 17246 17259
* 3327 282
s 17261
= 184 17262
imp 17263 89
all 17264
imp 17265 89
* 1 17262
+ 17267 17
= 599 17268
imp 17269 89
all 17270
imp 17271 89
imp 17272 89
imp 17266 17273
imp 17274 89
= 7 17262
imp 17276 89
all 17277
imp 17278 89
+ 17267 5
= 599 17280
imp 17281 89
all 17282
imp 17283 89
imp 17284 89
imp 17279 17285
imp 17286 89
imp 17287 119
imp 17275 17288
all 17289
= 184 16935
imp 17291 89
all 17292
imp 17293 89
+ 16940 17
= 606 17295
imp 17296 89
all 17297
imp 17298 89
imp 17299 89
imp 17294 17300
imp 17301 89
imp 16948 119
imp 17302 17303
all 17304
all 17305
= 777 549
imp 17307 89
all 17308
imp 17309 89
imp 17310 89
imp 547 17311
imp 17312 89
= 777 704
imp 17314 89
all 17315
imp 17316 89
imp 17317 89
imp 703 17318
imp 17319 89
imp 17320 119
imp 17313 17321
all 17322
all 17323
all 17324
spec 717 127 2560
spec 17325 17 17326
spec 17306 606 17327
spec 17290 599 17328
spec 17260 1 17329
* 3073 282
s 17331
= 2943 17332
imp 17333 89
all 17334
imp 17335 89
* 1 17332
+ 17337 606
= 599 17338
imp 17339 89
all 17340
imp 17341 89
imp 17342 89
imp 17336 17343
imp 17344 89
= 6802 3073
imp 17346 89
all 17347
imp 17348 89
= 6856 3179
imp 17350 89
all 17351
imp 17352 89
* 3179 599
s 17354
= 7 17355
imp 17356 89
all 17357
imp 17358 89
* 1 17355
+ 17360 5
= 606 17361
imp 17362 89
all 17363
imp 17364 89
imp 17365 89
imp 17359 17366
imp 17367 89
imp 17368 17258
imp 17353 17369
spec 16922 606 2560
spec 17370 599 17371
spec 107 1789 2560
mp 17349 17372 17373
mp 17345 17374 2560
mp 17231 17330 17375
= 184 512
imp 17377 89
all 17378
imp 17379 89
* 1 512
+ 17381 17
= 282 17382
imp 17383 89
all 17384
imp 17385 89
imp 17386 89
imp 17380 17387
imp 17388 89
subst 17389 5 606 2560 2560
mp 17219 17376 17390
subst 17204 599 1 17391 2560
subst 17187 606 5 17188 17392
mp 1101 2560 17393
intro 17394
mp 16864 17169 17395
intro 17396
dne 17397
intro 17398
intro 17399
gen 17400
gen 17401
mp 10464 2560 17402
mp 16643 17403 2560
intro 17404
mp 16646 16862 17405
intro 17406
mp 16649 16820 17407
intro 17408
mp 16818 16819 17409
intro 17410
intro 17411
mp 16672 2560 2560
intro 17413
intro 17414
mp 16674 2560 17415
intro 17416
dne 17417
mp 16672 17412 17418
intro 17419
mp 16643 2560 2560
intro 17421
intro 17422
mp 16674 2560 17423
intro 17424
dne 17425
mp 16643 17420 17426
intro 17427
mp 16675 17428 2560
mp 16784 2560 17429
intro 17430
gen 17431
mp 16677 2560 17432
intro 17433
dne 17434
mp 16746 2560 17435
intro 17436
gen 17437
mp 16680 16719 17438
intro 17439
dne 17440
intro 17441
mp 766 2560 2560
intro 17443
intro 17444
mp 865 2560 17445
intro 17446
dne 17447
mp 766 17442 17448
intro 17449
mp 863 2560 2560
intro 17451
intro 17452
mp 865 2560 17453
intro 17454
dne 17455
mp 863 17450 17456
intro 17457
mp 866 2560 2560
intro 17459
intro 17460
mp 868 2560 17461
intro 17462
dne 17463
mp 866 17458 17464
intro 17465
mp 868 2560 16389
intro 17467
dne 17468
mp 262 17466 17469
intro 17470
mp 869 17471 2560
mp 16655 2560 17472
intro 17473
gen 17474
mp 871 2560 17475
intro 17476
dne 17477
mp 10583 2560 17478
intro 17479
gen 17480
mp 874 2560 17481
intro 17482
dne 17483
intro 17484
gen 17485
gen 17486
gen 17487
mp 918 16629 17488
intro 17489
* 386 606
s 17491
= 7 17492
imp 17493 89
all 17494
imp 17495 89
* 1 17492
+ 17497 5
= 777 17498
imp 17499 89
all 17500
imp 17501 89
imp 17502 89
imp 17496 17503
imp 17504 89
imp 17505 89
all 17506
imp 819 89
all 17508
imp 17509 89
= 2008 274
imp 17511 89
all 17512
imp 17513 89
imp 17514 89
imp 272 17515
imp 17516 89
imp 17517 89
all 17518
imp 17519 89
all 17520
spec 423 599 2560
spec 17521 282 17522
spec 17510 5 17523
= 184 17492
imp 17525 89
all 17526
imp 17527 89
+ 17497 17
= 777 17529
imp 17530 89
all 17531
imp 17532 89
imp 17533 89
imp 17528 17534
imp 17535 89
* 648 777
s 17537
= 7 17538
imp 17539 89
all 17540
imp 17541 89
* 1 17538
+ 17543 5
= 810 17544
imp 17545 89
all 17546
imp 17547 89
imp 17548 89
imp 17542 17549
imp 17550 89
* 648 599
s 17552
= 184 17553
imp 17554 89
all 17555
imp 17556 89
* 1 17553
+ 17558 17
= 606 17559
imp 17560 89
all 17561
imp 17562 89
imp 17563 89
imp 17557 17564
imp 17565 89
= 7 17553
imp 17567 89
all 17568
imp 17569 89
+ 17558 5
= 606 17571
imp 17572 89
all 17573
imp 17574 89
imp 17575 89
imp 17570 17576
imp 17577 89
imp 17578 119
imp 17566 17579
* 650 606
s 17581
= 184 17582
imp 17583 89
all 17584
imp 17585 89
* 1 17582
+ 17587 17
= 777 17588
imp 17589 89
all 17590
imp 17591 89
imp 17592 89
imp 17586 17593
imp 17594 89
= 7 17582
imp 17596 89
all 17597
imp 17598 89
+ 17587 5
= 777 17600
imp 17601 89
all 17602
imp 17603 89
imp 17604 89
imp 17599 17605
imp 17606 89
imp 17607 119
imp 17595 17608
all 17609
* 386 777
s 17611
= 184 17612
imp 17613 89
all 17614
imp 17615 89
* 1 17612
+ 17617 17
= 810 17618
imp 17619 89
all 17620
imp 17621 89
imp 17622 89
imp 17616 17623
imp 17624 89
= 7 17612
imp 17626 89
all 17627
imp 17628 89
+ 17617 5
= 810 17630
imp 17631 89
all 17632
imp 17633 89
imp 17634 89
imp 17629 17635
imp 17636 89
imp 17637 119
imp 17625 17638
all 17639
all 17640
= 2008 549
imp 17642 89
all 17643
imp 17644 89
imp 17645 89
imp 547 17646
imp 17647 89
= 2008 704
imp 17649 89
all 17650
imp 17651 89
imp 17652 89
imp 703 17653
imp 17654 89
imp 17655 119
imp 17648 17656
all 17657
all 17658
all 17659
spec 717 282 2560
spec 17660 142 17661
spec 17641 17 17662
spec 17610 1 17663
spec 17580 5 17664
= 649 282
imp 17666 89
all 17667
imp 17668 89
imp 17551 17578
imp 17669 17670
imp 770 17019
all 17672
spec 17673 17 2560
spec 17671 1 17674
mp 5943 17675 2560
mp 17505 17676 2560
mp 16111 17665 17677
mp 16277 17678 2560
subst 17551 1 5 17679 2560
mp 17536 2560 17680
intro 17681
gen 17682
mp 17507 17524 17683
intro 17684
dne 17685
intro 17686
intro 17687
intro 17688
gen 17689
gen 17690
gen 17691
gen 17692
gen 17693
gen 17694
gen 17695
mp 844 17490 17696
intro 17697
imp 451 371
imp 332 17699
all 17700
+ 282 17
+ 17702 1
= 17703 5
imp 17704 89
all 17705
imp 17706 89
imp 17707 89
imp 17701 17708
imp 17709 89
imp 17710 89
imp 332 17711
imp 17712 89
imp 17713 89
all 17714
+ 599 127
+ 17716 1
= 17717 5
imp 17718 89
all 17719
imp 17720 89
imp 17721 89
imp 374 17722
imp 17723 89
imp 17724 89
imp 332 17725
imp 17726 89
imp 17727 89
all 17728
imp 17729 89
spec 384 128 2560
spec 17730 5 17731
imp 819 281
imp 998 17733
all 17734
all 17735
imp 17736 89
imp 1068 17737
imp 17738 89
imp 17739 89
all 17740
imp 17741 89
imp 17742 89
all 17743
imp 17744 89
imp 786 737
imp 770 17746
all 17747
all 17748
imp 17749 89
all 17750
imp 2942 371
imp 332 17752
all 17753
imp 819 737
imp 998 17755
all 17756
all 17757
imp 17758 89
all 17759
imp 17760 89
imp 8595 17761
imp 17754 17762
imp 332 17763
= 3147 5
imp 17765 89
all 17766
imp 17767 89
imp 17018 737
imp 598 17769
all 17770
all 17771
imp 17772 89
all 17773
imp 17774 89
imp 17768 17775
imp 374 17776
imp 332 17777
all 17778
= 3053 608
imp 17780 89
all 17781
imp 17782 89
imp 17783 89
imp 605 17784
imp 17785 89
imp 17786 737
imp 598 17787
all 17788
all 17789
imp 17790 89
all 17791
imp 17792 89
imp 16156 17793
imp 374 17794
imp 332 17795
all 17796
all 17797
spec 750 142 2560
spec 17798 127 17799
spec 17779 17 17800
spec 17764 1 17801
mp 332 17802 2560
mp 17701 17803 2560
= 2001 17702
imp 17805 89
all 17806
imp 17807 89
= 3042 17716
imp 17809 89
all 17810
imp 17811 89
imp 17721 8595
imp 17812 17813
= 3147 17
imp 17815 89
all 17816
imp 17817 89
imp 123 17768
imp 17818 17819
all 17820
spec 140 142 2560
spec 17821 13863 17822
spec 17814 1 17823
= 13863 13863
spec 17806 5 2560
refl 13863
law 17827
mp 17825 17826 17828
intro 17829
mp 17808 17824 17830
mp 17707 17831 2560
mp 8009 17804 17832
imp 17018 281
imp 1167 17834
all 17835
all 17836
imp 17837 89
imp 3022 17838
imp 17839 89
imp 17840 89
all 17841
imp 17842 89
imp 17843 89
all 17844
imp 17845 89
s 10036
= 649 17847
imp 17848 89
all 17849
imp 17850 89
* 1 17847
+ 17852 142
= 5 17853
imp 17854 89
all 17855
imp 17856 89
imp 17857 89
imp 17851 17858
imp 17859 89
= 142 16661
imp 17861 89
all 17862
imp 17863 89
imp 17864 89
imp 16659 17865
imp 17866 89
= 127 16661
imp 17868 89
all 17869
imp 17870 89
imp 17871 89
imp 16659 17872
imp 17873 89
imp 17867 17874
imp 998 17875
all 17876
all 17877
imp 17878 89
imp 17860 17879
imp 17880 89
imp 17881 89
all 17882
imp 2942 503
imp 332 17884
all 17885
imp 6801 584
imp 332 17887
all 17888
* 876 142
s 17890
= 184 17891
imp 17892 89
all 17893
imp 17894 89
* 1 17891
+ 17896 17
= 5 17897
imp 17898 89
all 17899
imp 17900 89
imp 17901 89
imp 17895 17902
imp 17903 89
= 282 608
imp 17905 89
all 17906
imp 17907 89
imp 17908 89
imp 605 17909
imp 17910 89
imp 17911 622
imp 1167 17912
all 17913
all 17914
imp 17915 89
imp 17904 17916
imp 17917 89
imp 17918 89
all 17919
imp 17920 89
imp 367 17921
imp 17889 17922
imp 580 17923
imp 367 455
imp 332 17925
all 17926
= 5 16270
imp 17928 89
all 17929
imp 17930 89
imp 17931 89
imp 16269 17932
imp 17933 89
= 599 779
imp 17935 89
all 17936
imp 17937 89
imp 17938 89
imp 776 17939
imp 17940 89
= 127 779
imp 17942 89
all 17943
imp 17944 89
imp 17945 89
imp 776 17946
imp 17947 89
imp 17941 17948
imp 598 17949
all 17950
all 17951
imp 17952 89
imp 17934 17953
imp 17954 89
imp 17955 89
all 17956
imp 17957 89
imp 451 17958
imp 17927 17959
imp 447 17960
all 17961
spec 638 1 2560
spec 637 5 17963
spec 17962 127 17964
spec 17924 17 17965
mp 328 17966 2560
mp 17886 17967 2560
= 17717 17
imp 17969 89
all 17970
imp 17971 89
= 128 17716
imp 17973 89
all 17974
imp 17975 89
+ 606 142
= 143 17977
imp 17978 89
all 17979
imp 17980 89
+ 17977 1
= 17982 5
imp 17983 89
all 17984
imp 17985 89
imp 17986 722
imp 17981 17987
spec 8012 17702 8013
spec 17988 5 17989
+ 17 282
= 17991 17702
spec 17974 282 2560
spec 8441 282 8442
mp 17992 17993 17994
intro 17995
mp 17976 17990 17996
mp 17972 17997 2560
mp 132 17968 17998
imp 17041 281
imp 2177 18000
all 18001
all 18002
imp 18003 89
imp 3256 18004
imp 18005 89
imp 18006 89
all 18007
imp 18008 89
imp 18009 89
all 18010
imp 18011 89
spec 18010 1 2560
imp 819 17874
imp 998 18014
all 18015
all 18016
imp 18017 89
imp 17860 18018
imp 18019 89
spec 17841 17 2560
mp 17860 2560 2560
= 282 16941
imp 18023 89
all 18024
imp 18025 89
imp 18026 89
imp 16939 18027
imp 18028 89
= 142 16941
imp 18030 89
all 18031
imp 18032 89
imp 18033 89
imp 16939 18034
imp 18035 89
imp 18029 18036
imp 7549 18037
= 282 779
imp 18039 89
all 18040
imp 18041 89
imp 18042 89
imp 776 18043
imp 18044 89
imp 17941 18045
imp 2177 18046
all 18047
spec 18048 5 2560
spec 18038 1 18049
mp 998 18050 2560
* 386 810
s 18052
= 7 18053
imp 18054 89
all 18055
imp 18056 89
* 1 18053
+ 18058 5
= 2008 18059
imp 18060 89
all 18061
imp 18062 89
imp 18063 89
imp 18057 18064
imp 18065 89
imp 18066 18029
imp 7549 18067
imp 17041 17941
imp 2177 18069
all 18070
spec 18071 5 2560
spec 18068 1 18072
mp 998 18073 2560
mp 819 18074 2560
mp 17867 18051 18075
intro 18076
intro 18077
gen 18078
gen 18079
mp 18017 18022 18080
intro 18081
mp 18020 18021 18082
intro 18083
mp 17843 18013 18084
intro 18085
intro 18086
mp 17878 2560 2560
intro 18088
intro 18089
mp 17880 2560 18090
intro 18091
dne 18092
mp 17878 18087 18093
intro 18094
intro 18022
intro 18096
mp 17880 2560 18097
intro 18098
dne 18099
mp 17860 18095 18100
intro 18101
mp 17881 18102 2560
mp 18012 2560 18103
intro 18104
gen 18105
mp 17883 17999 18106
intro 18107
dne 18108
mp 17846 2560 18109
intro 18110
gen 18111
mp 17751 17833 18112
intro 18113
dne 18114
intro 18115
mp 17707 2560 2560
intro 18117
intro 18118
mp 17709 2560 18119
intro 18120
dne 18121
mp 17707 18116 18122
intro 18123
mp 17701 2560 2560
intro 18125
intro 18126
mp 17709 2560 18127
intro 18128
dne 18129
mp 17701 18124 18130
intro 18131
mp 17710 2560 2560
intro 18133
intro 18134
mp 17712 2560 18135
intro 18136
dne 18137
mp 17710 18132 18138
intro 18139
mp 17712 2560 2823
intro 18141
dne 18142
mp 332 18140 18143
intro 18144
mp 17713 18145 2560
mp 17745 2560 18146
intro 18147
gen 18148
mp 17715 17732 18149
intro 18150
dne 18151
gen 18152
gen 18153
gen 18154
gen 18155
mp 803 17698 18156
intro 18157
imp 786 17874
imp 1619 18159
all 18160
all 18161
imp 18162 89
all 18163
imp 18164 89
imp 367 18165
all 18166
spec 18166 5 2560
mp 5667 18168 5714
intro 18169
= 184 648
imp 18171 89
all 18172
imp 18173 89
imp 18174 18159
all 18175
all 18176
imp 18177 89
all 18178
imp 18179 89
imp 510 18180
imp 18166 18181
all 18182
imp 266 738
all 18184
all 18185
imp 18186 89
all 18187
imp 18188 89
imp 8319 18189
ind 18166
= 0 274
imp 18192 89
all 18193
imp 18194 89
imp 18195 89
imp 272 18196
imp 18197 89
imp 16668 18198
imp 266 18199
all 18200
all 18201
spec 18187 0 2560
= 752 0
imp 18204 89
all 18205
imp 18206 89
imp 112 5018
imp 18207 18208
spec 5503 0 5504
spec 18209 5 18210
mp 266 18211 2560
spec 112 5 2560
mp 8319 18212 18213
mp 6000 6001 18214
intro 18215
dne 18216
intro 18217
intro 18218
gen 18219
gen 18220
mp 18202 18203 18221
intro 18222
intro 18223
mp 18190 18191 18224
= 184 650
imp 18226 89
all 18227
imp 18228 89
imp 819 622
imp 18229 18230
all 18231
all 18232
imp 18233 89
all 18234
imp 18235 89
imp 16948 89
all 18237
imp 786 89
all 18239
imp 18240 89
= 810 274
imp 18242 89
all 18243
imp 18244 89
imp 18245 89
imp 272 18246
imp 18247 89
imp 18248 89
all 18249
imp 18250 89
all 18251
spec 423 282 2560
spec 18252 142 18253
spec 18241 5 18254
imp 17018 17948
imp 880 18256
all 18257
all 18258
imp 18259 89
all 18260
imp 18261 89
* 648 282
s 18263
= 184 18264
imp 18265 89
all 18266
imp 18267 89
* 1 18264
+ 18269 17
= 5 18270
imp 18271 89
all 18272
imp 18273 89
imp 18274 89
imp 18268 18275
imp 18276 89
imp 18045 17948
imp 770 18278
all 18279
all 18280
imp 18281 89
imp 18277 18282
imp 18283 89
imp 18284 89
all 18285
imp 2942 1686
imp 332 18287
all 18288
* 650 599
s 18290
= 184 18291
imp 18292 89
all 18293
imp 18294 89
* 1 18291
+ 18296 17
= 5 18297
imp 18298 89
all 18299
imp 18300 89
imp 18301 89
imp 18295 18302
imp 18303 89
= 599 812
imp 18305 89
all 18306
imp 18307 89
imp 18308 89
imp 809 18309
imp 18310 89
= 127 812
imp 18312 89
all 18313
imp 18314 89
imp 18315 89
imp 809 18316
imp 18317 89
imp 18311 18318
imp 998 18319
all 18320
all 18321
imp 18322 89
imp 18304 18323
imp 18324 89
imp 18325 89
all 18326
imp 18327 89
imp 2942 18328
imp 18289 18329
imp 4657 18330
imp 367 3139
imp 332 18332
all 18333
= 5 17529
imp 18335 89
all 18336
imp 18337 89
imp 18338 89
imp 17528 18339
imp 18340 89
= 606 17011
imp 18342 89
all 18343
imp 18344 89
imp 18345 89
imp 17009 18346
imp 18347 89
= 127 17011
imp 18349 89
all 18350
imp 18351 89
imp 18352 89
imp 17009 18353
imp 18354 89
imp 18348 18355
imp 598 18356
all 18357
all 18358
imp 18359 89
imp 18341 18360
imp 18361 89
imp 18362 89
all 18363
imp 18364 89
imp 6801 18365
imp 18334 18366
imp 11736 18367
all 18368
= 777 608
imp 18370 89
all 18371
imp 18372 89
imp 18373 89
imp 605 18374
imp 18375 89
imp 18376 622
imp 598 18377
all 18378
all 18379
imp 18380 89
imp 594 18381
imp 18382 89
imp 18383 89
all 18384
imp 18385 89
imp 367 18386
imp 587 18387
imp 580 18388
all 18389
all 18390
spec 638 5 2560
spec 18391 127 18392
spec 18369 17 18393
spec 18331 1 18394
mp 447 18395 2560
imp 6855 1686
imp 332 18397
spec 18398 1 2560
mp 332 18399 2560
= 143 599
imp 18401 89
all 18402
imp 18403 89
imp 8009 123
imp 11653 18405
spec 140 1 2560
spec 139 127 18407
spec 18406 282 18408
mp 451 18409 2560
mp 18404 18410 2560
mp 6801 18400 18411
intro 18412
intro 18413
gen 18414
mp 458 18396 18415
= 3147 142
imp 18417 89
all 18418
imp 18419 89
imp 16156 123
imp 17158 18421
spec 139 599 18407
spec 18422 127 18423
* 648 606
s 18425
= 7 18426
imp 18427 89
all 18428
imp 18429 89
* 1 18426
+ 18431 5
= 777 18432
imp 18433 89
all 18434
imp 18435 89
imp 18436 89
imp 18430 18437
imp 18438 89
= 8 777
imp 18440 89
all 18441
imp 18442 89
imp 18439 18443
= 8 810
imp 18445 89
all 18446
imp 18447 89
imp 819 18448
all 18449
= 8 2008
imp 18451 89
all 18452
imp 18453 89
imp 17517 18454
all 18455
all 18456
spec 643 599 2560
spec 18457 282 18458
spec 18450 17 18459
spec 18444 1 18460
mp 16948 18461 2560
mp 6855 18424 18462
mp 18420 18463 2560
mp 451 18416 18464
imp 17041 18318
imp 1793 18466
all 18467
all 18468
imp 18469 89
all 18470
imp 18471 89
spec 18470 1 2560
= 5 282
imp 18474 89
= 752 606
imp 18476 89
all 18477
imp 18478 89
= 599 17630
imp 18480 89
all 18481
imp 18482 89
imp 18483 89
imp 17629 18484
imp 18485 89
= 142 17630
imp 18487 89
all 18488
imp 18489 89
imp 18490 89
imp 17629 18491
imp 18492 89
imp 18486 18493
imp 18479 18494
= 282 17011
imp 18496 89
all 18497
imp 18498 89
imp 18499 89
imp 17009 18500
imp 18501 89
imp 18348 18502
imp 1167 18503
all 18504
spec 18505 5 2560
spec 18495 1 18506
mp 770 18507 2560
* 386 2008
s 18509
= 7 18510
imp 18511 89
all 18512
imp 18513 89
* 1 18510
+ 18515 5
= 3053 18516
imp 18517 89
all 18518
imp 18519 89
imp 18520 89
imp 18514 18521
imp 18522 89
imp 18523 18486
imp 18479 18524
imp 17065 18348
imp 1167 18526
all 18527
spec 18528 5 2560
spec 18525 1 18529
mp 770 18530 2560
mp 17018 18531 2560
mp 18045 18508 18532
intro 18533
spec 17160 282 17161
spec 5183 282 5184
mp 880 18536 2560
mp 11658 18535 18537
mp 18475 18538 2560
mp 770 18534 18539
mp 17948 2560 18540
intro 18541
* 6 777
s 18543
= 184 18544
imp 18545 89
all 18546
imp 18547 89
* 1 18544
+ 18549 17
= 142 18550
imp 18551 89
all 18552
imp 18553 89
imp 18554 89
imp 18548 18555
imp 18556 89
subst 1264 5 282 2560 6201
* 876 810
s 18559
= 7 18560
imp 18561 89
all 18562
imp 18563 89
* 1 18560
+ 18565 5
= 2008 18566
imp 18567 89
all 18568
imp 18569 89
imp 18570 89
imp 18564 18571
imp 18572 89
* 1789 777
s 18574
= 7 18575
imp 18576 89
all 18577
imp 18578 89
* 1 18575
+ 18580 5
= 142 18581
imp 18582 89
all 18583
imp 18584 89
imp 18585 89
imp 18579 18586
imp 18587 89
= 649 18560
imp 18589 89
all 18590
imp 18591 89
+ 18565 142
= 2008 18593
imp 18594 89
all 18595
imp 18596 89
imp 18597 89
imp 18592 18598
imp 18599 89
* 1789 2008
s 18601
= 1949 18602
imp 18603 89
all 18604
imp 18605 89
* 1 18602
+ 18607 282
= 3053 18608
imp 18609 89
all 18610
imp 18611 89
imp 18612 89
imp 18606 18613
imp 18614 89
= 7 18602
imp 18616 89
all 18617
imp 18618 89
+ 18607 5
= 3053 18620
imp 18621 89
all 18622
imp 18623 89
imp 18624 89
imp 18619 18625
imp 18626 89
imp 18627 8611
imp 18615 18628
* 3073 3053
s 18630
= 184 18631
imp 18632 89
all 18633
imp 18634 89
* 1 18631
+ 18636 17
= 3159 18637
imp 18638 89
all 18639
imp 18640 89
imp 18641 89
imp 18635 18642
imp 18643 89
= 7 18631
imp 18645 89
all 18646
imp 18647 89
+ 18636 5
= 3159 18649
imp 18650 89
all 18651
imp 18652 89
imp 18653 89
imp 18648 18654
imp 18655 89
imp 18656 119
imp 18644 18657
all 18658
* 386 3159
s 18660
= 184 18661
imp 18662 89
all 18663
imp 18664 89
* 1 18661
+ 18666 17
= 3307 18667
imp 18668 89
all 18669
imp 18670 89
imp 18671 89
imp 18665 18672
imp 18673 89
= 7 18661
imp 18675 89
all 18676
imp 18677 89
+ 18666 5
= 3307 18679
imp 18680 89
all 18681
imp 18682 89
imp 18683 89
imp 18678 18684
imp 18685 89
imp 18686 119
imp 18674 18687
all 18688
all 18689
= 3451 549
imp 18691 89
all 18692
imp 18693 89
imp 18694 89
imp 547 18695
imp 18696 89
= 3451 704
imp 18698 89
all 18699
imp 18700 89
imp 18701 89
imp 703 18702
imp 18703 89
imp 18704 119
imp 18697 18705
all 18706
all 18707
all 18708
spec 717 810 2560
spec 18709 777 18710
spec 18690 282 18711
spec 18659 127 18712
spec 18629 1 18713
mp 18600 18714 2560
mp 18573 18715 2560
subst 18588 127 1 18716 2560
intro 18717
* 6 2008
s 18719
= 184 18720
imp 18721 89
all 18722
imp 18723 89
* 1 18720
+ 18725 17
= 3053 18726
imp 18727 89
all 18728
imp 18729 89
imp 18730 89
imp 18724 18731
imp 18732 89
subst 3140 282 5 18558 3635
subst 18733 5 282 18734 2560
mp 18573 18718 18735
subst 18557 282 5 18558 18736
mp 17948 2560 18737
intro 18738
mp 18475 18542 18739
intro 18740
dne 18741
intro 18742
intro 18743
gen 18744
gen 18745
mp 18259 18473 18746
intro 18747
intro 18748
mp 18281 2560 2560
intro 18750
intro 18751
mp 18283 2560 18752
intro 18753
dne 18754
mp 18281 18749 18755
intro 18756
mp 18277 2560 2560
intro 18758
intro 18759
mp 18283 2560 18760
intro 18761
dne 18762
mp 18277 18757 18763
intro 18764
mp 18284 18765 2560
mp 18472 2560 18766
intro 18767
gen 18768
mp 18286 18465 18769
intro 18770
dne 18771
mp 18262 2560 18772
intro 18773
gen 18774
mp 18238 18255 18775
intro 18776
dne 18777
mp 18236 2560 18778
intro 18779
gen 18780
mp 18164 2852 18781
intro 18782
dne 18783
intro 18784
imp 201 123
imp 6362 18786
spec 139 208 18407
spec 18787 17 18788
spec 117 1 2560
mp 117 18789 18790
mp 510 18791 2560
mp 367 18785 18792
intro 18793
intro 18794
gen 18795
mp 18183 18225 18796
mp 18167 18170 18797
intro 18798
intro 18799
intro 18800
gen 18801
gen 18802
gen 18803
gen 18804
mp 751 18158 18805
intro 18806
+ 557 5
= 18808 282
imp 18809 89
all 18810
imp 18811 89
imp 18812 89
imp 703 18813
imp 18814 89
+ 557 17
= 18816 282
imp 18817 89
all 18818
imp 18819 89
imp 18820 89
imp 547 18821
imp 18822 89
= 752 18264
imp 18824 89
all 18825
imp 18826 89
* 18264 1
+ 18828 127
= 18829 599
imp 18830 89
all 18831
imp 18832 89
imp 18833 89
imp 18827 18834
imp 18835 89
= 7 18264
imp 18837 89
all 18838
imp 18839 89
+ 18828 5
= 18841 599
imp 18842 89
all 18843
imp 18844 89
imp 18845 89
imp 18840 18846
imp 18847 89
imp 18848 1576
imp 18836 18849
* 18291 1
+ 18851 17
= 18852 606
imp 18853 89
all 18854
imp 18855 89
imp 18856 89
imp 18295 18857
imp 18858 89
= 7 18291
imp 18860 89
all 18861
imp 18862 89
+ 18851 5
= 18864 606
imp 18865 89
all 18866
imp 18867 89
imp 18868 89
imp 18863 18869
imp 18870 89
imp 18871 119
imp 18859 18872
all 18873
= 674 777
imp 18875 89
all 18876
imp 18877 89
imp 18878 89
imp 673 18879
imp 18880 89
= 392 777
imp 18882 89
all 18883
imp 18884 89
imp 18885 89
imp 390 18886
imp 18887 89
imp 18888 119
imp 18881 18889
all 18890
all 18891
spec 693 142 2560
spec 18892 267 18893
spec 18874 5 18894
spec 18850 1 18895
+ 18269 5
= 599 18897
imp 18898 89
all 18899
imp 18900 89
imp 18901 89
imp 18840 18902
imp 18903 89
imp 18904 18848
* 601 1
+ 18906 5
= 18907 606
imp 18908 89
all 18909
imp 18910 89
imp 18911 89
imp 605 18912
imp 18913 89
imp 615 18914
all 18915
= 777 274
imp 18917 89
all 18918
imp 18919 89
imp 18920 89
imp 272 18921
imp 18922 89
= 406 777
imp 18924 89
all 18925
imp 18926 89
imp 18927 89
imp 272 18928
imp 18929 89
imp 18923 18930
all 18931
all 18932
spec 698 142 2560
spec 18933 127 18934
spec 18916 17 18935
spec 18905 5 18936
mp 556 18937 2560
mp 18823 18896 18938
spec 18905 1 18936
mp 711 18940 2560
mp 18815 18939 18941
intro 18942
intro 18943
gen 18944
gen 18945
gen 18946
gen 18947
gen 18948
mp 718 18807 18949
intro 18950
mp 272 2560 2560
intro 18952
intro 18953
mp 280 2560 18954
intro 18955
dne 18956
mp 272 2560 18957
mp 278 2560 2560
intro 18959
intro 18960
mp 280 2560 18961
intro 18962
dne 18963
spec 18818 1 2560
* 515 5
+ 18966 17
= 18967 1
subst 3035 142 274 2560 12497
= 18967 42
= 557 548
spec 66 268 2560
spec 18971 1 18972
refl 406
law 18974
subst 18970 405 273 18973 18975
subst 18968 274 142 18969 18976
mp 407 18965 18977
intro 18978
mp 18820 2560 18979
intro 18980
gen 18981
mp 277 18964 18982
intro 18983
dne 18984
mp 410 18958 18985
intro 18986
intro 18987
gen 18988
gen 18989
gen 18990
gen 18991
mp 699 18951 18992
intro 18993
imp 660 89
all 18995
+ 655 17
= 656 18997
= 8394 8440
imp 18999 7513
spec 12490 17 12491
spec 19000 655 19001
+ 5390 142
= 19003 1
= 599 1
* 650 1
+ 19006 127
+ 5390 127
= 19007 19008
= 752 650
imp 19010 89
all 19011
imp 19012 89
= 649 876
imp 19014 89
all 19015
imp 19016 89
+ 1018 127
= 19018 599
+ 19006 142
= 19020 599
imp 19021 219
imp 19019 19022
imp 19017 19023
= 1949 1789
imp 19025 89
all 19026
imp 19027 89
+ 1171 142
= 19029 606
* 876 1
+ 19031 282
= 19032 606
imp 19033 219
imp 19030 19034
imp 19028 19035
all 19036
= 2268 3073
imp 19038 89
all 19039
imp 19040 89
+ 2181 282
= 19042 777
* 1789 1
+ 19044 17
= 19045 777
imp 19046 219
imp 19043 19047
imp 19041 19048
all 19049
all 19050
= 649 3179
imp 19052 89
all 19053
imp 19054 89
+ 3074 127
= 19056 810
* 3073 1
+ 19058 17
= 19059 810
imp 19060 219
imp 19057 19061
imp 19055 19062
all 19063
all 19064
all 19065
all 12420
spec 668 282 2560
spec 19067 142 19068
spec 19066 17 19069
spec 19051 127 19070
spec 19037 1 19071
spec 19024 5 19072
mp 19013 19073 2560
mp 660 19074 2560
mp 657 19075 2560
mp 123 14559 19076
= 1949 876
imp 19078 89
all 19079
imp 19080 89
= 19003 599
= 19007 599
imp 19083 367
imp 19082 19084
imp 19081 19085
= 2268 1789
imp 19087 89
all 19088
imp 19089 89
+ 1171 282
= 19091 606
+ 19031 142
= 19093 606
imp 19094 219
imp 19092 19095
imp 19090 19096
all 19097
= 2943 3073
imp 19099 89
all 19100
imp 19101 89
+ 2181 599
= 19103 777
imp 19104 19047
imp 19102 19105
all 19106
all 19107
spec 19066 127 19069
spec 19108 17 19109
spec 19098 5 19110
spec 19086 1 19111
mp 654 19112 2560
mp 657 19113 2560
mp 660 19114 2560
mp 219 19077 19115
subst 1264 5 1 19116 6201
subst 1275 1 5 19117 5072
refl 18997
law 19119
subst 19009 5 1 19118 19120
= 1 19018
refl 659
law 19123
subst 19122 659 282 2560 19124
subst 19005 659 18997 19121 19125
subst 19004 282 18997 19126 2560
mp 18998 19002 19127
mp 4388 2560 19128
intro 19129
gen 19130
mp 18996 2560 19131
intro 19132
dne 19133
mp 37 2560 19134
intro 19135
gen 19136
mp 677 2560 19137
intro 19138
dne 19139
intro 19140
mp 685 2560 2560
intro 19142
intro 19143
mp 687 2560 19144
intro 19145
dne 19146
mp 685 19141 19147
intro 19148
mp 390 2560 2560
intro 19150
intro 19151
mp 687 2560 19152
intro 19153
dne 19154
mp 390 19149 19155
intro 19156
mp 688 19157 2560
intro 19158
mp 678 2560 2560
intro 19160
intro 19161
mp 680 2560 19162
intro 19163
dne 19164
mp 678 19159 19165
intro 19166
intro 14481
intro 19168
mp 680 2560 19169
intro 19170
dne 19171
mp 673 19167 19172
intro 19173
mp 681 19174 2560
intro 19175
intro 19176
gen 19177
gen 19178
gen 19179
gen 19180
mp 694 18994 19181
intro 19182
s 19003
+ 19184 1
= 19185 19003
imp 19186 89
all 19187
imp 19188 89
spec 196 656 2560
+ 19018 1
= 19191 19003
imp 19192 89
all 19193
imp 19194 89
= 19185 19018
imp 19196 89
all 19197
imp 19198 89
+ 16315 282
s 19200
+ 19201 1
+ 5403 142
= 19202 19203
imp 19204 89
all 19205
imp 19206 89
+ 19203 1
= 19208 5
imp 19209 89
all 19210
imp 19211 89
= 19202 5
imp 19213 89
all 19214
imp 19215 89
imp 19212 19216
imp 19207 19217
* 1789 142
+ 19219 599
s 19220
+ 19221 1
= 19222 17
imp 19223 89
all 19224
imp 19225 89
= 19222 5
imp 19227 89
all 19228
imp 19229 89
imp 123 19230
imp 19226 19231
all 19232
s 656
spec 140 19234 2560
spec 19233 659 19235
spec 19218 656 19236
+ 5390 650
+ 19238 1
= 19239 19018
imp 19240 89
all 19241
imp 19242 89
= 19185 19238
imp 19244 89
all 19245
imp 19246 89
+ 16315 876
= 19202 19248
imp 19249 89
all 19250
imp 19251 89
+ 19248 1
= 19253 5
imp 19254 89
all 19255
imp 19256 89
imp 19257 19216
imp 19252 19258
+ 655 648
spec 19233 19260 19235
spec 19259 659 19261
+ 5390 648
+ 19263 1
= 19264 19238
imp 19265 89
all 19266
imp 19267 89
= 19185 19263
imp 19269 89
all 19270
imp 19271 89
+ 16315 650
= 19202 19273
imp 19274 89
all 19275
imp 19276 89
+ 19273 1
= 19278 5
imp 19279 89
all 19280
imp 19281 89
imp 19282 19216
imp 19277 19283
+ 655 386
spec 19233 19285 19235
spec 19284 19260 19286
= 19234 19285
= 19184 1
imp 19289 19216
spec 125 19234 2560
spec 19290 19285 19291
= 1 19263
addS 655 127
law 19294
refl 19285
law 19296
subst 19293 19285 19234 19295 19297
mp 19288 19292 19298
mp 19272 19287 19299
= 5391 5390
imp 19301 89
all 19302
imp 19303 89
+ 16315 1
= 19305 16315
imp 19306 89
all 19307
imp 19308 89
+ 16315 5
= 19278 19310
imp 19311 89
all 19312
imp 19313 89
imp 5322 19314
imp 19309 19315
+ 19219 1
= 19317 19219
imp 19318 89
all 19319
imp 19320 89
+ 19219 17
+ 19322 1
+ 19219 5
= 19323 19324
imp 19325 89
all 19326
imp 19327 89
imp 123 19328
imp 19321 19329
all 19330
+ 17331 1
= 19332 127
imp 19333 89
all 19334
imp 19335 89
+ 17331 17
+ 19337 1
= 19338 150
imp 19339 89
all 19340
imp 19341 89
imp 123 19342
imp 19336 19343
all 19344
all 19345
spec 159 655 2560
spec 19346 655 19347
spec 19331 386 19348
spec 19316 648 19349
spec 107 655 2560
mp 19304 19350 19351
mp 654 19352 2560
mp 19268 19300 19353
mp 19247 19262 19354
+ 1018 1
= 19356 19018
imp 19357 89
all 19358
imp 19359 89
= 19239 1018
imp 19361 89
all 19362
imp 19363 89
= 19253 5403
imp 19365 89
all 19366
imp 19367 89
= 5404 5
imp 19369 89
all 19370
imp 19371 89
imp 19372 19257
imp 19368 19373
+ 19219 1789
+ 19375 1
= 19376 17
imp 19377 89
all 19378
imp 19379 89
= 19376 5
imp 19381 89
all 19382
imp 19383 89
imp 123 19384
imp 19380 19385
all 19386
spec 140 19260 2560
spec 19387 658 19388
spec 19374 659 19389
* 650 183
+ 19391 1
= 19392 1018
imp 19393 89
all 19394
imp 19395 89
= 19239 19391
imp 19397 89
all 19398
imp 19399 89
* 876 386
= 19253 19401
imp 19402 89
all 19403
imp 19404 89
+ 19401 1
= 19406 5
imp 19407 89
all 19408
imp 19409 89
imp 19410 19257
imp 19405 19411
* 648 6
spec 19387 19413 19388
spec 19412 658 19414
= 19260 19413
= 19238 1
imp 19417 19257
spec 125 19260 2560
spec 19418 19413 19419
= 1 19391
mulS 648 5
law 19422
refl 19413
law 19424
subst 19421 19413 19260 19423 19425
mp 19416 19420 19426
mp 19400 19415 19427
= 19406 1171
imp 19429 89
all 19430
imp 19431 89
imp 5018 19432
imp 16314 19433
= 2943 1789
imp 19435 89
all 19436
imp 19437 89
= 10334 2181
imp 19439 89
all 19440
imp 19441 89
imp 123 19442
imp 19438 19443
all 19444
= 6802 127
imp 19446 89
all 19447
imp 19448 89
* 3073 17
+ 19450 1
= 19451 163
imp 19452 89
all 19453
imp 19454 89
imp 123 19455
imp 19449 19456
all 19457
all 19458
spec 172 648 2560
spec 19459 648 19460
spec 19445 6 19461
spec 19434 1 19462
mp 16310 19463 16348
mp 201 19464 2560
mp 19396 19428 19465
mp 19364 19390 19466
= 659 659
spec 19358 17 2560
mp 19468 19469 19124
intro 19470
mp 19360 19467 19471
mp 19243 19355 19472
mp 19199 19237 19473
= 659 656
= 19018 1
imp 19476 19212
spec 125 659 2560
spec 19477 656 19478
= 1 19003
refl 656
law 19481
subst 19480 656 282 2560 19482
subst 19476 282 656 19483 2560
mp 19475 19479 19484
mp 19195 19474 19485
mp 19189 19190 19486
intro 19487
mp 201 19488 6569
intro 19489
dne 19490
intro 19491
intro 19492
intro 19493
gen 19494
gen 19495
gen 19496
gen 19497
gen 19498
gen 19499
mp 669 19183 19500
intro 19501
mp 219 6641 14197
spec 8168 1 8169
subst 1275 1 5 2560 5072
mp 119 19504 19505
mp 123 2560 19506
intro 19507
mp 2320 19503 19508
intro 19509
gen 19510
gen 19511
mp 647 19502 19512
intro 19513
+ 5 273
= 19515 142
spec 11651 273 2560
* 5 515
+ 17 19518
= 19519 1
spec 8992 273 8993
subst 19520 274 142 18969 19521
mp 19516 19517 19522
intro 19523
mp 11653 2560 19524
intro 19525
gen 19526
mp 277 18964 19527
intro 19528
dne 19529
intro 19530
gen 19531
gen 19532
gen 19533
gen 19534
mp 644 19514 19535
intro 19536
s 12444
* 19538 1
* 18264 17
s 19540
= 19539 19541
imp 19542 89
all 19543
imp 19544 89
imp 1528 19545
all 19546
imp 19547 89
all 19548
imp 219 455
imp 332 19550
all 19551
* 6 599
s 19553
* 19554 1
* 16935 17
s 19556
= 19555 19557
imp 19558 89
all 19559
imp 19560 89
imp 510 19561
all 19562
imp 19563 89
all 19564
imp 19565 89
imp 19552 19566
imp 447 19567
spec 529 17 2560
spec 19568 5 19569
mp 580 19570 2560
mp 587 19571 2560
+ 18269 127
= 5 19573
imp 19574 89
all 19575
imp 19576 89
imp 19577 89
imp 18827 19578
imp 19579 89
imp 786 17948
imp 770 19581
all 19582
all 19583
imp 19584 89
imp 19580 19585
imp 19586 89
imp 19587 89
all 19588
imp 19589 89
s 18966
* 514 282
+ 19592 17
* 19591 19593
+ 282 19594
= 19595 549
imp 19596 89
all 19597
imp 19598 89
imp 19599 89
imp 547 19600
imp 19601 89
* 18291 127
s 19603
* 18290 606
+ 19605 142
* 19604 19606
+ 606 19607
= 19608 608
imp 19609 89
all 19610
imp 19611 89
imp 19612 89
imp 605 19613
imp 19614 89
imp 615 19615
imp 598 19616
all 19617
all 19618
imp 19619 89
imp 19602 19620
imp 19621 89
s 405
* 267 142
+ 19624 5
* 19623 19625
+ 142 19626
spec 19588 19627 2560
= 25 514
imp 19629 89
all 19630
imp 19631 89
spec 5507 267 5508
= 143 514
imp 19634 89
all 19635
imp 19636 89
imp 8009 136
imp 12374 19638
spec 8141 127 8142
spec 19639 267 19640
mp 11569 19641 2560
= 8185 514
imp 19643 89
all 19644
imp 19645 89
= 143 8184
imp 19647 89
all 19648
imp 19649 89
* 51 282
= 2001 19651
imp 19652 89
all 19653
imp 19654 89
+ 19651 1
= 19656 5
imp 19657 89
all 19658
imp 19659 89
imp 19660 8009
imp 19655 19661
spec 8598 6132 8599
spec 19662 267 19663
= 127 6132
spec 8612 6132 8613
= 1 8184
spec 56 127 2560
refl 6132
law 19669
subst 19667 6132 127 19668 19670
mp 19665 19666 19671
mp 19650 19664 19672
= 19656 655
imp 19674 89
all 19675
imp 19676 89
imp 8009 19677
imp 12334 19678
= 319 650
imp 19680 89
all 19681
imp 19682 89
= 8145 1018
imp 19684 89
all 19685
imp 19686 89
imp 123 19687
imp 19683 19688
all 19689
spec 8220 183 8221
spec 19690 127 19691
spec 19679 127 19692
spec 323 17 2560
mp 12330 19693 19694
mp 5780 19695 8682
mp 19646 19673 19696
mp 19637 19642 19697
mp 19632 19633 19698
mp 547 2560 19699
* 1 19625
+ 19701 142
* 19702 268
+ 19703 5
= 19627 19704
spec 19597 19702 2560
s 557
* 19707 19593
+ 282 19708
* 1 19593
+ 19710 282
* 19711 515
+ 19712 17
= 19709 19713
s 18828
* 18263 599
+ 19716 5
* 19715 19717
+ 599 19718
* 1 19717
+ 19720 599
* 19721 18264
+ 19722 5
= 19719 19723
all 19724
s 18851
* 18290 17
+ 19727 5
* 19726 19728
+ 17 19729
* 1 19728
+ 19731 17
* 19732 18291
+ 19733 5
= 19730 19734
all 19735
all 19736
spec 542 267 2560
spec 19737 142 19738
spec 19725 5 19739
spec 19714 1 19740
mp 19705 19706 19741
intro 19742
mp 19599 19700 19743
intro 19744
mp 19602 2560 19745
= 18906 19607
imp 19747 89
all 19748
imp 19749 89
* 17492 1
= 19751 5
imp 19752 89
all 19753
imp 19754 89
+ 777 5
= 19756 17529
imp 19757 89
all 19758
imp 19759 89
imp 19760 89
imp 17528 19761
imp 19762 89
imp 19755 19763
imp 17536 19764
+ 19716 127
* 19541 19766
= 184 17538
imp 19768 89
all 19769
imp 19770 89
+ 17543 17
= 810 19772
imp 19773 89
all 19774
imp 19775 89
imp 19776 89
imp 19771 19777
imp 19778 89
* 17538 1
= 19780 5
imp 19781 89
all 19782
imp 19783 89
+ 810 5
= 19785 19772
imp 19786 89
all 19787
imp 19788 89
imp 19789 89
imp 19771 19790
imp 19791 89
imp 19784 19792
imp 19779 19793
all 19794
= 184 18053
imp 19796 89
all 19797
imp 19798 89
+ 18058 17
= 2008 19800
imp 19801 89
all 19802
imp 19803 89
imp 19804 89
imp 19799 19805
imp 19806 89
* 18053 1
= 19808 5
imp 19809 89
all 19810
imp 19811 89
+ 2008 5
= 19813 19800
imp 19814 89
all 19815
imp 19816 89
imp 19817 89
imp 19799 19818
imp 19819 89
imp 19812 19820
imp 19807 19821
all 19822
all 19823
= 3053 549
imp 19825 89
all 19826
imp 19827 89
imp 19828 89
imp 547 19829
imp 19830 89
+ 3053 5
= 19832 549
imp 19833 89
all 19834
imp 19835 89
imp 19836 89
imp 547 19837
imp 19838 89
imp 561 19839
imp 19831 19840
all 19841
all 19842
all 19843
spec 575 599 2560
spec 19844 282 19845
spec 19824 5 19846
spec 19795 1 19847
spec 19765 19767 19848
mp 615 19849 2560
= 18906 19604
imp 19851 89
all 19852
imp 19853 89
* 876 606
s 19855
* 19856 142
s 19857
= 19751 19858
imp 19859 89
all 19860
imp 19861 89
* 19858 5
= 19751 19863
imp 19864 89
all 19865
imp 19866 89
imp 19862 19867
= 19780 17
imp 19869 89
all 19870
imp 19871 89
= 19780 69
imp 19873 89
all 19874
imp 19875 89
imp 19872 19876
all 19877
spec 352 19538 2560
spec 19878 19541 19879
spec 19868 19766 19880
* 6 606
s 19882
* 19883 1
= 19884 19858
imp 19885 89
all 19886
imp 19887 89
imp 4661 19888
spec 19889 5 2560
mp 598 19890 2560
mp 19854 19881 19891
mp 19750 19850 19892
intro 19893
intro 19894
gen 19895
gen 19896
mp 19619 19746 19897
intro 19898
mp 19622 19628 19899
intro 19900
mp 19590 2560 19901
intro 19902
gen 19903
mp 19549 19572 19904
intro 19905
dne 19906
intro 19907
intro 19908
intro 19909
gen 19910
gen 19911
gen 19912
gen 19913
mp 639 19537 19914
intro 19915
mp 547 2560 2560
intro 19917
intro 19918
mp 555 2560 19919
intro 19920
dne 19921
mp 547 2560 19922
mp 553 2560 2560
intro 19924
intro 19925
mp 555 2560 19926
intro 19927
dne 19928
+ 599 17
= 19930 19573
imp 19931 89
all 19932
imp 19933 89
= 18828 17
imp 19935 89
all 19936
+ 606 127
+ 18296 142
= 19938 19939
imp 19940 89
all 19941
imp 19942 89
* 8 18264
+ 19944 127
= 19930 19945
spec 19941 8 2560
* 18 18291
+ 19948 142
= 8440 19949
* 5 18264
+ 19951 127
refl 599
law 19953
subst 3288 599 19952 2560 19954
* 17 18291
+ 19956 142
+ 19957 1
= 19958 19949
* 18291 5
= 1 19960
refl 18828
law 19962
subst 19961 18828 17 2560 19963
subst 1341 17 18828 19964 4381
+ 19957 19960
= 19966 1
* 1 11093
* 5 11093
+ 283 127
+ 19969 19970
+ 5 19971
+ 7402 19972
+ 19968 19973
+ 1 19974
= 1 19949
= 19949 1
+ 19969 283
+ 5 19978
+ 7402 19979
+ 19968 19980
+ 1 19981
+ 19982 127
* 5 11155
* 17 11155
+ 19985 13125
+ 17 19986
+ 924 19987
+ 19984 19988
+ 5 19989
+ 19990 142
= 19991 1
+ 19981 127
+ 1 19993
+ 19989 142
+ 5 19995
= 19996 8
= 19995 1
+ 19980 127
+ 19968 19999
+ 19988 142
+ 19984 20001
+ 19984 1
= 20002 20003
= 20001 1
+ 19979 127
+ 7402 20006
+ 19987 142
+ 924 20008
+ 924 1
= 20009 20010
= 20008 1
+ 19978 127
+ 5 20013
+ 19986 142
+ 17 20015
= 20016 25
+ 19986 1
+ 13125 1
+ 19985 20019
= 20018 20020
* 599 606
* 127 20022
+ 20023 5
+ 20024 1
+ 20023 8
= 20025 20026
all 20027
spec 23 19969 2560
spec 20028 283 20029
spec 20021 127 20030
refl 20014
law 20032
subst 20017 20013 19971 20031 20033
+ 19987 1
+ 17 20018
= 20035 20036
+ 127 8
= 174 20038
all 20039
spec 23 5 2560
spec 20040 19978 20041
spec 20037 127 20042
subst 20012 20014 19972 20034 20043
refl 20007
law 20045
subst 20011 20006 19972 20044 20046
+ 19988 1
+ 924 20035
= 20048 20049
+ 13244 5
+ 20051 1
+ 13244 8
= 20052 20053
all 20054
spec 23 7402 2560
spec 20055 19979 20056
spec 20050 127 20057
subst 20005 20007 19973 20047 20058
refl 20000
law 20060
subst 20004 19999 19973 20059 20061
+ 19989 1
+ 19984 20048
= 20063 20064
* 17 20022
+ 20066 5
+ 20067 1
+ 20066 8
= 20068 20069
all 20070
spec 23 19968 2560
spec 20071 19980 20072
spec 20065 127 20073
subst 19998 20000 19974 20062 20074
refl 19994
law 20076
subst 19997 19993 19974 20075 20077
+ 19990 1
+ 5 20063
= 20079 20080
spec 23 1 2560
spec 22 19981 20082
spec 20081 127 20083
subst 19992 19994 19975 20078 20084
= 19949 8394
= 19948 1
+ 11093 282
+ 51 20088
* 13 20089
+ 11155 599
+ 51 20091
* 13924 20092
= 20093 1
+ 19968 7402
+ 1 20095
+ 20096 19979
+ 19984 924
+ 5 20098
+ 20099 19987
= 20100 1
+ 20095 19979
+ 1 20102
+ 20098 19987
+ 5 20104
= 20105 8
+ 20098 1
+ 19984 20010
= 20107 20108
spec 20071 7402 20072
spec 20109 19979 20110
refl 20103
law 20112
subst 20106 20102 19981 20111 20113
+ 20099 1
+ 5 20107
= 20115 20116
spec 22 20095 20082
spec 20117 19979 20118
subst 20101 20103 19982 20114 20119
* 1 20089
* 5 20089
+ 20121 20122
* 5 20092
* 17 20092
+ 20124 20125
= 20126 1
+ 20096 20122
+ 20099 20125
= 20129 20115
= 20125 1
* 5 20088
+ 6430 20132
* 17 20091
+ 7016 20134
= 20135 1
+ 5 20132
+ 17 20134
= 20138 25
+ 11155 1
* 17 20140
+ 19985 70
= 20141 20142
* 127 8
+ 163 341
= 20144 20145
all 20146
spec 74 5 2560
spec 20147 11093 20148
spec 20143 282 20149
refl 20137
law 20151
subst 20139 20132 19978 20150 20152
+ 1 20134
= 20135 20154
refl 20133
law 20156
subst 20155 6430 5 5586 20157
subst 20136 20137 19979 20153 20158
* 17 319
+ 7016 70
= 20160 20161
spec 20147 51 20148
spec 20162 20088 20163
subst 20131 20133 19979 20159 20164
refl 20128
law 20166
subst 20130 20122 19979 20165 20167
+ 1 20125
= 20126 20169
= 20124 1
* 1 20088
+ 52 20172
* 5 20091
+ 6430 20174
= 20175 1
+ 1 20172
+ 5 20174
= 20178 8
* 5 20140
+ 19984 59
= 20180 20181
spec 73 11093 6441
spec 20182 282 20183
refl 20177
law 20185
subst 20179 20172 20095 20184 20186
+ 1 20174
= 20175 20188
refl 20173
law 20190
subst 20189 52 1 6434 20191
subst 20176 20177 20096 20187 20192
spec 6440 20088 6442
subst 20171 20173 20096 20193 20194
refl 20123
law 20196
subst 20170 20121 20096 20195 20197
subst 20127 20128 20097 20168 20198
* 13924 1
+ 59 70
= 20200 20201
spec 80 1 2560
spec 79 5 20203
spec 20202 20089 20204
subst 20094 20123 20097 20199 20205
subst 20094 20097 19982 20120 20206
* 13 18264
* 13924 18291
= 20209 20200
= 18291 1
+ 20088 51
+ 20091 51
= 20213 1
+ 51 282
+ 11093 20215
+ 11155 319
+ 51 20140
= 20217 20218
+ 20022 8
+ 20022 1
+ 5 20221
= 20220 20222
all 20223
spec 34 11093 2560
spec 20224 51 20225
spec 20219 282 20226
+ 11093 15530
+ 599 51
+ 11155 20229
= 20230 20140
spec 13590 51 13591
refl 20228
law 20233
subst 20231 15530 20215 20232 20234
+ 20091 1
+ 11155 3042
= 20236 20237
+ 20022 5
+ 20239 1
= 20240 20220
all 20241
spec 23 11093 2560
spec 20242 282 20243
spec 20238 51 20244
subst 20214 20228 20216 20235 20245
subst 20214 20216 20089 20227 20246
s 20088
= 1 20213
+ 20088 0
s 20250
+ 20091 0
s 20252
= 20253 208
add0 20088
law 20255
refl 20251
law 20257
subst 20254 20250 20088 20256 20258
addS 20088 0
law 20260
subst 20214 20251 20248 20259 20261
refl 20212
law 20263
subst 20249 20212 20248 20262 20264
= 18291 208
= 18290 1
* 10246 282
* 20215 599
= 20269 1
+ 282 11093
spec 13590 11093 13591
+ 19651 11093
* 51 599
+ 20274 11155
+ 1 11155
= 20275 20276
spec 56 282 2560
refl 20273
law 20279
subst 20277 19651 282 20278 20280
* 20215 1
+ 55 1433
= 20282 20283
spec 4109 142 4110
spec 20284 282 20285
subst 20270 20273 20271 20281 20286
subst 20270 20271 20088 20272 20287
= 18290 9696
= 650 1
= 1 15530
= 15530 1
= 15196 208
add0 142
law 20294
refl 10277
law 20296
subst 20293 10276 142 20295 20297
addS 142 0
law 20299
subst 20292 10277 648 20298 20300
refl 10273
law 20302
subst 20291 10273 648 20301 20303
subst 20290 10273 10246 15533 20304
refl 18263
law 20306
subst 20289 648 10246 20305 20307
subst 20267 20268 20088 20288 20308
refl 18264
law 20310
subst 20266 18263 20088 20309 20311
subst 20211 20248 20212 20265 20312
subst 20211 20212 20089 20247 20313
refl 20208
law 20315
subst 20210 18264 20089 20314 20316
= 19948 18296
refl 19944
law 20319
subst 20318 8 13 13946 20320
subst 20087 20208 20090 20317 20321
subst 20087 20090 19982 20207 20322
refl 19945
law 20324
subst 20086 19944 19982 20323 20325
subst 19977 19983 19975 20085 20326
subst 19976 19945 19975 20327 20325
+ 19972 20096
+ 13125 142
+ 19985 20330
+ 17 20331
+ 20332 20099
= 20333 1
+ 7402 19971
+ 19968 20335
+ 1 20336
+ 5 20337
+ 924 20331
+ 19984 20339
+ 5 20340
+ 17 20341
= 20342 1
+ 5 20336
+ 1 20344
+ 17 20340
+ 5 20346
= 20347 8
= 20346 1
+ 5 20335
+ 19968 20350
+ 17 20339
+ 19984 20352
= 20353 20003
+ 17 20010
+ 924 25
= 20355 20356
+ 5 128
= 20038 20358
all 20359
spec 34 5 2560
spec 20360 7402 20361
spec 20357 19971 20362
refl 20351
law 20364
subst 20354 20350 19973 20363 20365
+ 17 20003
+ 19984 25
= 20367 20368
spec 20360 19968 20361
spec 20369 20335 20370
subst 20349 20351 19974 20366 20371
refl 20345
law 20373
subst 20348 20344 19974 20372 20374
spec 20360 1 20361
spec 32 20336 20376
subst 20343 20345 19975 20375 20377
+ 19971 20096
+ 5 20379
+ 20331 20099
+ 17 20381
= 20382 25
= 20381 1
+ 7402 19970
+ 19968 20385
+ 1 20386
+ 19969 20387
+ 924 20330
+ 19984 20389
+ 5 20390
+ 19985 20391
= 20392 1
+ 19969 20386
+ 1 20394
+ 19985 20390
+ 5 20396
= 20397 8
= 20396 1
+ 19969 20385
+ 19968 20400
+ 19985 20389
+ 19984 20402
= 20403 20003
+ 19985 20010
+ 19985 1
+ 924 20406
= 20405 20407
+ 20023 1
+ 5 20409
= 20026 20410
all 20411
spec 34 19969 2560
spec 20412 7402 20413
spec 20408 19970 20414
refl 20401
law 20416
subst 20404 20400 20335 20415 20417
+ 19985 20003
+ 19984 20406
= 20419 20420
spec 20412 19968 20413
spec 20421 20385 20422
subst 20399 20401 20336 20418 20423
refl 20395
law 20425
subst 20398 20394 20336 20424 20426
+ 19985 8
+ 5 20406
= 20428 20429
spec 20412 1 20413
spec 20430 20386 20431
subst 20393 20395 20337 20427 20432
+ 19970 20096
+ 19969 20434
+ 20330 20099
+ 19985 20436
= 20437 20406
= 20436 1
+ 7402 127
+ 19968 20440
+ 1 20441
+ 283 20442
+ 924 142
+ 19984 20444
+ 5 20445
+ 13125 20446
= 20447 1
+ 283 20441
+ 1 20449
+ 13125 20445
+ 5 20451
= 20452 8
= 20451 1
+ 283 20440
+ 19968 20455
+ 13125 20444
+ 19984 20457
= 20458 20003
+ 13125 20010
+ 924 20019
= 20460 20461
+ 10646 8
+ 10646 1
+ 5 20464
= 20463 20465
all 20466
spec 34 283 2560
spec 20467 7402 20468
spec 20462 127 20469
refl 20456
law 20471
subst 20459 20455 20385 20470 20472
+ 13125 20003
+ 19984 20019
= 20474 20475
spec 20467 19968 20468
spec 20476 20440 20477
subst 20454 20456 20386 20473 20478
refl 20450
law 20480
subst 20453 20449 20386 20479 20481
+ 13125 8
+ 5 20019
= 20483 20484
spec 20467 1 20468
spec 20485 20441 20486
subst 20448 20450 20387 20482 20487
+ 127 20096
+ 283 20489
+ 142 20099
+ 13125 20491
= 20492 20019
= 20491 1
+ 127 20095
+ 1 20495
+ 142 20098
+ 5 20497
= 20498 8
= 20497 1
+ 127 7402
+ 19968 20501
+ 142 924
+ 19984 20503
= 20504 20003
spec 8406 7402 8407
refl 20502
law 20507
subst 20505 20501 20440 20506 20508
+ 142 20003
+ 19984 143
= 20510 20511
+ 282 8
+ 5 2001
= 20513 20514
all 20515
spec 34 127 2560
spec 20516 19968 20517
spec 20512 7402 20518
subst 20500 20502 20441 20509 20519
refl 20496
law 20521
subst 20499 20495 20441 20520 20522
spec 20516 1 20517
spec 15524 20095 20524
subst 20494 20496 20442 20523 20525
refl 20490
law 20527
subst 20493 20489 20442 20526 20528
+ 20330 1
+ 13125 143
= 20530 20531
+ 10646 5
+ 20533 1
= 20534 20463
all 20535
spec 23 283 2560
spec 20536 127 20537
spec 20532 20096 20538
subst 20439 20490 20443 20529 20539
subst 20439 20443 20387 20488 20540
refl 20435
law 20542
subst 20438 20434 20387 20541 20543
+ 20331 1
+ 19985 20530
= 20545 20546
spec 20028 19970 20029
spec 20547 20096 20548
subst 20384 20435 20388 20544 20549
subst 20384 20388 20337 20433 20550
refl 20380
law 20552
subst 20383 20379 20337 20551 20553
+ 20332 1
+ 17 20545
= 20555 20556
spec 20040 19971 20041
spec 20557 20096 20558
subst 20334 20380 20338 20554 20559
subst 20334 20338 19975 20378 20560
+ 19972 18828
+ 20332 19960
= 20563 20555
= 19960 1
* 20089 1
* 20092 5
= 20567 1
* 20088 1
+ 55 20569
* 20091 5
+ 248 20571
= 20572 1
+ 1 20569
+ 5 20571
= 20575 8
= 20571 1
+ 11360 1433
* 11155 5
+ 20579 7532
= 20580 1
+ 19968 1433
+ 19984 7532
= 20583 20003
= 3110 9696
spec 66 282 2560
spec 20585 1 20586
refl 20582
law 20588
subst 20584 1433 7402 20587 20589
= 20580 14217
= 20579 1
* 142 7402
* 282 924
= 20594 1
* 4403 282
* 283 1
* 5 1433
= 20597 20598
spec 85 142 9808
spec 20599 282 20600
* 1466 282
* 1431 599
= 20603 9696
spec 11312 1 11313
refl 20602
law 20606
subst 20604 1466 4403 20605 20607
= 1 20603
spec 11527 1 11528
spec 11345 282 20610
subst 20609 20602 20593 20611 20607
subst 20595 20602 20596 20608 20612
subst 20595 20596 19968 20601 20613
* 282 7532
= 20615 1433
refl 11361
law 20617
subst 20616 1433 7402 20587 20618
* 11155 1
* 282 3110
= 20620 20621
spec 11527 282 11528
spec 20622 1 20623
subst 20592 11361 20593 20619 20624
subst 20592 20593 19968 20614 20625
refl 20578
law 20627
subst 20591 11360 19968 20626 20628
subst 20581 20582 20095 20590 20629
* 20091 1
+ 20620 3110
= 20631 20632
* 20239 1
* 20022 1
+ 20635 59
= 20634 20636
all 20637
spec 80 11093 2560
spec 20638 282 20639
spec 20633 1 20640
subst 20577 20578 20095 20630 20641
refl 20574
law 20643
subst 20576 20569 20095 20642 20644
+ 1 20571
= 20572 20646
refl 20570
law 20648
subst 20647 55 1 6115 20649
subst 20573 20574 20096 20645 20650
* 20092 1
+ 55 20631
= 20652 20653
spec 4109 20088 4110
spec 20654 1 20655
subst 20568 20570 20096 20651 20656
= 19960 64
subst 20658 18264 20089 20314 19963
subst 20565 20566 20096 20657 20659
refl 20562
law 20661
subst 20564 18828 20096 20660 20662
+ 1 19960
= 19966 20664
= 19957 1
= 19957 8394
= 19956 1
= 19956 70
refl 19951
law 20670
subst 20669 18264 20089 20314 20671
subst 20668 20122 19979 20165 20672
refl 19952
law 20674
subst 20667 19951 19979 20673 20675
subst 20666 20006 19972 20044 20676
+ 19952 18828
refl 20678
law 20679
subst 20665 19952 19972 20677 20680
subst 19967 20562 20329 20663 20681
subst 19967 20329 19975 20561 20682
subst 19967 19975 19945 20328 20683
subst 19959 18828 17 19965 20684
subst 19950 19952 599 19955 20685
mp 19946 19947 20686
intro 20687
mp 19943 2560 20688
intro 20689
gen 20690
mp 19937 2560 20691
intro 20692
dne 20693
mp 19934 2560 20694
intro 20695
gen 20696
mp 552 19929 20697
intro 20698
dne 20699
mp 566 19923 20700
intro 20701
intro 20702
intro 20703
gen 20704
gen 20705
gen 20706
gen 20707
gen 20708
mp 576 19916 20709
intro 20710
* 753 1561
+ 127 20712
= 20713 1
* 1 1825
* 17 5600
* 1 20716
+ 17 1706
+ 5 20718
+ 20717 20719
+ 11413 20720
+ 20715 20721
+ 64 20722
* 5 1561
+ 20724 127
* 20725 648
+ 20726 17
= 1 20727
= 20727 1
+ 20717 20718
+ 11413 20730
+ 20715 20731
+ 64 20732
+ 20733 5
* 5 1701
* 127 5648
* 5 20736
+ 127 4399
+ 20737 20738
+ 11316 20739
+ 20735 20740
+ 3790 20741
+ 20742 17
= 20743 1
+ 20732 5
+ 64 20745
+ 20741 17
+ 3790 20747
+ 3790 1
= 20748 20749
= 20747 1
+ 20731 5
+ 20715 20752
+ 20740 17
+ 20735 20754
+ 20735 1
= 20755 20756
= 20754 1
+ 20730 5
+ 11413 20759
+ 20739 17
+ 11316 20761
+ 11316 1
= 20762 20763
= 20761 1
+ 20718 5
+ 20717 20766
+ 20738 17
+ 20737 20768
+ 20737 1
= 20769 20770
= 20768 1
+ 5 1706
+ 17 20773
+ 127 25
+ 17 128
= 20775 20776
spec 15525 5 15526
spec 20777 1706 20778
+ 1706 5
+ 17 20780
+ 4399 17
+ 127 20782
= 20783 128
+ 4399 1
+ 1 4399
= 20785 20786
spec 15 1706 2560
spec 20787 5 20788
refl 20781
law 20790
subst 20784 20780 20773 20789 20791
+ 20738 1
+ 127 20785
= 20793 20794
spec 15541 1706 15542
spec 20795 5 20796
subst 20772 20781 20774 20792 20797
subst 20772 20774 20719 20779 20798
refl 20767
law 20800
subst 20771 20766 20719 20799 20801
+ 20739 1
+ 20737 20793
= 20803 20804
* 142 5757
* 17 20806
+ 20807 5
+ 20808 1
+ 20807 8
= 20809 20810
all 20811
spec 23 20717 2560
spec 20812 20718 20813
spec 20805 5 20814
subst 20765 20767 20720 20802 20815
refl 20760
law 20817
subst 20764 20759 20720 20816 20818
+ 20740 1
+ 11316 20803
= 20820 20821
* 17 11093
+ 20823 5
+ 20824 1
+ 20823 8
= 20825 20826
all 20827
spec 23 11413 2560
spec 20828 20730 20829
spec 20822 5 20830
subst 20758 20760 20721 20819 20831
refl 20753
law 20833
subst 20757 20752 20721 20832 20834
+ 20741 1
+ 20735 20820
= 20836 20837
* 17 884
+ 20839 5
+ 20840 1
+ 20839 8
= 20841 20842
all 20843
spec 23 20715 2560
spec 20844 20731 20845
spec 20838 5 20846
subst 20751 20753 20722 20835 20847
refl 20746
law 20849
subst 20750 20745 20722 20848 20850
+ 20742 1
+ 3790 20836
= 20852 20853
+ 20780 1
+ 1706 8
= 20855 20856
all 20857
spec 23 64 2560
spec 20858 20732 20859
spec 20854 5 20860
subst 20744 20746 20723 20851 20861
= 20727 42
= 20726 1
+ 11413 17
+ 64 20865
* 20866 8402
+ 11316 127
+ 3790 20868
* 20869 10246
= 20870 1
+ 64 20715
+ 20872 20731
+ 3790 20735
+ 20874 1
+ 3790 20756
= 20875 20876
spec 20858 20715 20859
spec 20877 20731 20878
* 64 8402
* 20865 8402
+ 20880 20881
* 3790 10246
* 20868 10246
+ 20883 20884
= 20885 1
+ 20872 20881
+ 20874 20884
= 20888 20875
= 20884 1
+ 11413 20717
+ 20891 20718
+ 11316 20737
+ 20893 1
+ 11316 20770
= 20894 20895
spec 20828 20717 20829
spec 20896 20718 20897
* 11413 8402
* 17 8402
+ 20899 20900
* 11316 10246
* 127 10246
+ 20902 20903
= 20904 1
+ 20891 20900
+ 20893 20903
= 20907 20894
= 20903 1
+ 7016 1706
+ 8016 4399
= 20911 20786
refl 20910
law 20913
subst 20912 7016 17 8045 20914
* 127 319
+ 8016 341
= 20916 20917
* 142 8
+ 1464 1466
= 20919 20920
all 20921
spec 74 17 2560
spec 20922 51 20923
spec 20918 127 20924
subst 20909 20910 20718 20915 20925
refl 20906
law 20927
subst 20908 20900 20718 20926 20928
+ 1 20903
= 20904 20930
= 20902 1
* 11413 51
* 11413 127
+ 20933 20934
* 11316 51
* 11316 142
+ 20936 20937
= 20938 1
+ 11413 20934
+ 11316 20937
= 20941 20763
= 20937 1
* 1706 127
* 1 20944
* 4399 142
* 5 20946
= 20947 59
spec 11480 127 11481
refl 20945
law 20950
subst 20948 20944 20716 20949 20951
* 11316 1
* 5 11478
= 20953 20954
spec 85 1706 9808
spec 20955 127 20956
subst 20943 20945 20717 20952 20957
refl 20940
law 20959
subst 20942 20934 20717 20958 20960
+ 1 20937
= 20938 20962
spec 53 11413 2560
refl 20935
law 20965
subst 20963 20933 11413 20964 20966
subst 20939 20940 20891 20961 20967
* 11316 319
+ 20936 20953
= 20969 20970
* 20823 8
* 20823 5
* 20823 1
+ 20973 20974
= 20972 20975
all 20976
spec 74 11413 2560
spec 20977 51 20978
spec 20971 127 20979
subst 20932 20935 20891 20968 20980
refl 20901
law 20982
subst 20931 20899 20891 20981 20983
subst 20905 20906 20892 20929 20984
* 20868 1
+ 20953 341
= 20986 20987
* 20824 1
+ 20974 59
= 20989 20990
all 20991
spec 80 11413 2560
spec 20992 17 20993
spec 20988 8402 20994
subst 20890 20901 20892 20985 20995
subst 20890 20892 20731 20898 20996
refl 20887
law 20998
subst 20889 20881 20731 20997 20999
+ 1 20884
= 20885 21001
= 20883 1
* 64 51
* 64 127
+ 21004 21005
* 3790 51
* 3790 142
+ 21007 21008
= 21009 1
+ 64 21005
+ 3790 21008
= 21012 20749
* 3790 1
* 5 70
= 21014 21015
spec 85 5 9808
spec 21016 127 21017
refl 21011
law 21019
subst 21013 21005 20715 21018 21020
+ 1 21008
= 21009 21022
spec 53 64 2560
refl 21006
law 21025
subst 21023 21004 64 21024 21026
subst 21010 21011 20872 21021 21027
* 3790 319
+ 21007 21014
= 21029 21030
* 1706 8
* 1706 5
+ 21033 11450
= 21032 21034
all 21035
spec 74 64 2560
spec 21036 51 21037
spec 21031 127 21038
subst 21003 21006 20872 21028 21039
refl 20882
law 21041
subst 21002 20880 20872 21040 21042
subst 20886 20887 20873 21000 21043
* 20869 1
+ 21014 20986
= 21045 21046
* 20780 1
+ 11450 59
= 21048 21049
all 21050
spec 80 64 2560
spec 21051 20865 21052
spec 21047 8402 21053
subst 20871 20882 20873 21044 21054
subst 20871 20873 20733 20879 21055
* 20866 386
* 20869 648
= 21058 21045
refl 21057
law 21060
subst 21059 386 8402 10290 21061
* 1 648
= 20726 21063
= 20725 1
+ 64 11413
+ 21066 17
+ 3790 11316
+ 21068 1
+ 3790 20763
= 21069 21070
spec 20858 11413 20859
spec 21071 17 21072
= 20725 8440
= 20724 1
* 1 20773
* 5 25
+ 3790 59
= 21077 21078
spec 73 5 6441
spec 21079 1706 21080
= 20724 59
= 1561 1
= 1561 42
refl 532
law 21085
subst 21084 436 1706 4885 21086
subst 21083 20780 20773 20789 21087
refl 535
law 21089
subst 21082 532 20773 21088 21090
subst 21075 21076 21066 21081 21091
refl 536
law 21093
subst 21074 535 21066 21092 21094
subst 21065 21067 20866 21073 21095
refl 537
law 21097
subst 21064 536 20866 21096 21098
subst 20864 21057 20867 21062 21099
subst 20864 20867 20733 21056 21100
refl 538
law 21102
subst 20863 537 20733 21101 21103
subst 20729 20734 20723 20862 21104
subst 20728 538 20723 21105 21103
+ 20717 20773
+ 11413 21107
+ 20715 21108
+ 64 21109
+ 17 21110
+ 17 4399
+ 20737 21112
+ 11316 21113
+ 20735 21114
+ 3790 21115
+ 127 21116
= 21117 1
+ 17 21109
+ 64 21119
+ 127 21115
+ 3790 21121
= 21122 20749
= 21121 1
+ 17 21108
+ 20715 21125
+ 127 21114
+ 20735 21127
= 21128 20756
= 21127 1
+ 17 21107
+ 11413 21131
+ 127 21113
+ 11316 21133
= 21134 20763
= 21133 1
+ 20717 20774
+ 127 21112
+ 20737 21138
= 21139 20770
refl 21137
law 21141
subst 21140 20774 20719 20779 21142
+ 127 20770
+ 20737 128
= 21144 21145
spec 15525 20717 15526
spec 21146 20773 21147
subst 21136 21137 20720 21143 21148
refl 21132
law 21150
subst 21135 21131 20720 21149 21151
+ 127 20763
+ 11316 128
= 21153 21154
spec 15525 11413 15526
spec 21155 21107 21156
subst 21130 21132 20721 21152 21157
refl 21126
law 21159
subst 21129 21125 20721 21158 21160
+ 127 20756
+ 20735 128
= 21162 21163
spec 15525 20715 15526
spec 21164 21108 21165
subst 21124 21126 20722 21161 21166
refl 21120
law 21168
subst 21123 21119 20722 21167 21169
+ 127 20749
+ 3790 128
= 21171 21172
spec 15525 64 15526
spec 21173 21109 21174
subst 21118 21120 20723 21170 21175
= 20713 128
= 20712 1
+ 1 1045
+ 51 21179
* 21180 20773
+ 5 8471
+ 51 21182
* 21183 21112
= 21184 1
+ 20715 20891
+ 64 21186
+ 20773 21187
+ 20735 20893
+ 3790 21189
+ 21112 21190
= 21191 1
+ 20717 1706
+ 11413 21193
+ 20715 21194
+ 64 21195
+ 5 21196
+ 20737 4399
+ 11316 21198
+ 20735 21199
+ 3790 21200
+ 17 21201
= 21202 1
+ 5 21195
+ 64 21204
+ 17 21200
+ 3790 21206
= 21207 20749
= 21206 1
+ 5 21194
+ 20715 21210
+ 17 21199
+ 20735 21212
= 21213 20756
= 21212 1
+ 5 21193
+ 11413 21216
+ 17 21198
+ 11316 21218
= 21219 20763
+ 17 20770
+ 20737 25
= 21221 21222
spec 20360 20717 20361
spec 21223 1706 21224
refl 21217
law 21226
subst 21220 21216 21107 21225 21227
+ 17 20763
+ 11316 25
= 21229 21230
spec 20360 11413 20361
spec 21231 21193 21232
subst 21215 21217 21108 21228 21233
refl 21211
law 21235
subst 21214 21210 21108 21234 21236
+ 17 20756
+ 20735 25
= 21238 21239
spec 20360 20715 20361
spec 21240 21194 21241
subst 21209 21211 21109 21237 21242
refl 21205
law 21244
subst 21208 21204 21109 21243 21245
+ 17 20749
+ 3790 25
= 21247 21248
spec 20360 64 20361
spec 21249 21195 21250
subst 21203 21205 21110 21246 21251
+ 1706 21187
+ 5 21253
+ 4399 21190
+ 17 21255
= 21256 25
= 21255 1
+ 1706 21186
+ 64 21259
+ 4399 21189
+ 3790 21261
= 21262 20749
= 21261 1
+ 1706 20891
+ 20715 21265
+ 4399 20893
+ 20735 21267
= 21268 20756
= 21267 1
+ 1706 20717
+ 11413 21271
+ 4399 20737
+ 11316 21273
= 21274 20763
spec 20787 20717 20788
refl 21272
law 21277
subst 21275 21271 21193 21276 21278
+ 4399 20763
+ 11316 20785
= 21280 21281
+ 11093 8
+ 11093 1
+ 5 21284
= 21283 21285
all 21286
spec 34 1706 2560
spec 21287 11413 21288
spec 21282 20717 21289
subst 21270 21272 21194 21279 21290
refl 21266
law 21292
subst 21269 21265 21194 21291 21293
+ 4399 20756
+ 20735 20785
= 21295 21296
spec 21287 20715 21288
spec 21297 20891 21298
subst 21264 21266 21195 21294 21299
refl 21260
law 21301
subst 21263 21259 21195 21300 21302
+ 4399 20749
+ 3790 20785
= 21304 21305
spec 21287 64 21288
spec 21306 21186 21307
subst 21258 21260 21196 21303 21308
refl 21254
law 21310
subst 21257 21253 21196 21309 21311
+ 21112 1
+ 17 20785
= 21313 21314
spec 20040 1706 20041
spec 21315 21187 21316
subst 21192 21254 21197 21312 21317
subst 21192 21197 21110 21252 21318
* 51 20773
* 21179 20773
+ 21320 21321
* 51 21112
* 21182 21112
+ 21323 21324
= 21325 1
+ 20773 21321
+ 21112 21324
= 21328 21313
= 21324 1
+ 20715 20717
+ 21066 21331
+ 20735 20737
+ 21068 21333
= 21334 1
+ 11413 21331
+ 64 21336
+ 11316 21333
+ 3790 21338
= 21339 20749
+ 11316 20756
+ 20735 20763
= 21341 21342
+ 20823 1
+ 5 21344
= 20826 21345
all 21346
spec 34 11413 2560
spec 21347 20715 21348
spec 21343 20717 21349
refl 21337
law 21351
subst 21340 21336 21186 21350 21352
spec 21071 21331 21072
subst 21335 21337 21187 21353 21354
* 1045 20773
+ 21076 21356
* 5 21112
* 8471 21112
+ 21358 21359
= 21360 1
+ 21066 21356
+ 21068 21359
= 21363 21069
= 21359 1
* 1045 5
* 1045 1706
+ 21366 21367
* 8471 17
* 8471 4399
+ 21369 21370
= 21371 1
+ 20715 21367
+ 20735 21370
= 21374 20756
= 21370 1
* 127 1706
* 1 21377
* 142 4399
* 5 21379
= 21380 59
= 21379 1
* 436 127
* 1560 142
= 21384 4403
refl 21383
law 21386
subst 21385 436 1706 4885 21387
= 1 21384
* 142 341
= 11400 21390
spec 11346 17 11347
spec 21391 127 21392
subst 21389 21383 21377 21393 21387
subst 21382 21383 20944 21388 21394
subst 21382 20944 20716 20949 21395
refl 21378
law 21397
subst 21381 21377 20716 21396 21398
spec 11428 1706 11429
subst 21376 21378 20717 21399 21400
refl 21373
law 21402
subst 21375 21367 20717 21401 21403
+ 1 21370
= 21371 21405
= 21369 1
* 1 163
* 5 161
= 21409 59
refl 21408
law 21411
subst 21410 163 1825 4406 21412
spec 11428 5 11429
subst 21407 21408 20715 21413 21414
refl 21368
law 21416
subst 21406 21366 20715 21415 21417
subst 21372 21373 21331 21404 21418
* 8471 25
+ 21369 11426
= 21420 21421
* 1696 8
* 1696 5
* 1696 1
+ 21424 21425
= 21423 21426
all 21427
spec 74 1045 2560
spec 21428 5 21429
spec 21422 1706 21430
subst 21365 21368 21331 21419 21431
refl 21362
law 21433
subst 21364 21356 21331 21432 21434
+ 1 21359
= 21360 21436
refl 21357
law 21438
subst 21437 21076 21066 21081 21439
subst 21361 21362 21332 21435 21440
* 21182 1
+ 59 11426
= 21442 21443
spec 79 1045 20203
spec 21444 20773 21445
subst 21330 21357 21332 21441 21446
subst 21330 21332 21187 21355 21447
refl 21327
law 21449
subst 21329 21321 21187 21448 21450
+ 1 21324
= 21325 21452
= 21323 1
* 51 1706
+ 248 21455
* 51 4399
+ 6071 21457
= 21458 1
+ 5 21455
+ 17 21457
= 21461 25
spec 56 1706 2560
refl 21460
law 21464
subst 21462 21455 1706 21463 21465
+ 1 21457
= 21458 21467
refl 21456
law 21469
subst 21468 248 5 8172 21470
subst 21459 21460 20773 21466 21471
* 51 25
+ 6071 55
= 21473 21474
spec 4089 5 4090
spec 21475 1706 21476
subst 21454 21456 20773 21472 21477
refl 21322
law 21479
subst 21453 21320 20773 21478 21480
subst 21326 21327 21188 21451 21481
* 21183 1
+ 55 21442
= 21483 21484
spec 4109 21179 4110
spec 21485 20773 21486
subst 21185 21322 21188 21482 21487
subst 21185 21188 21110 21319 21488
* 21180 532
* 21183 1561
= 21491 21483
refl 21490
law 21493
subst 21492 532 20773 21088 21494
* 1 1561
= 20712 21496
= 753 1
+ 21179 51
+ 21182 51
= 21500 1
+ 51 1045
+ 1 21502
+ 5 319
= 21504 3998
spec 34 1 2560
spec 33 51 21506
spec 21505 1045 21507
+ 1045 51
+ 1 21509
+ 8471 51
+ 5 21511
= 21512 8
+ 1 8471
= 8472 21514
spec 15 1045 2560
spec 21515 51 21516
refl 21510
law 21518
subst 21513 21509 21502 21517 21519
+ 21182 1
+ 5 8472
= 21521 21522
spec 22 1045 20082
spec 21523 51 21524
subst 21501 21510 21503 21520 21525
subst 21501 21503 21180 21508 21526
s 21179
= 1 21500
+ 21179 0
s 21530
+ 21182 0
s 21532
= 21533 208
add0 21179
law 21535
refl 21531
law 21537
subst 21534 21530 21179 21536 21538
addS 21179 0
law 21540
subst 21501 21531 21528 21539 21541
refl 21499
law 21543
subst 21529 21499 21528 21542 21544
= 753 208
= 655 1
* 8402 1
* 10246 5
= 21549 1
+ 55 341
+ 248 1464
= 21552 1
+ 1 341
+ 5 1464
= 21555 8
refl 21554
law 21557
subst 21556 341 1045 11434 21558
+ 1 1464
= 21552 21560
refl 21551
law 21562
subst 21561 55 1 6115 21563
subst 21553 21554 21179 21559 21564
spec 10266 1 10267
subst 21550 21551 21179 21565 21566
= 655 64
refl 391
law 21569
subst 21568 386 8402 10290 21570
subst 21547 21548 21179 21567 21571
refl 531
law 21573
subst 21546 391 21179 21572 21574
subst 21498 21528 21499 21545 21575
subst 21498 21499 21180 21527 21576
refl 533
law 21578
subst 21497 531 21180 21577 21579
subst 21178 21490 21181 21495 21580
subst 21178 21181 21110 21489 21581
refl 534
law 21583
subst 21177 533 21110 21582 21584
subst 20714 21111 20723 21176 21585
subst 20714 20723 538 21106 21586
gen 21587
gen 21588
gen 21589
gen 21590
mp 543 20711 21591
intro 21592
imp 510 19545
all 21594
imp 21595 89
all 21596
imp 21597 89
imp 219 21598
all 21599
spec 21599 1 2560
mp 107 21601 6174
intro 21602
imp 390 19545
all 21604
imp 21605 89
all 21606
imp 21607 89
imp 466 21608
imp 21599 21609
all 21610
imp 5004 521
all 21612
imp 21613 89
all 21614
imp 21615 89
imp 112 21616
ind 21599
s 12379
* 21619 1
* 268 0
s 21621
= 21620 21622
imp 21623 89
all 21624
imp 21625 89
imp 5004 21626
all 21627
spec 21614 0 2560
mp 21628 21629 5032
intro 21630
intro 21631
mp 21617 21618 21632
spec 18787 5 18788
mp 117 21634 18790
mp 466 21635 2560
mp 219 2560 21636
* 18291 17
s 21638
= 19555 21639
imp 21640 89
all 21641
imp 21642 89
imp 11666 21643
all 21644
imp 21645 89
all 21646
imp 21647 89
* 471 5
= 21649 19715
imp 21650 89
all 21651
imp 21652 89
imp 21653 89
all 21654
* 601 5
= 21656 19726
imp 21657 89
all 21658
imp 21659 89
imp 21660 89
all 21661
imp 21662 89
imp 1528 21663
imp 5780 21664
imp 18289 21665
imp 4657 21666
imp 6801 3139
imp 332 21668
all 21669
* 772 5
s 19751
= 21671 21672
imp 21673 89
all 21674
imp 21675 89
imp 21676 89
all 21677
imp 21678 89
imp 466 21679
imp 11653 21680
imp 21670 21681
imp 11736 21682
all 21683
imp 451 3287
imp 332 21685
all 21686
* 805 5
* 17612 1
s 21689
= 21688 21690
imp 21691 89
all 21692
imp 21693 89
imp 21694 89
all 21695
imp 21696 89
imp 466 21697
imp 462 21698
imp 21687 21699
imp 11773 21700
all 21701
all 21702
spec 487 127 2560
spec 21703 17 21704
spec 21684 17 21705
spec 21667 5 21706
mp 447 21707 2560
mp 458 21708 2560
mp 5776 21709 5816
mp 827 21710 2560
* 19856 17
s 21712
= 19884 21713
imp 21714 89
all 21715
imp 21716 89
imp 14465 21717
all 21718
imp 21719 89
all 21720
imp 21721 89
= 7 876
imp 21723 89
all 21724
imp 21725 89
* 18544 1
* 18575 17
s 21728
= 21727 21729
imp 21730 89
all 21731
imp 21732 89
imp 21726 21733
all 21734
imp 21735 89
all 21736
imp 21737 89
* 142 21713
+ 21739 17
* 19856 21740
s 21741
= 19884 21742
imp 21743 89
all 21744
imp 21745 89
imp 14465 21746
all 21747
* 17 19715
+ 21749 1
spec 21736 21750 2560
* 805 1
= 21752 5
imp 21753 89
all 21754
imp 21755 89
s 19960
* 19604 21757
* 127 21757
+ 21759 5
* 18291 21760
s 21761
= 1 21742
* 19856 1
s 21764
* 142 21765
+ 21766 1
* 19856 21767
s 21768
* 19858 21765
= 21769 21770
* 18575 1
s 21772
* 5 21773
+ 21774 1
* 18575 21775
s 21776
* 18575 5
s 21778
* 21779 21773
= 21777 21780
all 21781
spec 498 18291 2560
spec 21782 127 21783
spec 21771 5 21784
refl 21762
law 21786
subst 21763 21762 21758 21785 21787
imp 2164 89
* 19858 21713
= 19884 21790
imp 21791 89
all 21792
imp 21793 89
* 18575 282
s 21795
= 21752 21796
imp 21797 89
all 21798
imp 21799 89
* 21796 5
= 21752 21801
imp 21802 89
all 21803
imp 21804 89
imp 21800 21805
= 19808 17
imp 21807 89
all 21808
imp 21809 89
= 19808 69
imp 21811 89
all 21812
imp 21813 89
imp 21810 21814
all 21815
* 208 599
s 21817
spec 352 21818 2560
spec 21816 19604 21819
spec 21806 21757 21820
= 21727 21796
imp 21822 89
all 21823
imp 21824 89
imp 4661 21825
spec 21826 1 2560
spec 224 142 6640
spec 354 142 11667
mp 14465 21829 2560
mp 2942 21828 21830
mp 21789 21831 2560
mp 1569 21827 21832
mp 19888 21821 21833
mp 21794 2560 21834
intro 21835
* 18575 127
s 21837
* 21796 21838
= 21727 21839
imp 21840 89
all 21841
imp 21842 89
subst 1275 1 142 2560 5072
* 876 777
s 21845
* 21846 1
= 21847 5
imp 21848 89
all 21849
imp 21850 89
* 21757 19604
= 1 21790
* 19858 1
* 1 19858
= 21854 21855
spec 66 19604 2560
spec 21856 21757 21857
refl 21758
law 21859
subst 21853 21758 21852 21858 21860
* 17582 1
= 21862 21713
imp 21863 89
all 21864
imp 21865 89
= 21847 21838
imp 21867 89
all 21868
imp 21869 89
* 21838 5
= 21847 21871
imp 21872 89
all 21873
imp 21874 89
imp 21870 21875
* 1789 810
s 21877
* 21878 1
= 21879 17
imp 21880 89
all 21881
imp 21882 89
= 21879 69
imp 21884 89
all 21885
imp 21886 89
imp 21883 21887
all 21888
spec 352 17553 2560
spec 21889 21757 21890
spec 21876 19604 21891
* 17553 17
= 21893 21757
spec 21864 17 2560
mp 21894 21895 2560
intro 21896
mp 21866 21892 21897
subst 21851 21852 21758 21861 21898
subst 21843 142 1 21844 21899
mp 21794 2560 21900
intro 21901
mp 21789 21836 21902
intro 21903
dne 21904
subst 21756 21758 21762 21788 21905
intro 21906
gen 21907
mp 21748 21751 21908
intro 21909
mp 21738 2560 21910
intro 21911
gen 21912
mp 21652 2560 21913
intro 21914
dne 21915
mp 21722 2560 21916
intro 21917
gen 21918
mp 21655 21711 21919
intro 21920
dne 21921
mp 21648 2560 21922
intro 21923
gen 21924
mp 21597 21637 21925
intro 21926
dne 21927
intro 21928
intro 21929
gen 21930
mp 21611 21633 21931
mp 21600 21603 21932
intro 21933
intro 21934
gen 21935
gen 21936
mp 530 21593 21937
intro 21938
* 17 10066
+ 21940 5
* 127 21941
s 21942
= 21943 1
* 5 2442
* 1 21945
+ 2052 3790
+ 21946 21947
+ 51 21948
s 436
* 21950 10066
= 1 21951
= 21951 1
+ 51 3790
+ 51 2052
* 21954 21955
+ 51 1706
* 21957 10100
= 21958 1
+ 21946 3790
+ 21955 21960
* 5 20716
+ 21962 1706
+ 10100 21963
= 21964 1
+ 2052 21960
+ 51 21966
+ 1825 21963
+ 51 21968
= 21969 319
+ 21962 1
+ 1825 21971
+ 1825 1
+ 21962 21973
= 21972 21974
+ 1701 8
+ 5 10104
= 21976 21977
all 21978
spec 34 2052 2560
spec 21979 21946 21980
spec 21975 3790 21981
refl 21967
law 21983
subst 21970 21966 21948 21982 21984
+ 10100 1
+ 51 21973
= 21986 21987
spec 4000 2052 4001
spec 21988 21960 21989
subst 21965 21967 21949 21985 21990
* 51 21955
* 3790 21955
+ 21992 21993
* 51 10100
* 1706 10100
+ 21995 21996
= 21997 1
+ 21955 21993
+ 10100 21996
= 22000 21986
= 21996 1
+ 3790 21946
+ 1706 1
+ 1 1706
= 22004 22005
spec 15 3790 2560
spec 22006 21946 22007
* 3790 2052
+ 21007 22009
* 1706 51
* 1706 1825
+ 22011 22012
= 22013 1
+ 3790 22009
+ 1706 22012
= 22016 22004
= 22012 1
* 1 2442
* 5 22019
* 5 5600
* 17 22021
= 22022 1
* 64 2442
spec 21016 2442 21017
* 59 2442
* 69 5600
* 1 5600
= 22027 22028
refl 22026
law 22030
subst 22029 59 64 3941 22031
= 1 22027
spec 11331 1 11332
spec 84 2442 22034
subst 22033 22026 22020 22035 22031
subst 22023 22026 22024 22032 22036
subst 22023 22024 21946 22025 22037
* 17 2052
* 5 22039
* 127 1825
* 17 22041
= 22042 70
= 22041 1
* 2052 17
spec 11457 17 11458
* 70 17
* 163 127
= 22048 1045
refl 22047
law 22050
subst 22049 70 2052 7236 22051
= 1 22048
spec 11330 17 11468
subst 22053 22047 22039 22054 22051
subst 22044 22047 22045 22052 22055
subst 22044 22045 22019 22046 22056
refl 22040
law 22058
subst 22043 22039 22019 22057 22059
spec 13248 2052 13249
subst 22018 22040 22020 22060 22061
subst 22018 22020 21946 22038 22062
refl 22015
law 22064
subst 22017 22009 21946 22063 22065
+ 1 22012
= 22013 22067
spec 53 3790 2560
refl 22010
law 22070
subst 22068 21007 3790 22069 22071
subst 22014 22015 22003 22066 22072
* 1706 319
+ 22011 11450
= 22074 22075
* 4399 8
+ 11318 11478
= 22077 22078
all 22079
spec 74 3790 2560
spec 22080 51 22081
spec 22076 2052 22082
subst 22002 22010 22003 22073 22083
subst 22002 22003 21960 22008 22084
refl 21999
law 22086
subst 22001 21993 21960 22085 22087
+ 1 21996
= 21997 22089
= 21995 1
* 51 2052
+ 2356 22092
* 51 1825
+ 2356 22094
= 22095 1
+ 51 22092
+ 51 22094
= 22098 319
spec 56 2052 2560
refl 22097
law 22101
subst 22099 22092 2052 22100 22102
+ 1 22094
= 22095 22104
refl 22093
law 22106
subst 22105 2356 51 4073 22107
subst 22096 22097 21955 22103 22108
spec 4085 2052 4091
subst 22091 22093 21955 22109 22110
refl 21994
law 22112
subst 22090 21992 21955 22111 22113
subst 21998 21999 21961 22088 22114
* 21957 1
+ 55 11450
= 22116 22117
spec 4109 3790 4110
spec 22118 21955 22119
subst 21959 21994 21961 22115 22120
subst 21959 21961 21949 21991 22121
* 21954 489
* 21957 10066
= 22124 22116
= 10066 1
+ 2052 51
+ 1 1825
= 21973 22128
spec 15 2052 2560
spec 22129 51 22130
s 2052
= 1 10103
= 10103 1
s 7240
= 10120 208
refl 22135
law 22137
subst 22136 7240 2052 7242 22138
addS 2052 0
law 22140
subst 22134 22135 22132 22139 22141
refl 22127
law 22143
subst 22133 22127 22132 22142 22144
= 10066 208
refl 489
law 22147
subst 22146 70 2052 7236 22148
subst 22126 22132 22127 22145 22149
subst 22126 22127 21955 22131 22150
refl 22123
law 22152
subst 22125 489 21955 22151 22153
* 1 10066
= 21951 22155
= 21950 1
+ 3790 51
spec 22006 51 22007
s 3790
+ 1706 51
= 1 22161
= 22161 1
+ 3790 0
s 22164
+ 1706 0
s 22166
= 22167 208
add0 3790
law 22169
refl 22165
law 22171
subst 22168 22164 3790 22170 22172
addS 3790 0
law 22174
subst 22163 22165 22160 22173 22175
refl 22158
law 22177
subst 22162 22158 22160 22176 22178
= 21950 208
refl 494
law 22181
subst 22180 69 3790 10845 22182
subst 22157 22160 22158 22179 22183
subst 22157 22158 21954 22159 22184
refl 495
law 22186
subst 22156 494 21954 22185 22187
subst 21953 22123 21956 22154 22188
subst 21953 21956 21949 22122 22189
subst 21952 495 21949 22190 22187
+ 21948 51
+ 1825 1706
+ 21962 22193
+ 22194 51
= 22195 1
+ 51 21947
+ 21946 22197
+ 21962 319
+ 51 21971
= 22199 22200
* 17 20736
+ 22202 8
+ 22202 1
+ 5 22204
= 22203 22205
all 22206
spec 34 21946 2560
spec 22207 51 22208
spec 22201 21947 22209
+ 21947 51
+ 21946 22211
+ 22193 51
+ 21962 22213
= 22214 21971
= 22213 1
+ 2052 21954
+ 1825 319
= 22218 21987
spec 21979 51 21980
spec 22219 3790 22220
+ 2052 22158
+ 1825 22161
= 22223 21973
refl 22222
law 22225
subst 22224 22158 21954 22159 22226
+ 22193 1
+ 1825 22004
= 22228 22229
+ 1701 5
+ 22231 1
= 22232 21976
all 22233
spec 23 2052 2560
spec 22234 3790 22235
spec 22230 51 22236
subst 22216 22222 22217 22227 22237
subst 22216 22217 22197 22221 22238
refl 22212
law 22240
subst 22215 22211 22197 22239 22241
+ 22194 1
+ 21962 22228
= 22243 22244
+ 22202 5
+ 22246 1
= 22247 22203
all 22248
spec 23 21946 2560
spec 22249 21947 22250
spec 22245 51 22251
subst 22196 22212 22198 22242 22252
subst 22196 22198 21949 22210 22253
s 21948
= 1 22195
+ 21948 0
s 22257
+ 22194 0
s 22259
= 22260 208
add0 21948
law 22262
refl 22258
law 22264
subst 22261 22257 21948 22263 22265
addS 21948 0
law 22267
subst 22196 22258 22255 22266 22268
refl 22192
law 22270
subst 22256 22192 22255 22269 22271
= 21943 208
= 21942 1
* 1 3790
+ 22275 5
+ 1 22276
* 17 22277
* 5 1706
+ 22279 17
+ 5 22280
* 127 22281
= 22282 1
* 17 22276
+ 70 22284
* 127 22280
+ 163 22286
= 22287 1
+ 2052 22284
+ 1825 22286
= 22290 21973
= 22286 1
* 17 22275
+ 22293 69
* 127 22279
+ 22295 436
= 22296 1
+ 21946 69
+ 21962 436
= 22299 21971
refl 22298
law 22301
subst 22300 69 3790 10845 22302
+ 1 436
= 22296 22304
= 22295 1
* 17 3790
* 1 22307
* 5 21377
= 22309 59
= 21377 1
* 3790 17
spec 13248 17 13249
* 69 17
= 21383 1045
refl 22314
law 22316
subst 22315 69 3790 10845 22317
= 1 21383
spec 13258 17 13259
subst 22319 22314 22307 22320 22317
subst 22311 22314 22312 22318 22321
subst 22311 22312 21945 22313 22322
refl 22308
law 22324
subst 22310 22307 21945 22323 22325
* 2052 3790
spec 11457 3790 11458
* 70 3790
* 163 1706
= 22330 11413
refl 22329
law 22332
subst 22331 70 2052 7236 22333
= 1 22330
spec 11330 3790 11468
subst 22335 22329 22293 22336 22333
subst 22306 22329 22327 22334 22337
subst 22306 22327 22308 22328 22338
subst 22306 22308 21946 22326 22339
refl 22294
law 22341
subst 22305 22293 21946 22340 22342
subst 22297 22298 21960 22303 22343
+ 22279 1
* 127 22345
+ 22295 341
= 22346 22347
spec 20922 22275 20923
spec 22348 5 22349
subst 22292 22294 21960 22344 22350
refl 22289
law 22352
subst 22291 22284 21960 22351 22353
+ 1 22286
= 22287 22355
refl 22285
law 22357
subst 22356 70 2052 7236 22358
subst 22288 22289 21966 22354 22359
spec 20922 1 20923
spec 20146 22276 22361
subst 22283 22285 21966 22360 22362
subst 22283 21966 21948 21982 22363
= 21942 341
= 21941 1
+ 22276 1
+ 22280 5
= 22368 1
+ 22275 13
+ 22279 8
+ 5 22345
= 22371 22372
* 17 4399
+ 22374 8
+ 22374 1
+ 5 22376
= 22375 22377
all 22378
spec 34 22275 2560
spec 22379 1 22380
spec 22373 5 22381
+ 22275 8
+ 22279 18
= 22384 22345
refl 22383
law 22386
subst 22385 8 13 13946 22387
+ 22280 1
+ 22279 25
= 22389 22390
+ 22374 5
+ 22392 1
= 22393 22375
all 22394
spec 23 22275 2560
spec 22395 5 22396
spec 22391 1 22397
subst 22369 22383 22370 22388 22398
subst 22369 22370 22277 22382 22399
= 21941 13
= 21940 1
* 5 21955
* 17 10100
= 22404 1
+ 5 22275
spec 8992 22275 8993
* 5 2052
+ 6430 22408
* 17 1825
+ 7016 22410
= 22411 1
+ 5 22408
+ 17 22410
= 22414 25
= 22410 1
* 64 17
spec 21016 17 21017
* 59 17
* 69 127
= 22420 1045
refl 22419
law 22422
subst 22421 59 64 3941 22423
= 1 22420
spec 84 17 22034
subst 22425 22419 22408 22426 22423
subst 22416 22419 22417 22424 22427
subst 22416 22417 22275 22418 22428
refl 22413
law 22430
subst 22415 22408 22275 22429 22431
+ 1 22410
= 22411 22433
refl 22409
law 22435
subst 22434 6430 5 5586 22436
subst 22412 22413 22406 22432 22437
spec 20162 2052 20163
subst 22405 22409 22406 22438 22439
subst 22405 22406 22276 22407 22440
= 21940 70
refl 490
law 22443
subst 22442 489 21955 22151 22444
subst 22402 22403 22276 22441 22445
refl 491
law 22447
subst 22401 490 22276 22446 22448
subst 22366 22367 22277 22400 22449
refl 492
law 22451
subst 22365 491 22277 22450 22452
subst 22274 22278 21948 22364 22453
refl 493
law 22455
subst 22273 492 21948 22454 22456
subst 21944 22255 22192 22272 22457
subst 21944 22192 21949 22254 22458
subst 21944 21949 495 22191 22459
gen 22460
gen 22461
gen 22462
mp 499 21939 22463
intro 22464
* 16935 5
* 17553 1
s 22467
= 22466 22468
imp 22469 89
all 22470
imp 22471 89
imp 22472 89
all 22473
imp 22474 89
= 58 282
imp 22476 89
all 22477
spec 18288 208 2560
spec 323 1 2560
mp 323 22479 22480
spec 11674 127 11675
+ 208 5
= 22483 17
spec 508 5 2560
+ 6 17
= 22486 1
+ 51 13
+ 183 5
= 1 22489
= 22489 1
+ 8400 5
= 22492 1
+ 51 18
= 22494 319
refl 3998
law 22496
subst 22495 8 13 13946 22497
+ 8400 1
+ 51 25
= 22499 22500
spec 4000 5 4001
spec 22501 1 22502
subst 22493 3998 22488 22498 22503
= 22489 13
refl 7
law 22506
subst 22505 6 3996 9009 22507
subst 22491 3997 22488 22504 22508
subst 22490 7 22488 22509 22507
+ 319 5
spec 3999 5 6417
= 22486 42
refl 22483
law 22514
subst 22513 208 319 6122 22515
subst 22487 22511 22488 22512 22516
subst 22487 22488 7 22510 22517
subst 22487 7 17 2560 22518
mp 22484 22485 22519
intro 22520
mp 510 22482 22521
mp 5671 22522 2560
mp 1528 22481 22523
* 18426 5
s 21862
= 22525 22526
imp 22527 89
all 22528
imp 22529 89
imp 22530 89
all 22531
imp 22532 89
* 16935 1
* 16934 16934
* 16934 22535
s 22536
= 22534 22537
imp 22538 89
all 22539
= 319 16934
imp 22541 89
all 22542
imp 22543 89
spec 434 467 2560
= 319 655
imp 22546 89
all 22547
imp 22548 89
imp 332 22549
imp 12334 22550
spec 339 183 2560
spec 22551 282 22552
mp 12330 22553 19694
mp 11736 22554 2560
mp 22544 22545 22555
* 650 777
s 22557
* 22558 5
s 21847
= 22559 22560
imp 22561 89
all 22562
imp 22563 89
imp 22564 89
all 22565
imp 22566 89
* 648 18425
* 5953 22568
+ 22569 5
* 18426 22570
= 22571 22526
imp 22572 89
all 22573
imp 22574 89
* 386 16934
* 1950 22576
+ 22577 1
spec 22565 22578 2560
* 16935 22578
* 17553 22577
s 22581
= 22580 22582
spec 22573 22577 2560
= 22571 1
* 16935 22577
+ 22586 22534
* 18426 22569
+ 22588 22525
= 22589 1
+ 22586 22537
* 18425 18425
* 18425 22592
s 22593
+ 22588 22594
= 22595 1
* 600 22577
s 22597
+ 22586 22598
* 17491 22569
s 22600
+ 22588 22601
= 22602 1
+ 16935 600
* 22604 22577
s 22605
+ 18426 17491
* 22607 22569
s 22608
* 1 22569
s 22610
= 22609 22611
= 1 17582
= 17582 1
+ 386 183
* 22615 599
s 22616
+ 648 386
* 22618 606
s 22619
= 22620 1
+ 16934 600
s 22622
= 1 22607
+ 18426 1
+ 18425 1
s 22626
= 22625 22627
spec 11 16934 2560
spec 22628 600 22629
refl 22604
law 22631
subst 22624 22604 22623 22630 22632
= 22620 208
* 22618 1
+ 658 391
= 22635 22636
+ 650 5
* 22638 1
+ 19006 59
= 22639 22640
all 22641
spec 80 386 2560
spec 22642 183 22643
spec 22637 599 22644
refl 22617
law 22646
subst 22634 22616 22622 22645 22647
subst 22621 22623 22604 22633 22648
s 9798
= 17582 22650
+ 386 17
s 22652
= 1 22618
addS 386 17
law 22655
refl 22615
law 22657
subst 22654 22615 22653 22656 22658
= 650 208
+ 648 127
= 1 22661
refl 22652
law 22663
subst 22662 22652 142 2560 22664
refl 648
law 22666
subst 22660 142 22652 22665 22667
subst 20290 22653 22615 22659 22668
refl 17553
law 22670
subst 22651 648 22615 22669 22671
subst 22614 22617 22604 22649 22672
subst 22613 17553 22604 22673 22671
refl 22606
law 22675
subst 22612 22604 17553 22674 22676
+ 22586 22597
s 22678
+ 22588 22600
s 22680
= 22681 208
= 1 22608
* 22607 1
* 18426 1
* 17491 1
+ 22685 22686
= 22684 22687
+ 22558 5
* 22689 1
* 22558 1
+ 22691 59
= 22690 22692
all 22693
spec 80 16935 2560
spec 22694 600 22695
spec 22688 22577 22696
refl 22605
law 22698
subst 22683 22605 22678 22697 22699
refl 22679
law 22701
subst 22682 22678 22605 22700 22702
addS 22586 22597
law 22704
subst 22603 22679 22606 22703 22705
subst 22603 22606 22582 22677 22706
+ 22588 208
= 22595 22708
= 1 22600
= 22600 1
* 183 1950
* 599 22576
* 22712 22713
* 606 22568
* 1 22715
= 22716 22593
* 386 5953
= 1 22718
= 22718 1
* 386 12391
* 648 5944
= 22722 658
refl 22721
law 22724
subst 22723 12391 599 2560 22725
+ 22279 1825
+ 3790 22727
+ 5 22728
= 1 22722
= 22722 1
+ 5 3790
* 8402 22732
* 10246 20718
= 22734 1
+ 22732 22727
+ 20718 1
+ 17 22004
= 22737 22738
spec 20040 3790 20041
spec 22739 22727 22740
* 51 22732
* 127 22732
+ 22742 22743
* 51 20718
* 142 20718
+ 22745 22746
= 22747 1
+ 22732 22743
+ 20718 22746
= 22750 22737
= 22746 1
+ 1825 22279
spec 10106 22279 10107
* 127 3790
+ 163 22755
* 142 1706
+ 161 22757
= 22758 1
+ 1825 22755
+ 1701 22757
= 22761 10104
= 22757 1
* 5 436
* 17 1560
= 22765 70
refl 22764
law 22767
subst 22766 436 1706 4885 22768
* 1825 17
spec 11327 17 11333
* 163 17
* 161 127
= 22773 1045
refl 22772
law 22775
subst 22774 163 1825 4406 22776
= 1 22773
spec 11342 17 11348
subst 22778 22772 22755 22779 22776
subst 22763 22772 22770 22777 22780
subst 22763 22770 22764 22771 22781
subst 22763 22764 22279 22769 22782
refl 22760
law 22784
subst 22762 22755 22279 22783 22785
+ 1 22757
= 22758 22787
refl 22756
law 22789
subst 22788 163 1825 4406 22790
subst 22759 22760 22753 22786 22791
* 142 25
+ 161 1466
= 22793 22794
spec 8431 5 8432
spec 22795 3790 22796
subst 22752 22756 22753 22792 22797
subst 22752 22753 22727 22754 22798
refl 22749
law 22800
subst 22751 22743 22727 22799 22801
+ 1 22746
= 22747 22803
= 22745 1
* 51 3790
+ 248 22806
+ 6071 21455
= 22808 1
+ 5 22806
+ 17 21455
= 22811 25
spec 56 3790 2560
refl 22810
law 22814
subst 22812 22806 3790 22813 22815
+ 1 21455
= 22808 22817
refl 22807
law 22819
subst 22818 248 5 8172 22820
subst 22809 22810 22732 22816 22821
spec 21475 3790 21476
subst 22805 22807 22732 22822 22823
refl 22744
law 22825
subst 22804 22742 22732 22824 22826
subst 22748 22749 22736 22802 22827
spec 10266 22732 10267
subst 22735 22744 22736 22828 22829
subst 22735 22736 22729 22741 22830
* 8402 12391
* 10246 5944
= 22833 10264
= 5944 1
* 8400 5
* 8402 17
= 22837 1
+ 248 69
+ 6071 436
= 22840 1
+ 5 69
+ 17 436
= 22843 25
refl 22842
law 22845
subst 22844 69 3790 10845 22846
= 22840 22304
refl 22839
law 22849
subst 22848 248 5 8172 22850
subst 22841 22842 22732 22847 22851
= 21548 21551
spec 4109 17 4110
spec 22853 5 22854
subst 22838 22839 22732 22852 22855
= 5944 2052
refl 12391
law 22858
subst 22857 183 8400 8463 22859
subst 22835 22836 22732 22856 22860
refl 22832
law 22862
subst 22834 12391 22732 22861 22863
* 1 5944
= 22722 22865
subst 22866 386 8402 10290 22725
subst 22731 22832 22733 22864 22867
subst 22731 22733 22729 22831 22868
subst 22730 22721 22729 22869 22725
* 8400 10242
+ 17 1701
* 8402 22872
= 22873 1
+ 3790 22279
+ 10242 22875
+ 1706 22374
+ 22872 22877
= 22878 1
+ 1825 22875
+ 5 22880
+ 1701 22877
+ 17 22882
= 22883 25
= 22882 1
+ 3790 22753
+ 1701 22374
+ 1706 22887
= 22888 22004
refl 22886
law 22890
subst 22889 22753 22727 22754 22891
+ 1701 22004
+ 1706 10104
= 22893 22894
+ 884 8
+ 884 1
+ 5 22897
= 22896 22898
all 22899
spec 34 1825 2560
spec 22900 3790 22901
spec 22895 22279 22902
subst 22885 22886 22728 22892 22903
refl 22881
law 22905
subst 22884 22880 22728 22904 22906
+ 22872 1
+ 17 10104
= 22908 22909
spec 20040 1825 20041
spec 22910 22875 22911
subst 22879 22881 22729 22907 22912
* 51 10242
* 17 10242
+ 22914 22915
* 51 22872
* 127 22872
+ 22917 22918
= 22919 1
+ 10242 22915
+ 22872 22918
= 22922 22908
= 22918 1
+ 69 22410
* 127 1701
+ 436 22926
= 22927 1
+ 3790 22410
+ 1706 22926
= 22930 22004
= 22926 1
* 3790 127
spec 13248 127 13249
* 436 142
= 22935 4403
refl 22420
law 22937
subst 22936 69 3790 10845 22938
= 1 22935
spec 13258 127 13259
subst 22940 22420 22410 22941 22938
subst 22932 22420 22933 22939 22942
subst 22932 22933 22279 22934 22943
refl 22929
law 22945
subst 22931 22410 22279 22944 22946
+ 1 22926
= 22927 22948
refl 22925
law 22950
subst 22949 69 3790 10845 22951
subst 22928 22929 22875 22947 22952
* 127 25
+ 436 341
= 22954 22955
spec 20922 5 20923
spec 22956 1825 22957
subst 22924 22925 22875 22953 22958
refl 22921
law 22960
subst 22923 22915 22875 22959 22961
+ 1 22918
= 22919 22963
= 22917 1
+ 248 22094
* 51 1701
+ 6071 22967
= 22968 1
+ 5 22094
+ 17 22967
= 22971 25
spec 56 1825 2560
refl 22970
law 22974
subst 22972 22094 1825 22973 22975
+ 1 22967
= 22968 22977
refl 22966
law 22979
subst 22978 248 5 8172 22980
subst 22969 22970 10242 22976 22981
spec 21475 1825 21476
subst 22965 22966 10242 22982 22983
refl 22916
law 22985
subst 22964 22914 10242 22984 22986
subst 22920 22921 22876 22962 22987
spec 22853 10242 22854
subst 22874 22916 22876 22988 22989
subst 22874 22876 22729 22913 22990
* 8400 1950
* 8402 5953
= 22993 21548
refl 22992
law 22995
subst 22994 1950 10242 10294 22996
* 1 5953
= 22718 22998
refl 22712
law 23000
subst 22999 183 8400 8463 23001
subst 22720 22992 22871 22997 23002
subst 22720 22871 22729 22991 23003
subst 22720 22729 22721 22870 23004
subst 22720 22721 16934 22726 23005
subst 22719 22712 16934 23006 23001
* 18425 1
= 23008 22593
= 1 22715
= 22715 1
* 599 386
* 23012 16934
* 606 648
* 23014 18425
* 1 18425
= 23015 23016
spec 9799 386 9800
refl 23013
law 23019
subst 23017 23012 16934 23018 23020
= 1 23015
* 23014 1
* 606 658
= 23023 23024
spec 9825 386 9826
spec 23025 16934 23026
subst 23022 23013 22713 23027 23020
subst 23011 23013 22535 23021 23028
refl 22713
law 23030
subst 23010 22713 22535 23029 23031
refl 22536
law 23033
subst 23009 22535 22713 23032 23034
subst 22717 16934 22712 23007 23035
* 5953 1
* 17491 23037
* 22718 3219
= 23038 23039
* 17537 59
* 655 3367
= 23041 23042
all 23043
* 5390 59
* 1018 70
= 23045 23046
all 23047
all 23048
spec 442 183 2560
spec 23049 599 23050
spec 23044 1950 23051
spec 23040 22576 23052
subst 22711 22714 22536 23036 23053
refl 22597
law 23055
subst 22710 22597 22536 23054 23056
refl 22591
law 23058
subst 22709 22536 22597 23057 23059
subst 22596 22599 22582 22707 23060
+ 22588 1
= 22589 23062
refl 22587
law 23064
subst 23063 22534 22537 2560 23065
subst 22590 22591 22582 23061 23066
+ 22569 1
* 18426 23068
+ 22588 22685
= 23069 23070
* 22558 8
+ 22559 22691
= 23072 23073
all 23074
spec 74 16935 2560
spec 23075 22577 23076
spec 23071 1 23077
subst 22585 22587 22582 23067 23078
mp 22583 22584 23079
intro 23080
mp 22575 22579 23081
intro 23082
mp 22567 2560 23083
intro 23084
gen 23085
mp 22540 22556 23086
intro 23087
dne 23088
mp 22533 2560 23089
intro 23090
gen 23091
mp 22478 22524 23092
intro 23093
dne 23094
mp 22475 2560 23095
intro 23096
gen 23097
mp 465 2560 23098
intro 23099
dne 23100
intro 23101
intro 23102
intro 23103
intro 23104
gen 23105
gen 23106
gen 23107
gen 23108
mp 488 22465 23109
intro 23110
* 1560 69
= 23112 1
* 127 83
* 127 69
* 142 23115
= 23116 1
* 127 21015
* 161 163
= 1 23119
spec 11342 70 11348
refl 438
law 23122
subst 23120 438 23118 23121 23123
= 23116 1466
= 23115 1
* 17 163
= 1 23127
= 23127 1
= 23127 70
refl 21015
law 23131
subst 23130 70 2052 7236 23132
subst 23129 22408 22275 22429 23133
subst 23128 21015 22275 23134 23132
* 17 64
= 22755 1
* 1 69
= 22764 59
refl 23138
law 23140
subst 23139 69 3790 10845 23141
* 2052 5
spec 11457 5 11458
* 70 5
= 22772 2052
refl 23145
law 23147
subst 23146 70 2052 7236 23148
= 1 22772
spec 11330 5 11468
subst 23150 23145 23136 23151 23148
subst 23137 23145 23143 23149 23152
subst 23137 23143 23138 23144 23153
subst 23137 23138 22275 23142 23154
= 23115 341
refl 83
law 23157
subst 23156 59 64 3941 23158
subst 23126 23136 22275 23155 23159
subst 23126 22275 21015 23135 23160
refl 23114
law 23162
subst 23125 83 21015 23161 23163
subst 23117 23118 438 23124 23164
spec 21391 59 21392
subst 23113 23114 438 23165 23166
gen 23167
gen 23168
gen 23169
gen 23170
mp 443 23111 23171
intro 23172
* 17 2442
s 23174
= 12394 23175
imp 23176 89
all 23177
imp 23178 89
s 59
* 6 23180
= 23181 429
spec 23177 23180 2560
s 64
* 208 23184
* 1 5368
s 23186
= 23185 23187
* 6 5
s 23189
* 6304 23190
= 23191 1
+ 5368 23186
+ 5368 23193
+ 5368 23194
+ 1 23195
+ 1 23196
+ 1 23197
+ 51 23198
+ 51 23199
* 208 5900
s 23201
* 6 2370
s 23203
= 1 23204
= 23204 1
+ 23199 51
+ 427 428
+ 427 23208
+ 427 23209
+ 5 23210
+ 5 23211
+ 5 23212
+ 51 23213
+ 23214 51
= 23215 1
+ 23198 51
+ 51 23217
+ 23213 51
+ 51 23219
= 23220 319
= 23219 1
+ 51 23197
+ 1 23223
spec 21505 23197 21507
+ 23197 51
+ 1 23226
+ 23212 51
+ 5 23228
= 23229 8
= 23228 1
+ 51 23196
+ 1 23232
spec 21505 23196 21507
+ 23196 51
+ 1 23235
+ 23211 51
+ 5 23237
= 23238 8
= 23237 1
+ 51 23195
+ 1 23241
spec 21505 23195 21507
+ 23195 51
+ 1 23244
+ 23210 51
+ 5 23246
= 23247 8
= 23246 1
+ 51 23194
+ 5368 23250
+ 427 319
= 23252 6526
spec 6517 51 6518
spec 23253 23194 23254
+ 23194 51
+ 5368 23256
+ 23209 51
+ 427 23258
= 23259 2376
= 23258 1
+ 51 23193
+ 5368 23262
spec 23253 23193 23254
+ 23193 51
+ 5368 23265
+ 23208 51
+ 427 23267
= 23268 2376
= 23267 1
+ 51 23186
+ 5368 23271
spec 23253 23186 23254
+ 23186 51
+ 5368 23274
+ 428 51
+ 427 23276
= 23277 2376
+ 428 1
+ 1 428
= 23279 23280
spec 15 23186 2560
spec 23281 51 23282
refl 23275
law 23284
subst 23278 23274 23271 23283 23285
+ 23208 1
+ 427 23279
= 23287 23288
+ 2442 5
+ 23290 1
= 23291 6514
all 23292
spec 23 5368 2560
spec 23293 23186 23294
spec 23289 51 23295
subst 23270 23275 23272 23286 23296
subst 23270 23272 23262 23273 23297
refl 23266
law 23299
subst 23269 23265 23262 23298 23300
+ 23209 1
+ 427 23287
= 23302 23303
spec 23293 23193 23294
spec 23304 51 23305
subst 23261 23266 23263 23301 23306
subst 23261 23263 23250 23264 23307
refl 23257
law 23309
subst 23260 23256 23250 23308 23310
+ 23210 1
+ 427 23302
= 23312 23313
spec 23293 23194 23294
spec 23314 51 23315
subst 23249 23257 23251 23311 23316
subst 23249 23251 23241 23255 23317
refl 23245
law 23319
subst 23248 23244 23241 23318 23320
+ 23211 1
+ 5 23312
= 23322 23323
spec 22 23195 20082
spec 23324 51 23325
subst 23240 23245 23242 23321 23326
subst 23240 23242 23232 23243 23327
refl 23236
law 23329
subst 23239 23235 23232 23328 23330
+ 23212 1
+ 5 23322
= 23332 23333
spec 22 23196 20082
spec 23334 51 23335
subst 23231 23236 23233 23331 23336
subst 23231 23233 23223 23234 23337
refl 23227
law 23339
subst 23230 23226 23223 23338 23340
+ 23213 1
+ 5 23332
= 23342 23343
spec 22 23197 20082
spec 23344 51 23345
subst 23222 23227 23224 23341 23346
subst 23222 23224 23199 23225 23347
refl 23218
law 23349
subst 23221 23217 23199 23348 23350
+ 23214 1
+ 51 23342
= 23352 23353
spec 4000 23198 4001
spec 23354 51 23355
subst 23216 23218 23200 23351 23356
s 23199
= 1 23215
+ 23199 0
s 23360
+ 23214 0
s 23362
= 23363 208
add0 23199
law 23365
refl 23361
law 23367
subst 23364 23360 23199 23366 23368
addS 23199 0
law 23370
subst 23216 23361 23358 23369 23371
refl 23207
law 23373
subst 23359 23207 23358 23372 23374
= 23204 208
= 23203 1
* 319 6411
+ 5 427
+ 5 23379
+ 51 23380
* 3996 23381
= 23382 1
+ 1 23194
+ 6411 23384
+ 5 23209
+ 23381 23386
= 23387 1
+ 6410 23384
+ 51 23389
+ 23380 23386
+ 51 23391
= 23392 319
= 23391 1
+ 6409 23384
+ 1 23395
+ 23379 23386
+ 5 23397
= 23398 8
= 23397 1
+ 5368 23384
+ 1 23401
+ 427 23386
+ 5 23403
= 23404 8
spec 6513 23194 6519
refl 23402
law 23407
subst 23405 23401 23196 23406 23408
+ 23379 1
= 23410 6512
spec 22 5368 20082
spec 23411 23384 23412
subst 23400 23402 23197 23409 23413
refl 23396
law 23415
subst 23399 23395 23197 23414 23416
+ 23380 1
+ 5 23410
= 23418 23419
spec 22 6409 20082
spec 23420 23384 23421
subst 23394 23396 23198 23417 23422
refl 23390
law 23424
subst 23393 23389 23198 23423 23425
+ 23381 1
+ 51 23418
= 23427 23428
spec 4000 6410 4001
spec 23429 23384 23430
subst 23388 23390 23199 23426 23431
* 51 6411
* 1 6411
+ 23433 23434
* 51 23381
* 5 23381
+ 23436 23437
= 23438 1
+ 6411 23434
+ 23381 23437
= 23441 23427
= 23437 1
* 1 6410
+ 52 23444
* 5 23380
+ 6430 23446
= 23447 1
+ 1 23444
+ 5 23446
= 23450 8
= 23446 1
* 1 6409
+ 5368 23453
* 5 23379
+ 427 23455
= 23456 2376
* 5 8
+ 427 59
= 23458 23459
spec 73 1 6441
spec 23460 5368 23461
refl 23454
law 23463
subst 23457 23453 23193 23462 23464
spec 23460 6409 23461
subst 23452 23454 23194 23465 23466
refl 23449
law 23468
subst 23451 23444 23194 23467 23469
+ 1 23446
= 23447 23471
refl 23445
law 23473
subst 23472 52 1 6434 23474
subst 23448 23449 23384 23470 23475
spec 6440 6410 6442
subst 23443 23445 23384 23476 23477
refl 23440
law 23479
subst 23442 23434 23384 23478 23480
+ 1 23437
= 23438 23482
= 23436 1
* 51 6410
+ 2356 23485
* 51 23380
+ 2356 23487
= 23488 1
+ 51 23485
+ 51 23487
= 23491 319
= 23487 1
* 51 6409
+ 55 23494
* 51 23379
+ 248 23496
= 23497 1
+ 1 23494
+ 5 23496
= 23500 8
= 23496 1
* 51 5368
+ 55 23503
* 51 427
+ 248 23505
= 23506 1
+ 1 23503
+ 5 23505
= 23509 8
spec 56 5368 2560
refl 23508
law 23512
subst 23510 23503 5368 23511 23513
+ 1 23505
= 23506 23515
refl 23504
law 23517
subst 23516 55 1 6115 23518
subst 23507 23508 6409 23514 23519
spec 4089 1 4090
spec 4088 5368 23521
subst 23502 23504 6409 23520 23522
refl 23499
law 23524
subst 23501 23494 6409 23523 23525
+ 1 23496
= 23497 23527
refl 23495
law 23529
subst 23528 55 1 6115 23530
subst 23498 23499 6410 23526 23531
spec 4088 6409 23521
subst 23493 23495 6410 23532 23533
refl 23490
law 23535
subst 23492 23485 6410 23534 23536
+ 1 23487
= 23488 23538
refl 23486
law 23540
subst 23539 2356 51 4073 23541
subst 23489 23490 6411 23537 23542
spec 4085 6410 4091
subst 23484 23486 6411 23543 23544
refl 23435
law 23546
subst 23483 23433 6411 23545 23547
subst 23439 23440 23385 23481 23548
spec 4108 6411 6471
subst 23383 23435 23385 23549 23550
subst 23383 23385 23199 23432 23551
* 319 5900
* 3996 2370
= 23554 4106
refl 23553
law 23556
subst 23555 5900 6411 6487 23557
* 1 2370
= 23203 23559
refl 23201
law 23561
subst 23560 208 319 6122 23562
subst 23377 23553 23378 23558 23563
subst 23377 23378 23199 23552 23564
refl 23202
law 23566
subst 23376 23201 23199 23565 23567
subst 23206 23358 23207 23375 23568
subst 23206 23207 23200 23357 23569
subst 23205 23202 23200 23570 23567
+ 51 6409
* 3994 23572
+ 51 3996
+ 51 23379
* 23574 23575
= 23576 1
+ 1 23384
+ 51 23578
+ 23572 23579
+ 5 23386
+ 51 23581
+ 23575 23582
= 23583 1
+ 6409 23579
+ 51 23585
+ 23379 23582
+ 51 23587
= 23588 319
= 23587 1
+ 5368 23579
+ 1 23591
+ 427 23582
+ 5 23593
= 23594 8
= 23593 1
+ 5368 23578
+ 51 23597
+ 427 23581
+ 51 23599
= 23600 319
= 23599 1
spec 6513 23384 6519
subst 23602 23402 23197 23409 23603
refl 23598
law 23605
subst 23601 23597 23197 23604 23606
spec 23253 23578 23254
subst 23596 23598 23223 23607 23608
refl 23592
law 23610
subst 23595 23591 23223 23609 23611
spec 23411 23579 23412
subst 23590 23592 23224 23612 23613
subst 23590 23224 23199 23225 23614
refl 23586
law 23616
subst 23589 23585 23199 23615 23617
+ 23575 1
+ 51 23410
= 23619 23620
spec 4000 6409 4001
spec 23621 23579 23622
subst 23584 23586 23200 23618 23623
* 51 23572
* 319 23572
+ 23625 23626
* 51 23575
* 3996 23575
+ 23628 23629
= 23630 1
+ 23572 23626
+ 23575 23629
= 23633 23619
= 23629 1
+ 1 23193
+ 23572 23636
+ 5 23208
+ 23575 23638
= 23639 1
+ 6409 23636
+ 51 23641
+ 23379 23638
+ 51 23643
= 23644 319
= 23643 1
+ 5368 23636
+ 1 23647
+ 427 23638
+ 5 23649
= 23650 8
spec 6513 23193 6519
refl 23648
law 23653
subst 23651 23647 23384 23652 23654
spec 23411 23636 23412
subst 23646 23648 23578 23655 23656
refl 23642
law 23658
subst 23645 23641 23578 23657 23659
spec 23621 23636 23622
subst 23640 23642 23579 23660 23661
* 1 23572
+ 23625 23663
* 5 23575
+ 23628 23665
= 23666 1
+ 23572 23663
+ 23575 23665
= 23669 23619
= 23665 1
+ 52 23453
+ 6430 23455
= 23673 1
+ 1 23453
+ 5 23455
= 23676 8
refl 23675
law 23678
subst 23677 23453 23193 23462 23679
+ 1 23455
= 23673 23681
refl 23672
law 23683
subst 23682 52 1 6434 23684
subst 23674 23675 23636 23680 23685
spec 6440 6409 6442
subst 23671 23672 23636 23686 23687
refl 23668
law 23689
subst 23670 23663 23636 23688 23690
+ 1 23665
= 23666 23692
= 23628 1
+ 2356 23494
+ 2356 23496
= 23696 1
+ 51 23494
+ 51 23496
= 23699 319
refl 23698
law 23701
subst 23700 23494 6409 23523 23702
= 23696 23527
refl 23695
law 23705
subst 23704 2356 51 4073 23706
subst 23697 23698 23572 23703 23707
spec 4085 6409 4091
subst 23694 23695 23572 23708 23709
refl 23664
law 23711
subst 23693 23625 23572 23710 23712
subst 23667 23668 23637 23691 23713
spec 4108 23572 6471
subst 23635 23664 23637 23714 23715
subst 23635 23637 23579 23662 23716
refl 23632
law 23718
subst 23634 23626 23579 23717 23719
+ 1 23629
= 23630 23721
refl 23627
law 23723
subst 23722 23625 23572 23710 23724
subst 23631 23632 23580 23720 23725
* 23574 1
+ 55 4106
= 23727 23728
spec 4109 319 4110
spec 23729 23572 23730
subst 23577 23627 23580 23726 23731
subst 23577 23580 23200 23624 23732
* 208 1
s 23734
* 3994 23735
* 23574 23190
= 23737 23727
= 23190 1
+ 6409 51
+ 23379 51
= 23741 1
+ 1 6489
spec 21505 5368 21507
+ 1 6534
+ 5 6536
= 23746 8
refl 23745
law 23748
subst 23747 6534 6489 6535 23749
spec 23411 51 23412
subst 23742 23745 23743 23750 23751
subst 23742 23743 23572 23744 23752
s 6409
= 1 23741
+ 6409 0
s 23756
+ 23379 0
s 23758
= 23759 208
add0 6409
law 23761
refl 23757
law 23763
subst 23760 23756 6409 23762 23764
addS 6409 0
law 23766
subst 23742 23757 23754 23765 23767
refl 23740
law 23769
subst 23755 23740 23754 23768 23770
= 23190 208
= 23189 1
* 319 1
* 3996 5
= 23775 1
+ 55 5368
+ 248 427
= 23778 6432
refl 23777
law 23780
subst 23779 55 1 6115 23781
spec 4108 1 6471
subst 23776 23777 6409 23782 23783
= 23189 64
refl 23734
law 23786
subst 23785 208 319 6122 23787
subst 23773 23774 6409 23784 23788
refl 23735
law 23790
subst 23772 23734 6409 23789 23791
subst 23739 23754 23740 23771 23792
subst 23739 23740 23572 23753 23793
refl 23736
law 23795
subst 23738 23735 23572 23794 23796
* 1 23190
= 23191 23798
s 208
= 6304 1
+ 319 51
+ 3996 51
= 23803 1
+ 51 4042
+ 51 6096
= 23806 319
refl 23805
law 23808
subst 23807 4042 319 6095 23809
spec 3999 51 6417
subst 23804 23805 3994 23810 23811
s 319
= 1 23803
+ 319 0
s 23815
+ 3996 0
s 23817
= 23818 208
add0 319
law 23820
refl 23816
law 23822
subst 23819 23815 319 23821 23823
addS 319 0
law 23825
subst 23804 23816 23813 23824 23826
refl 23802
law 23828
subst 23814 23802 23813 23827 23829
= 6304 208
refl 23800
law 23832
subst 23831 208 319 6122 23833
subst 23801 23813 23802 23830 23834
subst 23801 23802 3994 23812 23835
* 23800 23735
refl 23837
law 23838
subst 23799 23800 3994 23836 23839
subst 23192 23736 23573 23797 23840
subst 23192 23573 23200 23733 23841
subst 23192 23200 23202 23571 23842
subst 23188 208 5 14438 23843
mp 23182 23183 23844
intro 23845
mp 23179 2560 23846
intro 23847
gen 23848
mp 211 14431 23849
intro 23850
dne 23851
intro 23852
gen 23853
mp 435 23173 23854
intro 23855
spec 213 1 2560
mp 207 23857 12642
intro 23858
gen 23859
mp 426 23856 23860
intro 23861
imp 413 89
all 23863
= 18808 17
imp 23865 89
all 23866
imp 23867 89
imp 23868 89
imp 703 23869
imp 23870 89
imp 23871 89
all 23872
imp 23873 89
* 208 5
spec 403 23875 2560
spec 23874 17 23876
imp 711 89
all 23878
imp 23879 89
spec 23878 1 2560
imp 18815 711
* 468 1
+ 23883 5
= 23884 599
imp 23885 89
all 23886
imp 23887 89
imp 23888 89
imp 16659 23889
imp 23890 89
imp 23891 16668
all 23892
= 406 606
imp 23894 89
all 23895
imp 23896 89
imp 23897 89
imp 272 23898
imp 23899 89
= 606 274
imp 23901 89
all 23902
imp 23903 89
imp 23904 89
imp 272 23905
imp 23906 89
imp 23900 23907
all 23908
all 23909
spec 417 127 2560
spec 23910 17 23911
spec 23893 5 23912
spec 23882 1 23913
mp 413 23914 2560
mp 281 23881 23915
intro 23916
mp 23880 2560 23917
intro 23918
gen 23919
mp 23864 23877 23920
intro 23921
dne 23922
gen 23923
gen 23924
gen 23925
mp 424 23862 23926
intro 23927
mp 412 2560 18954
intro 23929
dne 23930
mp 272 2560 23931
mp 410 2560 2560
intro 23933
intro 23934
mp 412 2560 23935
intro 23936
dne 23937
spec 551 1 2560
= 1 18967
subst 23940 406 142 2560 18975
subst 9843 406 274 18976 23941
mp 275 23939 23942
intro 23943
mp 553 2560 23944
intro 23945
gen 23946
mp 409 23938 23947
intro 23948
dne 23949
mp 278 23932 23950
intro 23951
intro 23952
gen 23953
gen 23954
gen 23955
gen 23956
mp 418 23928 23957
intro 23958
= 392 183
imp 23960 89
all 23961
imp 23962 89
imp 23963 89
imp 390 23964
imp 23965 89
imp 23966 89
all 23967
imp 23968 89
imp 402 23969
all 23970
= 14439 0
imp 23972 89
all 23973
imp 23974 89
imp 23975 89
imp 4990 23976
imp 23977 89
imp 23978 89
all 23979
imp 23980 89
ind 402
+ 58 0
= 23983 0
imp 23984 89
all 23985
imp 23986 89
imp 23987 89
imp 323 23988
imp 23989 89
spec 23979 0 2560
mp 323 2560 22480
* 208 0
+ 23993 0
= 23994 0
spec 23985 0 2560
* 6 0
+ 23997 0
= 23998 1
mul0 208
law 24000
add0 23993
law 24002
subst 23999 23993 0 24001 24003
mp 23995 23996 24004
intro 24005
mp 23987 23992 24006
intro 24007
mp 23990 23991 24008
intro 24009
mp 23981 23982 24010
+ 658 5
= 24012 386
imp 24013 89
all 24014
imp 24015 89
imp 24016 89
imp 11666 24017
imp 24018 89
imp 24019 89
all 24020
imp 24021 89
mp 396 2560 2560
intro 24023
intro 24024
mp 398 2560 24025
intro 24026
dne 24027
+ 19006 5
= 24029 648
imp 24030 89
all 24031
imp 24032 89
imp 24033 89
imp 14465 24034
imp 24035 89
imp 24036 89
all 24037
imp 24038 89
= 6 386
imp 24040 89
= 6238 648
imp 24042 89
all 24043
imp 24044 89
+ 658 183
= 24046 386
imp 24047 89
all 24048
imp 24049 89
imp 24050 89
imp 24045 24051
imp 24052 89
spec 24037 6 2560
imp 8991 89
imp 24055 6334
imp 5018 24056
spec 225 6 2560
spec 24057 386 24058
mp 18174 24059 2560
mp 24041 24060 2560
mp 24045 2560 24061
+ 391 6
= 24063 183
spec 24048 1 2560
+ 655 183
= 24066 1
s 392
s 18997
= 24069 208
refl 24068
law 24071
subst 24070 392 17 2560 24072
addS 391 5
law 24074
subst 24067 24068 183 24073 24075
mp 24064 24065 24076
intro 24077
mp 24050 24062 24078
intro 24079
mp 24053 24054 24080
intro 24081
mp 24039 2560 24082
intro 24083
+ 658 0
= 24085 386
imp 24086 89
all 24087
imp 24088 89
imp 24089 89
imp 12334 24090
imp 24091 89
spec 24037 0 2560
spec 323 127 2560
mp 12334 2560 24094
* 386 208
+ 24096 0
= 24097 183
spec 24087 208 2560
+ 19413 0
= 24100 1
+ 391 386
= 19260 1
+ 64 1
+ 64 183
= 24104 24105
= 1 648
= 1 183
refl 6
law 24109
subst 24108 6 386 2560 24110
refl 386
law 24112
subst 24107 386 6 24111 24113
+ 58 6
refl 24115
law 24116
subst 24106 6 386 24114 24117
subst 24103 24063 183 24076 24118
mulS 386 1
law 24120
add0 24096
law 24122
subst 24101 24096 24102 24121 24123
subst 24101 24102 183 24119 24124
mp 24098 24099 24125
intro 24126
mp 24089 24095 24127
intro 24128
mp 24092 24093 24129
intro 24130
mp 24039 2560 24131
intro 24132
mp 24041 24084 24133
intro 24134
dne 24135
mp 24039 2560 24136
intro 24137
gen 24138
mp 395 24028 24139
intro 24140
dne 24141
intro 24142
mp 398 2560 19152
intro 24144
dne 24145
mp 390 24143 24146
mp 24022 2560 24147
intro 24148
gen 24149
mp 401 2560 24150
intro 24151
dne 24152
intro 24153
gen 24154
mp 23971 24011 24155
gen 24156
mp 404 23959 24157
intro 24158
imp 6339 371
imp 332 24160
all 24161
imp 24162 375
imp 24163 89
imp 24164 89
imp 332 24165
imp 24166 89
imp 24167 89
all 24168
imp 24169 89
imp 383 24170
all 24171
imp 1313 371
imp 332 24173
all 24174
imp 24175 215
imp 24176 89
imp 24177 89
imp 332 24178
imp 24179 89
imp 24180 89
all 24181
imp 24182 89
ind 383
= 59 183
imp 24185 89
all 24186
imp 24187 89
imp 1313 24188
imp 332 24189
all 24190
imp 117 89
imp 24191 24192
imp 24193 89
imp 24194 89
imp 323 24195
imp 24196 89
spec 24181 208 2560
= 319 0
imp 24199 89
all 24200
imp 24201 89
spec 196 0 2560
spec 5566 1 5567
spec 5565 0 24204
mp 332 24205 2560
mp 1313 24206 2560
mp 24202 24203 24207
intro 24208
dne 24209
intro 24210
intro 24211
gen 24212
mp 24191 2560 24213
mp 117 24214 18790
intro 24215
mp 24194 23992 24216
intro 24217
mp 24197 24198 24218
intro 24219
mp 24183 24184 24220
= 8 648
imp 24222 89
all 24223
imp 24224 89
imp 24225 371
imp 332 24226
all 24227
imp 24228 5708
imp 24229 89
imp 24230 89
imp 332 24231
imp 24232 89
imp 24233 89
all 24234
imp 24235 89
* 5 183
= 319 24237
imp 24238 89
all 24239
imp 24240 89
* 17 386
= 59 24242
imp 24243 89
all 24244
imp 24245 89
imp 6339 24246
imp 332 24247
all 24248
= 128 24237
imp 24250 89
all 24251
imp 24252 89
imp 24253 89
imp 24249 24254
imp 24255 89
imp 24256 89
imp 24241 24257
imp 24258 89
spec 24234 6481 2560
spec 338 6 7423
mp 332 24261 2560
spec 323 5 2560
mp 12661 24262 24263
mp 24241 2560 24264
imp 24108 89
spec 10856 183 10858
imp 451 503
imp 332 24268
spec 24269 1 2560
mp 332 24270 2560
spec 354 17 11667
spec 224 183 6640
mp 6339 24273 2560
mp 24266 24274 2560
mp 390 24272 24275
mp 367 24271 24276
mp 371 24267 24277
mp 24246 2560 24278
intro 24279
= 64 24237
spec 24244 5 2560
= 2052 24242
subst 1275 1 183 2560 5072
* 1 386
= 391 24285
spec 66 183 2560
spec 24286 5 24287
subst 24283 183 1 24284 24288
mp 24281 24282 24289
intro 24290
mp 24246 2560 24291
intro 24292
mp 24266 24280 24293
intro 24294
dne 24295
intro 24296
intro 24297
gen 24298
mp 24249 2560 24299
= 8 24237
imp 24301 89
all 24302
imp 24303 89
spec 8012 1 8013
spec 8140 6481 24305
mp 136 24306 2560
spec 362 1 2560
spec 361 6 24308
mp 12661 24309 24263
mp 24304 24307 24310
mp 24253 24300 24311
intro 24312
mp 24256 24265 24313
intro 24314
mp 24259 24260 24315
intro 24316
intro 24317
mp 136 2560 2560
intro 24319
intro 24320
mp 376 2560 24321
intro 24322
dne 24323
mp 136 24318 24324
intro 24325
mp 374 2560 2560
intro 24327
intro 24328
mp 376 2560 24329
intro 24330
dne 24331
mp 374 24326 24332
intro 24333
mp 377 2560 2560
intro 24335
intro 24336
mp 379 2560 24337
intro 24338
dne 24339
mp 377 24334 24340
intro 24341
mp 379 2560 2823
intro 24343
dne 24344
mp 332 24342 24345
intro 24346
mp 380 24347 2560
mp 24236 2560 24348
intro 24349
gen 24350
mp 382 2560 24351
intro 24352
dne 24353
intro 24354
gen 24355
mp 24172 24221 24356
gen 24357
mp 385 24159 24358
intro 24359
+ 7016 1
= 24361 69
imp 24362 89
all 24363
imp 24364 89
= 25 7016
imp 24366 89
all 24367
imp 24368 89
= 8017 5
imp 24370 89
all 24371
imp 24372 89
imp 24373 136
imp 8025 24374
spec 8141 6430 8142
spec 24375 59 24376
= 5 6430
spec 8168 6430 8169
mp 24378 24379 7020
mp 24369 24377 24380
= 8017 163
imp 24382 89
all 24383
imp 24384 89
imp 332 24385
imp 5776 24386
= 162 1464
imp 24388 89
all 24389
imp 24390 89
imp 123 24391
imp 5780 24392
all 24393
spec 5702 5 5703
spec 24394 51 24395
spec 24387 1 24396
mp 5667 24397 5714
mp 332 24398 2560
mp 24365 24381 24399
intro 24400
gen 24401
gen 24402
mp 363 24360 24403
intro 24404
+ 8439 1
= 24406 6096
imp 24407 89
all 24408
imp 24409 89
= 13981 18
imp 24411 89
all 24412
imp 24413 89
imp 24414 8138
all 24415
spec 181 5 2560
spec 24416 1 24417
spec 179 51 24418
= 184 6096
imp 24420 89
all 24421
imp 24422 89
= 24406 183
imp 24424 89
all 24425
imp 24426 89
+ 8444 1
= 24428 386
imp 24429 89
all 24430
imp 24431 89
= 24428 5
imp 24433 89
all 24434
imp 24435 89
imp 5018 24436
imp 24432 24437
+ 10273 1
= 24439 17
imp 24440 89
all 24441
imp 24442 89
= 24439 5
imp 24444 89
all 24445
imp 24446 89
imp 123 24447
imp 24443 24448
all 24449
spec 140 6096 2560
spec 24450 6 24451
spec 24438 4042 24452
= 6096 6
imp 8996 24436
spec 125 6096 2560
spec 24455 6 24456
subst 24108 6 3996 9009 24110
subst 8996 3996 6 24458 8994
mp 24454 24457 24459
mp 24427 24453 24460
= 7 6096
imp 24462 89
all 24463
imp 24464 89
spec 5500 4042 5505
mp 188 24466 2560
= 208 4042
spec 6089 4042 6090
subst 6097 4042 319 6095 6112
subst 6088 319 4042 24470 6122
mp 24468 24469 24471
mp 24465 24467 24472
mp 24423 24461 24473
mp 24410 24419 24474
intro 24475
gen 24476
gen 24477
mp 356 24405 24478
intro 24479
= 1466 436
imp 24481 89
all 24482
imp 24483 89
* 127 64
= 24485 69
spec 24482 64 2560
* 142 3790
= 24488 1
* 341 5
* 1464 17
= 24491 2052
refl 24490
law 24493
subst 24492 341 17 2560 24494
= 1 24491
spec 11440 5 11441
subst 24496 24490 24485 24497 24494
subst 24489 24490 69 24495 24498
mp 24486 24487 24499
intro 24500
mp 24484 2560 24501
intro 24502
gen 24503
mp 344 2560 24504
intro 24505
dne 24506
intro 24507
gen 24508
gen 24509
gen 24510
mp 353 24480 24511
intro 24512
+ 2356 1
= 24514 69
imp 24515 89
all 24516
imp 24517 89
= 24514 5
imp 24519 89
all 24520
imp 24521 89
imp 24522 332
imp 2360 24523
spec 5566 2356 5567
spec 24524 59 24525
= 51 2356
imp 5035 332
spec 125 51 2560
spec 24528 2356 24529
mp 24527 24530 6601
mp 2360 24526 24531
= 24514 163
imp 24533 89
all 24534
imp 24535 89
imp 332 24536
imp 580 24537
= 8145 1464
imp 24539 89
all 24540
imp 24541 89
imp 123 24542
imp 447 24543
all 24544
spec 8220 5 8221
spec 24545 51 24546
spec 24538 1 24547
mp 328 24548 2560
mp 332 24549 2560
mp 24518 24532 24550
intro 24551
intro 24552
gen 24553
gen 24554
mp 340 24513 24555
intro 24556
gen 12667
mp 324 24557 24558
intro 24559
= 51 255
imp 24561 89
all 24562
imp 24563 89
imp 24564 89
imp 253 24565
imp 24566 89
= 51 274
imp 24568 89
all 24569
imp 24570 89
imp 24571 89
imp 272 24572
imp 24573 89
s 8471
+ 24575 1
= 24576 288
imp 24577 89
all 24578
imp 24579 89
+ 293 8471
= 51 24581
imp 24582 89
all 24583
imp 24584 89
imp 24585 89
imp 24580 24586
imp 24587 89
imp 24574 24588
imp 266 24589
all 24590
all 24591
imp 24567 89
imp 24592 24593
imp 24594 89
imp 24595 89
imp 24567 24596
imp 24597 89
imp 24598 89
all 24599
imp 24600 89
spec 315 51 2560
s 2356
= 247 24603
imp 24604 89
all 24605
imp 24606 89
* 1 24603
+ 24608 51
= 51 24609
imp 24610 89
all 24611
imp 24612 89
imp 24613 89
imp 24607 24614
imp 24615 89
* 183 51
s 24617
= 7 24618
imp 24619 89
all 24620
imp 24621 89
* 1 24618
+ 24623 5
= 51 24624
imp 24625 89
all 24626
imp 24627 89
imp 24628 89
imp 24622 24629
imp 24630 89
+ 10115 1
* 286 51
s 24633
= 24632 24634
imp 24635 89
all 24636
imp 24637 89
* 1 24634
+ 24639 1825
= 51 24640
imp 24641 89
all 24642
imp 24643 89
imp 24644 89
imp 24638 24645
imp 24646 89
imp 24631 24647
imp 266 24648
all 24649
all 24650
imp 24616 89
imp 24651 24652
imp 24653 89
imp 24654 89
imp 24616 24655
imp 24656 89
spec 24599 51 2560
= 5220 24603
spec 24605 0 2560
= 1 24603
= 24603 1
= 24603 208
refl 24603
law 24664
subst 24663 2356 51 4073 24665
subst 24662 246 3989 4037 24666
subst 24661 24603 3989 24667 24665
subst 5223 3989 24603 24668 5231
mp 24659 24660 24669
intro 24670
mp 24607 2560 24671
* 0 24603
+ 24673 51
= 51 24674
spec 24611 0 2560
= 1 24674
= 24674 1
+ 0 51
spec 3 51 2560
= 24674 4042
= 24673 1
* 0 3989
spec 49 3989 2560
= 24673 48
refl 24673
law 24686
subst 24685 24603 3989 24667 24687
subst 24682 24683 0 24684 24688
refl 24674
law 24690
subst 24681 24673 0 24689 24691
subst 24678 24679 51 24680 24692
subst 24677 24674 51 24693 24691
mp 24675 24676 24694
intro 24695
mp 24613 24672 24696
intro 24697
mp 24616 2560 24698
mp 24651 2560 18221
mp 24616 24700 24698
intro 24701
mp 24654 24699 24702
intro 24703
mp 24657 24658 24704
intro 24705
mp 24601 24602 24706
intro 24707
gen 24708
mp 318 24560 24709
intro 24710
= 236 235
= 235 4386
imp 24713 11706
imp 5671 24714
= 4386 236
imp 24716 1575
imp 8138 24717
all 24718
spec 241 5 2560
spec 24719 17 24720
spec 24715 1 24721
mp 462 24722 5712
* 127 6
= 1 24724
refl 235
law 24726
subst 24725 235 236 2560 24727
mp 24712 24723 24728
subst 1264 5 17 24729 6201
mp 37 2560 24730
intro 24731
imp 147 4389
imp 8005 4393
all 24734
spec 241 17 2560
spec 24735 5 24736
spec 24733 1 24737
mp 132 24738 2560
mp 237 24739 2560
mp 37 2560 24740
intro 24741
mp 5707 24732 24742
intro 24743
dne 24744
intro 24745
gen 24746
gen 24747
gen 24748
mp 245 24711 24749
intro 24750
= 6481 0
= 142 143
= 1 10276
refl 8449
law 24755
subst 24754 8449 127 10280 24756
subst 24753 0 1 5159 24757
subst 8611 128 17 2560 24758
intro 24759
= 24104 0
= 20749 0
imp 24762 206
spec 233 64 2560
spec 24763 1 24764
+ 3790 5
= 24766 1
= 1 24237
mulS 1 5
law 24769
refl 6481
law 24771
subst 24768 6481 24104 24770 24772
subst 24767 6481 0 2560 24773
mp 24761 24765 24774
mp 206 24760 24775
intro 24776
+ 24724 6481
+ 24724 0
= 24778 24779
+ 1 24237
= 24781 4131
= 24237 0
imp 24782 24783
+ 1 24242
= 24785 13
= 24242 5
imp 24786 24787
all 24788
spec 46 6481 2560
spec 24789 0 24790
spec 24784 24724 24791
* 142 183
+ 24793 24237
= 24794 1
* 128 6
* 13863 183
= 24797 1
* 17 6
= 8255 1
+ 24793 0
= 1 24801
add0 24724
law 24803
refl 24779
law 24805
subst 24802 24779 24724 24804 24806
= 1 24793
refl 24724
law 24809
subst 24808 24724 24799 2560 24810
subst 24800 24724 24779 24807 24811
* 1 183
= 24797 24813
refl 24796
law 24815
subst 24814 128 17 2560 24816
subst 24798 24799 24779 24812 24817
+ 1825 127
+ 64 24819
+ 1 24820
= 1 24797
* 8440 3996
+ 5 142
* 24824 8400
= 24825 1
+ 1 64
+ 24827 24819
+ 22732 1
+ 5 20749
= 24829 24830
spec 22 64 20082
spec 24831 24819 24832
* 1 3996
* 127 3996
+ 24834 24835
* 5 8400
* 142 8400
+ 24837 24838
= 24839 1
+ 24827 24835
+ 22732 24838
= 24842 24829
= 24838 1
+ 127 1825
spec 8406 1825 8407
+ 8016 163
+ 8026 161
= 24848 1
+ 127 163
+ 142 161
= 24851 143
refl 24850
law 24853
subst 24852 163 1825 4406 24854
= 24848 10258
refl 24847
law 24857
subst 24856 8016 127 8420 24858
subst 24849 24850 24845 24855 24859
spec 8427 5 8433
subst 24844 24847 24845 24860 24861
subst 24844 24845 24819 24846 24862
refl 24841
law 24864
subst 24843 24835 24819 24863 24865
+ 1 24838
= 24839 24867
= 24837 1
+ 52 64
+ 6430 3790
+ 1 3790
= 24871 24872
refl 24870
law 24874
subst 24873 52 1 6434 24875
spec 6440 5 6442
subst 24869 24870 24827 24876 24877
refl 24836
law 24879
subst 24868 24834 24827 24878 24880
subst 24840 24841 24828 24866 24881
* 24824 1
+ 59 1466
= 24883 24884
spec 79 127 20203
spec 24885 3996 24886
subst 24826 24836 24828 24882 24887
subst 24826 24828 24821 24833 24888
* 8440 6
* 24824 183
= 24891 24883
refl 24890
law 24893
subst 24892 6 3996 9009 24894
spec 8406 1 8407
subst 24814 128 8440 24896 24816
subst 24798 24890 24823 24895 24897
subst 24798 24823 24821 24889 24898
subst 24822 24796 24821 24899 24816
+ 24819 24827
+ 1701 142
+ 24902 22732
= 24903 1
+ 64 127
+ 1 24905
+ 1825 24906
+ 3790 142
+ 5 24908
+ 1701 24909
= 24910 1
+ 1825 24905
+ 1 24912
+ 1701 24908
+ 5 24914
= 24915 8
+ 1701 20749
+ 3790 10104
= 24917 24918
spec 22900 64 22901
spec 24919 127 24920
refl 24913
law 24922
subst 24916 24912 24820 24921 24923
spec 22900 1 22901
spec 21978 24905 24925
subst 24911 24913 24821 24924 24926
+ 127 24827
+ 1825 24928
+ 142 22732
+ 1701 24930
= 24931 10104
= 24930 1
+ 127 64
+ 1 24934
+ 142 3790
+ 5 24936
= 24937 8
spec 8406 64 8407
refl 24935
law 24940
subst 24938 24934 24905 24939 24941
spec 15524 64 20524
subst 24933 24935 24906 24942 24943
refl 24929
law 24945
subst 24932 24928 24906 24944 24946
+ 24902 1
+ 1701 143
= 24948 24949
+ 884 5
+ 24951 1
= 24952 22896
all 24953
spec 23 1825 2560
spec 24954 127 24955
spec 24950 24827 24956
subst 24904 24929 24907 24947 24957
subst 24904 24907 24821 24927 24958
+ 24819 6481
+ 24902 24237
= 24961 24948
= 24237 1
= 24237 59
subst 24964 6 3996 9009 24772
subst 24963 24834 24827 24878 24965
refl 24960
law 24967
subst 24962 6481 24827 24966 24968
= 24794 24781
= 24793 1
= 24793 1466
subst 24972 6 3996 9009 24810
subst 24971 24835 24819 24863 24973
refl 24778
law 24975
subst 24970 24724 24819 24974 24976
subst 24795 24960 24901 24969 24977
subst 24795 24901 24821 24959 24978
subst 24795 24821 24796 24900 24979
subst 24795 24796 24779 24818 24980
mp 24780 24792 24981
mp 24752 24777 24982
mp 4388 2560 24983
intro 24984
gen 24985
mp 131 2560 24986
intro 24987
dne 24988
intro 24989
intro 24990
gen 24991
gen 24992
gen 24993
mp 242 24751 24994
intro 24995
+ 5 208
= 24997 0
= 208 0
imp 24998 24999
imp 232 25000
all 25001
= 4131 0
imp 25003 9036
ind 232
mp 25004 25005 9068
= 9 0
nz 8
law 25008
s 18
= 25010 1
+ 17 6
= 1 25012
addS 5 1
law 25014
refl 24997
law 25016
subst 25013 24997 9 25015 25017
subst 25011 24997 0 2560 25018
mp 25007 25009 25019
intro 25020
dne 25021
intro 25022
intro 25023
gen 25024
mp 25002 25006 25025
gen 25026
mp 234 24996 25027
intro 25028
spec 5503 1 5504
spec 5020 5 25030
spec 17160 1 17161
mp 123 25032 2560
mp 202 25033 2560
mp 201 25031 25034
mp 219 25035 2560
mp 6000 6001 25036
intro 25037
dne 25038
intro 25039
intro 25040
gen 25041
gen 25042
mp 230 25029 25043
intro 25044
mp 207 23857 2560
spec 1845 1 2560
+ 648 5
= 25048 1
= 1 148
refl 150
law 25051
subst 25050 150 17 2560 25052
subst 1341 17 150 25053 4381
= 25048 143
+ 51 8440
+ 127 208
+ 142 6
= 1 25058
= 25058 1
+ 142 3996
= 25061 1
+ 51 13863
= 25063 319
refl 15520
law 25065
subst 25064 128 8440 24896 25066
+ 142 319
+ 51 143
= 25068 25069
spec 20516 51 20517
spec 25070 1 25071
subst 25062 15520 25056 25067 25072
= 25058 143
refl 25057
law 25075
subst 25074 208 319 6122 25076
subst 25060 15519 25056 25073 25077
subst 25059 25057 25056 25078 25076
+ 8402 1
+ 10246 5
= 25081 1
+ 10246 1
= 25083 25069
spec 4000 127 4001
spec 25084 1 25085
subst 25082 15520 25056 25067 25086
= 25048 13
refl 752
law 25089
subst 25088 386 8402 10290 25090
subst 25049 25080 25056 25087 25091
subst 25049 25056 25057 25079 25092
subst 25055 208 5 14438 25093
subst 25049 150 17 25054 25094
mp 5011 25047 25095
intro 25096
mp 1847 2560 25097
intro 25098
gen 25099
mp 211 25046 25100
intro 25101
dne 25102
mp 5014 2560 25103
intro 25104
= 127 128
subst 25106 0 1 5159 15283
subst 7539 25 5 2560 25107
mp 37 2560 25108
intro 25109
dne 25110
mp 5014 2560 25111
intro 25112
mp 207 25105 25113
intro 25114
dne 25115
mp 5014 2560 25116
intro 25117
gen 25118
mp 122 2560 25119
intro 25120
dne 25121
intro 25122
intro 25123
gen 25124
gen 25125
mp 226 25045 25126
intro 25127
= 8 183
imp 25129 89
all 25130
imp 25131 89
imp 2364 25132
all 25133
imp 221 25134
all 25135
imp 112 89
imp 25137 1313
all 25138
ind 221
mp 112 2560 5026
intro 25141
dne 25142
intro 25143
gen 25144
mp 25139 25140 25145
spec 190 1 2560
spec 189 17 25147
spec 5709 1 2560
imp 722 12358
spec 190 17 2560
spec 25150 1 25151
mp 136 25152 2560
subst 5379 208 5 14438 25153
mp 5014 2560 25154
intro 25155
mp 375 25149 25156
mp 367 25148 25157
subst 24225 208 5 14438 25158
mp 11583 2560 25159
intro 25160
gen 25161
mp 211 25046 25162
intro 25163
dne 25164
mp 25132 2560 25165
intro 25166
spec 112 6 2560
subst 6339 0 1 5159 25168
mp 25132 2560 25169
intro 25170
mp 207 25167 25171
intro 25172
dne 25173
intro 25174
gen 25175
intro 25176
gen 25177
mp 25136 25146 25178
mp 222 25128 25179
intro 25180
imp 24999 89
= 6 208
imp 25183 89
all 25184
imp 25185 89
imp 25182 25186
imp 213 25187
all 25188
imp 9036 89
= 0 208
imp 25191 89
all 25192
imp 25193 89
imp 25190 25194
ind 213
mp 9036 2560 5047
intro 25197
dne 25198
intro 25199
mp 25195 25196 25200
= 208 208
spec 25184 1 2560
refl 208
law 25204
mp 25202 25203 25205
intro 25206
intro 25207
intro 25208
gen 25209
mp 25189 25201 25210
mp 214 25181 25211
intro 25212
mp 201 25031 2560
spec 124 5 8328
subst 1264 5 1 2560 6201
mp 1275 25215 25216
mp 219 25214 25217
mp 6000 6001 25218
intro 25219
intro 25220
gen 25221
gen 25222
mp 205 25213 25223
intro 25224
nz 1
law 25226
= 24997 6100
+ 1 6
= 25229 4131
= 6 0
imp 25230 25231
+ 1 183
= 25233 13
= 183 5
imp 25234 25235
all 25236
spec 46 208 2560
spec 25237 0 25238
spec 25232 5 25239
= 25012 1
= 1 8447
refl 6100
law 25243
subst 25242 6100 5 8999 25244
subst 22491 5 6100 25245 2560
+ 17 3996
= 25247 1
+ 17 319
= 25249 22500
spec 20360 51 20361
spec 25250 1 25251
subst 25248 3998 22488 22498 25252
= 25012 25
subst 25254 208 319 6122 25017
subst 25241 21504 22488 25253 25255
subst 25241 22488 7 22510 25256
subst 25241 7 6100 25246 25257
mp 25228 25240 25258
mp 24999 25227 25259
mp 89 2560 25260
intro 25261
gen 25262
mp 194 2560 25263
intro 25264
dne 25265
intro 25266
gen 25267
mp 197 25225 25268
intro 25269
spec 5496 1 2560
+ 386 5
= 25272 208
= 1 150
refl 25
law 25275
subst 25274 25 5 2560 25276
subst 1264 5 25 25277 6201
= 25272 1
+ 51 42
s 25
s 150
= 1 25282
= 25282 1
+ 42 51
+ 13486 51
= 25286 1
+ 1 8400
spec 21505 17 21507
+ 1 8439
+ 5 8444
= 25291 8
refl 25290
law 25293
subst 25292 8439 8400 8443 25294
+ 13486 1
= 25296 20358
spec 22 17 20082
spec 25297 51 25298
subst 25287 25290 25288 25295 25299
subst 25287 25288 25280 25289 25300
s 42
= 1 25286
+ 42 0
s 25304
+ 13486 0
s 25306
= 25307 208
add0 42
law 25309
refl 25305
law 25311
subst 25308 25304 42 25310 25312
addS 42 0
law 25314
subst 25287 25305 25302 25313 25315
refl 25285
law 25317
subst 25303 25285 25302 25316 25318
= 25282 208
refl 25281
law 25321
subst 25320 25 42 13521 25322
subst 25284 25302 25285 25319 25323
subst 25284 25285 25280 25301 25324
subst 25283 25281 25280 25325 25322
+ 8402 5
= 25327 1
+ 51 150
= 25329 319
refl 22500
law 25331
subst 25330 25 42 13521 25332
= 25080 15520
spec 4000 17 4001
spec 25334 1 25335
subst 25328 22500 25280 25333 25336
= 25272 13
refl 184
law 25339
subst 25338 183 8400 8463 25340
subst 25279 22499 25280 25337 25341
subst 25279 25280 25281 25326 25342
subst 25273 25 5 25278 25343
mp 185 25271 25344
intro 25345
mp 5498 2560 25346
intro 25347
gen 25348
mp 122 2560 25349
intro 25350
dne 25351
intro 25352
gen 25353
gen 25354
mp 191 25270 25355
intro 25356
spec 145 1 2560
+ 128 5
= 25359 18
= 13981 128
= 13863 127
imp 25361 25362
= 17703 8
= 17702 5
imp 25364 25365
all 25366
spec 40 128 2560
spec 25367 17 25368
spec 25363 5 25369
+ 13863 17
= 25371 1
+ 1 13486
+ 148 5
= 1 25374
= 25374 1
+ 13782 5
= 25377 1
+ 5 8440
spec 32 127 20376
+ 17 13863
= 25381 25
refl 20358
law 25383
subst 25382 128 8440 24896 25384
+ 13782 1
+ 17 143
= 25386 25387
spec 20040 127 20041
spec 25388 1 25389
subst 25378 20358 25379 25385 25390
subst 25378 25379 25373 25380 25391
= 25374 13
refl 174
law 25394
subst 25393 150 13486 13807 25395
subst 25376 25296 25373 25392 25396
subst 25375 174 25373 25397 25395
+ 8440 5
+ 24824 17
= 25400 1
+ 1 150
+ 5 148
= 25403 8
refl 25402
law 25405
subst 25404 150 13486 13807 25406
+ 24824 1
= 25408 15523
spec 22 127 20082
spec 25409 5 25410
subst 25401 25402 25373 25407 25411
= 25371 42
refl 25359
law 25414
subst 25413 128 8440 24896 25415
subst 25372 25399 25373 25412 25416
subst 25372 25373 174 25398 25417
subst 25372 174 18 2560 25418
mp 25360 25370 25419
mp 129 25358 25420
intro 25421
mp 147 2560 25422
intro 25423
gen 25424
mp 177 2560 25425
intro 25426
dne 25427
intro 25428
gen 25429
gen 25430
gen 25431
mp 182 25357 25432
intro 25433
= 7508 161
imp 25435 89
all 25436
imp 25437 89
= 10198 1125
imp 25439 89
all 25440
imp 25441 89
+ 1825 1466
+ 1125 25443
= 25444 161
spec 25440 25443 2560
+ 1701 64
+ 10052 25447
= 25448 1045
= 1 19930
refl 562
law 25451
subst 25450 562 142 2560 25452
subst 3035 142 562 25453 12497
* 19930 5
+ 1701 25455
+ 10052 25456
* 19930 1
= 25457 25458
= 1 13863
refl 128
law 25461
subst 25460 128 17 2560 25462
subst 1341 17 128 25463 4381
= 25457 1
+ 1825 884
+ 7402 25466
+ 64 25467
* 562 128
* 19930 13863
= 1 25470
= 25470 1
+ 5 282
* 25473 8440
+ 17 599
* 25475 24824
= 25476 1
+ 64 1825
+ 7402 884
+ 25478 25479
+ 3790 1701
+ 924 10557
+ 25481 25482
= 25483 1
+ 1825 25479
+ 64 25485
+ 1701 25482
+ 3790 25487
= 25488 20749
+ 1701 20010
+ 924 10104
= 25490 25491
spec 22900 7402 22901
spec 25492 884 25493
refl 25486
law 25495
subst 25489 25485 25467 25494 25496
+ 25481 1
= 25498 24918
spec 20858 1825 20859
spec 25499 25479 25500
subst 25484 25486 25468 25497 25501
* 5 8440
* 282 8440
+ 25503 25504
* 17 24824
* 599 24824
+ 25506 25507
= 25508 1
+ 25478 25504
+ 25481 25507
= 25511 25498
= 25507 1
+ 1433 1125
+ 7532 10052
= 25515 1
+ 7402 1125
+ 924 10052
= 25518 20010
spec 20585 127 20586
refl 25517
law 25521
subst 25519 1125 884 25520 25522
+ 1 10052
= 25515 25524
refl 25514
law 25526
subst 25525 1433 7402 20587 25527
subst 25516 25517 25479 25523 25528
* 599 8
+ 7532 3110
= 25530 25531
spec 14248 1 14249
spec 25532 127 25533
subst 25513 25514 25479 25529 25534
refl 25510
law 25536
subst 25512 25504 25479 25535 25537
+ 1 25507
= 25508 25539
= 25506 1
+ 59 1825
+ 69 1701
= 25543 10105
refl 25542
law 25545
subst 25544 59 64 3941 25546
spec 20147 1 20148
spec 72 127 25548
subst 25541 25542 25478 25547 25549
refl 25505
law 25551
subst 25540 25503 25478 25550 25552
subst 25509 25510 25480 25538 25553
* 25475 1
+ 70 3110
= 25555 25556
* 150 1
+ 341 59
= 25558 25559
all 25560
spec 80 5 2560
spec 25561 282 25562
spec 25557 8440 25563
subst 25477 25505 25480 25554 25564
subst 25477 25480 25468 25502 25565
* 25473 128
* 25475 13863
= 25568 25555
refl 25567
law 25570
subst 25569 128 8440 24896 25571
* 1 13863
= 25470 25573
spec 13590 5 13591
refl 25469
law 25576
subst 25574 562 25473 25575 25577
subst 25472 25567 25474 25572 25578
subst 25472 25474 25468 25566 25579
subst 25471 25469 25468 25580 25577
+ 7402 1825
+ 64 25582
+ 884 25583
+ 924 1701
+ 3790 25585
+ 10557 25586
= 25587 1
+ 884 25582
+ 64 25589
+ 10557 25585
+ 3790 25591
= 25592 20749
= 25591 1
+ 884 1825
+ 7402 25595
+ 10557 1701
+ 924 25597
= 25598 20010
+ 10557 1
+ 1 10557
= 25600 25601
spec 15 884 2560
spec 25602 1825 25603
refl 25596
law 25605
subst 25599 25595 25466 25604 25606
+ 10557 20010
+ 924 25600
= 25608 25609
+ 11118 8
+ 11118 1
+ 5 25612
= 25611 25613
all 25614
spec 34 884 2560
spec 25615 7402 25616
spec 25610 1825 25617
subst 25594 25596 25467 25607 25618
refl 25590
law 25620
subst 25593 25589 25467 25619 25621
+ 10557 20749
+ 3790 25600
= 25623 25624
spec 25615 64 25616
spec 25625 25582 25626
subst 25588 25590 25468 25622 25627
* 562 1
+ 1825 25629
+ 884 25630
+ 10557 25456
= 25632 25600
= 25456 1
+ 64 7402
+ 1825 25635
+ 3790 924
+ 1701 25637
= 25638 1
+ 1825 7402
+ 64 25640
+ 1701 924
+ 3790 25642
= 25643 20749
spec 10106 7402 10107
refl 25641
law 25646
subst 25644 25640 25582 25645 25647
spec 24919 7402 24920
subst 25639 25641 25583 25648 25649
= 25456 10104
= 25455 1
* 25473 1
* 25475 5
= 25654 1
+ 59 1433
+ 69 7532
= 25657 1
+ 64 1433
+ 3790 7532
= 25660 20749
refl 25659
law 25662
subst 25661 1433 7402 20587 25663
= 25657 14217
refl 25656
law 25666
subst 25665 59 64 3941 25667
subst 25658 25659 25635 25664 25668
spec 25557 1 25563
subst 25655 25656 25635 25669 25670
= 25455 64
refl 25629
law 25673
subst 25672 562 25473 25575 25674
subst 25652 25653 25635 25671 25675
refl 25630
law 25677
subst 25651 25629 25635 25676 25678
subst 25634 25636 25583 25650 25679
refl 25631
law 25681
subst 25633 25630 25583 25680 25682
+ 1 25456
= 25457 25684
+ 1125 25630
refl 25686
law 25687
subst 25685 1125 884 25520 25688
subst 25465 25631 25584 25683 25689
subst 25465 25584 25468 25628 25690
subst 25465 25468 25469 25581 25691
subst 25459 128 17 25464 25692
subst 25449 562 142 25454 25693
mp 25445 25446 25694
intro 25695
mp 25442 2560 25696
intro 25697
gen 25698
mp 131 2560 25699
intro 25700
dne 25701
mp 25438 2560 25702
intro 25703
gen 25704
mp 146 2560 25705
intro 25706
dne 25707
intro 25708
intro 25709
gen 25710
gen 25711
gen 25712
gen 25713
mp 173 25434 25714
intro 25715
+ 15485 1
= 25717 148
imp 25718 89
all 25719
imp 25720 89
+ 1128 1
= 25722 15485
imp 25723 89
all 25724
imp 25725 89
+ 15485 8
= 25727 148
spec 25724 8 2560
+ 1128 18
= 25730 8440
+ 19930 1
= 25730 25732
= 25730 1
+ 5 15515
+ 1 25735
+ 562 128
+ 19930 13863
= 1 25738
= 25738 1
+ 25473 8440
+ 25475 24824
= 25742 1
+ 1 15515
+ 5 25744
spec 32 15515 20376
+ 282 8440
+ 5 25747
+ 599 24824
+ 17 25749
= 25750 25
= 25749 1
+ 1 15485
+ 5 1128
= 25754 8
spec 13590 127 13591
refl 25753
law 25757
subst 25755 15485 15515 25756 25758
+ 606 8
+ 5 3147
= 25760 25761
all 25762
spec 34 282 2560
spec 25763 1 25764
spec 13477 127 25765
subst 25752 25753 25744 25759 25766
refl 25748
law 25768
subst 25751 25747 25744 25767 25769
+ 25475 1
+ 17 3042
= 25771 25772
spec 20040 282 20041
spec 25773 8440 25774
subst 25743 25748 25745 25770 25775
subst 25743 25745 25736 25746 25776
+ 25473 128
+ 25475 13863
= 25779 25771
refl 25778
law 25781
subst 25780 128 8440 24896 25782
+ 1 13863
= 25738 25784
refl 25737
law 25786
subst 25785 562 25473 25575 25787
subst 25740 25778 25741 25783 25788
subst 25740 25741 25736 25777 25789
subst 25739 25737 25736 25790 25787
+ 15515 13
+ 142 599
+ 25793 13924
= 25794 1
+ 1 25473
+ 127 25796
+ 5 25475
+ 142 25798
= 25799 1
+ 127 25473
+ 1 25801
+ 142 25475
+ 5 25803
= 25804 8
+ 142 25
= 25806 25387
spec 20516 5 20517
spec 25807 282 25808
refl 25802
law 25810
subst 25805 25801 25735 25809 25811
spec 15524 25473 20524
subst 25800 25802 25736 25812 25813
+ 282 13
+ 127 25815
+ 599 13924
+ 142 25817
= 25818 143
= 25817 1
+ 1 562
+ 5 19930
= 25822 8
refl 25821
law 25824
subst 25823 562 25473 25575 25825
spec 13477 5 25765
subst 25820 25821 25796 25826 25827
refl 25816
law 25829
subst 25819 25815 25796 25828 25830
+ 25793 1
+ 142 3042
= 25832 25833
= 13992 20513
all 25835
spec 23 127 2560
spec 25836 282 25837
spec 25834 13 25838
subst 25795 25816 25797 25831 25839
subst 25795 25797 25736 25814 25840
+ 15515 8
+ 25793 18
= 25843 25832
refl 25842
law 25845
subst 25844 8 13 13946 25846
+ 1 18
= 25730 25848
refl 25727
law 25850
subst 25849 15485 15515 25756 25851
subst 25734 25842 25792 25847 25852
subst 25734 25792 25736 25841 25853
subst 25734 25736 25737 25791 25854
subst 25733 128 17 25464 25855
subst 25731 562 142 25454 25856
mp 25728 25729 25857
intro 25858
mp 25726 2560 25859
intro 25860
gen 25861
mp 131 2560 25862
intro 25863
dne 25864
mp 25721 2560 25865
intro 25866
gen 25867
mp 146 2560 25868
intro 25869
dne 25870
intro 25871
intro 25872
gen 25873
gen 25874
gen 25875
gen 25876
mp 160 25716 25877
intro 25878
= 15522 17
spec 5690 8 2560
+ 282 18
= 25882 1
= 25882 13
= 1 17702
subst 25885 13863 127 2560 17828
subst 2164 127 13863 25886 9846
+ 1 24824
+ 17702 5
= 1 25889
= 25889 1
+ 17991 5
= 25892 1
+ 5 8394
spec 32 142 20376
+ 17 562
= 25896 25
spec 13235 1 13236
refl 15523
law 25899
subst 25897 143 8394 25898 25900
+ 17991 1
+ 17 2001
= 25902 25903
spec 20040 142 20041
spec 25904 1 25905
subst 25893 15523 25894 25901 25906
subst 25893 25894 25888 25895 25907
= 25889 13
spec 13235 5 13236
refl 13981
law 25911
subst 25909 13863 24824 25910 25912
subst 25891 25408 25888 25908 25913
subst 25890 13981 25888 25914 25912
+ 142 13
+ 282 13924
= 25917 1
+ 5 17702
= 25919 8
refl 25784
law 25921
subst 25920 13863 24824 25910 25922
spec 13478 1 13479
spec 20515 5 25924
subst 25918 25784 25888 25923 25925
= 25882 2001
refl 15522
law 25928
subst 25927 8 13 13946 25929
subst 25883 25916 25888 25926 25930
subst 25883 25888 13981 25915 25931
subst 25884 13863 127 25887 25932
subst 25883 128 17 25464 25933
mp 25880 25881 25934
intro 25935
mp 5692 2560 25936
intro 25937
gen 25938
mp 131 2560 25939
intro 25940
dne 25941
mp 8138 2560 25942
intro 25943
gen 25944
mp 131 2560 25945
intro 25946
dne 25947
intro 25948
intro 25949
gen 25950
gen 25951
gen 25952
mp 141 25879 25953
intro 25954
= 6100 1
spec 121 0 2560
= 8447 1
subst 25958 5 1 2560 8999
mp 25956 25957 25959
intro 25960
intro 25961
gen 25962
gen 25963
mp 126 25955 25964
intro 25965
= 4042 208
spec 115 51 2560
= 1 6
subst 25969 208 319 6122 25205
subst 6098 319 208 25970 6095
mp 25967 25968 25971
intro 25972
gen 25973
mp 118 25966 25974
intro 25975
spec 110 1 2560
mp 3 25977 12198
intro 25978
gen 25979
mp 113 25976 25980
intro 25981
= 4131 1
spec 105 0 2560
mp 25983 25984 6104
intro 25985
gen 25986
mp 108 25982 25987
intro 25988
* 1 0
= 25990 0
spec 100 0 2560
mul0 1
law 25993
mp 25991 25992 25994
intro 25995
gen 25996
mp 103 25989 25997
intro 25998
spec 95 1 2560
mp 56 26000 6115
intro 26001
gen 26002
mp 98 25999 26003
intro 26004
spec 90 51 2560
mp 53 26006 6434
intro 26007
gen 26008
mp 93 26005 26009
intro 26010
* 69 208
* 17 236
= 26012 26013
imp 84 26014
all 26015
* 59 0
* 5 25990
= 26017 26018
ind 84
* 69 0
= 26021 1
= 8265 70
= 1 8303
refl 25990
law 26025
subst 26024 25990 0 25994 26026
refl 8303
law 26028
subst 26023 0 25990 26027 26029
= 1 8265
subst 26031 8303 0 8313 26029
subst 4286 8303 26018 26030 26032
mul0 59
law 26034
subst 26022 0 26018 26033 26035
mp 26019 26020 26036
* 436 6
= 26038 1
+ 82 69
* 436 5
+ 26041 436
= 26042 1
+ 83 69
+ 23115 436
= 26045 1
+ 59 5
* 17 26047
+ 69 17
* 127 26049
= 26050 341
= 1 24799
mulS 5 1
law 26053
refl 236
law 26055
subst 26052 236 26047 26054 26056
refl 26048
law 26058
subst 26051 26047 236 26057 26059
= 1 26050
* 127 1326
+ 23115 341
= 26062 26063
spec 20922 59 20923
spec 26064 5 26065
subst 26061 26048 26044 26066 26059
subst 26046 26048 26013 26060 26067
= 26042 22304
refl 26040
law 26070
subst 26069 82 83 2560 26071
subst 26043 26044 26013 26068 26072
mulS 69 1
law 26074
subst 26039 26040 26013 26073 26075
intro 26076
gen 26077
mp 26016 26037 26078
gen 26079
gen 26080
mp 87 26011 26081
intro 26082
* 13956 5
= 26084 1
* 1 18
* 5 13956
= 26087 1
+ 2052 64
+ 1825 3790
= 26090 1
+ 70 64
+ 163 3790
= 26093 2136
spec 66 1 2560
spec 65 5 26095
refl 26092
law 26097
subst 26094 64 59 26096 26098
= 26090 24872
spec 65 17 26095
refl 26089
law 26102
subst 26100 2052 70 26101 26103
subst 26091 26092 77 26099 26104
* 5 128
+ 1825 59
= 26106 26107
spec 73 17 6441
spec 26108 5 26109
subst 26088 26089 77 26105 26110
* 13956 1
* 1 13956
= 26112 26113
spec 66 18 2560
spec 26114 1 26115
subst 26085 26086 77 26111 26116
gen 26117
gen 26118
gen 26119
mp 81 26083 26120
intro 26121
* 17 24997
+ 69 235
= 26123 26124
imp 72 26125
all 26126
* 5 4131
+ 59 8303
= 26128 26129
ind 72
* 17 6100
= 26132 1
= 69 1
+ 59 0
+ 69 0
= 26136 1326
refl 26135
law 26138
subst 26137 0 8303 26032 26139
= 1 26136
add0 59
law 26142
subst 26141 26135 59 26143 26139
subst 26134 26135 26129 26140 26144
= 26132 70
refl 26128
law 26147
subst 26146 4131 1 6104 26148
subst 26133 59 26129 26145 26149
mp 26130 26131 26150
* 127 25012
= 26152 1
* 17 9
* 127 25010
= 26155 1
+ 68 17
* 127 18
+ 26158 127
= 26159 1
+ 71 17
+ 436 163
+ 26162 127
= 26163 1
+ 70 17
+ 69 26165
+ 163 127
+ 436 26167
= 26168 1529
mulS 17 1
law 26170
subst 24725 235 26165 26171 24727
refl 26166
law 26173
subst 26169 26165 235 26172 26174
+ 26162 1
+ 436 2136
= 26176 26177
+ 7493 1
+ 1560 8
= 26179 26180
all 26181
spec 23 69 2560
spec 26182 70 26183
spec 26178 17 26184
subst 26164 26166 26124 26175 26185
= 26159 8440
refl 26157
law 26188
subst 26187 68 71 2560 26189
subst 26160 26161 26124 26186 26190
mulS 17 8
law 26192
subst 26156 26157 26124 26191 26193
= 26152 341
refl 26123
law 26196
subst 26195 24997 9 25015 26197
subst 26153 26154 26124 26194 26198
intro 26199
gen 26200
mp 26127 26151 26201
gen 26202
gen 26203
mp 75 26122 26204
intro 26205
= 236 23875
imp 65 26207
all 26208
= 25990 48
ind 65
= 8303 1
subst 14604 48 0 14603 14606
subst 26212 0 48 26213 25994
mp 26210 26211 26214
= 24799 1
= 26049 1
+ 64 5
* 6 17
= 1 26219
spec 62 1 2560
spec 61 5 26221
refl 23875
law 26223
subst 26220 23875 26218 26222 26224
= 26049 42
refl 26047
law 26227
subst 26226 59 64 2560 26228
subst 26217 26218 23875 26225 26229
subst 26216 26047 23875 26230 26054
intro 26231
gen 26232
mp 26209 26215 26233
gen 26234
mp 67 26206 26235
intro 26236
* 6 208
+ 236 208
= 26238 26239
imp 61 26240
all 26241
+ 25990 0
= 23993 26243
ind 61
= 23997 1
+ 8303 0
= 1 26247
add0 25990
law 26249
refl 26243
law 26251
subst 26248 26243 25990 26250 26252
subst 4286 25990 26243 26253 26027
subst 26246 0 26243 26254 24001
mp 26244 26245 26255
* 183 6
= 26257 1
+ 12391 183
= 26259 1
+ 60 6
+ 69 5
+ 26262 183
= 26263 1
+ 60 5
s 26265
+ 26262 17
s 26267
= 26268 1
+ 26047 1
s 26270
+ 26049 5
s 26272
= 26273 1
+ 26047 208
+ 26049 6
= 26276 25229
refl 26275
law 26278
subst 26277 26047 236 26057 26279
= 1 26276
addS 26047 1
law 26282
subst 26281 26275 26271 26283 26279
subst 26274 26275 26239 26280 26284
= 26268 208
+ 26262 1
+ 1326 5
= 26287 26288
+ 532 1
+ 1529 5
= 26290 26291
all 26292
spec 29 59 2560
spec 26293 1 26294
spec 26289 5 26295
refl 26266
law 26297
subst 26286 26265 26270 26296 26298
subst 26269 26271 26239 26285 26299
addS 60 5
law 26301
subst 26264 26266 26239 26300 26302
= 26259 25233
subst 26304 58 60 2560 24117
subst 26260 26261 26239 26303 26305
mulS 6 1
law 26307
subst 26258 24115 26239 26306 26308
intro 26309
gen 26310
mp 26242 26256 26311
gen 26312
mp 63 26237 26313
intro 26314
* 51 208
= 26316 208
imp 56 26317
all 26318
* 51 0
= 26320 0
ind 56
mul0 51
law 26323
mp 26321 26322 26324
* 51 6
= 26326 1
+ 55 51
+ 248 51
= 26329 1
+ 55 0
s 26331
+ 248 0
s 26333
= 26334 1
subst 6114 55 1 2560 6117
= 26334 208
add0 55
law 26338
refl 26332
law 26340
subst 26337 26331 55 26339 26341
subst 26335 6084 208 26336 26342
addS 55 0
law 26344
subst 26330 26332 208 26343 26345
mulS 51 1
law 26347
subst 26327 26328 208 26346 26348
intro 26349
gen 26350
mp 26319 26325 26351
mp 57 26315 26352
intro 26353
= 6430 1
+ 25990 1
+ 8303 5
= 26357 1
= 26357 13
refl 26356
law 26360
subst 26359 25990 0 25994 26361
subst 26358 2 1 12198 26362
mulS 1 0
law 26364
subst 26355 26356 1 26363 26365
gen 26366
mp 54 26354 26367
intro 26368
* 0 208
= 26370 0
imp 49 26371
all 26372
= 2350 0
ind 49
mp 26374 26375 6587
= 8979 1
+ 48 0
+ 12200 0
= 26379 1
add0 48
law 26381
subst 26380 48 0 2560 26382
mulS 0 1
law 26384
subst 26377 26378 0 26383 26385
intro 26386
gen 26387
mp 26373 26376 26388
mp 50 26369 26389
intro 26390
= 128 25
imp 26392 4388
= 143 8
imp 26394 4392
all 26395
spec 40 17 2560
spec 26396 5 26397
spec 26393 1 26398
= 150 1
= 13486 1
spec 14 5 6094
subst 26401 13 8 26402 2560
subst 26400 42 8 26403 13521
mp 36 26399 26404
intro 26405
gen 26406
gen 26407
gen 26408
mp 47 26391 26409
intro 26410
+ 17 208
= 26412 24997
imp 26413 37
imp 38 26414
all 26415
= 6100 4131
imp 26417 119
ind 38
subst 25958 4131 1 6104 2560
subst 1576 6100 1 26420 25245
intro 26421
mp 26418 26419 26422
= 25281 9
inj 25 8
law 26425
+ 127 6
= 26427 1
subst 26428 24997 9 25015 2560
= 1 26427
addS 17 1
law 26431
refl 26412
law 26433
subst 26430 26412 25281 26432 26434
subst 25284 26412 9 26429 26435
mp 26424 26426 26436
mp 36 2560 26437
intro 26438
intro 26439
gen 26440
mp 26416 26423 26441
gen 26442
gen 26443
mp 41 26411 26444
intro 26445
+ 127 18
= 26447 1
+ 13956 5
= 26449 1
+ 13924 1
+ 14042 1
= 26452 20776
spec 20040 17 20041
spec 26453 1 26454
= 26449 13
spec 8441 5 8442
refl 19
law 26458
subst 26456 18 13924 26457 26459
subst 26450 26451 31 26455 26460
= 1 26449
+ 13956 1
= 26463 20775
spec 15541 5 15542
spec 26464 1 26465
subst 26462 19 20 26466 26459
subst 26448 19 31 26461 26467
gen 26468
gen 26469
gen 26470
mp 35 26446 26471
intro 26472
+ 17 13
+ 150 17
= 1 26475
spec 15541 1 15542
spec 20039 5 26477
refl 26
law 26479
subst 26476 26 26474 26478 26480
= 26447 128
refl 20
law 26483
subst 26482 8 13 13946 26484
subst 26448 26474 26 26481 26485
subst 26450 20 26 26486 26466
gen 26487
gen 26488
gen 26489
mp 30 26473 26490
intro 26491
+ 18 208
+ 17 24997
= 26493 26494
imp 21 26495
all 26496
+ 8 0
+ 5 4131
= 26498 26499
ind 21
+ 18 0
= 26502 1
= 18 25
= 1 6100
refl 4131
law 26506
subst 26505 4131 1 6104 26507
refl 8
law 26509
subst 26504 1 4131 26508 26510
add0 8
law 26512
subst 26503 8 26499 26511 26513
mp 26500 26501 26514
+ 13956 6
= 26516 1
s 19
s 26449
= 26519 1
s 20
s 26447
= 26522 1
+ 17 9
+ 127 25010
= 26525 128
refl 26524
law 26527
subst 26526 9 24997 25018 26528
= 1 26525
addS 17 8
law 26531
subst 26530 26524 26521 26532 26528
subst 26523 26524 26494 26529 26533
= 26519 208
refl 26518
law 26536
subst 26535 19 20 2560 26537
subst 26520 26521 26494 26534 26538
addS 18 1
law 26540
subst 26517 26518 26494 26539 26541
intro 26542
gen 26543
mp 26497 26515 26544
gen 26545
gen 26546
mp 24 26492 26547
intro 26548
= 24997 22483
imp 14 26550
all 26551
= 4131 2
ind 14
= 1 13982
refl 2
law 26556
subst 26555 2 1 12198 26557
subst 25956 1 2 26558 6104
mp 26553 26554 26559
s 13
= 1 22486
spec 11 1 2560
spec 10 5 26563
subst 26562 22483 26561 26564 22515
= 25010 208
refl 9
law 26567
subst 26566 8 13 2560 26568
subst 25011 26561 22483 26565 26569
subst 25241 9 22483 26570 25015
intro 26571
gen 26572
mp 26552 26560 26573
gen 26574
mp 16 26549 26575
intro 26576
+ 6 208
s 24997
= 26578 26579
imp 10 26580
all 26581
+ 208 0
= 26583 6099
ind 10
+ 6 0
= 26586 1
subst 25183 1 4131 26508 25205
add0 208
law 26589
subst 26587 208 6099 26588 26590
mp 26584 26585 26591
+ 183 6
= 26593 1
s 7
s 22489
= 26596 1
s 9
s 25010
= 26599 208
refl 26598
law 26601
subst 26600 9 24997 25018 26602
= 26596 208
refl 26595
law 26605
subst 26604 7 9 2560 26606
subst 26597 26598 26579 26603 26607
addS 6 1
law 26609
subst 26594 26595 26579 26608 26610
intro 26611
gen 26612
mp 26582 26592 26613
gen 26614
mp 12 26577 26615
intro 26616
+ 0 208
= 26618 208
imp 3 26619
all 26620
= 6582 0
ind 3
mp 26622 26623 6584
+ 0 6
= 26625 1
s 2
s 13982
= 26628 208
refl 26627
law 26630
subst 26629 2 1 2560 26631
addS 0 1
law 26633
subst 26626 26627 208 26632 26634
intro 26635
gen 26636
mp 26621 26624 26637
mp 4 26617 26638"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 8
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 14
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 6
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 10
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 10
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 3
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 4
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 11
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 11
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 5
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 2
theorem result19 : part19.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part19.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 1 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 8 result9
    (link Peanis.Theory.pa target part9.rest 14 result10
    (link Peanis.Theory.pa target part10.rest 6 result11
    (link Peanis.Theory.pa target part11.rest 10 result12
    (link Peanis.Theory.pa target part12.rest 10 result13
    (link Peanis.Theory.pa target part13.rest 3 result14
    (link Peanis.Theory.pa target part14.rest 4 result15
    (link Peanis.Theory.pa target part15.rest 11 result16
    (link Peanis.Theory.pa target part16.rest 11 result17
    (link Peanis.Theory.pa target part17.rest 5 result18
    (link Peanis.Theory.pa target part18.rest 2 result19 bodyOk))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)) → False) → (n2 = n1))) → False)) → False) → False)) → False)) → ((((∀ n1 : Nat, (((((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)) → False) → (n2 = n1))) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)))))))))))))) → (∃ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) ∧ (∃ n2 : Nat, ((n1 * n2) = n0))) ∧ (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) ∧ (∃ n3 : Nat, ((n2 * n3) = n0))) → (n2 = n1)))))) ∧ ((∃ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) ∧ (∃ n2 : Nat, ((n1 * n2) = n0))) ∧ (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) ∧ (∃ n3 : Nat, ((n2 * n3) = n0))) → (n2 = n1))))) → (∃ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0))))))))))))))))) :=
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
