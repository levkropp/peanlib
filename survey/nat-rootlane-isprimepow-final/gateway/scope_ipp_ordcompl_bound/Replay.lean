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
z
s 1
= 0 2
bot
imp 3 4
s 2
v n0
+ 6 7
= 8 0
imp 9 4
all 10
imp 11 4
* 0 7
v n2
= 13 14
imp 15 4
all 16
imp 17 4
= 7 2
imp 19 4
= 7 0
imp 20 21
imp 18 22
all 23
imp 24 4
imp 12 25
imp 26 4
v n4
= 8 28
imp 29 4
all 30
imp 31 4
v n5
= 13 33
imp 34 4
all 35
imp 36 4
= 7 28
imp 20 38
imp 37 39
all 40
imp 41 4
imp 32 42
imp 43 4
+ 33 7
= 45 2
imp 46 4
all 47
imp 48 4
v n3
= 50 1
imp 49 51
= 33 1
imp 53 51
* 2 0
s 55
= 8 56
imp 57 4
all 58
imp 59 4
* 7 56
+ 61 2
= 14 62
imp 63 4
all 64
imp 65 4
imp 66 4
imp 60 67
imp 68 4
s 14
+ 70 7
v n9
= 71 72
imp 73 4
all 74
imp 75 4
s 0
+ 77 7
* 70 50
s 79
= 78 80
imp 81 4
all 82
imp 83 4
* 7 80
+ 85 0
= 28 86
imp 87 4
all 88
imp 89 4
imp 90 4
imp 84 91
imp 92 4
v n10
* 0 94
s 95
+ 96 7
s 70
* 98 50
s 99
= 97 100
imp 101 4
all 102
imp 103 4
* 7 100
+ 105 95
= 28 106
imp 107 4
all 108
imp 109 4
imp 110 4
imp 104 111
imp 112 4
imp 93 113
imp 76 114
all 115
all 116
s 50
+ 118 7
v n7
s 120
* 121 0
s 122
= 119 123
imp 124 4
all 125
imp 126 4
* 7 123
+ 128 50
= 14 129
imp 130 4
all 131
imp 132 4
imp 133 4
imp 127 134
imp 135 4
imp 136 4
imp 117 137
imp 138 4
imp 139 4
imp 69 140
imp 141 4
imp 142 4
all 143
imp 144 4
imp 145 4
all 146
imp 147 4
* 7 0
v n6
= 149 150
imp 151 4
imp 148 152
imp 153 4
imp 154 4
all 155
imp 156 4
= 8 33
imp 158 4
all 159
imp 160 4
imp 53 4
* 33 7
= 163 0
imp 164 4
all 165
imp 166 4
imp 167 4
imp 162 168
imp 161 169
imp 170 4
imp 157 171
imp 172 4
imp 173 4
imp 54 174
imp 175 4
imp 176 4
imp 52 177
imp 178 4
imp 179 4
all 180
imp 181 4
imp 44 182
imp 44 4
= 14 1
imp 184 185
imp 186 4
imp 183 187
imp 188 4
= 71 120
imp 190 4
all 191
imp 192 4
v n8
* 0 194
s 195
+ 196 7
= 197 100
imp 198 4
all 199
imp 200 4
+ 105 195
= 28 202
imp 203 4
all 204
imp 205 4
imp 206 4
imp 201 207
imp 208 4
imp 93 209
imp 193 210
all 211
all 212
s 28
+ 214 7
s 33
* 216 0
s 217
= 215 218
imp 219 4
all 220
imp 221 4
* 7 218
+ 223 28
= 14 224
imp 225 4
all 226
imp 227 4
imp 228 4
imp 222 229
imp 230 4
imp 231 4
imp 213 232
imp 233 4
imp 234 4
imp 69 235
imp 236 4
imp 237 4
all 238
imp 239 4
imp 240 4
all 241
imp 242 4
= 0 1
= 7 1
imp 244 245
+ 2 7
= 247 14
imp 248 4
all 249
imp 250 4
= 78 50
imp 252 4
all 253
imp 254 4
* 14 0
+ 256 7
= 257 33
imp 258 4
imp 255 259
imp 260 4
imp 261 4
all 262
imp 263 4
imp 251 264
imp 265 4
imp 246 266
imp 267 4
imp 268 19
imp 243 269
imp 189 270
all 271
all 272
all 273
+ 0 7
= 275 14
imp 276 4
all 277
imp 278 4
imp 274 279
imp 27 280
imp 5 281
all 282
all 283"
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
= 55 5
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
imp 178 113
all 221
all 222
s 51
+ 224 1
* 51 5
s 226
= 225 227
imp 228 89
all 229
imp 230 89
* 1 227
+ 232 51
= 17 233
imp 234 89
all 235
imp 236 89
imp 237 89
imp 231 238
imp 239 89
= 174 0
imp 241 89
all 242
imp 243 89
* 173 117
s 245
= 7 246
imp 247 89
all 248
imp 249 89
* 1 246
+ 251 5
= 132 252
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
v n5
* 5 260
s 261
+ 262 1
s 173
* 264 117
s 265
= 263 266
imp 267 89
all 268
imp 269 89
* 1 266
+ 271 261
= 132 272
imp 273 89
all 274
imp 275 89
imp 276 89
imp 270 277
imp 278 89
imp 259 279
imp 244 280
all 281
all 282
imp 240 89
imp 283 284
imp 285 89
imp 286 89
imp 240 287
imp 288 89
imp 289 89
all 290
imp 291 89
imp 292 89
all 293
imp 294 89
all 295
s 132
+ 297 1
= 298 117
imp 299 89
all 300
imp 301 89
+ 51 1
= 303 17
imp 304 89
all 305
imp 306 89
s 151
+ 308 1
= 309 153
imp 310 89
all 311
imp 312 89
imp 113 313
imp 307 314
imp 302 315
all 316
all 317
all 318
all 319
= 7 17
imp 321 89
all 322
imp 323 89
imp 205 324
all 325
all 326
= 303 6
imp 328 89
all 329
imp 330 89
all 331
= 303 5
imp 333 89
all 334
imp 335 89
= 303 69
imp 337 89
all 338
imp 339 89
imp 336 340
imp 307 341
all 342
all 343
* 117 1
= 345 17
imp 346 89
all 347
imp 348 89
= 345 69
imp 350 89
all 351
imp 352 89
imp 349 353
all 354
all 355
all 356
= 25 69
imp 358 89
all 359
imp 360 89
imp 336 361
all 362
all 363
= 8 117
imp 365 89
all 366
imp 367 89
= 59 17
imp 369 89
all 370
imp 371 89
imp 368 372
imp 336 373
all 374
imp 126 89
imp 375 376
imp 377 89
imp 378 89
imp 336 379
imp 380 89
imp 381 89
all 382
imp 383 89
all 384
all 385
s 117
= 7 387
imp 388 89
all 389
imp 390 89
* 387 1
+ 392 5
= 393 17
imp 394 89
all 395
imp 396 89
imp 397 89
imp 391 398
imp 399 89
imp 400 89
all 401
imp 402 89
all 403
all 404
* 246 1
+ 406 5
= 407 132
imp 408 89
all 409
imp 410 89
imp 411 89
imp 250 412
imp 413 89
imp 414 259
all 415
all 416
all 417
all 418
imp 259 89
all 420
imp 421 89
all 422
all 423
all 424
imp 336 202
all 426
* 5 5
* 5 428
s 429
= 58 430
imp 431 89
all 432
imp 433 89
imp 336 434
all 435
* 117 17
* 437 59
* 153 70
= 438 439
all 440
all 441
all 442
all 443
= 303 132
imp 445 89
all 446
imp 447 89
= 8 132
imp 449 89
all 450
imp 451 89
= 59 260
imp 453 89
all 454
imp 455 89
imp 452 456
imp 336 457
all 458
= 25 117
imp 460 89
all 461
imp 462 89
* 173 260
s 464
* 465 5
* 387 260
s 467
* 468 1
s 469
= 466 470
imp 471 89
all 472
imp 473 89
imp 474 89
all 475
imp 476 89
imp 324 477
imp 463 478
imp 459 479
imp 448 480
all 481
all 482
all 483
all 484
s 70
* 5 486
+ 487 1
* 17 488
s 489
s 69
* 491 486
= 490 492
all 493
all 494
all 495
= 59 117
imp 497 89
all 498
imp 499 89
imp 209 500
imp 336 501
all 502
= 7 117
imp 504 89
all 505
imp 506 89
* 6 132
s 508
* 509 1
* 387 132
s 511
* 512 17
s 513
= 510 514
imp 515 89
all 516
imp 517 89
imp 507 518
all 519
imp 520 89
all 521
imp 522 89
imp 503 523
imp 307 524
all 525
all 526
s 392
+ 437 5
* 528 529
+ 17 530
* 1 529
+ 532 17
* 533 387
+ 534 5
= 531 535
all 536
all 537
all 538
all 539
= 174 512
imp 541 89
all 542
imp 543 89
* 1 512
+ 545 17
= 260 546
imp 547 89
all 548
imp 549 89
imp 550 89
imp 544 551
imp 552 89
* 512 1
= 554 5
imp 555 89
all 556
imp 557 89
+ 260 5
= 559 546
imp 560 89
all 561
imp 562 89
imp 563 89
imp 544 564
imp 565 89
imp 558 566
imp 553 567
all 568
all 569
all 570
all 571
all 572
= 303 117
imp 574 89
all 575
imp 576 89
= 59 132
imp 578 89
all 579
imp 580 89
imp 368 581
imp 336 582
all 583
= 5 546
imp 585 89
all 586
imp 587 89
imp 588 89
imp 544 589
imp 590 89
= 174 260
imp 592 89
all 593
imp 594 89
v n6
* 173 596
s 597
= 7 598
imp 599 89
all 600
imp 601 89
v n7
* 1 598
+ 604 5
= 603 605
imp 606 89
all 607
imp 608 89
imp 609 89
imp 602 610
imp 611 89
= 117 605
imp 613 89
all 614
imp 615 89
imp 616 89
imp 602 617
imp 618 89
imp 612 619
imp 595 620
all 621
all 622
imp 623 89
imp 591 624
imp 625 89
imp 626 89
all 627
imp 628 89
imp 368 629
imp 584 630
imp 577 631
all 632
all 633
all 634
all 635
imp 259 452
all 637
all 638
all 639
all 640
s 260
= 298 642
imp 643 89
all 644
imp 645 89
* 297 5
+ 647 117
= 648 260
* 297 1
+ 650 17
= 651 260
imp 652 209
imp 649 653
imp 646 654
all 655
all 656
all 657
all 658
all 659
all 660
= 174 387
imp 662 89
all 663
imp 664 89
+ 392 17
= 666 132
imp 667 89
all 668
imp 669 89
imp 670 89
imp 665 671
imp 672 89
= 393 132
imp 674 89
all 675
imp 676 89
imp 677 89
imp 391 678
imp 679 89
imp 680 109
imp 673 681
all 682
all 683
all 684
all 685
imp 259 414
all 687
all 688
all 689
all 690
= 7 512
imp 692 89
all 693
imp 694 89
+ 545 5
= 260 696
imp 697 89
all 698
imp 699 89
imp 700 89
imp 695 701
imp 702 89
imp 703 109
imp 553 704
all 705
all 706
all 707
all 708
all 709
= 133 5
imp 711 89
all 712
imp 713 89
* 173 132
s 715
= 7 716
imp 717 89
all 718
imp 719 89
* 1 716
+ 721 5
= 117 722
imp 723 89
all 724
imp 725 89
imp 726 89
imp 720 727
imp 728 89
imp 612 729
imp 595 730
all 731
all 732
imp 733 89
all 734
imp 735 89
imp 714 736
imp 375 737
imp 336 738
all 739
all 740
all 741
all 742
+ 387 1
s 647
= 744 745
imp 746 89
all 747
imp 748 89
* 1 745
+ 750 117
= 17 751
imp 752 89
all 753
imp 754 89
imp 755 89
imp 749 756
imp 757 89
= 174 596
imp 759 89
all 760
imp 761 89
* 173 603
s 763
= 7 764
imp 765 89
all 766
imp 767 89
v n8
* 1 764
+ 770 5
= 769 771
imp 772 89
all 773
imp 774 89
imp 775 89
imp 768 776
imp 777 89
imp 778 259
imp 762 779
all 780
all 781
imp 782 89
imp 758 783
imp 784 89
imp 785 89
all 786
imp 787 89
imp 788 89
all 789
imp 790 89
all 791
all 792
all 793
all 794
* 173 769
s 796
= 7 797
imp 798 89
all 799
imp 800 89
v n9
* 1 797
+ 803 5
= 802 804
imp 805 89
all 806
imp 807 89
imp 808 89
imp 801 809
imp 810 89
imp 811 612
imp 595 812
all 813
all 814
= 174 117
imp 816 89
all 817
imp 818 89
= 260 722
imp 820 89
all 821
imp 822 89
imp 823 89
imp 720 824
imp 825 89
imp 826 612
imp 819 827
imp 815 828
all 829
all 830
all 831
all 832
all 833
all 834
all 835
* 5 603
s 837
+ 838 1
= 839 266
imp 840 89
all 841
imp 842 89
+ 271 837
= 132 844
imp 845 89
all 846
imp 847 89
imp 848 89
imp 843 849
imp 850 89
imp 259 851
imp 762 852
all 853
all 854
imp 758 89
imp 855 856
imp 857 89
imp 858 89
imp 240 859
imp 860 89
imp 861 89
all 862
imp 863 89
imp 864 89
all 865
imp 866 89
s 596
= 174 868
imp 869 89
all 870
imp 871 89
imp 872 852
all 873
all 874
* 117 260
s 876
+ 877 1
s 297
* 879 5
s 880
= 878 881
imp 882 89
all 883
imp 884 89
* 1 881
+ 886 876
= 17 887
imp 888 89
all 889
imp 890 89
imp 891 89
imp 885 892
imp 893 89
imp 894 89
imp 875 895
imp 896 89
imp 897 89
imp 240 898
imp 899 89
imp 900 89
all 901
imp 902 89
imp 903 89
all 904
imp 905 89
imp 867 906
all 907
all 908
all 909
= 133 51
imp 911 89
all 912
imp 913 89
= 5 0
imp 914 915
= 17 0
imp 917 915
= 174 603
imp 919 89
all 920
imp 921 89
* 5 802
s 923
+ 924 1
= 925 266
imp 926 89
all 927
imp 928 89
+ 271 923
= 132 930
imp 931 89
all 932
imp 933 89
imp 934 89
imp 929 935
imp 936 89
imp 259 937
imp 922 938
all 939
all 940
* 642 5
s 942
= 744 943
imp 944 89
all 945
imp 946 89
* 1 943
+ 948 117
= 17 949
imp 950 89
all 951
imp 952 89
imp 953 89
imp 947 954
imp 955 89
imp 956 89
imp 941 957
imp 958 89
imp 959 89
imp 240 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 965 89
all 966
imp 967 89
= 64 117
imp 969 89
imp 968 970
imp 971 89
imp 972 89
all 973
imp 974 89
= 225 132
imp 976 89
all 977
imp 978 89
imp 917 89
* 132 1
= 981 5
imp 982 89
all 983
imp 984 89
imp 985 89
imp 980 986
imp 979 987
imp 988 89
imp 975 989
imp 990 89
imp 991 89
imp 918 992
imp 993 89
imp 994 89
imp 916 995
imp 996 89
imp 997 89
all 998
imp 999 89
imp 1000 89
all 1001
imp 1002 89
all 1003
all 1004
= 225 17
imp 1006 89
all 1007
imp 1008 89
= 1 51
imp 1010 89
= 1 17
imp 1011 1012
imp 500 1013
all 1014
imp 1015 89
imp 1009 1016
imp 1017 89
= 118 51
imp 1019 89
all 1020
imp 1021 89
imp 1022 915
= 117 0
imp 1024 915
* 5 769
s 1026
+ 1027 1
= 1028 266
imp 1029 89
all 1030
imp 1031 89
+ 271 1026
= 132 1033
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
imp 1032 1038
imp 1039 89
imp 259 1040
imp 922 1041
all 1042
all 1043
imp 1044 957
imp 1045 89
imp 1046 89
imp 240 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
= 64 132
imp 1056 89
imp 1055 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
= 225 117
imp 1063 89
all 1064
imp 1065 89
imp 1024 89
= 345 5
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
imp 1067 1072
imp 1066 1073
imp 1074 89
imp 1062 1075
imp 1076 89
imp 1077 89
imp 1025 1078
imp 1079 89
imp 1080 89
imp 1023 1081
imp 1082 89
imp 1083 89
all 1084
imp 1085 89
imp 1018 1086
imp 1018 89
imp 1088 196
imp 1089 89
imp 1087 1090
imp 1091 89
imp 1092 89
all 1093
imp 1094 89
all 1095
all 1096
imp 867 89
all 1098
imp 1099 89
all 1100
all 1101
+ 69 1
= 1103 117
imp 1104 89
imp 507 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
imp 336 1113
all 1114
all 1115
= 7 132
imp 1117 89
all 1118
imp 1119 89
+ 437 1
= 1121 132
imp 1122 89
imp 1120 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
imp 577 1128
imp 1129 89
imp 918 1130
imp 1131 89
imp 1107 1132
all 1133
all 1134
all 1135
all 1136
imp 915 196
imp 307 1110
imp 1139 89
imp 1138 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
all 1145
all 1146
= 744 881
imp 1148 89
all 1149
imp 1150 89
+ 886 117
= 17 1152
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
imp 1151 1157
imp 1158 89
imp 1159 89
imp 875 1160
imp 1161 89
imp 1162 89
imp 240 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
* 1 117
= 5 1172
imp 1173 89
imp 1055 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
imp 1171 1179
all 1180
all 1181
all 1182
* 5 596
s 1184
+ 1185 1
= 1186 266
imp 1187 89
all 1188
imp 1189 89
+ 271 1184
= 132 1191
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 1190 1196
imp 1197 89
imp 259 1198
imp 244 1199
all 1200
all 1201
= 744 227
imp 1203 89
all 1204
imp 1205 89
+ 232 117
= 17 1207
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
imp 1206 1212
imp 1213 89
imp 1214 89
imp 1202 1215
imp 1216 89
imp 1217 89
imp 240 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
all 1224
imp 1225 89
imp 1226 1010
all 1227
all 1228
= 298 943
imp 1230 89
all 1231
imp 1232 89
+ 948 132
= 17 1234
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
imp 1233 1239
imp 1240 89
imp 1241 89
imp 1044 1242
imp 1243 89
imp 1244 89
imp 240 1245
imp 1246 89
imp 1247 89
all 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 1055 109
imp 1253 1254
all 1255
all 1256
all 1257
all 1258
= 174 51
imp 1260 89
all 1261
imp 1262 89
imp 1263 280
all 1264
all 1265
* 224 5
s 1267
= 744 1268
imp 1269 89
all 1270
imp 1271 89
* 1 1268
+ 1273 117
= 17 1274
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
imp 1272 1279
imp 1280 89
imp 1281 89
imp 1266 1282
imp 1283 89
imp 1284 89
imp 240 1285
imp 1286 89
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
all 1293
= 1121 5
imp 1295 89
all 1296
imp 1297 89
imp 867 1298
all 1299
all 1300
imp 1011 1301
all 1302
= 1 117
imp 1011 1304
imp 581 1305
all 1306
imp 1307 89
imp 1066 1308
imp 1309 89
imp 126 205
imp 1311 89
imp 867 1312
imp 307 1313
imp 1310 1314
all 1315
all 1316
all 1317
+ 260 1
= 1319 51
imp 1320 89
all 1321
imp 1322 89
imp 1323 917
imp 1024 917
= 174 769
imp 1326 89
all 1327
imp 1328 89
v n10
* 5 1330
s 1331
+ 1332 1
= 1333 266
imp 1334 89
all 1335
imp 1336 89
+ 271 1331
= 132 1338
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
imp 1337 1343
imp 1344 89
imp 259 1345
imp 1329 1346
all 1347
all 1348
* 868 5
s 1350
= 744 1351
imp 1352 89
all 1353
imp 1354 89
* 1 1351
+ 1356 117
= 17 1357
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
imp 1355 1362
imp 1363 89
imp 1364 89
imp 1349 1365
imp 1366 89
imp 1367 89
imp 240 1368
imp 1369 89
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
* 1 17
= 1377 132
imp 1378 89
imp 1376 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
= 225 260
imp 1385 89
all 1386
imp 1387 89
* 260 1
= 1389 17
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
imp 1067 1394
imp 1388 1395
imp 1396 89
imp 1384 1397
imp 1398 89
imp 1399 89
imp 1325 1400
imp 1401 89
imp 1402 89
imp 1324 1403
imp 1404 89
imp 968 969
imp 1405 1406
all 1407
all 1408
all 1409
all 1410
all 1411
imp 914 917
= 132 0
imp 1414 917
imp 1329 938
all 1416
all 1417
imp 1418 1365
imp 1419 89
imp 1420 89
imp 240 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
= 64 260
imp 1430 89
imp 1429 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
imp 1414 89
imp 1437 986
imp 979 1438
imp 1439 89
imp 1436 1440
imp 1441 89
imp 1442 89
imp 1415 1443
imp 1444 89
imp 1445 89
imp 1413 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
imp 1310 1451
imp 1310 89
imp 1453 915
imp 1454 89
imp 1452 1455
imp 1456 89
imp 867 581
imp 1457 1458
all 1459
all 1460
all 1461
all 1462
= 744 260
imp 1464 89
all 1465
imp 1466 89
* 132 117
+ 1468 17
= 1469 260
imp 1470 89
imp 1467 1471
imp 1472 89
= 7 260
imp 1474 89
all 1475
imp 1476 89
* 132 5
+ 1478 1
= 1479 260
imp 1480 89
imp 1477 1481
imp 1482 89
= 117 5
= 17 1
imp 1485 89
imp 1484 1486
imp 1487 89
imp 1483 1488
imp 1473 1489
all 1490
all 1491
all 1492
all 1493
all 1494
all 1495
imp 917 196
+ 153 1
= 1498 132
imp 1499 89
imp 1120 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
imp 577 1505
imp 1506 89
imp 1497 1507
imp 1508 89
imp 1509 109
imp 1132 1510
all 1511
all 1512
all 1513
all 1514
imp 867 336
all 1516
all 1517
imp 336 1518
all 1519
imp 1457 1516
all 1521
all 1522
all 1523
all 1524
= 1 132
imp 1011 1526
imp 456 1527
all 1528
imp 1529 89
imp 979 1530
imp 1531 89
imp 1323 1024
= 260 0
imp 1534 1024
= 174 802
imp 1536 89
all 1537
imp 1538 89
imp 1539 1346
all 1540
all 1541
s 603
* 1543 5
s 1544
= 744 1545
imp 1546 89
all 1547
imp 1548 89
* 1 1545
+ 1550 117
= 17 1551
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
imp 1549 1556
imp 1557 89
imp 1558 89
imp 1542 1559
imp 1560 89
imp 1561 89
imp 240 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
= 64 596
imp 1571 89
imp 1570 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
imp 1534 89
= 1389 5
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 1578 1583
imp 1388 1584
imp 1585 89
imp 1577 1586
imp 1587 89
imp 1588 89
imp 1535 1589
imp 1590 89
imp 1591 89
imp 1533 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
imp 1532 1597
imp 1532 89
imp 1599 917
imp 1600 89
imp 1598 1601
imp 1602 89
= 1103 260
imp 1604 89
imp 507 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 307 1610
imp 1611 89
imp 1138 1612
imp 1613 89
imp 1614 578
imp 1253 1615
imp 1603 1616
all 1617
all 1618
all 1619
all 1620
all 1621
imp 1414 915
imp 1055 1431
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
imp 1437 1072
imp 1066 1629
imp 1630 89
imp 1628 1631
imp 1632 89
imp 1633 89
imp 1623 1634
imp 1635 89
imp 1636 89
imp 1023 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1018 1642
imp 1643 1090
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
hyp
spec 1096 5 1649
spec 1648 1 1650
imp 762 1041
all 1652
all 1653
imp 1654 856
imp 1655 89
imp 1656 89
imp 240 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
spec 1101 5 1649
spec 1668 1 1669
= 118 132
imp 1671 89
all 1672
imp 1673 89
imp 1614 89
all 1675
= 1103 596
imp 1677 89
imp 507 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 307 1683
imp 1684 89
imp 1138 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
spec 1146 117 1649
spec 1690 1 1691
= 133 260
imp 1693 89
all 1694
imp 1695 89
= 118 260
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
imp 1696 1701
+ 1543 1
= 1703 943
imp 1704 89
all 1705
imp 1706 89
+ 948 603
= 17 1708
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
imp 1707 1713
imp 1714 89
imp 1715 89
imp 1044 1716
imp 1717 89
imp 1718 89
imp 240 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
= 59 596
imp 1728 89
all 1729
imp 1730 89
= 1 260
imp 1011 1732
imp 1731 1733
all 1734
imp 1735 89
imp 1388 1736
imp 1737 89
= 1319 5
imp 1739 89
all 1740
imp 1741 89
imp 714 89
imp 1742 1743
imp 1744 89
imp 1429 1745
imp 448 1746
imp 1738 1747
= 225 596
imp 1749 89
all 1750
imp 1751 89
= 59 603
imp 1753 89
all 1754
imp 1755 89
= 1 596
imp 1011 1757
imp 1756 1758
all 1759
imp 1760 89
imp 1752 1761
imp 1762 89
imp 762 1346
all 1764
all 1765
imp 1766 856
imp 1767 89
imp 1768 89
imp 240 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
+ 596 1
= 1778 5
imp 1779 89
all 1780
imp 1781 89
imp 1782 205
imp 1783 89
imp 1777 1784
imp 307 1785
imp 1763 1786
all 1787
spec 1317 117 1649
spec 1788 17 1789
spec 1748 132 1790
mp 1532 1791 1649
= 0 17
imp 1793 89
= 2 117
imp 1795 89
all 1796
imp 1797 89
= 0 1
imp 1799 89
imp 1800 336
imp 102 1801
spec 215 0 1649
spec 1802 17 1803
spec 102 17 1649
mp 1798 1804 1805
= 132 51
imp 244 1041
all 1808
all 1809
= 1703 227
imp 1811 89
all 1812
imp 1813 89
+ 232 603
= 17 1815
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
imp 1814 1820
imp 1821 89
imp 1822 89
imp 1810 1823
imp 1824 89
imp 1825 89
imp 240 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 244 938
all 1835
all 1836
imp 1837 1215
imp 1838 89
imp 1839 89
imp 240 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
imp 1848 1010
spec 1228 117 1649
spec 1849 132 1850
imp 595 938
all 1852
all 1853
s 769
+ 1855 1
* 387 5
s 1857
= 1856 1858
imp 1859 89
all 1860
imp 1861 89
* 1 1858
+ 1863 769
= 17 1864
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
imp 1862 1869
imp 1870 89
imp 1871 89
imp 1854 1872
imp 1873 89
imp 1874 89
imp 240 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
= 1778 51
imp 1884 89
all 1885
imp 1886 89
imp 1887 1414
= 596 0
imp 1889 1414
= 174 1330
imp 1891 89
all 1892
imp 1893 89
v n11
* 5 1895
s 1896
+ 1897 1
= 1898 266
imp 1899 89
all 1900
imp 1901 89
+ 271 1896
= 132 1903
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
imp 1902 1908
imp 1909 89
imp 259 1910
imp 1894 1911
all 1912
all 1913
* 1855 5
s 1915
= 744 1916
imp 1917 89
all 1918
imp 1919 89
* 1 1916
+ 1921 117
= 17 1922
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
imp 1920 1927
imp 1928 89
imp 1929 89
imp 1914 1930
imp 1931 89
imp 1932 89
imp 240 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
= 64 603
imp 1942 89
imp 1941 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1889 89
* 596 1
= 1950 5
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
imp 1949 1955
imp 1752 1956
imp 1957 89
imp 1948 1958
imp 1959 89
imp 1960 89
imp 1890 1961
imp 1962 89
imp 1963 89
imp 1888 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1738 1969
imp 1738 89
imp 1971 1024
imp 1972 89
imp 1970 1973
imp 1974 89
+ 642 1
= 1976 1351
imp 1977 89
all 1978
imp 1979 89
+ 1356 260
= 17 1981
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
imp 1980 1986
imp 1987 89
imp 1988 89
imp 1418 1989
imp 1990 89
imp 1991 89
imp 240 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
= 1498 596
imp 2001 89
imp 1120 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 577 2007
imp 2008 89
imp 1497 2009
imp 2010 89
= 70 260
imp 2011 2012
imp 2000 2013
imp 1975 2014
+ 603 1
= 2016 51
imp 2017 89
all 2018
imp 2019 89
imp 2020 1534
= 603 0
imp 2022 1534
= 174 1895
imp 2024 89
all 2025
imp 2026 89
v n12
* 5 2028
s 2029
+ 2030 1
= 2031 266
imp 2032 89
all 2033
imp 2034 89
+ 271 2029
= 132 2036
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
imp 2035 2041
imp 2042 89
imp 259 2043
imp 2027 2044
all 2045
all 2046
s 802
* 2048 5
s 2049
= 744 2050
imp 2051 89
all 2052
imp 2053 89
* 1 2050
+ 2055 117
= 17 2056
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
imp 2054 2061
imp 2062 89
imp 2063 89
imp 2047 2064
imp 2065 89
imp 2066 89
imp 240 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
= 64 769
imp 2076 89
imp 2075 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
= 225 603
imp 2083 89
all 2084
imp 2085 89
imp 2022 89
* 603 1
= 2088 5
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
imp 2087 2093
imp 2086 2094
imp 2095 89
imp 2082 2096
imp 2097 89
imp 2098 89
imp 2023 2099
imp 2100 89
imp 2101 89
imp 2021 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 1763 2107
imp 1763 89
imp 2109 1414
imp 2110 89
imp 2108 2111
imp 2112 89
= 298 1545
imp 2114 89
all 2115
imp 2116 89
+ 1550 132
= 17 2118
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
imp 2117 2123
imp 2124 89
imp 2125 89
imp 1542 2126
imp 2127 89
imp 2128 89
imp 240 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
= 1103 603
imp 2138 89
imp 507 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 307 2144
imp 2145 89
imp 1138 2146
imp 2147 89
imp 2148 1728
imp 2137 2149
imp 2113 2150
all 2151
= 59 769
imp 2153 89
all 2154
imp 2155 89
= 1 603
imp 1011 2157
imp 2156 2158
all 2159
imp 2160 89
imp 2086 2161
imp 2162 89
+ 769 1
= 2164 51
imp 2165 89
all 2166
imp 2167 89
imp 2168 1024
= 769 0
imp 2170 1024
v n13
* 5 2172
s 2173
+ 2174 1
= 2175 266
imp 2176 89
all 2177
imp 2178 89
+ 271 2173
= 132 2180
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
imp 2179 2185
imp 2186 89
imp 259 2187
imp 1539 2188
all 2189
all 2190
imp 2191 1559
imp 2192 89
imp 2193 89
imp 240 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
= 64 802
imp 2203 89
imp 2202 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
= 225 769
imp 2210 89
all 2211
imp 2212 89
imp 2170 89
* 769 1
= 2215 5
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
imp 2214 2220
imp 2213 2221
imp 2222 89
imp 2209 2223
imp 2224 89
imp 2225 89
imp 2171 2226
imp 2227 89
imp 2228 89
imp 2169 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2163 2234
imp 2163 89
imp 2236 917
imp 2237 89
imp 2235 2238
imp 2239 89
imp 922 1911
all 2241
all 2242
imp 2243 1242
imp 2244 89
imp 2245 89
imp 240 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
= 1103 769
imp 2255 89
imp 507 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 307 2261
imp 2262 89
imp 1138 2263
imp 2264 89
imp 2265 1753
imp 2254 2266
imp 2240 2267
all 2268
all 2269
= 802 0
imp 2271 1024
= 64 1330
imp 2273 89
imp 1570 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2271 89
imp 2280 1583
imp 1388 2281
imp 2282 89
imp 2279 2283
imp 2284 89
imp 2285 89
imp 2272 2286
imp 2287 89
imp 2288 89
imp 1533 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 1532 2294
imp 2295 1601
imp 2296 89
= 1103 802
imp 2298 89
imp 507 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 307 2304
imp 2305 89
imp 1138 2306
imp 2307 89
imp 2308 2153
imp 1253 2309
imp 2297 2310
all 2311
all 2312
all 2313
spec 1621 132 1649
spec 2314 117 2315
spec 2270 17 2316
spec 2152 5 2317
spec 2015 1 2318
mp 1603 2319 1649
mp 1253 2320 1649
mp 1614 2321 1649
= 17 70
= 1 5
refl 1
law 2325
subst 2324 1 51 1649 2326
* 17 51
= 1 2328
* 5 51
spec 53 5 1649
refl 2330
law 2332
subst 2329 2330 5 2331 2333
subst 2323 51 1 2327 2334
subst 1485 59 132 2322 2335
subst 1429 5 132 2336 1649
subst 1883 17 0 1649 2337
mp 1834 1851 2338
mp 1807 1649 2339
intro 2340
refl 0
law 2342
subst 196 0 17 1649 2343
mp 917 2341 2344
intro 2345
mp 1794 1806 2346
mp 577 1792 2347
mp 1727 2348 2337
mp 1696 1649 1649
intro 2350
intro 2351
mp 1702 2349 2352
intro 2353
dne 2354
intro 2355
imp 2011 1010
imp 2000 2357
imp 1975 2358
imp 2148 1010
imp 2137 2360
imp 2113 2361
all 2362
imp 2265 1010
imp 2254 2364
imp 2240 2365
all 2366
all 2367
spec 2368 17 1649
spec 2363 5 2369
spec 2359 1 2370
mp 1603 2371 1649
mp 1253 2372 1649
mp 1614 2373 1649
mp 1010 2356 2374
mp 1696 1649 2375
intro 2376
gen 2377
mp 1676 1692 2378
intro 2379
dne 2380
mp 1674 1649 2381
intro 2382
gen 2383
mp 1099 1670 2384
intro 2385
dne 2386
mp 463 1649 2387
intro 2388
gen 2389
mp 1094 1651 2390
intro 2391
dne 2392
intro 2393
intro 2394
intro 2395
gen 2396
gen 2397
intro 2398
imp 2012 89
all 2400
imp 1429 1731
imp 1975 2402
imp 2020 917
imp 2022 917
imp 1329 2044
all 2406
all 2407
imp 2408 1365
imp 2409 89
imp 2410 89
imp 240 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2419 2077
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 2096
imp 2425 89
imp 2426 89
imp 2405 2427
imp 2428 89
imp 2429 89
imp 2404 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
imp 1763 2435
imp 2109 915
imp 2437 89
imp 2436 2438
imp 2439 89
imp 1777 1756
imp 2440 2441
all 2442
imp 2170 917
imp 1429 2204
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2214 986
imp 979 2450
imp 2451 89
imp 2449 2452
imp 2453 89
imp 2454 89
imp 2444 2455
imp 2456 89
imp 2457 89
imp 1413 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 1310 2463
imp 2464 1455
imp 2465 89
imp 867 2156
imp 2466 2467
all 2468
all 2469
spec 1462 132 1649
spec 2470 117 2471
spec 2443 17 2472
spec 2403 5 2473
mp 1603 2474 1649
mp 1253 2475 1649
= 69 260
= 345 596
= 1121 596
imp 2479 89
imp 1120 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 577 2485
imp 2486 89
imp 918 2487
imp 2488 89
+ 1468 1
= 2490 603
imp 2491 89
imp 1477 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 448 2497
imp 2498 89
imp 1325 2499
imp 2500 89
imp 1024 196
= 1479 603
imp 2503 89
imp 1477 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 448 2509
imp 2510 89
imp 2502 2511
imp 2512 89
imp 2513 1485
imp 2501 2514
= 303 260
imp 2516 89
all 2517
imp 2518 89
= 7 596
imp 2520 89
all 2521
imp 2522 89
* 260 17
+ 2524 1
= 2525 769
imp 2526 89
imp 2523 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 2519 2532
imp 2533 89
imp 1623 2534
imp 2535 89
imp 1414 196
* 260 5
+ 2538 1
= 2539 769
imp 2540 89
imp 2523 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2519 2546
imp 2547 89
imp 2537 2548
imp 2549 89
imp 2550 109
imp 2536 2551
all 2552
= 1121 802
imp 2554 89
imp 1120 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 577 2560
imp 2561 89
imp 918 2562
imp 2563 89
= 1498 802
imp 2565 89
imp 1120 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 577 2571
imp 2572 89
imp 1497 2573
imp 2574 89
imp 2575 109
imp 2564 2576
all 2577
all 2578
spec 1514 260 1649
spec 2579 17 2580
spec 2553 5 2581
spec 2515 1 2582
mp 2489 2583 1649
+ 70 0
= 2585 260
imp 2586 89
imp 577 2587
imp 2588 89
= 152 603
imp 2590 89
imp 1477 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 448 2596
imp 2597 89
imp 1025 2598
imp 2599 89
imp 2004 2600
imp 2506 2536
all 2602
imp 2258 2564
all 2604
all 2605
spec 1136 260 1649
spec 2606 17 2607
spec 2603 1 2608
spec 2601 0 2609
imp 1570 336
imp 2113 2611
imp 2168 917
imp 1329 2188
all 2614
all 2615
imp 2616 1365
imp 2617 89
imp 2618 89
imp 240 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2627 2204
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 2223
imp 2633 89
imp 2634 89
imp 2444 2635
imp 2636 89
imp 2637 89
imp 2613 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 2163 2643
imp 2236 915
imp 2645 89
imp 2644 2646
imp 2647 89
imp 762 1911
all 2649
all 2650
imp 2651 856
imp 2652 89
imp 2653 89
imp 240 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2662 336
imp 2648 2663
all 2664
imp 2271 917
imp 1429 2274
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
imp 2280 986
imp 979 2672
imp 2673 89
imp 2671 2674
imp 2675 89
imp 2676 89
imp 2666 2677
imp 2678 89
imp 2679 89
imp 1413 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 1310 2685
imp 2686 1455
imp 2687 89
imp 2688 1516
all 2689
all 2690
spec 1524 260 1649
spec 2691 132 2692
spec 2665 117 2693
spec 2612 17 2694
mp 1975 2695 1649
mp 2000 2696 1649
mp 577 1649 2697
+ 153 0
= 2699 1
= 1 153
= 345 1172
spec 66 17 1649
spec 2702 1 2703
refl 70
law 2705
subst 2701 70 1377 2704 2706
+ 1377 0
add0 1377
law 2709
+ 1 0
= 2699 2711
refl 2585
law 2713
subst 2712 70 1377 2704 2714
subst 2700 2708 1377 2710 2715
subst 2700 1377 70 2707 2716
subst 2700 70 260 1649 2717
mp 2586 2698 2718
intro 2719
mp 2589 2610 2720
mp 2011 2584 2721
refl 5
law 2723
subst 1012 5 1 2722 2724
subst 2478 1 5 2725 1649
mp 2477 1649 2726
intro 2727
gen 2728
mp 2401 2476 2729
intro 2730
dne 2731
intro 2732
intro 2733
intro 2734
gen 2735
gen 2736
gen 2737
gen 2738
gen 2739
mp 1622 2399 2740
intro 2741
imp 244 852
all 2743
all 2744
imp 2745 1215
imp 2746 89
imp 2747 89
imp 240 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 1810 1215
imp 2757 89
imp 2758 89
imp 240 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2767 1010
spec 1228 17 1649
spec 2768 1 2769
imp 595 1041
all 2771
all 2772
= 298 1858
imp 2774 89
all 2775
imp 2776 89
+ 1863 132
= 17 2778
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
imp 2777 2783
imp 2784 89
imp 2785 89
imp 2773 2786
imp 2787 89
imp 2788 89
imp 240 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
mp 1454 1649 1649
intro 2798
intro 2799
mp 1456 1649 2800
intro 2801
dne 2802
mp 1453 2803 1649
subst 2797 5 0 2804 1649
mp 2756 2770 2805
subst 2324 1 51 2806 2326
spec 331 0 1649
subst 336 51 1 2807 2808
mp 336 1649 2809
intro 2810
imp 1055 336
imp 762 938
all 2813
all 2814
imp 2815 856
imp 2816 89
imp 2817 89
imp 240 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
imp 2826 336
all 2827
spec 1519 17 1649
= 303 224
imp 2830 89
all 2831
imp 2832 89
= 225 5
imp 2834 89
all 2835
imp 2836 89
imp 2837 336
imp 2833 2838
imp 113 336
imp 307 2840
all 2841
spec 130 51 1649
spec 2842 224 2843
spec 2839 17 2844
spec 107 51 1649
mp 2833 2845 2846
mp 1066 1649 1649
intro 2848
intro 2849
mp 1309 1649 2850
intro 2851
dne 2852
mp 1066 2847 2853
mp 577 2829 2854
spec 2828 5 2855
spec 2812 1 2856
mp 867 2857 1649
mp 336 1649 2858
intro 2859
mp 1453 2811 2860
intro 2861
dne 2862
intro 2863
intro 2864
gen 2865
gen 2866
gen 2867
gen 2868
mp 1525 2742 2869
intro 2870
imp 1171 336
all 2872
imp 1517 2873
all 2874
imp 1226 336
all 2876
ind 1517
imp 2756 1010
spec 1228 5 1649
spec 2879 1 2880
mp 1226 2881 1649
subst 2324 1 51 2882 2326
spec 97 51 1649
subst 336 51 1 2883 2884
intro 2885
gen 2886
mp 2877 2878 2887
= 174 1543
imp 2889 89
all 2890
imp 2891 89
imp 2892 1041
all 2893
all 2894
s 642
* 2896 5
s 2897
= 744 2898
imp 2899 89
all 2900
imp 2901 89
* 1 2898
+ 2903 117
= 17 2904
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
imp 2902 2909
imp 2910 89
imp 2911 89
imp 2895 2912
imp 2913 89
imp 2914 89
imp 240 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
* 1 132
= 5 2924
imp 2925 89
imp 1429 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2923 2931
imp 872 938
all 2933
all 2934
imp 2935 1160
imp 2936 89
imp 2937 89
imp 240 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 922 1346
all 2947
all 2948
imp 2949 957
imp 2950 89
imp 2951 89
imp 240 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
* 1 260
= 5 2961
imp 2962 89
imp 2960 2963
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
imp 2946 2968
all 2969
spec 1182 17 1649
spec 2970 5 2971
spec 2932 1 2972
mp 1171 2973 1649
mp 1173 1649 1649
intro 2975
intro 2976
mp 1175 1649 2977
intro 2978
dne 2979
subst 1012 5 1172 2980 2724
spec 343 1 1649
spec 342 117 2982
imp 1429 336
spec 2984 1 1649
mp 1055 1649 1649
intro 2986
intro 2987
mp 1175 1649 2988
intro 2989
dne 2990
mp 1055 2985 2991
mp 336 2983 2992
mp 448 2993 1649
subst 336 1172 5 2981 2994
mp 307 1649 2995
intro 2996
gen 2997
mp 1178 2974 2998
intro 2999
dne 3000
intro 3001
gen 3002
intro 3003
gen 3004
mp 2875 2888 3005
intro 3006
gen 3007
mp 1520 2871 3008
intro 3009
mp 1129 1649 1649
intro 3011
intro 3012
mp 1131 1649 3013
intro 3014
dne 3015
mp 917 1649 2344
intro 3017
mp 1794 1806 3018
mp 577 3016 3019
= 152 260
imp 3021 89
imp 1477 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 448 3027
imp 3028 89
imp 1025 3029
mp 3028 1649 1649
intro 3031
intro 3032
mp 3030 1649 3033
intro 3034
dne 3035
= 0 117
imp 3037 89
= 2 132
imp 3039 89
all 3040
imp 3041 89
spec 1802 117 1803
spec 102 117 1649
mp 3042 3043 3044
subst 196 0 117 1649 2343
mp 1024 1649 3046
intro 3047
mp 3038 3045 3048
mp 448 3036 3049
= 117 17
imp 3051 192
+ 1468 5
= 3053 260
imp 3054 89
imp 595 3055
imp 3056 89
= 744 596
imp 3058 89
all 3059
imp 3060 89
* 260 132
+ 3062 17
= 3063 596
imp 3064 89
imp 3061 3065
imp 3066 89
* 260 117
+ 3068 1
= 3069 596
imp 3070 89
imp 2523 3071
imp 3072 89
= 132 117
imp 3074 1486
imp 3075 89
imp 3073 3076
imp 3067 3077
= 298 603
imp 3079 89
all 3080
imp 3081 89
* 596 260
+ 3083 117
= 3084 603
imp 3085 89
imp 3082 3086
imp 3087 89
= 7 603
imp 3089 89
all 3090
imp 3091 89
* 596 5
+ 3093 1
= 3094 603
imp 3095 89
imp 3092 3096
imp 3097 89
= 260 5
= 117 1
imp 3100 89
imp 3099 3101
imp 3102 89
imp 3098 3103
imp 3088 3104
all 3105
= 744 769
imp 3107 89
all 3108
imp 3109 89
* 603 596
+ 3111 17
= 3112 769
imp 3113 89
imp 3110 3114
imp 3115 89
= 7 769
imp 3117 89
all 3118
imp 3119 89
* 603 5
+ 3121 1
= 3122 769
imp 3123 89
imp 3120 3124
imp 3125 89
= 596 5
imp 3127 1486
imp 3128 89
imp 3126 3129
imp 3116 3130
all 3131
all 3132
= 744 802
imp 3134 89
all 3135
imp 3136 89
* 769 117
+ 3138 17
= 3139 802
imp 3140 89
imp 3137 3141
imp 3142 89
= 7 802
imp 3144 89
all 3145
imp 3146 89
* 769 5
+ 3148 1
= 3149 802
imp 3150 89
imp 3147 3151
imp 3152 89
imp 3153 1488
imp 3143 3154
all 3155
all 3156
all 3157
= 1469 1330
imp 3159 89
imp 1467 3160
imp 3161 89
= 1479 1330
imp 3163 89
imp 1477 3164
imp 3165 89
imp 3166 1488
imp 3162 3167
all 3168
all 3169
all 3170
all 3171
spec 1495 260 1649
spec 3172 132 3173
spec 3158 117 3174
spec 3133 5 3175
spec 3106 17 3176
spec 3078 1 3177
mp 3057 3178 1649
mp 3024 3179 1649
mp 3051 1649 1649
intro 3181
intro 3182
mp 3052 3180 3183
intro 3184
dne 3185
intro 3186
mp 3021 1649 1649
intro 3188
intro 3189
mp 3023 1649 3190
intro 3191
dne 3192
mp 3021 3187 3193
intro 3194
mp 1477 1649 1649
intro 3196
intro 3197
mp 3023 1649 3198
intro 3199
dne 3200
mp 1477 3195 3201
intro 3202
mp 3024 3203 1649
mp 3051 1649 3204
intro 3205
gen 3206
mp 3026 3050 3207
intro 3208
dne 3209
intro 3210
mp 1122 1649 1649
intro 3212
intro 3213
mp 1124 1649 3214
intro 3215
dne 3216
mp 1122 3211 3217
intro 3218
mp 1120 1649 1649
intro 3220
intro 3221
mp 1124 1649 3222
intro 3223
dne 3224
mp 1120 3219 3225
intro 3226
mp 1125 3227 1649
mp 37 1649 3228
intro 3229
gen 3230
mp 1127 3020 3231
intro 3232
dne 3233
mp 109 1649 3234
intro 3235
mp 1497 1649 1649
intro 3237
intro 3238
mp 1508 1649 3239
intro 3240
dne 3241
mp 917 3242 1649
subst 2324 1 0 3243 2326
mp 918 1649 1649
intro 3245
intro 3246
mp 1131 1649 3247
intro 3248
dne 3249
mp 917 3250 1649
subst 1485 0 1 3244 3251
mp 109 1649 3252
intro 3253
mp 980 3236 3254
intro 3255
dne 3256
intro 3257
intro 3258
gen 3259
gen 3260
gen 3261
gen 3262
mp 1515 3010 3263
intro 3264
= 260 198
imp 3266 89
all 3267
spec 426 132 1649
= 303 387
imp 3270 89
all 3271
imp 3272 89
= 303 297
imp 3274 89
all 3275
imp 3276 89
= 298 5
imp 3278 89
all 3279
imp 3280 89
imp 3281 336
imp 3277 3282
spec 2842 173 2843
spec 3283 132 3284
imp 102 331
spec 180 0 1649
spec 3286 17 3287
mp 1798 3288 1805
mp 3273 3285 3289
mp 1467 1649 1649
intro 3291
intro 3292
mp 1472 1649 3293
intro 3294
dne 3295
mp 1467 3290 3296
mp 2519 3269 3297
= 132 17
imp 1484 89
imp 3299 3300
imp 3301 89
= 298 6
imp 3303 89
all 3304
imp 3305 89
* 198 132
+ 3307 117
= 3308 596
imp 3309 89
imp 3306 3310
imp 3311 89
* 198 17
+ 3313 5
= 3314 596
imp 3315 89
imp 178 3316
imp 3317 89
= 1319 117
imp 3319 89
all 3320
imp 3321 89
= 8 596
imp 3323 89
all 3324
imp 3325 89
= 260 1
imp 3326 3327
imp 1782 3328
spec 219 132 1649
spec 3329 17 3330
= 744 173
imp 3332 89
all 3333
imp 3334 89
* 6 117
+ 3336 17
= 3337 603
+ 58 132
= 3339 603
imp 3340 452
imp 3338 3341
imp 3335 3342
= 298 387
imp 3344 89
all 3345
imp 3346 89
* 173 5
+ 3348 117
= 3349 769
* 173 1
+ 3351 260
= 3352 769
imp 3353 209
imp 3350 3354
imp 3347 3355
all 3356
= 1976 297
imp 3358 89
all 3359
imp 3360 89
+ 1857 132
= 3362 802
= 666 802
imp 3364 209
imp 3363 3365
imp 3361 3366
all 3367
all 3368
= 648 1330
= 651 1330
imp 3371 209
imp 3370 3372
imp 646 3373
all 3374
all 3375
all 3376
= 648 1895
= 651 1895
imp 3379 209
imp 3378 3380
imp 646 3381
all 3382
all 3383
all 3384
all 3385
spec 660 596 1649
spec 3386 1 3387
spec 3377 5 3388
spec 3369 117 3389
spec 3357 17 3390
spec 3343 132 3391
mp 178 3392 1649
mp 3315 3393 1649
mp 3309 3394 1649
mp 3322 3331 3395
= 1976 173
imp 3397 89
all 3398
imp 3399 89
* 6 260
+ 3401 132
= 3402 603
+ 58 17
= 3404 603
imp 3405 3326
imp 3403 3406
imp 3400 3407
+ 868 1
= 3409 387
imp 3410 89
all 3411
imp 3412 89
+ 3348 260
= 3414 769
+ 3351 117
= 3416 769
imp 3417 209
imp 3415 3418
imp 3413 3419
all 3420
= 1703 297
imp 3422 89
all 3423
imp 3424 89
+ 1857 596
= 3426 802
imp 3427 3365
imp 3425 3428
all 3429
all 3430
spec 3377 117 3388
spec 3431 5 3432
spec 3421 132 3433
spec 3408 17 3434
mp 3306 3435 1649
mp 3309 3436 1649
mp 3315 3437 1649
mp 1700 3396 3438
mp 3299 1649 3439
+ 3307 5
= 3308 3441
+ 1 132
= 3443 42
imp 3444 3299
+ 1 260
= 3446 13
imp 3447 3099
all 3448
spec 46 117 1649
spec 3449 5 3450
spec 3445 3307 3451
= 3402 1
= 603 1
= 3337 3404
refl 132
law 3456
subst 1732 132 17 3439 3457
refl 3314
law 3459
subst 3455 17 132 3458 3460
= 1 3337
subst 3462 3314 596 1649 3460
subst 3454 3314 3441 3461 3463
subst 3453 596 3441 3464 1649
mp 3442 3452 3465
mp 1484 3440 3466
intro 3467
intro 3468
mp 3315 1649 1649
intro 3470
intro 3471
mp 3317 1649 3472
intro 3473
dne 3474
mp 3315 3469 3475
intro 3476
mp 178 1649 1649
intro 3478
intro 3479
mp 3317 1649 3480
intro 3481
dne 3482
mp 178 3477 3483
intro 3484
= 744 5
imp 3486 89
all 3487
imp 3488 89
+ 1172 17
= 3490 603
imp 3491 89
imp 3489 3492
imp 3493 89
subst 3494 260 198 1649 1649
mp 3318 3485 3495
intro 3496
mp 3309 1649 1649
intro 3498
intro 3499
mp 3311 1649 3500
intro 3501
dne 3502
mp 3309 3497 3503
intro 3504
mp 3306 1649 1649
intro 3506
intro 3507
mp 3311 1649 3508
intro 3509
dne 3510
mp 3306 3505 3511
intro 3512
= 1976 5
imp 3514 89
all 3515
imp 3516 89
+ 2961 132
= 3518 603
imp 3519 89
imp 3517 3520
imp 3521 89
subst 3522 260 198 1649 1649
mp 3312 3513 3523
mp 3302 1649 3524
intro 3525
gen 3526
mp 3268 3298 3527
intro 3528
dne 3529
intro 3530
intro 3531
gen 3532
gen 3533
gen 3534
gen 3535
gen 3536
gen 3537
mp 1496 3265 3538
intro 3539
spec 92 117 1649
subst 456 51 1 2807 3541
mp 581 1649 3542
intro 3543
mp 1452 1649 1649
intro 3545
intro 3546
mp 1456 1649 3547
intro 3548
dne 3549
mp 1310 3550 1649
imp 2401 89
spec 2400 1 1649
= 1377 596
imp 3554 89
imp 1570 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 1578 1394
imp 1388 3561
imp 3562 89
imp 3560 3563
imp 3564 89
imp 3565 89
imp 1535 3566
imp 3567 89
imp 3568 89
imp 1533 3569
imp 3570 89
imp 1429 1430
imp 3571 3572
= 1377 603
imp 3574 89
imp 1941 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
= 1950 17
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
imp 1949 3585
imp 1752 3586
imp 3587 89
imp 3580 3588
imp 3589 89
imp 3590 89
imp 1890 3591
imp 3592 89
imp 3593 89
imp 1888 3594
imp 3595 89
imp 1570 1571
imp 3596 3597
all 3598
= 1377 769
imp 3600 89
imp 2419 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
= 2088 17
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
imp 2087 3611
imp 2086 3612
imp 3613 89
imp 3606 3614
imp 3615 89
imp 3616 89
imp 2405 3617
imp 3618 89
imp 3619 89
imp 2404 3620
imp 3621 89
imp 2243 957
imp 3623 89
imp 3624 89
imp 240 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3633 1942
imp 3622 3634
all 3635
all 3636
imp 2627 1379
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
= 2215 17
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
imp 1067 3647
imp 2213 3648
imp 3649 89
imp 3642 3650
imp 3651 89
imp 3652 89
imp 1325 3653
imp 3654 89
imp 3655 89
imp 2613 3656
imp 3657 89
imp 922 2044
all 3659
all 3660
imp 3661 957
imp 3662 89
imp 3663 89
imp 240 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3672 969
imp 3658 3673
all 3674
all 3675
all 3676
spec 1411 117 1649
spec 3677 132 3678
spec 3637 17 3679
spec 3599 1 3680
spec 3573 5 3681
mp 1448 3682 1649
mp 1253 3683 1649
mp 578 3553 3684
intro 3685
mp 3552 1649 3686
intro 3687
gen 3688
mp 1450 3551 3689
intro 3690
dne 3691
mp 581 1649 3692
intro 3693
mp 1453 3544 3694
intro 3695
dne 3696
intro 3697
intro 3698
gen 3699
gen 3700
gen 3701
gen 3702
mp 1463 3540 3703
intro 3704
* 5 17
= 3706 132
= 1172 260
= 298 1351
imp 3709 89
all 3710
imp 3711 89
+ 1356 132
= 17 3713
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
imp 3712 3718
imp 3719 89
imp 3720 89
imp 1349 3721
imp 3722 89
imp 3723 89
imp 240 3724
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
imp 1539 1911
all 3733
all 3734
imp 3735 2126
imp 3736 89
imp 3737 89
imp 240 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3735 1559
imp 3747 89
imp 3748 89
imp 240 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3757 109
imp 3746 3758
imp 1894 2044
all 3760
all 3761
= 298 1916
imp 3763 89
all 3764
imp 3765 89
+ 1921 132
= 17 3767
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
imp 3766 3772
imp 3773 89
imp 3774 89
imp 3762 3775
imp 3776 89
imp 3777 89
imp 240 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3762 1930
imp 3787 89
imp 3788 89
imp 240 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 109
imp 3786 3798
all 3799
imp 922 2188
all 3801
all 3802
imp 3803 1242
imp 3804 89
imp 3805 89
imp 240 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3803 957
imp 3815 89
imp 3816 89
imp 240 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3825 109
imp 3814 3826
all 3827
all 3828
spec 1258 260 1649
spec 3829 117 3830
spec 3800 1 3831
spec 3759 5 3832
mp 1376 3833 1649
mp 3732 3834 1649
subst 3708 1 5 3835 1649
intro 3836
mp 1378 1649 1649
intro 3838
intro 3839
mp 1380 1649 3840
intro 3841
dne 3842
mp 1378 3837 3843
intro 3844
mp 1376 1649 1649
intro 3846
intro 3847
mp 1380 1649 3848
intro 3849
dne 3850
mp 1376 3845 3851
intro 3852
mp 1381 3853 1649
mp 3707 1649 3854
intro 3855
gen 3856
mp 1383 1649 3857
intro 3858
dne 3859
intro 3860
mp 1396 1649 1649
intro 3862
intro 3863
mp 1398 1649 3864
intro 3865
dne 3866
mp 1396 3861 3867
intro 3868
mp 1384 1649 1649
intro 3870
intro 3871
mp 1398 1649 3872
intro 3873
dne 3874
mp 1384 3869 3875
intro 3876
mp 1399 1649 1649
intro 3878
intro 3879
mp 1401 1649 3880
intro 3881
dne 3882
mp 1399 3877 3883
intro 3884
mp 1325 1649 1649
intro 3886
intro 3887
mp 1401 1649 3888
intro 3889
dne 3890
mp 1325 3885 3891
intro 3892
mp 1402 1649 1649
intro 3894
intro 3895
mp 1404 1649 3896
intro 3897
dne 3898
mp 1402 3893 3899
intro 3900
mp 1324 1649 1649
intro 3902
intro 3903
mp 1404 1649 3904
intro 3905
dne 3906
mp 1324 3901 3907
intro 3908
mp 1405 3909 1649
intro 3910
intro 3911
gen 3912
gen 3913
gen 3914
gen 3915
gen 3916
mp 1412 3705 3917
intro 3918
= 118 437
imp 3920 89
all 3921
imp 3922 89
= 133 1468
imp 3924 89
all 3925
imp 3926 89
= 2490 5
imp 3928 89
all 3929
imp 3930 89
imp 3931 714
imp 3927 3932
= 1319 17
imp 3934 89
all 3935
imp 3936 89
imp 113 1742
imp 3937 3938
all 3939
spec 130 17 1649
spec 3940 69 3941
spec 3933 1 3942
* 117 51
+ 3944 1
= 3945 437
imp 3946 89
all 3947
imp 3948 89
= 118 3944
imp 3950 89
all 3951
imp 3952 89
* 132 51
= 133 3954
imp 3955 89
all 3956
imp 3957 89
+ 3954 1
= 3959 5
imp 3960 89
all 3961
imp 3962 89
imp 3963 714
imp 3958 3964
spec 3940 2328 3941
spec 3965 69 3966
= 17 2328
imp 3100 714
spec 115 17 1649
spec 3969 2328 3970
= 1 3944
spec 53 17 1649
refl 2328
law 3974
subst 3972 2328 17 3973 3975
mp 3968 3971 3976
mp 3953 3967 3977
= 1121 437
imp 3979 89
all 3980
imp 3981 89
= 3959 1468
imp 3983 89
all 3984
imp 3985 89
imp 3931 3963
imp 3986 3987
* 260 51
+ 3989 1
= 3990 17
imp 3991 89
all 3992
imp 3993 89
= 3990 5
imp 3995 89
all 3996
imp 3997 89
imp 113 3998
imp 3994 3999
all 4000
spec 130 2328 1649
spec 4001 69 4002
spec 3988 69 4003
= 118 117
imp 4005 89
all 4006
imp 4007 89
= 133 132
imp 4009 89
all 4010
imp 4011 89
= 3959 1478
imp 4013 89
all 4014
imp 4015 89
imp 336 4016
imp 4012 4017
= 1319 260
imp 4019 89
all 4020
imp 4021 89
= 2525 2538
imp 4023 89
all 4024
imp 4025 89
imp 113 4026
imp 4022 4027
all 4028
= 1778 117
imp 4030 89
all 4031
imp 4032 89
* 596 17
+ 4034 1
= 4035 153
imp 4036 89
all 4037
imp 4038 89
imp 113 4039
imp 4033 4040
all 4041
all 4042
spec 162 17 1649
spec 4043 17 4044
spec 4029 51 4045
spec 4018 5 4046
spec 97 17 1649
mp 4008 4047 4048
mp 307 4049 1649
mp 3949 4004 4050
= 69 69
= 437 1
imp 4053 3931
spec 115 69 1649
spec 4054 69 4055
refl 69
law 4057
mp 4052 4056 4058
mp 3982 4051 4059
mp 3949 3978 4060
mp 3923 3943 4061
imp 1055 3931
= 2525 5
imp 4064 89
all 4065
imp 4066 89
imp 2826 4067
all 4068
= 17 51
imp 4070 89
spec 1302 17 1649
= 51 17
= 51 1
imp 4074 89
imp 2837 4075
spec 194 51 1649
spec 4076 17 4077
mp 1066 4078 2853
refl 17
law 4080
subst 1304 17 51 1649 4081
mp 4073 4079 4082
intro 4083
mp 4071 4072 4084
spec 4069 5 4085
spec 4063 1 4086
mp 867 4087 1649
mp 1298 4062 4088
mp 126 1649 4089
= 25 437
imp 4091 89
all 4092
imp 4093 89
= 118 1468
imp 4095 89
all 4096
imp 4097 89
imp 3931 126
imp 4098 4099
= 133 17
imp 4101 89
all 4102
imp 4103 89
imp 113 714
imp 4104 4105
all 4106
spec 130 5 1649
spec 4107 69 4108
spec 4100 1 4109
* 51 17
+ 4111 1
= 4112 437
imp 4113 89
all 4114
imp 4115 89
= 25 4111
imp 4117 89
all 4118
imp 4119 89
* 51 117
= 118 4121
imp 4122 89
all 4123
imp 4124 89
+ 4121 1
= 4126 5
imp 4127 89
all 4128
imp 4129 89
imp 4130 126
imp 4125 4131
spec 4107 226 4108
spec 4132 69 4133
= 5 226
imp 1485 126
spec 115 5 1649
spec 4136 226 4137
= 1 4111
spec 56 5 1649
refl 226
law 4141
subst 4139 226 5 4140 4142
mp 4135 4138 4143
mp 4120 4134 4144
= 4126 1468
imp 4146 89
all 4147
imp 4148 89
imp 3931 4130
imp 4149 4150
* 51 132
+ 4152 1
= 4153 17
imp 4154 89
all 4155
imp 4156 89
= 4153 5
imp 4158 89
all 4159
imp 4160 89
imp 113 4161
imp 4157 4162
all 4163
spec 130 226 1649
spec 4164 69 4165
spec 4151 69 4166
= 25 17
imp 4168 89
all 4169
imp 4170 89
= 4126 1478
imp 4172 89
all 4173
imp 4174 89
imp 126 4175
imp 448 4176
= 4112 2538
imp 4178 89
all 4179
imp 4180 89
imp 113 4181
imp 2519 4182
all 4183
= 4112 153
imp 4185 89
all 4186
imp 4187 89
imp 113 4188
imp 577 4189
all 4190
all 4191
spec 162 51 1649
spec 4192 17 4193
spec 4184 5 4194
spec 4177 5 4195
mp 577 4196 2854
spec 97 5 1649
mp 4171 4197 4198
mp 4116 4167 4199
mp 3982 4200 4059
mp 4116 4145 4201
mp 4094 4110 4202
mp 1298 4203 4088
mp 113 4090 4204
intro 4205
intro 4206
intro 4207
intro 4208
gen 4209
gen 4210
gen 4211
mp 1318 3919 4212
intro 4213
* 117 173
+ 4215 1
= 4216 5
imp 4217 89
all 4218
imp 4219 89
imp 1171 4220
all 4221
imp 1300 4222
all 4223
* 17 0
+ 4225 1
= 4226 5
imp 4227 89
all 4228
imp 4229 89
imp 1226 4230
all 4231
ind 1300
= 4226 0
imp 4234 89
all 4235
imp 4236 89
* 117 0
+ 4238 1
= 4239 0
imp 4240 89
all 4241
imp 4242 89
= 4239 5
imp 4244 89
all 4245
imp 4246 89
imp 102 4247
imp 4243 4248
* 132 0
+ 4250 1
= 4251 17
imp 4252 89
all 4253
imp 4254 89
= 4251 5
imp 4256 89
all 4257
imp 4258 89
imp 113 4259
imp 4255 4260
all 4261
* 5 0
spec 130 4263 1649
spec 4262 0 4264
spec 4249 1 4265
= 4263 0
= 4225 1
imp 4268 4247
spec 115 4263 1649
spec 4269 0 4270
mul0 5
law 4272
mp 4267 4271 4273
mp 4237 4266 4274
= 2 17
imp 4276 89
all 4277
imp 4278 89
imp 113 102
imp 4279 4280
all 4281
spec 130 0 1649
spec 4282 1 4283
spec 4281 1 4284
spec 102 1 1649
mp 102 4285 4286
= 1 1
spec 115 1 1649
spec 114 1 4289
mp 4288 4290 2326
mp 97 4287 4291
mp 102 4275 4292
intro 4293
gen 4294
mp 4232 4233 4295
imp 915 89
* 132 387
+ 4298 1
= 4299 17
imp 4300 89
all 4301
imp 4302 89
+ 1468 132
+ 4304 1
= 4305 17
imp 4306 89
all 4307
imp 4308 89
= 4299 4304
imp 4310 89
all 4311
imp 4312 89
* 260 297
+ 4314 1
+ 3062 260
= 4315 4316
imp 4317 89
all 4318
imp 4319 89
+ 4316 1
= 4321 5
imp 4322 89
all 4323
imp 4324 89
= 4315 5
imp 4326 89
all 4327
imp 4328 89
imp 4325 4329
imp 4320 4330
* 596 642
+ 4332 1
= 4333 17
imp 4334 89
all 4335
imp 4336 89
= 4333 5
imp 4338 89
all 4339
imp 4340 89
imp 113 4341
imp 4337 4342
all 4343
+ 437 117
spec 130 4215 1649
spec 4344 4345 4346
spec 4331 5 4347
= 4215 4345
= 4298 1
imp 4350 4329
spec 115 4215 1649
spec 4351 4345 4352
* 17 117
+ 4354 117
= 1 4304
= 4304 3443
= 981 2924
spec 66 117 1649
spec 4358 17 4359
refl 4345
law 4361
subst 4357 437 4354 4360 4362
subst 4356 4345 4355 4363 4362
+ 51 17
* 117 4365
+ 51 117
* 132 4367
= 4368 1
+ 117 4354
= 133 3443
spec 15 117 1649
spec 4371 4354 4372
+ 3944 437
+ 3954 1468
= 4375 1
+ 117 437
+ 132 1468
= 4378 133
refl 4377
law 4380
subst 4379 437 4354 4360 4381
+ 1 1468
= 4375 4383
spec 53 117 1649
refl 4374
law 4386
subst 4384 3944 117 4385 4387
subst 4376 4377 4370 4382 4388
* 132 303
+ 3954 981
= 4390 4391
* 260 8
+ 2538 1389
= 4393 4394
all 4395
spec 74 117 1649
spec 4396 51 4397
spec 4392 17 4398
subst 4369 4374 4370 4389 4399
subst 4369 4370 4355 4373 4400
= 4298 981
= 387 1
+ 17 51
+ 1 117
= 118 4405
spec 15 17 1649
spec 4406 51 4407
+ 117 51
= 1 4409
= 4409 1
+ 17 0
s 4412
+ 117 0
s 4414
= 4415 198
add0 17
law 4417
refl 4413
law 4419
subst 4416 4412 17 4418 4420
addS 17 0
law 4422
subst 4411 4413 173 4421 4423
refl 4404
law 4425
subst 4410 4404 173 4424 4426
subst 4403 4404 4365 4408 4427
refl 4215
law 4429
subst 4402 173 4365 4428 4430
subst 4350 4366 4355 4401 4431
subst 4350 4355 4345 4364 4432
mp 4349 4353 4433
mp 4313 4348 4434
* 5 132
+ 4436 1
= 4437 17
imp 4438 89
all 4439
imp 4440 89
= 4305 4436
imp 4442 89
all 4443
imp 4444 89
* 17 260
= 4321 4446
imp 4447 89
all 4448
imp 4449 89
+ 4446 1
= 4451 5
imp 4452 89
all 4453
imp 4454 89
imp 4455 4325
imp 4450 4456
+ 3083 596
+ 4458 1
= 4459 17
imp 4460 89
all 4461
imp 4462 89
= 4459 5
imp 4464 89
all 4465
imp 4466 89
imp 113 4467
imp 4463 4468
all 4469
spec 130 4345 1649
spec 4470 1172 4471
spec 4457 5 4472
+ 5 5
+ 4474 1
= 4475 4436
imp 4476 89
all 4477
imp 4478 89
= 4305 4474
imp 4480 89
all 4481
imp 4482 89
+ 17 17
= 4321 4484
imp 4485 89
all 4486
imp 4487 89
+ 4484 1
= 4489 5
imp 4490 89
all 4491
imp 4492 89
imp 4493 4325
imp 4488 4494
+ 1 1
spec 4470 4496 4471
spec 4495 1172 4497
+ 3062 1
= 4499 17
imp 4500 89
all 4501
imp 4502 89
= 4321 18
imp 4504 89
all 4505
imp 4506 89
imp 1742 4507
imp 4503 4508
+ 3083 1
= 4510 117
imp 4511 89
all 4512
imp 4513 89
+ 3083 17
+ 4515 1
= 4516 140
imp 4517 89
all 4518
imp 4519 89
imp 113 4520
imp 4514 4521
all 4522
+ 3111 1
= 4524 117
imp 4525 89
all 4526
imp 4527 89
+ 3112 1
= 4529 140
imp 4530 89
all 4531
imp 4532 89
imp 113 4533
imp 4528 4534
all 4535
all 4536
spec 149 437 1649
spec 4537 1 4538
spec 4523 117 4539
spec 4509 1 4540
= 4499 5
imp 4542 89
all 4543
imp 4544 89
imp 1429 4545
spec 4546 1 1649
mp 1055 4547 1649
mp 3931 4541 4548
= 1319 3062
imp 4550 89
all 4551
imp 4552 89
imp 4545 1742
imp 4553 4554
= 1778 17
imp 4556 89
all 4557
imp 4558 89
imp 113 1782
imp 4559 4560
all 4561
spec 130 117 1649
spec 4562 437 4563
spec 4555 1 4564
= 1319 3989
imp 4566 89
all 4567
imp 4568 89
imp 3998 1742
imp 4569 4570
spec 4562 3944 4563
spec 4571 437 4572
= 117 3944
= 132 1
imp 4575 1742
spec 115 117 1649
spec 4576 3944 4577
= 1 3954
refl 3944
law 4580
subst 4579 3944 117 4385 4581
mp 4574 4578 4582
mp 3958 4573 4583
= 2490 1468
imp 4585 89
all 4586
imp 4587 89
= 3990 3062
imp 4589 89
all 4590
imp 4591 89
imp 4545 3998
imp 4592 4593
* 596 51
+ 4595 1
= 4596 17
imp 4597 89
all 4598
imp 4599 89
= 4596 5
imp 4601 89
all 4602
imp 4603 89
imp 113 4604
imp 4600 4605
all 4606
spec 130 3944 1649
spec 4607 437 4608
spec 4594 437 4609
= 3990 2538
imp 4611 89
all 4612
imp 4613 89
imp 336 4614
imp 4022 4615
= 1778 596
imp 4617 89
all 4618
imp 4619 89
= 4035 3093
imp 4621 89
all 4622
imp 4623 89
imp 113 4624
imp 4620 4625
all 4626
= 2016 117
imp 4628 89
all 4629
imp 4630 89
* 603 17
+ 4632 1
= 4633 153
imp 4634 89
all 4635
imp 4636 89
imp 113 4637
imp 4631 4638
all 4639
all 4640
spec 162 117 1649
spec 4641 117 4642
spec 4627 51 4643
spec 4616 17 4644
spec 97 117 1649
mp 4012 4645 4646
mp 577 4647 3019
mp 3986 4610 4648
= 437 437
= 1468 1
imp 4651 4545
spec 115 437 1649
spec 4652 437 4653
refl 437
law 4655
mp 4650 4654 4656
mp 4588 4649 4657
mp 3986 4584 4658
mp 3927 4565 4659
mp 3931 4660 4548
mp 714 4549 4661
mp 4483 4498 4662
* 5 224
+ 4664 1
= 4665 4436
imp 4666 89
all 4667
imp 4668 89
= 4475 4664
imp 4670 89
all 4671
imp 4672 89
* 17 224
= 4489 4674
imp 4675 89
all 4676
imp 4677 89
+ 4674 1
= 4679 5
imp 4680 89
all 4681
imp 4682 89
imp 4683 4493
imp 4678 4684
+ 117 117
+ 4686 1
= 4687 17
imp 4688 89
all 4689
imp 4690 89
= 4687 5
imp 4692 89
all 4693
imp 4694 89
imp 113 4695
imp 4691 4696
all 4697
* 1 224
spec 130 4496 1649
spec 4698 4699 4700
spec 4685 1172 4701
= 4496 4699
= 4474 1
imp 4704 4493
spec 115 4496 1649
spec 4705 4699 4706
= 1 4664
= 4664 1
+ 51 51
* 1 4710
* 5 4710
= 4712 1
+ 52 52
+ 2330 2330
= 4715 1
+ 1 52
+ 5 2330
= 4718 8
spec 53 1 1649
refl 4717
law 4721
subst 4719 52 1 4720 4722
+ 1 2330
= 4715 4724
refl 4714
law 4726
subst 4725 52 1 4720 4727
subst 4716 4717 4496 4723 4728
* 5 303
+ 2330 59
= 4730 4731
spec 74 1 1649
spec 73 51 4733
spec 4732 51 4734
subst 4713 4714 4496 4729 4735
= 4664 59
= 1 4710
= 4710 1
+ 51 0
s 4740
= 4741 198
add0 51
law 4743
refl 4741
law 4745
subst 4742 4740 51 4744 4746
addS 51 0
law 4748
subst 4739 4741 224 4747 4749
refl 4710
law 4751
subst 4738 4710 224 4750 4752
refl 4699
law 4754
subst 4737 224 4710 4753 4755
subst 4709 4711 4496 4736 4756
subst 4708 4699 4496 4757 4755
mp 4703 4707 4758
mp 4673 4702 4759
= 4437 4436
imp 4761 89
all 4762
imp 4763 89
= 4679 4446
imp 4765 89
all 4766
imp 4767 89
imp 4455 4683
imp 4768 4769
* 117 224
+ 4771 1
= 4772 17
imp 4773 89
all 4774
imp 4775 89
= 4772 5
imp 4777 89
all 4778
imp 4779 89
imp 113 4780
imp 4776 4781
all 4782
spec 130 4699 1649
spec 4783 1172 4784
spec 4770 1172 4785
= 4679 69
imp 4787 89
all 4788
imp 4789 89
imp 2837 4790
imp 4171 4791
= 1121 153
imp 4793 89
all 4794
imp 4795 89
imp 113 4796
imp 4008 4797
all 4798
spec 162 1 1649
spec 161 1 4800
spec 4799 224 4801
spec 4792 117 4802
spec 97 1 1649
mp 97 4803 4804
= 51 117
imp 4806 89
imp 4075 2837
imp 336 4808
spec 215 51 1649
spec 4809 117 4810
mp 448 4811 3049
= 117 51
refl 51
law 4814
subst 1010 51 117 1649 4815
mp 4813 1649 4816
intro 4817
mp 4807 4812 4818
mp 979 4805 4819
mp 4669 4786 4820
= 1172 1172
= 4436 1
imp 4823 4455
spec 115 1172 1649
spec 4824 1172 4825
refl 1172
law 4827
mp 4822 4826 4828
mp 4764 4821 4829
mp 4669 4760 4830
mp 4479 4663 4831
mp 4445 4473 4832
= 1172 5
spec 4824 5 4825
subst 1012 5 1172 1649 2724
mp 4834 4835 4836
mp 4441 4833 4837
mp 4309 4435 4838
intro 4839
mp 1173 4840 2980
intro 4841
mp 1055 4842 2991
intro 4843
mp 1176 4844 1649
mp 4303 1649 4845
intro 4846
gen 4847
mp 1178 2974 4848
intro 4849
dne 4850
mp 4220 1649 4851
intro 4852
* 132 6
+ 4854 1
= 4855 17
imp 4856 89
all 4857
imp 4858 89
subst 1012 5 0 1649 2724
= 2328 1
= 3944 1
imp 4862 3963
spec 115 2328 1649
spec 4863 1 4864
imp 1263 852
all 4866
all 4867
= 1976 1268
imp 4869 89
all 4870
imp 4871 89
+ 1273 260
= 17 4873
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
imp 4872 4878
imp 4879 89
imp 4880 89
imp 4868 4881
imp 4882 89
imp 4883 89
imp 240 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
imp 4868 1282
imp 4893 89
imp 4894 89
imp 240 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 1263 1041
all 4904
all 4905
= 298 1268
imp 4907 89
all 4908
imp 4909 89
+ 1273 132
= 17 4911
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
imp 4910 4916
imp 4917 89
imp 4918 89
imp 4906 4919
imp 4920 89
imp 4921 89
imp 240 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 4906 1282
imp 4931 89
imp 4932 89
imp 240 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 109
imp 4930 4942
imp 1263 938
all 4944
all 4945
imp 4946 4919
imp 4947 89
imp 4948 89
imp 240 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4946 1282
imp 4958 89
imp 4959 89
imp 240 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
all 4966
imp 4967 89
imp 4968 109
imp 4957 4969
all 4970
imp 2949 1242
imp 4972 89
imp 4973 89
imp 240 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 2960 109
imp 4982 4983
all 4984
all 4985
spec 1258 17 1649
spec 4986 51 4987
spec 4971 1 4988
spec 4943 17 4989
= 198 51
subst 4991 0 5 4860 4815
subst 2797 6 51 4992 1649
mp 4903 4990 4993
spec 1293 17 1649
mp 4892 4994 4995
subst 2324 1 17 4996 2326
subst 4862 17 1 4997 3973
mp 4861 4865 4998
subst 4859 0 5 4860 4999
mp 4220 1649 5000
intro 5001
mp 4297 4853 5002
intro 5003
dne 5004
mp 4220 1649 5005
intro 5006
* 5 387
+ 5008 1
= 5009 17
imp 5010 89
all 5011
imp 5012 89
subst 1304 17 0 1649 4081
* 0 173
+ 5015 1
= 5016 0
imp 5017 89
all 5018
imp 5019 89
* 0 387
+ 5021 1
= 5022 0
imp 5023 89
all 5024
imp 5025 89
= 5022 5
imp 5027 89
all 5028
imp 5029 89
imp 102 5030
imp 5026 5031
* 0 297
+ 5033 1
= 5034 17
imp 5035 89
all 5036
imp 5037 89
= 5034 5
imp 5039 89
all 5040
imp 5041 89
imp 113 5042
imp 5038 5043
all 5044
* 0 6
spec 130 5046 1649
spec 5045 0 5047
spec 5032 1 5048
= 5046 0
= 5015 1
imp 5051 5030
spec 115 5046 1649
spec 5052 0 5053
+ 51 5
* 0 5055
spec 49 5055 1649
= 5015 48
= 173 1
+ 5 51
= 25 42
spec 15 5 1649
spec 5061 51 5062
= 1 4404
= 4404 1
+ 5 0
s 5066
= 4413 198
add0 5
law 5069
refl 5067
law 5071
subst 5068 5066 5 5070 5072
addS 5 0
law 5074
subst 5065 5067 6 5073 5075
refl 5060
law 5077
subst 5064 5060 6 5076 5078
subst 5059 5060 5055 5063 5079
refl 5046
law 5081
subst 5058 6 5055 5080 5082
subst 5051 5056 0 5057 5083
mp 5050 5054 5084
mp 5020 5049 5085
mp 102 5086 4292
subst 5013 0 17 5014 5087
mp 4220 1649 5088
intro 5089
mp 980 5007 5090
intro 5091
dne 5092
intro 5093
gen 5094
intro 5095
gen 5096
mp 4224 4296 5097
intro 5098
gen 5099
mp 1303 4214 5100
intro 5101
imp 1263 1199
all 5103
all 5104
imp 5105 1282
imp 5106 89
imp 5107 89
imp 240 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
spec 56 1 1649
* 117 132
s 5118
+ 5119 1
= 5120 1268
imp 5121 89
all 5122
imp 5123 89
+ 1273 5118
= 17 5125
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
imp 5124 5130
imp 5131 89
imp 5132 89
imp 5105 5133
imp 5134 89
imp 5135 89
imp 240 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 1226 5144
spec 909 1 1649
spec 908 0 5146
spec 5145 51 5147
spec 295 1 1649
mp 295 5148 5149
subst 5116 55 1 5117 5150
gen 5151
mp 1294 5102 5152
intro 5153
= 298 2898
imp 5155 89
all 5156
imp 5157 89
+ 2903 132
= 17 5159
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
imp 5158 5164
imp 5165 89
imp 5166 89
imp 2895 5167
imp 5168 89
imp 5169 89
imp 240 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 2923 109
imp 5178 5179
all 5180
all 5181
imp 1257 5182
all 5183
= 298 227
imp 5185 89
all 5186
imp 5187 89
+ 232 132
= 17 5189
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
imp 5188 5194
imp 5195 89
imp 5196 89
imp 2745 5197
imp 5198 89
imp 5199 89
imp 240 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 2756 109
imp 5208 5209
all 5210
all 5211
ind 1257
mp 2756 2770 1649
subst 2324 1 51 5214 2326
spec 2768 5 2769
mp 5208 5216 1649
subst 1485 51 1 5215 5217
intro 5218
intro 5219
gen 5220
gen 5221
mp 5212 5213 5222
= 17 2924
imp 5224 89
imp 1429 5225
imp 5226 89
imp 5227 89
all 5228
= 174 1855
imp 5230 89
all 5231
imp 5232 89
imp 5233 938
all 5234
all 5235
s 868
* 5237 5
s 5238
= 744 5239
imp 5240 89
all 5241
imp 5242 89
* 1 5239
+ 5244 117
= 17 5245
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
imp 5243 5250
imp 5251 89
imp 5252 89
imp 5236 5253
imp 5254 89
imp 5255 89
imp 240 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 5261 89
all 5262
imp 5263 89
imp 1570 2963
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
imp 5264 5269
imp 872 1346
all 5271
all 5272
imp 5273 1160
imp 5274 89
imp 5275 89
imp 240 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
* 1 596
= 5 5285
imp 5286 89
imp 3633 5287
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
imp 5284 5292
all 5293
spec 1182 117 1649
spec 5294 17 5295
spec 5270 5 5296
mp 5178 5297 1649
= 17 2961
imp 5299 89
imp 1570 5300
imp 5301 89
imp 5302 89
all 5303
= 298 5239
imp 5305 89
all 5306
imp 5307 89
+ 5244 132
= 17 5309
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
imp 5308 5314
imp 5315 89
imp 5316 89
imp 5236 5317
imp 5318 89
imp 5319 89
imp 240 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
= 174 2048
imp 5329 89
all 5330
imp 5331 89
imp 5332 1346
all 5333
all 5334
s 1543
* 5336 5
s 5337
= 744 5338
imp 5339 89
all 5340
imp 5341 89
* 1 5338
+ 5343 117
= 17 5344
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
imp 5342 5349
imp 5350 89
imp 5351 89
imp 5335 5352
imp 5353 89
imp 5354 89
imp 240 5355
imp 5356 89
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
imp 1941 5287
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
imp 5363 5368
imp 872 1911
all 5370
all 5371
imp 5372 1160
imp 5373 89
imp 5374 89
imp 240 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
* 1 603
= 5 5384
imp 5385 89
imp 3672 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
imp 5383 5391
all 5392
spec 1182 132 1649
spec 5393 117 5394
spec 5369 5 5395
mp 5328 5396 1649
* 17 596
= 5398 1
mp 5299 1649 1649
intro 5400
intro 5401
mp 5301 1649 5402
intro 5403
dne 5404
subst 1304 17 2961 5405 4081
= 5398 5285
= 1976 1916
imp 5408 89
all 5409
imp 5410 89
+ 1921 260
= 17 5412
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
imp 5411 5417
imp 5418 89
imp 5419 89
imp 1914 5420
imp 5421 89
imp 5422 89
imp 240 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
all 5429
imp 5430 89
imp 1941 1485
imp 5431 5432
= 298 2050
imp 5434 89
all 5435
imp 5436 89
+ 2055 132
= 17 5438
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
imp 5437 5443
imp 5444 89
imp 5445 89
imp 2047 5446
imp 5447 89
imp 5448 89
imp 240 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
imp 2075 109
imp 5457 5458
all 5459
spec 5460 5 1649
spec 5433 1 5461
= 117 261
imp 5463 89
imp 2137 5464
mp 2137 1649 1649
intro 5466
intro 5467
mp 5465 1649 5468
intro 5469
dne 5470
mp 2137 5462 5471
mp 1570 1649 1649
intro 5473
intro 5474
mp 5301 1649 5475
intro 5476
dne 5477
mp 1570 5472 5478
refl 261
law 5480
subst 5407 5 1 5479 5481
subst 5399 2961 17 5406 5482
mp 5463 1649 1649
intro 5484
intro 5485
mp 5465 1649 5486
intro 5487
dne 5488
subst 4575 261 17 5483 5489
mp 3051 1649 5490
intro 5491
gen 5492
mp 5304 5397 5493
intro 5494
dne 5495
mp 37 1649 5496
intro 5497
gen 5498
mp 5229 5298 5499
intro 5500
dne 5501
intro 5502
intro 5503
gen 5504
gen 5505
intro 5506
gen 5507
mp 5184 5223 5508
gen 5509
mp 1259 5154 5510
intro 5511
= 5 51
s 4111
= 298 5514
imp 5515 89
all 5516
imp 5517 89
* 1 5514
+ 5519 132
= 117 5520
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
imp 5518 5525
imp 5526 89
= 7 5514
imp 5528 89
all 5529
imp 5530 89
+ 5519 5
= 117 5532
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
imp 5531 5537
imp 5538 89
imp 5539 3100
imp 5527 5540
s 4121
= 174 5542
imp 5543 89
all 5544
imp 5545 89
* 1 5542
+ 5547 17
= 132 5548
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
imp 5546 5553
imp 5554 89
= 7 5542
imp 5556 89
all 5557
imp 5558 89
+ 5547 5
= 132 5560
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
imp 5559 5565
imp 5566 89
imp 5567 109
imp 5555 5568
all 5569
= 596 546
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
imp 544 5575
imp 5576 89
= 596 696
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
imp 695 5582
imp 5583 89
imp 5584 109
imp 5577 5585
all 5586
all 5587
all 5588
spec 709 5 1649
spec 5589 1 5590
spec 707 0 5591
spec 5570 17 5592
spec 5541 51 5593
mp 1214 5594 1649
mp 240 5595 1649
intro 5596
mp 1214 1649 1649
intro 5598
intro 5599
mp 1216 1649 5600
intro 5601
dne 5602
mp 1214 5597 5603
intro 5604
mp 1202 1649 1649
intro 5606
intro 5607
mp 1216 1649 5608
intro 5609
dne 5610
mp 1202 5605 5611
intro 5612
mp 1217 1649 1649
intro 5614
intro 5615
mp 1219 1649 5616
intro 5617
dne 5618
mp 1217 5613 5619
intro 5620
mp 240 1649 1649
intro 5622
intro 5623
mp 1219 1649 5624
intro 5625
dne 5626
mp 240 5621 5627
intro 5628
mp 1220 5629 1649
mp 4070 1649 5630
intro 5631
gen 5632
mp 1222 1649 5633
intro 5634
dne 5635
mp 5513 1649 5636
intro 5637
gen 5638
mp 1225 1649 5639
intro 5640
dne 5641
intro 5642
gen 5643
gen 5644
mp 1229 5512 5645
intro 5646
imp 5229 89
= 117 2961
imp 5649 89
imp 1570 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
* 642 17
s 5656
= 7 5657
imp 5658 89
all 5659
imp 5660 89
* 1 5657
+ 5662 5
= 117 5663
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
imp 5661 5668
imp 5669 89
imp 5670 89
all 5671
= 260 252
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
imp 250 5677
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
all 5682
spec 424 5 1649
spec 5683 1 5684
spec 422 117 5685
= 132 5285
imp 5687 89
imp 1941 5688
imp 5689 89
imp 5690 89
all 5691
imp 5692 89
spec 5691 1 1649
= 132 233
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
imp 231 5699
imp 5700 89
= 596 252
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
imp 250 5706
imp 5707 89
= 596 930
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
imp 929 5713
imp 5714 89
imp 5708 5715
imp 1329 5716
all 5717
all 5718
= 174 1351
imp 5720 89
all 5721
imp 5722 89
+ 1356 17
= 132 5724
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
imp 5723 5729
imp 5730 89
imp 5731 89
imp 5719 5732
imp 5733 89
imp 5734 89
imp 5701 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
spec 1568 17 1649
= 225 5514
imp 5742 89
all 5743
imp 5744 89
+ 5519 51
= 117 5746
imp 5747 89
all 5748
imp 5749 89
imp 5750 89
imp 5745 5751
imp 5752 89
* 264 132
s 5754
= 1028 5755
imp 5756 89
all 5757
imp 5758 89
* 1 5755
+ 5760 1026
= 260 5761
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
imp 5759 5766
imp 5767 89
imp 826 5768
imp 922 5769
all 5770
all 5771
imp 5772 5671
imp 5773 89
imp 5774 89
imp 5753 5775
imp 5776 89
spec 5738 5 1649
mp 5753 1649 1649
= 744 1855
imp 5780 89
all 5781
imp 5782 89
= 7 468
imp 5784 89
all 5785
imp 5786 89
* 1 468
+ 5788 5
= 596 5789
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
imp 5787 5794
imp 5795 89
s 387
* 5797 260
s 5798
= 925 5799
imp 5800 89
all 5801
imp 5802 89
* 1 5799
+ 5804 923
= 596 5805
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
imp 5803 5810
imp 5811 89
imp 5796 5812
imp 5783 5813
* 264 596
s 5815
= 1333 5816
imp 5817 89
all 5818
imp 5819 89
* 1 5816
+ 5821 1331
= 603 5822
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
imp 5820 5827
imp 5828 89
imp 612 5829
imp 5332 5830
all 5831
spec 5832 5 1649
spec 5814 1 5833
= 2016 1543
imp 5835 89
all 5836
imp 5837 89
= 2164 5
imp 5839 89
all 5840
imp 5841 89
imp 5842 3489
imp 3110 5843
= 298 17
imp 5845 89
all 5846
imp 5847 89
imp 113 3281
imp 5848 5849
all 5850
spec 130 6 1649
spec 5851 596 5852
spec 5844 868 5853
mp 922 5854 1649
spec 107 596 1649
mp 5838 5855 5856
mp 2892 5834 5857
mp 826 5858 1649
intro 5859
intro 5860
gen 5861
gen 5862
mp 5772 1649 5863
mp 5670 5864 1649
intro 5865
mp 5774 5779 5866
intro 5867
mp 5777 5778 5868
intro 5869
mp 5740 5741 5870
intro 5871
mp 1570 1649 5872
* 2896 17
s 5874
= 1186 5875
imp 5876 89
all 5877
imp 5878 89
* 1 5875
+ 5880 1184
= 117 5881
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
imp 5879 5886
imp 5887 89
= 298 5875
imp 5889 89
all 5890
imp 5891 89
+ 5880 132
= 117 5893
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
imp 5892 5898
imp 5899 89
* 5237 117
s 5901
= 1976 5902
imp 5903 89
all 5904
imp 5905 89
* 1 5902
+ 5907 260
= 132 5908
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
imp 5906 5913
imp 5914 89
= 7 5902
imp 5916 89
all 5917
imp 5918 89
+ 5907 5
= 132 5920
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
imp 5919 5925
imp 5926 89
imp 5927 4575
imp 5915 5928
* 5336 132
s 5930
= 174 5931
imp 5932 89
all 5933
imp 5934 89
* 1 5931
+ 5936 17
= 260 5937
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
imp 5935 5942
imp 5943 89
= 7 5931
imp 5945 89
all 5946
imp 5947 89
+ 5936 5
= 260 5949
imp 5950 89
all 5951
imp 5952 89
imp 5953 89
imp 5948 5954
imp 5955 89
imp 5956 109
imp 5944 5957
all 5958
= 174 468
imp 5960 89
all 5961
imp 5962 89
+ 5788 17
= 596 5964
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
imp 5963 5969
imp 5970 89
imp 5796 109
imp 5971 5972
all 5973
all 5974
= 603 546
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
imp 544 5980
imp 5981 89
= 603 696
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 695 5987
imp 5988 89
imp 5989 109
imp 5982 5990
all 5991
all 5992
all 5993
spec 709 17 1649
spec 5994 5 5995
spec 5975 297 5996
spec 5959 117 5997
spec 5929 2961 5998
mp 5900 5999 1649
= 1976 642
imp 6001 89
all 6002
imp 6003 89
= 3409 868
imp 6005 89
all 6006
imp 6007 89
* 868 117
s 6009
= 7 6010
imp 6011 89
all 6012
imp 6013 89
* 1 6010
+ 6015 5
= 132 6016
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
imp 6014 6021
imp 6022 89
= 839 5902
imp 6024 89
all 6025
imp 6026 89
+ 5907 837
= 132 6028
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
imp 6027 6033
imp 6034 89
imp 6023 6035
imp 6008 6036
imp 2892 5769
all 6038
spec 6039 132 1649
spec 6037 1 6040
spec 97 297 1649
mp 6004 6041 6042
mp 5670 6043 1649
mp 5888 6000 6044
mp 5649 5873 6045
intro 6046
mp 5652 5694 6047
intro 6048
mp 5693 1649 6049
intro 6050
gen 6051
mp 5672 5686 6052
intro 6053
dne 6054
intro 6055
mp 1159 1649 1649
intro 6057
intro 6058
mp 1161 1649 6059
intro 6060
dne 6061
mp 1159 6056 6062
intro 6063
mp 875 1649 1649
intro 6065
intro 6066
mp 1161 1649 6067
intro 6068
dne 6069
mp 875 6064 6070
intro 6071
mp 1162 1649 1649
intro 6073
intro 6074
mp 1164 1649 6075
intro 6076
dne 6077
mp 1162 6072 6078
intro 6079
mp 1164 1649 5624
intro 6081
dne 6082
mp 240 6080 6083
intro 6084
mp 1165 6085 1649
mp 5655 1649 6086
intro 6087
gen 6088
mp 1167 1649 6089
intro 6090
dne 6091
mp 5648 1649 6092
intro 6093
gen 6094
mp 1170 1649 6095
intro 6096
dne 6097
intro 6098
gen 6099
gen 6100
gen 6101
mp 1183 5647 6102
intro 6103
= 1103 132
imp 6105 89
imp 507 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
imp 336 6114
spec 1115 5 1649
spec 6115 1 6116
spec 1802 1 1803
mp 102 6118 4286
subst 196 0 1 1649 2343
mp 196 1649 6120
intro 6121
mp 1800 6119 6122
mp 336 6117 6123
imp 1509 89
all 6125
imp 6126 89
imp 1483 89
all 6128
imp 6129 89
imp 448 6130
imp 6131 89
imp 2502 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
spec 6135 5 1649
= 2490 260
imp 6139 89
imp 1477 6140
imp 6141 89
imp 6142 89
all 6143
imp 6144 89
imp 448 6145
imp 6146 89
imp 1325 6147
imp 6148 89
imp 1125 6149
= 2525 596
imp 6151 89
imp 2523 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
imp 2519 6157
imp 6158 89
imp 1623 6159
imp 6160 89
imp 1483 6161
all 6162
= 1121 603
imp 6164 89
imp 1120 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
imp 577 6170
imp 6171 89
imp 918 6172
imp 6173 89
imp 1680 6174
all 6175
all 6176
spec 1136 117 1649
spec 6177 17 6178
spec 6163 5 6179
spec 6150 1 6180
mp 1107 6181 1649
mp 1132 6138 6182
intro 6183
mp 6137 1649 6184
intro 6185
gen 6186
mp 1109 1649 6187
intro 6188
dne 6189
mp 6127 1649 6190
intro 6191
gen 6192
mp 1112 6124 6193
intro 6194
dne 6195
mp 1145 1649 6196
intro 6197
= 0 0
imp 196 6199
+ 4263 1
= 6201 17
imp 6202 89
imp 324 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
imp 336 6208
imp 6209 89
imp 6200 6210
imp 6211 89
spec 1143 0 1649
intro 2343
mp 6200 1649 6214
imp 336 1800
spec 194 0 1649
spec 6216 1 6217
mp 336 6218 1649
subst 2324 1 0 1649 2326
mp 1799 6219 6220
intro 6221
dne 6222
intro 6223
mp 6209 6215 6224
intro 6225
mp 6212 6213 6226
intro 6227
mp 1145 1649 6228
intro 6229
mp 197 6198 6230
intro 6231
dne 6232
gen 6233
gen 6234
mp 1147 6104 6235
intro 6236
spec 6216 17 6217
= 303 173
imp 6239 89
all 6240
imp 6241 89
imp 191 336
imp 6242 6243
spec 2842 198 2843
spec 6244 17 6245
spec 3286 1 3287
mp 102 6247 4286
mp 331 6246 6248
mp 507 1649 1649
intro 6250
intro 6251
mp 1106 1649 6252
intro 6253
dne 6254
mp 507 6249 6255
mp 577 6238 6256
mp 1793 6257 5014
intro 6258
dne 6259
intro 6260
mp 918 1649 6261
spec 1126 1 1649
mp 1107 6263 1649
intro 6264
intro 6265
mp 1129 6262 6266
intro 6267
intro 6268
gen 6269
gen 6270
gen 6271
gen 6272
mp 1137 6237 6273
intro 6274
spec 426 1 1649
mp 336 6276 1649
imp 1505 89
all 6278
imp 6279 89
imp 1610 89
all 6281
imp 6282 89
subst 1012 5 198 1649 2724
= 7 173
imp 6285 89
all 6286
imp 6287 89
+ 3351 5
= 6289 132
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
imp 6288 6294
imp 6295 89
imp 6296 89
all 6297
spec 404 1 1649
spec 403 17 6299
= 7 297
imp 6301 89
all 6302
imp 6303 89
+ 1857 1
= 6305 260
imp 6306 89
imp 6304 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
= 7 642
imp 6316 89
all 6317
imp 6318 89
+ 647 1
= 6320 596
imp 6321 89
imp 6319 6322
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
spec 6328 1 1649
imp 665 6291
imp 6332 89
spec 6310 5 1649
mp 665 1649 1649
mp 6290 6335 1649
intro 6336
mp 6333 6334 6337
intro 6338
mp 6312 6331 6339
intro 6340
mp 6330 1649 6341
intro 6342
gen 6343
mp 6292 1649 6344
intro 6345
dne 6346
intro 6347
mp 6293 1649 1649
intro 6349
intro 6350
mp 6295 1649 6351
intro 6352
dne 6353
mp 6293 6348 6354
intro 6355
mp 6288 1649 1649
intro 6357
intro 6358
mp 6295 1649 6359
intro 6360
dne 6361
mp 6288 6356 6362
intro 6363
mp 6296 6364 1649
mp 6315 1649 6365
intro 6366
gen 6367
mp 6298 6300 6368
intro 6369
dne 6370
subst 6283 198 5 6284 6371
mp 6280 1649 6372
intro 6373
gen 6374
mp 201 6277 6375
intro 6376
dne 6377
intro 6378
gen 6379
gen 6380
mp 1116 6275 6381
intro 6382
imp 1171 89
all 6384
imp 6385 89
imp 1100 6386
all 6387
imp 1226 89
all 6389
imp 6390 89
ind 1100
spec 6389 51 1649
mp 295 6393 5149
intro 6394
mp 6391 6392 6395
imp 2923 89
all 6397
imp 6398 89
spec 6397 1377 1649
* 117 596
s 6401
+ 6402 1
= 6403 2898
imp 6404 89
all 6405
imp 6406 89
+ 2903 6401
= 17 6408
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
imp 6407 6413
imp 6414 89
imp 6415 89
imp 2895 6416
imp 6417 89
imp 6418 89
imp 240 6419
imp 6420 89
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
imp 1055 6427
* 117 603
s 6429
+ 6430 1
= 6431 881
imp 6432 89
all 6433
imp 6434 89
+ 886 6429
= 17 6436
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
imp 6435 6441
imp 6442 89
imp 6443 89
imp 2935 6444
imp 6445 89
imp 6446 89
imp 240 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
imp 2826 6455
all 6456
spec 909 17 1649
spec 6457 5 6458
spec 6428 1 6459
mp 867 6460 1649
mp 906 6400 6461
intro 6462
mp 6399 1649 6463
intro 6464
gen 6465
mp 1099 1649 6466
intro 6467
dne 6468
intro 6469
gen 6470
mp 6388 6396 6471
gen 6472
mp 1102 6383 6473
intro 6474
imp 1011 2324
imp 372 6476
all 6477
imp 6478 89
imp 2837 6479
imp 6480 89
imp 6481 89
= 25 51
imp 6483 89
all 6484
imp 6485 89
imp 6486 6199
imp 917 6199
imp 2756 970
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
= 70 5
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
imp 980 6498
imp 1009 6499
imp 6500 89
imp 6493 6501
imp 6502 89
imp 6503 89
imp 6488 6504
imp 6505 89
imp 6506 89
imp 6487 6507
imp 6508 89
imp 6509 89
all 6510
imp 6511 89
imp 6481 6512
imp 6482 6199
imp 6514 89
imp 6513 6515
imp 6516 89
spec 1093 0 1649
mp 6481 1649 1649
intro 6519
dne 6520
intro 6521
mp 6513 1649 6522
mp 6514 6523 6214
intro 6524
mp 6517 6518 6525
intro 6526
mp 1095 1649 6527
intro 6528
imp 1086 89
all 6530
spec 1004 1 1649
spec 1003 5 6532
imp 968 1431
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
imp 6538 1440
imp 6539 89
imp 6540 89
imp 1623 6541
imp 6542 89
imp 6543 89
imp 916 6544
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
imp 1310 6549
imp 1453 196
imp 6551 89
imp 6550 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
spec 6555 1 1649
intro 1649
mp 1087 1649 6559
mp 1018 1649 1649
intro 6561
dne 6562
intro 6563
mp 1089 6560 6564
intro 6565
mp 1092 6558 6566
intro 6567
mp 6557 1649 6568
intro 6569
gen 6570
mp 6531 6533 6571
intro 6572
dne 6573
mp 1095 1649 6574
intro 6575
mp 6482 6529 6576
intro 6577
dne 6578
gen 6579
gen 6580
mp 1097 6475 6581
intro 6582
imp 1323 915
imp 2960 970
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
imp 980 1583
imp 1388 6590
imp 6591 89
imp 6589 6592
imp 6593 89
imp 6594 89
imp 918 6595
imp 6596 89
imp 6597 89
imp 6584 6598
imp 6599 89
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
all 6604
imp 6605 89
spec 1004 5 1649
spec 6606 1 6607
imp 2960 1057
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
imp 1067 1583
imp 1388 6614
imp 6615 89
imp 6613 6616
imp 6617 89
imp 6618 89
imp 1025 6619
imp 6620 89
imp 6621 89
imp 6584 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
imp 1887 915
imp 3633 1431
imp 6632 89
imp 6633 89
all 6634
imp 6635 89
imp 1437 1955
imp 1752 6637
imp 6638 89
imp 6636 6639
imp 6640 89
imp 6641 89
imp 1623 6642
imp 6643 89
imp 6644 89
imp 6631 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
all 6651
imp 6652 89
imp 1376 1057
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 6658 6616
imp 6659 89
imp 6660 89
imp 1325 6661
imp 6662 89
imp 6663 89
imp 1324 6664
imp 6665 89
imp 6666 89
all 6667
imp 6668 89
spec 6651 5 1649
spec 6667 1 1649
mp 997 6671 1649
intro 6672
mp 6669 6670 6673
intro 6674
mp 6653 1649 6675
intro 6676
gen 6677
mp 999 1649 6678
intro 6679
dne 6680
mp 6630 1649 6681
intro 6682
gen 6683
mp 1002 6608 6684
intro 6685
dne 6686
gen 6687
gen 6688
mp 1005 6583 6689
intro 6690
imp 324 6606
all 6692
all 6693
= 7 6
imp 6695 89
all 6696
imp 6697 89
imp 6288 6606
imp 3633 970
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 980 1955
imp 1752 6705
imp 6706 89
imp 6704 6707
imp 6708 89
imp 6709 89
imp 918 6710
imp 6711 89
imp 6712 89
imp 6631 6713
imp 6714 89
imp 6715 89
all 6716
imp 6717 89
imp 6718 89
all 6719
imp 6720 89
imp 324 6721
all 6722
spec 6723 198 1649
spec 6699 1 6724
spec 97 198 1649
mp 6698 6725 6726
gen 6727
intro 6728
all 6699
imp 6693 6730
all 6731
= 7 0
imp 6733 89
all 6734
imp 6735 89
imp 6736 1003
all 6737
ind 6693
spec 186 1 1649
imp 102 191
imp 244 6741
= 744 17
imp 6743 89
all 6744
imp 6745 89
imp 113 3489
imp 6746 6747
all 6748
spec 130 198 1649
spec 6749 0 6750
spec 6742 1 6751
mp 6736 6752 1649
mp 102 6753 4286
mp 185 6740 6754
intro 6755
dne 6756
intro 6757
gen 6758
mp 6738 6739 6759
imp 1022 89
imp 914 6199
imp 915 6199
= 64 17
imp 6764 89
imp 1848 6765
imp 6766 89
imp 6767 89
all 6768
imp 6769 89
imp 4297 986
imp 979 6771
imp 6772 89
imp 6770 6773
imp 6774 89
imp 6775 89
imp 6763 6776
imp 6777 89
imp 6778 89
imp 6762 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
spec 6604 0 1649
imp 1022 6199
= 64 5
imp 6787 89
imp 2767 6788
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
imp 197 1072
imp 1066 6794
imp 6795 89
imp 6793 6796
imp 6797 89
imp 6798 89
imp 6200 6799
imp 6800 89
imp 6801 89
imp 6786 6802
imp 6803 89
spec 6782 1 1649
mp 6786 1649 6214
imp 2745 284
imp 6807 89
imp 6808 89
imp 240 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
all 6815
imp 6816 89
imp 56 89
imp 6817 6818
imp 6819 89
spec 6791 51 1649
spec 295 17 1649
mp 6817 1649 6822
mp 56 6823 5117
intro 6824
mp 6820 6821 6825
intro 6826
mp 6793 1649 6827
intro 6559
mp 6795 6828 6829
intro 6830
mp 6798 6215 6831
intro 6832
mp 6801 6806 6833
intro 6834
mp 6804 6805 6835
intro 6836
mp 6784 6785 6837
intro 6838
mp 6606 1649 6839
intro 6840
imp 3633 1057
imp 6842 89
imp 6843 89
all 6844
imp 6845 89
imp 1067 1955
imp 1752 6847
imp 6848 89
imp 6846 6849
imp 6850 89
imp 6851 89
imp 1025 6852
imp 6853 89
imp 6854 89
imp 6631 6855
imp 6856 89
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
all 6861
imp 6862 89
imp 2020 915
imp 3672 970
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
imp 980 2093
imp 2086 6870
imp 6871 89
imp 6869 6872
imp 6873 89
imp 6874 89
imp 918 6875
imp 6876 89
imp 6877 89
imp 6864 6878
imp 6879 89
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
imp 507 6886
spec 6887 1 1649
+ 227 1
= 6889 17
imp 6890 89
all 6891
imp 6892 89
= 7 227
imp 6894 89
all 6895
imp 6896 89
= 174 5514
imp 6898 89
all 6899
imp 6900 89
+ 5514 1
= 6902 5
imp 6903 89
all 6904
imp 6905 89
imp 6906 191
imp 6901 6907
s 55
spec 6749 6909 6750
spec 6908 5 6910
= 198 6909
= 6 1
imp 6913 191
spec 115 198 1649
spec 6914 6909 6915
= 1 227
= 227 1
+ 1 51
spec 15 1 1649
spec 14 51 6920
= 1 5060
= 5060 1
s 2711
= 5067 198
add0 1
law 6926
refl 6924
law 6928
subst 6925 2711 1 6927 6929
addS 1 0
law 6931
subst 6923 6924 198 6930 6932
refl 6919
law 6934
subst 6922 6919 198 6933 6935
= 227 198
refl 6909
law 6938
subst 6937 55 1 5117 6939
subst 6918 198 6919 6936 6940
subst 6918 6919 303 6921 6941
subst 6917 6909 303 6942 6939
subst 6913 6919 303 6921 6936
subst 6913 303 6909 6943 6944
mp 6912 6916 6945
mp 6897 6911 6946
= 1479 17
imp 6948 89
all 6949
imp 6950 89
= 6889 1478
imp 6952 89
all 6953
imp 6954 89
= 6902 2524
imp 6956 89
all 6957
imp 6958 89
imp 4067 6906
imp 6959 6960
+ 5542 1
= 6962 17
imp 6963 89
all 6964
imp 6965 89
= 6962 5
imp 6967 89
all 6968
imp 6969 89
imp 113 6970
imp 6966 6971
all 6972
spec 130 6909 1649
spec 6973 345 6974
spec 6961 5 6975
= 6902 2538
imp 6977 89
all 6978
imp 6979 89
imp 113 6980
imp 307 6981
imp 1388 6982
= 6902 3093
imp 6984 89
all 6985
imp 6986 89
imp 113 6987
imp 307 6988
imp 1752 6989
all 6990
= 6902 153
imp 6992 89
all 6993
imp 6994 89
imp 113 6995
imp 307 6996
imp 1066 6997
all 6998
all 6999
spec 319 51 1649
spec 7000 117 7001
spec 6991 1 7002
spec 6983 1 7003
imp 914 89
imp 1742 89
imp 7006 1477
spec 326 117 1649
spec 7007 51 7008
mp 7005 7009 1649
mp 979 7004 7010
= 981 0
mul0 117
law 7013
subst 7012 0 1 6220 7014
= 1 1478
refl 345
law 7017
subst 7016 345 5 1649 7018
subst 1485 345 0 7015 7019
mp 915 1649 7020
intro 7021
mp 196 7022 6120
intro 7023
mp 1800 6119 7024
mp 336 7011 7025
mp 97 7026 4804
mp 6955 6976 7027
= 1478 1
imp 7029 4067
spec 115 345 1649
spec 7030 5 7031
mp 1068 7032 1649
mp 6951 7028 7033
mp 6893 6947 7034
mp 324 6888 7035
imp 3672 1431
imp 7037 89
imp 7038 89
all 7039
imp 7040 89
imp 1437 2093
imp 2086 7042
imp 7043 89
imp 7041 7044
imp 7045 89
imp 7046 89
imp 1623 7047
imp 7048 89
imp 7049 89
imp 6864 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
all 7056
imp 7057 89
imp 2168 915
imp 1534 915
imp 3825 1572
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
imp 1578 2220
imp 2213 7066
imp 7067 89
imp 7065 7068
imp 7069 89
imp 7070 89
imp 7060 7071
imp 7072 89
imp 7073 89
imp 7059 7074
imp 7075 89
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
all 7080
imp 7081 89
+ 802 1
= 7083 51
imp 7084 89
all 7085
imp 7086 89
imp 7087 915
imp 1889 915
v n14
* 5 7090
s 7091
+ 7092 1
= 7093 266
imp 7094 89
all 7095
imp 7096 89
+ 271 7091
= 132 7098
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
imp 7097 7103
imp 7104 89
imp 259 7105
imp 922 7106
all 7107
all 7108
imp 7109 957
imp 7110 89
imp 7111 89
imp 240 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
imp 7120 1943
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
= 225 802
imp 7126 89
all 7127
imp 7128 89
* 802 1
= 7130 5
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
imp 1949 7135
imp 7129 7136
imp 7137 89
imp 7125 7138
imp 7139 89
imp 7140 89
imp 7089 7141
imp 7142 89
imp 7143 89
imp 7088 7144
imp 7145 89
imp 7146 89
all 7147
imp 7148 89
imp 7149 89
all 7150
imp 7151 89
= 387 0
imp 2168 7153
imp 1534 7153
imp 5332 2188
all 7156
all 7157
imp 7158 5352
imp 7159 89
imp 7160 89
imp 240 7161
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
all 7167
imp 7168 89
imp 7169 1572
imp 7170 89
imp 7171 89
all 7172
imp 7173 89
imp 7174 7068
imp 7175 89
imp 7176 89
imp 7155 7177
imp 7178 89
imp 7179 89
imp 7154 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
spec 7150 173 1649
= 173 0
imp 2020 7187
imp 1414 7187
imp 5233 2044
all 7190
all 7191
imp 7192 5253
imp 7193 89
imp 7194 89
imp 240 7195
imp 7196 89
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
all 7201
imp 7202 89
= 1377 260
imp 7204 89
imp 7203 7205
imp 7206 89
imp 7207 89
all 7208
imp 7209 89
imp 1437 3611
imp 2086 7211
imp 7212 89
imp 7210 7213
imp 7214 89
imp 7215 89
imp 7189 7216
imp 7217 89
imp 7218 89
imp 7188 7219
imp 7220 89
spec 7183 5 1649
mp 2020 1649 1649
intro 7223
dne 7224
intro 7225
mp 7188 1649 7226
mp 1414 1649 1649
intro 7228
dne 7229
intro 7230
mp 7189 1649 7231
imp 2892 1911
all 7233
all 7234
* 117 802
s 7236
+ 7237 1
= 7238 2898
imp 7239 89
all 7240
imp 7241 89
+ 2903 7236
= 17 7243
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
imp 7242 7248
imp 7249 89
imp 7250 89
imp 7235 7251
imp 7252 89
imp 7253 89
imp 240 7254
imp 7255 89
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
all 7260
imp 7261 89
* 5285 5
= 7263 132
imp 7264 89
imp 7262 7265
imp 7266 89
spec 7208 5285 1649
* 117 1330
s 7269
+ 7270 1
= 7271 5239
imp 7272 89
all 7273
imp 7274 89
+ 5244 7269
= 17 7276
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
imp 7275 7281
imp 7282 89
imp 7283 89
imp 7192 7284
imp 7285 89
imp 7286 89
imp 240 7287
imp 7288 89
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
all 7293
imp 7294 89
imp 2419 7295
imp 762 2188
all 7297
all 7298
imp 7299 856
imp 7300 89
imp 7301 89
imp 240 7302
imp 7303 89
imp 7304 89
all 7305
imp 7306 89
imp 7307 89
all 7308
imp 7309 89
imp 872 2188
all 7311
all 7312
* 117 1895
s 7314
+ 7315 1
= 7316 881
imp 7317 89
all 7318
imp 7319 89
+ 886 7314
= 17 7321
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
imp 7320 7326
imp 7327 89
imp 7328 89
imp 7313 7329
imp 7330 89
imp 7331 89
imp 240 7332
imp 7333 89
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
all 7338
imp 7339 89
imp 7310 7340
all 7341
spec 909 596 1649
spec 7342 17 7343
spec 7296 1 7344
mp 3633 7345 1649
mp 7262 1649 7346
* 837 17
= 7348 1
* 596 64
* 603 3706
= 7351 1
* 596 117
= 7351 2088
refl 7350
law 7355
subst 7354 64 117 1649 7356
subst 7352 7353 132 1649 7357
* 1 1184
= 1 7351
* 1 3093
* 5 4632
= 7362 59
= 2088 5384
spec 66 596 1649
spec 7364 5 7365
refl 7361
law 7367
subst 7363 3093 1184 7366 7368
* 837 1
* 5 2088
= 7370 7371
spec 86 1 1649
spec 85 596 7373
spec 7372 5 7374
* 1950 5
* 3121 17
= 7377 1377
spec 7364 1 7365
refl 7376
law 7380
subst 7378 1950 5285 7379 7381
= 1 7377
* 3121 1
* 603 59
= 7384 7385
* 3148 1
* 769 59
= 7387 7388
all 7389
spec 86 596 1649
spec 7390 1 7391
spec 7386 5 7392
subst 7383 7376 7350 7393 7381
subst 7352 7376 7263 7382 7394
subst 7352 7263 7361 7375 7395
subst 7352 7361 7359 7369 7396
subst 7360 7350 7359 7397 7356
subst 7349 7361 7359 7369 7375
subst 7349 7359 7350 7398 7399
subst 7349 7350 132 7358 7400
mp 7264 7347 7401
intro 7402
mp 7267 7268 7403
intro 7404
mp 7210 1649 7405
mp 2086 1649 1649
= 2088 0
refl 117
law 7409
subst 1526 117 0 1649 7410
mul0 596
law 7412
subst 7408 0 117 7411 7413
* 603 132
= 1 7415
refl 7353
law 7417
subst 7416 7353 132 1649 7418
subst 3327 7353 0 7414 7419
mp 1414 1649 7420
intro 7421
mp 1067 7407 7422
intro 7423
intro 7424
mp 7212 7406 7425
intro 7426
mp 7215 7232 7427
intro 7428
mp 7218 7227 7429
intro 7430
mp 7221 7222 7431
intro 7432
mp 7185 7186 7433
intro 7434
intro 7435
mp 969 1649 1649
intro 7437
intro 7438
mp 6700 1649 7439
intro 7440
dne 7441
mp 969 7436 7442
intro 7443
mp 3633 1649 1649
intro 7445
intro 7446
mp 6700 1649 7447
intro 7448
dne 7449
mp 3633 7444 7450
intro 7451
mp 6701 7452 1649
mp 7152 1649 7453
intro 7454
gen 7455
mp 6703 1649 7456
intro 7457
dne 7458
intro 7459
mp 6706 1649 1649
intro 7461
intro 7462
mp 6708 1649 7463
intro 7464
dne 7465
mp 6706 7460 7466
intro 7467
mp 6704 1649 1649
intro 7469
intro 7470
mp 6708 1649 7471
intro 7472
dne 7473
mp 6704 7468 7474
intro 7475
mp 6709 1649 1649
intro 7477
intro 7478
mp 6711 1649 7479
intro 7480
dne 7481
mp 6709 7476 7482
intro 7483
mp 6711 1649 3247
intro 7485
dne 7486
mp 918 7484 7487
intro 7488
mp 6712 1649 1649
intro 7490
intro 7491
mp 6714 1649 7492
intro 7493
dne 7494
mp 6712 7489 7495
intro 7496
mp 6631 1649 1649
intro 7498
intro 7499
mp 6714 1649 7500
intro 7501
dne 7502
mp 6631 7497 7503
intro 7504
mp 6715 7505 1649
mp 7082 1649 7506
intro 7507
gen 7508
mp 6717 1649 7509
intro 7510
dne 7511
mp 7058 1649 7512
intro 7513
gen 7514
mp 6720 7036 7515
intro 7516
dne 7517
mp 6863 1649 7518
intro 7519
gen 7520
mp 1070 1649 7521
intro 7522
dne 7523
mp 6606 1649 7524
intro 7525
mp 1072 6841 7526
intro 7527
dne 7528
mp 6606 1649 7529
intro 7530
mp 196 1649 1649
intro 7532
dne 7533
intro 7534
intro 7535
mp 6795 6828 7536
intro 7537
mp 6798 6215 7538
intro 7539
mp 6801 6806 7540
intro 7541
mp 6804 6805 7542
intro 7543
mp 6784 6785 7544
intro 7545
mp 6606 1649 7546
intro 7547
mp 197 7531 7548
intro 7549
dne 7550
mp 6606 1649 7551
intro 7552
= 225 51
imp 7554 89
all 7555
imp 7556 89
spec 186 51 1649
imp 714 2837
imp 979 7559
imp 113 2837
imp 1009 7561
all 7562
spec 130 224 1649
spec 7563 17 7564
spec 7560 51 7565
mp 1066 7566 1649
mp 1022 7567 1649
mp 7557 7558 7568
intro 7569
dne 7570
intro 7571
intro 7572
mp 6795 6828 7573
intro 7574
mp 6798 6215 7575
intro 7576
mp 6801 6806 7577
intro 7578
mp 6804 6805 7579
intro 7580
mp 6784 6785 7581
intro 7582
mp 6606 1649 7583
intro 7584
mp 6761 7553 7585
intro 7586
dne 7587
intro 7588
imp 1120 6886
spec 7590 1 1649
imp 126 191
imp 819 7592
spec 6749 5 6750
spec 7593 17 7594
mp 324 7595 1649
= 744 6
imp 7597 89
all 7598
imp 7599 89
imp 7600 126
spec 222 5 1649
spec 7601 17 7602
mp 665 7603 1649
mp 463 7596 7604
mp 507 7591 7605
intro 7606
gen 7607
mp 6723 7589 7608
intro 7609
gen 7610
intro 7611
gen 7612
mp 6732 6760 7613
mp 6694 6729 7614
gen 7615
mp 1005 6691 7616
intro 7617
* 132 596
s 7619
+ 7620 1
= 7621 2898
imp 7622 89
all 7623
imp 7624 89
+ 2903 7619
= 17 7626
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
imp 7625 7631
imp 7632 89
imp 7633 89
imp 2895 7634
imp 7635 89
imp 7636 89
imp 240 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
all 7643
imp 7644 89
* 260 603
s 7646
+ 7647 1
= 7648 5239
imp 7649 89
all 7650
imp 7651 89
+ 5244 7646
= 17 7653
imp 7654 89
all 7655
imp 7656 89
imp 7657 89
imp 7652 7658
imp 7659 89
imp 7660 89
imp 5236 7661
imp 7662 89
imp 7663 89
imp 240 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
imp 7669 89
all 7670
imp 7671 89
= 7 465
imp 7673 89
all 7674
imp 7675 89
* 1 465
+ 7677 5
= 596 7678
imp 7679 89
all 7680
imp 7681 89
imp 7682 89
imp 7676 7683
imp 7684 89
imp 7685 259
imp 5233 7686
all 7687
all 7688
imp 7689 89
imp 7660 7690
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
all 7696
imp 612 259
imp 5332 7698
all 7699
all 7700
imp 7701 89
imp 5351 7702
imp 7703 89
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
all 7708
imp 7709 89
* 17 132
= 802 771
imp 7712 89
all 7713
imp 7714 89
imp 7715 89
imp 768 7716
imp 7717 89
imp 7718 259
imp 762 7719
all 7720
all 7721
imp 7722 89
imp 758 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
all 7731
all 7732
spec 794 5 1649
spec 7733 1 7734
spec 792 387 7735
spec 7710 7711 7736
* 596 769
s 7738
+ 7739 1
= 7740 5338
imp 7741 89
all 7742
imp 7743 89
+ 5343 7738
= 17 7745
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
imp 7744 7750
imp 7751 89
imp 7752 89
imp 5335 7753
imp 7754 89
imp 7755 89
imp 240 7756
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
all 7762
imp 7763 89
s 1330
= 174 7765
imp 7766 89
all 7767
imp 7768 89
imp 7769 1911
all 7770
all 7771
* 603 802
s 7773
+ 7774 1
s 1855
* 7776 5
s 7777
= 7775 7778
imp 7779 89
all 7780
imp 7781 89
* 1 7778
+ 7783 7773
= 17 7784
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
imp 7782 7789
imp 7790 89
imp 7791 89
imp 7772 7792
imp 7793 89
imp 7794 89
imp 240 7795
imp 7796 89
imp 7797 89
all 7798
imp 7799 89
imp 7800 89
all 7801
imp 7802 89
= 117 233
imp 7804 89
all 7805
imp 7806 89
imp 7807 89
imp 231 7808
imp 7809 89
= 260 1338
imp 7811 89
all 7812
imp 7813 89
imp 7814 89
imp 1337 7815
imp 7816 89
imp 5679 7817
imp 5332 7818
all 7819
all 7820
= 117 7745
imp 7822 89
all 7823
imp 7824 89
imp 7825 89
imp 7744 7826
imp 7827 89
imp 7828 89
imp 7821 7829
imp 7830 89
imp 7831 89
imp 7810 7832
imp 7833 89
imp 7834 89
all 7835
imp 7836 89
spec 7801 5 1649
spec 7835 1 1649
= 225 5542
imp 7840 89
all 7841
imp 7842 89
+ 5547 51
= 132 7844
imp 7845 89
all 7846
imp 7847 89
imp 7848 89
imp 7843 7849
imp 7850 89
= 303 868
imp 7852 89
all 7853
imp 7854 89
= 303 1543
imp 7856 89
all 7857
imp 7858 89
s 4152
= 7 7860
imp 7861 89
all 7862
imp 7863 89
* 1 7860
+ 7865 5
= 260 7866
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
imp 7864 7871
imp 7872 89
imp 7873 5539
imp 7859 7874
spec 7688 0 1649
spec 7875 51 7876
spec 331 260 1649
mp 7855 7877 7878
mp 7851 7879 1649
mp 240 1649 7880
= 5 603
imp 7882 89
* 264 260
s 7884
= 925 7885
imp 7886 89
all 7887
imp 7888 89
* 1 7885
+ 7890 923
= 596 7891
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
imp 7889 7896
imp 7897 89
+ 264 1
= 7899 1855
imp 7900 89
all 7901
imp 7902 89
+ 5797 1
= 7904 2048
imp 7905 89
all 7906
imp 7907 89
* 5797 596
s 7909
= 7 7910
imp 7911 89
all 7912
imp 7913 89
* 1 7910
+ 7915 5
= 603 7916
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
imp 7914 7921
imp 7922 89
* 5797 132
s 7924
= 7 7925
imp 7926 89
all 7927
imp 7928 89
* 1 7925
+ 7930 5
= 260 7931
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
imp 7929 7936
imp 7937 89
imp 7923 7938
imp 7908 7939
* 1 769
imp 778 7685
imp 7769 7942
all 7943
spec 7944 6 1649
spec 7940 7941 7945
= 7904 6
imp 7947 89
all 7948
imp 7949 89
imp 3489 7950
spec 180 6 1649
spec 7951 603 7952
mp 1329 7953 1649
mp 7903 7946 7954
* 387 596
s 7956
= 7 7957
imp 7958 89
all 7959
imp 7960 89
* 1 7957
+ 7962 5
= 603 7963
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
imp 7961 7968
imp 7969 89
= 1333 7910
imp 7971 89
all 7972
imp 7973 89
+ 7915 1331
= 603 7975
imp 7976 89
all 7977
imp 7978 89
imp 7979 89
imp 7974 7980
imp 7981 89
imp 7970 7982
imp 3137 7983
* 264 603
s 7985
= 1898 7986
imp 7987 89
all 7988
imp 7989 89
* 1 7986
+ 7991 1896
= 769 7992
imp 7993 89
all 7994
imp 7995 89
imp 7996 89
imp 7990 7997
imp 7998 89
imp 778 7999
imp 1894 8000
all 8001
spec 8002 5 1649
spec 7984 1 8003
mp 1329 8004 1649
all 7944
s 1895
= 174 8007
imp 8008 89
all 8009
imp 8010 89
imp 8011 812
all 8012
all 8013
= 744 2048
imp 8015 89
all 8016
imp 8017 89
imp 703 7970
imp 8018 8019
imp 8014 8020
s 2028
= 174 8022
imp 8023 89
all 8024
imp 8025 89
* 173 802
s 8027
= 7 8028
imp 8029 89
all 8030
imp 8031 89
* 1 8028
+ 8033 5
= 1330 8034
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
imp 8032 8039
imp 8040 89
imp 8041 778
imp 8026 8042
all 8043
all 8044
imp 7685 778
imp 7769 8046
imp 8045 8047
all 8048
* 173 1330
s 8050
= 7 8051
imp 8052 89
all 8053
imp 8054 89
* 1 8051
+ 8056 5
= 1895 8057
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
imp 8055 8062
imp 8063 89
imp 8064 811
imp 595 8065
all 8066
all 8067
imp 612 811
imp 819 8069
imp 8068 8070
all 8071
all 8072
* 173 1895
s 8074
= 7 8075
imp 8076 89
all 8077
imp 8078 89
* 1 8075
+ 8080 5
= 2028 8081
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
imp 8079 8086
imp 8087 89
= 1330 605
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
imp 602 8093
imp 8094 89
imp 8088 8095
imp 595 8096
all 8097
all 8098
= 769 722
imp 8100 89
all 8101
imp 8102 89
imp 8103 89
imp 720 8104
imp 8105 89
imp 8106 8041
imp 819 8107
imp 8099 8108
all 8109
all 8110
all 8111
* 173 2028
s 8113
= 7 8114
imp 8115 89
all 8116
imp 8117 89
* 1 8114
+ 8119 5
= 2172 8120
imp 8121 89
all 8122
imp 8123 89
imp 8124 89
imp 8118 8125
imp 8126 89
imp 8127 612
imp 595 8128
all 8129
all 8130
imp 826 8064
imp 819 8132
imp 8131 8133
all 8134
all 8135
all 8136
all 8137
= 7090 804
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
imp 801 8143
imp 8144 89
imp 8145 612
imp 595 8146
all 8147
all 8148
= 2028 605
imp 8150 89
all 8151
imp 8152 89
imp 8153 89
imp 602 8154
imp 8155 89
imp 826 8156
imp 819 8157
imp 8149 8158
all 8159
all 8160
all 8161
all 8162
all 8163
spec 835 260 1649
spec 8164 132 8165
spec 8138 117 8166
spec 8112 17 8167
spec 8073 1543 8168
spec 8049 5 8169
spec 8021 1 8170
mp 8006 8171 1649
mp 5233 8172 1649
mp 259 8173 1649
mp 7685 8005 8174
mp 7898 7955 8175
intro 8176
= 25 769
imp 8178 89
all 8179
imp 8180 89
imp 1486 3489
imp 126 8182
spec 215 5 1649
spec 8183 603 8184
spec 7601 603 7602
mp 5233 8186 1649
mp 8181 8185 8187
mp 7883 8188 1649
mp 1329 8177 8189
mp 937 1649 8190
intro 8191
* 17 1330
s 8193
+ 8194 1
s 6
* 8196 132
s 8197
= 8195 8198
imp 8199 89
all 8200
imp 8201 89
* 1 8198
+ 8203 8193
= 260 8204
imp 8205 89
all 8206
imp 8207 89
imp 8208 89
imp 8202 8209
imp 8210 89
subst 1012 5 603 1649 2724
s 2048
* 8213 132
s 8214
= 1333 8215
imp 8216 89
all 8217
imp 8218 89
* 1 8215
+ 8220 1331
= 260 8221
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
imp 8219 8226
imp 8227 89
* 1855 117
s 8229
= 7 8230
imp 8231 89
all 8232
imp 8233 89
* 1 8230
+ 8235 5
= 132 8236
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
imp 8234 8241
imp 8242 89
= 1703 8230
imp 8244 89
all 8245
imp 8246 89
+ 8235 603
= 132 8248
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
imp 8247 8253
imp 8254 89
* 2048 132
s 8256
= 1856 8257
imp 8258 89
all 8259
imp 8260 89
* 1 8257
+ 8262 769
= 260 8263
imp 8264 89
all 8265
imp 8266 89
imp 8267 89
imp 8261 8268
imp 8269 89
= 7 8257
imp 8271 89
all 8272
imp 8273 89
+ 8262 5
= 260 8275
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
imp 8274 8280
imp 8281 89
imp 8282 3454
imp 8270 8283
* 7765 260
s 8285
= 174 8286
imp 8287 89
all 8288
imp 8289 89
* 1 8286
+ 8291 17
= 596 8292
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
imp 8290 8297
imp 8298 89
= 7 8286
imp 8300 89
all 8301
imp 8302 89
+ 8291 5
= 596 8304
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
imp 8303 8309
imp 8310 89
imp 8311 109
imp 8299 8312
all 8313
= 174 7957
imp 8315 89
all 8316
imp 8317 89
+ 7962 17
= 603 8319
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
imp 8318 8324
imp 8325 89
imp 7970 109
imp 8326 8327
all 8328
all 8329
= 769 546
imp 8331 89
all 8332
imp 8333 89
imp 8334 89
imp 544 8335
imp 8336 89
= 769 696
imp 8338 89
all 8339
imp 8340 89
imp 8341 89
imp 695 8342
imp 8343 89
imp 8344 109
imp 8337 8345
all 8346
all 8347
all 8348
spec 709 117 1649
spec 8349 17 8350
spec 8330 603 8351
spec 8314 596 8352
spec 8284 1 8353
* 1855 260
s 8355
= 1703 8356
imp 8357 89
all 8358
imp 8359 89
* 1 8356
+ 8361 603
= 596 8362
imp 8363 89
all 8364
imp 8365 89
imp 8366 89
imp 8360 8367
imp 8368 89
= 1856 1855
imp 8370 89
all 8371
imp 8372 89
+ 2048 1
= 8374 2048
imp 8375 89
all 8376
imp 8377 89
* 2048 596
s 8379
= 7 8380
imp 8381 89
all 8382
imp 8383 89
* 1 8380
+ 8385 5
= 603 8386
imp 8387 89
all 8388
imp 8389 89
imp 8390 89
imp 8384 8391
imp 8392 89
imp 8393 8282
imp 8378 8394
spec 7944 603 1649
spec 8395 596 8396
spec 97 1543 1649
mp 8373 8397 8398
mp 8369 8399 1649
mp 8255 8354 8400
= 174 509
imp 8402 89
all 8403
imp 8404 89
* 1 509
+ 8406 17
= 260 8407
imp 8408 89
all 8409
imp 8410 89
imp 8411 89
imp 8405 8412
imp 8413 89
subst 8414 5 603 1649 1649
mp 8243 8401 8415
subst 8228 596 1 8416 1649
subst 8211 603 5 8212 8417
mp 937 1649 8418
intro 8419
mp 7883 8192 8420
intro 8421
dne 8422
intro 8423
intro 8424
gen 8425
gen 8426
mp 5236 1649 8427
mp 7660 8428 1649
intro 8429
mp 7663 7881 8430
intro 8431
mp 7666 7839 8432
intro 8433
mp 7837 7838 8434
intro 8435
intro 8436
mp 7689 1649 1649
intro 8438
intro 8439
mp 7691 1649 8440
intro 8441
dne 8442
mp 7689 8437 8443
intro 8444
mp 7660 1649 1649
intro 8446
intro 8447
mp 7691 1649 8448
intro 8449
dne 8450
mp 7660 8445 8451
intro 8452
mp 7692 8453 1649
mp 7803 1649 8454
intro 8455
gen 8456
mp 7694 1649 8457
intro 8458
dne 8459
mp 7764 1649 8460
intro 8461
gen 8462
mp 7697 7737 8463
intro 8464
dne 8465
intro 8466
mp 758 1649 1649
intro 8468
intro 8469
mp 857 1649 8470
intro 8471
dne 8472
mp 758 8467 8473
intro 8474
mp 855 1649 1649
intro 8476
intro 8477
mp 857 1649 8478
intro 8479
dne 8480
mp 855 8475 8481
intro 8482
mp 858 1649 1649
intro 8484
intro 8485
mp 860 1649 8486
intro 8487
dne 8488
mp 858 8483 8489
intro 8490
mp 860 1649 5624
intro 8492
dne 8493
mp 240 8491 8494
intro 8495
mp 861 8496 1649
mp 7672 1649 8497
intro 8498
gen 8499
mp 863 1649 8500
intro 8501
dne 8502
mp 7645 1649 8503
intro 8504
gen 8505
mp 866 1649 8506
intro 8507
dne 8508
intro 8509
gen 8510
gen 8511
gen 8512
mp 910 7618 8513
intro 8514
* 387 603
s 8516
= 7 8517
imp 8518 89
all 8519
imp 8520 89
* 1 8517
+ 8522 5
= 769 8523
imp 8524 89
all 8525
imp 8526 89
imp 8527 89
imp 8521 8528
imp 8529 89
imp 8530 89
all 8531
imp 811 89
all 8533
imp 8534 89
= 1330 252
imp 8536 89
all 8537
imp 8538 89
imp 8539 89
imp 250 8540
imp 8541 89
imp 8542 89
all 8543
imp 8544 89
all 8545
spec 424 596 1649
spec 8546 260 8547
spec 8535 5 8548
= 174 8517
imp 8550 89
all 8551
imp 8552 89
+ 8522 17
= 769 8554
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
imp 8553 8559
imp 8560 89
* 297 769
s 8562
= 7 8563
imp 8564 89
all 8565
imp 8566 89
* 1 8563
+ 8568 5
= 802 8569
imp 8570 89
all 8571
imp 8572 89
imp 8573 89
imp 8567 8574
imp 8575 89
* 297 596
s 8577
= 174 8578
imp 8579 89
all 8580
imp 8581 89
* 1 8578
+ 8583 17
= 603 8584
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
imp 8582 8589
imp 8590 89
= 7 8578
imp 8592 89
all 8593
imp 8594 89
+ 8583 5
= 603 8596
imp 8597 89
all 8598
imp 8599 89
imp 8600 89
imp 8595 8601
imp 8602 89
imp 8603 109
imp 8591 8604
* 642 603
s 8606
= 174 8607
imp 8608 89
all 8609
imp 8610 89
* 1 8607
+ 8612 17
= 769 8613
imp 8614 89
all 8615
imp 8616 89
imp 8617 89
imp 8611 8618
imp 8619 89
= 7 8607
imp 8621 89
all 8622
imp 8623 89
+ 8612 5
= 769 8625
imp 8626 89
all 8627
imp 8628 89
imp 8629 89
imp 8624 8630
imp 8631 89
imp 8632 109
imp 8620 8633
all 8634
* 387 769
s 8636
= 174 8637
imp 8638 89
all 8639
imp 8640 89
* 1 8637
+ 8642 17
= 802 8643
imp 8644 89
all 8645
imp 8646 89
imp 8647 89
imp 8641 8648
imp 8649 89
= 7 8637
imp 8651 89
all 8652
imp 8653 89
+ 8642 5
= 802 8655
imp 8656 89
all 8657
imp 8658 89
imp 8659 89
imp 8654 8660
imp 8661 89
imp 8662 109
imp 8650 8663
all 8664
all 8665
= 1330 546
imp 8667 89
all 8668
imp 8669 89
imp 8670 89
imp 544 8671
imp 8672 89
= 1330 696
imp 8674 89
all 8675
imp 8676 89
imp 8677 89
imp 695 8678
imp 8679 89
imp 8680 109
imp 8673 8681
all 8682
all 8683
all 8684
spec 709 260 1649
spec 8685 132 8686
spec 8666 17 8687
spec 8635 1 8688
spec 8605 5 8689
= 744 132
imp 8691 89
all 8692
imp 8693 89
= 298 260
imp 8695 89
all 8696
imp 8697 89
imp 8576 8603
imp 8698 8699
imp 762 8042
all 8701
spec 8702 17 1649
spec 8700 1 8703
mp 8694 8704 1649
mp 8530 8705 1649
mp 5796 8690 8706
mp 5971 8707 1649
subst 8576 1 5 8708 1649
mp 8561 1649 8709
intro 8710
gen 8711
mp 8532 8549 8712
intro 8713
dne 8714
intro 8715
intro 8716
intro 8717
gen 8718
gen 8719
gen 8720
gen 8721
gen 8722
gen 8723
gen 8724
mp 836 8515 8725
intro 8726
imp 452 372
imp 336 8728
all 8729
+ 260 17
+ 8731 1
= 8732 5
imp 8733 89
all 8734
imp 8735 89
imp 8736 89
imp 8730 8737
imp 8738 89
imp 8739 89
imp 336 8740
imp 8741 89
imp 8742 89
all 8743
+ 596 117
+ 8745 1
= 8746 5
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
imp 375 8751
imp 8752 89
imp 8753 89
imp 336 8754
imp 8755 89
imp 8756 89
all 8757
imp 8758 89
spec 385 118 1649
spec 8759 5 8760
imp 811 259
imp 922 8762
all 8763
all 8764
imp 8765 89
imp 1241 8766
imp 8767 89
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
all 8772
imp 8773 89
imp 778 729
imp 762 8775
all 8776
all 8777
imp 8778 89
all 8779
= 8 260
imp 8781 89
all 8782
imp 8783 89
imp 8784 372
imp 336 8785
all 8786
imp 811 729
imp 922 8788
all 8789
all 8790
imp 8791 89
all 8792
imp 8793 89
imp 1782 8794
imp 8787 8795
imp 336 8796
= 2016 5
imp 8798 89
all 8799
imp 8800 89
imp 8041 729
imp 595 8802
all 8803
all 8804
imp 8805 89
all 8806
imp 8807 89
imp 8801 8808
imp 375 8809
imp 336 8810
all 8811
= 1895 605
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
imp 602 8817
imp 8818 89
imp 8819 729
imp 595 8820
all 8821
all 8822
imp 8823 89
all 8824
imp 8825 89
imp 5842 8826
imp 375 8827
imp 336 8828
all 8829
all 8830
spec 742 132 1649
spec 8831 117 8832
spec 8812 17 8833
spec 8797 1 8834
mp 336 8835 1649
mp 8730 8836 1649
= 1319 8731
imp 8838 89
all 8839
imp 8840 89
= 1778 8745
imp 8842 89
all 8843
imp 8844 89
imp 8750 1782
imp 8845 8846
= 2016 17
imp 8848 89
all 8849
imp 8850 89
imp 113 8801
imp 8851 8852
all 8853
+ 132 5
spec 130 132 1649
spec 8854 8855 8856
spec 8847 1 8857
= 8855 8855
spec 8839 5 1649
refl 8855
law 8861
mp 8859 8860 8862
intro 8863
mp 8841 8858 8864
mp 8736 8865 1649
mp 1742 8837 8866
imp 8041 259
imp 1329 8868
all 8869
all 8870
imp 8871 89
imp 1988 8872
imp 8873 89
imp 8874 89
all 8875
imp 8876 89
imp 8877 89
all 8878
imp 8879 89
* 642 117
s 8881
= 298 8882
imp 8883 89
all 8884
imp 8885 89
* 1 8882
+ 8887 132
= 5 8888
imp 8889 89
all 8890
imp 8891 89
imp 8892 89
imp 8886 8893
imp 8894 89
= 132 7678
imp 8896 89
all 8897
imp 8898 89
imp 8899 89
imp 7676 8900
imp 8901 89
= 117 7678
imp 8903 89
all 8904
imp 8905 89
imp 8906 89
imp 7676 8907
imp 8908 89
imp 8902 8909
imp 922 8910
all 8911
all 8912
imp 8913 89
imp 8895 8914
imp 8915 89
imp 8916 89
all 8917
imp 8784 500
imp 336 8919
all 8920
imp 3326 581
imp 336 8922
all 8923
* 868 132
s 8925
= 174 8926
imp 8927 89
all 8928
imp 8929 89
* 1 8926
+ 8931 17
= 5 8932
imp 8933 89
all 8934
imp 8935 89
imp 8936 89
imp 8930 8937
imp 8938 89
= 260 605
imp 8940 89
all 8941
imp 8942 89
imp 8943 89
imp 602 8944
imp 8945 89
imp 8946 619
imp 1329 8947
all 8948
all 8949
imp 8950 89
imp 8939 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
imp 368 8956
imp 8924 8957
imp 577 8958
imp 368 456
imp 336 8960
all 8961
= 5 5964
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
imp 5963 8967
imp 8968 89
= 596 771
imp 8970 89
all 8971
imp 8972 89
imp 8973 89
imp 768 8974
imp 8975 89
= 117 771
imp 8977 89
all 8978
imp 8979 89
imp 8980 89
imp 768 8981
imp 8982 89
imp 8976 8983
imp 595 8984
all 8985
all 8986
imp 8987 89
imp 8969 8988
imp 8989 89
imp 8990 89
all 8991
imp 8992 89
imp 452 8993
imp 8962 8994
imp 448 8995
all 8996
spec 635 1 1649
spec 634 5 8998
spec 8997 117 8999
spec 8959 17 9000
mp 307 9001 1649
mp 8921 9002 1649
= 8746 17
imp 9004 89
all 9005
imp 9006 89
= 118 8745
imp 9008 89
all 9009
imp 9010 89
+ 603 132
= 133 9012
imp 9013 89
all 9014
imp 9015 89
+ 9012 1
= 9017 5
imp 9018 89
all 9019
imp 9020 89
imp 9021 714
imp 9016 9022
spec 3940 8731 3941
spec 9023 5 9024
+ 17 260
= 9026 8731
spec 9009 260 1649
spec 4406 260 4407
mp 9027 9028 9029
intro 9030
mp 9011 9025 9031
mp 9007 9032 1649
mp 122 9003 9033
= 3409 1545
imp 9035 89
all 9036
imp 9037 89
+ 1550 596
= 17 9039
imp 9040 89
all 9041
imp 9042 89
imp 9043 89
imp 9038 9044
imp 9045 89
imp 8064 259
imp 1539 9047
all 9048
all 9049
imp 9050 89
imp 9046 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
spec 9057 1 1649
imp 811 8909
imp 922 9061
all 9062
all 9063
imp 9064 89
imp 8895 9065
imp 9066 89
spec 8875 17 1649
mp 8895 1649 1649
= 260 7963
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
imp 7961 9074
imp 9075 89
= 132 7963
imp 9077 89
all 9078
imp 9079 89
imp 9080 89
imp 7961 9081
imp 9082 89
imp 9076 9083
imp 3110 9084
= 260 771
imp 9086 89
all 9087
imp 9088 89
imp 9089 89
imp 768 9090
imp 9091 89
imp 8976 9092
imp 1539 9093
all 9094
spec 9095 5 1649
spec 9085 1 9096
mp 922 9097 1649
* 387 802
s 9099
= 7 9100
imp 9101 89
all 9102
imp 9103 89
* 1 9100
+ 9105 5
= 1330 9106
imp 9107 89
all 9108
imp 9109 89
imp 9110 89
imp 9104 9111
imp 9112 89
imp 9113 9076
imp 3110 9114
imp 8064 8976
imp 1539 9116
all 9117
spec 9118 5 1649
spec 9115 1 9119
mp 922 9120 1649
mp 811 9121 1649
mp 8902 9098 9122
intro 9123
intro 9124
gen 9125
gen 9126
mp 9064 9069 9127
intro 9128
mp 9067 9068 9129
intro 9130
mp 8877 9060 9131
intro 9132
intro 9133
mp 8913 1649 1649
intro 9135
intro 9136
mp 8915 1649 9137
intro 9138
dne 9139
mp 8913 9134 9140
intro 9141
intro 9069
intro 9143
mp 8915 1649 9144
intro 9145
dne 9146
mp 8895 9142 9147
intro 9148
mp 8916 9149 1649
mp 9059 1649 9150
intro 9151
gen 9152
mp 8918 9034 9153
intro 9154
dne 9155
mp 8880 1649 9156
intro 9157
gen 9158
mp 8780 8867 9159
intro 9160
dne 9161
intro 9162
mp 8736 1649 1649
intro 9164
intro 9165
mp 8738 1649 9166
intro 9167
dne 9168
mp 8736 9163 9169
intro 9170
mp 8730 1649 1649
intro 9172
intro 9173
mp 8738 1649 9174
intro 9175
dne 9176
mp 8730 9171 9177
intro 9178
mp 8739 1649 1649
intro 9180
intro 9181
mp 8741 1649 9182
intro 9183
dne 9184
mp 8739 9179 9185
intro 9186
mp 336 1649 1649
intro 9188
intro 9189
mp 8741 1649 9190
intro 9191
dne 9192
mp 336 9187 9193
intro 9194
mp 8742 9195 1649
mp 8774 1649 9196
intro 9197
gen 9198
mp 8744 8761 9199
intro 9200
dne 9201
gen 9202
gen 9203
gen 9204
gen 9205
mp 795 8727 9206
intro 9207
= 174 132
imp 9209 89
all 9210
imp 9211 89
imp 778 8909
imp 9212 9213
all 9214
all 9215
imp 9216 89
all 9217
imp 9218 89
imp 368 9219
all 9220
spec 9220 5 1649
mp 4171 9222 4198
intro 9223
= 174 297
imp 9225 89
all 9226
imp 9227 89
imp 9228 9213
all 9229
all 9230
imp 9231 89
all 9232
imp 9233 89
imp 507 9234
imp 9220 9235
all 9236
imp 244 730
all 9238
all 9239
imp 9240 89
all 9241
imp 9242 89
imp 4279 9243
ind 9220
= 0 252
imp 9246 89
all 9247
imp 9248 89
imp 9249 89
imp 250 9250
imp 9251 89
imp 7685 9252
imp 244 9253
all 9254
all 9255
spec 9241 0 1649
= 174 17
imp 9258 89
all 9259
imp 9260 89
spec 186 5 1649
= 744 0
imp 9263 89
all 9264
imp 9265 89
imp 102 3489
imp 9266 9267
spec 5851 0 5852
spec 9268 5 9269
mp 244 9270 1649
spec 102 5 1649
mp 4279 9271 9272
mp 9261 9262 9273
intro 9274
dne 9275
intro 9276
intro 9277
gen 9278
gen 9279
mp 9256 9257 9280
intro 9281
intro 9282
mp 9244 9245 9283
mp 368 1649 1649
= 174 642
imp 9286 89
all 9287
imp 9288 89
imp 811 619
imp 9289 9290
all 9291
all 9292
imp 9293 89
all 9294
imp 9295 89
imp 7970 89
all 9297
imp 778 89
all 9299
imp 9300 89
= 802 252
imp 9302 89
all 9303
imp 9304 89
imp 9305 89
imp 250 9306
imp 9307 89
imp 9308 89
all 9309
imp 9310 89
all 9311
spec 424 260 1649
spec 9312 132 9313
spec 9301 5 9314
imp 8041 8983
imp 872 9316
all 9317
all 9318
imp 9319 89
all 9320
imp 9321 89
* 297 260
s 9323
= 174 9324
imp 9325 89
all 9326
imp 9327 89
* 1 9324
+ 9329 17
= 5 9330
imp 9331 89
all 9332
imp 9333 89
imp 9334 89
imp 9328 9335
imp 9336 89
imp 9092 8983
imp 762 9338
all 9339
all 9340
imp 9341 89
imp 9337 9342
imp 9343 89
imp 9344 89
all 9345
imp 8784 1731
imp 336 9347
all 9348
* 642 596
s 9350
= 174 9351
imp 9352 89
all 9353
imp 9354 89
* 1 9351
+ 9356 17
= 5 9357
imp 9358 89
all 9359
imp 9360 89
imp 9361 89
imp 9355 9362
imp 9363 89
= 596 804
imp 9365 89
all 9366
imp 9367 89
imp 9368 89
imp 801 9369
imp 9370 89
= 117 804
imp 9372 89
all 9373
imp 9374 89
imp 9375 89
imp 801 9376
imp 9377 89
imp 9371 9378
imp 922 9379
all 9380
all 9381
imp 9382 89
imp 9364 9383
imp 9384 89
imp 9385 89
all 9386
imp 9387 89
imp 8784 9388
imp 9349 9389
imp 2519 9390
= 303 596
imp 9392 89
all 9393
imp 9394 89
imp 368 1756
imp 336 9396
all 9397
= 5 8554
imp 9399 89
all 9400
imp 9401 89
imp 9402 89
imp 8553 9403
imp 9404 89
= 603 8034
imp 9406 89
all 9407
imp 9408 89
imp 9409 89
imp 8032 9410
imp 9411 89
= 117 8034
imp 9413 89
all 9414
imp 9415 89
imp 9416 89
imp 8032 9417
imp 9418 89
imp 9412 9419
imp 595 9420
all 9421
all 9422
imp 9423 89
imp 9405 9424
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
imp 3326 9429
imp 9398 9430
imp 9395 9431
all 9432
= 769 605
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
imp 602 9438
imp 9439 89
imp 9440 619
imp 595 9441
all 9442
all 9443
imp 9444 89
imp 591 9445
imp 9446 89
imp 9447 89
all 9448
imp 9449 89
imp 368 9450
imp 584 9451
imp 577 9452
all 9453
all 9454
spec 635 5 1649
spec 9455 117 9456
spec 9433 17 9457
spec 9391 1 9458
mp 448 9459 1649
= 8 603
imp 9461 89
all 9462
imp 9463 89
imp 9464 1731
imp 336 9465
spec 9466 1 1649
mp 336 9467 1649
= 133 596
imp 9469 89
all 9470
imp 9471 89
= 25 260
imp 9473 89
all 9474
imp 9475 89
imp 1742 113
imp 9476 9477
spec 130 1 1649
spec 129 117 9479
spec 9478 260 9480
mp 452 9481 1649
mp 9472 9482 1649
mp 3326 9468 9483
intro 9484
intro 9485
gen 9486
mp 459 9460 9487
= 2016 132
imp 9489 89
all 9490
imp 9491 89
imp 5842 113
imp 8181 9493
spec 129 596 9479
spec 9494 117 9495
* 297 603
s 9497
= 7 9498
imp 9499 89
all 9500
imp 9501 89
* 1 9498
+ 9503 5
= 769 9504
imp 9505 89
all 9506
imp 9507 89
imp 9508 89
imp 9502 9509
imp 9510 89
= 8 769
imp 9512 89
all 9513
imp 9514 89
imp 9511 9515
= 8 802
imp 9517 89
all 9518
imp 9519 89
imp 811 9520
all 9521
= 8 1330
imp 9523 89
all 9524
imp 9525 89
imp 8542 9526
all 9527
all 9528
spec 640 596 1649
spec 9529 260 9530
spec 9522 17 9531
spec 9516 1 9532
mp 7970 9533 1649
mp 9464 9496 9534
mp 9492 9535 1649
mp 452 9488 9536
imp 8064 9378
imp 2892 9538
all 9539
all 9540
imp 9541 89
all 9542
imp 9543 89
spec 9542 1 1649
= 5 260
imp 9546 89
= 744 603
imp 9548 89
all 9549
imp 9550 89
= 596 8655
imp 9552 89
all 9553
imp 9554 89
imp 9555 89
imp 8654 9556
imp 9557 89
= 132 8655
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
imp 8654 9563
imp 9564 89
imp 9558 9565
imp 9551 9566
= 260 8034
imp 9568 89
all 9569
imp 9570 89
imp 9571 89
imp 8032 9572
imp 9573 89
imp 9412 9574
imp 1329 9575
all 9576
spec 9577 5 1649
spec 9567 1 9578
mp 762 9579 1649
* 387 1330
s 9581
= 7 9582
imp 9583 89
all 9584
imp 9585 89
* 1 9582
+ 9587 5
= 1895 9588
imp 9589 89
all 9590
imp 9591 89
imp 9592 89
imp 9586 9593
imp 9594 89
imp 9595 9558
imp 9551 9596
imp 8088 9412
imp 1329 9598
all 9599
spec 9600 5 1649
spec 9597 1 9601
mp 762 9602 1649
mp 8041 9603 1649
mp 9092 9580 9604
intro 9605
= 25 596
imp 9607 89
all 9608
imp 9609 89
spec 8183 260 8184
spec 7601 260 7602
mp 872 9612 1649
mp 9610 9611 9613
mp 9547 9614 1649
mp 762 9606 9615
mp 8983 1649 9616
intro 9617
* 6 769
s 9619
= 174 9620
imp 9621 89
all 9622
imp 9623 89
* 1 9620
+ 9625 17
= 132 9626
imp 9627 89
all 9628
imp 9629 89
imp 9630 89
imp 9624 9631
imp 9632 89
subst 1012 5 260 1649 2724
* 868 802
s 9635
= 7 9636
imp 9637 89
all 9638
imp 9639 89
* 1 9636
+ 9641 5
= 1330 9642
imp 9643 89
all 9644
imp 9645 89
imp 9646 89
imp 9640 9647
imp 9648 89
* 1543 769
s 9650
= 7 9651
imp 9652 89
all 9653
imp 9654 89
* 1 9651
+ 9656 5
= 132 9657
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
imp 9655 9662
imp 9663 89
= 298 9636
imp 9665 89
all 9666
imp 9667 89
+ 9641 132
= 1330 9669
imp 9670 89
all 9671
imp 9672 89
imp 9673 89
imp 9668 9674
imp 9675 89
* 1543 1330
s 9677
= 1976 9678
imp 9679 89
all 9680
imp 9681 89
* 1 9678
+ 9683 260
= 1895 9684
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
imp 9682 9689
imp 9690 89
= 7 9678
imp 9692 89
all 9693
imp 9694 89
+ 9683 5
= 1895 9696
imp 9697 89
all 9698
imp 9699 89
imp 9700 89
imp 9695 9701
imp 9702 89
imp 9703 4575
imp 9691 9704
* 1855 1895
s 9706
= 174 9707
imp 9708 89
all 9709
imp 9710 89
* 1 9707
+ 9712 17
= 2028 9713
imp 9714 89
all 9715
imp 9716 89
imp 9717 89
imp 9711 9718
imp 9719 89
= 7 9707
imp 9721 89
all 9722
imp 9723 89
+ 9712 5
= 2028 9725
imp 9726 89
all 9727
imp 9728 89
imp 9729 89
imp 9724 9730
imp 9731 89
imp 9732 109
imp 9720 9733
all 9734
* 387 2028
s 9736
= 174 9737
imp 9738 89
all 9739
imp 9740 89
* 1 9737
+ 9742 17
= 2172 9743
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
imp 9741 9748
imp 9749 89
= 7 9737
imp 9751 89
all 9752
imp 9753 89
+ 9742 5
= 2172 9755
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
imp 9754 9760
imp 9761 89
imp 9762 109
imp 9750 9763
all 9764
all 9765
= 7090 546
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
imp 544 9771
imp 9772 89
= 7090 696
imp 9774 89
all 9775
imp 9776 89
imp 9777 89
imp 695 9778
imp 9779 89
imp 9780 109
imp 9773 9781
all 9782
all 9783
all 9784
spec 709 802 1649
spec 9785 769 9786
spec 9766 260 9787
spec 9735 117 9788
spec 9705 1 9789
mp 9676 9790 1649
mp 9649 9791 1649
subst 9664 117 1 9792 1649
intro 9793
* 6 1330
s 9795
= 174 9796
imp 9797 89
all 9798
imp 9799 89
* 1 9796
+ 9801 17
= 1895 9802
imp 9803 89
all 9804
imp 9805 89
imp 9806 89
imp 9800 9807
imp 9808 89
refl 260
law 9810
subst 1757 260 5 9634 9811
subst 9809 5 260 9812 1649
mp 9649 9794 9813
subst 9633 260 5 9634 9814
mp 8983 1649 9815
intro 9816
mp 9547 9618 9817
intro 9818
dne 9819
intro 9820
intro 9821
gen 9822
gen 9823
mp 9319 9545 9824
intro 9825
intro 9826
mp 9341 1649 1649
intro 9828
intro 9829
mp 9343 1649 9830
intro 9831
dne 9832
mp 9341 9827 9833
intro 9834
mp 9337 1649 1649
intro 9836
intro 9837
mp 9343 1649 9838
intro 9839
dne 9840
mp 9337 9835 9841
intro 9842
mp 9344 9843 1649
mp 9544 1649 9844
intro 9845
gen 9846
mp 9346 9537 9847
intro 9848
dne 9849
mp 9322 1649 9850
intro 9851
gen 9852
mp 9298 9315 9853
intro 9854
dne 9855
mp 9296 1649 9856
intro 9857
gen 9858
mp 9218 9285 9859
intro 9860
dne 9861
intro 9862
= 25 173
imp 9864 89
all 9865
imp 9866 89
imp 191 113
imp 9867 9868
spec 129 198 9479
spec 9869 17 9870
spec 107 1 1649
mp 107 9871 9872
mp 507 9873 1649
mp 368 9863 9874
intro 9875
intro 9876
gen 9877
mp 9237 9284 9878
mp 9221 9224 9879
intro 9880
intro 9881
intro 9882
gen 9883
gen 9884
gen 9885
gen 9886
mp 743 9208 9887
intro 9888
+ 554 5
= 9890 260
imp 9891 89
all 9892
imp 9893 89
imp 9894 89
imp 695 9895
imp 9896 89
+ 554 17
= 9898 260
imp 9899 89
all 9900
imp 9901 89
imp 9902 89
imp 544 9903
imp 9904 89
= 744 9324
imp 9906 89
all 9907
imp 9908 89
* 9324 1
+ 9910 117
= 9911 596
imp 9912 89
all 9913
imp 9914 89
imp 9915 89
imp 9909 9916
imp 9917 89
= 7 9324
imp 9919 89
all 9920
imp 9921 89
+ 9910 5
= 9923 596
imp 9924 89
all 9925
imp 9926 89
imp 9927 89
imp 9922 9928
imp 9929 89
imp 9930 1485
imp 9918 9931
* 9351 1
+ 9933 17
= 9934 603
imp 9935 89
all 9936
imp 9937 89
imp 9938 89
imp 9355 9939
imp 9940 89
= 7 9351
imp 9942 89
all 9943
imp 9944 89
+ 9933 5
= 9946 603
imp 9947 89
all 9948
imp 9949 89
imp 9950 89
imp 9945 9951
imp 9952 89
imp 9953 109
imp 9941 9954
all 9955
= 666 769
imp 9957 89
all 9958
imp 9959 89
imp 9960 89
imp 665 9961
imp 9962 89
= 393 769
imp 9964 89
all 9965
imp 9966 89
imp 9967 89
imp 391 9968
imp 9969 89
imp 9970 109
imp 9963 9971
all 9972
all 9973
spec 685 132 1649
spec 9974 245 9975
spec 9956 5 9976
spec 9932 1 9977
+ 9329 5
= 596 9979
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
imp 9922 9984
imp 9985 89
imp 9986 9930
* 598 1
+ 9988 5
= 9989 603
imp 9990 89
all 9991
imp 9992 89
imp 9993 89
imp 602 9994
imp 9995 89
imp 612 9996
all 9997
= 769 252
imp 9999 89
all 10000
imp 10001 89
imp 10002 89
imp 250 10003
imp 10004 89
= 407 769
imp 10006 89
all 10007
imp 10008 89
imp 10009 89
imp 250 10010
imp 10011 89
imp 10005 10012
all 10013
all 10014
spec 690 132 1649
spec 10015 117 10016
spec 9998 17 10017
spec 9987 5 10018
mp 553 10019 1649
mp 9905 9978 10020
spec 9987 1 10018
mp 703 10022 1649
mp 9897 10021 10023
intro 10024
intro 10025
gen 10026
gen 10027
gen 10028
gen 10029
gen 10030
mp 710 9889 10031
intro 10032
mp 250 1649 1649
intro 10034
intro 10035
mp 258 1649 10036
intro 10037
dne 10038
mp 250 1649 10039
mp 256 1649 1649
intro 10041
intro 10042
mp 258 1649 10043
intro 10044
dne 10045
spec 9900 1 1649
* 512 5
+ 10048 17
= 10049 1
subst 1732 132 252 1649 3457
= 10049 42
= 554 545
spec 66 246 1649
spec 10053 1 10054
refl 407
law 10056
subst 10052 406 251 10055 10057
subst 10050 252 132 10051 10058
mp 408 10047 10059
intro 10060
mp 9902 1649 10061
intro 10062
gen 10063
mp 255 10046 10064
intro 10065
dne 10066
mp 411 10040 10067
intro 10068
intro 10069
gen 10070
gen 10071
gen 10072
gen 10073
mp 691 10033 10074
intro 10075
imp 652 89
all 10077
+ 647 17
= 648 10079
= 3443 4405
imp 10081 3074
spec 3449 17 3450
spec 10082 647 10083
+ 5656 132
= 10085 1
= 596 1
* 642 1
+ 10088 117
+ 5656 117
= 10089 10090
imp 368 1485
imp 126 10092
spec 219 5 1649
spec 10093 1 10094
= 744 642
imp 10096 89
all 10097
imp 10098 89
= 298 868
imp 10100 89
all 10101
imp 10102 89
+ 942 117
= 10104 596
+ 10088 132
= 10106 596
imp 10107 209
imp 10105 10108
imp 10103 10109
= 1976 1543
imp 10111 89
all 10112
imp 10113 89
+ 1350 132
= 10115 603
* 868 1
+ 10117 260
= 10118 603
imp 10119 209
imp 10116 10120
imp 10114 10121
all 10122
= 3409 1855
imp 10124 89
all 10125
imp 10126 89
+ 1544 260
= 10128 769
* 1543 1
+ 10130 17
= 10131 769
imp 10132 209
imp 10129 10133
imp 10127 10134
all 10135
all 10136
= 298 2048
imp 10138 89
all 10139
imp 10140 89
+ 1915 117
= 10142 802
* 1855 1
+ 10144 17
= 10145 802
imp 10146 209
imp 10143 10147
imp 10141 10148
all 10149
all 10150
all 10151
all 3377
spec 660 260 1649
spec 10153 132 10154
spec 10152 17 10155
spec 10137 117 10156
spec 10123 1 10157
spec 10110 5 10158
mp 10099 10159 1649
mp 652 10160 1649
mp 649 10161 1649
mp 113 10095 10162
= 1976 868
imp 10164 89
all 10165
imp 10166 89
= 10085 596
= 10089 596
imp 10169 368
imp 10168 10170
imp 10167 10171
= 3409 1543
imp 10173 89
all 10174
imp 10175 89
+ 1350 260
= 10177 603
+ 10117 132
= 10179 603
imp 10180 209
imp 10178 10181
imp 10176 10182
all 10183
= 1703 1855
imp 10185 89
all 10186
imp 10187 89
+ 1544 596
= 10189 769
imp 10190 10133
imp 10188 10191
all 10192
all 10193
spec 10152 117 10155
spec 10194 17 10195
spec 10184 5 10196
spec 10172 1 10197
mp 646 10198 1649
mp 649 10199 1649
mp 652 10200 1649
mp 209 10163 10201
subst 1012 5 1 10202 2724
subst 2324 1 5 10203 2326
refl 10079
law 10205
subst 10091 5 1 10204 10206
= 1 10104
refl 651
law 10209
subst 10208 651 260 1649 10210
subst 10087 651 10079 10207 10211
subst 10086 260 10079 10212 1649
mp 10080 10084 10213
mp 3051 1649 10214
intro 10215
gen 10216
mp 10078 1649 10217
intro 10218
dne 10219
mp 37 1649 10220
intro 10221
gen 10222
mp 669 1649 10223
intro 10224
dne 10225
intro 10226
mp 677 1649 1649
intro 10228
intro 10229
mp 679 1649 10230
intro 10231
dne 10232
mp 677 10227 10233
intro 10234
mp 391 1649 1649
intro 10236
intro 10237
mp 679 1649 10238
intro 10239
dne 10240
mp 391 10235 10241
intro 10242
mp 680 10243 1649
intro 10244
mp 670 1649 1649
intro 10246
intro 10247
mp 672 1649 10248
intro 10249
dne 10250
mp 670 10245 10251
intro 10252
intro 6335
intro 10254
mp 672 1649 10255
intro 10256
dne 10257
mp 665 10253 10258
intro 10259
mp 673 10260 1649
intro 10261
intro 10262
gen 10263
gen 10264
gen 10265
gen 10266
mp 686 10076 10267
intro 10268
s 10085
+ 10270 1
= 10271 10085
imp 10272 89
all 10273
imp 10274 89
spec 186 648 1649
+ 10104 1
= 10277 10085
imp 10278 89
all 10279
imp 10280 89
= 10271 10104
imp 10282 89
all 10283
imp 10284 89
+ 6009 260
s 10286
+ 10287 1
* 868 17
+ 10289 132
= 10288 10290
imp 10291 89
all 10292
imp 10293 89
+ 10290 1
= 10295 5
imp 10296 89
all 10297
imp 10298 89
= 10288 5
imp 10300 89
all 10301
imp 10302 89
imp 10299 10303
imp 10294 10304
* 1543 132
+ 10306 596
s 10307
+ 10308 1
= 10309 17
imp 10310 89
all 10311
imp 10312 89
= 10309 5
imp 10314 89
all 10315
imp 10316 89
imp 113 10317
imp 10313 10318
all 10319
s 648
spec 130 10321 1649
spec 10320 651 10322
spec 10305 648 10323
+ 5656 642
+ 10325 1
= 10326 10104
imp 10327 89
all 10328
imp 10329 89
= 10271 10325
imp 10331 89
all 10332
imp 10333 89
+ 6009 868
= 10288 10335
imp 10336 89
all 10337
imp 10338 89
+ 10335 1
= 10340 5
imp 10341 89
all 10342
imp 10343 89
imp 10344 10303
imp 10339 10345
+ 647 297
spec 10320 10347 10322
spec 10346 651 10348
+ 5656 297
+ 10350 1
= 10351 10325
imp 10352 89
all 10353
imp 10354 89
= 10271 10350
imp 10356 89
all 10357
imp 10358 89
+ 6009 642
= 10288 10360
imp 10361 89
all 10362
imp 10363 89
+ 10360 1
= 10365 5
imp 10366 89
all 10367
imp 10368 89
imp 10369 10303
imp 10364 10370
+ 647 387
spec 10320 10372 10322
spec 10371 10347 10373
= 10321 10372
= 10270 1
imp 10376 10303
spec 115 10321 1649
spec 10377 10372 10378
= 1 10350
addS 647 117
law 10381
refl 10372
law 10383
subst 10380 10372 10321 10382 10384
mp 10375 10379 10385
mp 10359 10374 10386
+ 5656 1
= 10388 5656
imp 10389 89
all 10390
imp 10391 89
+ 6009 1
= 10393 6009
imp 10394 89
all 10395
imp 10396 89
+ 6009 5
= 10365 10398
imp 10399 89
all 10400
imp 10401 89
imp 3517 10402
imp 10397 10403
+ 10306 1
= 10405 10306
imp 10406 89
all 10407
imp 10408 89
+ 10306 17
+ 10410 1
+ 10306 5
= 10411 10412
imp 10413 89
all 10414
imp 10415 89
imp 113 10416
imp 10409 10417
all 10418
+ 8355 1
= 10420 117
imp 10421 89
all 10422
imp 10423 89
+ 8355 17
+ 10425 1
= 10426 140
imp 10427 89
all 10428
imp 10429 89
imp 113 10430
imp 10424 10431
all 10432
all 10433
spec 149 647 1649
spec 10434 647 10435
spec 10419 387 10436
spec 10404 297 10437
spec 97 647 1649
mp 10392 10438 10439
mp 646 10440 1649
mp 10355 10387 10441
mp 10334 10349 10442
+ 942 1
= 10444 10104
imp 10445 89
all 10446
imp 10447 89
= 10326 942
imp 10449 89
all 10450
imp 10451 89
= 10340 10289
imp 10453 89
all 10454
imp 10455 89
+ 10289 1
= 10457 5
imp 10458 89
all 10459
imp 10460 89
imp 10461 10344
imp 10456 10462
+ 10306 1543
+ 10464 1
= 10465 17
imp 10466 89
all 10467
imp 10468 89
= 10465 5
imp 10470 89
all 10471
imp 10472 89
imp 113 10473
imp 10469 10474
all 10475
spec 130 10347 1649
spec 10476 650 10477
spec 10463 651 10478
* 642 173
+ 10480 1
= 10481 942
imp 10482 89
all 10483
imp 10484 89
= 10326 10480
imp 10486 89
all 10487
imp 10488 89
* 868 387
= 10340 10490
imp 10491 89
all 10492
imp 10493 89
+ 10490 1
= 10495 5
imp 10496 89
all 10497
imp 10498 89
imp 10499 10344
imp 10494 10500
* 297 6
spec 10476 10502 10477
spec 10501 650 10503
= 10347 10502
= 10325 1
imp 10506 10344
spec 115 10347 1649
spec 10507 10502 10508
= 1 10480
mulS 297 5
law 10511
refl 10502
law 10513
subst 10510 10502 10347 10512 10514
mp 10505 10509 10515
mp 10489 10504 10516
= 10495 1350
imp 10518 89
all 10519
imp 10520 89
imp 3489 10521
imp 6008 10522
= 1703 1543
imp 10524 89
all 10525
imp 10526 89
* 1543 17
+ 10528 1
= 10529 1544
imp 10530 89
all 10531
imp 10532 89
imp 113 10533
imp 10527 10534
all 10535
= 1856 117
imp 10537 89
all 10538
imp 10539 89
* 1855 17
+ 10541 1
= 10542 153
imp 10543 89
all 10544
imp 10545 89
imp 113 10546
imp 10540 10547
all 10548
all 10549
spec 162 297 1649
spec 10550 297 10551
spec 10536 6 10552
spec 10523 1 10553
mp 6004 10554 6042
mp 191 10555 1649
mp 10485 10517 10556
mp 10452 10479 10557
= 651 651
spec 10446 17 1649
mp 10559 10560 10210
intro 10561
mp 10448 10558 10562
mp 10330 10443 10563
mp 10285 10324 10564
= 651 648
= 10104 1
imp 10567 10299
spec 115 651 1649
spec 10568 648 10569
= 1 10085
refl 648
law 10572
subst 10571 648 260 1649 10573
subst 10567 260 648 10574 1649
mp 10566 10570 10575
mp 10281 10565 10576
mp 10275 10276 10577
intro 10578
imp 209 89
spec 326 1 1649
spec 325 5 10581
mp 10580 10582 1649
mp 191 10579 10583
intro 10584
dne 10585
intro 10586
intro 10587
intro 10588
gen 10589
gen 10590
gen 10591
gen 10592
gen 10593
gen 10594
mp 661 10269 10595
intro 10596
+ 5 251
= 10598 132
spec 9474 251 1649
* 5 512
+ 17 10601
= 10602 1
spec 5061 251 5062
subst 10603 252 132 10051 10604
mp 10599 10600 10605
intro 10606
mp 9476 1649 10607
intro 10608
gen 10609
mp 255 10046 10610
intro 10611
dne 10612
intro 10613
gen 10614
gen 10615
gen 10616
gen 10617
mp 641 10597 10618
intro 10619
s 3401
* 10621 1
* 9324 17
s 10623
= 10622 10624
imp 10625 89
all 10626
imp 10627 89
imp 1120 10628
all 10629
imp 10630 89
all 10631
imp 209 456
imp 336 10633
all 10634
* 6 596
s 10636
* 10637 1
* 7957 17
s 10639
= 10638 10640
imp 10641 89
all 10642
imp 10643 89
imp 507 10644
all 10645
imp 10646 89
all 10647
imp 10648 89
imp 10635 10649
imp 448 10650
spec 526 17 1649
spec 10651 5 10652
mp 577 10653 1649
mp 584 10654 1649
+ 9329 117
= 5 10656
imp 10657 89
all 10658
imp 10659 89
imp 10660 89
imp 9909 10661
imp 10662 89
imp 778 8983
imp 762 10664
all 10665
all 10666
imp 10667 89
imp 10663 10668
imp 10669 89
imp 10670 89
all 10671
imp 10672 89
s 10048
* 511 260
+ 10675 17
* 10674 10676
+ 260 10677
= 10678 546
imp 10679 89
all 10680
imp 10681 89
imp 10682 89
imp 544 10683
imp 10684 89
* 9351 117
s 10686
* 9350 603
+ 10688 132
* 10687 10689
+ 603 10690
= 10691 605
imp 10692 89
all 10693
imp 10694 89
imp 10695 89
imp 602 10696
imp 10697 89
imp 612 10698
imp 595 10699
all 10700
all 10701
imp 10702 89
imp 10685 10703
imp 10704 89
s 406
* 245 132
+ 10707 5
* 10706 10708
+ 132 10709
spec 10671 10710 1649
= 25 511
imp 10712 89
all 10713
imp 10714 89
imp 126 7600
spec 180 5 1649
spec 10716 245 10717
= 133 511
imp 10719 89
all 10720
imp 10721 89
= 25 132
imp 10723 89
all 10724
imp 10725 89
imp 1742 126
imp 1700 10727
spec 4107 117 4108
spec 10728 245 10729
mp 10726 10730 1649
= 4153 511
imp 10732 89
all 10733
imp 10734 89
= 133 4152
imp 10736 89
all 10737
imp 10738 89
* 51 260
= 1319 10740
imp 10741 89
all 10742
imp 10743 89
+ 10740 1
= 10745 5
imp 10746 89
all 10747
imp 10748 89
imp 10749 1742
imp 10744 10750
spec 4562 4121 4563
spec 10751 245 10752
= 117 4121
spec 4576 4121 4577
= 1 4152
spec 56 117 1649
refl 4121
law 10758
subst 10756 4121 117 10757 10759
mp 10754 10755 10760
mp 10739 10753 10761
= 10745 647
imp 10763 89
all 10764
imp 10765 89
imp 1742 10766
imp 3277 10767
= 303 642
imp 10769 89
all 10770
imp 10771 89
= 4112 942
imp 10773 89
all 10774
imp 10775 89
imp 113 10776
imp 10772 10777
all 10778
spec 4192 173 4193
spec 10779 117 10780
spec 10768 117 10781
spec 331 17 1649
mp 3273 10782 10783
mp 4012 10784 4646
mp 10735 10762 10785
mp 10722 10731 10786
mp 10715 10718 10787
mp 544 1649 10788
* 1 10708
+ 10790 132
* 10791 246
+ 10792 5
= 10710 10793
spec 10680 10791 1649
s 554
* 10796 10676
+ 260 10797
* 1 10676
+ 10799 260
* 10800 512
+ 10801 17
= 10798 10802
s 9910
* 9323 596
+ 10805 5
* 10804 10806
+ 596 10807
* 1 10806
+ 10809 596
* 10810 9324
+ 10811 5
= 10808 10812
all 10813
s 9933
* 9350 17
+ 10816 5
* 10815 10817
+ 17 10818
* 1 10817
+ 10820 17
* 10821 9351
+ 10822 5
= 10819 10823
all 10824
all 10825
spec 539 245 1649
spec 10826 132 10827
spec 10814 5 10828
spec 10803 1 10829
mp 10794 10795 10830
intro 10831
mp 10682 10789 10832
intro 10833
mp 10685 1649 10834
= 9988 10690
imp 10836 89
all 10837
imp 10838 89
* 8517 1
= 10840 5
imp 10841 89
all 10842
imp 10843 89
+ 769 5
= 10845 8554
imp 10846 89
all 10847
imp 10848 89
imp 10849 89
imp 8553 10850
imp 10851 89
imp 10844 10852
imp 8561 10853
+ 10805 117
* 10624 10855
= 174 8563
imp 10857 89
all 10858
imp 10859 89
+ 8568 17
= 802 10861
imp 10862 89
all 10863
imp 10864 89
imp 10865 89
imp 10860 10866
imp 10867 89
* 8563 1
= 10869 5
imp 10870 89
all 10871
imp 10872 89
+ 802 5
= 10874 10861
imp 10875 89
all 10876
imp 10877 89
imp 10878 89
imp 10860 10879
imp 10880 89
imp 10873 10881
imp 10868 10882
all 10883
= 174 9100
imp 10885 89
all 10886
imp 10887 89
+ 9105 17
= 1330 10889
imp 10890 89
all 10891
imp 10892 89
imp 10893 89
imp 10888 10894
imp 10895 89
* 9100 1
= 10897 5
imp 10898 89
all 10899
imp 10900 89
+ 1330 5
= 10902 10889
imp 10903 89
all 10904
imp 10905 89
imp 10906 89
imp 10888 10907
imp 10908 89
imp 10901 10909
imp 10896 10910
all 10911
all 10912
= 1895 546
imp 10914 89
all 10915
imp 10916 89
imp 10917 89
imp 544 10918
imp 10919 89
+ 1895 5
= 10921 546
imp 10922 89
all 10923
imp 10924 89
imp 10925 89
imp 544 10926
imp 10927 89
imp 558 10928
imp 10920 10929
all 10930
all 10931
all 10932
spec 572 596 1649
spec 10933 260 10934
spec 10913 5 10935
spec 10884 1 10936
spec 10854 10856 10937
mp 612 10938 1649
= 9988 10687
imp 10940 89
all 10941
imp 10942 89
* 868 603
s 10944
* 10945 132
s 10946
= 10840 10947
imp 10948 89
all 10949
imp 10950 89
* 10947 5
= 10840 10952
imp 10953 89
all 10954
imp 10955 89
imp 10951 10956
= 10869 17
imp 10958 89
all 10959
imp 10960 89
= 10869 69
imp 10962 89
all 10963
imp 10964 89
imp 10961 10965
all 10966
spec 356 10621 1649
spec 10967 10624 10968
spec 10957 10855 10969
* 6 603
s 10971
* 10972 1
= 10973 10947
imp 10974 89
all 10975
imp 10976 89
imp 2523 10977
spec 10978 5 1649
mp 595 10979 1649
mp 10943 10970 10980
mp 10839 10939 10981
intro 10982
intro 10983
gen 10984
gen 10985
mp 10702 10835 10986
intro 10987
mp 10705 10711 10988
intro 10989
mp 10673 1649 10990
intro 10991
gen 10992
mp 10632 10655 10993
intro 10994
dne 10995
intro 10996
intro 10997
intro 10998
gen 10999
gen 11000
gen 11001
gen 11002
mp 636 10620 11003
intro 11004
mp 544 1649 1649
intro 11006
intro 11007
mp 552 1649 11008
intro 11009
dne 11010
mp 544 1649 11011
mp 550 1649 1649
intro 11013
intro 11014
mp 552 1649 11015
intro 11016
dne 11017
+ 596 17
= 11019 10656
imp 11020 89
all 11021
imp 11022 89
= 9910 17
imp 11024 89
all 11025
+ 603 117
+ 9356 132
= 11027 11028
imp 11029 89
all 11030
imp 11031 89
* 8 9324
+ 11033 117
= 11019 11034
spec 11030 8 1649
* 18 9351
+ 11037 132
= 4405 11038
* 5 9324
+ 11040 117
refl 596
law 11042
subst 2157 596 11041 1649 11043
* 17 9351
+ 11045 132
+ 11046 1
= 11047 11038
* 9351 5
= 1 11049
refl 9910
law 11051
subst 11050 9910 17 1649 11052
subst 1304 17 9910 11053 4081
+ 11046 11049
= 11055 1
* 132 260
* 1 11057
* 5 11057
+ 261 117
+ 11059 11060
+ 5 11061
+ 2961 11062
+ 11058 11063
+ 1 11064
= 1 11038
= 11038 1
+ 11059 261
+ 5 11068
+ 2961 11069
+ 11058 11070
+ 1 11071
+ 11072 117
* 260 596
* 5 11074
* 17 11074
+ 11076 5398
+ 17 11077
+ 1184 11078
+ 11075 11079
+ 5 11080
+ 11081 132
= 11082 1
+ 11071 117
+ 1 11084
+ 11080 132
+ 5 11086
= 11087 8
= 11086 1
+ 11070 117
+ 11058 11090
+ 11079 132
+ 11075 11092
+ 11075 1
= 11093 11094
= 11092 1
+ 11069 117
+ 2961 11097
+ 11078 132
+ 1184 11099
+ 1184 1
= 11100 11101
= 11099 1
+ 11068 117
+ 5 11104
+ 11077 132
+ 17 11106
= 11107 25
+ 11077 1
+ 5398 1
+ 11076 11110
= 11109 11111
* 596 603
* 117 11113
+ 11114 5
+ 11115 1
+ 11114 8
= 11116 11117
all 11118
spec 23 11059 1649
spec 11119 261 11120
spec 11112 117 11121
refl 11105
law 11123
subst 11108 11104 11061 11122 11124
+ 11078 1
+ 17 11109
= 11126 11127
+ 117 8
= 164 11129
all 11130
spec 23 5 1649
spec 11131 11068 11132
spec 11128 117 11133
subst 11103 11105 11062 11125 11134
refl 11098
law 11136
subst 11102 11097 11062 11135 11137
+ 11079 1
+ 1184 11126
= 11139 11140
* 17 603
+ 11142 5
+ 11143 1
+ 11142 8
= 11144 11145
all 11146
spec 23 2961 1649
spec 11147 11069 11148
spec 11141 117 11149
subst 11096 11098 11063 11138 11150
refl 11091
law 11152
subst 11095 11090 11063 11151 11153
+ 11080 1
+ 11075 11139
= 11155 11156
* 17 11113
+ 11158 5
+ 11159 1
+ 11158 8
= 11160 11161
all 11162
spec 23 11058 1649
spec 11163 11070 11164
spec 11157 117 11165
subst 11089 11091 11064 11154 11166
refl 11085
law 11168
subst 11088 11084 11064 11167 11169
+ 11081 1
+ 5 11155
= 11171 11172
spec 23 1 1649
spec 22 11071 11174
spec 11173 117 11175
subst 11083 11085 11065 11170 11176
= 11038 3443
= 11037 1
+ 11057 260
+ 51 11180
* 13 11181
+ 5 17
+ 11074 596
+ 51 11184
* 11183 11185
= 11186 1
+ 11058 2961
+ 1 11188
+ 11189 11069
+ 11075 1184
+ 5 11191
+ 11192 11078
= 11193 1
+ 11188 11069
+ 1 11195
+ 11191 11078
+ 5 11197
= 11198 8
+ 11191 1
+ 11075 11101
= 11200 11201
spec 11163 2961 11164
spec 11202 11069 11203
refl 11196
law 11205
subst 11199 11195 11071 11204 11206
+ 11192 1
+ 5 11200
= 11208 11209
spec 22 11188 11174
spec 11210 11069 11211
subst 11194 11196 11072 11207 11212
* 1 11181
* 5 11181
+ 11214 11215
* 5 11185
* 17 11185
+ 11217 11218
= 11219 1
+ 11189 11215
+ 11192 11218
= 11222 11208
= 11218 1
* 5 11180
+ 2330 11225
* 17 11184
+ 2328 11227
= 11228 1
+ 5 11225
+ 17 11227
= 11231 25
+ 11074 1
* 17 11233
+ 11076 70
= 11234 11235
* 117 8
+ 153 345
= 11237 11238
all 11239
spec 74 5 1649
spec 11240 11057 11241
spec 11236 260 11242
refl 11230
law 11244
subst 11232 11225 11068 11243 11245
+ 1 11227
= 11228 11247
refl 11226
law 11249
subst 11248 2330 5 2331 11250
subst 11229 11230 11069 11246 11251
* 17 303
+ 2328 70
= 11253 11254
spec 11240 51 11241
spec 11255 11180 11256
subst 11224 11226 11069 11252 11257
refl 11221
law 11259
subst 11223 11215 11069 11258 11260
+ 1 11218
= 11219 11262
= 11217 1
* 1 11180
+ 52 11265
* 5 11184
+ 2330 11267
= 11268 1
+ 1 11265
+ 5 11267
= 11271 8
* 5 11233
+ 11075 59
= 11273 11274
spec 73 11057 4733
spec 11275 260 11276
refl 11270
law 11278
subst 11272 11265 11188 11277 11279
+ 1 11267
= 11268 11281
refl 11266
law 11283
subst 11282 52 1 4720 11284
subst 11269 11270 11189 11280 11285
spec 4732 11180 4734
subst 11264 11266 11189 11286 11287
refl 11216
law 11289
subst 11263 11214 11189 11288 11290
subst 11220 11221 11190 11261 11291
* 11183 1
+ 59 70
= 11293 11294
spec 80 1 1649
spec 79 5 11296
spec 11295 11181 11297
subst 11187 11216 11190 11292 11298
subst 11187 11190 11072 11213 11299
* 13 9324
* 11183 9351
= 11302 11293
= 9351 1
+ 11180 51
+ 11184 51
= 11306 1
+ 51 260
+ 11057 11308
+ 11074 303
+ 51 11233
= 11310 11311
+ 11113 8
+ 11113 1
+ 5 11314
= 11313 11315
all 11316
spec 34 11057 1649
spec 11317 51 11318
spec 11312 260 11319
+ 260 51
+ 11057 11321
+ 596 51
+ 11074 11323
= 11324 11233
+ 1 596
= 1778 11326
spec 15 260 1649
spec 11327 51 11328
refl 11322
law 11330
subst 11325 11321 11308 11329 11331
+ 11184 1
+ 11074 1778
= 11333 11334
+ 11113 5
+ 11336 1
= 11337 11313
all 11338
spec 23 11057 1649
spec 11339 260 11340
spec 11335 51 11341
subst 11307 11322 11309 11332 11342
subst 11307 11309 11181 11320 11343
s 11180
= 1 11306
+ 11180 0
s 11347
+ 11184 0
s 11349
= 11350 198
add0 11180
law 11352
refl 11348
law 11354
subst 11351 11347 11180 11353 11355
addS 11180 0
law 11357
subst 11307 11348 11345 11356 11358
refl 11305
law 11360
subst 11346 11305 11345 11359 11361
= 9351 198
= 9350 1
+ 51 132
* 11365 260
* 11308 596
= 11367 1
+ 260 11057
spec 11327 11057 11328
+ 10740 11057
* 51 596
+ 11372 11074
+ 1 11074
= 11373 11374
spec 56 260 1649
refl 11371
law 11377
subst 11375 10740 260 11376 11378
* 11308 1
+ 55 1389
= 11380 11381
* 5055 1
+ 55 59
= 11383 11384
all 11385
spec 80 51 1649
spec 11386 132 11387
spec 11382 260 11388
subst 11368 11371 11369 11379 11389
subst 11368 11369 11180 11370 11390
= 9350 5285
= 642 1
+ 132 51
= 1319 3446
spec 15 132 1649
spec 11395 51 11396
= 1 11321
= 11321 1
+ 132 0
s 11400
+ 260 0
s 11402
= 11403 198
add0 132
law 11405
refl 11401
law 11407
subst 11404 11400 132 11406 11408
addS 132 0
law 11410
subst 11399 11401 297 11409 11411
refl 11394
law 11413
subst 11398 11394 297 11412 11414
subst 11393 11394 11365 11397 11415
refl 9323
law 11417
subst 11392 297 11365 11416 11418
subst 11364 11366 11180 11391 11419
refl 9324
law 11421
subst 11363 9323 11180 11420 11422
subst 11304 11345 11305 11362 11423
subst 11304 11305 11181 11344 11424
refl 11301
law 11426
subst 11303 9324 11181 11425 11427
= 11037 9356
spec 5061 1 5062
refl 11033
law 11431
subst 11429 8 13 11430 11432
subst 11179 11301 11182 11428 11433
subst 11179 11182 11072 11300 11434
refl 11034
law 11436
subst 11178 11033 11072 11435 11437
subst 11067 11073 11065 11177 11438
subst 11066 11034 11065 11439 11437
+ 11062 11189
+ 5398 132
+ 11076 11442
+ 17 11443
+ 11444 11192
= 11445 1
+ 2961 11061
+ 11058 11447
+ 1 11448
+ 5 11449
+ 1184 11443
+ 11075 11451
+ 5 11452
+ 17 11453
= 11454 1
+ 5 11448
+ 1 11456
+ 17 11452
+ 5 11458
= 11459 8
= 11458 1
+ 5 11447
+ 11058 11462
+ 17 11451
+ 11075 11464
= 11465 11094
+ 17 11101
+ 1184 25
= 11467 11468
+ 5 118
= 11129 11470
all 11471
spec 34 5 1649
spec 11472 2961 11473
spec 11469 11061 11474
refl 11463
law 11476
subst 11466 11462 11063 11475 11477
+ 17 11094
+ 11075 25
= 11479 11480
spec 11472 11058 11473
spec 11481 11447 11482
subst 11461 11463 11064 11478 11483
refl 11457
law 11485
subst 11460 11456 11064 11484 11486
spec 11472 1 11473
spec 32 11448 11488
subst 11455 11457 11065 11487 11489
+ 11061 11189
+ 5 11491
+ 11443 11192
+ 17 11493
= 11494 25
= 11493 1
+ 2961 11060
+ 11058 11497
+ 1 11498
+ 11059 11499
+ 1184 11442
+ 11075 11501
+ 5 11502
+ 11076 11503
= 11504 1
+ 11059 11498
+ 1 11506
+ 11076 11502
+ 5 11508
= 11509 8
= 11508 1
+ 11059 11497
+ 11058 11512
+ 11076 11501
+ 11075 11514
= 11515 11094
+ 11076 11101
+ 11076 1
+ 1184 11518
= 11517 11519
+ 11114 1
+ 5 11521
= 11117 11522
all 11523
spec 34 11059 1649
spec 11524 2961 11525
spec 11520 11060 11526
refl 11513
law 11528
subst 11516 11512 11447 11527 11529
+ 11076 11094
+ 11075 11518
= 11531 11532
spec 11524 11058 11525
spec 11533 11497 11534
subst 11511 11513 11448 11530 11535
refl 11507
law 11537
subst 11510 11506 11448 11536 11538
+ 11076 8
+ 5 11518
= 11540 11541
spec 11524 1 11525
spec 11542 11498 11543
subst 11505 11507 11449 11539 11544
+ 11060 11189
+ 11059 11546
+ 11442 11192
+ 11076 11548
= 11549 11518
= 11548 1
+ 2961 117
+ 11058 11552
+ 1 11553
+ 261 11554
+ 1184 132
+ 11075 11556
+ 5 11557
+ 5398 11558
= 11559 1
+ 261 11553
+ 1 11561
+ 5398 11557
+ 5 11563
= 11564 8
= 11563 1
+ 261 11552
+ 11058 11567
+ 5398 11556
+ 11075 11569
= 11570 11094
+ 5398 11101
+ 1184 11110
= 11572 11573
+ 6429 8
+ 6429 1
+ 5 11576
= 11575 11577
all 11578
spec 34 261 1649
spec 11579 2961 11580
spec 11574 117 11581
refl 11568
law 11583
subst 11571 11567 11497 11582 11584
+ 5398 11094
+ 11075 11110
= 11586 11587
spec 11579 11058 11580
spec 11588 11552 11589
subst 11566 11568 11498 11585 11590
refl 11562
law 11592
subst 11565 11561 11498 11591 11593
+ 5398 8
+ 5 11110
= 11595 11596
spec 11579 1 11580
spec 11597 11553 11598
subst 11560 11562 11499 11594 11599
+ 117 11189
+ 261 11601
+ 132 11192
+ 5398 11603
= 11604 11110
= 11603 1
+ 117 11188
+ 1 11607
+ 132 11191
+ 5 11609
= 11610 8
= 11609 1
+ 117 2961
+ 11058 11613
+ 132 1184
+ 11075 11615
= 11616 11094
spec 4371 2961 4372
refl 11614
law 11619
subst 11617 11613 11552 11618 11620
+ 132 11094
+ 11075 133
= 11622 11623
+ 260 8
+ 5 1319
= 11625 11626
all 11627
spec 34 117 1649
spec 11628 11058 11629
spec 11624 2961 11630
subst 11612 11614 11553 11621 11631
refl 11608
law 11633
subst 11611 11607 11553 11632 11634
+ 132 8
+ 5 133
= 11636 11637
spec 11628 1 11629
spec 11638 11188 11639
subst 11606 11608 11554 11635 11640
refl 11602
law 11642
subst 11605 11601 11554 11641 11643
+ 11442 1
+ 5398 133
= 11645 11646
+ 6429 5
+ 11648 1
= 11649 11575
all 11650
spec 23 261 1649
spec 11651 117 11652
spec 11647 11189 11653
subst 11551 11602 11555 11644 11654
subst 11551 11555 11499 11600 11655
refl 11547
law 11657
subst 11550 11546 11499 11656 11658
+ 11443 1
+ 11076 11645
= 11660 11661
spec 11119 11060 11120
spec 11662 11189 11663
subst 11496 11547 11500 11659 11664
subst 11496 11500 11449 11545 11665
refl 11492
law 11667
subst 11495 11491 11449 11666 11668
+ 11444 1
+ 17 11660
= 11670 11671
spec 11131 11061 11132
spec 11672 11189 11673
subst 11446 11492 11450 11669 11674
subst 11446 11450 11065 11490 11675
+ 11062 9910
+ 11444 11049
= 11678 11670
= 11049 1
* 11181 1
* 11185 5
= 11682 1
* 11180 1
+ 55 11684
* 11184 5
+ 226 11686
= 11687 1
+ 1 11684
+ 5 11686
= 11690 8
= 11686 1
* 11057 1
+ 11693 1389
* 11074 5
+ 11695 3093
= 11696 1
+ 11058 1389
+ 11075 3093
= 11699 11094
= 1950 5285
spec 66 260 1649
spec 11701 1 11702
refl 11698
law 11704
subst 11700 1389 2961 11703 11705
+ 1 3093
= 11696 11707
= 11695 1
* 132 2961
* 260 1184
= 11711 1
* 2924 260
* 261 1
* 5 1389
= 11714 11715
spec 85 132 7373
spec 11716 260 11717
* 981 260
* 2538 596
= 11720 5285
= 1389 2961
spec 66 132 1649
spec 11722 1 11723
refl 11719
law 11725
subst 11721 981 2924 11724 11726
= 1 11720
* 2538 1
* 260 59
= 11729 11730
* 3093 1
* 596 59
= 11732 11733
all 11734
spec 86 132 1649
spec 11735 1 11736
spec 11731 260 11737
subst 11728 11719 11710 11738 11726
subst 11712 11719 11713 11727 11739
subst 11712 11713 11058 11718 11740
* 132 1389
* 260 3093
= 11743 1389
refl 11742
law 11745
subst 11744 1389 2961 11703 11746
* 11074 1
* 260 1950
= 11748 11749
spec 11735 260 11736
spec 11750 1 11751
subst 11709 11742 11710 11747 11752
subst 11709 11710 11058 11741 11753
refl 11694
law 11755
subst 11708 11693 11058 11754 11756
subst 11697 11698 11188 11706 11757
* 11184 1
+ 11748 1950
= 11759 11760
* 11336 1
* 11113 1
+ 11763 59
= 11762 11764
all 11765
spec 80 11057 1649
spec 11766 260 11767
spec 11761 1 11768
subst 11692 11694 11188 11758 11769
refl 11689
law 11771
subst 11691 11684 11188 11770 11772
+ 1 11686
= 11687 11774
refl 11685
law 11776
subst 11775 55 1 5117 11777
subst 11688 11689 11189 11773 11778
* 11185 1
+ 55 11759
= 11780 11781
spec 11386 11180 11387
spec 11782 1 11783
subst 11683 11685 11189 11779 11784
= 11049 64
subst 11786 9324 11181 11425 11052
subst 11680 11681 11189 11785 11787
refl 11677
law 11789
subst 11679 9910 11189 11788 11790
+ 1 11049
= 11055 11792
= 11046 1
= 11046 3443
= 11045 1
= 11045 70
refl 11040
law 11798
subst 11797 9324 11181 11425 11799
subst 11796 11215 11069 11258 11800
refl 11041
law 11802
subst 11795 11040 11069 11801 11803
subst 11794 11097 11062 11135 11804
+ 11041 9910
refl 11806
law 11807
subst 11793 11041 11062 11805 11808
subst 11056 11677 11441 11791 11809
subst 11056 11441 11065 11676 11810
subst 11056 11065 11034 11440 11811
subst 11048 9910 17 11054 11812
subst 11039 11041 596 11044 11813
mp 11035 11036 11814
intro 11815
mp 11032 1649 11816
intro 11817
gen 11818
mp 11026 1649 11819
intro 11820
dne 11821
mp 11023 1649 11822
intro 11823
gen 11824
mp 549 11018 11825
intro 11826
dne 11827
mp 563 11012 11828
intro 11829
intro 11830
intro 11831
gen 11832
gen 11833
gen 11834
gen 11835
gen 11836
mp 573 11005 11837
intro 11838
* 745 1469
+ 117 11840
= 11841 1
* 5 117
* 1 11843
* 1 4354
* 117 117
* 17 11846
* 1 11847
+ 17 4354
+ 5 11849
+ 11848 11850
+ 11845 11851
+ 11844 11852
+ 64 11853
* 5 1469
+ 11855 117
* 11856 297
+ 11857 17
= 1 11858
= 11858 1
+ 11848 11849
+ 11845 11861
+ 11844 11862
+ 64 11863
+ 11864 5
* 5 7711
* 5 5118
* 132 132
* 117 11868
* 5 11869
+ 117 5118
+ 11870 11871
+ 11867 11872
+ 11866 11873
+ 3706 11874
+ 11875 17
= 11876 1
+ 11863 5
+ 64 11878
+ 11874 17
+ 3706 11880
+ 3706 1
= 11881 11882
= 11880 1
+ 11862 5
+ 11844 11885
+ 11873 17
+ 11866 11887
+ 11866 1
= 11888 11889
= 11887 1
+ 11861 5
+ 11845 11892
+ 11872 17
+ 11867 11894
+ 11867 1
= 11895 11896
= 11894 1
+ 11849 5
+ 11848 11899
+ 11871 17
+ 11870 11901
+ 11870 1
= 11902 11903
= 11901 1
+ 5 4354
+ 17 11906
+ 117 25
+ 17 118
= 11908 11909
all 11638
spec 34 17 1649
spec 11911 5 11912
spec 11910 4354 11913
+ 4354 5
+ 17 11915
+ 5118 17
+ 117 11917
= 11918 118
+ 5118 1
+ 1 5118
= 11920 11921
spec 15 4354 1649
spec 11922 5 11923
refl 11916
law 11925
subst 11919 11915 11906 11924 11926
+ 11871 1
+ 117 11920
= 11928 11929
+ 8855 1
= 11931 11636
all 11932
spec 23 17 1649
spec 11933 4354 11934
spec 11930 5 11935
subst 11905 11916 11907 11927 11936
subst 11905 11907 11850 11914 11937
refl 11900
law 11939
subst 11904 11899 11850 11938 11940
+ 11872 1
+ 11870 11928
= 11942 11943
* 260 260
* 132 11945
* 17 11946
+ 11947 5
+ 11948 1
+ 11947 8
= 11949 11950
all 11951
spec 23 11848 1649
spec 11952 11849 11953
spec 11944 5 11954
subst 11898 11900 11851 11941 11955
refl 11893
law 11957
subst 11897 11892 11851 11956 11958
+ 11873 1
+ 11867 11942
= 11960 11961
* 17 11057
+ 11963 5
+ 11964 1
+ 11963 8
= 11965 11966
all 11967
spec 23 11845 1649
spec 11968 11861 11969
spec 11962 5 11970
subst 11891 11893 11852 11959 11971
refl 11886
law 11973
subst 11890 11885 11852 11972 11974
+ 11874 1
+ 11866 11960
= 11976 11977
* 17 876
+ 11979 5
+ 11980 1
+ 11979 8
= 11981 11982
all 11983
spec 23 11844 1649
spec 11984 11862 11985
spec 11978 5 11986
subst 11884 11886 11853 11975 11987
refl 11879
law 11989
subst 11883 11878 11853 11988 11990
+ 11875 1
+ 3706 11976
= 11992 11993
+ 11915 1
+ 4354 8
= 11995 11996
all 11997
spec 23 64 1649
spec 11998 11863 11999
spec 11994 5 12000
subst 11877 11879 11854 11991 12001
= 11858 42
= 11857 1
+ 11845 17
+ 64 12005
* 12006 4367
+ 11867 117
+ 3706 12008
* 12009 11365
= 12010 1
+ 64 11844
+ 12012 11862
+ 3706 11866
+ 12014 1
+ 3706 11889
= 12015 12016
spec 11998 11844 11999
spec 12017 11862 12018
* 64 4367
* 12005 4367
+ 12020 12021
* 3706 11365
* 12008 11365
+ 12023 12024
= 12025 1
+ 12012 12021
+ 12014 12024
= 12028 12015
= 12024 1
+ 11845 11848
+ 12031 11849
+ 11867 11870
+ 12033 1
+ 11867 11903
= 12034 12035
spec 11968 11848 11969
spec 12036 11849 12037
* 11845 4367
* 17 4367
+ 12039 12040
* 11867 11365
* 117 11365
+ 12042 12043
= 12044 1
+ 12031 12040
+ 12033 12043
= 12047 12034
= 12043 1
+ 2328 4354
+ 3944 5118
= 12051 11921
refl 12050
law 12053
subst 12052 2328 17 3973 12054
* 117 303
+ 3944 345
= 12056 12057
* 132 8
+ 1478 981
= 12059 12060
all 12061
spec 74 17 1649
spec 12062 51 12063
spec 12058 117 12064
subst 12049 12050 11849 12055 12065
refl 12046
law 12067
subst 12048 12040 11849 12066 12068
+ 1 12043
= 12044 12070
= 12042 1
* 11845 51
* 11845 117
+ 12073 12074
* 11867 51
* 11867 132
+ 12076 12077
= 12078 1
+ 11845 12074
+ 11867 12077
= 12081 11896
= 12077 1
* 4354 117
* 1 12084
* 5118 132
* 5 12086
= 12087 59
* 5118 1
* 117 981
= 12089 12090
* 1478 1
* 132 59
= 12092 12093
all 12094
spec 86 17 1649
spec 12095 117 12096
spec 12091 117 12097
refl 12085
law 12099
subst 12088 12084 11847 12098 12100
* 11867 1
* 5 12089
= 12102 12103
spec 85 4354 7373
spec 12104 117 12105
subst 12083 12085 11848 12101 12106
refl 12080
law 12108
subst 12082 12074 11848 12107 12109
+ 1 12077
= 12078 12111
spec 53 11845 1649
refl 12075
law 12114
subst 12112 12073 11845 12113 12115
subst 12079 12080 12031 12110 12116
* 11867 303
+ 12076 12102
= 12118 12119
* 11963 8
* 11963 5
* 11963 1
+ 12122 12123
= 12121 12124
all 12125
spec 74 11845 1649
spec 12126 51 12127
spec 12120 117 12128
subst 12072 12075 12031 12117 12129
refl 12041
law 12131
subst 12071 12039 12031 12130 12132
subst 12045 12046 12032 12069 12133
* 12008 1
+ 12102 345
= 12135 12136
* 11964 1
+ 12123 59
= 12138 12139
all 12140
spec 80 11845 1649
spec 12141 17 12142
spec 12137 4367 12143
subst 12030 12041 12032 12134 12144
subst 12030 12032 11862 12038 12145
refl 12027
law 12147
subst 12029 12021 11862 12146 12148
+ 1 12024
= 12025 12150
= 12023 1
* 64 51
* 64 117
+ 12153 12154
* 3706 51
* 3706 132
+ 12156 12157
= 12158 1
+ 64 12154
+ 3706 12157
= 12161 11882
* 3706 1
* 5 70
= 12163 12164
spec 85 5 7373
spec 12165 117 12166
refl 12160
law 12168
subst 12162 12154 11844 12167 12169
+ 1 12157
= 12158 12171
spec 53 64 1649
refl 12155
law 12174
subst 12172 12153 64 12173 12175
subst 12159 12160 12012 12170 12176
* 3706 303
+ 12156 12163
= 12178 12179
* 4354 8
* 4354 5
* 4354 1
+ 12182 12183
= 12181 12184
all 12185
spec 74 64 1649
spec 12186 51 12187
spec 12180 117 12188
subst 12152 12155 12012 12177 12189
refl 12022
law 12191
subst 12151 12020 12012 12190 12192
subst 12026 12027 12013 12149 12193
* 12009 1
+ 12163 12135
= 12195 12196
* 11915 1
+ 12183 59
= 12198 12199
all 12200
spec 80 64 1649
spec 12201 12005 12202
spec 12197 4367 12203
subst 12011 12022 12013 12194 12204
subst 12011 12013 11864 12019 12205
* 12006 387
* 12009 297
= 12208 12195
= 297 1
spec 4371 51 4372
= 1 11394
= 11394 1
= 11401 198
add0 117
law 12215
refl 4415
law 12217
subst 12214 4414 117 12216 12218
addS 117 0
law 12220
subst 12213 4415 387 12219 12221
refl 4409
law 12223
subst 12212 4409 387 12222 12224
subst 12210 4409 4367 12211 12225
refl 12207
law 12227
subst 12209 387 4367 12226 12228
* 1 297
= 11857 12230
= 11856 1
+ 64 11845
+ 12233 17
+ 3706 11867
+ 12235 1
+ 3706 11896
= 12236 12237
spec 11998 11845 11999
spec 12238 17 12239
= 11856 4405
= 11855 1
* 1 11906
* 5 25
+ 3706 59
= 12244 12245
spec 73 5 4733
spec 12246 4354 12247
= 11855 59
= 1469 1
= 1469 42
refl 529
law 12252
subst 12251 437 4354 4360 12253
subst 12250 11915 11906 11924 12254
refl 532
law 12256
subst 12249 529 11906 12255 12257
subst 12242 12243 12233 12248 12258
refl 533
law 12260
subst 12241 532 12233 12259 12261
subst 12232 12234 12006 12240 12262
refl 534
law 12264
subst 12231 533 12006 12263 12265
subst 12004 12207 12007 12229 12266
subst 12004 12007 11864 12206 12267
refl 535
law 12269
subst 12003 534 11864 12268 12270
subst 11860 11865 11854 12002 12271
subst 11859 535 11854 12272 12270
+ 11848 11906
+ 11845 12274
+ 11844 12275
+ 64 12276
+ 17 12277
+ 17 5118
+ 11870 12279
+ 11867 12280
+ 11866 12281
+ 3706 12282
+ 117 12283
= 12284 1
+ 17 12276
+ 64 12286
+ 117 12282
+ 3706 12288
= 12289 11882
= 12288 1
+ 17 12275
+ 11844 12292
+ 117 12281
+ 11866 12294
= 12295 11889
= 12294 1
+ 17 12274
+ 11845 12298
+ 117 12280
+ 11867 12300
= 12301 11896
= 12300 1
+ 11848 11907
+ 117 12279
+ 11870 12305
= 12306 11903
refl 12304
law 12308
subst 12307 11907 11850 11914 12309
+ 117 11903
+ 11870 118
= 12311 12312
spec 11911 11848 11912
spec 12313 11906 12314
subst 12303 12304 11851 12310 12315
refl 12299
law 12317
subst 12302 12298 11851 12316 12318
+ 117 11896
+ 11867 118
= 12320 12321
spec 11911 11845 11912
spec 12322 12274 12323
subst 12297 12299 11852 12319 12324
refl 12293
law 12326
subst 12296 12292 11852 12325 12327
+ 117 11889
+ 11866 118
= 12329 12330
spec 11911 11844 11912
spec 12331 12275 12332
subst 12291 12293 11853 12328 12333
refl 12287
law 12335
subst 12290 12286 11853 12334 12336
+ 117 11882
+ 3706 118
= 12338 12339
spec 11911 64 11912
spec 12340 12276 12341
subst 12285 12287 11854 12337 12342
= 11841 118
= 11840 1
+ 1 1172
+ 51 12346
* 12347 11906
+ 5 4436
+ 51 12349
* 12350 12279
= 12351 1
+ 11844 12031
+ 64 12353
+ 11906 12354
+ 11866 12033
+ 3706 12356
+ 12279 12357
= 12358 1
+ 11848 4354
+ 11845 12360
+ 11844 12361
+ 64 12362
+ 5 12363
+ 11870 5118
+ 11867 12365
+ 11866 12366
+ 3706 12367
+ 17 12368
= 12369 1
+ 5 12362
+ 64 12371
+ 17 12367
+ 3706 12373
= 12374 11882
= 12373 1
+ 5 12361
+ 11844 12377
+ 17 12366
+ 11866 12379
= 12380 11889
= 12379 1
+ 5 12360
+ 11845 12383
+ 17 12365
+ 11867 12385
= 12386 11896
+ 17 11903
+ 11870 25
= 12388 12389
spec 11472 11848 11473
spec 12390 4354 12391
refl 12384
law 12393
subst 12387 12383 12274 12392 12394
+ 17 11896
+ 11867 25
= 12396 12397
spec 11472 11845 11473
spec 12398 12360 12399
subst 12382 12384 12275 12395 12400
refl 12378
law 12402
subst 12381 12377 12275 12401 12403
+ 17 11889
+ 11866 25
= 12405 12406
spec 11472 11844 11473
spec 12407 12361 12408
subst 12376 12378 12276 12404 12409
refl 12372
law 12411
subst 12375 12371 12276 12410 12412
+ 17 11882
+ 3706 25
= 12414 12415
spec 11472 64 11473
spec 12416 12362 12417
subst 12370 12372 12277 12413 12418
+ 4354 12354
+ 5 12420
+ 5118 12357
+ 17 12422
= 12423 25
= 12422 1
+ 4354 12353
+ 64 12426
+ 5118 12356
+ 3706 12428
= 12429 11882
= 12428 1
+ 4354 12031
+ 11844 12432
+ 5118 12033
+ 11866 12434
= 12435 11889
= 12434 1
+ 4354 11848
+ 11845 12438
+ 5118 11870
+ 11867 12440
= 12441 11896
spec 11922 11848 11923
refl 12439
law 12444
subst 12442 12438 12360 12443 12445
+ 5118 11896
+ 11867 11920
= 12447 12448
+ 11057 8
+ 11057 1
+ 5 12451
= 12450 12452
all 12453
spec 34 4354 1649
spec 12454 11845 12455
spec 12449 11848 12456
subst 12437 12439 12361 12446 12457
refl 12433
law 12459
subst 12436 12432 12361 12458 12460
+ 5118 11889
+ 11866 11920
= 12462 12463
spec 12454 11844 12455
spec 12464 12031 12465
subst 12431 12433 12362 12461 12466
refl 12427
law 12468
subst 12430 12426 12362 12467 12469
+ 5118 11882
+ 3706 11920
= 12471 12472
spec 12454 64 12455
spec 12473 12353 12474
subst 12425 12427 12363 12470 12475
refl 12421
law 12477
subst 12424 12420 12363 12476 12478
+ 12279 1
+ 17 11920
= 12480 12481
spec 11131 4354 11132
spec 12482 12354 12483
subst 12359 12421 12364 12479 12484
subst 12359 12364 12277 12419 12485
* 51 11906
* 12346 11906
+ 12487 12488
* 51 12279
* 12349 12279
+ 12490 12491
= 12492 1
+ 11906 12488
+ 12279 12491
= 12495 12480
= 12491 1
+ 11844 11848
+ 12233 12498
+ 11866 11870
+ 12235 12500
= 12501 1
+ 11845 12498
+ 64 12503
+ 11867 12500
+ 3706 12505
= 12506 11882
+ 11867 11889
+ 11866 11896
= 12508 12509
+ 11963 1
+ 5 12511
= 11966 12512
all 12513
spec 34 11845 1649
spec 12514 11844 12515
spec 12510 11848 12516
refl 12504
law 12518
subst 12507 12503 12353 12517 12519
spec 12238 12498 12239
subst 12502 12504 12354 12520 12521
* 1172 11906
+ 12243 12523
* 5 12279
* 4436 12279
+ 12525 12526
= 12527 1
+ 12233 12523
+ 12235 12526
= 12530 12236
= 12526 1
* 1172 5
* 1172 4354
+ 12533 12534
* 4436 17
* 4436 5118
+ 12536 12537
= 12538 1
+ 11844 12534
+ 11866 12537
= 12541 11889
= 12537 1
* 117 4354
* 1 12544
* 132 5118
* 5 12546
= 12547 59
= 12546 1
* 437 117
* 1468 132
= 12551 2924
refl 12550
law 12553
subst 12552 437 4354 4360 12554
= 1 12551
* 1468 1
* 132 345
= 12557 12558
all 11731
spec 86 117 1649
spec 12560 17 12561
spec 12559 117 12562
subst 12556 12550 12544 12563 12554
subst 12549 12550 12084 12555 12564
subst 12549 12084 11847 12098 12565
refl 12545
law 12567
subst 12548 12544 11847 12566 12568
* 4436 1
* 5 981
= 12570 12571
spec 85 117 7373
spec 12572 4354 12573
subst 12543 12545 11848 12569 12574
refl 12540
law 12576
subst 12542 12534 11848 12575 12577
+ 1 12537
= 12538 12579
= 12536 1
* 1 153
* 5 151
= 12583 59
spec 4358 5 4359
refl 12582
law 12586
subst 12584 153 11843 12585 12587
spec 12572 5 12573
subst 12581 12582 11844 12588 12589
refl 12535
law 12591
subst 12580 12533 11844 12590 12592
subst 12539 12540 12498 12578 12593
* 4436 25
+ 12536 12570
= 12595 12596
* 4446 8
* 4446 5
* 4446 1
+ 12599 12600
= 12598 12601
all 12602
spec 74 1172 1649
spec 12603 5 12604
spec 12597 4354 12605
subst 12532 12535 12498 12594 12606
refl 12529
law 12608
subst 12531 12523 12498 12607 12609
+ 1 12526
= 12527 12611
refl 12524
law 12613
subst 12612 12243 12233 12248 12614
subst 12528 12529 12499 12610 12615
* 12349 1
+ 59 12570
= 12617 12618
spec 79 1172 11296
spec 12619 11906 12620
subst 12497 12524 12499 12616 12621
subst 12497 12499 12354 12522 12622
refl 12494
law 12624
subst 12496 12488 12354 12623 12625
+ 1 12491
= 12492 12627
= 12490 1
* 51 4354
+ 226 12630
* 51 5118
+ 4111 12632
= 12633 1
+ 5 12630
+ 17 12632
= 12636 25
spec 56 4354 1649
refl 12635
law 12639
subst 12637 12630 4354 12638 12640
+ 1 12632
= 12633 12642
refl 12631
law 12644
subst 12643 226 5 4140 12645
subst 12634 12635 11906 12641 12646
* 51 25
+ 4111 55
= 12648 12649
* 51 8
+ 226 55
= 12651 12652
all 12653
spec 74 51 1649
spec 12654 5 12655
spec 12650 4354 12656
subst 12629 12631 11906 12647 12657
refl 12489
law 12659
subst 12628 12487 11906 12658 12660
subst 12493 12494 12355 12626 12661
* 12350 1
+ 55 12617
= 12663 12664
spec 11386 12346 11387
spec 12665 11906 12666
subst 12352 12489 12355 12662 12667
subst 12352 12355 12277 12486 12668
* 12347 529
* 12350 1469
= 12671 12663
refl 12670
law 12673
subst 12672 529 11906 12255 12674
* 1 1469
= 11840 12676
= 745 1
+ 12346 51
+ 12349 51
= 12680 1
+ 51 1172
+ 1 12682
+ 5 303
+ 51 8
= 12684 12685
spec 34 1 1649
spec 33 51 12687
spec 12686 1172 12688
+ 1172 51
+ 1 12690
+ 4436 51
+ 5 12692
= 12693 8
+ 1 4436
= 4437 12695
spec 15 1172 1649
spec 12696 51 12697
refl 12691
law 12699
subst 12694 12690 12682 12698 12700
+ 12349 1
+ 5 4437
= 12702 12703
spec 22 1172 11174
spec 12704 51 12705
subst 12681 12691 12683 12701 12706
subst 12681 12683 12347 12689 12707
s 12346
= 1 12680
+ 12346 0
s 12711
+ 12349 0
s 12713
= 12714 198
add0 12346
law 12716
refl 12712
law 12718
subst 12715 12711 12346 12717 12719
addS 12346 0
law 12721
subst 12681 12712 12709 12720 12722
refl 12679
law 12724
subst 12710 12679 12709 12723 12725
= 745 198
= 647 1
* 4367 1
* 11365 5
= 12730 1
+ 55 345
+ 226 1478
= 12733 1
+ 1 345
+ 5 1478
= 12736 8
spec 4358 1 4359
refl 12735
law 12739
subst 12737 345 1172 12738 12740
+ 1 1478
= 12733 12742
refl 12732
law 12744
subst 12743 55 1 5117 12745
subst 12734 12735 12346 12741 12746
* 11365 1
+ 55 981
= 12748 12749
spec 11386 117 11387
spec 12750 1 12751
subst 12731 12732 12346 12747 12752
= 647 64
refl 392
law 12755
subst 12754 387 4367 12226 12756
subst 12728 12729 12346 12753 12757
refl 528
law 12759
subst 12727 392 12346 12758 12760
subst 12678 12709 12679 12726 12761
subst 12678 12679 12347 12708 12762
refl 530
law 12764
subst 12677 528 12347 12763 12765
subst 12345 12670 12348 12675 12766
subst 12345 12348 12277 12669 12767
refl 531
law 12769
subst 12344 530 12277 12768 12770
subst 11842 12278 11854 12343 12771
subst 11842 11854 535 12273 12772
gen 12773
gen 12774
gen 12775
gen 12776
mp 540 11839 12777
intro 12778
imp 507 10628
all 12780
imp 12781 89
all 12782
imp 12783 89
imp 209 12784
all 12785
spec 12785 1 1649
mp 97 12787 4804
intro 12788
imp 391 10628
all 12790
imp 12791 89
all 12792
imp 12793 89
imp 324 12794
imp 12785 12795
all 12796
imp 6736 518
all 12798
imp 12799 89
all 12800
imp 12801 89
imp 102 12802
ind 12785
s 3336
* 12805 1
* 246 0
s 12807
= 12806 12808
imp 12809 89
all 12810
imp 12811 89
imp 6736 12812
all 12813
spec 12800 0 1649
mp 12814 12815 6759
intro 12816
intro 12817
mp 12803 12804 12818
spec 9869 5 9870
mp 107 12820 9872
mp 324 12821 1649
mp 209 1649 12822
* 9351 17
s 12824
= 10638 12825
imp 12826 89
all 12827
imp 12828 89
imp 6304 12829
all 12830
imp 12831 89
all 12832
imp 12833 89
* 468 5
= 12835 10804
imp 12836 89
all 12837
imp 12838 89
imp 12839 89
all 12840
* 598 5
= 12842 10815
imp 12843 89
all 12844
imp 12845 89
imp 12846 89
all 12847
imp 12848 89
imp 1120 12849
imp 4012 12850
imp 9349 12851
imp 2519 12852
imp 3326 1756
imp 336 12854
all 12855
* 764 5
s 10840
= 12857 12858
imp 12859 89
all 12860
imp 12861 89
imp 12862 89
all 12863
imp 12864 89
imp 324 12865
imp 9476 12866
imp 12856 12867
imp 9395 12868
all 12869
= 303 603
imp 12871 89
all 12872
imp 12873 89
imp 452 2156
imp 336 12875
all 12876
* 797 5
* 8637 1
s 12879
= 12878 12880
imp 12881 89
all 12882
imp 12883 89
imp 12884 89
all 12885
imp 12886 89
imp 324 12887
imp 463 12888
imp 12877 12889
imp 12874 12890
all 12891
all 12892
spec 484 117 1649
spec 12893 17 12894
spec 12870 17 12895
spec 12853 5 12896
mp 448 12897 1649
mp 459 12898 1649
mp 4008 12899 4048
mp 819 12900 1649
* 10945 17
s 12902
= 10973 12903
imp 12904 89
all 12905
imp 12906 89
imp 6319 12907
all 12908
imp 12909 89
all 12910
imp 12911 89
= 7 868
imp 12913 89
all 12914
imp 12915 89
* 9620 1
* 9651 17
s 12918
= 12917 12919
imp 12920 89
all 12921
imp 12922 89
imp 12916 12923
all 12924
imp 12925 89
all 12926
imp 12927 89
* 132 12903
+ 12929 17
* 10945 12930
s 12931
= 10973 12932
imp 12933 89
all 12934
imp 12935 89
imp 6319 12936
all 12937
* 17 10804
+ 12939 1
spec 12926 12940 1649
* 797 1
= 12942 5
imp 12943 89
all 12944
imp 12945 89
s 11049
* 10687 12947
* 117 12947
+ 12949 5
* 9351 12950
s 12951
= 1 12932
* 10945 1
s 12954
* 132 12955
+ 12956 1
* 10945 12957
s 12958
* 10947 12955
= 12959 12960
* 9651 1
s 12962
* 5 12963
+ 12964 1
* 9651 12965
s 12966
* 9651 5
s 12968
* 12969 12963
= 12967 12970
all 12971
spec 495 9351 1649
spec 12972 117 12973
spec 12961 5 12974
refl 12952
law 12976
subst 12953 12952 12948 12975 12977
imp 1526 89
* 10947 12903
= 10973 12980
imp 12981 89
all 12982
imp 12983 89
* 9651 260
s 12985
= 12942 12986
imp 12987 89
all 12988
imp 12989 89
* 12986 5
= 12942 12991
imp 12992 89
all 12993
imp 12994 89
imp 12990 12995
= 10897 17
imp 12997 89
all 12998
imp 12999 89
= 10897 69
imp 13001 89
all 13002
imp 13003 89
imp 13000 13004
all 13005
* 198 596
s 13007
spec 356 13008 1649
spec 13006 10687 13009
spec 12996 12947 13010
= 12917 12986
imp 13012 89
all 13013
imp 13014 89
imp 2523 13015
spec 13016 1 1649
spec 215 1 1649
spec 214 132 13018
spec 222 1 1649
spec 221 132 13020
mp 6319 13021 1649
mp 8784 13019 13022
mp 12979 13023 1649
mp 1477 13017 13024
mp 10977 13011 13025
mp 12984 1649 13026
intro 13027
* 9651 117
s 13029
* 12986 13030
= 12917 13031
imp 13032 89
all 13033
imp 13034 89
subst 2324 1 132 1649 2326
* 868 769
s 13037
* 13038 1
= 13039 5
imp 13040 89
all 13041
imp 13042 89
* 12947 10687
= 1 12980
* 10947 1
* 1 10947
= 13046 13047
spec 66 10687 1649
spec 13048 12947 13049
refl 12948
law 13051
subst 13045 12948 13044 13050 13052
* 8607 1
= 13054 12903
imp 13055 89
all 13056
imp 13057 89
= 13039 13030
imp 13059 89
all 13060
imp 13061 89
* 13030 5
= 13039 13063
imp 13064 89
all 13065
imp 13066 89
imp 13062 13067
* 1543 802
s 13069
* 13070 1
= 13071 17
imp 13072 89
all 13073
imp 13074 89
= 13071 69
imp 13076 89
all 13077
imp 13078 89
imp 13075 13079
all 13080
spec 356 8578 1649
spec 13081 12947 13082
spec 13068 10687 13083
* 8578 17
= 13085 12947
spec 13056 17 1649
mp 13086 13087 1649
intro 13088
mp 13058 13084 13089
subst 13043 13044 12948 13053 13090
subst 13035 132 1 13036 13091
mp 12984 1649 13092
intro 13093
mp 12979 13028 13094
intro 13095
dne 13096
subst 12946 12948 12952 12978 13097
intro 13098
gen 13099
mp 12938 12941 13100
intro 13101
mp 12928 1649 13102
intro 13103
gen 13104
mp 12838 1649 13105
intro 13106
dne 13107
mp 12912 1649 13108
intro 13109
gen 13110
mp 12841 12901 13111
intro 13112
dne 13113
mp 12834 1649 13114
intro 13115
gen 13116
mp 12783 12823 13117
intro 13118
dne 13119
intro 13120
intro 13121
gen 13122
mp 12797 12819 13123
mp 12786 12789 13124
intro 13125
intro 13126
gen 13127
gen 13128
mp 527 12779 13129
intro 13130
s 153
* 17 13132
+ 13133 5
* 117 13134
s 13135
= 13136 1
* 17 17
* 5 13138
* 1 13139
+ 1377 3706
+ 13140 13141
+ 51 13142
s 437
* 13144 13132
= 1 13145
= 13145 1
+ 51 3706
+ 51 1377
* 13148 13149
+ 51 4354
+ 51 11843
* 13151 13152
= 13153 1
+ 13140 3706
+ 13149 13155
* 5 11847
+ 13157 4354
+ 13152 13158
= 13159 1
+ 1377 13155
+ 51 13161
+ 11843 13158
+ 51 13163
= 13164 303
+ 13157 1
+ 11843 13166
+ 11843 1
+ 13157 13168
= 13167 13169
+ 7711 8
+ 7711 1
+ 5 13172
= 13171 13173
all 13174
spec 34 1377 1649
spec 13175 13140 13176
spec 13170 3706 13177
refl 13162
law 13179
subst 13165 13161 13142 13178 13180
+ 13152 1
+ 51 13168
= 13182 13183
+ 5055 1
= 13185 12685
all 13186
spec 23 51 1649
spec 13187 1377 13188
spec 13184 13155 13189
subst 13160 13162 13143 13181 13190
* 51 13149
* 3706 13149
+ 13192 13193
* 51 13152
* 4354 13152
+ 13195 13196
= 13197 1
+ 13149 13193
+ 13152 13196
= 13200 13182
= 13196 1
+ 3706 13140
+ 4354 1
+ 1 4354
= 13204 13205
spec 15 3706 1649
spec 13206 13140 13207
* 3706 1377
+ 12156 13209
* 4354 51
* 4354 11843
+ 13211 13212
= 13213 1
+ 3706 13209
+ 4354 13212
= 13216 13204
= 13212 1
* 1 13138
* 5 13219
* 5 11846
* 17 13221
= 13222 1
* 64 13138
spec 12165 13138 12166
* 59 13138
* 69 11846
* 1 11846
= 13227 13228
= 70 1377
spec 66 5 1649
spec 13230 1 13231
refl 13226
law 13233
subst 13229 59 64 13232 13234
= 1 13227
* 153 1
* 117 59
= 13237 13238
all 13239
spec 86 5 1649
spec 13240 1 13241
spec 84 13138 13242
subst 13236 13226 13220 13243 13234
subst 13223 13226 13224 13235 13244
subst 13223 13224 13140 13225 13245
* 17 1377
* 5 13247
* 117 11843
* 17 13249
= 13250 70
= 13249 1
* 1377 17
* 11843 1
* 5 345
= 13254 13255
spec 85 17 7373
spec 13256 17 13257
* 70 17
* 153 117
= 13260 1172
refl 13259
law 13262
subst 13261 70 1377 2704 13263
= 1 13260
spec 12095 1 12096
spec 13239 17 13266
subst 13265 13259 13247 13267 13263
subst 13252 13259 13253 13264 13268
subst 13252 13253 13219 13258 13269
refl 13248
law 13271
subst 13251 13247 13219 13270 13272
* 17 345
= 12183 13274
spec 13240 17 13241
spec 13275 1377 13276
subst 13218 13248 13220 13273 13277
subst 13218 13220 13140 13246 13278
refl 13215
law 13280
subst 13217 13209 13140 13279 13281
+ 1 13212
= 13213 13283
spec 53 3706 1649
refl 13210
law 13286
subst 13284 12156 3706 13285 13287
subst 13214 13215 13203 13282 13288
* 4354 303
+ 13211 12183
= 13290 13291
* 5118 8
* 5118 5
+ 13294 12089
= 13293 13295
all 13296
spec 74 3706 1649
spec 13297 51 13298
spec 13292 1377 13299
subst 13202 13210 13203 13289 13300
subst 13202 13203 13155 13208 13301
refl 13199
law 13303
subst 13201 13193 13155 13302 13304
+ 1 13196
= 13197 13306
= 13195 1
* 51 51
* 51 1377
+ 13309 13310
* 51 11843
+ 13309 13312
= 13313 1
+ 51 13310
+ 51 13312
= 13316 303
spec 56 1377 1649
refl 13315
law 13319
subst 13317 13310 1377 13318 13320
+ 1 13312
= 13313 13322
spec 56 51 1649
refl 13311
law 13325
subst 13323 13309 51 13324 13326
subst 13314 13315 13149 13321 13327
* 51 303
+ 13309 55
= 13329 13330
spec 12654 51 12655
spec 13331 1377 13332
subst 13308 13311 13149 13328 13333
refl 13194
law 13335
subst 13307 13192 13149 13334 13336
subst 13198 13199 13156 13305 13337
* 13151 1
+ 55 12183
= 13339 13340
spec 11386 3706 11387
spec 13341 13149 13342
subst 13154 13194 13156 13338 13343
subst 13154 13156 13143 13191 13344
* 13148 486
* 13151 13132
= 13347 13339
= 13132 1
+ 1377 51
+ 1 11843
= 13168 13351
spec 15 1377 1649
spec 13352 51 13353
s 1377
+ 11843 51
= 1 13356
= 13356 1
s 2708
+ 11843 0
s 13360
= 13361 198
refl 13359
law 13363
subst 13362 2708 1377 2710 13364
addS 1377 0
law 13366
subst 13358 13359 13355 13365 13367
refl 13350
law 13369
subst 13357 13350 13355 13368 13370
= 13132 198
refl 486
law 13373
subst 13372 70 1377 2704 13374
subst 13349 13355 13350 13371 13375
subst 13349 13350 13149 13354 13376
refl 13346
law 13378
subst 13348 486 13149 13377 13379
* 1 13132
= 13145 13381
= 13144 1
+ 3706 51
spec 13206 51 13207
s 3706
+ 4354 51
= 1 13387
= 13387 1
+ 3706 0
s 13390
+ 4354 0
s 13392
= 13393 198
add0 3706
law 13395
refl 13391
law 13397
subst 13394 13390 3706 13396 13398
addS 3706 0
law 13400
subst 13389 13391 13386 13399 13401
refl 13384
law 13403
subst 13388 13384 13386 13402 13404
= 13144 198
spec 2702 5 2703
refl 491
law 13408
subst 13406 69 3706 13407 13409
subst 13383 13386 13384 13405 13410
subst 13383 13384 13148 13385 13411
refl 492
law 13413
subst 13382 491 13148 13412 13414
subst 13147 13346 13150 13380 13415
subst 13147 13150 13143 13345 13416
subst 13146 492 13143 13417 13414
+ 13142 51
+ 11843 4354
+ 13157 13420
+ 13421 51
= 13422 1
+ 51 13141
+ 13140 13424
+ 13157 303
+ 51 13166
= 13426 13427
* 17 11869
+ 13429 8
+ 13429 1
+ 5 13431
= 13430 13432
all 13433
spec 34 13140 1649
spec 13434 51 13435
spec 13428 13141 13436
+ 13141 51
+ 13140 13438
+ 13420 51
+ 13157 13440
= 13441 13166
= 13440 1
+ 1377 13148
+ 11843 303
= 13445 13183
spec 13175 51 13176
spec 13446 3706 13447
+ 1377 13384
+ 11843 13387
= 13450 13168
refl 13449
law 13452
subst 13451 13384 13148 13385 13453
+ 13420 1
+ 11843 13204
= 13455 13456
+ 7711 5
+ 13458 1
= 13459 13171
all 13460
spec 23 1377 1649
spec 13461 3706 13462
spec 13457 51 13463
subst 13443 13449 13444 13454 13464
subst 13443 13444 13424 13448 13465
refl 13439
law 13467
subst 13442 13438 13424 13466 13468
+ 13421 1
+ 13157 13455
= 13470 13471
+ 13429 5
+ 13473 1
= 13474 13430
all 13475
spec 23 13140 1649
spec 13476 13141 13477
spec 13472 51 13478
subst 13423 13439 13425 13469 13479
subst 13423 13425 13143 13437 13480
s 13142
= 1 13422
+ 13142 0
s 13484
+ 13421 0
s 13486
= 13487 198
add0 13142
law 13489
refl 13485
law 13491
subst 13488 13484 13142 13490 13492
addS 13142 0
law 13494
subst 13423 13485 13482 13493 13495
refl 13419
law 13497
subst 13483 13419 13482 13496 13498
= 13136 198
= 13135 1
* 1 3706
+ 13502 5
+ 1 13503
* 17 13504
* 5 4354
+ 13506 17
+ 5 13507
* 117 13508
= 13509 1
* 17 13503
+ 70 13511
* 117 13507
+ 153 13513
= 13514 1
+ 1377 13511
+ 11843 13513
= 13517 13168
= 13513 1
* 17 13502
+ 13520 69
* 117 13506
+ 13522 437
= 13523 1
+ 13140 69
+ 13157 437
= 13526 13166
refl 13525
law 13528
subst 13527 69 3706 13407 13529
+ 1 437
= 13523 13531
= 13522 1
* 17 3706
* 1 13534
* 5 12544
= 13536 59
= 12544 1
* 3706 17
spec 13275 17 13276
* 69 17
= 12550 1172
refl 13541
law 13543
subst 13542 69 3706 13407 13544
= 1 12550
* 437 1
* 117 70
= 13547 13548
spec 12095 5 12096
spec 13549 17 13550
subst 13546 13541 13534 13551 13544
subst 13538 13541 13539 13545 13552
subst 13538 13539 13139 13540 13553
refl 13535
law 13555
subst 13537 13534 13139 13554 13556
* 1377 3706
spec 13256 3706 13257
* 70 3706
* 153 4354
= 13561 11845
refl 13560
law 13563
subst 13562 70 1377 2704 13564
= 1 13561
spec 13239 3706 13266
subst 13566 13560 13520 13567 13564
subst 13533 13560 13558 13565 13568
subst 13533 13558 13535 13559 13569
subst 13533 13535 13140 13557 13570
refl 13521
law 13572
subst 13532 13520 13140 13571 13573
subst 13524 13525 13155 13530 13574
+ 13506 1
* 117 13576
+ 13522 345
= 13577 13578
spec 12062 13502 12063
spec 13579 5 13580
subst 13519 13521 13155 13575 13581
refl 13516
law 13583
subst 13518 13511 13155 13582 13584
+ 1 13513
= 13514 13586
refl 13512
law 13588
subst 13587 70 1377 2704 13589
subst 13515 13516 13161 13585 13590
spec 12062 1 12063
spec 11239 13503 13592
subst 13510 13512 13161 13591 13593
subst 13510 13161 13142 13178 13594
= 13135 345
= 13134 1
+ 13503 1
+ 13507 5
= 13599 1
+ 13502 13
+ 13506 8
+ 5 13576
= 13602 13603
* 17 5118
+ 13605 8
+ 13605 1
+ 5 13607
= 13606 13608
all 13609
spec 34 13502 1649
spec 13610 1 13611
spec 13604 5 13612
+ 13502 8
+ 13506 18
= 13615 13576
refl 13614
law 13617
subst 13616 8 13 11430 13618
+ 13507 1
+ 13506 25
= 13620 13621
+ 13605 5
+ 13623 1
= 13624 13606
all 13625
spec 23 13502 1649
spec 13626 5 13627
spec 13622 1 13628
subst 13600 13614 13601 13619 13629
subst 13600 13601 13504 13613 13630
= 13134 13
= 13133 1
* 5 13149
* 17 13152
= 13635 1
+ 5 13502
spec 5061 13502 5062
* 5 1377
+ 2330 13639
* 17 11843
+ 2328 13641
= 13642 1
+ 5 13639
+ 17 13641
= 13645 25
= 13641 1
* 64 17
spec 12165 17 12166
* 59 17
* 69 117
= 13651 1172
refl 13650
law 13653
subst 13652 59 64 13232 13654
= 1 13651
spec 84 17 13242
subst 13656 13650 13639 13657 13654
subst 13647 13650 13648 13655 13658
subst 13647 13648 13502 13649 13659
refl 13644
law 13661
subst 13646 13639 13502 13660 13662
+ 1 13641
= 13642 13664
refl 13640
law 13666
subst 13665 2330 5 2331 13667
subst 13643 13644 13637 13663 13668
spec 11255 1377 11256
subst 13636 13640 13637 13669 13670
subst 13636 13637 13503 13638 13671
= 13133 70
refl 487
law 13674
subst 13673 486 13149 13377 13675
subst 13633 13634 13503 13672 13676
refl 488
law 13678
subst 13632 487 13503 13677 13679
subst 13597 13598 13504 13631 13680
refl 489
law 13682
subst 13596 488 13504 13681 13683
subst 13501 13505 13142 13595 13684
refl 490
law 13686
subst 13500 489 13142 13685 13687
subst 13137 13482 13419 13499 13688
subst 13137 13419 13143 13481 13689
subst 13137 13143 492 13418 13690
gen 13691
gen 13692
gen 13693
mp 496 13131 13694
intro 13695
* 7957 5
* 8578 1
s 13698
= 13697 13699
imp 13700 89
all 13701
imp 13702 89
imp 13703 89
all 13704
imp 13705 89
= 58 260
imp 13707 89
all 13708
spec 9348 198 1649
spec 331 1 1649
mp 331 13710 13711
imp 714 191
imp 9212 13713
spec 6749 17 6750
spec 13714 117 13715
+ 198 5
= 13717 17
spec 505 5 1649
+ 6 17
= 13720 1
+ 51 13
+ 173 5
= 1 13723
= 13723 1
+ 4365 5
= 13726 1
+ 51 18
= 13728 303
refl 12685
law 13730
subst 13729 8 13 11430 13731
+ 4365 1
+ 51 25
= 13733 13734
spec 13187 5 13188
spec 13735 1 13736
subst 13727 12685 13722 13732 13737
= 13723 13
refl 7
law 13740
subst 13739 6 5055 5080 13741
subst 13725 13185 13722 13738 13742
subst 13724 7 13722 13743 13741
+ 303 5
spec 13187 1 13188
spec 13186 5 13746
= 13720 42
refl 13717
law 13749
subst 13748 198 303 6944 13750
subst 13721 13745 13722 13747 13751
subst 13721 13722 7 13744 13752
subst 13721 7 17 1649 13753
mp 13718 13719 13754
intro 13755
mp 507 13716 13756
mp 1674 13757 1649
mp 1120 13712 13758
* 9498 5
s 13054
= 13760 13761
imp 13762 89
all 13763
imp 13764 89
imp 13765 89
all 13766
imp 13767 89
* 7957 1
* 7956 7956
* 7956 13770
s 13771
= 13769 13772
imp 13773 89
all 13774
= 303 7956
imp 13776 89
all 13777
imp 13778 89
spec 435 464 1649
= 303 647
imp 13781 89
all 13782
imp 13783 89
imp 336 13784
imp 3277 13785
spec 343 173 1649
spec 13786 260 13787
mp 3273 13788 10783
mp 9395 13789 1649
mp 13779 13780 13790
* 642 769
s 13792
* 13793 5
s 13039
= 13794 13795
imp 13796 89
all 13797
imp 13798 89
imp 13799 89
all 13800
imp 13801 89
* 297 17
* 297 9497
* 13803 13804
+ 13805 5
* 9498 13806
= 13807 13761
imp 13808 89
all 13809
imp 13810 89
* 387 7956
* 1857 13812
+ 13813 1
spec 13800 13814 1649
* 7957 13814
* 8578 13813
s 13817
= 13816 13818
spec 13809 13813 1649
= 13807 1
* 7957 13813
+ 13822 13769
* 9498 13805
+ 13824 13760
= 13825 1
+ 13822 13772
* 9497 9497
* 9497 13828
s 13829
+ 13824 13830
= 13831 1
* 597 13813
s 13833
+ 13822 13834
* 8516 13805
s 13836
+ 13824 13837
= 13838 1
+ 7957 597
* 13840 13813
s 13841
+ 9498 8516
* 13843 13805
s 13844
* 1 13805
s 13846
= 13845 13847
= 1 8607
= 8607 1
+ 387 173
* 13851 596
s 13852
+ 297 387
* 13854 603
s 13855
= 13856 1
+ 7956 597
s 13858
= 1 13843
+ 9498 1
+ 9497 1
s 13862
= 13861 13863
spec 11 7956 1649
spec 13864 597 13865
refl 13840
law 13867
subst 13860 13840 13859 13866 13868
= 13856 198
* 13854 1
+ 650 392
= 13871 13872
+ 642 5
* 13874 1
+ 10088 59
= 13875 13876
all 13877
spec 80 387 1649
spec 13878 173 13879
spec 13873 596 13880
refl 13853
law 13882
subst 13870 13852 13858 13881 13883
subst 13857 13859 13840 13869 13884
s 5384
= 8607 13886
+ 387 17
s 13888
= 1 13854
addS 387 17
law 13891
refl 13851
law 13893
subst 13890 13851 13889 13892 13894
= 642 198
+ 297 117
= 1 13897
refl 13888
law 13899
subst 13898 13888 132 1649 13900
refl 297
law 13902
subst 13896 132 13888 13901 13903
subst 11393 13889 13851 13895 13904
refl 8578
law 13906
subst 13887 297 13851 13905 13907
subst 13850 13853 13840 13885 13908
subst 13849 8578 13840 13909 13907
refl 13842
law 13911
subst 13848 13840 8578 13910 13912
+ 13822 13833
s 13914
+ 13824 13836
s 13916
= 13917 198
= 1 13844
* 13843 1
* 9498 1
* 8516 1
+ 13921 13922
= 13920 13923
+ 13793 5
* 13925 1
* 13793 1
+ 13927 59
= 13926 13928
all 13929
spec 80 7957 1649
spec 13930 597 13931
spec 13924 13813 13932
refl 13841
law 13934
subst 13919 13841 13914 13933 13935
refl 13915
law 13937
subst 13918 13914 13841 13936 13938
addS 13822 13833
law 13940
subst 13839 13915 13842 13939 13941
subst 13839 13842 13818 13913 13942
+ 13824 198
= 13831 13944
= 1 13836
= 13836 1
* 173 1857
* 596 13812
* 13948 13949
* 603 13804
* 1 13951
= 13952 13829
* 387 13803
= 1 13954
= 13954 1
* 387 3348
* 387 17
* 297 13958
= 13959 650
refl 13957
law 13961
subst 13960 3348 596 1649 13962
+ 13506 11843
+ 3706 13964
+ 5 13965
= 1 13959
= 13959 1
+ 5 3706
* 4367 13969
* 11365 11849
= 13971 1
+ 13969 13964
+ 11849 1
+ 17 13204
= 13974 13975
spec 11131 3706 11132
spec 13976 13964 13977
* 51 13969
* 117 13969
+ 13979 13980
* 51 11849
* 132 11849
+ 13982 13983
= 13984 1
+ 13969 13980
+ 11849 13983
= 13987 13974
= 13983 1
+ 11843 13506
+ 1 7711
= 13172 13991
spec 15 11843 1649
spec 13992 13506 13993
* 117 3706
+ 153 13995
* 132 4354
+ 151 13997
= 13998 1
+ 11843 13995
+ 7711 13997
= 14001 13172
= 13997 1
* 5 437
* 17 1468
= 14005 70
refl 14004
law 14007
subst 14006 437 4354 4360 14008
* 11843 17
* 7711 1
* 17 981
= 14011 14012
spec 13240 117 13241
spec 14013 17 14014
* 153 17
* 151 117
= 14017 1172
refl 14016
law 14019
subst 14018 153 11843 12585 14020
= 1 14017
* 151 1
* 132 70
= 14023 14024
spec 12560 5 12561
spec 14025 17 14026
subst 14022 14016 13995 14027 14020
subst 14003 14016 14010 14021 14028
subst 14003 14010 14004 14015 14029
subst 14003 14004 13506 14009 14030
refl 14000
law 14032
subst 14002 13995 13506 14031 14033
+ 1 13997
= 13998 14035
refl 13996
law 14037
subst 14036 153 11843 12585 14038
subst 13999 14000 13990 14034 14039
* 132 25
+ 151 981
= 14041 14042
spec 4396 5 4397
spec 14043 3706 14044
subst 13989 13996 13990 14040 14045
subst 13989 13990 13964 13994 14046
refl 13986
law 14048
subst 13988 13980 13964 14047 14049
+ 1 13983
= 13984 14051
= 13982 1
* 51 3706
+ 226 14054
+ 4111 12630
= 14056 1
+ 5 14054
+ 17 12630
= 14059 25
spec 56 3706 1649
refl 14058
law 14062
subst 14060 14054 3706 14061 14063
+ 1 12630
= 14056 14065
refl 14055
law 14067
subst 14066 226 5 4140 14068
subst 14057 14058 13969 14064 14069
spec 12650 3706 12656
subst 14053 14055 13969 14070 14071
refl 13981
law 14073
subst 14052 13979 13969 14072 14074
subst 13985 13986 13973 14050 14075
spec 12750 13969 12751
subst 13972 13981 13973 14076 14077
subst 13972 13973 13966 13978 14078
* 4367 3348
* 11365 13958
= 14081 12748
= 13958 1
* 4365 5
* 4367 17
= 14085 1
+ 226 69
+ 4111 437
= 14088 1
+ 5 69
+ 17 437
= 14091 25
refl 14090
law 14093
subst 14092 69 3706 13407 14094
= 14088 13531
refl 14087
law 14097
subst 14096 226 5 4140 14098
subst 14089 14090 13969 14095 14099
= 12729 12732
spec 11386 17 11387
spec 14101 5 14102
subst 14086 14087 13969 14100 14103
= 13958 1377
refl 3348
law 14106
subst 14105 173 4365 4428 14107
subst 14083 14084 13969 14104 14108
refl 14080
law 14110
subst 14082 3348 13969 14109 14111
* 1 13958
= 13959 14113
subst 14114 387 4367 12226 13962
subst 13968 14080 13970 14112 14115
subst 13968 13970 13966 14079 14116
subst 13967 13957 13966 14117 13962
+ 5 11843
* 4365 14119
+ 17 7711
* 4367 14121
= 14122 1
+ 3706 13506
+ 14119 14124
+ 4354 13605
+ 14121 14126
= 14127 1
+ 11843 14124
+ 5 14129
+ 7711 14126
+ 17 14131
= 14132 25
= 14131 1
+ 3706 13990
+ 7711 13605
+ 4354 14136
= 14137 13204
refl 14135
law 14139
subst 14138 13990 13964 13994 14140
+ 7711 13204
+ 4354 13172
= 14142 14143
+ 876 8
+ 876 1
+ 5 14146
= 14145 14147
all 14148
spec 34 11843 1649
spec 14149 3706 14150
spec 14144 13506 14151
subst 14134 14135 13965 14141 14152
refl 14130
law 14154
subst 14133 14129 13965 14153 14155
+ 14121 1
+ 17 13172
= 14157 14158
spec 11131 11843 11132
spec 14159 14124 14160
subst 14128 14130 13966 14156 14161
* 51 14119
* 17 14119
+ 14163 14164
* 51 14121
* 117 14121
+ 14166 14167
= 14168 1
+ 14119 14164
+ 14121 14167
= 14171 14157
= 14167 1
+ 69 13641
* 117 7711
+ 437 14175
= 14176 1
+ 3706 13641
+ 4354 14175
= 14179 13204
= 14175 1
* 3706 117
spec 13275 117 13276
* 437 132
= 14184 2924
refl 13651
law 14186
subst 14185 69 3706 13407 14187
= 1 14184
spec 13549 117 13550
subst 14189 13651 13641 14190 14187
subst 14181 13651 14182 14188 14191
subst 14181 14182 13506 14183 14192
refl 14178
law 14194
subst 14180 13641 13506 14193 14195
+ 1 14175
= 14176 14197
refl 14174
law 14199
subst 14198 69 3706 13407 14200
subst 14177 14178 14124 14196 14201
* 117 25
+ 437 345
= 14203 14204
spec 12062 5 12063
spec 14205 11843 14206
subst 14173 14174 14124 14202 14207
refl 14170
law 14209
subst 14172 14164 14124 14208 14210
+ 1 14167
= 14168 14212
= 14166 1
+ 226 13312
* 51 7711
+ 4111 14216
= 14217 1
+ 5 13312
+ 17 14216
= 14220 25
spec 56 11843 1649
refl 14219
law 14223
subst 14221 13312 11843 14222 14224
+ 1 14216
= 14217 14226
refl 14215
law 14228
subst 14227 226 5 4140 14229
subst 14218 14219 14119 14225 14230
spec 12650 11843 12656
subst 14214 14215 14119 14231 14232
refl 14165
law 14234
subst 14213 14163 14119 14233 14235
subst 14169 14170 14125 14211 14236
spec 14101 14119 14102
subst 14123 14165 14125 14237 14238
subst 14123 14125 13966 14162 14239
* 4365 1857
* 4367 13803
= 14242 12729
= 13803 1
* 4367 5
* 11365 17
= 14246 1
+ 226 153
+ 4111 151
= 14249 1
+ 5 153
+ 17 151
= 14252 25
refl 14251
law 14254
subst 14253 153 11843 12585 14255
+ 1 151
= 14249 14257
refl 14248
law 14259
subst 14258 226 5 4140 14260
subst 14250 14251 14119 14256 14261
spec 12750 5 12751
subst 14247 14248 14119 14262 14263
= 13803 1377
refl 1857
law 14266
subst 14265 387 4367 12226 14267
subst 14244 14245 14119 14264 14268
refl 14241
law 14270
subst 14243 1857 14119 14269 14271
* 1 13803
= 13954 14273
refl 13948
law 14275
subst 14274 173 4365 4428 14276
subst 13956 14241 14120 14272 14277
subst 13956 14120 13966 14240 14278
subst 13956 13966 13957 14118 14279
subst 13956 13957 7956 13963 14280
subst 13955 13948 7956 14281 14276
* 9497 1
= 14283 13829
= 1 13951
= 13951 1
* 596 387
* 14287 7956
* 603 297
* 14289 9497
* 1 9497
= 14290 14291
spec 7364 387 7365
refl 14288
law 14294
subst 14292 14287 7956 14293 14295
= 1 14290
* 14289 1
* 603 650
= 14298 14299
spec 7390 387 7391
spec 14300 7956 14301
subst 14297 14288 13949 14302 14295
subst 14286 14288 13770 14296 14303
refl 13949
law 14305
subst 14285 13949 13770 14304 14306
refl 13771
law 14308
subst 14284 13770 13949 14307 14309
subst 13953 7956 13948 14282 14310
* 13803 1
* 8516 14312
* 13954 2088
= 14313 14314
* 8562 59
* 647 2215
= 14316 14317
all 14318
* 5656 59
* 942 70
= 14320 14321
all 14322
all 14323
spec 443 173 1649
spec 14324 596 14325
spec 14319 1857 14326
spec 14315 13812 14327
subst 13947 13950 13771 14311 14328
refl 13833
law 14330
subst 13946 13833 13771 14329 14331
refl 13827
law 14333
subst 13945 13771 13833 14332 14334
subst 13832 13835 13818 13943 14335
+ 13824 1
= 13825 14337
refl 13823
law 14339
subst 14338 13769 13772 1649 14340
subst 13826 13827 13818 14336 14341
+ 13805 1
* 9498 14343
+ 13824 13921
= 14344 14345
* 13793 8
+ 13794 13927
= 14347 14348
all 14349
spec 74 7957 1649
spec 14350 13813 14351
spec 14346 1 14352
subst 13821 13823 13818 14342 14353
mp 13819 13820 14354
intro 14355
mp 13811 13815 14356
intro 14357
mp 13802 1649 14358
intro 14359
gen 14360
mp 13775 13791 14361
intro 14362
dne 14363
mp 13768 1649 14364
intro 14365
gen 14366
mp 13709 13759 14367
intro 14368
dne 14369
mp 13706 1649 14370
intro 14371
gen 14372
mp 323 1649 14373
intro 14374
dne 14375
intro 14376
intro 14377
intro 14378
intro 14379
gen 14380
gen 14381
gen 14382
gen 14383
mp 485 13696 14384
intro 14385
* 1468 69
= 14387 1
* 117 83
* 117 69
* 132 14390
= 14391 1
* 117 12164
* 151 153
= 1 14394
spec 14025 70 14026
refl 439
law 14397
subst 14395 439 14393 14396 14398
= 14391 981
= 14390 1
* 17 153
= 1 14402
= 14402 1
= 14402 70
refl 12164
law 14406
subst 14405 70 1377 2704 14407
subst 14404 13639 13502 13660 14408
subst 14403 12164 13502 14409 14407
* 17 64
= 13995 1
* 1 69
= 14004 59
refl 14413
law 14415
subst 14414 69 3706 13407 14416
* 1377 5
spec 13256 5 13257
* 70 5
= 14016 1377
refl 14420
law 14422
subst 14421 70 1377 2704 14423
= 1 14016
spec 13239 5 13266
subst 14425 14420 14411 14426 14423
subst 14412 14420 14418 14424 14427
subst 14412 14418 14413 14419 14428
subst 14412 14413 13502 14417 14429
= 14390 345
refl 83
law 14432
subst 14431 59 64 13232 14433
subst 14401 14411 13502 14430 14434
subst 14401 13502 12164 14410 14435
refl 14389
law 14437
subst 14400 83 12164 14436 14438
subst 14392 14393 439 14399 14439
spec 12559 59 12562
subst 14388 14389 439 14440 14441
gen 14442
gen 14443
gen 14444
gen 14445
mp 444 14386 14446
intro 14447
* 17 13138
s 14449
= 3351 14450
imp 14451 89
all 14452
imp 14453 89
s 59
* 6 14455
= 14456 430
spec 14452 14455 1649
s 64
* 198 14459
* 1 1
* 1 14461
s 14462
= 14460 14463
* 6 5
s 14465
* 8196 14466
= 14467 1
+ 14461 14462
+ 14461 14469
+ 14461 14470
+ 1 14471
+ 1 14472
+ 1 14473
+ 51 14474
+ 51 14475
* 198 198
* 198 14477
s 14478
* 6 6
* 6 14480
s 14481
= 1 14482
= 14482 1
+ 14475 51
+ 428 429
+ 428 14486
+ 428 14487
+ 5 14488
+ 5 14489
+ 5 14490
+ 51 14491
+ 14492 51
= 14493 1
+ 14474 51
+ 51 14495
+ 14491 51
+ 51 14497
= 14498 303
= 14497 1
+ 51 14473
+ 1 14501
spec 12686 14473 12688
+ 14473 51
+ 1 14504
+ 14490 51
+ 5 14506
= 14507 8
= 14506 1
+ 51 14472
+ 1 14510
spec 12686 14472 12688
+ 14472 51
+ 1 14513
+ 14489 51
+ 5 14515
= 14516 8
= 14515 1
+ 51 14471
+ 1 14519
spec 12686 14471 12688
+ 14471 51
+ 1 14522
+ 14488 51
+ 5 14524
= 14525 8
= 14524 1
+ 51 14470
+ 14461 14528
+ 428 303
+ 428 1
+ 51 14531
= 14530 14532
+ 13138 8
+ 13138 1
+ 5 14535
= 14534 14536
all 14537
spec 34 14461 1649
spec 14538 51 14539
spec 14533 14470 14540
+ 14470 51
+ 14461 14542
+ 14487 51
+ 428 14544
= 14545 14531
= 14544 1
+ 51 14469
+ 14461 14548
spec 14533 14469 14540
+ 14469 51
+ 14461 14551
+ 14486 51
+ 428 14553
= 14554 14531
= 14553 1
+ 51 14462
+ 14461 14557
spec 14533 14462 14540
+ 14462 51
+ 14461 14560
+ 429 51
+ 428 14562
= 14563 14531
+ 429 1
+ 1 429
= 14565 14566
spec 15 14462 1649
spec 14567 51 14568
refl 14561
law 14570
subst 14564 14560 14557 14569 14571
+ 14486 1
+ 428 14565
= 14573 14574
+ 13138 5
+ 14576 1
= 14577 14534
all 14578
spec 23 14461 1649
spec 14579 14462 14580
spec 14575 51 14581
subst 14556 14561 14558 14572 14582
subst 14556 14558 14548 14559 14583
refl 14552
law 14585
subst 14555 14551 14548 14584 14586
+ 14487 1
+ 428 14573
= 14588 14589
spec 14579 14469 14580
spec 14590 51 14591
subst 14547 14552 14549 14587 14592
subst 14547 14549 14528 14550 14593
refl 14543
law 14595
subst 14546 14542 14528 14594 14596
+ 14488 1
+ 428 14588
= 14598 14599
spec 14579 14470 14580
spec 14600 51 14601
subst 14527 14543 14529 14597 14602
subst 14527 14529 14519 14541 14603
refl 14523
law 14605
subst 14526 14522 14519 14604 14606
+ 14489 1
+ 5 14598
= 14608 14609
spec 22 14471 11174
spec 14610 51 14611
subst 14518 14523 14520 14607 14612
subst 14518 14520 14510 14521 14613
refl 14514
law 14615
subst 14517 14513 14510 14614 14616
+ 14490 1
+ 5 14608
= 14618 14619
spec 22 14472 11174
spec 14620 51 14621
subst 14509 14514 14511 14617 14622
subst 14509 14511 14501 14512 14623
refl 14505
law 14625
subst 14508 14504 14501 14624 14626
+ 14491 1
+ 5 14618
= 14628 14629
spec 22 14473 11174
spec 14630 51 14631
subst 14500 14505 14502 14627 14632
subst 14500 14502 14475 14503 14633
refl 14496
law 14635
subst 14499 14495 14475 14634 14636
+ 14492 1
+ 51 14628
= 14638 14639
spec 13187 14474 13188
spec 14640 51 14641
subst 14494 14496 14476 14637 14642
s 14475
= 1 14493
+ 14475 0
s 14646
+ 14492 0
s 14648
= 14649 198
add0 14475
law 14651
refl 14647
law 14653
subst 14650 14646 14475 14652 14654
addS 14475 0
law 14656
subst 14494 14647 14644 14655 14657
refl 14485
law 14659
subst 14645 14485 14644 14658 14660
= 14482 198
= 14481 1
+ 1 14461
+ 1 14664
+ 51 14665
* 303 14666
+ 5 428
+ 5 14668
+ 51 14669
* 5055 14670
= 14671 1
+ 1 14470
+ 14666 14673
+ 5 14487
+ 14670 14675
= 14676 1
+ 14665 14673
+ 51 14678
+ 14669 14675
+ 51 14680
= 14681 303
= 14680 1
+ 14664 14673
+ 1 14684
+ 14668 14675
+ 5 14686
= 14687 8
= 14686 1
+ 14461 14673
+ 1 14690
+ 428 14675
+ 5 14692
= 14693 8
+ 428 8
+ 5 14531
= 14695 14696
spec 14538 1 14539
spec 14697 14470 14698
refl 14691
law 14700
subst 14694 14690 14472 14699 14701
+ 14668 1
= 14703 14696
spec 22 14461 11174
spec 14704 14673 14705
subst 14689 14691 14473 14702 14706
refl 14685
law 14708
subst 14688 14684 14473 14707 14709
+ 14669 1
+ 5 14703
= 14711 14712
spec 22 14664 11174
spec 14713 14673 14714
subst 14683 14685 14474 14710 14715
refl 14679
law 14717
subst 14682 14678 14474 14716 14718
+ 14670 1
+ 51 14711
= 14720 14721
spec 13187 14665 13188
spec 14722 14673 14723
subst 14677 14679 14475 14719 14724
* 51 14666
* 1 14666
+ 14726 14727
* 51 14670
* 5 14670
+ 14729 14730
= 14731 1
+ 14666 14727
+ 14670 14730
= 14734 14720
= 14730 1
* 1 14665
+ 52 14737
* 5 14669
+ 2330 14739
= 14740 1
+ 1 14737
+ 5 14739
= 14743 8
= 14739 1
* 1 14664
+ 14461 14746
* 5 14668
+ 428 14748
= 14749 14531
* 5 8
+ 428 59
= 14751 14752
spec 73 1 4733
spec 14753 14461 14754
refl 14747
law 14756
subst 14750 14746 14469 14755 14757
spec 14753 14664 14754
subst 14745 14747 14470 14758 14759
refl 14742
law 14761
subst 14744 14737 14470 14760 14762
+ 1 14739
= 14740 14764
refl 14738
law 14766
subst 14765 52 1 4720 14767
subst 14741 14742 14673 14763 14768
spec 4732 14665 4734
subst 14736 14738 14673 14769 14770
refl 14733
law 14772
subst 14735 14727 14673 14771 14773
+ 1 14730
= 14731 14775
= 14729 1
* 51 14665
+ 13309 14778
* 51 14669
+ 13309 14780
= 14781 1
+ 51 14778
+ 51 14780
= 14784 303
= 14780 1
* 51 14664
+ 55 14787
* 51 14668
+ 226 14789
= 14790 1
+ 1 14787
+ 5 14789
= 14793 8
= 14789 1
* 51 14461
+ 55 14796
* 51 428
+ 226 14798
= 14799 1
+ 1 14796
+ 5 14798
= 14802 8
spec 56 14461 1649
refl 14801
law 14805
subst 14803 14796 14461 14804 14806
+ 1 14798
= 14799 14808
refl 14797
law 14810
subst 14809 55 1 5117 14811
subst 14800 14801 14664 14807 14812
spec 12654 1 12655
spec 12653 14461 14814
subst 14795 14797 14664 14813 14815
refl 14792
law 14817
subst 14794 14787 14664 14816 14818
+ 1 14789
= 14790 14820
refl 14788
law 14822
subst 14821 55 1 5117 14823
subst 14791 14792 14665 14819 14824
spec 12653 14664 14814
subst 14786 14788 14665 14825 14826
refl 14783
law 14828
subst 14785 14778 14665 14827 14829
+ 1 14780
= 14781 14831
refl 14779
law 14833
subst 14832 13309 51 13324 14834
subst 14782 14783 14666 14830 14835
spec 13331 14665 13332
subst 14777 14779 14666 14836 14837
refl 14728
law 14839
subst 14776 14726 14666 14838 14840
subst 14732 14733 14674 14774 14841
spec 11386 1 11387
spec 11385 14666 14843
subst 14672 14728 14674 14842 14844
subst 14672 14674 14475 14725 14845
* 303 14477
* 5055 14480
= 14848 11383
= 14480 1
* 303 303
* 5055 5055
= 14852 1
+ 303 14664
spec 13186 14664 13746
* 1 303
+ 13329 14856
* 51 5055
* 5 5055
+ 14858 14859
= 14860 1
+ 303 14856
+ 5055 14859
= 14863 13185
= 14859 1
+ 52 14461
+ 2330 428
+ 1 428
= 14867 14868
refl 14866
law 14870
subst 14869 52 1 4720 14871
spec 4732 1 4734
subst 14865 14866 14664 14872 14873
refl 14862
law 14875
subst 14864 14856 14664 14874 14876
+ 1 14859
= 14860 14878
= 14858 1
+ 13309 226
= 14881 1
+ 51 55
+ 51 226
= 14884 303
refl 14883
law 14886
subst 14885 55 1 5117 14887
+ 1 226
= 14881 14889
refl 13330
law 14891
subst 14890 13309 51 13324 14892
subst 14882 14883 303 14888 14893
spec 13331 1 13332
subst 14880 13330 303 14894 14895
refl 14857
law 14897
subst 14879 13329 303 14896 14898
subst 14861 14862 14854 14877 14899
spec 11385 303 14843
subst 14853 14857 14854 14900 14901
subst 14853 14854 14666 14855 14902
* 303 198
* 5055 6
= 14905 11383
refl 14904
law 14907
subst 14906 198 303 6944 14908
* 1 6
= 14480 14910
refl 14477
law 14912
subst 14911 198 303 6944 14913
subst 14850 14904 14851 14909 14914
subst 14850 14851 14666 14903 14915
refl 14847
law 14917
subst 14849 14477 14666 14916 14918
* 1 14480
= 14481 14920
refl 14478
law 14922
subst 14921 198 303 6944 14923
subst 14663 14847 14667 14919 14924
subst 14663 14667 14475 14846 14925
refl 14479
law 14927
subst 14662 14478 14475 14926 14928
subst 14484 14644 14485 14661 14929
subst 14484 14485 14476 14643 14930
subst 14483 14479 14476 14931 14928
+ 51 303
+ 51 14664
* 14933 14934
+ 51 5055
+ 51 14668
* 14936 14937
= 14938 1
+ 1 14673
+ 51 14940
+ 14934 14941
+ 5 14675
+ 51 14943
+ 14937 14944
= 14945 1
+ 14664 14941
+ 51 14947
+ 14668 14944
+ 51 14949
= 14950 303
= 14949 1
+ 14461 14941
+ 1 14953
+ 428 14944
+ 5 14955
= 14956 8
= 14955 1
+ 14461 14940
+ 51 14959
+ 428 14943
+ 51 14961
= 14962 303
= 14961 1
spec 14697 14673 14698
subst 14964 14691 14473 14702 14965
refl 14960
law 14967
subst 14963 14959 14473 14966 14968
spec 14533 14940 14540
subst 14958 14960 14501 14969 14970
refl 14954
law 14972
subst 14957 14953 14501 14971 14973
spec 14704 14941 14705
subst 14952 14954 14502 14974 14975
subst 14952 14502 14475 14503 14976
refl 14948
law 14978
subst 14951 14947 14475 14977 14979
+ 14937 1
+ 51 14703
= 14981 14982
spec 13187 14664 13188
spec 14983 14941 14984
subst 14946 14948 14476 14980 14985
* 51 14934
* 303 14934
+ 14987 14988
* 51 14937
* 5055 14937
+ 14990 14991
= 14992 1
+ 14934 14988
+ 14937 14991
= 14995 14981
= 14991 1
+ 1 14469
+ 14934 14998
+ 5 14486
+ 14937 15000
= 15001 1
+ 14664 14998
+ 51 15003
+ 14668 15000
+ 51 15005
= 15006 303
= 15005 1
+ 14461 14998
+ 1 15009
+ 428 15000
+ 5 15011
= 15012 8
spec 14697 14469 14698
refl 15010
law 15015
subst 15013 15009 14673 15014 15016
spec 14704 14998 14705
subst 15008 15010 14940 15017 15018
refl 15004
law 15020
subst 15007 15003 14940 15019 15021
spec 14983 14998 14984
subst 15002 15004 14941 15022 15023
* 1 14934
+ 14987 15025
* 5 14937
+ 14990 15027
= 15028 1
+ 14934 15025
+ 14937 15027
= 15031 14981
= 15027 1
+ 52 14746
+ 2330 14748
= 15035 1
+ 1 14746
+ 5 14748
= 15038 8
refl 15037
law 15040
subst 15039 14746 14469 14755 15041
+ 1 14748
= 15035 15043
refl 15034
law 15045
subst 15044 52 1 4720 15046
subst 15036 15037 14998 15042 15047
spec 4732 14664 4734
subst 15033 15034 14998 15048 15049
refl 15030
law 15051
subst 15032 15025 14998 15050 15052
+ 1 15027
= 15028 15054
= 14990 1
+ 13309 14787
+ 13309 14789
= 15058 1
+ 51 14787
+ 51 14789
= 15061 303
refl 15060
law 15063
subst 15062 14787 14664 14816 15064
= 15058 14820
refl 15057
law 15067
subst 15066 13309 51 13324 15068
subst 15059 15060 14934 15065 15069
spec 13331 14664 13332
subst 15056 15057 14934 15070 15071
refl 15026
law 15073
subst 15055 14987 14934 15072 15074
subst 15029 15030 14999 15053 15075
spec 11385 14934 14843
subst 14997 15026 14999 15076 15077
subst 14997 14999 14941 15024 15078
refl 14994
law 15080
subst 14996 14988 14941 15079 15081
+ 1 14991
= 14992 15083
refl 14989
law 15085
subst 15084 14987 14934 15072 15086
subst 14993 14994 14942 15082 15087
* 14936 1
+ 55 11383
= 15089 15090
spec 11386 303 11387
spec 15091 14934 15092
subst 14939 14989 14942 15088 15093
subst 14939 14942 14476 14986 15094
* 198 1
s 15096
* 14933 15097
* 14936 14466
= 15099 15089
= 14466 1
+ 14664 51
+ 14668 51
= 15103 1
+ 51 14461
+ 1 15105
spec 12686 14461 12688
+ 14461 51
+ 1 15108
+ 428 51
+ 5 15110
= 15111 8
= 14531 14868
spec 15 14461 1649
spec 15113 51 15114
refl 15109
law 15116
subst 15112 15108 15105 15115 15117
spec 14704 51 14705
subst 15104 15109 15106 15118 15119
subst 15104 15106 14934 15107 15120
s 14664
= 1 15103
+ 14664 0
s 15124
+ 14668 0
s 15126
= 15127 198
add0 14664
law 15129
refl 15125
law 15131
subst 15128 15124 14664 15130 15132
addS 14664 0
law 15134
subst 15104 15125 15122 15133 15135
refl 15102
law 15137
subst 15123 15102 15122 15136 15138
= 14466 198
= 14465 1
* 303 1
* 5055 5
= 15143 1
+ 55 14461
+ 226 428
= 15146 14868
refl 15145
law 15148
subst 15147 55 1 5117 15149
spec 11385 1 14843
subst 15144 15145 14664 15150 15151
= 14465 64
refl 15096
law 15154
subst 15153 198 303 6944 15155
subst 15141 15142 14664 15152 15156
refl 15097
law 15158
subst 15140 15096 14664 15157 15159
subst 15101 15122 15102 15139 15160
subst 15101 15102 14934 15121 15161
refl 15098
law 15163
subst 15100 15097 14934 15162 15164
* 1 14466
= 14467 15166
s 198
= 8196 1
+ 303 51
+ 5055 51
= 15171 1
+ 51 6919
+ 51 5060
= 15174 303
refl 15173
law 15176
subst 15175 6919 303 6921 15177
spec 13186 51 13746
subst 15172 15173 14933 15178 15179
s 303
= 1 15171
+ 303 0
s 15183
+ 5055 0
s 15185
= 15186 198
add0 303
law 15188
refl 15184
law 15190
subst 15187 15183 303 15189 15191
addS 303 0
law 15193
subst 15172 15184 15181 15192 15194
refl 15170
law 15196
subst 15182 15170 15181 15195 15197
= 8196 198
refl 15168
law 15200
subst 15199 198 303 6944 15201
subst 15169 15181 15170 15198 15202
subst 15169 15170 14933 15180 15203
* 15168 15097
refl 15205
law 15206
subst 15167 15168 14933 15204 15207
subst 14468 15098 14935 15165 15208
subst 14468 14935 14476 15095 15209
subst 14468 14476 14479 14932 15210
subst 14464 198 5 6284 15211
mp 14457 14458 15212
intro 15213
mp 14454 1649 15214
intro 15215
gen 15216
mp 201 6277 15217
intro 15218
dne 15219
intro 15220
gen 15221
mp 436 14448 15222
intro 15223
spec 203 1 1649
mp 197 15225 6222
intro 15226
gen 15227
mp 427 15224 15228
intro 15229
imp 414 89
all 15231
= 9890 17
imp 15233 89
all 15234
imp 15235 89
imp 15236 89
imp 695 15237
imp 15238 89
imp 15239 89
all 15240
imp 15241 89
* 198 5
spec 404 15243 1649
spec 15242 17 15244
imp 703 89
all 15246
imp 15247 89
spec 15246 1 1649
imp 9897 703
* 465 1
+ 15251 5
= 15252 596
imp 15253 89
all 15254
imp 15255 89
imp 15256 89
imp 7676 15257
imp 15258 89
imp 15259 7685
all 15260
= 407 603
imp 15262 89
all 15263
imp 15264 89
imp 15265 89
imp 250 15266
imp 15267 89
= 603 252
imp 15269 89
all 15270
imp 15271 89
imp 15272 89
imp 250 15273
imp 15274 89
imp 15268 15275
all 15276
all 15277
spec 418 117 1649
spec 15278 17 15279
spec 15261 5 15280
spec 15250 1 15281
mp 414 15282 1649
mp 259 15249 15283
intro 15284
mp 15248 1649 15285
intro 15286
gen 15287
mp 15232 15245 15288
intro 15289
dne 15290
gen 15291
gen 15292
gen 15293
mp 425 15230 15294
intro 15295
mp 413 1649 10036
intro 15297
dne 15298
mp 250 1649 15299
mp 411 1649 1649
intro 15301
intro 15302
mp 413 1649 15303
intro 15304
dne 15305
spec 548 1 1649
= 1 10049
subst 15308 407 132 1649 10057
subst 3327 407 252 10058 15309
mp 253 15307 15310
intro 15311
mp 550 1649 15312
intro 15313
gen 15314
mp 410 15306 15315
intro 15316
dne 15317
mp 256 15300 15318
intro 15319
intro 15320
gen 15321
gen 15322
gen 15323
gen 15324
mp 419 15296 15325
intro 15326
= 393 173
imp 15328 89
all 15329
imp 15330 89
imp 15331 89
imp 391 15332
imp 15333 89
imp 15334 89
all 15335
imp 15336 89
imp 403 15337
all 15338
= 6289 0
imp 15340 89
all 15341
imp 15342 89
imp 15343 89
imp 6288 15344
imp 15345 89
imp 15346 89
all 15347
imp 15348 89
ind 403
+ 58 0
= 15351 0
imp 15352 89
all 15353
imp 15354 89
imp 15355 89
imp 331 15356
imp 15357 89
spec 15347 0 1649
mp 331 1649 13711
* 198 0
+ 15361 0
= 15362 0
spec 15353 0 1649
* 6 0
+ 15365 0
= 15366 1
mul0 198
law 15368
add0 15361
law 15370
subst 15367 15361 0 15369 15371
mp 15363 15364 15372
intro 15373
mp 15355 15360 15374
intro 15375
mp 15358 15359 15376
intro 15377
mp 15349 15350 15378
+ 650 5
= 15380 387
imp 15381 89
all 15382
imp 15383 89
imp 15384 89
imp 6304 15385
imp 15386 89
imp 15387 89
all 15388
imp 15389 89
mp 397 1649 1649
intro 15391
intro 15392
mp 399 1649 15393
intro 15394
dne 15395
+ 10088 5
= 15397 297
imp 15398 89
all 15399
imp 15400 89
imp 15401 89
imp 6319 15402
imp 15403 89
imp 15404 89
all 15405
imp 15406 89
= 6 387
imp 15408 89
= 7899 297
imp 15410 89
all 15411
imp 15412 89
+ 650 173
= 15414 387
imp 15415 89
all 15416
imp 15417 89
imp 15418 89
imp 15413 15419
imp 15420 89
spec 15405 6 1649
imp 5059 89
= 7904 5
imp 15424 89
all 15425
imp 15426 89
imp 15423 15427
imp 3489 15428
spec 215 6 1649
spec 15429 387 15430
mp 9228 15431 1649
mp 15409 15432 1649
mp 15413 1649 15433
+ 392 6
= 15435 173
spec 15416 1 1649
+ 647 173
= 15438 1
s 393
s 10079
= 15441 198
refl 15440
law 15443
subst 15442 393 17 1649 15444
addS 392 5
law 15446
subst 15439 15440 173 15445 15447
mp 15436 15437 15448
intro 15449
mp 15418 15434 15450
intro 15451
mp 15421 15422 15452
intro 15453
mp 15407 1649 15454
intro 15455
+ 650 0
= 15457 387
imp 15458 89
all 15459
imp 15460 89
imp 15461 89
imp 3277 15462
imp 15463 89
spec 15405 0 1649
spec 331 117 1649
mp 3277 1649 15466
* 387 198
+ 15468 0
= 15469 173
spec 15459 198 1649
+ 10502 0
= 15472 1
+ 392 387
= 10347 1
+ 64 1
+ 64 173
= 15476 15477
= 1 297
= 1 173
refl 6
law 15481
subst 15480 6 387 1649 15482
refl 387
law 15484
subst 15479 387 6 15483 15485
+ 58 6
refl 15487
law 15488
subst 15478 6 387 15486 15489
subst 15475 15435 173 15448 15490
mulS 387 1
law 15492
add0 15468
law 15494
subst 15473 15468 15474 15493 15495
subst 15473 15474 173 15491 15496
mp 15470 15471 15497
intro 15498
mp 15461 15467 15499
intro 15500
mp 15464 15465 15501
intro 15502
mp 15407 1649 15503
intro 15504
mp 15409 15456 15505
intro 15506
dne 15507
mp 15407 1649 15508
intro 15509
gen 15510
mp 396 15396 15511
intro 15512
dne 15513
intro 15514
mp 399 1649 10238
intro 15516
dne 15517
mp 391 15515 15518
mp 15390 1649 15519
intro 15520
gen 15521
mp 402 1649 15522
intro 15523
dne 15524
intro 15525
gen 15526
mp 15339 15379 15527
gen 15528
mp 405 15327 15529
intro 15530
= 8 387
imp 15532 89
all 15533
imp 15534 89
imp 15535 372
imp 336 15536
all 15537
imp 15538 376
imp 15539 89
imp 15540 89
imp 336 15541
imp 15542 89
imp 15543 89
all 15544
imp 15545 89
imp 384 15546
all 15547
= 8 0
imp 15549 89
all 15550
imp 15551 89
imp 15552 372
imp 336 15553
all 15554
imp 15555 205
imp 15556 89
imp 15557 89
imp 336 15558
imp 15559 89
imp 15560 89
all 15561
imp 15562 89
ind 384
= 59 173
imp 15565 89
all 15566
imp 15567 89
imp 15552 15568
imp 336 15569
all 15570
imp 107 89
imp 15571 15572
imp 15573 89
imp 15574 89
imp 331 15575
imp 15576 89
spec 15561 198 1649
= 303 0
imp 15579 89
all 15580
imp 15581 89
spec 186 0 1649
spec 2842 1 2843
spec 2841 0 15584
mp 336 15585 1649
mp 15552 15586 1649
mp 15582 15583 15587
intro 15588
dne 15589
intro 15590
intro 15591
gen 15592
mp 15571 1649 15593
mp 107 15594 9872
intro 15595
mp 15574 15360 15596
intro 15597
mp 15577 15578 15598
intro 15599
mp 15563 15564 15600
= 8 297
imp 15602 89
all 15603
imp 15604 89
imp 15605 372
imp 336 15606
all 15607
imp 15608 1743
imp 15609 89
imp 15610 89
imp 336 15611
imp 15612 89
imp 15613 89
all 15614
imp 15615 89
* 5 173
= 303 15617
imp 15618 89
all 15619
imp 15620 89
* 17 387
= 59 15622
imp 15623 89
all 15624
imp 15625 89
imp 15535 15626
imp 336 15627
all 15628
= 118 15617
imp 15630 89
all 15631
imp 15632 89
imp 15633 89
imp 15629 15634
imp 15635 89
imp 15636 89
imp 15621 15637
imp 15638 89
spec 15614 14910 1649
spec 342 6 2982
mp 336 15641 1649
spec 331 5 1649
mp 6242 15642 15643
mp 15621 1649 15644
imp 15480 89
= 70 117
imp 15647 89
all 15648
imp 15649 89
= 70 153
imp 15651 89
all 15652
imp 15653 89
imp 15650 15654
spec 356 1 1649
spec 355 5 15656
spec 15655 173 15657
imp 452 500
imp 336 15659
spec 15660 1 1649
mp 336 15661 1649
spec 221 17 13020
spec 214 173 13018
mp 15535 15664 1649
mp 15646 15665 1649
mp 391 15663 15666
mp 368 15662 15667
mp 372 15658 15668
mp 15626 1649 15669
intro 15670
= 64 15617
spec 15624 5 1649
= 1377 15622
subst 2324 1 173 1649 2326
* 1 387
= 392 15676
spec 66 173 1649
spec 15677 5 15678
subst 15674 173 1 15675 15679
mp 15672 15673 15680
intro 15681
mp 15626 1649 15682
intro 15683
mp 15646 15671 15684
intro 15685
dne 15686
intro 15687
intro 15688
gen 15689
mp 15629 1649 15690
= 8 15617
imp 15692 89
all 15693
imp 15694 89
spec 3940 1 3941
spec 4106 14910 15696
mp 126 15697 1649
spec 363 1 1649
spec 362 6 15699
mp 6242 15700 15643
mp 15695 15698 15701
mp 15633 15691 15702
intro 15703
mp 15636 15645 15704
intro 15705
mp 15639 15640 15706
intro 15707
intro 15708
mp 126 1649 1649
intro 15710
intro 15711
mp 377 1649 15712
intro 15713
dne 15714
mp 126 15709 15715
intro 15716
mp 375 1649 1649
intro 15718
intro 15719
mp 377 1649 15720
intro 15721
dne 15722
mp 375 15717 15723
intro 15724
mp 378 1649 1649
intro 15726
intro 15727
mp 380 1649 15728
intro 15729
dne 15730
mp 378 15725 15731
intro 15732
mp 380 1649 9190
intro 15734
dne 15735
mp 336 15733 15736
intro 15737
mp 381 15738 1649
mp 15616 1649 15739
intro 15740
gen 15741
mp 383 1649 15742
intro 15743
dne 15744
intro 15745
gen 15746
mp 15548 15601 15747
gen 15748
mp 386 15531 15749
intro 15750
+ 2328 1
= 15752 69
imp 15753 89
all 15754
imp 15755 89
= 25 2328
imp 15757 89
all 15758
imp 15759 89
= 3945 5
imp 15761 89
all 15762
imp 15763 89
imp 15764 126
imp 3953 15765
spec 4107 2330 4108
spec 15766 59 15767
= 5 2330
spec 4136 2330 4137
mp 15769 15770 2334
mp 15760 15768 15771
= 3945 153
imp 15773 89
all 15774
imp 15775 89
imp 336 15776
imp 4008 15777
= 152 1478
imp 15779 89
all 15780
imp 15781 89
imp 113 15782
imp 4012 15783
all 15784
= 2525 153
imp 15786 89
all 15787
imp 15788 89
imp 113 15789
imp 3322 15790
all 15791
all 15792
spec 162 5 1649
spec 15793 5 15794
spec 15785 51 15795
spec 15778 1 15796
mp 4171 15797 4198
mp 336 15798 1649
mp 15756 15772 15799
intro 15800
gen 15801
gen 15802
mp 364 15751 15803
intro 15804
= 981 437
imp 15806 89
all 15807
imp 15808 89
* 117 64
= 15810 69
spec 15807 64 1649
* 132 3706
= 15813 1
* 345 5
* 1478 17
= 15816 1377
refl 15815
law 15818
subst 15817 345 17 1649 15819
= 1 15816
spec 12560 1 12561
spec 12094 5 15822
subst 15821 15815 15810 15823 15819
subst 15814 15815 69 15820 15824
mp 15811 15812 15825
intro 15826
mp 15809 1649 15827
intro 15828
gen 15829
mp 348 1649 15830
intro 15831
dne 15832
intro 15833
gen 15834
gen 15835
gen 15836
mp 357 15805 15837
intro 15838
+ 13309 1
= 15840 69
imp 15841 89
all 15842
imp 15843 89
= 303 13309
imp 15845 89
all 15846
imp 15847 89
= 15840 5
imp 15849 89
all 15850
imp 15851 89
imp 15852 336
imp 15848 15853
spec 2842 13309 2843
spec 15854 59 15855
= 51 13309
imp 4074 336
spec 115 51 1649
spec 15858 13309 15859
= 1 13309
refl 13309
law 15862
subst 15861 13309 51 13324 15863
mp 15857 15860 15864
mp 15848 15856 15865
= 15840 153
imp 15867 89
all 15868
imp 15869 89
imp 336 15870
imp 577 15871
= 4112 1478
imp 15873 89
all 15874
imp 15875 89
imp 113 15876
imp 448 15877
all 15878
spec 4192 5 4193
spec 15879 51 15880
spec 15872 1 15881
mp 307 15882 1649
mp 336 15883 1649
mp 15844 15866 15884
intro 15885
intro 15886
gen 15887
gen 15888
mp 344 15839 15889
intro 15890
gen 6248
mp 332 15891 15892
intro 15893
imp 2324 89
spec 214 5 13018
imp 376 368
spec 211 5 1649
spec 15897 1 15898
mp 205 15899 1649
mp 209 15896 15900
spec 4136 1 4137
subst 2324 1 5 1649 2326
mp 109 15902 15903
mp 113 1649 15904
intro 15905
mp 15895 15901 15906
intro 15907
gen 15908
gen 15909
mp 327 15894 15910
intro 15911
+ 13803 1
= 15913 153
imp 15914 89
all 15915
imp 15916 89
= 309 13803
imp 15918 89
all 15919
imp 15920 89
s 3068
+ 15922 1
= 15923 8881
imp 15924 89
all 15925
imp 15926 89
+ 8881 1
= 15928 5
imp 15929 89
all 15930
imp 15931 89
= 15923 5
imp 15933 89
all 15934
imp 15935 89
imp 15932 15936
imp 15927 15937
* 596 132
s 15939
+ 15940 1
= 15941 17
imp 15942 89
all 15943
imp 15944 89
= 15941 5
imp 15946 89
all 15947
imp 15948 89
imp 113 15949
imp 15945 15950
all 15951
spec 130 13132 1649
spec 15952 1857 15953
spec 15938 70 15954
+ 151 51
+ 15956 1
= 15957 13803
imp 15958 89
all 15959
imp 15960 89
= 309 15956
imp 15962 89
all 15963
imp 15964 89
+ 3068 51
= 15923 15966
imp 15967 89
all 15968
imp 15969 89
+ 15966 1
= 15971 5
imp 15972 89
all 15973
imp 15974 89
imp 15975 15936
imp 15970 15976
+ 153 51
spec 15952 15978 15953
spec 15977 1857 15979
= 13132 15978
= 308 1
imp 15982 15936
spec 115 13132 1649
spec 15983 15978 15984
= 1 15956
= 15956 1
spec 13992 51 13993
= 15956 6919
refl 15978
law 15990
subst 15989 153 11843 12585 15991
subst 15987 13356 13152 15988 15992
subst 15986 15978 13152 15993 15991
s 11843
+ 7711 51
= 1 15996
= 15996 1
+ 7711 0
s 15999
= 16000 198
add0 11843
law 16002
refl 13361
law 16004
subst 16001 13360 11843 16003 16005
addS 11843 0
law 16007
subst 15998 13361 15995 16006 16008
refl 13356
law 16010
subst 15997 13356 15995 16009 16011
= 308 198
refl 13132
law 16014
subst 16013 153 11843 12585 16015
subst 15982 15995 13356 16012 16016
subst 15982 13356 13152 15988 16017
subst 15982 13152 15978 15994 16018
mp 15981 15985 16019
mp 15965 15980 16020
+ 151 17
+ 16022 1
= 16023 13803
imp 16024 89
all 16025
imp 16026 89
= 15957 16022
imp 16028 89
all 16029
imp 16030 89
+ 3068 117
= 15971 16032
imp 16033 89
all 16034
imp 16035 89
+ 16032 1
= 16037 5
imp 16038 89
all 16039
imp 16040 89
imp 16041 15975
imp 16036 16042
+ 15939 51
+ 16044 1
= 16045 17
imp 16046 89
all 16047
imp 16048 89
= 16045 5
imp 16050 89
all 16051
imp 16052 89
imp 113 16053
imp 16049 16054
all 16055
+ 153 5
spec 130 15978 1649
spec 16056 16057 16058
spec 16043 1857 16059
= 152 151
imp 16061 89
all 16062
imp 16063 89
= 3069 3068
imp 16065 89
all 16066
imp 16067 89
+ 3068 5
= 15971 16069
imp 16070 89
all 16071
imp 16072 89
imp 336 16073
imp 16068 16074
+ 15939 1
= 16076 15939
imp 16077 89
all 16078
imp 16079 89
+ 15939 17
+ 16081 1
+ 15939 5
= 16082 16083
imp 16084 89
all 16085
imp 16086 89
imp 113 16087
imp 16080 16088
all 16089
* 603 260
+ 16091 1
= 16092 117
imp 16093 89
all 16094
imp 16095 89
+ 16091 17
+ 16097 1
= 16098 140
imp 16099 89
all 16100
imp 16101 89
imp 113 16102
imp 16096 16103
all 16104
all 16105
spec 149 153 1649
spec 16106 153 16107
spec 16090 51 16108
spec 16075 5 16109
spec 97 153 1649
mp 16064 16110 16111
mp 307 16112 1649
mp 16031 16060 16113
= 16057 1857
= 16022 1
imp 16116 16041
spec 115 16057 1649
spec 16117 1857 16118
= 1 13803
subst 16120 1857 14119 14269 14267
+ 11843 5
spec 13992 5 13993
= 16022 42
refl 16057
law 16125
subst 16124 153 11843 12585 16126
subst 16116 16122 14119 16123 16127
subst 16116 14119 1857 16121 16128
mp 16115 16119 16129
mp 16027 16114 16130
mp 15961 16021 16131
mp 15921 15955 16132
= 1976 132
imp 16134 89
all 16135
imp 16136 89
= 15928 1478
imp 16138 89
all 16139
imp 16140 89
imp 126 16141
imp 16137 16142
= 3409 260
imp 16144 89
all 16145
imp 16146 89
= 10457 2538
imp 16148 89
all 16149
imp 16150 89
imp 113 16151
imp 16147 16152
all 16153
= 1703 117
imp 16155 89
all 16156
imp 16157 89
= 10529 153
imp 16159 89
all 16160
imp 16161 89
imp 113 16162
imp 16158 16163
all 16164
all 16165
spec 162 387 1649
spec 16166 17 16167
spec 16154 5 16168
spec 16143 1 16169
mp 302 16170 1649
mp 113 16171 1649
mp 15917 16133 16172
intro 16173
intro 16174
intro 16175
gen 16176
gen 16177
gen 16178
gen 16179
mp 320 15912 16180
intro 16181
= 51 233
imp 16183 89
all 16184
imp 16185 89
imp 16186 89
imp 231 16187
imp 16188 89
= 51 252
imp 16190 89
all 16191
imp 16192 89
imp 16193 89
imp 250 16194
imp 16195 89
s 4436
+ 16197 1
= 16198 266
imp 16199 89
all 16200
imp 16201 89
+ 271 4436
= 51 16203
imp 16204 89
all 16205
imp 16206 89
imp 16207 89
imp 16202 16208
imp 16209 89
imp 16196 16210
imp 244 16211
all 16212
all 16213
imp 16189 89
imp 16214 16215
imp 16216 89
imp 16217 89
imp 16189 16218
imp 16219 89
imp 16220 89
all 16221
imp 16222 89
spec 293 51 1649
s 13309
= 225 16225
imp 16226 89
all 16227
imp 16228 89
* 1 16225
+ 16230 51
= 51 16231
imp 16232 89
all 16233
imp 16234 89
imp 16235 89
imp 16229 16236
imp 16237 89
* 173 51
s 16239
= 7 16240
imp 16241 89
all 16242
imp 16243 89
* 1 16240
+ 16245 5
= 51 16246
imp 16247 89
all 16248
imp 16249 89
imp 16250 89
imp 16244 16251
imp 16252 89
+ 15995 1
* 264 51
s 16255
= 16254 16256
imp 16257 89
all 16258
imp 16259 89
* 1 16256
+ 16261 11843
= 51 16262
imp 16263 89
all 16264
imp 16265 89
imp 16266 89
imp 16260 16267
imp 16268 89
imp 16253 16269
imp 244 16270
all 16271
all 16272
imp 16238 89
imp 16273 16274
imp 16275 89
imp 16276 89
imp 16238 16277
imp 16278 89
spec 16221 51 1649
+ 224 0
= 16281 16225
spec 16227 0 1649
= 16281 1
= 1 16225
= 16225 1
= 16225 198
refl 16225
law 16288
subst 16287 13309 51 13324 16289
subst 16286 224 4710 4753 16290
subst 16285 16225 4710 16291 16289
+ 4710 0
add0 4710
law 16294
= 16281 2711
refl 16281
law 16297
subst 16296 224 4710 4753 16298
subst 16284 16293 4710 16295 16299
subst 16284 4710 16225 16292 16300
mp 16282 16283 16301
intro 16302
mp 16229 1649 16303
* 0 16225
+ 16305 51
= 51 16306
spec 16233 0 1649
= 1 16306
= 16306 1
+ 0 51
spec 3 51 1649
= 16306 6919
= 16305 1
* 0 4710
spec 49 4710 1649
= 16305 48
refl 16305
law 16318
subst 16317 16225 4710 16291 16319
subst 16314 16315 0 16316 16320
refl 16306
law 16322
subst 16313 16305 0 16321 16323
subst 16310 16311 51 16312 16324
subst 16309 16306 51 16325 16323
mp 16307 16308 16326
intro 16327
mp 16235 16304 16328
intro 16329
mp 16238 1649 16330
mp 16273 1649 9280
mp 16238 16332 16330
intro 16333
mp 16276 16331 16334
intro 16335
mp 16279 16280 16336
intro 16337
mp 16223 16224 16338
intro 16339
gen 16340
mp 296 16182 16341
intro 16342
+ 4404 1
= 16344 5060
imp 16345 89
all 16346
imp 16347 89
= 11931 18
imp 16349 89
all 16350
imp 16351 89
imp 16352 4104
all 16353
spec 171 5 1649
spec 16354 1 16355
spec 169 51 16356
= 174 5060
imp 16358 89
all 16359
imp 16360 89
= 16344 173
imp 16362 89
all 16363
imp 16364 89
+ 4409 1
= 16366 387
imp 16367 89
all 16368
imp 16369 89
= 16366 5
imp 16371 89
all 16372
imp 16373 89
imp 3489 16374
imp 16370 16375
+ 11394 1
= 16377 17
imp 16378 89
all 16379
imp 16380 89
= 16377 5
imp 16382 89
all 16383
imp 16384 89
imp 113 16385
imp 16381 16386
all 16387
spec 130 5060 1649
spec 16388 6 16389
spec 16376 6919 16390
= 5060 6
imp 5065 16374
spec 115 5060 1649
spec 16393 6 16394
subst 15480 6 5055 5080 15482
subst 5065 5055 6 16396 5063
mp 16392 16395 16397
mp 16365 16391 16398
= 7 5060
imp 16400 89
all 16401
imp 16402 89
imp 191 3489
imp 3335 16404
spec 5851 198 5852
spec 16405 6919 16406
mp 178 16407 1649
= 198 6919
spec 6914 6919 6915
subst 6922 6919 303 6921 6935
subst 6913 303 6919 16411 6944
mp 16409 16410 16412
mp 16403 16408 16413
mp 16361 16399 16414
mp 16348 16357 16415
intro 16416
gen 16417
gen 16418
mp 223 16343 16419
intro 16420
spec 5851 1 5852
spec 6748 5 16422
spec 8183 1 8184
mp 113 16424 1649
mp 192 16425 1649
mp 191 16423 16426
mp 209 16427 1649
mp 9261 9262 16428
intro 16429
dne 16430
intro 16431
intro 16432
gen 16433
gen 16434
mp 220 16421 16435
intro 16436
mp 197 15225 1649
spec 300 1 1649
+ 297 5
= 16440 1
= 1 138
refl 140
law 16443
subst 16442 140 17 1649 16444
subst 1304 17 140 16445 4081
= 16440 133
+ 51 4405
+ 117 198
+ 132 6
= 1 16450
= 16450 1
+ 117 303
+ 132 5055
= 16454 1
+ 51 118
+ 51 8855
= 16457 303
spec 4371 1 4372
refl 16456
law 16460
subst 16458 118 4405 16459 16461
+ 132 303
+ 51 133
= 16463 16464
spec 11628 51 11629
spec 16465 1 16466
subst 16455 16456 16448 16462 16467
= 16450 133
refl 16449
law 16470
subst 16469 198 303 6944 16471
subst 16452 16453 16448 16468 16472
subst 16451 16449 16448 16473 16471
+ 4367 1
+ 11365 5
= 16476 1
+ 11365 1
= 16478 16464
spec 13187 117 13188
spec 16479 1 16480
subst 16477 16456 16448 16462 16481
= 16440 13
refl 744
law 16484
subst 16483 387 4367 12226 16485
subst 16441 16475 16448 16482 16486
subst 16441 16448 16449 16474 16487
subst 16447 198 5 6284 16488
subst 16441 140 17 16446 16489
mp 6743 16439 16490
intro 16491
mp 302 1649 16492
intro 16493
gen 16494
mp 201 16438 16495
intro 16496
dne 16497
mp 6746 1649 16498
intro 16499
= 117 118
= 1 4414
refl 4412
law 16503
subst 16502 4412 17 4418 16504
subst 16501 0 1 6220 16505
subst 3100 25 5 1649 16506
mp 37 1649 16507
intro 16508
dne 16509
mp 6746 1649 16510
intro 16511
mp 197 16500 16512
intro 16513
dne 16514
mp 6746 1649 16515
intro 16516
gen 16517
mp 112 1649 16518
intro 16519
dne 16520
intro 16521
intro 16522
gen 16523
gen 16524
mp 216 16437 16525
intro 16526
imp 191 89
= 8 173
imp 16529 89
all 16530
imp 16531 89
imp 16528 16532
all 16533
imp 211 16534
all 16535
imp 102 89
imp 16537 15552
all 16538
ind 211
mp 102 1649 4286
intro 16541
dne 16542
intro 16543
gen 16544
mp 16539 16540 16545
= 25 387
imp 16547 89
all 16548
imp 16549 89
spec 180 1 1649
spec 179 17 16551
imp 1743 452
spec 16553 1 1649
imp 714 3306
spec 180 17 1649
spec 16555 1 16556
mp 126 16557 1649
subst 3281 198 5 6284 16558
mp 6746 1649 16559
intro 16560
mp 376 16554 16561
mp 368 16552 16562
subst 15605 198 5 6284 16563
mp 16550 1649 16564
intro 16565
gen 16566
mp 201 16438 16567
intro 16568
dne 16569
mp 16532 1649 16570
intro 16571
spec 102 6 1649
subst 15535 0 1 6220 16573
mp 16532 1649 16574
intro 16575
mp 197 16572 16576
intro 16577
dne 16578
intro 16579
gen 16580
intro 16581
gen 16582
mp 16536 16546 16583
mp 212 16527 16584
intro 16585
= 198 0
imp 16587 89
= 6 198
imp 16589 89
all 16590
imp 16591 89
imp 16588 16592
imp 203 16593
all 16594
imp 6199 89
= 0 198
imp 16597 89
all 16598
imp 16599 89
imp 16596 16600
ind 203
mp 6199 1649 2343
intro 16603
dne 16604
intro 16605
mp 16601 16602 16606
= 198 198
spec 16590 1 1649
refl 198
law 16610
mp 16608 16609 16611
intro 16612
intro 16613
intro 16614
gen 16615
mp 16595 16607 16616
mp 204 16586 16617
intro 16618
mp 191 16423 1649
spec 114 5 4289
subst 1012 5 1 1649 2724
mp 2324 16621 16622
mp 209 16620 16623
mp 9261 9262 16624
intro 16625
intro 16626
gen 16627
gen 16628
mp 195 16619 16629
intro 16630
nz 1
law 16632
+ 5 198
= 16634 5066
+ 1 6
= 16636 2711
= 6 0
imp 16637 16638
+ 1 173
= 16640 13
= 173 5
imp 16641 16642
all 16643
spec 46 198 1649
spec 16644 0 16645
spec 16639 5 16646
+ 17 6
= 16648 1
= 1 4412
refl 5066
law 16651
subst 16650 5066 5 5070 16652
subst 13725 5 5066 16653 1649
+ 17 5055
= 16655 1
+ 17 303
= 16657 13734
spec 11472 51 11473
spec 16658 1 16659
subst 16656 12685 13722 13732 16660
= 16648 25
refl 16634
law 16663
subst 16662 198 303 6944 16664
subst 16649 12684 13722 16661 16665
subst 16649 13722 7 13744 16666
subst 16649 7 5066 16654 16667
mp 16635 16647 16668
mp 16587 16633 16669
mp 89 1649 16670
intro 16671
gen 16672
mp 184 1649 16673
intro 16674
dne 16675
intro 16676
gen 16677
mp 187 16631 16678
intro 16679
spec 3333 1 1649
+ 387 5
= 16682 198
= 1 140
refl 25
law 16685
subst 16684 25 5 1649 16686
subst 1012 5 25 16687 2724
= 16682 1
+ 51 42
s 25
s 140
= 1 16692
= 16692 1
+ 42 51
+ 5 117
+ 16696 51
= 16697 1
+ 1 4365
spec 12686 17 12688
+ 1 4404
+ 5 4409
= 16702 8
refl 16701
law 16704
subst 16703 4404 4365 4408 16705
+ 16696 1
= 16707 11470
spec 22 17 11174
spec 16708 51 16709
subst 16698 16701 16699 16706 16710
subst 16698 16699 16690 16700 16711
s 42
= 1 16697
+ 42 0
s 16715
+ 16696 0
s 16717
= 16718 198
add0 42
law 16720
refl 16716
law 16722
subst 16719 16715 42 16721 16723
addS 42 0
law 16725
subst 16698 16716 16713 16724 16726
refl 16695
law 16728
subst 16714 16695 16713 16727 16729
= 16692 198
spec 4406 1 4407
refl 16691
law 16733
subst 16731 25 42 16732 16734
subst 16694 16713 16695 16730 16735
subst 16694 16695 16690 16712 16736
subst 16693 16691 16690 16737 16734
+ 4367 5
= 16739 1
+ 51 140
= 16741 303
refl 13734
law 16743
subst 16742 25 42 16732 16744
= 16475 16456
spec 13187 17 13188
spec 16746 1 16747
subst 16740 13734 16690 16745 16748
= 16682 13
refl 174
law 16751
subst 16750 173 4365 4428 16752
subst 16689 13733 16690 16749 16753
subst 16689 16690 16691 16738 16754
subst 16683 25 5 16688 16755
mp 175 16681 16756
intro 16757
mp 3335 1649 16758
intro 16759
gen 16760
mp 112 1649 16761
intro 16762
dne 16763
intro 16764
gen 16765
gen 16766
mp 181 16680 16767
intro 16768
spec 135 1 1649
+ 118 5
= 16771 18
= 11931 118
= 8855 117
imp 16773 16774
= 8732 8
= 8731 5
imp 16776 16777
all 16778
spec 40 118 1649
spec 16779 17 16780
spec 16775 5 16781
+ 8855 17
= 16783 1
+ 1 16696
+ 138 5
= 1 16786
= 16786 1
+ 17 132
+ 16789 5
= 16790 1
+ 5 4405
spec 32 117 11488
+ 17 8855
= 16794 25
refl 11470
law 16796
subst 16795 118 4405 16459 16797
+ 16789 1
+ 17 133
= 16799 16800
spec 11131 117 11132
spec 16801 1 16802
subst 16791 11470 16792 16798 16803
subst 16791 16792 16785 16793 16804
= 16786 13
spec 4371 5 4372
refl 164
law 16808
subst 16806 140 16696 16807 16809
subst 16788 16707 16785 16805 16810
subst 16787 164 16785 16811 16809
+ 4405 5
+ 5 132
+ 16814 17
= 16815 1
+ 1 140
+ 5 138
= 16818 8
refl 16817
law 16820
subst 16819 140 16696 16807 16821
+ 16814 1
= 16823 11637
spec 22 117 11174
spec 16824 5 16825
subst 16816 16817 16785 16822 16826
= 16783 42
refl 16771
law 16829
subst 16828 118 4405 16459 16830
subst 16784 16813 16785 16827 16831
subst 16784 16785 164 16812 16832
subst 16784 164 18 1649 16833
mp 16772 16782 16834
mp 119 16770 16835
intro 16836
mp 137 1649 16837
intro 16838
gen 16839
mp 167 1649 16840
intro 16841
dne 16842
intro 16843
gen 16844
gen 16845
gen 16846
mp 172 16769 16847
intro 16848
= 3069 151
imp 16850 89
all 16851
imp 16852 89
= 16076 3068
imp 16854 89
all 16855
imp 16856 89
+ 11843 981
+ 3068 16858
= 16859 151
spec 16855 16858 1649
+ 7711 64
+ 15939 16862
= 16863 1172
= 1 11019
refl 559
law 16866
subst 16865 559 132 1649 16867
subst 1732 132 559 16868 3457
* 11019 5
+ 7711 16870
+ 15939 16871
* 11019 1
= 16872 16873
= 1 8855
refl 118
law 16876
subst 16875 118 17 1649 16877
subst 1304 17 118 16878 4081
= 16872 1
+ 11843 876
+ 2961 16881
+ 64 16882
* 559 118
* 11019 8855
= 1 16885
= 16885 1
+ 5 260
* 16888 4405
+ 17 596
* 16890 16814
= 16891 1
+ 64 11843
+ 2961 876
+ 16893 16894
+ 3706 7711
+ 1184 7619
+ 16896 16897
= 16898 1
+ 11843 16894
+ 64 16900
+ 7711 16897
+ 3706 16902
= 16903 11882
+ 7711 11101
+ 1184 13172
= 16905 16906
spec 14149 2961 14150
spec 16907 876 16908
refl 16901
law 16910
subst 16904 16900 16882 16909 16911
+ 16896 1
+ 3706 13172
= 16913 16914
spec 11998 11843 11999
spec 16915 16894 16916
subst 16899 16901 16883 16912 16917
* 5 4405
* 260 4405
+ 16919 16920
* 17 16814
* 596 16814
+ 16922 16923
= 16924 1
+ 16893 16920
+ 16896 16923
= 16927 16913
= 16923 1
+ 1389 3068
+ 3093 15939
= 16931 1
+ 2961 3068
+ 1184 15939
= 16934 11101
spec 11701 117 11702
refl 16933
law 16937
subst 16935 3068 876 16936 16938
+ 1 15939
= 16931 16940
refl 16930
law 16942
subst 16941 1389 2961 11703 16943
subst 16932 16933 16894 16939 16944
* 596 8
+ 3093 1950
= 16946 16947
* 603 8
+ 3121 2088
= 16949 16950
all 16951
spec 74 260 1649
spec 16952 1 16953
spec 16948 117 16954
subst 16929 16930 16894 16945 16955
refl 16926
law 16957
subst 16928 16920 16894 16956 16958
+ 1 16923
= 16924 16960
= 16922 1
+ 59 11843
+ 69 7711
= 16964 13991
refl 16963
law 16966
subst 16965 59 64 13232 16967
spec 11240 1 11241
spec 72 117 16969
subst 16962 16963 16893 16968 16970
refl 16921
law 16972
subst 16961 16919 16893 16971 16973
subst 16925 16926 16895 16959 16974
* 16890 1
+ 70 1950
= 16976 16977
* 140 1
+ 345 59
= 16979 16980
all 16981
spec 80 5 1649
spec 16982 260 16983
spec 16978 4405 16984
subst 16892 16921 16895 16975 16985
subst 16892 16895 16883 16918 16986
* 16888 118
* 16890 8855
= 16989 16976
refl 16988
law 16991
subst 16990 118 4405 16459 16992
* 1 8855
= 16885 16994
spec 11327 5 11328
refl 16884
law 16997
subst 16995 559 16888 16996 16998
subst 16887 16988 16889 16993 16999
subst 16887 16889 16883 16987 17000
subst 16886 16884 16883 17001 16998
+ 2961 11843
+ 64 17003
+ 876 17004
+ 1184 7711
+ 3706 17006
+ 7619 17007
= 17008 1
+ 876 17003
+ 64 17010
+ 7619 17006
+ 3706 17012
= 17013 11882
= 17012 1
+ 876 11843
+ 2961 17016
+ 7619 7711
+ 1184 17018
= 17019 11101
+ 7619 1
+ 1 7619
= 17021 17022
spec 15 876 1649
spec 17023 11843 17024
refl 17017
law 17026
subst 17020 17016 16881 17025 17027
+ 7619 11101
+ 1184 17021
= 17029 17030
+ 7646 8
+ 7646 1
+ 5 17033
= 17032 17034
all 17035
spec 34 876 1649
spec 17036 2961 17037
spec 17031 11843 17038
subst 17015 17017 16882 17028 17039
refl 17011
law 17041
subst 17014 17010 16882 17040 17042
+ 7619 11882
+ 3706 17021
= 17044 17045
spec 17036 64 17037
spec 17046 17003 17047
subst 17009 17011 16883 17043 17048
* 559 1
+ 11843 17050
+ 876 17051
+ 7619 16871
= 17053 17021
= 16871 1
+ 64 2961
+ 11843 17056
+ 3706 1184
+ 7711 17058
= 17059 1
+ 11843 2961
+ 64 17061
+ 7711 1184
+ 3706 17063
= 17064 11882
spec 13992 2961 13993
refl 17062
law 17067
subst 17065 17061 17003 17066 17068
+ 7711 11882
= 17070 16914
spec 14149 64 14150
spec 17071 2961 17072
subst 17060 17062 17004 17069 17073
= 16871 13172
= 16870 1
* 16888 1
* 16890 5
= 17078 1
+ 59 1389
+ 69 3093
= 17081 1
+ 64 1389
+ 3706 3093
= 17084 11882
refl 17083
law 17086
subst 17085 1389 2961 11703 17087
= 17081 11707
refl 17080
law 17090
subst 17089 59 64 13232 17091
subst 17082 17083 17056 17088 17092
spec 16978 1 16984
subst 17079 17080 17056 17093 17094
= 16870 64
refl 17050
law 17097
subst 17096 559 16888 16996 17098
subst 17076 17077 17056 17095 17099
refl 17051
law 17101
subst 17075 17050 17056 17100 17102
subst 17055 17057 17004 17074 17103
refl 17052
law 17105
subst 17054 17051 17004 17104 17106
+ 1 16871
= 16872 17108
+ 3068 17051
refl 17110
law 17111
subst 17109 3068 876 16936 17112
subst 16880 17052 17005 17107 17113
subst 16880 17005 16883 17049 17114
subst 16880 16883 16884 17002 17115
subst 16874 118 17 16879 17116
subst 16864 559 132 16869 17117
mp 16860 16861 17118
intro 17119
mp 16857 1649 17120
intro 17121
gen 17122
mp 121 1649 17123
intro 17124
dne 17125
mp 16853 1649 17126
intro 17127
gen 17128
mp 136 1649 17129
intro 17130
dne 17131
intro 17132
intro 17133
gen 17134
gen 17135
gen 17136
gen 17137
mp 163 16849 17138
intro 17139
+ 260 117
+ 17141 1
= 17142 138
imp 17143 89
all 17144
imp 17145 89
+ 596 132
+ 17147 1
= 17148 17141
imp 17149 89
all 17150
imp 17151 89
+ 17141 8
= 17153 138
spec 17150 8 1649
+ 17147 18
= 17156 4405
+ 11019 1
= 17156 17158
= 17156 1
+ 117 260
+ 5 17161
+ 1 17162
+ 559 118
+ 11019 8855
= 1 17165
= 17165 1
+ 16888 4405
+ 16890 16814
= 17169 1
+ 1 17161
+ 5 17171
spec 32 17161 11488
+ 260 4405
+ 5 17174
+ 596 16814
+ 17 17176
= 17177 25
= 17176 1
+ 1 17141
+ 5 17147
= 17181 8
spec 11327 117 11328
refl 17180
law 17184
subst 17182 17141 17161 17183 17185
+ 596 8
+ 5 1778
= 17187 17188
+ 603 8
+ 5 2016
= 17190 17191
all 17192
spec 34 260 1649
spec 17193 1 17194
spec 17189 117 17195
subst 17179 17180 17171 17186 17196
refl 17175
law 17198
subst 17178 17174 17171 17197 17199
+ 16890 1
+ 17 1778
= 17201 17202
spec 11131 260 11132
spec 17203 4405 17204
subst 17170 17175 17172 17200 17205
subst 17170 17172 17163 17173 17206
+ 16888 118
+ 16890 8855
= 17209 17201
refl 17208
law 17211
subst 17210 118 4405 16459 17212
+ 1 8855
= 17165 17214
refl 17164
law 17216
subst 17215 559 16888 16996 17217
subst 17167 17208 17168 17213 17218
subst 17167 17168 17163 17207 17219
subst 17166 17164 17163 17220 17217
+ 17161 13
+ 132 596
+ 17223 11183
= 17224 1
+ 1 16888
+ 117 17226
+ 5 16890
+ 132 17228
= 17229 1
+ 117 16888
+ 1 17231
+ 132 16890
+ 5 17233
= 17234 8
+ 132 25
= 17236 16800
spec 11628 5 11629
spec 17237 260 17238
refl 17232
law 17240
subst 17235 17231 17162 17239 17241
spec 11638 16888 11639
subst 17230 17232 17163 17242 17243
+ 260 13
+ 117 17245
+ 596 11183
+ 132 17247
= 17248 133
= 17247 1
+ 1 559
+ 5 11019
= 17252 8
refl 17251
law 17254
subst 17253 559 16888 16996 17255
spec 17189 5 17195
subst 17250 17251 17226 17256 17257
refl 17246
law 17259
subst 17249 17245 17226 17258 17260
+ 17223 1
+ 132 1778
= 17262 17263
+ 559 1
= 17265 11625
all 17266
spec 23 117 1649
spec 17267 260 17268
spec 17264 13 17269
subst 17225 17246 17227 17261 17270
subst 17225 17227 17163 17244 17271
+ 17161 8
+ 17223 18
= 17274 17262
refl 17273
law 17276
subst 17275 8 13 11430 17277
+ 1 18
= 17156 17279
refl 17153
law 17281
subst 17280 17141 17161 17183 17282
subst 17160 17273 17222 17278 17283
subst 17160 17222 17163 17272 17284
subst 17160 17163 17164 17221 17285
subst 17159 118 17 16879 17286
subst 17157 559 132 16869 17287
mp 17154 17155 17288
intro 17289
mp 17152 1649 17290
intro 17291
gen 17292
mp 121 1649 17293
intro 17294
dne 17295
mp 17146 1649 17296
intro 17297
gen 17298
mp 136 1649 17299
intro 17300
dne 17301
intro 17302
intro 17303
gen 17304
gen 17305
gen 17306
gen 17307
mp 150 17140 17308
intro 17309
= 11636 17
spec 3320 8 1649
+ 260 18
= 17313 1
= 17313 13
= 1 8731
subst 17316 8855 117 1649 8862
subst 1526 117 8855 17317 7410
+ 1 16814
+ 8731 5
= 1 17320
= 17320 1
+ 9026 5
= 17323 1
+ 5 3443
spec 32 132 11488
+ 17 559
= 17327 25
spec 11395 1 11396
refl 11637
law 17330
subst 17328 133 3443 17329 17331
+ 9026 1
+ 17 1319
= 17333 17334
spec 11131 132 11132
spec 17335 1 17336
subst 17324 11637 17325 17332 17337
subst 17324 17325 17319 17326 17338
= 17320 13
spec 11395 5 11396
refl 11931
law 17342
subst 17340 8855 16814 17341 17343
subst 17322 16823 17319 17339 17344
subst 17321 11931 17319 17345 17343
+ 132 13
+ 260 11183
= 17348 1
+ 5 8731
= 17350 8
refl 17214
law 17352
subst 17351 8855 16814 17341 17353
all 17189
spec 34 132 1649
spec 17355 1 17356
spec 11627 5 17357
subst 17349 17214 17319 17354 17358
= 17313 1319
refl 11636
law 17361
subst 17360 8 13 11430 17362
subst 17314 17347 17319 17359 17363
subst 17314 17319 11931 17346 17364
subst 17315 8855 117 17318 17365
subst 17314 118 17 16879 17366
mp 17311 17312 17367
intro 17368
mp 3322 1649 17369
intro 17370
gen 17371
mp 121 1649 17372
intro 17373
dne 17374
mp 4104 1649 17375
intro 17376
gen 17377
mp 121 1649 17378
intro 17379
dne 17380
intro 17381
intro 17382
gen 17383
gen 17384
gen 17385
mp 131 17310 17386
intro 17387
= 5066 1
spec 111 0 1649
= 4412 1
subst 17391 5 1 1649 5070
mp 17389 17390 17392
intro 17393
intro 17394
gen 17395
gen 17396
mp 116 17388 17397
intro 17398
= 6919 198
spec 105 51 1649
= 1 6
subst 17402 198 303 6944 16611
subst 6923 303 198 17403 6921
mp 17400 17401 17404
intro 17405
gen 17406
mp 108 17399 17407
intro 17408
spec 100 1 1649
spec 3 1 1649
mp 3 17410 17411
intro 17412
gen 17413
mp 103 17409 17414
intro 17415
= 2711 1
spec 95 0 1649
mp 17417 17418 6927
intro 17419
gen 17420
mp 98 17416 17421
intro 17422
spec 90 1 1649
mp 56 17424 5117
intro 17425
gen 17426
mp 93 17423 17427
intro 17428
* 69 198
* 5 198
* 17 17431
= 17430 17432
imp 84 17433
all 17434
* 59 0
* 1 0
* 5 17437
= 17436 17438
ind 84
* 69 0
= 17441 1
= 4225 70
= 1 4263
mul0 1
law 17445
refl 17437
law 17447
subst 17444 17437 0 17446 17448
refl 4263
law 17450
subst 17443 0 17437 17449 17451
= 1 4225
subst 17453 4263 0 4273 17451
subst 1799 4263 17438 17452 17454
mul0 59
law 17456
subst 17442 0 17438 17455 17457
mp 17439 17440 17458
* 437 6
= 17460 1
+ 82 69
* 437 5
+ 17463 437
= 17464 1
+ 83 69
+ 14390 437
= 17467 1
+ 59 5
* 17 17469
+ 69 17
* 117 17471
= 17472 345
* 17 6
= 1 17474
mulS 5 1
law 17476
refl 17431
law 17478
subst 17475 17431 17469 17477 17479
refl 17470
law 17481
subst 17473 17469 17431 17480 17482
= 1 17472
* 117 1103
+ 14390 345
= 17485 17486
spec 12062 59 12063
spec 17487 5 17488
subst 17484 17470 17466 17489 17482
subst 17468 17470 17432 17483 17490
= 17464 13531
refl 17462
law 17493
subst 17492 82 83 1649 17494
subst 17465 17466 17432 17491 17495
mulS 69 1
law 17497
subst 17461 17462 17432 17496 17498
intro 17499
gen 17500
mp 17435 17459 17501
gen 17502
gen 17503
mp 87 17429 17504
intro 17505
+ 117 17
* 17507 5
= 17508 1
* 1 18
* 5 17507
= 17511 1
+ 1377 64
+ 11843 3706
= 17514 1
+ 70 64
+ 153 3706
= 17517 1498
spec 66 1 1649
spec 65 5 17519
refl 17516
law 17521
subst 17518 64 59 17520 17522
+ 1 3706
= 17514 17524
spec 65 17 17519
refl 17513
law 17527
subst 17525 1377 70 17526 17528
subst 17515 17516 77 17523 17529
* 5 118
+ 11843 59
= 17531 17532
spec 73 17 4733
spec 17533 5 17534
subst 17512 17513 77 17530 17535
* 17507 1
* 1 17507
= 17537 17538
spec 66 18 1649
spec 17539 1 17540
subst 17509 17510 77 17536 17541
gen 17542
gen 17543
gen 17544
mp 81 17506 17545
intro 17546
* 17 16634
* 17 198
+ 69 17549
= 17548 17550
imp 72 17551
all 17552
* 5 2711
+ 59 4263
= 17554 17555
ind 72
* 17 5066
= 17558 1
= 69 1
+ 59 0
+ 69 0
= 17562 1103
refl 17561
law 17564
subst 17563 0 4263 17454 17565
= 1 17562
add0 59
law 17568
subst 17567 17561 59 17569 17565
subst 17560 17561 17555 17566 17570
= 17558 70
refl 17554
law 17573
subst 17572 2711 1 6927 17574
subst 17559 59 17555 17571 17575
mp 17556 17557 17576
* 117 16648
= 17578 1
* 17 9
s 18
* 117 17581
= 17582 1
+ 68 17
* 117 18
+ 17585 117
= 17586 1
+ 71 17
+ 437 153
+ 17589 117
= 17590 1
+ 70 17
+ 69 17592
+ 153 117
+ 437 17594
= 17595 1121
* 117 6
= 1 17597
mulS 17 1
law 17599
refl 17549
law 17601
subst 17598 17549 17592 17600 17602
refl 17593
law 17604
subst 17596 17592 17549 17603 17605
+ 17589 1
+ 437 1498
= 17607 17608
+ 3053 1
+ 1468 8
= 17610 17611
all 17612
spec 23 69 1649
spec 17613 70 17614
spec 17609 17 17615
subst 17591 17593 17550 17606 17616
= 17586 4405
refl 17584
law 17619
subst 17618 68 71 1649 17620
subst 17587 17588 17550 17617 17621
mulS 17 8
law 17623
subst 17583 17584 17550 17622 17624
= 17578 345
addS 5 1
law 17627
refl 17548
law 17629
subst 17626 16634 9 17628 17630
subst 17579 17580 17550 17625 17631
intro 17632
gen 17633
mp 17553 17577 17634
gen 17635
gen 17636
mp 75 17547 17637
intro 17638
= 17431 15243
imp 65 17640
all 17641
= 17437 48
ind 65
= 4263 1
* 0 5
= 1 17646
spec 49 1 1649
refl 48
law 17649
subst 17647 48 0 17648 17650
subst 17645 0 48 17651 17446
mp 17643 17644 17652
= 17474 1
= 17471 1
+ 64 5
* 6 17
= 1 17657
spec 62 1 1649
spec 61 5 17659
refl 15243
law 17661
subst 17658 15243 17656 17660 17662
= 17471 42
refl 17469
law 17665
subst 17664 59 64 1649 17666
subst 17655 17656 15243 17663 17667
subst 17654 17469 15243 17668 17477
intro 17669
gen 17670
mp 17642 17653 17671
gen 17672
mp 67 17639 17673
intro 17674
* 6 198
+ 17431 198
= 17676 17677
imp 61 17678
all 17679
+ 17437 0
= 15361 17681
ind 61
= 15365 1
+ 4263 0
= 1 17685
add0 17437
law 17687
refl 17681
law 17689
subst 17686 17681 17437 17688 17690
subst 1799 17437 17681 17691 17449
subst 17684 0 17681 17692 15369
mp 17682 17683 17693
* 173 6
= 17695 1
+ 3348 173
= 17697 1
+ 60 6
+ 69 5
+ 17700 173
= 17701 1
+ 60 5
s 17703
+ 17700 17
s 17705
= 17706 1
+ 17469 1
s 17708
+ 17471 5
s 17710
= 17711 1
+ 17469 198
+ 17471 6
= 17714 16636
refl 17713
law 17716
subst 17715 17469 17431 17480 17717
= 1 17714
addS 17469 1
law 17720
subst 17719 17713 17709 17721 17717
subst 17712 17713 17677 17718 17722
= 17706 198
+ 17700 1
+ 1103 5
= 17725 17726
+ 529 1
+ 1121 5
= 17728 17729
all 17730
spec 29 59 1649
spec 17731 1 17732
spec 17727 5 17733
refl 17704
law 17735
subst 17724 17703 17708 17734 17736
subst 17707 17709 17677 17723 17737
addS 60 5
law 17739
subst 17702 17704 17677 17738 17740
= 17697 16640
subst 17742 58 60 1649 15489
subst 17698 17699 17677 17741 17743
mulS 6 1
law 17745
subst 17696 15487 17677 17744 17746
intro 17747
gen 17748
mp 17680 17694 17749
gen 17750
mp 63 17675 17751
intro 17752
* 51 198
= 17754 198
imp 56 17755
all 17756
* 51 0
= 17758 0
ind 56
mul0 51
law 17761
mp 17759 17760 17762
* 51 6
= 17764 1
+ 55 51
+ 226 51
= 17767 1
+ 55 0
s 17769
+ 226 0
s 17771
= 17772 1
subst 6937 55 1 1649 6939
= 17772 198
add0 55
law 17776
refl 17770
law 17778
subst 17775 17769 55 17777 17779
subst 17773 6909 198 17774 17780
addS 55 0
law 17782
subst 17768 17770 198 17781 17783
mulS 51 1
law 17785
subst 17765 17766 198 17784 17786
intro 17787
gen 17788
mp 17757 17763 17789
mp 57 17753 17790
intro 17791
= 2330 1
+ 17437 1
+ 4263 5
= 17795 1
= 17795 13
refl 17794
law 17798
subst 17797 17437 0 17446 17799
subst 17796 2 1 17411 17800
mulS 1 0
law 17802
subst 17793 17794 1 17801 17803
gen 17804
mp 54 17792 17805
intro 17806
* 0 198
= 17808 0
imp 49 17809
all 17810
* 0 0
= 17812 0
ind 49
mul0 0
law 17815
mp 17813 17814 17816
= 5046 1
+ 48 0
+ 17646 0
= 17820 1
add0 48
law 17822
subst 17821 48 0 1649 17823
mulS 0 1
law 17825
subst 17818 17819 0 17824 17826
intro 17827
gen 17828
mp 17811 17817 17829
mp 50 17807 17830
intro 17831
= 118 25
imp 17833 3051
= 133 8
= 132 5
imp 17835 17836
all 17837
spec 40 17 1649
spec 17838 5 17839
spec 17834 1 17840
= 140 1
= 16696 1
spec 14 5 6920
subst 17843 13 8 17844 1649
subst 17842 42 8 17845 16732
mp 36 17841 17846
intro 17847
gen 17848
gen 17849
gen 17850
mp 47 17832 17851
intro 17852
+ 17 198
= 17854 16634
imp 17855 37
imp 38 17856
all 17857
= 5066 2711
imp 17859 109
ind 38
subst 17391 2711 1 6927 1649
subst 1485 5066 1 17862 16653
intro 17863
mp 17860 17861 17864
= 16691 9
inj 25 8
law 17867
+ 117 6
= 17869 1
subst 17870 16634 9 17628 1649
= 1 17869
addS 17 1
law 17873
refl 17854
law 17875
subst 17872 17854 16691 17874 17876
subst 16694 17854 9 17871 17877
mp 17866 17868 17878
mp 36 1649 17879
intro 17880
intro 17881
gen 17882
mp 17858 17865 17883
gen 17884
gen 17885
mp 41 17853 17886
intro 17887
+ 117 18
= 17889 1
+ 17507 5
= 17891 1
+ 11183 1
+ 17 117
+ 17894 1
= 17895 11909
spec 11131 17 11132
spec 17896 1 17897
= 17891 13
spec 4406 5 4407
refl 19
law 17901
subst 17899 18 11183 17900 17902
subst 17892 17893 31 17898 17903
= 1 17891
+ 17507 1
= 17906 11908
spec 11933 5 11934
spec 17907 1 17908
subst 17905 19 20 17909 17902
subst 17890 19 31 17904 17910
gen 17911
gen 17912
gen 17913
mp 35 17888 17914
intro 17915
+ 17 13
+ 140 17
= 1 17918
spec 11933 1 11934
spec 11130 5 17920
refl 26
law 17922
subst 17919 26 17917 17921 17923
= 17889 118
refl 20
law 17926
subst 17925 8 13 11430 17927
subst 17890 17917 26 17924 17928
subst 17892 20 26 17929 17909
gen 17930
gen 17931
gen 17932
mp 30 17916 17933
intro 17934
+ 18 198
+ 17 16634
= 17936 17937
imp 21 17938
all 17939
+ 8 0
+ 5 2711
= 17941 17942
ind 21
+ 18 0
= 17945 1
= 18 25
= 1 5066
refl 2711
law 17949
subst 17948 2711 1 6927 17950
refl 8
law 17952
subst 17947 1 2711 17951 17953
add0 8
law 17955
subst 17946 8 17942 17954 17956
mp 17943 17944 17957
+ 17507 6
= 17959 1
s 19
s 17891
= 17962 1
s 20
s 17889
= 17965 1
+ 17 9
+ 117 17581
= 17968 118
= 1 16648
subst 17970 16634 9 17628 16664
refl 17967
law 17972
subst 17969 9 16634 17971 17973
= 1 17968
addS 17 8
law 17976
subst 17975 17967 17964 17977 17973
subst 17966 17967 17937 17974 17978
= 17962 198
refl 17961
law 17981
subst 17980 19 20 1649 17982
subst 17963 17964 17937 17979 17983
addS 18 1
law 17985
subst 17960 17961 17937 17984 17986
intro 17987
gen 17988
mp 17940 17958 17989
gen 17990
gen 17991
mp 24 17935 17992
intro 17993
= 16634 13717
imp 14 17995
all 17996
= 2711 2
ind 14
+ 0 5
= 1 18000
refl 2
law 18002
subst 18001 2 1 17411 18003
subst 17389 1 2 18004 6927
mp 17998 17999 18005
= 17581 1
s 13
= 1 13720
spec 11 1 1649
spec 10 5 18010
subst 18009 13717 18008 18011 13750
= 17581 198
refl 9
law 18014
subst 18013 8 13 1649 18015
subst 18007 18008 13717 18012 18016
subst 16649 9 13717 18017 17628
intro 18018
gen 18019
mp 17997 18006 18020
gen 18021
mp 16 17994 18022
intro 18023
+ 6 198
s 16634
= 18025 18026
imp 10 18027
all 18028
+ 198 0
= 18030 6924
ind 10
+ 6 0
= 18033 1
subst 16589 1 2711 17951 16611
add0 198
law 18036
subst 18034 198 6924 18035 18037
mp 18031 18032 18038
+ 173 6
= 18040 1
s 7
s 13723
= 18043 1
s 9
s 17581
= 18046 198
refl 18045
law 18048
subst 18047 9 16634 17971 18049
= 18043 198
refl 18042
law 18052
subst 18051 7 9 1649 18053
subst 18044 18045 18026 18050 18054
addS 6 1
law 18056
subst 18041 18042 18026 18055 18057
intro 18058
gen 18059
mp 18029 18039 18060
gen 18061
mp 12 18024 18062
intro 18063
+ 0 198
= 18065 198
imp 3 18066
all 18067
+ 0 0
= 18069 0
ind 3
add0 0
law 18072
mp 18070 18071 18073
+ 0 6
= 18075 1
s 2
s 18000
= 18078 198
refl 18077
law 18080
subst 18079 2 1 1649 18081
addS 0 1
law 18083
subst 18076 18077 198 18082 18084
intro 18085
gen 18086
mp 18068 18074 18087
mp 4 18064 18088"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 4
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 5
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 3 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 4 result10
    (link Peanis.Theory.pa target part10.rest 5 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = (Nat.succ 0)) → False) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n0) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n6 : Nat, (((n1 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False) → ((((n3 * n4) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n4 = (Nat.succ 0)))))))) → ((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = (Nat.succ 0)) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n1 + n6) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)))))))) ∧ ((n6 * n5) = n0))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) → (((n0 = 0) → False) → ((∃ n6 : Nat, ((n1 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → False) → (n2 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → ((((n3 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n3)) ∧ (((n3 * n4) + n5) = n0))))) → (n4 = (Nat.succ 0)))))))) → (∃ n2 : Nat, ((n1 + n2) = n0))))))) :=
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
