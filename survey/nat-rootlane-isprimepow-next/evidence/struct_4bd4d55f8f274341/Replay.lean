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
* 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
= 2 9
imp 10 5
all 11
imp 12 5
z
s 14
= 1 15
imp 13 16
imp 8 17
all 18
+ 0 1
v n4
= 20 21
imp 22 5
all 23
imp 24 5
v n5
= 20 26
imp 27 5
all 28
imp 29 5
s 15
+ 31 1
= 32 9
imp 33 5
all 34
imp 35 5
imp 16 5
= 1 9
imp 37 38
imp 8 39
all 40
imp 41 5
imp 36 42
imp 43 5
+ 15 1
= 45 0
imp 46 5
all 47
imp 48 5
* 15 0
s 50
= 32 51
imp 52 5
all 53
imp 54 5
* 1 51
+ 56 15
= 9 57
imp 58 5
all 59
imp 60 5
imp 61 5
imp 55 62
imp 63 5
s 9
+ 65 1
= 66 26
imp 67 5
all 68
imp 69 5
s 0
+ 71 1
* 65 3
s 73
= 72 74
imp 75 5
all 76
imp 77 5
* 1 74
+ 79 0
= 21 80
imp 81 5
all 82
imp 83 5
imp 84 5
imp 78 85
imp 86 5
v n6
* 0 88
s 89
+ 90 1
s 65
* 92 3
s 93
= 91 94
imp 95 5
all 96
imp 97 5
* 1 94
+ 99 89
= 21 100
imp 101 5
all 102
imp 103 5
imp 104 5
imp 98 105
imp 106 5
imp 87 107
imp 70 108
all 109
all 110
v n7
s 112
+ 113 1
s 3
* 115 0
s 116
= 114 117
imp 118 5
all 119
imp 120 5
* 1 117
+ 122 112
= 9 123
imp 124 5
all 125
imp 126 5
imp 127 5
imp 121 128
imp 129 5
imp 130 5
imp 111 131
imp 132 5
imp 133 5
imp 64 134
imp 135 5
imp 136 5
all 137
imp 138 5
imp 139 5
all 140
imp 141 5
imp 142 5
imp 49 143
imp 144 5
imp 145 5
imp 44 146
imp 147 5
imp 148 5
imp 30 149
imp 150 5
imp 151 5
all 152
imp 153 5
imp 154 5
imp 25 155
imp 156 5
imp 157 5
all 158
imp 159 5
* 3 1
* 9 0
= 161 162
imp 163 5
all 164
imp 165 5
= 161 9
imp 167 5
all 168
imp 169 5
imp 170 5
= 161 0
imp 172 5
all 173
imp 174 5
imp 171 175
imp 166 176
imp 176 166
imp 178 5
imp 177 179
imp 180 5
imp 160 181
imp 19 182
all 183
all 184
all 185"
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
imp 231 89
all 246
imp 247 89
imp 248 206
all 249
= 59 17
imp 251 89
all 252
imp 253 89
imp 254 254
imp 102 255
all 256
imp 257 89
imp 92 258
imp 259 89
imp 260 89
imp 102 261
imp 262 89
all 263
+ 51 1
= 265 5
imp 266 89
all 267
imp 268 89
imp 269 212
all 270
= 265 6
imp 272 89
all 273
imp 274 89
all 275
s 127
= 7 277
imp 278 89
all 279
imp 280 89
* 277 1
+ 282 5
= 283 17
imp 284 89
all 285
imp 286 89
imp 287 89
imp 281 288
imp 289 89
imp 290 89
all 291
imp 292 89
all 293
all 294
= 7 127
imp 296 89
all 297
imp 298 89
+ 69 1
= 300 127
imp 301 89
imp 299 302
imp 303 89
imp 304 89
all 305
imp 306 89
imp 307 89
all 308
imp 309 89
imp 269 310
all 311
all 312
= 17 0
= 1 127
imp 314 315
= 265 127
imp 317 89
all 318
imp 319 89
* 127 1
+ 321 5
= 322 142
imp 323 89
all 324
imp 325 89
imp 326 89
imp 299 327
imp 328 89
imp 320 329
imp 330 89
imp 316 331
imp 332 89
imp 304 333
all 334
all 335
all 336
all 337
= 5 0
= 1 17
imp 339 340
= 265 17
imp 342 89
all 343
imp 344 89
= 7 17
imp 346 89
all 347
imp 348 89
+ 70 5
= 350 127
imp 351 89
all 352
imp 353 89
imp 354 89
imp 349 355
imp 356 89
imp 345 357
imp 358 89
imp 341 359
imp 360 89
imp 361 89
all 362
imp 363 89
all 364
all 365
imp 188 123
all 367
all 368
= 59 127
imp 370 89
all 371
imp 372 89
= 59 142
imp 374 89
all 375
imp 376 89
imp 373 254
imp 377 378
all 379
imp 380 89
imp 254 381
imp 382 89
imp 383 89
imp 373 384
imp 385 89
imp 377 254
imp 373 387
all 388
imp 389 89
imp 373 390
imp 391 89
imp 392 89
imp 254 393
imp 394 89
imp 386 395
all 396
all 397
all 398
= 321 17
imp 400 89
all 401
imp 402 89
= 321 18
imp 404 89
all 405
imp 406 89
= 321 5
imp 408 89
all 409
imp 410 89
imp 407 411
imp 403 412
all 413
all 414
all 415
imp 407 403
imp 411 417
all 418
all 419
all 420
+ 17 163
+ 0 321
= 422 423
imp 424 89
all 425
imp 426 89
imp 427 89
all 428
imp 429 89
= 70 5
imp 431 89
all 432
imp 433 89
imp 430 434
all 435
all 436
v n5
* 438 5
+ 142 439
* 438 1
+ 127 441
= 440 442
imp 443 89
all 444
imp 445 89
imp 446 89
all 447
imp 448 89
+ 127 439
+ 17 441
= 450 451
imp 452 89
all 453
imp 454 89
imp 455 89
all 456
imp 457 89
= 440 451
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 458 465
imp 449 466
all 467
all 468
all 469
all 470
* 142 5
+ 127 472
* 142 1
+ 17 474
= 473 475
imp 476 89
all 477
imp 478 89
imp 479 89
all 480
imp 481 89
+ 17 472
+ 127 474
= 483 484
imp 485 89
all 486
imp 487 89
imp 488 89
all 489
imp 490 89
imp 482 491
all 492
all 493
all 494
= 474 127
imp 496 89
all 497
imp 498 89
imp 482 458
imp 499 500
all 501
all 502
all 503
all 504
imp 434 430
all 506
all 507
= 59 438
imp 509 89
all 510
imp 511 89
imp 512 254
imp 377 513
all 514
imp 515 89
imp 377 516
imp 517 89
imp 518 89
imp 373 519
imp 520 89
imp 373 513
all 522
imp 523 89
imp 377 524
imp 525 89
imp 526 89
imp 254 527
imp 528 89
imp 521 529
imp 449 530
all 531
all 532
all 533
all 534
imp 314 339
= 7 142
imp 537 89
all 538
imp 539 89
* 127 17
+ 541 1
= 542 142
imp 543 89
imp 540 544
imp 545 89
imp 546 89
all 547
imp 548 89
imp 320 549
imp 550 89
imp 536 551
imp 552 89
imp 304 553
all 554
all 555
all 556
all 557
imp 339 206
imp 345 307
imp 560 89
imp 559 561
imp 562 89
imp 563 89
all 564
imp 565 89
all 566
all 567
imp 215 349
all 569
all 570
s 142
+ 572 1
s 438
= 573 574
imp 575 89
all 576
imp 577 89
* 572 5
+ 579 127
= 580 438
* 572 1
+ 582 17
= 583 438
imp 584 219
imp 581 585
imp 578 586
all 587
all 588
all 589
all 590
all 591
all 592
+ 277 1
= 594 438
imp 595 89
all 596
imp 597 89
* 142 127
+ 599 17
= 600 438
imp 601 89
imp 598 602
imp 603 89
= 7 438
imp 605 89
all 606
imp 607 89
+ 472 1
= 609 438
imp 610 89
imp 608 611
imp 612 89
= 127 5
= 17 1
imp 615 89
imp 614 616
imp 617 89
imp 613 618
imp 604 619
all 620
all 621
all 622
all 623
all 624
all 625
imp 333 304
imp 553 627
imp 320 628
all 629
all 630
all 631
all 632
imp 333 301
imp 553 634
all 635
all 636
all 637
all 638
+ 142 321
= 422 640
imp 641 89
all 642
imp 643 89
imp 644 89
all 645
imp 646 89
imp 361 647
all 648
all 649
all 650
= 127 0
= 5 17
imp 652 653
= 265 142
imp 655 89
all 656
imp 657 89
= 184 142
imp 659 89
all 660
imp 661 89
+ 474 17
= 663 127
imp 664 89
all 665
imp 666 89
imp 667 89
imp 662 668
imp 669 89
imp 658 670
imp 671 89
imp 654 672
imp 673 89
imp 512 387
all 675
imp 676 89
imp 373 677
imp 678 89
imp 679 89
imp 377 680
imp 681 89
imp 529 682
imp 674 683
all 684
all 685
all 686
all 687
= 25 127
imp 689 89
all 690
imp 691 89
imp 386 89
all 693
imp 694 89
imp 692 695
all 696
all 697
all 698
all 695
all 700
imp 434 411
imp 403 702
all 703
all 704
all 705
* 541 1
= 707 163
imp 708 89
all 709
imp 710 89
imp 434 711
all 712
all 713
all 714
imp 314 89
imp 711 434
imp 716 717
all 718
all 719
all 720
= 321 438
imp 722 89
all 723
imp 724 89
= 321 142
imp 726 89
all 727
imp 728 89
v n6
= 59 730
imp 731 89
all 732
imp 733 89
imp 512 377
imp 734 735
all 736
imp 737 89
imp 729 738
imp 739 89
imp 740 89
imp 725 741
imp 742 89
* 17 438
= 59 744
imp 745 89
all 746
imp 747 89
* 17 142
= 59 749
imp 750 89
all 751
imp 752 89
* 17 127
= 59 754
imp 755 89
all 756
imp 757 89
imp 753 758
imp 748 759
imp 743 760
all 761
all 762
all 763
all 764
all 765
imp 119 434
all 767
all 768
= 1 51
imp 254 770
imp 373 771
all 772
= 55 17
imp 774 89
all 775
imp 776 89
= 59 51
imp 778 89
all 779
imp 780 89
imp 254 781
imp 373 782
all 783
imp 784 89
imp 97 785
imp 786 89
imp 787 89
imp 777 788
imp 789 89
imp 773 790
all 791
all 792
= 321 69
imp 794 89
all 795
imp 796 89
imp 403 797
all 798
all 799
all 800
imp 373 770
imp 254 802
all 803
= 59 541
imp 805 89
all 806
imp 807 89
imp 808 373
imp 373 808
imp 810 89
imp 809 811
imp 812 89
imp 804 813
all 814
all 815
all 816
imp 377 770
imp 254 818
all 819
imp 808 254
imp 254 808
imp 822 89
imp 821 823
imp 824 89
imp 820 825
all 826
all 827
all 828
s 51
+ 830 1
= 831 5
imp 832 89
all 833
imp 834 89
imp 770 89
= 1 5
imp 836 837
imp 254 838
all 839
imp 840 89
imp 835 841
imp 842 89
imp 843 89
imp 837 89
imp 845 89
imp 836 846
imp 847 89
imp 848 89
imp 254 849
imp 850 89
imp 851 89
all 852
imp 853 89
imp 844 854
imp 835 855
all 856
= 48 5
imp 858 89
all 859
imp 860 89
imp 861 206
all 862
imp 339 89
imp 207 864
imp 434 865
all 866
all 867
= 25 69
imp 869 89
all 870
imp 871 89
imp 269 872
all 873
all 874
imp 207 123
imp 434 876
all 877
all 878
imp 349 89
imp 835 880
imp 881 89
imp 882 89
imp 254 883
imp 884 89
imp 885 89
all 886
imp 887 89
imp 844 888
imp 835 889
all 890
* 0 0
+ 892 1
= 893 0
imp 894 89
all 895
imp 896 89
* 51 51
= 265 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 897 903
imp 904 89
imp 201 89
imp 906 219
all 907
all 908
* 5 5
s 910
+ 911 1
* 6 6
= 912 913
imp 914 89
all 915
imp 916 89
all 917
+ 910 1
= 919 910
imp 920 89
all 921
imp 922 89
imp 917 89
imp 923 924
imp 925 89
all 926
= 919 17
imp 928 89
all 929
imp 930 89
= 184 913
imp 932 89
all 933
imp 934 89
imp 935 89
imp 931 936
imp 937 89
= 919 277
imp 939 89
all 940
imp 941 89
s 277
+ 943 1
= 944 913
imp 945 89
all 946
imp 947 89
imp 948 89
imp 942 949
imp 950 89
imp 951 89
all 952
imp 953 89
imp 938 954
all 955
all 956
imp 938 89
all 958
imp 959 89
all 960
= 5 51
imp 962 89
imp 202 844
imp 963 964
imp 434 965
all 966
all 967
= 831 17
imp 969 89
all 970
imp 971 89
imp 201 844
imp 972 973
imp 434 974
all 975
all 976
= 573 127
imp 978 89
all 979
imp 980 89
s 161
+ 982 1
= 983 163
imp 984 89
all 985
imp 986 89
imp 123 987
imp 345 988
imp 981 989
all 990
all 991
all 992
all 993
= 7 910
imp 995 89
all 996
imp 997 89
imp 835 998
all 999
imp 938 349
imp 972 1001
all 1002
all 1003
all 1001
imp 835 1005
all 1006
* 17 17
+ 1008 1
= 1009 127
imp 1010 89
all 1011
imp 1012 89
= 919 127
imp 1014 89
all 1015
imp 1016 89
= 594 913
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
imp 1017 1022
imp 1023 89
imp 1024 123
imp 1013 1025
all 1026
all 1027
all 1028
all 1025
imp 254 89
imp 1030 1031
imp 835 1032
all 1033
imp 1034 89
imp 835 1035
imp 1036 89
imp 843 1037
imp 1037 843
imp 1039 89
imp 1038 1040
imp 1041 89
all 1042
imp 373 89
imp 219 1044
imp 835 1045
all 1046
imp 836 340
imp 373 1048
all 1049
imp 1050 89
imp 972 1051
imp 1052 89
imp 1047 1053
imp 935 1054
imp 972 1055
all 1056
all 1057
= 831 830
imp 1059 89
all 1060
imp 1061 89
= 59 830
imp 1063 89
all 1064
imp 1065 89
= 1 830
imp 836 1067
imp 1066 1068
all 1069
imp 1070 89
imp 1062 1071
imp 1072 89
imp 843 1031
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
imp 836 1078
all 1079
imp 434 119
imp 767 89
imp 1081 1082
imp 1083 89
imp 843 1084
imp 1053 1085
all 1086
all 1087
imp 254 119
imp 434 1089
all 1090
all 1091
imp 781 770
all 1093
= 184 277
imp 1095 89
all 1096
imp 1097 89
+ 282 17
= 1099 142
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
imp 1098 1104
imp 1105 89
= 283 142
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
imp 281 1111
imp 1112 89
imp 1113 119
imp 1106 1114
all 1115
all 1116
all 1117
all 1118
* 183 127
s 1120
= 7 1121
imp 1122 89
all 1123
imp 1124 89
* 1 1121
+ 1126 5
= 142 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1125 1132
imp 1133 89
* 1121 1
+ 1135 5
= 1136 142
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
imp 1125 1141
imp 1142 89
imp 1134 1143
all 1144
all 1145
all 1146
all 1147
* 277 142
s 1149
= 184 1150
imp 1151 89
all 1152
imp 1153 89
* 1 1150
+ 1155 17
= 438 1156
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
imp 1154 1161
imp 1162 89
= 7 1150
imp 1164 89
all 1165
imp 1166 89
+ 1155 5
= 438 1168
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
imp 1167 1173
imp 1174 89
imp 1175 119
imp 1163 1176
all 1177
all 1178
all 1179
all 1180
all 1181
* 51 5
s 1183
= 831 1184
imp 1185 89
all 1186
imp 1187 89
* 1 1184
+ 1189 51
= 17 1190
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
imp 1188 1195
imp 1196 89
= 184 0
imp 1198 89
all 1199
imp 1200 89
* 5 730
s 1202
+ 1203 1
s 183
* 1205 127
s 1206
= 1204 1207
imp 1208 89
all 1209
imp 1210 89
* 1 1207
+ 1212 1202
= 142 1213
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
imp 1211 1218
imp 1219 89
imp 1134 1220
imp 1201 1221
all 1222
all 1223
= 594 1184
imp 1225 89
all 1226
imp 1227 89
+ 1189 127
= 17 1229
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
imp 1228 1234
imp 1235 89
imp 1236 89
imp 1224 1237
imp 1238 89
imp 1239 89
imp 1197 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 1245 89
all 1246
imp 1247 89
imp 1248 770
all 1249
all 1250
* 5 438
s 1252
+ 1253 1
= 1254 1207
imp 1255 89
all 1256
imp 1257 89
+ 1212 1252
= 142 1259
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
imp 1258 1264
imp 1265 89
imp 1134 1266
imp 1201 1267
all 1268
all 1269
imp 1197 89
imp 1270 1271
imp 1272 89
imp 1273 89
imp 1197 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
all 1282
= 265 69
imp 1284 89
all 1285
imp 1286 89
imp 269 1287
imp 345 1288
all 1289
all 1290
= 8 127
imp 1292 89
all 1293
imp 1294 89
imp 1295 254
imp 269 1296
all 1297
imp 136 89
imp 1298 1299
imp 1300 89
imp 1301 89
imp 269 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
all 1307
all 1308
imp 1143 1134
all 1310
all 1311
all 1312
all 1313
imp 1134 89
all 1315
imp 1316 89
all 1317
all 1318
all 1319
* 5 910
s 1321
= 58 1322
imp 1323 89
all 1324
imp 1325 89
imp 269 1326
all 1327
* 541 59
* 163 70
= 1329 1330
all 1331
all 1332
all 1333
all 1334
= 8 142
imp 1336 89
all 1337
imp 1338 89
imp 1339 512
imp 269 1340
all 1341
* 183 438
s 1343
* 1344 5
* 277 438
s 1346
* 1347 1
s 1348
= 1345 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 349 1356
imp 692 1357
imp 1342 1358
imp 658 1359
all 1360
all 1361
all 1362
all 1363
s 70
* 5 1365
+ 1366 1
* 17 1367
s 1368
s 69
* 1370 1365
= 1369 1371
all 1372
all 1373
all 1374
imp 219 373
imp 269 1376
all 1377
* 6 142
s 1379
* 1380 1
* 1150 17
s 1382
= 1381 1383
imp 1384 89
all 1385
imp 1386 89
imp 299 1387
all 1388
imp 1389 89
all 1390
imp 1391 89
imp 1378 1392
imp 345 1393
all 1394
all 1395
s 282
+ 541 5
* 1397 1398
+ 17 1399
* 1 1398
+ 1401 17
* 1402 277
+ 1403 5
= 1400 1404
all 1405
all 1406
all 1407
all 1408
* 1150 1
= 1410 5
imp 1411 89
all 1412
imp 1413 89
+ 438 5
= 1415 1156
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
imp 1154 1420
imp 1421 89
imp 1414 1422
imp 1163 1423
all 1424
all 1425
all 1426
all 1427
all 1428
imp 1295 377
imp 269 1430
all 1431
= 5 1156
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
imp 1154 1437
imp 1438 89
= 184 438
imp 1440 89
all 1441
imp 1442 89
* 183 730
s 1444
= 7 1445
imp 1446 89
all 1447
imp 1448 89
v n7
* 1 1445
+ 1451 5
= 1450 1452
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
imp 1449 1457
imp 1458 89
= 127 1452
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
imp 1449 1464
imp 1465 89
imp 1459 1466
imp 1443 1467
all 1468
all 1469
imp 1470 89
imp 1439 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
imp 1295 1476
imp 1432 1477
imp 320 1478
all 1479
all 1480
all 1481
all 1482
imp 1134 1339
all 1484
all 1485
all 1486
all 1487
= 143 5
imp 1489 89
all 1490
imp 1491 89
* 183 142
s 1493
= 7 1494
imp 1495 89
all 1496
imp 1497 89
* 1 1494
+ 1499 5
= 127 1500
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
imp 1498 1505
imp 1506 89
imp 1459 1507
imp 1443 1508
all 1509
all 1510
imp 1511 89
all 1512
imp 1513 89
imp 1492 1514
imp 1298 1515
imp 269 1516
all 1517
all 1518
all 1519
all 1520
s 579
= 594 1522
imp 1523 89
all 1524
imp 1525 89
* 1 1522
+ 1527 127
= 17 1528
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
imp 1526 1533
imp 1534 89
= 184 730
imp 1536 89
all 1537
imp 1538 89
* 183 1450
s 1540
= 7 1541
imp 1542 89
all 1543
imp 1544 89
v n8
* 1 1541
+ 1547 5
= 1546 1548
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
imp 1545 1553
imp 1554 89
imp 1555 1134
imp 1539 1556
all 1557
all 1558
imp 1559 89
imp 1535 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
all 1568
all 1569
all 1570
all 1571
* 183 1546
s 1573
= 7 1574
imp 1575 89
all 1576
imp 1577 89
v n9
* 1 1574
+ 1580 5
= 1579 1581
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
imp 1578 1586
imp 1587 89
imp 1588 1459
imp 1443 1589
all 1590
all 1591
= 184 127
imp 1593 89
all 1594
imp 1595 89
= 438 1500
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
imp 1498 1601
imp 1602 89
imp 1603 1459
imp 1596 1604
imp 1592 1605
all 1606
all 1607
all 1608
all 1609
all 1610
all 1611
all 1612
* 5 1450
s 1614
+ 1615 1
= 1616 1207
imp 1617 89
all 1618
imp 1619 89
+ 1212 1614
= 142 1621
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
imp 1620 1626
imp 1627 89
imp 1134 1628
imp 1539 1629
all 1630
all 1631
imp 1535 89
imp 1632 1633
imp 1634 89
imp 1635 89
imp 1197 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
s 730
= 184 1645
imp 1646 89
all 1647
imp 1648 89
imp 1649 1629
all 1650
all 1651
* 127 438
s 1653
+ 1654 1
s 572
* 1656 5
s 1657
= 1655 1658
imp 1659 89
all 1660
imp 1661 89
* 1 1658
+ 1663 1653
= 17 1664
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
imp 1662 1669
imp 1670 89
imp 1671 89
imp 1652 1672
imp 1673 89
imp 1674 89
imp 1197 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1644 1683
all 1684
all 1685
all 1686
imp 1644 89
all 1688
imp 1689 89
all 1690
all 1691
= 831 127
imp 1693 89
all 1694
imp 1695 89
imp 836 315
imp 377 1697
all 1698
imp 1699 89
imp 1696 1700
imp 1701 89
imp 403 89
imp 1703 411
imp 797 1704
imp 1704 797
imp 1706 89
imp 1705 1707
imp 1708 89
imp 1702 1709
all 1710
all 1711
all 1712
= 594 1658
imp 1714 89
all 1715
imp 1716 89
+ 1663 127
= 17 1718
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
imp 1717 1723
imp 1724 89
imp 1725 89
imp 1652 1726
imp 1727 89
imp 1728 89
imp 1197 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
= 184 1450
imp 1738 89
all 1739
imp 1740 89
* 5 1546
s 1742
+ 1743 1
= 1744 1207
imp 1745 89
all 1746
imp 1747 89
+ 1212 1742
= 142 1749
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
imp 1748 1754
imp 1755 89
imp 1134 1756
imp 1741 1757
all 1758
all 1759
* 574 5
s 1761
= 594 1762
imp 1763 89
all 1764
imp 1765 89
* 1 1762
+ 1767 127
= 17 1768
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
imp 1766 1773
imp 1774 89
imp 1775 89
imp 1760 1776
imp 1777 89
imp 1778 89
imp 1197 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
* 1 127
= 5 1788
imp 1789 89
imp 1787 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 1737 1795
all 1796
all 1797
all 1798
= 573 1762
imp 1800 89
all 1801
imp 1802 89
+ 1767 142
= 17 1804
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
imp 1803 1809
imp 1810 89
imp 1811 89
imp 1760 1812
imp 1813 89
imp 1814 89
imp 1197 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1787 119
imp 1823 1824
all 1825
all 1826
all 1827
all 1828
s 1450
= 184 1830
imp 1831 89
all 1832
imp 1833 89
imp 1834 1757
all 1835
all 1836
s 574
* 1838 5
s 1839
= 594 1840
imp 1841 89
all 1842
imp 1843 89
* 1 1840
+ 1845 127
= 17 1846
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
imp 1844 1851
imp 1852 89
imp 1853 89
imp 1837 1854
imp 1855 89
imp 1856 89
imp 1197 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
* 5 127
= 1 1866
imp 1865 1867
imp 1823 1868
all 1869
all 1870
all 1871
all 1872
= 474 5
imp 1874 89
all 1875
imp 1876 89
imp 1877 499
imp 1644 1878
all 1879
all 1880
imp 1053 1881
all 1882
all 1883
= 831 142
imp 1885 89
all 1886
imp 1887 89
= 1 142
imp 836 1889
imp 512 1890
all 1891
imp 1892 89
imp 1888 1893
imp 1894 89
imp 1877 89
imp 1896 773
imp 1823 1897
imp 1895 1898
all 1899
all 1900
all 1901
all 1902
hyp
= 8 438
imp 1905 89
all 1906
imp 1907 89
imp 1443 1221
all 1909
all 1910
+ 1830 1
* 277 5
s 1913
= 1912 1914
imp 1915 89
all 1916
imp 1917 89
* 1 1914
+ 1919 1450
= 17 1920
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
imp 1918 1925
imp 1926 89
imp 1927 89
imp 1911 1928
imp 1929 89
imp 1930 89
imp 1197 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
imp 269 1940
imp 1941 89
imp 1942 89
imp 1053 1943
imp 1944 89
imp 1945 89
imp 1908 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
imp 1339 1952
imp 1953 89
imp 1954 89
all 1955
imp 499 89
= 474 17
imp 1958 89
all 1959
imp 1960 89
imp 1957 1961
= 441 142
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
= 441 127
imp 1968 89
all 1969
imp 1970 89
imp 1967 1971
= 70 142
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
= 441 599
imp 1978 89
all 1979
imp 1980 89
imp 1981 1971
imp 1971 1981
imp 1983 89
imp 1982 1984
imp 512 770
imp 734 1986
all 1987
imp 734 770
imp 254 1989
all 1990
* 438 142
= 59 1992
imp 1993 89
all 1994
imp 1995 89
imp 1996 377
imp 377 1996
imp 1998 89
imp 1997 1999
imp 2000 89
imp 1991 2001
= 59 1450
imp 2003 89
all 2004
imp 2005 89
imp 2006 770
imp 254 2007
all 2008
* 730 17
= 59 2010
imp 2011 89
all 2012
imp 2013 89
imp 2014 254
imp 254 2014
imp 2016 89
imp 2015 2017
imp 2018 89
imp 2009 2019
all 2020
spec 828 127 1904
spec 2021 17 2022
spec 2002 142 2023
s 1546
+ 2025 1
= 2026 1522
imp 2027 89
all 2028
imp 2029 89
+ 1527 1546
= 17 2031
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
imp 2030 2036
imp 2037 89
imp 2038 89
imp 1632 2039
imp 2040 89
imp 2041 89
imp 1197 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 411 89
imp 2006 771
all 2052
imp 2051 2053
imp 2050 2054
imp 1702 2055
= 831 438
imp 2057 89
all 2058
imp 2059 89
= 1 438
imp 836 2061
imp 734 2062
all 2063
imp 2064 89
imp 2060 2065
imp 2066 89
* 5 1579
s 2068
+ 2069 1
= 2070 1207
imp 2071 89
all 2072
imp 2073 89
+ 1212 2068
= 142 2075
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
imp 2074 2080
imp 2081 89
imp 1134 2082
imp 1741 2083
all 2084
all 2085
imp 2086 1812
imp 2087 89
imp 2088 89
imp 1197 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
= 441 5
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
imp 2102 773
imp 2097 2103
imp 2067 2104
all 2105
all 2106
spec 1902 5 1904
spec 2107 1 2108
spec 1900 142 2109
spec 2056 127 2110
mp 1053 2111 1904
mp 1939 2112 1904
mp 1977 2113 1904
mp 1988 2024 2114
mp 1982 1904 1904
intro 2116
intro 2117
mp 1985 2115 2118
intro 2119
dne 2120
mp 1981 2121 1904
intro 2122
mp 1972 1904 2123
intro 2124
imp 1981 1966
imp 1966 1981
imp 2127 89
imp 2126 2128
imp 734 818
all 2130
imp 254 1986
all 2132
imp 1996 512
imp 512 1996
imp 2135 89
imp 2134 2136
imp 2137 89
imp 2133 2138
imp 2014 734
imp 734 2014
imp 2141 89
imp 2140 2142
imp 2143 89
imp 804 2144
all 2145
spec 816 127 1904
spec 2146 17 2147
spec 2139 142 2148
= 70 127
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
spec 2056 17 2110
mp 1053 2155 1904
mp 1939 2156 1904
= 51 5
= 51 1
imp 2159 89
imp 835 2160
spec 204 51 1904
spec 2161 5 2162
mp 972 1904 1904
intro 2164
intro 2165
mp 1052 1904 2166
intro 2167
dne 2168
mp 972 2163 2169
refl 5
law 2171
subst 340 5 51 1904 2172
mp 2158 2170 2173
intro 2174
imp 512 818
spec 2176 5 1904
mp 1976 2177 1904
mp 2153 2178 1904
mp 962 2175 2179
intro 2180
mp 2154 2157 2181
mp 2131 2149 2182
mp 2126 1904 1904
intro 2184
intro 2185
mp 2129 2183 2186
intro 2187
dne 2188
mp 1981 2189 1904
mp 1966 1904 2190
intro 2191
dne 2192
intro 2193
mp 1972 1904 2194
intro 2195
mp 1977 2125 2196
intro 2197
dne 2198
intro 2199
mp 1939 1904 1904
intro 2201
intro 2202
mp 1941 1904 2203
intro 2204
dne 2205
mp 1939 2200 2206
intro 2207
mp 269 1904 1904
intro 2209
intro 2210
mp 1941 1904 2211
intro 2212
dne 2213
mp 269 2208 2214
intro 2215
mp 1942 1904 1904
intro 2217
intro 2218
mp 1944 1904 2219
intro 2220
dne 2221
mp 1942 2216 2222
intro 2223
mp 1053 1904 1904
intro 2225
intro 2226
mp 1944 1904 2227
intro 2228
dne 2229
mp 1053 2224 2230
intro 2231
mp 1945 1904 1904
intro 2233
intro 2234
mp 1947 1904 2235
intro 2236
dne 2237
mp 1945 2232 2238
intro 2239
mp 1908 1904 1904
intro 2241
intro 2242
mp 1947 1904 2243
intro 2244
dne 2245
mp 1908 2240 2246
intro 2247
mp 1948 2248 1904
mp 1972 1904 2249
intro 2250
gen 2251
mp 1950 1904 2252
intro 2253
dne 2254
intro 2255
mp 1951 1904 1904
intro 2257
intro 2258
mp 1953 1904 2259
intro 2260
dne 2261
mp 1951 2256 2262
intro 2263
mp 1339 1904 1904
intro 2265
intro 2266
mp 1953 1904 2267
intro 2268
dne 2269
mp 1339 2264 2270
intro 2271
mp 1954 2272 1904
mp 1962 1904 2273
intro 2274
gen 2275
mp 1956 1904 2276
intro 2277
dne 2278
intro 2279
mp 1705 1904 2280
= 1 69
* 1 17
= 70 2283
spec 66 5 1904
spec 2284 1 2285
refl 59
law 2287
subst 2282 59 64 2286 2288
= 474 69
imp 2290 89
all 2291
imp 2292 89
imp 1961 2293
= 441 17
imp 2295 89
all 2296
imp 2297 89
= 441 69
imp 2299 89
all 2300
imp 2301 89
imp 2298 2302
all 2303
spec 800 17 1904
spec 2304 1 2305
spec 2294 5 2306
mp 1703 1904 1904
mp 411 2307 2308
subst 1877 64 59 2289 2309
mp 797 1904 2310
intro 2311
= 474 163
imp 2313 89
all 2314
imp 2315 89
imp 499 2316
spec 2304 5 2305
spec 2317 1 2318
mp 403 2319 1904
mp 797 1904 2320
intro 2321
mp 1703 2312 2322
intro 2323
dne 2324
intro 2325
mp 1706 2281 2326
intro 2327
intro 2328
intro 2329
gen 2330
gen 2331
gen 2332
intro 2333
spec 1079 1 1904
mp 836 2335 1904
* 730 1
= 2337 127
imp 2338 89
all 2339
imp 2340 89
imp 734 2061
imp 2061 734
imp 2343 89
imp 2342 2344
= 831 730
imp 2346 89
all 2347
imp 2348 89
= 1 730
imp 836 2350
imp 2006 2351
all 2352
imp 2353 89
imp 2349 2354
imp 2355 89
spec 1087 1 1904
spec 1086 438 2357
mp 843 2358 1904
mp 2356 2359 1904
mp 2342 1904 1904
intro 2361
intro 2362
mp 2345 2360 2363
intro 2364
dne 2365
= 184 1579
imp 2367 89
all 2368
imp 2369 89
v n10
* 5 2371
s 2372
+ 2373 1
= 2374 1207
imp 2375 89
all 2376
imp 2377 89
+ 1212 2372
= 142 2379
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
imp 2378 2384
imp 2385 89
imp 1134 2386
imp 2370 2387
all 2388
all 2389
+ 1645 1
* 1830 5
s 2392
= 2391 2393
imp 2394 89
all 2395
imp 2396 89
* 1 2393
+ 2398 730
= 17 2399
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
imp 2397 2404
imp 2405 89
imp 2406 89
imp 2390 2407
imp 2408 89
imp 2409 89
imp 1197 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
= 184 2371
imp 2419 89
all 2420
imp 2421 89
v n11
* 5 2423
s 2424
+ 2425 1
= 2426 1207
imp 2427 89
all 2428
imp 2429 89
+ 1212 2424
= 142 2431
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
imp 2430 2436
imp 2437 89
imp 1134 2438
imp 2422 2439
all 2440
all 2441
* 2025 5
s 2443
= 594 2444
imp 2445 89
all 2446
imp 2447 89
* 1 2444
+ 2449 127
= 17 2450
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
imp 2448 2455
imp 2456 89
imp 2457 89
imp 2442 2458
imp 2459 89
imp 2460 89
imp 1197 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
= 70 1450
imp 2470 89
all 2471
imp 2472 89
imp 434 2473
imp 2469 2474
v n12
* 5 2476
s 2477
+ 2478 1
= 2479 1207
imp 2480 89
all 2481
imp 2482 89
+ 1212 2477
= 142 2484
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
imp 2483 2489
imp 2490 89
imp 1134 2491
imp 1539 2492
all 2493
all 2494
imp 2495 1633
imp 2496 89
imp 2497 89
imp 1197 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
= 321 1546
imp 2507 89
all 2508
imp 2509 89
imp 411 2510
imp 2506 2511
all 2512
spec 1883 1 1904
spec 1882 438 2514
mp 843 2515 1904
spec 2513 142 2516
spec 2475 127 2517
mp 2418 2518 1904
imp 411 434
imp 2153 2520
spec 705 1 1904
spec 704 5 2522
spec 2521 127 2523
mp 254 2524 1904
mp 1976 2525 1904
mp 377 2519 2526
mp 734 2366 2527
spec 2521 17 2523
mp 254 2529 1904
mp 2153 2530 1904
subst 377 1 438 2528 2531
mp 2341 1904 2532
intro 2533
mp 254 1904 1904
intro 2535
intro 2536
mp 1074 1904 2537
intro 2538
dne 2539
mp 254 2534 2540
intro 2541
mp 843 1904 1904
intro 2543
intro 2544
mp 1074 1904 2545
intro 2546
dne 2547
mp 843 2542 2548
intro 2549
mp 1075 2550 1904
mp 89 1904 2551
intro 2552
gen 2553
mp 1077 2336 2554
intro 2555
dne 2556
intro 2557
dne 2558
intro 2559
intro 2560
gen 2561
intro 2562
intro 2563
intro 2564
gen 2565
gen 2566
gen 2567
gen 2568
mp 1903 2334 2569
intro 2570
imp 1737 1878
all 2572
imp 1880 2573
all 2574
imp 411 403
imp 1248 2576
all 2577
ind 1880
= 17 51
= 831 51
imp 2581 89
all 2582
imp 2583 89
spec 196 51 1904
mp 1696 1904 1904
intro 2586
intro 2587
mp 1701 1904 2588
intro 2589
dne 2590
subst 835 17 51 1904 2591
mp 2584 2585 2592
intro 2593
= 321 51
imp 2595 89
all 2596
imp 2597 89
spec 1093 17 1904
imp 1201 1629
all 2600
all 2601
imp 2602 1237
imp 2603 89
imp 2604 89
imp 1197 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 2613 770
spec 1250 5 1904
spec 2614 1 2615
mp 1248 2616 1904
subst 1877 1 51 2617 1904
mp 2598 2599 2618
mp 2580 2594 2619
intro 2620
dne 2621
intro 2622
intro 2623
gen 2624
mp 2578 2579 2625
imp 1787 89
all 2627
imp 1539 2083
all 2629
all 2630
imp 2631 1633
imp 2632 89
imp 2633 89
imp 1197 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
spec 1691 17 1904
spec 2645 5 2646
* 5 142
= 441 2648
imp 2649 89
all 2650
imp 2651 89
imp 2102 1966
imp 2652 2653
imp 2653 2652
imp 2655 89
imp 2654 2656
= 2337 69
imp 2658 89
all 2659
imp 2660 89
= 2337 17
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
= 2337 5
imp 2667 89
all 2668
imp 2669 89
imp 2666 2670
imp 2661 2671
imp 2671 2661
imp 2673 89
imp 2672 2674
imp 2675 89
imp 2356 2676
= 831 1450
imp 2678 89
all 2679
imp 2680 89
= 59 1546
imp 2682 89
all 2683
imp 2684 89
= 1 1450
imp 836 2686
imp 2685 2687
all 2688
imp 2689 89
imp 2681 2690
imp 2691 89
* 1450 1
= 2693 69
imp 2694 89
all 2695
imp 2696 89
= 2693 17
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
= 2693 5
imp 2703 89
all 2704
imp 2705 89
imp 2702 2706
imp 2697 2707
imp 2707 2697
imp 2709 89
imp 2708 2710
imp 2711 89
imp 2692 2712
all 2713
spec 1712 142 1904
spec 2714 1 2715
spec 2677 127 2716
mp 2067 2717 1904
mp 2654 1904 1904
intro 2719
intro 2720
mp 2657 2718 2721
intro 2722
dne 2723
= 573 1840
imp 2725 89
all 2726
imp 2727 89
+ 1845 142
= 17 2729
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
imp 2728 2734
imp 2735 89
imp 2736 89
imp 1837 2737
imp 2738 89
imp 2739 89
imp 1197 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
= 184 1546
imp 2749 89
all 2750
imp 2751 89
imp 2752 2083
all 2753
all 2754
* 1645 5
s 2756
= 573 2757
imp 2758 89
all 2759
imp 2760 89
* 1 2757
+ 2762 142
= 17 2763
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
imp 2761 2768
imp 2769 89
imp 2770 89
imp 2755 2771
imp 2772 89
imp 2773 89
imp 1197 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
= 184 2025
imp 2783 89
all 2784
imp 2785 89
imp 2786 2083
all 2787
all 2788
s 1645
* 2790 5
s 2791
= 594 2792
imp 2793 89
all 2794
imp 2795 89
* 1 2792
+ 2797 127
= 17 2798
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
imp 2796 2803
imp 2804 89
imp 2805 89
imp 2789 2806
imp 2807 89
imp 2808 89
imp 1197 2809
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
= 1 2648
imp 2817 2818
imp 2782 2819
= 573 2393
imp 2821 89
all 2822
imp 2823 89
+ 2398 142
= 17 2825
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
imp 2824 2830
imp 2831 89
imp 2832 89
imp 2390 2833
imp 2834 89
imp 2835 89
imp 1197 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
s 1579
= 184 2845
imp 2846 89
all 2847
imp 2848 89
imp 2849 2387
all 2850
all 2851
s 1830
* 2853 5
s 2854
= 594 2855
imp 2856 89
all 2857
imp 2858 89
* 1 2855
+ 2860 127
= 17 2861
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
imp 2859 2866
imp 2867 89
imp 2868 89
imp 2852 2869
imp 2870 89
imp 2871 89
imp 1197 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
= 1 1252
imp 2880 2881
imp 2844 2882
all 2883
imp 1741 2439
all 2885
all 2886
imp 2887 1812
imp 2888 89
imp 2889 89
imp 1197 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 1834 2439
all 2899
all 2900
imp 2901 1854
imp 2902 89
imp 2903 89
imp 1197 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
= 1 1202
imp 2912 2913
imp 2898 2914
all 2915
all 2916
spec 1872 127 1904
spec 2917 17 2918
spec 2884 1 2919
spec 2820 5 2920
mp 1787 2921 1904
mp 2748 2922 1904
subst 2670 5 1788 2923 1904
mp 2652 2724 2924
= 594 2757
imp 2926 89
all 2927
imp 2928 89
+ 2762 127
= 17 2930
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
imp 2929 2935
imp 2936 89
imp 2937 89
imp 2755 2938
imp 2939 89
imp 2940 89
imp 1197 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
= 2337 438
imp 2950 89
all 2951
imp 2952 89
imp 2670 2953
imp 2949 2954
spec 2955 1 1904
mp 1787 2956 1904
mp 2101 2957 1904
mp 1966 1904 2958
intro 2959
mp 2102 2925 2960
mp 1966 1904 2961
intro 2962
mp 1966 1904 1904
intro 2964
mp 1967 2963 2965
intro 2966
dne 2967
mp 1966 1904 2968
intro 2969
gen 2970
mp 2628 2647 2971
intro 2972
dne 2973
intro 2974
intro 2975
gen 2976
intro 2977
gen 2978
mp 2575 2626 2979
intro 2980
gen 2981
gen 2982
mp 1884 2571 2983
intro 2984
* 142 730
s 2986
+ 2987 1
= 2988 1840
imp 2989 89
all 2990
imp 2991 89
+ 1845 2986
= 17 2993
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
imp 2992 2998
imp 2999 89
imp 3000 89
imp 1837 3001
imp 3002 89
imp 3003 89
imp 1197 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
= 573 2792
imp 3013 89
all 3014
imp 3015 89
+ 2797 142
= 17 3017
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
imp 3016 3022
imp 3023 89
imp 3024 89
imp 2789 3025
imp 3026 89
imp 3027 89
imp 1197 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 2817 119
imp 3036 3037
= 573 2855
imp 3039 89
all 3040
imp 3041 89
+ 2860 142
= 17 3043
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
imp 3042 3048
imp 3049 89
imp 3050 89
imp 2852 3051
imp 3052 89
imp 3053 89
imp 1197 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 2880 119
imp 3062 3063
all 3064
imp 2887 1776
imp 3066 89
imp 3067 89
imp 1197 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 119
imp 2898 3077
all 3078
all 3079
spec 1828 127 1904
spec 3080 183 3081
spec 3065 1 3082
spec 3038 1866 3083
mp 1865 3084 1904
* 127 1450
s 3086
+ 3087 1
= 3088 2792
imp 3089 89
all 3090
imp 3091 89
+ 2797 3086
= 17 3093
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
imp 3092 3098
imp 3099 89
imp 3100 89
imp 2789 3101
imp 3102 89
imp 3103 89
imp 1197 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 2949 3112
imp 1539 2387
all 3114
all 3115
imp 3116 1633
imp 3117 89
imp 3118 89
imp 1197 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 1649 2387
all 3128
all 3129
* 127 1546
s 3131
+ 3132 1
= 3133 1658
imp 3134 89
all 3135
imp 3136 89
+ 1663 3131
= 17 3138
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
imp 3137 3143
imp 3144 89
imp 3145 89
imp 3130 3146
imp 3147 89
imp 3148 89
imp 1197 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
imp 3127 3157
all 3158
spec 1686 127 1904
spec 3159 17 3160
spec 3113 5 3161
mp 1823 3162 1904
mp 3012 3085 3163
intro 3164
intro 3165
gen 3166
gen 3167
gen 3168
gen 3169
mp 1873 2985 3170
intro 3171
imp 1865 119
imp 2748 3173
all 3174
all 3175
imp 1827 3176
all 3177
= 573 1184
imp 3179 89
all 3180
imp 3181 89
+ 1189 142
= 17 3183
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
imp 3182 3188
imp 3189 89
imp 3190 89
imp 2602 3191
imp 3192 89
imp 3193 89
imp 1197 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 2613 119
imp 3202 3203
all 3204
all 3205
ind 1827
imp 1201 1757
all 3208
all 3209
imp 3210 1237
imp 3211 89
imp 3212 89
imp 1197 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 770
spec 1250 17 1904
spec 3222 1 3223
mp 2613 3224 1904
refl 1
law 3226
subst 837 1 51 3225 3227
spec 3222 5 3223
mp 3202 3229 1904
subst 615 51 1 3228 3230
intro 3231
intro 3232
gen 3233
gen 3234
mp 3206 3207 3235
* 1 142
= 17 3237
imp 3238 89
imp 2949 3239
imp 3240 89
imp 3241 89
all 3242
= 594 2393
imp 3244 89
all 3245
imp 3246 89
+ 2398 127
= 17 3248
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
imp 3247 3253
imp 3254 89
imp 3255 89
imp 2390 3256
imp 3257 89
imp 3258 89
imp 1197 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
* 1 438
= 5 3268
imp 3269 89
imp 3267 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 2817 3275
imp 3130 1726
imp 3277 89
imp 3278 89
imp 1197 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
* 1 730
= 5 3288
imp 3289 89
imp 3076 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 3287 3295
all 3296
spec 1798 127 1904
spec 3297 17 3298
spec 3276 5 3299
mp 2748 3300 1904
= 17 3268
imp 3302 89
imp 3267 3303
imp 3304 89
imp 3305 89
all 3306
imp 2469 3290
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 2880 3312
imp 1649 2439
all 3314
all 3315
imp 3316 1726
imp 3317 89
imp 3318 89
imp 1197 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 1741 2492
all 3328
all 3329
imp 3330 1776
imp 3331 89
imp 3332 89
imp 1197 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
* 1 1450
= 5 3342
imp 3343 89
imp 3341 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
imp 3327 3349
all 3350
spec 1798 142 1904
spec 3351 127 3352
spec 3313 5 3353
mp 3036 3354 1904
= 127 17
= 142 1
* 17 730
= 3358 1
mp 3302 1904 1904
intro 3360
intro 3361
mp 3304 1904 3362
intro 3363
dne 3364
refl 17
law 3366
subst 315 17 3268 3365 3367
= 3358 3288
+ 574 1
= 3370 2444
imp 3371 89
all 3372
imp 3373 89
+ 2449 438
= 17 3375
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
imp 3374 3380
imp 3381 89
imp 3382 89
imp 2442 3383
imp 3384 89
imp 3385 89
imp 1197 3386
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
all 3392
imp 3393 89
imp 2469 615
imp 3394 3395
= 184 2423
imp 3397 89
all 3398
imp 3399 89
imp 3400 2492
all 3401
all 3402
* 2845 5
s 3404
= 573 3405
imp 3406 89
all 3407
imp 3408 89
* 1 3405
+ 3410 142
= 17 3411
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
imp 3409 3416
imp 3417 89
imp 3418 89
imp 3403 3419
imp 3420 89
imp 3421 89
imp 1197 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
= 594 3405
imp 3431 89
all 3432
imp 3433 89
+ 3410 127
= 17 3435
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
imp 3434 3440
imp 3441 89
imp 3442 89
imp 3403 3443
imp 3444 89
imp 3445 89
imp 1197 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 119
imp 3430 3455
all 3456
spec 3457 5 1904
spec 3396 1 3458
= 127 1252
imp 3460 89
imp 2844 3461
mp 2844 1904 1904
intro 3463
intro 3464
mp 3462 1904 3465
intro 3466
dne 3467
mp 2844 3459 3468
mp 3267 1904 1904
intro 3470
intro 3471
mp 3304 1904 3472
intro 3473
dne 3474
mp 3267 3469 3475
refl 1252
law 3477
subst 3369 5 1 3476 3478
subst 3359 3268 17 3368 3479
mp 3460 1904 1904
intro 3481
intro 3482
mp 3462 1904 3483
intro 3484
dne 3485
subst 3357 1252 17 3480 3486
mp 3356 1904 3487
intro 3488
gen 3489
mp 3307 3355 3490
intro 3491
dne 3492
mp 37 1904 3493
intro 3494
gen 3495
mp 3243 3301 3496
intro 3497
dne 3498
intro 3499
intro 3500
gen 3501
gen 3502
intro 3503
gen 3504
mp 3178 3236 3505
gen 3506
mp 1829 3172 3507
intro 3508
imp 3243 89
= 127 3268
imp 3511 89
imp 3267 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
* 574 17
s 3518
= 7 3519
imp 3520 89
all 3521
imp 3522 89
* 1 3519
+ 3524 5
= 127 3525
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
imp 3523 3530
imp 3531 89
imp 3532 89
all 3533
= 438 1127
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
imp 1125 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
all 3544
spec 1319 5 1904
spec 3545 1 3546
spec 1317 127 3547
= 142 3288
imp 3549 89
imp 2469 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
spec 3553 1 1904
= 142 1190
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
imp 1188 3561
imp 3562 89
= 730 1127
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
imp 1125 3568
imp 3569 89
= 730 2075
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
imp 2074 3575
imp 3576 89
imp 3570 3577
imp 2752 3578
all 3579
all 3580
= 184 2757
imp 3582 89
all 3583
imp 3584 89
+ 2762 17
= 142 3586
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
imp 3585 3591
imp 3592 89
imp 3593 89
imp 3581 3594
imp 3595 89
imp 3596 89
imp 3563 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
spec 3265 17 1904
* 51 17
s 3604
= 831 3605
imp 3606 89
all 3607
imp 3608 89
* 1 3605
+ 3610 51
= 127 3611
imp 3612 89
all 3613
imp 3614 89
imp 3615 89
imp 3609 3616
imp 3617 89
* 1205 142
s 3619
= 1744 3620
imp 3621 89
all 3622
imp 3623 89
* 1 3620
+ 3625 1742
= 438 3626
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
imp 3624 3631
imp 3632 89
imp 1603 3633
imp 1741 3634
all 3635
all 3636
imp 3637 3533
imp 3638 89
imp 3639 89
imp 3618 3640
imp 3641 89
spec 3600 5 1904
mp 3618 1904 1904
= 594 2025
imp 3645 89
all 3646
imp 3647 89
= 7 1347
imp 3649 89
all 3650
imp 3651 89
* 1 1347
+ 3653 5
= 730 3654
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
imp 3652 3659
imp 3660 89
* 943 438
s 3662
= 2070 3663
imp 3664 89
all 3665
imp 3666 89
* 1 3663
+ 3668 2068
= 730 3669
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
imp 3667 3674
imp 3675 89
imp 3661 3676
imp 3648 3677
* 1205 730
s 3679
= 2374 3680
imp 3681 89
all 3682
imp 3683 89
* 1 3680
+ 3685 2372
= 1450 3686
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
imp 3684 3691
imp 3692 89
imp 1459 3693
imp 2849 3694
all 3695
spec 3696 5 1904
spec 3678 1 3697
+ 1450 1
= 3699 1830
imp 3700 89
all 3701
imp 3702 89
= 594 1546
imp 3704 89
all 3705
imp 3706 89
+ 1546 1
= 3708 5
imp 3709 89
all 3710
imp 3711 89
= 594 5
imp 3713 89
all 3714
imp 3715 89
imp 3712 3716
imp 3707 3717
= 573 17
imp 3719 89
all 3720
imp 3721 89
= 573 5
imp 3723 89
all 3724
imp 3725 89
imp 123 3726
imp 3722 3727
all 3728
spec 140 6 1904
spec 3729 730 3730
spec 3718 1645 3731
mp 1741 3732 1904
spec 117 730 1904
mp 3703 3733 3734
mp 1834 3698 3735
mp 1603 3736 1904
intro 3737
intro 3738
gen 3739
gen 3740
mp 3637 1904 3741
mp 3532 3742 1904
intro 3743
mp 3639 3644 3744
intro 3745
mp 3642 3643 3746
intro 3747
mp 3602 3603 3748
intro 3749
mp 3267 1904 3750
* 1838 17
s 3752
= 1204 3753
imp 3754 89
all 3755
imp 3756 89
* 1 3753
+ 3758 1202
= 127 3759
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
imp 3757 3764
imp 3765 89
= 573 3753
imp 3767 89
all 3768
imp 3769 89
+ 3758 142
= 127 3771
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
imp 3770 3776
imp 3777 89
* 2790 127
s 3779
= 3370 3780
imp 3781 89
all 3782
imp 3783 89
* 1 3780
+ 3785 438
= 142 3786
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
imp 3784 3791
imp 3792 89
= 7 3780
imp 3794 89
all 3795
imp 3796 89
+ 3785 5
= 142 3798
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
imp 3797 3803
imp 3804 89
imp 3805 3357
imp 3793 3806
* 2853 142
s 3808
= 184 3809
imp 3810 89
all 3811
imp 3812 89
* 1 3809
+ 3814 17
= 438 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 3813 3820
imp 3821 89
= 7 3809
imp 3823 89
all 3824
imp 3825 89
+ 3814 5
= 438 3827
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
imp 3826 3832
imp 3833 89
imp 3834 119
imp 3822 3835
all 3836
= 184 1347
imp 3838 89
all 3839
imp 3840 89
+ 3653 17
= 730 3842
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
imp 3841 3847
imp 3848 89
imp 3661 119
imp 3849 3850
all 3851
all 3852
= 1450 1156
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
imp 1154 3858
imp 3859 89
= 1450 1168
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
imp 1167 3865
imp 3866 89
imp 3867 119
imp 3860 3868
all 3869
all 3870
all 3871
spec 1181 17 1904
spec 3872 5 3873
spec 3853 572 3874
spec 3837 127 3875
spec 3807 3268 3876
mp 3778 3877 1904
= 3370 574
imp 3879 89
all 3880
imp 3881 89
= 2391 1645
imp 3883 89
all 3884
imp 3885 89
* 1645 127
s 3887
= 7 3888
imp 3889 89
all 3890
imp 3891 89
* 1 3888
+ 3893 5
= 142 3894
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
imp 3892 3899
imp 3900 89
= 1616 3780
imp 3902 89
all 3903
imp 3904 89
+ 3785 1614
= 142 3906
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
imp 3905 3911
imp 3912 89
imp 3901 3913
imp 3886 3914
imp 1834 3634
all 3916
spec 3917 142 1904
spec 3915 1 3918
spec 107 572 1904
mp 3882 3919 3920
mp 3532 3921 1904
mp 3766 3878 3922
mp 3511 3751 3923
intro 3924
mp 3514 3556 3925
intro 3926
mp 3555 1904 3927
intro 3928
gen 3929
mp 3534 3548 3930
intro 3931
dne 3932
intro 3933
mp 1725 1904 1904
intro 3935
intro 3936
mp 1727 1904 3937
intro 3938
dne 3939
mp 1725 3934 3940
intro 3941
mp 1652 1904 1904
intro 3943
intro 3944
mp 1727 1904 3945
intro 3946
dne 3947
mp 1652 3942 3948
intro 3949
mp 1728 1904 1904
intro 3951
intro 3952
mp 1730 1904 3953
intro 3954
dne 3955
mp 1728 3950 3956
intro 3957
mp 1197 1904 1904
intro 3959
intro 3960
mp 1730 1904 3961
intro 3962
dne 3963
mp 1197 3958 3964
intro 3965
mp 1731 3966 1904
mp 3517 1904 3967
intro 3968
gen 3969
mp 1733 1904 3970
intro 3971
dne 3972
mp 3510 1904 3973
intro 3974
gen 3975
mp 1736 1904 3976
intro 3977
dne 3978
intro 3979
gen 3980
gen 3981
gen 3982
mp 1799 3509 3983
intro 3984
imp 797 411
imp 411 797
imp 3987 89
imp 3986 3988
imp 377 802
all 3990
= 59 161
imp 3992 89
all 3993
imp 3994 89
imp 3995 254
imp 254 3995
imp 3997 89
imp 3996 3998
imp 3999 89
imp 2133 4000
all 4001
spec 828 5 1904
spec 4002 1 4003
spec 826 17 4004
mp 1892 1904 1904
intro 4006
intro 4007
mp 1894 1904 4008
intro 4009
dne 4010
spec 1891 1 4011
mp 377 4012 1904
mp 836 4013 1904
subst 377 1 127 4014 1904
mp 499 1904 4015
intro 4016
dne 4017
intro 4018
intro 4019
gen 4020
mp 3991 4005 4021
mp 3986 1904 1904
intro 4023
intro 4024
mp 3989 4022 4025
intro 4026
dne 4027
mp 797 4028 1904
intro 4029
intro 4030
mp 1705 1904 4031
mp 1706 4032 2326
intro 4033
intro 4034
gen 4035
gen 4036
gen 4037
mp 1713 3985 4038
intro 4039
imp 1737 89
all 4041
imp 4042 89
imp 1690 4043
all 4044
imp 1248 89
all 4046
imp 4047 89
ind 1690
spec 4046 51 1904
spec 1282 1 1904
mp 1282 4050 4051
intro 4052
mp 4048 4049 4053
imp 1865 89
all 4055
imp 4056 89
spec 4055 2283 1904
* 127 730
s 4059
+ 4060 1
= 4061 1840
imp 4062 89
all 4063
imp 4064 89
+ 1845 4059
= 17 4066
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
imp 4065 4071
imp 4072 89
imp 4073 89
imp 1837 4074
imp 4075 89
imp 4076 89
imp 1197 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 1787 4085
imp 1649 2083
all 4087
all 4088
= 3088 1658
imp 4090 89
all 4091
imp 4092 89
+ 1663 3086
= 17 4094
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
imp 4093 4099
imp 4100 89
imp 4101 89
imp 4089 4102
imp 4103 89
imp 4104 89
imp 1197 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 2642 4113
all 4114
spec 1686 17 1904
spec 4115 5 4116
spec 4086 1 4117
mp 1644 4118 1904
mp 1683 4058 4119
intro 4120
mp 4057 1904 4121
intro 4122
gen 4123
mp 1689 1904 4124
intro 4125
dne 4126
intro 4127
gen 4128
mp 4045 4054 4129
gen 4130
mp 1692 4040 4131
intro 4132
* 438 1450
s 4134
+ 4135 1
= 4136 2792
imp 4137 89
all 4138
imp 4139 89
+ 2797 4134
= 17 4141
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
imp 4140 4146
imp 4147 89
imp 4148 89
imp 2789 4149
imp 4150 89
imp 4151 89
imp 1197 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
= 7 1344
imp 4161 89
all 4162
imp 4163 89
* 1 1344
+ 4165 5
= 730 4166
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
imp 4164 4171
imp 4172 89
imp 4173 1134
imp 2786 4174
all 4175
all 4176
imp 4177 89
imp 4148 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
all 4184
imp 1459 1134
imp 2849 4186
all 4187
all 4188
imp 4189 89
imp 2868 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
= 1579 1548
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
imp 1545 4203
imp 4204 89
imp 4205 1134
imp 1539 4206
all 4207
all 4208
imp 4209 89
imp 1535 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
all 4218
all 4219
spec 1571 5 1904
spec 4220 1 4221
spec 1569 277 4222
spec 4198 749 4223
* 730 1546
s 4225
+ 4226 1
= 4227 2855
imp 4228 89
all 4229
imp 4230 89
+ 2860 4225
= 17 4232
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
imp 4231 4237
imp 4238 89
imp 4239 89
imp 2852 4240
imp 4241 89
imp 4242 89
imp 1197 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
s 2371
= 184 4252
imp 4253 89
all 4254
imp 4255 89
imp 4256 2439
all 4257
all 4258
* 1450 1579
s 4260
+ 4261 1
s 2025
* 4263 5
s 4264
= 4262 4265
imp 4266 89
all 4267
imp 4268 89
* 1 4265
+ 4270 4260
= 17 4271
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
imp 4269 4276
imp 4277 89
imp 4278 89
imp 4259 4279
imp 4280 89
imp 4281 89
imp 1197 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
= 127 1190
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
imp 1188 4295
imp 4296 89
= 438 2379
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
imp 2378 4302
imp 4303 89
imp 3541 4304
imp 2849 4305
all 4306
all 4307
= 127 4232
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
imp 4231 4313
imp 4314 89
imp 4315 89
imp 4308 4316
imp 4317 89
imp 4318 89
imp 4297 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
spec 4288 5 1904
spec 4322 1 1904
* 51 127
s 4327
= 831 4328
imp 4329 89
all 4330
imp 4331 89
* 1 4328
+ 4333 51
= 142 4334
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
imp 4332 4339
imp 4340 89
= 265 1645
imp 4342 89
all 4343
imp 4344 89
= 265 1830
imp 4346 89
all 4347
imp 4348 89
* 51 142
s 4350
= 7 4351
imp 4352 89
all 4353
imp 4354 89
* 1 4351
+ 4356 5
= 438 4357
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
imp 4355 4362
imp 4363 89
= 7 3605
imp 4365 89
all 4366
imp 4367 89
+ 3610 5
= 127 4369
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
imp 4368 4374
imp 4375 89
imp 4364 4376
imp 4349 4377
spec 4176 0 1904
spec 4378 51 4379
spec 275 438 1904
mp 4345 4380 4381
mp 4341 4382 1904
mp 1197 1904 4383
= 5 1450
imp 4385 89
* 1205 438
s 4387
= 2070 4388
imp 4389 89
all 4390
imp 4391 89
* 1 4388
+ 4393 2068
= 730 4394
imp 4395 89
all 4396
imp 4397 89
imp 4398 89
imp 4392 4399
imp 4400 89
+ 1205 1
= 4402 2025
imp 4403 89
all 4404
imp 4405 89
= 944 2845
imp 4407 89
all 4408
imp 4409 89
* 943 730
s 4411
= 7 4412
imp 4413 89
all 4414
imp 4415 89
* 1 4412
+ 4417 5
= 1450 4418
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
imp 4416 4423
imp 4424 89
* 943 142
s 4426
= 7 4427
imp 4428 89
all 4429
imp 4430 89
* 1 4427
+ 4432 5
= 438 4433
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
imp 4431 4438
imp 4439 89
imp 4425 4440
imp 4410 4441
* 1 1546
imp 1555 4173
imp 4256 4444
all 4445
spec 4446 6 1904
spec 4442 4443 4447
= 944 6
imp 4449 89
all 4450
imp 4451 89
imp 3716 4452
spec 190 6 1904
spec 4453 1450 4454
mp 2752 4455 1904
mp 4406 4448 4456
= 594 1579
imp 4458 89
all 4459
imp 4460 89
* 277 730
s 4462
= 7 4463
imp 4464 89
all 4465
imp 4466 89
* 1 4463
+ 4468 5
= 1450 4469
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
imp 4467 4474
imp 4475 89
= 2374 4412
imp 4477 89
all 4478
imp 4479 89
+ 4417 2372
= 1450 4481
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
imp 4480 4486
imp 4487 89
imp 4476 4488
imp 4461 4489
* 1205 1450
s 4491
= 2426 4492
imp 4493 89
all 4494
imp 4495 89
* 1 4492
+ 4497 2424
= 1546 4498
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
imp 4496 4503
imp 4504 89
imp 1555 4505
imp 2422 4506
all 4507
spec 4508 5 1904
spec 4490 1 4509
mp 2752 4510 1904
all 4446
s 2423
= 184 4513
imp 4514 89
all 4515
imp 4516 89
imp 4517 1589
all 4518
all 4519
= 594 2845
imp 4521 89
all 4522
imp 4523 89
imp 1175 4476
imp 4524 4525
imp 4520 4526
s 2476
= 184 4528
imp 4529 89
all 4530
imp 4531 89
* 183 1579
s 4533
= 7 4534
imp 4535 89
all 4536
imp 4537 89
* 1 4534
+ 4539 5
= 2371 4540
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
imp 4538 4545
imp 4546 89
imp 4547 1555
imp 4532 4548
all 4549
all 4550
imp 4173 1555
imp 4256 4552
imp 4551 4553
all 4554
* 183 2371
s 4556
= 7 4557
imp 4558 89
all 4559
imp 4560 89
* 1 4557
+ 4562 5
= 2423 4563
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
imp 4561 4568
imp 4569 89
imp 4570 1588
imp 1443 4571
all 4572
all 4573
imp 1459 1588
imp 1596 4575
imp 4574 4576
all 4577
all 4578
* 183 2423
s 4580
= 7 4581
imp 4582 89
all 4583
imp 4584 89
* 1 4581
+ 4586 5
= 2476 4587
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
imp 4585 4592
imp 4593 89
= 2371 1452
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
imp 1449 4599
imp 4600 89
imp 4594 4601
imp 1443 4602
all 4603
all 4604
= 1546 1500
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
imp 1498 4610
imp 4611 89
imp 4612 4547
imp 1596 4613
imp 4605 4614
all 4615
all 4616
all 4617
* 183 2476
s 4619
= 7 4620
imp 4621 89
all 4622
imp 4623 89
v n13
* 1 4620
+ 4626 5
= 4625 4627
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
imp 4624 4632
imp 4633 89
imp 4634 1459
imp 1443 4635
all 4636
all 4637
imp 1603 4570
imp 1596 4639
imp 4638 4640
all 4641
all 4642
all 4643
all 4644
v n14
= 4646 1581
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
imp 1578 4651
imp 4652 89
imp 4653 1459
imp 1443 4654
all 4655
all 4656
= 2476 1452
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
imp 1449 4662
imp 4663 89
imp 1603 4664
imp 1596 4665
imp 4657 4666
all 4667
all 4668
all 4669
all 4670
all 4671
spec 1612 438 1904
spec 4672 142 4673
spec 4645 127 4674
spec 4618 17 4675
spec 4579 1830 4676
spec 4555 5 4677
spec 4527 1 4678
mp 4512 4679 1904
mp 2786 4680 1904
mp 1134 4681 1904
mp 4173 4511 4682
mp 4401 4457 4683
intro 4684
= 25 1546
imp 4686 89
all 4687
imp 4688 89
imp 616 3716
imp 136 4690
spec 225 5 1904
spec 4691 1450 4692
= 594 6
imp 4694 89
all 4695
imp 4696 89
imp 4697 136
spec 368 5 1904
spec 4698 1450 4699
mp 2786 4700 1904
mp 4689 4693 4701
mp 4386 4702 1904
mp 2752 4685 4703
mp 2082 1904 4704
intro 4705
* 17 2371
s 4707
+ 4708 1
s 6
* 4710 142
s 4711
= 4709 4712
imp 4713 89
all 4714
imp 4715 89
* 1 4712
+ 4717 4707
= 438 4718
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
imp 4716 4723
imp 4724 89
subst 340 5 1450 1904 2172
s 2845
* 4727 142
s 4728
= 2374 4729
imp 4730 89
all 4731
imp 4732 89
* 1 4729
+ 4734 2372
= 438 4735
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
imp 4733 4740
imp 4741 89
* 2025 127
s 4743
= 7 4744
imp 4745 89
all 4746
imp 4747 89
* 1 4744
+ 4749 5
= 142 4750
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
imp 4748 4755
imp 4756 89
= 1912 4744
imp 4758 89
all 4759
imp 4760 89
+ 4749 1450
= 142 4762
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
imp 4761 4767
imp 4768 89
* 2845 142
s 4770
= 2026 4771
imp 4772 89
all 4773
imp 4774 89
* 1 4771
+ 4776 1546
= 438 4777
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
imp 4775 4782
imp 4783 89
= 7 4771
imp 4785 89
all 4786
imp 4787 89
+ 4776 5
= 438 4789
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
imp 4788 4794
imp 4795 89
= 1450 1
imp 4796 4797
imp 4784 4798
* 4252 438
s 4800
= 184 4801
imp 4802 89
all 4803
imp 4804 89
* 1 4801
+ 4806 17
= 730 4807
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
imp 4805 4812
imp 4813 89
= 7 4801
imp 4815 89
all 4816
imp 4817 89
+ 4806 5
= 730 4819
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
imp 4818 4824
imp 4825 89
imp 4826 119
imp 4814 4827
all 4828
= 184 4463
imp 4830 89
all 4831
imp 4832 89
+ 4468 17
= 1450 4834
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
imp 4833 4839
imp 4840 89
imp 4476 119
imp 4841 4842
all 4843
all 4844
= 1546 1156
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
imp 1154 4850
imp 4851 89
= 1546 1168
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
imp 1167 4857
imp 4858 89
imp 4859 119
imp 4852 4860
all 4861
all 4862
all 4863
spec 1181 127 1904
spec 4864 17 4865
spec 4845 1450 4866
spec 4829 730 4867
spec 4799 1 4868
* 2025 438
s 4870
= 1912 4871
imp 4872 89
all 4873
imp 4874 89
* 1 4871
+ 4876 1450
= 730 4877
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
imp 4875 4882
imp 4883 89
= 2026 2025
imp 4885 89
all 4886
imp 4887 89
+ 2845 1
= 4889 2845
imp 4890 89
all 4891
imp 4892 89
* 2845 730
s 4894
= 7 4895
imp 4896 89
all 4897
imp 4898 89
* 1 4895
+ 4900 5
= 1450 4901
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
imp 4899 4906
imp 4907 89
imp 4908 4796
imp 4893 4909
spec 4446 1450 1904
spec 4910 730 4911
spec 107 1830 1904
mp 4888 4912 4913
mp 4884 4914 1904
mp 4769 4869 4915
= 184 1380
imp 4917 89
all 4918
imp 4919 89
* 1 1380
+ 4921 17
= 438 4922
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
imp 4920 4927
imp 4928 89
subst 4929 5 1450 1904 1904
mp 4757 4916 4930
subst 4742 730 1 4931 1904
subst 4725 1450 5 4726 4932
mp 2082 1904 4933
intro 4934
mp 4386 4706 4935
intro 4936
dne 4937
intro 4938
intro 4939
gen 4940
gen 4941
mp 2789 1904 4942
mp 4148 4943 1904
intro 4944
mp 4151 4384 4945
intro 4946
mp 4154 4326 4947
intro 4948
mp 4324 4325 4949
intro 4950
intro 4951
mp 4177 1904 1904
intro 4953
intro 4954
mp 4179 1904 4955
intro 4956
dne 4957
mp 4177 4952 4958
intro 4959
mp 4148 1904 1904
intro 4961
intro 4962
mp 4179 1904 4963
intro 4964
dne 4965
mp 4148 4960 4966
intro 4967
mp 4180 4968 1904
mp 4290 1904 4969
intro 4970
gen 4971
mp 4182 1904 4972
intro 4973
dne 4974
mp 4251 1904 4975
intro 4976
gen 4977
mp 4185 4224 4978
intro 4979
dne 4980
intro 4981
mp 1535 1904 1904
intro 4983
intro 4984
mp 1634 1904 4985
intro 4986
dne 4987
mp 1535 4982 4988
intro 4989
mp 1632 1904 1904
intro 4991
intro 4992
mp 1634 1904 4993
intro 4994
dne 4995
mp 1632 4990 4996
intro 4997
mp 1635 1904 1904
intro 4999
intro 5000
mp 1637 1904 5001
intro 5002
dne 5003
mp 1635 4998 5004
intro 5005
mp 1637 1904 3961
intro 5007
dne 5008
mp 1197 5006 5009
intro 5010
mp 1638 5011 1904
mp 4160 1904 5012
intro 5013
gen 5014
mp 1640 1904 5015
intro 5016
dne 5017
mp 3012 1904 5018
intro 5019
gen 5020
mp 1643 1904 5021
intro 5022
dne 5023
intro 5024
gen 5025
gen 5026
gen 5027
mp 1687 4133 5028
intro 5029
* 277 1450
s 5031
= 7 5032
imp 5033 89
all 5034
imp 5035 89
* 1 5032
+ 5037 5
= 1546 5038
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
imp 5036 5043
imp 5044 89
imp 5045 89
all 5046
imp 1588 89
all 5048
imp 5049 89
= 2371 1127
imp 5051 89
all 5052
imp 5053 89
imp 5054 89
imp 1125 5055
imp 5056 89
imp 5057 89
all 5058
imp 5059 89
all 5060
spec 1319 730 1904
spec 5061 438 5062
spec 5050 5 5063
= 184 5032
imp 5065 89
all 5066
imp 5067 89
+ 5037 17
= 1546 5069
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
imp 5068 5074
imp 5075 89
* 572 1546
s 5077
= 7 5078
imp 5079 89
all 5080
imp 5081 89
* 1 5078
+ 5083 5
= 1579 5084
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
imp 5082 5089
imp 5090 89
* 572 730
s 5092
= 184 5093
imp 5094 89
all 5095
imp 5096 89
* 1 5093
+ 5098 17
= 1450 5099
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
imp 5097 5104
imp 5105 89
= 7 5093
imp 5107 89
all 5108
imp 5109 89
+ 5098 5
= 1450 5111
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
imp 5110 5116
imp 5117 89
imp 5118 119
imp 5106 5119
* 574 1450
s 5121
= 184 5122
imp 5123 89
all 5124
imp 5125 89
* 1 5122
+ 5127 17
= 1546 5128
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
imp 5126 5133
imp 5134 89
= 7 5122
imp 5136 89
all 5137
imp 5138 89
+ 5127 5
= 1546 5140
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
imp 5139 5145
imp 5146 89
imp 5147 119
imp 5135 5148
all 5149
* 277 1546
s 5151
= 184 5152
imp 5153 89
all 5154
imp 5155 89
* 1 5152
+ 5157 17
= 1579 5158
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
imp 5156 5163
imp 5164 89
= 7 5152
imp 5166 89
all 5167
imp 5168 89
+ 5157 5
= 1579 5170
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
imp 5169 5175
imp 5176 89
imp 5177 119
imp 5165 5178
all 5179
all 5180
= 2371 1156
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
imp 1154 5186
imp 5187 89
= 2371 1168
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
imp 1167 5193
imp 5194 89
imp 5195 119
imp 5188 5196
all 5197
all 5198
all 5199
spec 1181 438 1904
spec 5200 142 5201
spec 5181 17 5202
spec 5150 1 5203
spec 5120 5 5204
= 594 142
imp 5206 89
all 5207
imp 5208 89
= 573 438
imp 5210 89
all 5211
imp 5212 89
imp 5091 5118
imp 5213 5214
imp 1539 4548
all 5216
spec 5217 17 1904
spec 5215 1 5218
mp 5209 5219 1904
mp 5045 5220 1904
mp 3661 5205 5221
mp 3849 5222 1904
subst 5091 1 5 5223 1904
mp 5076 1904 5224
intro 5225
gen 5226
mp 5047 5064 5227
intro 5228
dne 5229
intro 5230
intro 5231
intro 5232
gen 5233
gen 5234
gen 5235
gen 5236
gen 5237
gen 5238
gen 5239
mp 1613 5030 5240
intro 5241
imp 1339 254
imp 269 5243
all 5244
+ 438 17
+ 5246 1
= 5247 5
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
imp 5245 5252
imp 5253 89
imp 5254 89
imp 269 5255
imp 5256 89
imp 5257 89
all 5258
+ 730 127
+ 5260 1
= 5261 5
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
imp 1298 5266
imp 5267 89
imp 5268 89
imp 269 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
spec 1308 128 1904
spec 5274 5 5275
imp 1588 1134
imp 1741 5277
all 5278
all 5279
imp 5280 89
imp 1811 5281
imp 5282 89
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
all 5287
imp 5288 89
imp 1555 1507
imp 1539 5290
all 5291
all 5292
imp 5293 89
all 5294
+ 438 1
= 5296 5
imp 5297 89
all 5298
imp 5299 89
imp 1908 254
imp 269 5301
all 5302
+ 730 1
= 5304 5
imp 5305 89
all 5306
imp 5307 89
imp 1588 1507
imp 1741 5309
all 5310
all 5311
imp 5312 89
all 5313
imp 5314 89
imp 5308 5315
imp 5303 5316
imp 269 5317
= 3699 5
imp 5319 89
all 5320
imp 5321 89
imp 4547 1507
imp 1443 5323
all 5324
all 5325
imp 5326 89
all 5327
imp 5328 89
imp 5322 5329
imp 1298 5330
imp 269 5331
all 5332
= 2423 1452
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
imp 1449 5338
imp 5339 89
imp 5340 1507
imp 1443 5341
all 5342
all 5343
imp 5344 89
all 5345
imp 5346 89
imp 3712 5347
imp 1298 5348
imp 269 5349
all 5350
all 5351
spec 1520 142 1904
spec 5352 127 5353
spec 5333 17 5354
spec 5318 1 5355
mp 269 5356 1904
mp 5245 5357 1904
= 5296 5246
imp 5359 89
all 5360
imp 5361 89
= 5304 5260
imp 5363 89
all 5364
imp 5365 89
imp 5265 5308
imp 5366 5367
= 3699 17
imp 5369 89
all 5370
imp 5371 89
imp 123 5322
imp 5372 5373
all 5374
+ 142 5
spec 140 142 1904
spec 5375 5376 5377
spec 5368 1 5378
= 5376 5376
spec 5360 5 1904
refl 5376
law 5382
mp 5380 5381 5383
intro 5384
mp 5362 5379 5385
mp 5251 5386 1904
mp 5300 5358 5387
= 3370 2757
imp 5389 89
all 5390
imp 5391 89
+ 2762 438
= 17 5393
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
imp 5392 5398
imp 5399 89
imp 4547 1134
imp 2752 5401
all 5402
all 5403
imp 5404 89
imp 5400 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
* 574 127
s 5414
= 573 5415
imp 5416 89
all 5417
imp 5418 89
* 1 5415
+ 5420 142
= 5 5421
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
imp 5419 5426
imp 5427 89
= 142 4166
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
imp 4164 5433
imp 5434 89
= 127 4166
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
imp 4164 5440
imp 5441 89
imp 5435 5442
imp 1741 5443
all 5444
all 5445
imp 5446 89
imp 5428 5447
imp 5448 89
imp 5449 89
all 5450
imp 1908 373
imp 269 5452
all 5453
= 8 730
imp 5455 89
all 5456
imp 5457 89
imp 5458 377
imp 269 5459
all 5460
* 1645 142
s 5462
= 184 5463
imp 5464 89
all 5465
imp 5466 89
* 1 5463
+ 5468 17
= 5 5469
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
imp 5467 5474
imp 5475 89
= 438 1452
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
imp 1449 5481
imp 5482 89
imp 5483 1466
imp 2752 5484
all 5485
all 5486
imp 5487 89
imp 5476 5488
imp 5489 89
imp 5490 89
all 5491
imp 5492 89
imp 1295 5493
imp 5461 5494
imp 320 5495
imp 1295 512
imp 269 5497
all 5498
= 5 3842
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
imp 3841 5504
imp 5505 89
= 730 1548
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
imp 1545 5511
imp 5512 89
= 127 1548
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
imp 1545 5518
imp 5519 89
imp 5513 5520
imp 1443 5521
all 5522
all 5523
imp 5524 89
imp 5506 5525
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
imp 1339 5530
imp 5499 5531
imp 658 5532
all 5533
spec 1482 1 1904
spec 1481 5 5535
spec 5534 127 5536
spec 5496 17 5537
mp 345 5538 1904
mp 5454 5539 1904
= 5261 17
imp 5541 89
all 5542
imp 5543 89
= 128 5260
imp 5545 89
all 5546
imp 5547 89
+ 1450 142
= 143 5549
imp 5550 89
all 5551
imp 5552 89
+ 5549 1
= 5554 5
imp 5555 89
all 5556
imp 5557 89
imp 5558 1492
imp 5553 5559
= 5296 17
imp 5561 89
all 5562
imp 5563 89
imp 123 5300
imp 5564 5565
all 5566
spec 140 17 1904
spec 5567 5246 5568
spec 5560 5 5569
+ 17 438
= 5571 5246
spec 5546 438 1904
+ 1 127
= 128 5574
spec 15 17 1904
spec 5575 438 5576
mp 5572 5573 5577
intro 5578
mp 5548 5570 5579
mp 5544 5580 1904
mp 132 5540 5581
imp 4570 1134
imp 2370 5583
all 5584
all 5585
imp 5586 89
imp 2406 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
spec 5593 1 1904
imp 1588 5442
imp 1741 5597
all 5598
all 5599
imp 5600 89
imp 5428 5601
imp 5602 89
spec 5408 17 1904
mp 5428 1904 1904
= 438 4469
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
imp 4467 5610
imp 5611 89
= 142 4469
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
imp 4467 5617
imp 5618 89
imp 5612 5619
imp 3707 5620
= 438 1548
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
imp 1545 5626
imp 5627 89
imp 5513 5628
imp 2370 5629
all 5630
spec 5631 5 1904
spec 5621 1 5632
mp 1741 5633 1904
* 277 1579
s 5635
= 7 5636
imp 5637 89
all 5638
imp 5639 89
* 1 5636
+ 5641 5
= 2371 5642
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
imp 5640 5647
imp 5648 89
imp 5649 5612
imp 3707 5650
imp 4570 5513
imp 2370 5652
all 5653
spec 5654 5 1904
spec 5651 1 5655
mp 1741 5656 1904
mp 1588 5657 1904
mp 5435 5634 5658
intro 5659
intro 5660
gen 5661
gen 5662
mp 5600 5605 5663
intro 5664
mp 5603 5604 5665
intro 5666
mp 5410 5596 5667
intro 5668
intro 5669
mp 5446 1904 1904
intro 5671
intro 5672
mp 5448 1904 5673
intro 5674
dne 5675
mp 5446 5670 5676
intro 5677
intro 5605
intro 5679
mp 5448 1904 5680
intro 5681
dne 5682
mp 5428 5678 5683
intro 5684
mp 5449 5685 1904
mp 5595 1904 5686
intro 5687
gen 5688
mp 5451 5582 5689
intro 5690
dne 5691
mp 5413 1904 5692
intro 5693
gen 5694
mp 5295 5388 5695
intro 5696
dne 5697
intro 5698
mp 5251 1904 1904
intro 5700
intro 5701
mp 5253 1904 5702
intro 5703
dne 5704
mp 5251 5699 5705
intro 5706
mp 5245 1904 1904
intro 5708
intro 5709
mp 5253 1904 5710
intro 5711
dne 5712
mp 5245 5707 5713
intro 5714
mp 5254 1904 1904
intro 5716
intro 5717
mp 5256 1904 5718
intro 5719
dne 5720
mp 5254 5715 5721
intro 5722
mp 5256 1904 2211
intro 5724
dne 5725
mp 269 5723 5726
intro 5727
mp 5257 5728 1904
mp 5289 1904 5729
intro 5730
gen 5731
mp 5259 5276 5732
intro 5733
dne 5734
gen 5735
gen 5736
gen 5737
gen 5738
mp 1572 5242 5739
intro 5740
imp 1555 5442
imp 662 5742
all 5743
all 5744
imp 5745 89
all 5746
imp 5747 89
imp 1295 5748
all 5749
= 25 17
imp 5751 89
all 5752
imp 5753 89
spec 5749 5 1904
spec 107 5 1904
mp 5754 5755 5756
intro 5757
= 184 572
imp 5759 89
all 5760
imp 5761 89
imp 5762 5742
all 5763
all 5764
imp 5765 89
all 5766
imp 5767 89
imp 299 5768
imp 5749 5769
all 5770
= 2 17
imp 5772 89
all 5773
imp 5774 89
imp 1201 1508
all 5776
all 5777
imp 5778 89
all 5779
imp 5780 89
imp 5775 5781
ind 5749
= 0 1127
imp 5784 89
all 5785
imp 5786 89
imp 5787 89
imp 1125 5788
imp 5789 89
imp 4173 5790
imp 1201 5791
all 5792
all 5793
spec 5779 0 1904
= 184 17
imp 5796 89
all 5797
imp 5798 89
spec 196 5 1904
= 594 0
imp 5801 89
all 5802
imp 5803 89
imp 112 3716
imp 5804 5805
spec 3729 0 3730
spec 5806 5 5807
mp 1201 5808 1904
spec 112 5 1904
mp 5775 5809 5810
mp 5799 5800 5811
intro 5812
dne 5813
intro 5814
intro 5815
gen 5816
gen 5817
mp 5794 5795 5818
intro 5819
intro 5820
mp 5782 5783 5821
mp 1295 1904 1904
= 184 574
imp 5824 89
all 5825
imp 5826 89
imp 1588 1466
imp 5827 5828
all 5829
all 5830
imp 5831 89
all 5832
imp 5833 89
imp 4476 89
all 5835
imp 1555 89
all 5837
imp 5838 89
= 1579 1127
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
imp 1125 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
all 5849
spec 1319 438 1904
spec 5850 142 5851
spec 5839 5 5852
imp 4547 5520
imp 1649 5854
all 5855
all 5856
imp 5857 89
all 5858
imp 5859 89
* 572 438
s 5861
= 184 5862
imp 5863 89
all 5864
imp 5865 89
* 1 5862
+ 5867 17
= 5 5868
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
imp 5866 5873
imp 5874 89
imp 5628 5520
imp 1539 5876
all 5877
all 5878
imp 5879 89
imp 5875 5880
imp 5881 89
imp 5882 89
all 5883
= 265 438
imp 5885 89
all 5886
imp 5887 89
imp 1908 734
imp 269 5889
all 5890
* 574 730
s 5892
= 184 5893
imp 5894 89
all 5895
imp 5896 89
* 1 5893
+ 5898 17
= 5 5899
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
imp 5897 5904
imp 5905 89
= 730 1581
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
imp 1578 5911
imp 5912 89
= 127 1581
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
imp 1578 5918
imp 5919 89
imp 5913 5920
imp 1741 5921
all 5922
all 5923
imp 5924 89
imp 5906 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 1908 5930
imp 5891 5931
imp 5888 5932
= 265 730
imp 5934 89
all 5935
imp 5936 89
imp 1295 2006
imp 269 5938
all 5939
= 5 5069
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
imp 5068 5945
imp 5946 89
= 1450 4540
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
imp 4538 5952
imp 5953 89
= 127 4540
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
imp 4538 5959
imp 5960 89
imp 5954 5961
imp 1443 5962
all 5963
all 5964
imp 5965 89
imp 5947 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 5458 5971
imp 5940 5972
imp 5937 5973
all 5974
= 1546 1452
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
imp 1449 5980
imp 5981 89
imp 5982 1466
imp 1443 5983
all 5984
all 5985
imp 5986 89
imp 1439 5987
imp 5988 89
imp 5989 89
all 5990
imp 5991 89
imp 1295 5992
imp 1432 5993
imp 320 5994
all 5995
all 5996
spec 1482 5 1904
spec 5997 127 5998
spec 5975 17 5999
spec 5933 1 6000
mp 658 6001 1904
= 8 1450
imp 6003 89
all 6004
imp 6005 89
imp 6006 734
imp 269 6007
spec 6008 1 1904
mp 269 6009 1904
= 143 730
imp 6011 89
all 6012
imp 6013 89
= 25 438
imp 6015 89
all 6016
imp 6017 89
imp 5300 123
imp 6018 6019
spec 140 1 1904
spec 139 127 6021
spec 6020 438 6022
mp 1339 6023 1904
mp 6014 6024 1904
mp 5458 6010 6025
intro 6026
intro 6027
gen 6028
mp 1342 6002 6029
= 3699 142
imp 6031 89
all 6032
imp 6033 89
imp 3712 123
imp 4689 6035
spec 139 730 6021
spec 6036 127 6037
* 572 1450
s 6039
= 7 6040
imp 6041 89
all 6042
imp 6043 89
* 1 6040
+ 6045 5
= 1546 6046
imp 6047 89
all 6048
imp 6049 89
imp 6050 89
imp 6044 6051
imp 6052 89
= 8 1546
imp 6054 89
all 6055
imp 6056 89
imp 6053 6057
= 8 1579
imp 6059 89
all 6060
imp 6061 89
imp 1588 6062
all 6063
= 8 2371
imp 6065 89
all 6066
imp 6067 89
imp 5057 6068
all 6069
all 6070
spec 1487 730 1904
spec 6071 438 6072
spec 6064 17 6073
spec 6058 1 6074
mp 4476 6075 1904
mp 6006 6038 6076
mp 6034 6077 1904
mp 1339 6030 6078
imp 4570 5920
imp 1834 6080
all 6081
all 6082
imp 6083 89
all 6084
imp 6085 89
spec 6084 1 1904
= 5 438
imp 6088 89
= 594 1450
imp 6090 89
all 6091
imp 6092 89
= 730 5170
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
imp 5169 6098
imp 6099 89
= 142 5170
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
imp 5169 6105
imp 6106 89
imp 6100 6107
imp 6093 6108
= 438 4540
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
imp 4538 6114
imp 6115 89
imp 5954 6116
imp 2752 6117
all 6118
spec 6119 5 1904
spec 6109 1 6120
mp 1539 6121 1904
* 277 2371
s 6123
= 7 6124
imp 6125 89
all 6126
imp 6127 89
* 1 6124
+ 6129 5
= 2423 6130
imp 6131 89
all 6132
imp 6133 89
imp 6134 89
imp 6128 6135
imp 6136 89
imp 6137 6100
imp 6093 6138
imp 4594 5954
imp 2752 6140
all 6141
spec 6142 5 1904
spec 6139 1 6143
mp 1539 6144 1904
mp 4547 6145 1904
mp 5628 6122 6146
intro 6147
= 25 730
imp 6149 89
all 6150
imp 6151 89
spec 4691 438 4692
spec 4698 438 4699
mp 1649 6154 1904
mp 6152 6153 6155
mp 6089 6156 1904
mp 1539 6148 6157
mp 5520 1904 6158
intro 6159
* 6 1546
s 6161
= 184 6162
imp 6163 89
all 6164
imp 6165 89
* 1 6162
+ 6167 17
= 142 6168
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
imp 6166 6173
imp 6174 89
subst 340 5 438 1904 2172
* 1645 1579
s 6177
= 7 6178
imp 6179 89
all 6180
imp 6181 89
* 1 6178
+ 6183 5
= 2371 6184
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
imp 6182 6189
imp 6190 89
* 1830 1546
s 6192
= 7 6193
imp 6194 89
all 6195
imp 6196 89
* 1 6193
+ 6198 5
= 142 6199
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
imp 6197 6204
imp 6205 89
= 573 6178
imp 6207 89
all 6208
imp 6209 89
+ 6183 142
= 2371 6211
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
imp 6210 6216
imp 6217 89
* 1830 2371
s 6219
= 3370 6220
imp 6221 89
all 6222
imp 6223 89
* 1 6220
+ 6225 438
= 2423 6226
imp 6227 89
all 6228
imp 6229 89
imp 6230 89
imp 6224 6231
imp 6232 89
= 7 6220
imp 6234 89
all 6235
imp 6236 89
+ 6225 5
= 2423 6238
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
imp 6237 6243
imp 6244 89
imp 6245 3357
imp 6233 6246
* 2025 2423
s 6248
= 184 6249
imp 6250 89
all 6251
imp 6252 89
* 1 6249
+ 6254 17
= 2476 6255
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
imp 6253 6260
imp 6261 89
= 7 6249
imp 6263 89
all 6264
imp 6265 89
+ 6254 5
= 2476 6267
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
imp 6266 6272
imp 6273 89
imp 6274 119
imp 6262 6275
all 6276
* 277 2476
s 6278
= 184 6279
imp 6280 89
all 6281
imp 6282 89
* 1 6279
+ 6284 17
= 4625 6285
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
imp 6283 6290
imp 6291 89
= 7 6279
imp 6293 89
all 6294
imp 6295 89
+ 6284 5
= 4625 6297
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
imp 6296 6302
imp 6303 89
imp 6304 119
imp 6292 6305
all 6306
all 6307
= 4646 1156
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
imp 1154 6313
imp 6314 89
= 4646 1168
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
imp 1167 6320
imp 6321 89
imp 6322 119
imp 6315 6323
all 6324
all 6325
all 6326
spec 1181 1579 1904
spec 6327 1546 6328
spec 6308 438 6329
spec 6277 127 6330
spec 6247 1 6331
mp 6218 6332 1904
mp 6191 6333 1904
subst 6206 127 1 6334 1904
intro 6335
* 6 2371
s 6337
= 184 6338
imp 6339 89
all 6340
imp 6341 89
* 1 6338
+ 6343 17
= 2423 6344
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
imp 6342 6349
imp 6350 89
refl 438
law 6352
subst 2350 438 5 6176 6353
subst 6351 5 438 6354 1904
mp 6191 6336 6355
subst 6175 438 5 6176 6356
mp 5520 1904 6357
intro 6358
mp 6089 6160 6359
intro 6360
dne 6361
intro 6362
intro 6363
gen 6364
gen 6365
mp 5857 6087 6366
intro 6367
intro 6368
mp 5879 1904 1904
intro 6370
intro 6371
mp 5881 1904 6372
intro 6373
dne 6374
mp 5879 6369 6375
intro 6376
mp 5875 1904 1904
intro 6378
intro 6379
mp 5881 1904 6380
intro 6381
dne 6382
mp 5875 6377 6383
intro 6384
mp 5882 6385 1904
mp 6086 1904 6386
intro 6387
gen 6388
mp 5884 6079 6389
intro 6390
dne 6391
mp 5860 1904 6392
intro 6393
gen 6394
mp 5836 5853 6395
intro 6396
dne 6397
mp 5834 1904 6398
intro 6399
gen 6400
mp 5747 5823 6401
intro 6402
dne 6403
intro 6404
= 25 183
imp 6406 89
all 6407
imp 6408 89
imp 201 123
imp 6409 6410
spec 139 208 6021
spec 6411 17 6412
spec 117 1 1904
mp 117 6413 6414
mp 299 6415 1904
mp 1295 6405 6416
intro 6417
intro 6418
gen 6419
mp 5771 5822 6420
mp 5750 5758 6421
intro 6422
intro 6423
intro 6424
gen 6425
gen 6426
gen 6427
gen 6428
mp 1521 5741 6429
intro 6430
mp 1131 1904 1904
intro 6432
intro 6433
mp 1133 1904 6434
intro 6435
dne 6436
+ 5 1126
= 6438 142
spec 6016 1126 1904
* 5 1150
+ 17 6441
= 6442 1
refl 142
law 6444
subst 2061 142 1127 1904 6445
= 25 42
spec 15 5 1904
spec 6447 1126 6448
subst 6443 1127 142 6446 6449
mp 6439 6440 6450
intro 6451
mp 6018 1904 6452
intro 6453
gen 6454
mp 1130 6437 6455
intro 6456
dne 6457
intro 6458
gen 6459
gen 6460
gen 6461
gen 6462
mp 1488 6431 6463
intro 6464
* 6 438
s 6466
* 6467 1
* 5862 17
s 6469
= 6468 6470
imp 6471 89
all 6472
imp 6473 89
imp 540 6474
all 6475
imp 6476 89
all 6477
imp 219 512
imp 269 6479
all 6480
* 6 730
s 6482
* 6483 1
* 4463 17
s 6485
= 6484 6486
imp 6487 89
all 6488
imp 6489 89
imp 299 6490
all 6491
imp 6492 89
all 6493
imp 6494 89
imp 6481 6495
imp 658 6496
spec 1395 17 1904
spec 6497 5 6498
mp 320 6499 1904
mp 1432 6500 1904
= 594 5862
imp 6502 89
all 6503
imp 6504 89
+ 5867 127
= 5 6506
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
imp 6505 6511
imp 6512 89
imp 1555 5520
imp 1539 6514
all 6515
all 6516
imp 6517 89
imp 6513 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
* 1150 5
s 6524
* 1149 438
+ 6526 17
* 6525 6527
+ 438 6528
= 6529 1156
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
imp 1154 6534
imp 6535 89
* 5893 127
s 6537
* 5892 1450
+ 6539 142
* 6538 6540
+ 1450 6541
= 6542 1452
imp 6543 89
all 6544
imp 6545 89
imp 6546 89
imp 1449 6547
imp 6548 89
imp 1459 6549
imp 1443 6550
all 6551
all 6552
imp 6553 89
imp 6536 6554
imp 6555 89
s 1135
* 1120 142
+ 6558 5
* 6557 6559
+ 142 6560
spec 6521 6561 1904
= 25 1149
imp 6563 89
all 6564
imp 6565 89
imp 136 4697
spec 190 5 1904
spec 6567 1120 6568
= 143 1149
imp 6570 89
all 6571
imp 6572 89
= 25 142
imp 6574 89
all 6575
imp 6576 89
= 128 438
imp 6578 89
all 6579
imp 6580 89
imp 5300 136
imp 6581 6582
= 143 17
imp 6584 89
all 6585
imp 6586 89
imp 123 1492
imp 6587 6588
all 6589
spec 140 5 1904
spec 6590 127 6591
spec 6583 1120 6592
mp 6577 6593 1904
+ 4350 1
= 6595 1149
imp 6596 89
all 6597
imp 6598 89
= 143 4350
imp 6600 89
all 6601
imp 6602 89
* 51 438
= 5296 6604
imp 6605 89
all 6606
imp 6607 89
+ 6604 1
= 6609 5
imp 6610 89
all 6611
imp 6612 89
imp 6613 5300
imp 6608 6614
= 5304 17
imp 6616 89
all 6617
imp 6618 89
imp 123 5308
imp 6619 6620
all 6621
spec 140 127 1904
spec 6622 4327 6623
spec 6615 1120 6624
= 127 4327
imp 3357 5300
spec 125 127 1904
spec 6627 4327 6628
= 1 4350
spec 56 127 1904
refl 4327
law 6632
subst 6630 4327 127 6631 6633
mp 6626 6629 6634
mp 6603 6625 6635
= 143 142
imp 6637 89
all 6638
imp 6639 89
= 265 277
imp 6641 89
all 6642
imp 6643 89
= 265 572
imp 6645 89
all 6646
imp 6647 89
= 6609 579
imp 6649 89
all 6650
imp 6651 89
imp 5300 6652
imp 6648 6653
= 265 574
imp 6655 89
all 6656
imp 6657 89
+ 3604 1
= 6659 1761
imp 6660 89
all 6661
imp 6662 89
imp 123 6663
imp 6658 6664
all 6665
= 6659 163
imp 6667 89
all 6668
imp 6669 89
imp 123 6670
imp 320 6671
all 6672
all 6673
spec 172 51 1904
spec 6674 183 6675
spec 6666 127 6676
spec 6654 127 6677
spec 275 17 1904
mp 6644 6678 6679
spec 107 127 1904
mp 6640 6680 6681
mp 6599 6636 6682
mp 6573 6594 6683
mp 6566 6569 6684
mp 1154 1904 6685
* 1 6559
+ 6687 142
* 6688 1121
+ 6689 5
= 6561 6690
spec 6531 6688 1904
s 1410
* 6693 6527
+ 438 6694
* 1 6527
+ 6696 438
* 6697 1150
+ 6698 17
= 6695 6699
* 5862 1
s 6701
* 5861 730
+ 6703 5
* 6702 6704
+ 730 6705
* 1 6704
+ 6707 730
* 6708 5862
+ 6709 5
= 6706 6710
all 6711
* 5893 1
s 6713
* 5892 17
+ 6715 5
* 6714 6716
+ 17 6717
* 1 6716
+ 6719 17
* 6720 5893
+ 6721 5
= 6718 6722
all 6723
all 6724
spec 1408 1120 1904
spec 6725 142 6726
spec 6712 5 6727
spec 6700 1 6728
mp 6691 6692 6729
intro 6730
mp 6533 6686 6731
intro 6732
mp 6536 1904 6733
* 1445 1
= 6735 6541
imp 6736 89
all 6737
imp 6738 89
* 5032 1
= 6740 5
imp 6741 89
all 6742
imp 6743 89
+ 1546 5
= 6745 5069
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
imp 5068 6750
imp 6751 89
imp 6744 6752
imp 5076 6753
+ 6703 127
* 6470 6755
= 184 5078
imp 6757 89
all 6758
imp 6759 89
+ 5083 17
= 1579 6761
imp 6762 89
all 6763
imp 6764 89
imp 6765 89
imp 6760 6766
imp 6767 89
* 5078 1
= 6769 5
imp 6770 89
all 6771
imp 6772 89
+ 1579 5
= 6774 6761
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
imp 6760 6779
imp 6780 89
imp 6773 6781
imp 6768 6782
all 6783
= 184 5636
imp 6785 89
all 6786
imp 6787 89
+ 5641 17
= 2371 6789
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
imp 6788 6794
imp 6795 89
* 5636 1
= 6797 5
imp 6798 89
all 6799
imp 6800 89
+ 2371 5
= 6802 6789
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
imp 6788 6807
imp 6808 89
imp 6801 6809
imp 6796 6810
all 6811
all 6812
= 2423 1156
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
imp 1154 6818
imp 6819 89
+ 2423 5
= 6821 1156
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
imp 1154 6826
imp 6827 89
imp 1414 6828
imp 6820 6829
all 6830
all 6831
all 6832
spec 1428 730 1904
spec 6833 438 6834
spec 6813 5 6835
spec 6784 1 6836
spec 6754 6756 6837
mp 1459 6838 1904
= 6735 6538
imp 6840 89
all 6841
imp 6842 89
* 1645 1450
s 6844
* 6845 142
s 6846
= 6740 6847
imp 6848 89
all 6849
imp 6850 89
* 6847 5
= 6740 6852
imp 6853 89
all 6854
imp 6855 89
imp 6851 6856
= 6769 17
imp 6858 89
all 6859
imp 6860 89
= 6769 69
imp 6862 89
all 6863
imp 6864 89
imp 6861 6865
all 6866
spec 800 6467 1904
spec 6867 6470 6868
spec 6857 6755 6869
= 7 730
imp 6871 89
all 6872
imp 6873 89
* 6 1450
s 6875
* 6876 1
= 6877 6847
imp 6878 89
all 6879
imp 6880 89
imp 6874 6881
spec 6882 5 1904
mp 1443 6883 1904
mp 6843 6870 6884
mp 6739 6839 6885
intro 6886
intro 6887
gen 6888
gen 6889
mp 6553 6734 6890
intro 6891
mp 6556 6562 6892
intro 6893
mp 6523 1904 6894
intro 6895
gen 6896
mp 6478 6501 6897
intro 6898
dne 6899
intro 6900
intro 6901
intro 6902
gen 6903
gen 6904
gen 6905
gen 6906
mp 1483 6465 6907
intro 6908
mp 1154 1904 1904
intro 6910
intro 6911
mp 1162 1904 6912
intro 6913
dne 6914
mp 1154 1904 6915
mp 1160 1904 1904
intro 6917
intro 6918
mp 1162 1904 6919
intro 6920
dne 6921
+ 730 17
= 6923 6506
imp 6924 89
all 6925
imp 6926 89
= 6701 17
imp 6928 89
all 6929
+ 1450 127
+ 5898 142
= 6931 6932
imp 6933 89
all 6934
imp 6935 89
* 8 5862
+ 6937 127
= 6923 6938
spec 6934 8 1904
* 18 5893
+ 6941 142
= 5574 6942
* 5 5862
+ 6944 127
refl 730
law 6946
subst 2686 730 6945 1904 6947
* 17 5893
+ 6949 142
+ 6950 1
= 6951 6942
* 5893 5
= 1 6953
refl 6701
law 6955
subst 6954 6701 17 1904 6956
subst 315 17 6701 6957 3367
+ 6950 6953
= 6959 1
* 142 438
* 1 6961
* 5 6961
+ 1252 127
+ 6963 6964
+ 5 6965
+ 3268 6966
+ 6962 6967
+ 1 6968
= 1 6942
= 6942 1
+ 6963 1252
+ 5 6972
+ 3268 6973
+ 6962 6974
+ 1 6975
+ 6976 127
* 438 730
* 5 6978
* 17 6978
+ 6980 3358
+ 17 6981
+ 1202 6982
+ 6979 6983
+ 5 6984
+ 6985 142
= 6986 1
+ 6975 127
+ 1 6988
+ 6984 142
+ 5 6990
= 6991 8
= 6990 1
+ 6974 127
+ 6962 6994
+ 6983 142
+ 6979 6996
+ 6979 1
= 6997 6998
= 6996 1
+ 6973 127
+ 3268 7001
+ 6982 142
+ 1202 7003
+ 1202 1
= 7004 7005
= 7003 1
+ 6972 127
+ 5 7008
+ 6981 142
+ 17 7010
= 7011 25
+ 6981 1
+ 3358 1
+ 6980 7014
= 7013 7015
* 730 1450
* 127 7017
+ 7018 5
+ 7019 1
+ 7018 8
= 7020 7021
all 7022
spec 23 6963 1904
spec 7023 1252 7024
spec 7016 127 7025
refl 7009
law 7027
subst 7012 7008 6965 7026 7028
+ 6982 1
+ 17 7013
= 7030 7031
+ 127 8
= 174 7033
all 7034
spec 23 5 1904
spec 7035 6972 7036
spec 7032 127 7037
subst 7007 7009 6966 7029 7038
refl 7002
law 7040
subst 7006 7001 6966 7039 7041
+ 6983 1
+ 1202 7030
= 7043 7044
* 17 1450
+ 7046 5
+ 7047 1
+ 7046 8
= 7048 7049
all 7050
spec 23 3268 1904
spec 7051 6973 7052
spec 7045 127 7053
subst 7000 7002 6967 7042 7054
refl 6995
law 7056
subst 6999 6994 6967 7055 7057
+ 6984 1
+ 6979 7043
= 7059 7060
* 17 7017
+ 7062 5
+ 7063 1
+ 7062 8
= 7064 7065
all 7066
spec 23 6962 1904
spec 7067 6974 7068
spec 7061 127 7069
subst 6993 6995 6968 7058 7070
refl 6989
law 7072
subst 6992 6988 6968 7071 7073
+ 6985 1
+ 5 7059
= 7075 7076
spec 23 1 1904
spec 22 6975 7078
spec 7077 127 7079
subst 6987 6989 6969 7074 7080
+ 1 142
= 6942 7082
= 6941 1
+ 6961 438
+ 51 7085
* 13 7086
+ 5 17
+ 6978 730
+ 51 7089
* 7088 7090
= 7091 1
+ 6962 3268
+ 1 7093
+ 7094 6973
+ 6979 1202
+ 5 7096
+ 7097 6982
= 7098 1
+ 7093 6973
+ 1 7100
+ 7096 6982
+ 5 7102
= 7103 8
+ 7096 1
+ 6979 7005
= 7105 7106
spec 7067 3268 7068
spec 7107 6973 7108
refl 7101
law 7110
subst 7104 7100 6975 7109 7111
+ 7097 1
+ 5 7105
= 7113 7114
spec 22 7093 7078
spec 7115 6973 7116
subst 7099 7101 6976 7112 7117
* 1 7086
* 5 7086
+ 7119 7120
* 5 7090
* 17 7090
+ 7122 7123
= 7124 1
+ 7094 7120
+ 7097 7123
= 7127 7113
= 7123 1
* 5 51
* 5 7085
+ 7130 7131
* 17 51
* 17 7089
+ 7133 7134
= 7135 1
+ 5 7131
+ 17 7134
= 7138 25
+ 6978 1
* 17 7140
+ 6980 70
= 7141 7142
* 127 8
+ 163 321
= 7144 7145
all 7146
spec 74 5 1904
spec 7147 6961 7148
spec 7143 438 7149
refl 7137
law 7151
subst 7139 7131 6972 7150 7152
+ 1 7134
= 7135 7154
spec 53 5 1904
refl 7132
law 7157
subst 7155 7130 5 7156 7158
subst 7136 7137 6973 7153 7159
* 17 265
+ 7133 70
= 7161 7162
spec 7147 51 7148
spec 7163 7085 7164
subst 7129 7132 6973 7160 7165
refl 7126
law 7167
subst 7128 7120 6973 7166 7168
+ 1 7123
= 7124 7170
= 7122 1
* 1 7085
+ 52 7173
* 5 7089
+ 7130 7175
= 7176 1
+ 1 7173
+ 5 7175
= 7179 8
* 5 7140
+ 6979 59
= 7181 7182
spec 74 1 1904
spec 73 6961 7184
spec 7183 438 7185
refl 7178
law 7187
subst 7180 7173 7093 7186 7188
+ 1 7175
= 7176 7190
spec 53 1 1904
refl 7174
law 7193
subst 7191 52 1 7192 7194
subst 7177 7178 7094 7189 7195
* 5 265
+ 7130 59
= 7197 7198
spec 73 51 7184
spec 7199 7085 7200
subst 7172 7174 7094 7196 7201
refl 7121
law 7203
subst 7171 7119 7094 7202 7204
subst 7125 7126 7095 7169 7205
* 7088 1
+ 59 70
= 7207 7208
spec 80 1 1904
spec 79 5 7210
spec 7209 7086 7211
subst 7092 7121 7095 7206 7212
subst 7092 7095 6976 7118 7213
* 13 5862
* 7088 5893
= 7216 7207
= 5893 1
+ 7085 51
+ 7089 51
= 7220 1
+ 51 438
+ 6961 7222
+ 6978 265
+ 51 7140
= 7224 7225
+ 7017 8
+ 7017 1
+ 5 7228
= 7227 7229
all 7230
spec 34 6961 1904
spec 7231 51 7232
spec 7226 438 7233
+ 438 51
+ 6961 7235
+ 730 51
+ 6978 7237
= 7238 7140
+ 1 730
= 5304 7240
spec 15 438 1904
spec 7241 51 7242
refl 7236
law 7244
subst 7239 7235 7222 7243 7245
+ 7089 1
+ 6978 5304
= 7247 7248
+ 7017 5
+ 7250 1
= 7251 7227
all 7252
spec 23 6961 1904
spec 7253 438 7254
spec 7249 51 7255
subst 7221 7236 7223 7246 7256
subst 7221 7223 7086 7234 7257
s 7085
= 1 7220
+ 7085 0
s 7261
+ 7089 0
s 7263
= 7264 208
add0 7085
law 7266
refl 7262
law 7268
subst 7265 7261 7085 7267 7269
addS 7085 0
law 7271
subst 7221 7262 7259 7270 7272
refl 7219
law 7274
subst 7260 7219 7259 7273 7275
= 5893 208
= 5892 1
+ 51 142
* 7279 438
* 7222 730
= 7281 1
+ 438 6961
spec 7241 6961 7242
+ 6604 6961
* 51 730
+ 7286 6978
+ 1 6978
= 7287 7288
spec 56 438 1904
refl 7285
law 7291
subst 7289 6604 438 7290 7292
* 7222 1
+ 55 441
= 7294 7295
+ 51 5
* 7297 1
+ 55 59
= 7298 7299
all 7300
spec 80 51 1904
spec 7301 142 7302
spec 7296 438 7303
subst 7282 7285 7283 7293 7304
subst 7282 7283 7085 7284 7305
= 5892 3288
= 574 1
+ 142 51
+ 1 438
= 5296 7310
spec 15 142 1904
spec 7311 51 7312
= 1 7235
= 7235 1
+ 142 0
s 7316
+ 438 0
s 7318
= 7319 208
add0 142
law 7321
refl 7317
law 7323
subst 7320 7316 142 7322 7324
addS 142 0
law 7326
subst 7315 7317 572 7325 7327
refl 7309
law 7329
subst 7314 7309 572 7328 7330
subst 7308 7309 7279 7313 7331
refl 5861
law 7333
subst 7307 572 7279 7332 7334
subst 7278 7280 7085 7306 7335
refl 5862
law 7337
subst 7277 5861 7085 7336 7338
subst 7218 7259 7219 7276 7339
subst 7218 7219 7086 7258 7340
refl 7215
law 7342
subst 7217 5862 7086 7341 7343
= 6941 5898
spec 6447 1 6448
refl 6937
law 7347
subst 7345 8 13 7346 7348
subst 7084 7215 7087 7344 7349
subst 7084 7087 6976 7214 7350
refl 6938
law 7352
subst 7083 6937 6976 7351 7353
subst 6971 6977 6969 7081 7354
subst 6970 6938 6969 7355 7353
+ 6966 7094
+ 3358 142
+ 6980 7358
+ 17 7359
+ 7360 7097
= 7361 1
+ 3268 6965
+ 6962 7363
+ 1 7364
+ 5 7365
+ 1202 7359
+ 6979 7367
+ 5 7368
+ 17 7369
= 7370 1
+ 5 7364
+ 1 7372
+ 17 7368
+ 5 7374
= 7375 8
= 7374 1
+ 5 7363
+ 6962 7378
+ 17 7367
+ 6979 7380
= 7381 6998
+ 17 7005
+ 1202 25
= 7383 7384
+ 5 128
= 7033 7386
all 7387
spec 34 5 1904
spec 7388 3268 7389
spec 7385 6965 7390
refl 7379
law 7392
subst 7382 7378 6967 7391 7393
+ 17 6998
+ 6979 25
= 7395 7396
spec 7388 6962 7389
spec 7397 7363 7398
subst 7377 7379 6968 7394 7399
refl 7373
law 7401
subst 7376 7372 6968 7400 7402
spec 7388 1 7389
spec 32 7364 7404
subst 7371 7373 6969 7403 7405
+ 6965 7094
+ 5 7407
+ 7359 7097
+ 17 7409
= 7410 25
= 7409 1
+ 3268 6964
+ 6962 7413
+ 1 7414
+ 6963 7415
+ 1202 7358
+ 6979 7417
+ 5 7418
+ 6980 7419
= 7420 1
+ 6963 7414
+ 1 7422
+ 6980 7418
+ 5 7424
= 7425 8
= 7424 1
+ 6963 7413
+ 6962 7428
+ 6980 7417
+ 6979 7430
= 7431 6998
+ 6980 7005
+ 6980 1
+ 1202 7434
= 7433 7435
+ 7018 1
+ 5 7437
= 7021 7438
all 7439
spec 34 6963 1904
spec 7440 3268 7441
spec 7436 6964 7442
refl 7429
law 7444
subst 7432 7428 7363 7443 7445
+ 6980 6998
+ 6979 7434
= 7447 7448
spec 7440 6962 7441
spec 7449 7413 7450
subst 7427 7429 7364 7446 7451
refl 7423
law 7453
subst 7426 7422 7364 7452 7454
+ 6980 8
+ 5 7434
= 7456 7457
spec 7440 1 7441
spec 7458 7414 7459
subst 7421 7423 7365 7455 7460
+ 6964 7094
+ 6963 7462
+ 7358 7097
+ 6980 7464
= 7465 7434
= 7464 1
+ 3268 127
+ 6962 7468
+ 1 7469
+ 1252 7470
+ 1202 142
+ 6979 7472
+ 5 7473
+ 3358 7474
= 7475 1
+ 1252 7469
+ 1 7477
+ 3358 7473
+ 5 7479
= 7480 8
= 7479 1
+ 1252 7468
+ 6962 7483
+ 3358 7472
+ 6979 7485
= 7486 6998
+ 3358 7005
+ 1202 7014
= 7488 7489
+ 3086 8
+ 3086 1
+ 5 7492
= 7491 7493
all 7494
spec 34 1252 1904
spec 7495 3268 7496
spec 7490 127 7497
refl 7484
law 7499
subst 7487 7483 7413 7498 7500
+ 3358 6998
+ 6979 7014
= 7502 7503
spec 7495 6962 7496
spec 7504 7468 7505
subst 7482 7484 7414 7501 7506
refl 7478
law 7508
subst 7481 7477 7414 7507 7509
+ 3358 8
+ 5 7014
= 7511 7512
spec 7495 1 7496
spec 7513 7469 7514
subst 7476 7478 7415 7510 7515
+ 127 7094
+ 1252 7517
+ 142 7097
+ 3358 7519
= 7520 7014
= 7519 1
+ 127 7093
+ 1 7523
+ 142 7096
+ 5 7525
= 7526 8
= 7525 1
+ 127 3268
+ 6962 7529
+ 142 1202
+ 6979 7531
= 7532 6998
= 143 7082
spec 15 127 1904
spec 7534 3268 7535
refl 7530
law 7537
subst 7533 7529 7468 7536 7538
+ 142 6998
+ 6979 143
= 7540 7541
+ 438 8
+ 5 5296
= 7543 7544
all 7545
spec 34 127 1904
spec 7546 6962 7547
spec 7542 3268 7548
subst 7528 7530 7469 7539 7549
refl 7524
law 7551
subst 7527 7523 7469 7550 7552
+ 142 8
+ 5 143
= 7554 7555
spec 7546 1 7547
spec 7556 7093 7557
subst 7522 7524 7470 7553 7558
refl 7518
law 7560
subst 7521 7517 7470 7559 7561
+ 7358 1
+ 3358 143
= 7563 7564
+ 3086 5
+ 7566 1
= 7567 7491
all 7568
spec 23 1252 1904
spec 7569 127 7570
spec 7565 7094 7571
subst 7467 7518 7471 7562 7572
subst 7467 7471 7415 7516 7573
refl 7463
law 7575
subst 7466 7462 7415 7574 7576
+ 7359 1
+ 6980 7563
= 7578 7579
spec 7023 6964 7024
spec 7580 7094 7581
subst 7412 7463 7416 7577 7582
subst 7412 7416 7365 7461 7583
refl 7408
law 7585
subst 7411 7407 7365 7584 7586
+ 7360 1
+ 17 7578
= 7588 7589
spec 7035 6965 7036
spec 7590 7094 7591
subst 7362 7408 7366 7587 7592
subst 7362 7366 6969 7406 7593
+ 6966 6701
+ 7360 6953
= 7596 7588
= 6953 1
* 7086 1
* 7090 5
= 7600 1
* 7085 1
+ 55 7602
* 7089 5
+ 1183 7604
= 7605 1
+ 1 7602
+ 5 7604
= 7608 8
= 7604 1
* 6961 1
+ 7611 441
* 6978 5
* 730 5
+ 7613 7614
= 7615 1
+ 6962 441
+ 6979 7614
= 7618 6998
= 2337 3288
spec 66 438 1904
spec 7620 1 7621
refl 7617
law 7623
subst 7619 441 3268 7622 7624
+ 1 7614
= 7615 7626
= 7613 1
* 142 3268
* 438 1202
= 7630 1
* 3237 438
* 1252 1
* 5 441
= 7633 7634
spec 86 1 1904
spec 85 142 7636
spec 7635 438 7637
* 474 438
* 439 730
= 7640 3288
= 441 3268
spec 66 142 1904
spec 7642 1 7643
refl 7639
law 7645
subst 7641 474 3237 7644 7646
= 1 7640
* 439 1
* 438 59
= 7649 7650
* 7614 1
* 730 59
= 7652 7653
all 7654
spec 86 142 1904
spec 7655 1 7656
spec 7651 438 7657
subst 7648 7639 7629 7658 7646
subst 7631 7639 7632 7647 7659
subst 7631 7632 6962 7638 7660
* 142 441
* 438 7614
= 7663 441
refl 7662
law 7665
subst 7664 441 3268 7622 7666
* 6978 1
* 438 2337
= 7668 7669
spec 7655 438 7656
spec 7670 1 7671
subst 7628 7662 7629 7667 7672
subst 7628 7629 6962 7661 7673
refl 7612
law 7675
subst 7627 7611 6962 7674 7676
subst 7616 7617 7093 7625 7677
* 7089 1
+ 7668 2337
= 7679 7680
* 7250 1
* 7017 1
+ 7683 59
= 7682 7684
all 7685
spec 80 6961 1904
spec 7686 438 7687
spec 7681 1 7688
subst 7610 7612 7093 7678 7689
refl 7607
law 7691
subst 7609 7602 7093 7690 7692
+ 1 7604
= 7605 7694
spec 56 1 1904
refl 7603
law 7697
subst 7695 55 1 7696 7698
subst 7606 7607 7094 7693 7699
* 7090 1
+ 55 7679
= 7701 7702
spec 7301 7085 7302
spec 7703 1 7704
subst 7601 7603 7094 7700 7705
= 6953 64
subst 7707 5862 7086 7341 6956
subst 7598 7599 7094 7706 7708
refl 7595
law 7710
subst 7597 6701 7094 7709 7711
+ 1 6953
= 6959 7713
= 6950 1
= 6950 7082
= 6949 1
= 6949 70
refl 6944
law 7719
subst 7718 5862 7086 7341 7720
subst 7717 7120 6973 7166 7721
refl 6945
law 7723
subst 7716 6944 6973 7722 7724
subst 7715 7001 6966 7039 7725
+ 6945 6701
refl 7727
law 7728
subst 7714 6945 6966 7726 7729
subst 6960 7595 7357 7712 7730
subst 6960 7357 6969 7594 7731
subst 6960 6969 6938 7356 7732
subst 6952 6701 17 6958 7733
subst 6943 6945 730 6948 7734
mp 6939 6940 7735
intro 7736
mp 6936 1904 7737
intro 7738
gen 7739
mp 6930 1904 7740
intro 7741
dne 7742
mp 6927 1904 7743
intro 7744
gen 7745
mp 1159 6922 7746
intro 7747
dne 7748
mp 1419 6916 7749
intro 7750
intro 7751
intro 7752
gen 7753
gen 7754
gen 7755
gen 7756
gen 7757
mp 1429 6909 7758
intro 7759
* 1522 600
+ 127 7761
= 7762 1
* 1 1866
* 1 754
* 127 127
* 17 7766
* 1 7767
+ 17 754
+ 5 7769
+ 7768 7770
+ 7765 7771
+ 7764 7772
+ 64 7773
* 5 600
+ 7775 127
* 7776 572
+ 7777 17
= 1 7778
= 7778 1
+ 7768 7769
+ 7765 7781
+ 7764 7782
+ 64 7783
+ 7784 5
* 5 17
* 5 749
* 127 142
* 5 7788
* 142 142
* 127 7790
* 5 7791
+ 127 7788
+ 7792 7793
+ 7789 7794
+ 7787 7795
+ 7786 7796
+ 7797 17
= 7798 1
+ 7783 5
+ 64 7800
+ 7796 17
+ 7786 7802
+ 7786 1
= 7803 7804
= 7802 1
+ 7782 5
+ 7764 7807
+ 7795 17
+ 7787 7809
+ 7787 1
= 7810 7811
= 7809 1
+ 7781 5
+ 7765 7814
+ 7794 17
+ 7789 7816
+ 7789 1
= 7817 7818
= 7816 1
+ 7769 5
+ 7768 7821
+ 7793 17
+ 7792 7823
+ 7792 1
= 7824 7825
= 7823 1
+ 5 754
+ 17 7828
+ 127 25
+ 17 128
= 7830 7831
all 7556
spec 34 17 1904
spec 7833 5 7834
spec 7832 754 7835
+ 754 5
+ 17 7837
+ 7788 17
+ 127 7839
= 7840 128
+ 7788 1
+ 1 7788
= 7842 7843
spec 15 754 1904
spec 7844 5 7845
refl 7838
law 7847
subst 7841 7837 7828 7846 7848
+ 7793 1
+ 127 7842
= 7850 7851
+ 5376 1
= 7853 7554
all 7854
spec 23 17 1904
spec 7855 754 7856
spec 7852 5 7857
subst 7827 7838 7829 7849 7858
subst 7827 7829 7770 7836 7859
refl 7822
law 7861
subst 7826 7821 7770 7860 7862
+ 7794 1
+ 7792 7850
= 7864 7865
* 438 438
* 142 7867
* 17 7868
+ 7869 5
+ 7870 1
+ 7869 8
= 7871 7872
all 7873
spec 23 7768 1904
spec 7874 7769 7875
spec 7866 5 7876
subst 7820 7822 7771 7863 7877
refl 7815
law 7879
subst 7819 7814 7771 7878 7880
+ 7795 1
+ 7789 7864
= 7882 7883
* 17 6961
+ 7885 5
+ 7886 1
+ 7885 8
= 7887 7888
all 7889
spec 23 7765 1904
spec 7890 7781 7891
spec 7884 5 7892
subst 7813 7815 7772 7881 7893
refl 7808
law 7895
subst 7812 7807 7772 7894 7896
+ 7796 1
+ 7787 7882
= 7898 7899
* 17 1653
+ 7901 5
+ 7902 1
+ 7901 8
= 7903 7904
all 7905
spec 23 7764 1904
spec 7906 7782 7907
spec 7900 5 7908
subst 7806 7808 7773 7897 7909
refl 7801
law 7911
subst 7805 7800 7773 7910 7912
+ 7797 1
+ 7786 7898
= 7914 7915
+ 7837 1
+ 754 8
= 7917 7918
all 7919
spec 23 64 1904
spec 7920 7783 7921
spec 7916 5 7922
subst 7799 7801 7774 7913 7923
= 7778 42
= 7777 1
+ 7765 17
+ 64 7927
+ 51 127
* 7928 7929
+ 7789 127
+ 7786 7931
* 7932 7279
= 7933 1
+ 64 7764
+ 7935 7782
+ 7786 7787
+ 7937 1
+ 7786 7811
= 7938 7939
spec 7920 7764 7921
spec 7940 7782 7941
* 64 7929
* 7927 7929
+ 7943 7944
* 7786 7279
* 7931 7279
+ 7946 7947
= 7948 1
+ 7935 7944
+ 7937 7947
= 7951 7938
= 7947 1
+ 7765 7768
+ 7954 7769
+ 7789 7792
+ 7956 1
+ 7789 7825
= 7957 7958
spec 7890 7768 7891
spec 7959 7769 7960
* 7765 7929
* 17 7929
+ 7962 7963
* 7789 7279
* 127 7279
+ 7965 7966
= 7967 1
+ 7954 7963
+ 7956 7966
= 7970 7957
= 7966 1
+ 7133 754
* 127 51
+ 7974 7788
= 7975 7843
spec 53 17 1904
refl 7973
law 7978
subst 7976 7133 17 7977 7979
* 127 265
+ 7974 321
= 7981 7982
* 142 8
+ 472 474
= 7984 7985
all 7986
spec 74 17 1904
spec 7987 51 7988
spec 7983 127 7989
subst 7972 7973 7769 7980 7990
refl 7969
law 7992
subst 7971 7963 7769 7991 7993
+ 1 7966
= 7967 7995
= 7965 1
* 7765 51
* 7765 127
+ 7998 7999
* 7789 51
* 7789 142
+ 8001 8002
= 8003 1
+ 7765 7999
+ 7789 8002
= 8006 7818
= 8002 1
* 754 127
* 1 8009
* 7788 142
* 5 8011
= 8012 59
* 7788 1
* 127 474
= 8014 8015
* 472 1
* 142 59
= 8017 8018
all 8019
spec 86 17 1904
spec 8020 127 8021
spec 8016 127 8022
refl 8010
law 8024
subst 8013 8009 7767 8023 8025
* 7789 1
* 5 8014
= 8027 8028
spec 85 754 7636
spec 8029 127 8030
subst 8008 8010 7768 8026 8031
refl 8005
law 8033
subst 8007 7999 7768 8032 8034
+ 1 8002
= 8003 8036
spec 53 7765 1904
refl 8000
law 8039
subst 8037 7998 7765 8038 8040
subst 8004 8005 7954 8035 8041
* 7789 265
+ 8001 8027
= 8043 8044
* 7885 8
* 7885 5
* 7885 1
+ 8047 8048
= 8046 8049
all 8050
spec 74 7765 1904
spec 8051 51 8052
spec 8045 127 8053
subst 7997 8000 7954 8042 8054
refl 7964
law 8056
subst 7996 7962 7954 8055 8057
subst 7968 7969 7955 7994 8058
* 7931 1
+ 8027 321
= 8060 8061
* 7886 1
+ 8048 59
= 8063 8064
all 8065
spec 80 7765 1904
spec 8066 17 8067
spec 8062 7929 8068
subst 7953 7964 7955 8059 8069
subst 7953 7955 7782 7961 8070
refl 7950
law 8072
subst 7952 7944 7782 8071 8073
+ 1 7947
= 7948 8075
= 7946 1
* 64 51
* 64 127
+ 8078 8079
* 7786 51
* 7786 142
+ 8081 8082
= 8083 1
+ 64 8079
+ 7786 8082
= 8086 7804
* 7786 1
* 5 70
= 8088 8089
spec 85 5 7636
spec 8090 127 8091
refl 8085
law 8093
subst 8087 8079 7764 8092 8094
+ 1 8082
= 8083 8096
spec 53 64 1904
refl 8080
law 8099
subst 8097 8078 64 8098 8100
subst 8084 8085 7935 8095 8101
* 7786 265
+ 8081 8088
= 8103 8104
* 754 8
* 754 5
* 754 1
+ 8107 8108
= 8106 8109
all 8110
spec 74 64 1904
spec 8111 51 8112
spec 8105 127 8113
subst 8077 8080 7935 8102 8114
refl 7945
law 8116
subst 8076 7943 7935 8115 8117
subst 7949 7950 7936 8074 8118
* 7932 1
+ 8088 8060
= 8120 8121
* 7837 1
+ 8108 59
= 8123 8124
all 8125
spec 80 64 1904
spec 8126 7927 8127
spec 8122 7929 8128
subst 7934 7945 7936 8119 8129
subst 7934 7936 7784 7942 8130
* 7928 277
* 7932 572
= 8133 8120
= 572 1
+ 127 51
spec 7534 51 7535
= 1 7309
= 7309 1
+ 127 0
s 8140
= 7317 208
add0 127
law 8143
refl 8141
law 8145
subst 8142 8140 127 8144 8146
addS 127 0
law 8148
subst 8139 8141 277 8147 8149
refl 8136
law 8151
subst 8138 8136 277 8150 8152
subst 8135 8136 7929 8137 8153
refl 8132
law 8155
subst 8134 277 7929 8154 8156
* 1 572
= 7777 8158
= 7776 1
+ 64 7765
+ 8161 17
+ 7786 7789
+ 8163 1
+ 7786 7818
= 8164 8165
spec 7920 7765 7921
spec 8166 17 8167
= 7776 5574
= 7775 1
* 1 7828
* 5 25
+ 7786 59
= 8172 8173
spec 73 5 7184
spec 8174 754 8175
= 7775 59
= 600 1
= 600 42
= 474 3237
spec 66 127 1904
spec 8180 17 8181
refl 1398
law 8183
subst 8179 541 754 8182 8184
subst 8178 7837 7828 7846 8185
refl 1401
law 8187
subst 8177 1398 7828 8186 8188
subst 8170 8171 8161 8176 8189
refl 1402
law 8191
subst 8169 1401 8161 8190 8192
subst 8160 8162 7928 8168 8193
refl 1403
law 8195
subst 8159 1402 7928 8194 8196
subst 7926 8132 7930 8157 8197
subst 7926 7930 7784 8131 8198
refl 1404
law 8200
subst 7925 1403 7784 8199 8201
subst 7780 7785 7774 7924 8202
subst 7779 1404 7774 8203 8201
+ 7768 7828
+ 7765 8205
+ 7764 8206
+ 64 8207
+ 17 8208
+ 17 7788
+ 7792 8210
+ 7789 8211
+ 7787 8212
+ 7786 8213
+ 127 8214
= 8215 1
+ 17 8207
+ 64 8217
+ 127 8213
+ 7786 8219
= 8220 7804
= 8219 1
+ 17 8206
+ 7764 8223
+ 127 8212
+ 7787 8225
= 8226 7811
= 8225 1
+ 17 8205
+ 7765 8229
+ 127 8211
+ 7789 8231
= 8232 7818
= 8231 1
+ 7768 7829
+ 127 8210
+ 7792 8236
= 8237 7825
refl 8235
law 8239
subst 8238 7829 7770 7836 8240
+ 127 7825
+ 7792 128
= 8242 8243
spec 7833 7768 7834
spec 8244 7828 8245
subst 8234 8235 7771 8241 8246
refl 8230
law 8248
subst 8233 8229 7771 8247 8249
+ 127 7818
+ 7789 128
= 8251 8252
spec 7833 7765 7834
spec 8253 8205 8254
subst 8228 8230 7772 8250 8255
refl 8224
law 8257
subst 8227 8223 7772 8256 8258
+ 127 7811
+ 7787 128
= 8260 8261
spec 7833 7764 7834
spec 8262 8206 8263
subst 8222 8224 7773 8259 8264
refl 8218
law 8266
subst 8221 8217 7773 8265 8267
+ 127 7804
+ 7786 128
= 8269 8270
spec 7833 64 7834
spec 8271 8207 8272
subst 8216 8218 7774 8268 8273
= 7762 128
= 7761 1
+ 1 1788
+ 51 8277
* 8278 7828
+ 5 2648
+ 51 8280
* 8281 8210
= 8282 1
+ 7764 7954
+ 64 8284
+ 7828 8285
+ 7787 7956
+ 7786 8287
+ 8210 8288
= 8289 1
+ 7768 754
+ 7765 8291
+ 7764 8292
+ 64 8293
+ 5 8294
+ 7792 7788
+ 7789 8296
+ 7787 8297
+ 7786 8298
+ 17 8299
= 8300 1
+ 5 8293
+ 64 8302
+ 17 8298
+ 7786 8304
= 8305 7804
= 8304 1
+ 5 8292
+ 7764 8308
+ 17 8297
+ 7787 8310
= 8311 7811
= 8310 1
+ 5 8291
+ 7765 8314
+ 17 8296
+ 7789 8316
= 8317 7818
+ 17 7825
+ 7792 25
= 8319 8320
spec 7388 7768 7389
spec 8321 754 8322
refl 8315
law 8324
subst 8318 8314 8205 8323 8325
+ 17 7818
+ 7789 25
= 8327 8328
spec 7388 7765 7389
spec 8329 8291 8330
subst 8313 8315 8206 8326 8331
refl 8309
law 8333
subst 8312 8308 8206 8332 8334
+ 17 7811
+ 7787 25
= 8336 8337
spec 7388 7764 7389
spec 8338 8292 8339
subst 8307 8309 8207 8335 8340
refl 8303
law 8342
subst 8306 8302 8207 8341 8343
+ 17 7804
+ 7786 25
= 8345 8346
spec 7388 64 7389
spec 8347 8293 8348
subst 8301 8303 8208 8344 8349
+ 754 8285
+ 5 8351
+ 7788 8288
+ 17 8353
= 8354 25
= 8353 1
+ 754 8284
+ 64 8357
+ 7788 8287
+ 7786 8359
= 8360 7804
= 8359 1
+ 754 7954
+ 7764 8363
+ 7788 7956
+ 7787 8365
= 8366 7811
= 8365 1
+ 754 7768
+ 7765 8369
+ 7788 7792
+ 7789 8371
= 8372 7818
spec 7844 7768 7845
refl 8370
law 8375
subst 8373 8369 8291 8374 8376
+ 7788 7818
+ 7789 7842
= 8378 8379
+ 6961 8
+ 6961 1
+ 5 8382
= 8381 8383
all 8384
spec 34 754 1904
spec 8385 7765 8386
spec 8380 7768 8387
subst 8368 8370 8292 8377 8388
refl 8364
law 8390
subst 8367 8363 8292 8389 8391
+ 7788 7811
+ 7787 7842
= 8393 8394
spec 8385 7764 8386
spec 8395 7954 8396
subst 8362 8364 8293 8392 8397
refl 8358
law 8399
subst 8361 8357 8293 8398 8400
+ 7788 7804
+ 7786 7842
= 8402 8403
spec 8385 64 8386
spec 8404 8284 8405
subst 8356 8358 8294 8401 8406
refl 8352
law 8408
subst 8355 8351 8294 8407 8409
+ 8210 1
+ 17 7842
= 8411 8412
spec 7035 754 7036
spec 8413 8285 8414
subst 8290 8352 8295 8410 8415
subst 8290 8295 8208 8350 8416
* 51 7828
* 8277 7828
+ 8418 8419
* 51 8210
* 8280 8210
+ 8421 8422
= 8423 1
+ 7828 8419
+ 8210 8422
= 8426 8411
= 8422 1
+ 7764 7768
+ 8161 8429
+ 7787 7792
+ 8163 8431
= 8432 1
+ 7765 8429
+ 64 8434
+ 7789 8431
+ 7786 8436
= 8437 7804
+ 7789 7811
+ 7787 7818
= 8439 8440
+ 7885 1
+ 5 8442
= 7888 8443
all 8444
spec 34 7765 1904
spec 8445 7764 8446
spec 8441 7768 8447
refl 8435
law 8449
subst 8438 8434 8284 8448 8450
spec 8166 8429 8167
subst 8433 8435 8285 8451 8452
* 1788 7828
+ 8171 8454
* 5 8210
* 2648 8210
+ 8456 8457
= 8458 1
+ 8161 8454
+ 8163 8457
= 8461 8164
= 8457 1
* 1788 5
* 1788 754
+ 8464 8465
* 2648 17
* 2648 7788
+ 8467 8468
= 8469 1
+ 7764 8465
+ 7787 8468
= 8472 7811
= 8468 1
* 127 754
* 1 8475
* 142 7788
* 5 8477
= 8478 59
= 8477 1
* 541 127
* 599 142
= 8482 3237
refl 8481
law 8484
subst 8483 541 754 8182 8485
= 1 8482
* 599 1
* 142 321
= 8488 8489
all 7651
spec 86 127 1904
spec 8491 17 8492
spec 8490 127 8493
subst 8487 8481 8475 8494 8485
subst 8480 8481 8009 8486 8495
subst 8480 8009 7767 8023 8496
refl 8476
law 8498
subst 8479 8475 7767 8497 8499
* 2648 1
* 5 474
= 8501 8502
spec 85 127 7636
spec 8503 754 8504
subst 8474 8476 7768 8500 8505
refl 8471
law 8507
subst 8473 8465 7768 8506 8508
+ 1 8468
= 8469 8510
= 8467 1
* 1 163
* 5 161
= 8514 59
spec 8180 5 8181
refl 8513
law 8517
subst 8515 163 1866 8516 8518
spec 8503 5 8504
subst 8512 8513 7764 8519 8520
refl 8466
law 8522
subst 8511 8464 7764 8521 8523
subst 8470 8471 8429 8509 8524
* 2648 25
+ 8467 8501
= 8526 8527
* 744 8
* 744 5
* 744 1
+ 8530 8531
= 8529 8532
all 8533
spec 74 1788 1904
spec 8534 5 8535
spec 8528 754 8536
subst 8463 8466 8429 8525 8537
refl 8460
law 8539
subst 8462 8454 8429 8538 8540
+ 1 8457
= 8458 8542
refl 8455
law 8544
subst 8543 8171 8161 8176 8545
subst 8459 8460 8430 8541 8546
* 8280 1
+ 59 8501
= 8548 8549
spec 79 1788 7210
spec 8550 7828 8551
subst 8428 8455 8430 8547 8552
subst 8428 8430 8285 8453 8553
refl 8425
law 8555
subst 8427 8419 8285 8554 8556
+ 1 8422
= 8423 8558
= 8421 1
* 51 754
+ 1183 8561
* 51 7788
+ 3604 8563
= 8564 1
+ 5 8561
+ 17 8563
= 8567 25
spec 56 754 1904
refl 8566
law 8570
subst 8568 8561 754 8569 8571
+ 1 8563
= 8564 8573
spec 56 5 1904
refl 8562
law 8576
subst 8574 1183 5 8575 8577
subst 8565 8566 7828 8572 8578
* 51 25
+ 3604 55
= 8580 8581
* 51 8
+ 1183 55
= 8583 8584
all 8585
spec 74 51 1904
spec 8586 5 8587
spec 8582 754 8588
subst 8560 8562 7828 8579 8589
refl 8420
law 8591
subst 8559 8418 7828 8590 8592
subst 8424 8425 8286 8557 8593
* 8281 1
+ 55 8548
= 8595 8596
spec 7301 8277 7302
spec 8597 7828 8598
subst 8283 8420 8286 8594 8599
subst 8283 8286 8208 8417 8600
* 8278 1398
* 8281 600
= 8603 8595
refl 8602
law 8605
subst 8604 1398 7828 8186 8606
* 1 600
= 7761 8608
= 1522 1
+ 8277 51
+ 8280 51
= 8612 1
+ 51 1788
+ 1 8614
+ 5 265
+ 51 8
= 8616 8617
spec 34 1 1904
spec 33 51 8619
spec 8618 1788 8620
+ 1788 51
+ 1 8622
+ 2648 51
+ 5 8624
= 8625 8
+ 2648 1
+ 1 2648
= 8627 8628
spec 15 1788 1904
spec 8629 51 8630
refl 8623
law 8632
subst 8626 8622 8614 8631 8633
+ 8280 1
+ 5 8627
= 8635 8636
spec 22 1788 7078
spec 8637 51 8638
subst 8613 8623 8615 8634 8639
subst 8613 8615 8278 8621 8640
s 8277
= 1 8612
+ 8277 0
s 8644
+ 8280 0
s 8646
= 8647 208
add0 8277
law 8649
refl 8645
law 8651
subst 8648 8644 8277 8650 8652
addS 8277 0
law 8654
subst 8613 8645 8642 8653 8655
refl 8611
law 8657
subst 8643 8611 8642 8656 8658
= 1522 208
= 579 1
* 7929 1
* 7279 5
= 8663 1
+ 55 321
+ 1183 472
= 8666 1
+ 1 321
+ 5 472
= 8669 8
spec 8180 1 8181
refl 8668
law 8672
subst 8670 321 1788 8671 8673
+ 1 472
= 8666 8675
refl 8665
law 8677
subst 8676 55 1 7696 8678
subst 8667 8668 8277 8674 8679
* 7279 1
+ 55 474
= 8681 8682
spec 7301 127 7302
spec 8683 1 8684
subst 8664 8665 8277 8680 8685
= 579 64
refl 282
law 8688
subst 8687 277 7929 8154 8689
subst 8661 8662 8277 8686 8690
refl 1397
law 8692
subst 8660 282 8277 8691 8693
subst 8610 8642 8611 8659 8694
subst 8610 8611 8278 8641 8695
refl 1399
law 8697
subst 8609 1397 8278 8696 8698
subst 8276 8602 8279 8607 8699
subst 8276 8279 8208 8601 8700
refl 1400
law 8702
subst 8275 1399 8208 8701 8703
subst 7763 8209 7774 8274 8704
subst 7763 7774 1404 8204 8705
gen 8706
gen 8707
gen 8708
gen 8709
mp 1409 7760 8710
intro 8711
imp 299 6474
all 8713
imp 8714 89
all 8715
imp 8716 89
imp 219 8717
all 8718
spec 8718 1 1904
spec 107 1 1904
mp 107 8720 8721
intro 8722
imp 281 6474
all 8724
imp 8725 89
all 8726
imp 8727 89
imp 349 8728
imp 8718 8729
all 8730
= 7 0
imp 8732 89
all 8733
imp 8734 89
imp 8735 1387
all 8736
imp 8737 89
all 8738
imp 8739 89
imp 112 8740
ind 8718
* 6 127
s 8743
* 8744 1
* 1121 0
s 8746
= 8745 8747
imp 8748 89
all 8749
imp 8750 89
imp 8735 8751
all 8752
spec 8738 0 1904
spec 196 1 1904
imp 112 201
imp 1201 8756
= 594 17
imp 8758 89
all 8759
imp 8760 89
imp 123 3716
imp 8761 8762
all 8763
spec 140 208 1904
spec 8764 0 8765
spec 8757 1 8766
mp 8735 8767 1904
spec 112 1 1904
mp 112 8768 8769
mp 195 8755 8770
intro 8771
dne 8772
intro 8773
gen 8774
mp 8753 8754 8775
intro 8776
intro 8777
mp 8741 8742 8778
spec 6411 5 6412
mp 117 8780 6414
mp 349 8781 1904
mp 219 1904 8782
= 7 572
imp 8784 89
all 8785
imp 8786 89
* 5893 17
s 8788
= 6484 8789
imp 8790 89
all 8791
imp 8792 89
imp 8787 8793
all 8794
imp 8795 89
all 8796
imp 8797 89
* 1347 5
= 8799 6702
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
all 8804
= 128 127
imp 8806 89
all 8807
imp 8808 89
* 1445 5
= 8810 6714
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
all 8815
imp 8816 89
imp 540 8817
imp 6640 8818
imp 5891 8819
imp 5888 8820
imp 5458 2006
imp 269 8822
all 8823
* 1541 5
s 6740
= 8825 8826
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
imp 349 8833
imp 6018 8834
imp 8824 8835
imp 5937 8836
all 8837
= 265 1450
imp 8839 89
all 8840
imp 8841 89
imp 1339 2685
imp 269 8843
all 8844
* 1574 5
* 5152 1
s 8847
= 8846 8848
imp 8849 89
all 8850
imp 8851 89
imp 8852 89
all 8853
imp 8854 89
imp 349 8855
imp 692 8856
imp 8845 8857
imp 8842 8858
all 8859
all 8860
spec 1363 127 1904
spec 8861 17 8862
spec 8838 17 8863
spec 8821 5 8864
mp 658 8865 1904
mp 1342 8866 1904
spec 107 17 1904
mp 8809 8867 8868
mp 1596 8869 1904
= 7 574
imp 8871 89
all 8872
imp 8873 89
* 6845 17
s 8875
= 6877 8876
imp 8877 89
all 8878
imp 8879 89
imp 8874 8880
all 8881
imp 8882 89
all 8883
imp 8884 89
= 7 1645
imp 8886 89
all 8887
imp 8888 89
* 6162 1
* 6193 17
s 8891
= 8890 8892
imp 8893 89
all 8894
imp 8895 89
imp 8889 8896
all 8897
imp 8898 89
all 8899
imp 8900 89
* 142 8876
+ 8902 17
* 6845 8903
s 8904
= 6877 8905
imp 8906 89
all 8907
imp 8908 89
imp 8874 8909
all 8910
* 17 6702
+ 8912 1
spec 8899 8913 1904
* 1574 1
= 8915 5
imp 8916 89
all 8917
imp 8918 89
s 6953
* 6538 8920
* 127 8920
+ 8922 5
* 5893 8923
s 8924
= 1 8905
* 6845 1
s 8927
* 142 8928
+ 8929 1
* 6845 8930
s 8931
* 6847 8928
= 8932 8933
* 6193 1
s 8935
* 5 8936
+ 8937 1
* 6193 8938
s 8939
* 6193 5
s 8941
* 8942 8936
= 8940 8943
all 8944
spec 1374 5893 1904
spec 8945 127 8946
spec 8934 5 8947
refl 8925
law 8949
subst 8926 8925 8921 8948 8950
imp 1889 89
* 6847 8876
= 6877 8953
imp 8954 89
all 8955
imp 8956 89
* 6193 438
s 8958
= 8915 8959
imp 8960 89
all 8961
imp 8962 89
* 8959 5
= 8915 8964
imp 8965 89
all 8966
imp 8967 89
imp 8963 8968
= 6797 17
imp 8970 89
all 8971
imp 8972 89
= 6797 69
imp 8974 89
all 8975
imp 8976 89
imp 8973 8977
all 8978
* 208 730
s 8980
spec 800 8981 1904
spec 8979 6538 8982
spec 8969 8920 8983
= 8890 8959
imp 8985 89
all 8986
imp 8987 89
imp 6874 8988
spec 8989 1 1904
spec 225 1 1904
spec 224 142 8991
spec 368 1 1904
spec 367 142 8993
mp 8874 8994 1904
mp 1908 8992 8995
mp 8952 8996 1904
mp 608 8990 8997
mp 6881 8984 8998
mp 8957 1904 8999
intro 9000
* 6193 127
s 9002
* 8959 9003
= 8890 9004
imp 9005 89
all 9006
imp 9007 89
subst 837 1 142 1904 3227
* 1645 1546
s 9010
* 9011 1
= 9012 5
imp 9013 89
all 9014
imp 9015 89
* 8920 6538
= 1 8953
* 6847 1
* 1 6847
= 9019 9020
spec 66 6538 1904
spec 9021 8920 9022
refl 8921
law 9024
subst 9018 8921 9017 9023 9025
* 5122 1
= 9027 8876
imp 9028 89
all 9029
imp 9030 89
= 9012 9003
imp 9032 89
all 9033
imp 9034 89
* 9003 5
= 9012 9036
imp 9037 89
all 9038
imp 9039 89
imp 9035 9040
* 1830 1579
s 9042
* 9043 1
= 9044 17
imp 9045 89
all 9046
imp 9047 89
= 9044 69
imp 9049 89
all 9050
imp 9051 89
imp 9048 9052
all 9053
spec 800 5093 1904
spec 9054 8920 9055
spec 9041 6538 9056
* 5093 17
= 9058 8920
spec 9029 17 1904
mp 9059 9060 1904
intro 9061
mp 9031 9057 9062
subst 9016 9017 8921 9026 9063
subst 9008 142 1 9009 9064
mp 8957 1904 9065
intro 9066
mp 8952 9001 9067
intro 9068
dne 9069
subst 8919 8921 8925 8951 9070
intro 9071
gen 9072
mp 8911 8914 9073
intro 9074
mp 8901 1904 9075
intro 9076
gen 9077
mp 8802 1904 9078
intro 9079
dne 9080
mp 8885 1904 9081
intro 9082
gen 9083
mp 8805 8870 9084
intro 9085
dne 9086
mp 8798 1904 9087
intro 9088
gen 9089
mp 8716 8783 9090
intro 9091
dne 9092
intro 9093
intro 9094
gen 9095
mp 8731 8779 9096
mp 8719 8723 9097
intro 9098
intro 9099
gen 9100
gen 9101
mp 1396 8712 9102
intro 9103
s 163
* 17 9105
+ 9106 5
* 127 9107
s 9108
= 9109 1
* 5 1008
* 1 9111
+ 2283 7786
+ 9112 9113
+ 51 9114
s 541
* 9116 9105
= 1 9117
= 9117 1
+ 51 7786
+ 51 2283
* 9120 9121
+ 51 754
+ 51 1866
* 9123 9124
= 9125 1
+ 9112 7786
+ 9121 9127
* 5 7767
+ 9129 754
+ 9124 9130
= 9131 1
+ 2283 9127
+ 51 9133
+ 1866 9130
+ 51 9135
= 9136 265
+ 9129 1
+ 1866 9138
+ 1866 1
+ 9129 9140
= 9139 9141
+ 749 8
+ 749 1
+ 5 9144
= 9143 9145
all 9146
spec 34 2283 1904
spec 9147 9112 9148
spec 9142 7786 9149
refl 9134
law 9151
subst 9137 9133 9114 9150 9152
+ 9124 1
+ 51 9140
= 9154 9155
+ 7297 1
= 9157 8617
all 9158
spec 23 51 1904
spec 9159 2283 9160
spec 9156 9127 9161
subst 9132 9134 9115 9153 9162
* 51 9121
* 7786 9121
+ 9164 9165
* 51 9124
* 754 9124
+ 9167 9168
= 9169 1
+ 9121 9165
+ 9124 9168
= 9172 9154
= 9168 1
+ 7786 9112
+ 754 1
+ 1 754
= 9176 9177
spec 15 7786 1904
spec 9178 9112 9179
* 7786 2283
+ 8081 9181
* 754 51
* 754 1866
+ 9183 9184
= 9185 1
+ 7786 9181
+ 754 9184
= 9188 9176
= 9184 1
* 1 1008
* 5 9191
* 5 7766
* 17 9193
= 9194 1
* 64 1008
spec 8090 1008 8091
* 59 1008
* 69 7766
* 1 7766
= 9199 9200
refl 9198
law 9202
subst 9201 59 64 2286 9203
= 1 9199
* 163 1
* 127 59
= 9206 9207
all 9208
spec 86 5 1904
spec 9209 1 9210
spec 84 1008 9211
subst 9205 9198 9192 9212 9203
subst 9195 9198 9196 9204 9213
subst 9195 9196 9112 9197 9214
* 17 2283
* 5 9216
* 127 1866
* 17 9218
= 9219 70
= 9218 1
* 2283 17
* 1866 1
* 5 321
= 9223 9224
spec 85 17 7636
spec 9225 17 9226
* 70 17
* 163 127
= 9229 1788
= 321 1788
spec 66 17 1904
spec 9231 1 9232
refl 9228
law 9234
subst 9230 70 2283 9233 9235
= 1 9229
spec 8020 1 8021
spec 9208 17 9238
subst 9237 9228 9216 9239 9235
subst 9221 9228 9222 9236 9240
subst 9221 9222 9191 9227 9241
refl 9217
law 9243
subst 9220 9216 9191 9242 9244
* 17 321
= 8108 9246
spec 9209 17 9210
spec 9247 2283 9248
subst 9190 9217 9192 9245 9249
subst 9190 9192 9112 9215 9250
refl 9187
law 9252
subst 9189 9181 9112 9251 9253
+ 1 9184
= 9185 9255
spec 53 7786 1904
refl 9182
law 9258
subst 9256 8081 7786 9257 9259
subst 9186 9187 9175 9254 9260
* 754 265
+ 9183 8108
= 9262 9263
* 7788 8
* 7788 5
+ 9266 8014
= 9265 9267
all 9268
spec 74 7786 1904
spec 9269 51 9270
spec 9264 2283 9271
subst 9174 9182 9175 9261 9272
subst 9174 9175 9127 9180 9273
refl 9171
law 9275
subst 9173 9165 9127 9274 9276
+ 1 9168
= 9169 9278
= 9167 1
* 51 2283
+ 898 9281
* 51 1866
+ 898 9283
= 9284 1
+ 51 9281
+ 51 9283
= 9287 265
spec 56 2283 1904
refl 9286
law 9290
subst 9288 9281 2283 9289 9291
+ 1 9283
= 9284 9293
spec 56 51 1904
refl 9282
law 9296
subst 9294 898 51 9295 9297
subst 9285 9286 9121 9292 9298
* 51 265
+ 898 55
= 9300 9301
spec 8586 51 8587
spec 9302 2283 9303
subst 9280 9282 9121 9299 9304
refl 9166
law 9306
subst 9279 9164 9121 9305 9307
subst 9170 9171 9128 9277 9308
* 9123 1
+ 55 8108
= 9310 9311
spec 7301 7786 7302
spec 9312 9121 9313
subst 9126 9166 9128 9309 9314
subst 9126 9128 9115 9163 9315
* 9120 1365
* 9123 9105
= 9318 9310
= 9105 1
+ 2283 51
+ 1 1866
= 9140 9322
spec 15 2283 1904
spec 9323 51 9324
s 2283
+ 1866 51
= 1 9327
= 9327 1
+ 2283 0
s 9330
+ 1866 0
s 9332
= 9333 208
add0 2283
law 9335
refl 9331
law 9337
subst 9334 9330 2283 9336 9338
addS 2283 0
law 9340
subst 9329 9331 9326 9339 9341
refl 9321
law 9343
subst 9328 9321 9326 9342 9344
= 9105 208
refl 1365
law 9347
subst 9346 70 2283 9233 9348
subst 9320 9326 9321 9345 9349
subst 9320 9321 9121 9325 9350
refl 9317
law 9352
subst 9319 1365 9121 9351 9353
* 1 9105
= 9117 9355
= 9116 1
+ 7786 51
spec 9178 51 9179
s 7786
+ 754 51
= 1 9361
= 9361 1
+ 7786 0
s 9364
+ 754 0
s 9366
= 9367 208
add0 7786
law 9369
refl 9365
law 9371
subst 9368 9364 7786 9370 9372
addS 7786 0
law 9374
subst 9363 9365 9360 9373 9375
refl 9358
law 9377
subst 9362 9358 9360 9376 9378
= 9116 208
spec 9231 5 9232
refl 1370
law 9382
subst 9380 69 7786 9381 9383
subst 9357 9360 9358 9379 9384
subst 9357 9358 9120 9359 9385
refl 1371
law 9387
subst 9356 1370 9120 9386 9388
subst 9119 9317 9122 9354 9389
subst 9119 9122 9115 9316 9390
subst 9118 1371 9115 9391 9388
+ 9114 51
+ 1866 754
+ 9129 9394
+ 9395 51
= 9396 1
+ 51 9113
+ 9112 9398
+ 9129 265
+ 51 9138
= 9400 9401
* 17 7791
+ 9403 8
+ 9403 1
+ 5 9405
= 9404 9406
all 9407
spec 34 9112 1904
spec 9408 51 9409
spec 9402 9113 9410
+ 9113 51
+ 9112 9412
+ 9394 51
+ 9129 9414
= 9415 9138
= 9414 1
+ 2283 9120
+ 1866 265
= 9419 9155
spec 9147 51 9148
spec 9420 7786 9421
+ 2283 9358
+ 1866 9361
= 9424 9140
refl 9423
law 9426
subst 9425 9358 9120 9359 9427
+ 9394 1
+ 1866 9176
= 9429 9430
+ 749 5
+ 9432 1
= 9433 9143
all 9434
spec 23 2283 1904
spec 9435 7786 9436
spec 9431 51 9437
subst 9417 9423 9418 9428 9438
subst 9417 9418 9398 9422 9439
refl 9413
law 9441
subst 9416 9412 9398 9440 9442
+ 9395 1
+ 9129 9429
= 9444 9445
+ 9403 5
+ 9447 1
= 9448 9404
all 9449
spec 23 9112 1904
spec 9450 9113 9451
spec 9446 51 9452
subst 9397 9413 9399 9443 9453
subst 9397 9399 9115 9411 9454
s 9114
= 1 9396
+ 9114 0
s 9458
+ 9395 0
s 9460
= 9461 208
add0 9114
law 9463
refl 9459
law 9465
subst 9462 9458 9114 9464 9466
addS 9114 0
law 9468
subst 9397 9459 9456 9467 9469
refl 9393
law 9471
subst 9457 9393 9456 9470 9472
= 9109 208
= 9108 1
* 1 7786
+ 9476 5
+ 1 9477
* 17 9478
* 5 754
+ 9480 17
+ 5 9481
* 127 9482
= 9483 1
* 17 9477
+ 70 9485
* 127 9481
+ 163 9487
= 9488 1
+ 2283 9485
+ 1866 9487
= 9491 9140
= 9487 1
* 17 9476
+ 9494 69
* 127 9480
+ 9496 541
= 9497 1
+ 9112 69
+ 9129 541
= 9500 9138
refl 9499
law 9502
subst 9501 69 7786 9381 9503
+ 1 541
= 9497 9505
= 9496 1
* 17 7786
* 1 9508
* 5 8475
= 9510 59
= 8475 1
* 7786 17
spec 9247 17 9248
* 69 17
= 8481 1788
refl 9515
law 9517
subst 9516 69 7786 9381 9518
= 1 8481
* 127 70
= 707 9521
spec 8020 5 8021
spec 9522 17 9523
subst 9520 9515 9508 9524 9518
subst 9512 9515 9513 9519 9525
subst 9512 9513 9111 9514 9526
refl 9509
law 9528
subst 9511 9508 9111 9527 9529
* 2283 7786
spec 9225 7786 9226
* 70 7786
* 163 754
= 9534 7765
refl 9533
law 9536
subst 9535 70 2283 9233 9537
= 1 9534
spec 9208 7786 9238
subst 9539 9533 9494 9540 9537
subst 9507 9533 9531 9538 9541
subst 9507 9531 9509 9532 9542
subst 9507 9509 9112 9530 9543
refl 9495
law 9545
subst 9506 9494 9112 9544 9546
subst 9498 9499 9127 9504 9547
+ 9480 1
* 127 9549
+ 9496 321
= 9550 9551
spec 7987 9476 7988
spec 9552 5 9553
subst 9493 9495 9127 9548 9554
refl 9490
law 9556
subst 9492 9485 9127 9555 9557
+ 1 9487
= 9488 9559
refl 9486
law 9561
subst 9560 70 2283 9233 9562
subst 9489 9490 9133 9558 9563
spec 7987 1 7988
spec 7146 9477 9565
subst 9484 9486 9133 9564 9566
subst 9484 9133 9114 9150 9567
= 9108 321
= 9107 1
+ 9477 1
+ 9481 5
= 9572 1
+ 9476 13
+ 9480 8
+ 5 9549
= 9575 9576
* 17 7788
+ 9578 8
+ 9578 1
+ 5 9580
= 9579 9581
all 9582
spec 34 9476 1904
spec 9583 1 9584
spec 9577 5 9585
+ 9476 8
+ 9480 18
= 9588 9549
refl 9587
law 9590
subst 9589 8 13 7346 9591
+ 9481 1
+ 9480 25
= 9593 9594
+ 9578 5
+ 9596 1
= 9597 9579
all 9598
spec 23 9476 1904
spec 9599 5 9600
spec 9595 1 9601
subst 9573 9587 9574 9592 9602
subst 9573 9574 9478 9586 9603
= 9107 13
= 9106 1
* 5 9121
* 17 9124
= 9608 1
+ 5 9476
spec 6447 9476 6448
* 5 2283
+ 7130 9612
* 17 1866
+ 7133 9614
= 9615 1
+ 5 9612
+ 17 9614
= 9618 25
= 9614 1
* 64 17
spec 8090 17 8091
* 59 17
* 69 127
= 9624 1788
refl 9623
law 9626
subst 9625 59 64 2286 9627
= 1 9624
spec 84 17 9211
subst 9629 9623 9612 9630 9627
subst 9620 9623 9621 9628 9631
subst 9620 9621 9476 9622 9632
refl 9617
law 9634
subst 9619 9612 9476 9633 9635
+ 1 9614
= 9615 9637
refl 9613
law 9639
subst 9638 7130 5 7156 9640
subst 9616 9617 9610 9636 9641
spec 7163 2283 7164
subst 9609 9613 9610 9642 9643
subst 9609 9610 9477 9611 9644
= 9106 70
refl 1366
law 9647
subst 9646 1365 9121 9351 9648
subst 9606 9607 9477 9645 9649
refl 1367
law 9651
subst 9605 1366 9477 9650 9652
subst 9570 9571 9478 9604 9653
refl 1368
law 9655
subst 9569 1367 9478 9654 9656
subst 9475 9479 9114 9568 9657
refl 1369
law 9659
subst 9474 1368 9114 9658 9660
subst 9110 9456 9393 9473 9661
subst 9110 9393 9115 9455 9662
subst 9110 9115 1371 9392 9663
gen 9664
gen 9665
gen 9666
mp 1375 9104 9667
intro 9668
* 4463 5
* 5093 1
s 9671
= 9670 9672
imp 9673 89
all 9674
imp 9675 89
imp 9676 89
all 9677
imp 9678 89
= 58 438
imp 9680 89
all 9681
spec 5890 208 1904
spec 275 1 1904
mp 275 9683 9684
= 128 142
imp 9686 89
all 9687
imp 9688 89
imp 1492 201
imp 662 9690
spec 8764 17 8765
spec 9691 127 9692
+ 208 5
= 9694 17
spec 297 5 1904
+ 6 17
= 9697 1
+ 51 13
+ 183 5
= 1 9700
= 9700 1
+ 51 17
+ 9703 5
= 9704 1
+ 51 18
= 9706 265
refl 8617
law 9708
subst 9707 8 13 7346 9709
+ 9703 1
+ 51 25
= 9711 9712
spec 9159 5 9160
spec 9713 1 9714
subst 9705 8617 9699 9710 9715
= 9700 13
= 183 1
+ 5 51
spec 6447 51 6448
+ 17 51
= 1 9721
= 9721 1
+ 5 0
s 9724
+ 17 0
s 9726
= 9727 208
add0 5
law 9729
refl 9725
law 9731
subst 9728 9724 5 9730 9732
addS 5 0
law 9734
subst 9723 9725 6 9733 9735
refl 9719
law 9737
subst 9722 9719 6 9736 9738
subst 9718 9719 7297 9720 9739
refl 7
law 9741
subst 9717 6 7297 9740 9742
subst 9702 9157 9699 9716 9743
subst 9701 7 9699 9744 9742
+ 265 5
spec 9159 1 9160
spec 9158 5 9747
= 9697 42
= 6 1
+ 1 51
spec 15 1 1904
spec 14 51 9752
= 1 9719
= 9719 1
+ 1 0
s 9756
= 9725 208
add0 1
law 9759
refl 9757
law 9761
subst 9758 9756 1 9760 9762
addS 1 0
law 9764
subst 9755 9757 208 9763 9765
refl 9751
law 9767
subst 9754 9751 208 9766 9768
subst 9750 9751 265 9753 9769
refl 9694
law 9771
subst 9749 208 265 9770 9772
subst 9698 9746 9699 9748 9773
subst 9698 9699 7 9745 9774
subst 9698 7 17 1904 9775
mp 9695 9696 9776
intro 9777
mp 299 9693 9778
mp 9689 9779 1904
mp 540 9685 9780
* 6040 5
s 9027
= 9782 9783
imp 9784 89
all 9785
imp 9786 89
imp 9787 89
all 9788
imp 9789 89
* 4463 1
* 4462 4462
* 4462 9792
s 9793
= 9791 9794
imp 9795 89
all 9796
= 265 4462
imp 9798 89
all 9799
imp 9800 89
spec 1327 1343 1904
= 265 579
imp 9803 89
all 9804
imp 9805 89
imp 269 9806
imp 6648 9807
spec 1290 183 1904
spec 9808 438 9809
mp 6644 9810 6679
mp 5937 9811 1904
mp 9801 9802 9812
* 574 1546
s 9814
* 9815 5
s 9012
= 9816 9817
imp 9818 89
all 9819
imp 9820 89
imp 9821 89
all 9822
imp 9823 89
* 572 17
* 572 6039
* 9825 9826
+ 9827 5
* 6040 9828
= 9829 9783
imp 9830 89
all 9831
imp 9832 89
* 277 4462
* 1913 9834
+ 9835 1
spec 9822 9836 1904
* 4463 9836
* 5093 9835
s 9839
= 9838 9840
spec 9831 9835 1904
= 9829 1
* 4463 9835
+ 9844 9791
* 6040 9827
+ 9846 9782
= 9847 1
+ 9844 9794
* 6039 6039
* 6039 9850
s 9851
+ 9846 9852
= 9853 1
* 1444 9835
s 9855
+ 9844 9856
* 5031 9827
s 9858
+ 9846 9859
= 9860 1
+ 4463 1444
* 9862 9835
s 9863
+ 6040 5031
* 9865 9827
s 9866
* 1 9827
s 9868
= 9867 9869
= 1 5122
= 5122 1
+ 277 183
* 9873 730
s 9874
+ 572 277
* 9876 1450
s 9877
= 9878 1
+ 4462 1444
s 9880
= 1 9865
+ 6040 1
+ 6039 1
s 9884
= 9883 9885
spec 11 4462 1904
spec 9886 1444 9887
refl 9862
law 9889
subst 9882 9862 9881 9888 9890
= 9878 208
* 9876 1
+ 582 282
= 9893 9894
+ 574 5
* 9896 1
* 574 1
+ 9898 59
= 9897 9899
all 9900
spec 80 277 1904
spec 9901 183 9902
spec 9895 730 9903
refl 9875
law 9905
subst 9892 9874 9880 9904 9906
subst 9879 9881 9862 9891 9907
s 3342
= 5122 9909
+ 277 17
s 9911
= 1 9876
addS 277 17
law 9914
refl 9873
law 9916
subst 9913 9873 9912 9915 9917
= 574 208
+ 572 127
= 1 9920
refl 9911
law 9922
subst 9921 9911 142 1904 9923
refl 572
law 9925
subst 9919 142 9911 9924 9926
subst 7308 9912 9873 9918 9927
refl 5093
law 9929
subst 9910 572 9873 9928 9930
subst 9872 9875 9862 9908 9931
subst 9871 5093 9862 9932 9930
refl 9864
law 9934
subst 9870 9862 5093 9933 9935
+ 9844 9855
s 9937
+ 9846 9858
s 9939
= 9940 208
= 1 9866
* 9865 1
* 6040 1
* 5031 1
+ 9944 9945
= 9943 9946
+ 9815 5
* 9948 1
* 9815 1
+ 9950 59
= 9949 9951
all 9952
spec 80 4463 1904
spec 9953 1444 9954
spec 9947 9835 9955
refl 9863
law 9957
subst 9942 9863 9937 9956 9958
refl 9938
law 9960
subst 9941 9937 9863 9959 9961
addS 9844 9855
law 9963
subst 9861 9938 9864 9962 9964
subst 9861 9864 9840 9936 9965
+ 9846 208
= 9853 9967
= 1 9858
= 9858 1
* 183 1913
* 730 9834
* 9971 9972
* 1450 9826
* 1 9974
= 9975 9851
* 277 9825
= 1 9977
= 9977 1
* 183 5
* 277 9980
* 277 17
* 572 9982
= 9983 582
refl 9981
law 9985
subst 9984 9980 730 1904 9986
+ 9480 1866
+ 7786 9988
+ 5 9989
= 1 9983
= 9983 1
+ 5 7786
* 7929 9993
* 7279 7769
= 9995 1
+ 9993 9988
+ 7769 1
+ 17 9176
= 9998 9999
spec 7035 7786 7036
spec 10000 9988 10001
* 51 9993
* 127 9993
+ 10003 10004
* 51 7769
* 142 7769
+ 10006 10007
= 10008 1
+ 9993 10004
+ 7769 10007
= 10011 9998
= 10007 1
+ 1866 9480
+ 1 749
= 9144 10015
spec 15 1866 1904
spec 10016 9480 10017
* 127 7786
+ 163 10019
* 142 754
+ 161 10021
= 10022 1
+ 1866 10019
+ 749 10021
= 10025 9144
= 10021 1
* 5 541
* 17 599
= 10029 70
refl 10028
law 10031
subst 10030 541 754 8182 10032
* 1866 17
* 749 1
* 17 474
= 10035 10036
spec 9209 127 9210
spec 10037 17 10038
* 163 17
* 161 127
= 10041 1788
refl 10040
law 10043
subst 10042 163 1866 8516 10044
= 1 10041
* 161 1
* 142 70
= 10047 10048
spec 8491 5 8492
spec 10049 17 10050
subst 10046 10040 10019 10051 10044
subst 10027 10040 10034 10045 10052
subst 10027 10034 10028 10039 10053
subst 10027 10028 9480 10033 10054
refl 10024
law 10056
subst 10026 10019 9480 10055 10057
+ 1 10021
= 10022 10059
refl 10020
law 10061
subst 10060 163 1866 8516 10062
subst 10023 10024 10014 10058 10063
* 142 25
+ 161 474
= 10065 10066
* 438 8
+ 439 441
= 10068 10069
all 10070
spec 74 127 1904
spec 10071 5 10072
spec 10067 7786 10073
subst 10013 10020 10014 10064 10074
subst 10013 10014 9988 10018 10075
refl 10010
law 10077
subst 10012 10004 9988 10076 10078
+ 1 10007
= 10008 10080
= 10006 1
* 51 7786
+ 1183 10083
+ 3604 8561
= 10085 1
+ 5 10083
+ 17 8561
= 10088 25
spec 56 7786 1904
refl 10087
law 10091
subst 10089 10083 7786 10090 10092
+ 1 8561
= 10085 10094
refl 10084
law 10096
subst 10095 1183 5 8575 10097
subst 10086 10087 9993 10093 10098
spec 8582 7786 8588
subst 10082 10084 9993 10099 10100
refl 10005
law 10102
subst 10081 10003 9993 10101 10103
subst 10009 10010 9997 10079 10104
spec 8683 9993 8684
subst 9996 10005 9997 10105 10106
subst 9996 9997 9990 10002 10107
* 7929 9980
* 7279 9982
= 10110 8681
= 9982 1
* 9703 5
* 7929 17
= 10114 1
+ 1183 69
+ 3604 541
= 10117 1
+ 5 69
+ 17 541
= 10120 25
refl 10119
law 10122
subst 10121 69 7786 9381 10123
= 10117 9505
refl 10116
law 10126
subst 10125 1183 5 8575 10127
subst 10118 10119 9993 10124 10128
= 8662 8665
spec 7301 17 7302
spec 10130 5 10131
subst 10115 10116 9993 10129 10132
= 9982 2283
= 277 1
spec 5575 51 5576
= 1 8136
= 8136 1
= 8141 208
add0 17
law 10140
refl 9727
law 10142
subst 10139 9726 17 10141 10143
addS 17 0
law 10145
subst 10138 9727 183 10144 10146
refl 9721
law 10148
subst 10137 9721 183 10147 10149
subst 10135 9721 9703 10136 10150
refl 9980
law 10152
subst 10134 183 9703 10151 10153
subst 10112 10113 9993 10133 10154
refl 10109
law 10156
subst 10111 9980 9993 10155 10157
* 1 9982
= 9983 10159
subst 10160 277 7929 8154 9986
subst 9992 10109 9994 10158 10161
subst 9992 9994 9990 10108 10162
subst 9991 9981 9990 10163 9986
+ 5 1866
* 9703 10165
+ 17 749
* 7929 10167
= 10168 1
+ 7786 9480
+ 10165 10170
+ 754 9578
+ 10167 10172
= 10173 1
+ 1866 10170
+ 5 10175
+ 749 10172
+ 17 10177
= 10178 25
= 10177 1
+ 7786 10014
+ 749 9578
+ 754 10182
= 10183 9176
refl 10181
law 10185
subst 10184 10014 9988 10018 10186
+ 749 9176
+ 754 9144
= 10188 10189
+ 1653 8
+ 1653 1
+ 5 10192
= 10191 10193
all 10194
spec 34 1866 1904
spec 10195 7786 10196
spec 10190 9480 10197
subst 10180 10181 9989 10187 10198
refl 10176
law 10200
subst 10179 10175 9989 10199 10201
+ 10167 1
+ 17 9144
= 10203 10204
spec 7035 1866 7036
spec 10205 10170 10206
subst 10174 10176 9990 10202 10207
* 51 10165
* 17 10165
+ 10209 10210
* 51 10167
* 127 10167
+ 10212 10213
= 10214 1
+ 10165 10210
+ 10167 10213
= 10217 10203
= 10213 1
+ 69 9614
* 127 749
+ 541 10221
= 10222 1
+ 7786 9614
+ 754 10221
= 10225 9176
= 10221 1
* 7786 127
spec 9247 127 9248
* 541 142
= 10230 3237
refl 9624
law 10232
subst 10231 69 7786 9381 10233
= 1 10230
spec 9522 127 9523
subst 10235 9624 9614 10236 10233
subst 10227 9624 10228 10234 10237
subst 10227 10228 9480 10229 10238
refl 10224
law 10240
subst 10226 9614 9480 10239 10241
+ 1 10221
= 10222 10243
refl 10220
law 10245
subst 10244 69 7786 9381 10246
subst 10223 10224 10170 10242 10247
* 127 25
+ 541 321
= 10249 10250
spec 7987 5 7988
spec 10251 1866 10252
subst 10219 10220 10170 10248 10253
refl 10216
law 10255
subst 10218 10210 10170 10254 10256
+ 1 10213
= 10214 10258
= 10212 1
+ 1183 9283
* 51 749
+ 3604 10262
= 10263 1
+ 5 9283
+ 17 10262
= 10266 25
spec 56 1866 1904
refl 10265
law 10269
subst 10267 9283 1866 10268 10270
+ 1 10262
= 10263 10272
refl 10261
law 10274
subst 10273 1183 5 8575 10275
subst 10264 10265 10165 10271 10276
spec 8582 1866 8588
subst 10260 10261 10165 10277 10278
refl 10211
law 10280
subst 10259 10209 10165 10279 10281
subst 10215 10216 10171 10257 10282
spec 10130 10165 10131
subst 10169 10211 10171 10283 10284
subst 10169 10171 9990 10208 10285
* 9703 1913
* 7929 9825
= 10288 8662
= 9825 1
* 7929 5
* 7279 17
= 10292 1
+ 1183 163
+ 3604 161
= 10295 1
+ 5 163
+ 17 161
= 10298 25
refl 10297
law 10300
subst 10299 163 1866 8516 10301
+ 1 161
= 10295 10303
refl 10294
law 10305
subst 10304 1183 5 8575 10306
subst 10296 10297 10165 10302 10307
spec 8683 5 8684
subst 10293 10294 10165 10308 10309
= 9825 2283
refl 1913
law 10312
subst 10311 277 7929 8154 10313
subst 10290 10291 10165 10310 10314
refl 10287
law 10316
subst 10289 1913 10165 10315 10317
* 1 9825
= 9977 10319
refl 9971
law 10321
subst 10320 183 9703 10151 10322
subst 9979 10287 10166 10318 10323
subst 9979 10166 9990 10286 10324
subst 9979 9990 9981 10164 10325
subst 9979 9981 4462 9987 10326
subst 9978 9971 4462 10327 10322
* 6039 1
= 10329 9851
= 1 9974
= 9974 1
* 730 277
* 10333 4462
* 1450 572
* 10335 6039
* 1 6039
= 10336 10337
= 2693 3342
spec 66 730 1904
spec 10339 277 10340
refl 10334
law 10342
subst 10338 10333 4462 10341 10343
= 1 10336
* 10335 1
* 1450 582
= 10346 10347
* 1546 5
* 10349 1
* 1546 59
= 10350 10351
all 10352
spec 86 730 1904
spec 10353 277 10354
spec 10348 4462 10355
subst 10345 10334 9972 10356 10343
subst 10332 10334 9792 10344 10357
refl 9972
law 10359
subst 10331 9972 9792 10358 10360
refl 9793
law 10362
subst 10330 9792 9972 10361 10363
subst 9976 4462 9971 10328 10364
* 9825 1
* 5031 10366
* 9977 2693
= 10367 10368
* 5077 59
* 1546 1
* 579 10371
= 10370 10372
all 10373
* 3518 59
* 1761 70
= 10375 10376
all 10377
all 10378
spec 1334 183 1904
spec 10379 730 10380
spec 10374 1913 10381
spec 10369 9834 10382
subst 9970 9973 9793 10365 10383
refl 9855
law 10385
subst 9969 9855 9793 10384 10386
refl 9849
law 10388
subst 9968 9793 9855 10387 10389
subst 9854 9857 9840 9966 10390
+ 9846 1
= 9847 10392
refl 9845
law 10394
subst 10393 9791 9794 1904 10395
subst 9848 9849 9840 10391 10396
+ 9827 1
* 6040 10398
+ 9846 9944
= 10399 10400
* 9815 8
+ 9816 9950
= 10402 10403
all 10404
spec 74 4463 1904
spec 10405 9835 10406
spec 10401 1 10407
subst 9843 9845 9840 10397 10408
mp 9841 9842 10409
intro 10410
mp 9833 9837 10411
intro 10412
mp 9824 1904 10413
intro 10414
gen 10415
mp 9797 9813 10416
intro 10417
dne 10418
mp 9790 1904 10419
intro 10420
gen 10421
mp 9682 9781 10422
intro 10423
dne 10424
mp 9679 1904 10425
intro 10426
gen 10427
mp 348 1904 10428
intro 10429
dne 10430
intro 10431
intro 10432
intro 10433
intro 10434
gen 10435
gen 10436
gen 10437
gen 10438
mp 1364 9669 10439
intro 10440
* 599 69
= 10442 1
* 127 83
* 127 69
* 142 10445
= 10446 1
* 127 8089
* 161 163
= 1 10449
spec 10049 70 10050
refl 1330
law 10452
subst 10450 1330 10448 10451 10453
= 10446 474
= 10445 1
* 17 163
= 1 10457
= 10457 1
= 10457 70
refl 8089
law 10461
subst 10460 70 2283 9233 10462
subst 10459 9612 9476 9633 10463
subst 10458 8089 9476 10464 10462
* 17 64
= 10019 1
* 1 69
= 10028 59
refl 10468
law 10470
subst 10469 69 7786 9381 10471
* 2283 5
spec 9225 5 9226
* 70 5
= 10040 2283
refl 10475
law 10477
subst 10476 70 2283 9233 10478
= 1 10040
spec 9208 5 9238
subst 10480 10475 10466 10481 10478
subst 10467 10475 10473 10479 10482
subst 10467 10473 10468 10474 10483
subst 10467 10468 9476 10472 10484
= 10445 321
refl 83
law 10487
subst 10486 59 64 2286 10488
subst 10456 10466 9476 10485 10489
subst 10456 9476 8089 10465 10490
refl 10444
law 10492
subst 10455 83 8089 10491 10493
subst 10447 10448 1330 10454 10494
spec 8490 59 8493
subst 10443 10444 1330 10495 10496
gen 10497
gen 10498
gen 10499
gen 10500
mp 1335 10441 10501
intro 10502
spec 270 1 1904
mp 269 10504 1904
* 183 1
* 17 1008
s 10507
= 10506 10508
imp 10509 89
all 10510
imp 10511 89
s 59
* 6 10513
= 10514 1322
spec 10510 10513 1904
s 64
* 208 10517
* 1 1
* 1 10519
s 10520
= 10518 10521
subst 340 5 208 1904 2172
* 6 5
s 10524
* 4710 10525
= 10526 1
+ 10519 10520
+ 10519 10528
+ 10519 10529
+ 1 10530
+ 1 10531
+ 1 10532
+ 51 10533
+ 51 10534
* 208 208
* 208 10536
s 10537
* 6 913
s 10539
= 1 10540
= 10540 1
+ 10534 51
+ 910 1321
+ 910 10544
+ 910 10545
+ 5 10546
+ 5 10547
+ 5 10548
+ 51 10549
+ 10550 51
= 10551 1
+ 10533 51
+ 51 10553
+ 10549 51
+ 51 10555
= 10556 265
= 10555 1
+ 51 10532
+ 1 10559
spec 8618 10532 8620
+ 10532 51
+ 1 10562
+ 10548 51
+ 5 10564
= 10565 8
= 10564 1
+ 51 10531
+ 1 10568
spec 8618 10531 8620
+ 10531 51
+ 1 10571
+ 10547 51
+ 5 10573
= 10574 8
= 10573 1
+ 51 10530
+ 1 10577
spec 8618 10530 8620
+ 10530 51
+ 1 10580
+ 10546 51
+ 5 10582
= 10583 8
= 10582 1
+ 51 10529
+ 10519 10586
+ 910 265
+ 51 919
= 10588 10589
+ 1008 8
+ 5 1009
= 10591 10592
all 10593
spec 34 10519 1904
spec 10594 51 10595
spec 10590 10529 10596
+ 10529 51
+ 10519 10598
+ 10545 51
+ 910 10600
= 10601 919
= 10600 1
+ 51 10528
+ 10519 10604
spec 10590 10528 10596
+ 10528 51
+ 10519 10607
+ 10544 51
+ 910 10609
= 10610 919
= 10609 1
+ 51 10520
+ 10519 10613
spec 10590 10520 10596
+ 10520 51
+ 10519 10616
+ 1321 51
+ 910 10618
= 10619 919
+ 1321 1
+ 1 1321
= 10621 10622
spec 15 10520 1904
spec 10623 51 10624
refl 10617
law 10626
subst 10620 10616 10613 10625 10627
+ 10544 1
+ 910 10621
= 10629 10630
+ 1008 5
+ 10632 1
= 10633 10591
all 10634
spec 23 10519 1904
spec 10635 10520 10636
spec 10631 51 10637
subst 10612 10617 10614 10628 10638
subst 10612 10614 10604 10615 10639
refl 10608
law 10641
subst 10611 10607 10604 10640 10642
+ 10545 1
+ 910 10629
= 10644 10645
spec 10635 10528 10636
spec 10646 51 10647
subst 10603 10608 10605 10643 10648
subst 10603 10605 10586 10606 10649
refl 10599
law 10651
subst 10602 10598 10586 10650 10652
+ 10546 1
+ 910 10644
= 10654 10655
spec 10635 10529 10636
spec 10656 51 10657
subst 10585 10599 10587 10653 10658
subst 10585 10587 10577 10597 10659
refl 10581
law 10661
subst 10584 10580 10577 10660 10662
+ 10547 1
+ 5 10654
= 10664 10665
spec 22 10530 7078
spec 10666 51 10667
subst 10576 10581 10578 10663 10668
subst 10576 10578 10568 10579 10669
refl 10572
law 10671
subst 10575 10571 10568 10670 10672
+ 10548 1
+ 5 10664
= 10674 10675
spec 22 10531 7078
spec 10676 51 10677
subst 10567 10572 10569 10673 10678
subst 10567 10569 10559 10570 10679
refl 10563
law 10681
subst 10566 10562 10559 10680 10682
+ 10549 1
+ 5 10674
= 10684 10685
spec 22 10532 7078
spec 10686 51 10687
subst 10558 10563 10560 10683 10688
subst 10558 10560 10534 10561 10689
refl 10554
law 10691
subst 10557 10553 10534 10690 10692
+ 10550 1
+ 51 10684
= 10694 10695
spec 9159 10533 9160
spec 10696 51 10697
subst 10552 10554 10535 10693 10698
s 10534
= 1 10551
+ 10534 0
s 10702
+ 10550 0
s 10704
= 10705 208
add0 10534
law 10707
refl 10703
law 10709
subst 10706 10702 10534 10708 10710
addS 10534 0
law 10712
subst 10552 10703 10700 10711 10713
refl 10543
law 10715
subst 10701 10543 10700 10714 10716
= 10540 208
= 10539 1
+ 1 10519
+ 1 10720
+ 51 10721
* 265 10722
+ 5 910
+ 5 10724
+ 51 10725
* 7297 10726
= 10727 1
+ 1 10529
+ 10722 10729
+ 5 10545
+ 10726 10731
= 10732 1
+ 10721 10729
+ 51 10734
+ 10725 10731
+ 51 10736
= 10737 265
= 10736 1
+ 10720 10729
+ 1 10740
+ 10724 10731
+ 5 10742
= 10743 8
= 10742 1
+ 10519 10729
+ 1 10746
+ 910 10731
+ 5 10748
= 10749 8
+ 910 8
+ 5 919
= 10751 10752
spec 10594 1 10595
spec 10753 10529 10754
refl 10747
law 10756
subst 10750 10746 10531 10755 10757
+ 10724 1
= 10759 10752
spec 22 10519 7078
spec 10760 10729 10761
subst 10745 10747 10532 10758 10762
refl 10741
law 10764
subst 10744 10740 10532 10763 10765
+ 10725 1
+ 5 10759
= 10767 10768
spec 22 10720 7078
spec 10769 10729 10770
subst 10739 10741 10533 10766 10771
refl 10735
law 10773
subst 10738 10734 10533 10772 10774
+ 10726 1
+ 51 10767
= 10776 10777
spec 9159 10721 9160
spec 10778 10729 10779
subst 10733 10735 10534 10775 10780
* 51 10722
* 1 10722
+ 10782 10783
* 51 10726
* 5 10726
+ 10785 10786
= 10787 1
+ 10722 10783
+ 10726 10786
= 10790 10776
= 10786 1
* 1 10721
+ 52 10793
* 5 10725
+ 7130 10795
= 10796 1
+ 1 10793
+ 5 10795
= 10799 8
= 10795 1
* 1 10720
+ 10519 10802
* 5 10724
+ 910 10804
= 10805 919
* 5 8
+ 910 59
= 10807 10808
spec 73 1 7184
spec 10809 10519 10810
refl 10803
law 10812
subst 10806 10802 10528 10811 10813
spec 10809 10720 10810
subst 10801 10803 10529 10814 10815
refl 10798
law 10817
subst 10800 10793 10529 10816 10818
+ 1 10795
= 10796 10820
refl 10794
law 10822
subst 10821 52 1 7192 10823
subst 10797 10798 10729 10819 10824
spec 7199 10721 7200
subst 10792 10794 10729 10825 10826
refl 10789
law 10828
subst 10791 10783 10729 10827 10829
+ 1 10786
= 10787 10831
= 10785 1
* 51 10721
+ 898 10834
* 51 10725
+ 898 10836
= 10837 1
+ 51 10834
+ 51 10836
= 10840 265
= 10836 1
* 51 10720
+ 55 10843
* 51 10724
+ 1183 10845
= 10846 1
+ 1 10843
+ 5 10845
= 10849 8
= 10845 1
* 51 10519
+ 55 10852
* 51 910
+ 1183 10854
= 10855 1
+ 1 10852
+ 5 10854
= 10858 8
spec 56 10519 1904
refl 10857
law 10861
subst 10859 10852 10519 10860 10862
+ 1 10854
= 10855 10864
refl 10853
law 10866
subst 10865 55 1 7696 10867
subst 10856 10857 10720 10863 10868
spec 8586 1 8587
spec 8585 10519 10870
subst 10851 10853 10720 10869 10871
refl 10848
law 10873
subst 10850 10843 10720 10872 10874
+ 1 10845
= 10846 10876
refl 10844
law 10878
subst 10877 55 1 7696 10879
subst 10847 10848 10721 10875 10880
spec 8585 10720 10870
subst 10842 10844 10721 10881 10882
refl 10839
law 10884
subst 10841 10834 10721 10883 10885
+ 1 10836
= 10837 10887
refl 10835
law 10889
subst 10888 898 51 9295 10890
subst 10838 10839 10722 10886 10891
spec 9302 10721 9303
subst 10833 10835 10722 10892 10893
refl 10784
law 10895
subst 10832 10782 10722 10894 10896
subst 10788 10789 10730 10830 10897
spec 7301 1 7302
spec 7300 10722 10899
subst 10728 10784 10730 10898 10900
subst 10728 10730 10534 10781 10901
* 265 10536
* 7297 913
= 10904 7298
= 913 1
* 265 265
* 7297 7297
= 10908 1
+ 265 10720
spec 9158 10720 9747
* 1 265
+ 9300 10912
* 51 7297
* 5 7297
+ 10914 10915
= 10916 1
+ 265 10912
+ 7297 10915
= 10919 9157
= 10915 1
+ 52 10519
+ 7130 910
+ 1 910
= 10923 10924
refl 10922
law 10926
subst 10925 52 1 7192 10927
spec 7199 1 7200
subst 10921 10922 10720 10928 10929
refl 10918
law 10931
subst 10920 10912 10720 10930 10932
+ 1 10915
= 10916 10934
= 10914 1
+ 898 1183
= 10937 1
+ 51 55
+ 51 1183
= 10940 265
refl 10939
law 10942
subst 10941 55 1 7696 10943
+ 1 1183
= 10937 10945
refl 9301
law 10947
subst 10946 898 51 9295 10948
subst 10938 10939 265 10944 10949
spec 9302 1 9303
subst 10936 9301 265 10950 10951
refl 10913
law 10953
subst 10935 9300 265 10952 10954
subst 10917 10918 10910 10933 10955
spec 7300 265 10899
subst 10909 10913 10910 10956 10957
subst 10909 10910 10722 10911 10958
* 265 208
* 7297 6
= 10961 7298
refl 10960
law 10963
subst 10962 208 265 9770 10964
* 1 6
= 913 10966
refl 10536
law 10968
subst 10967 208 265 9770 10969
subst 10906 10960 10907 10965 10970
subst 10906 10907 10722 10959 10971
refl 10903
law 10973
subst 10905 10536 10722 10972 10974
* 1 913
= 10539 10976
refl 10537
law 10978
subst 10977 208 265 9770 10979
subst 10719 10903 10723 10975 10980
subst 10719 10723 10534 10902 10981
refl 10538
law 10983
subst 10718 10537 10534 10982 10984
subst 10542 10700 10543 10717 10985
subst 10542 10543 10535 10699 10986
subst 10541 10538 10535 10987 10984
+ 51 265
+ 51 10720
* 10989 10990
+ 51 7297
+ 51 10724
* 10992 10993
= 10994 1
+ 1 10729
+ 51 10996
+ 10990 10997
+ 5 10731
+ 51 10999
+ 10993 11000
= 11001 1
+ 10720 10997
+ 51 11003
+ 10724 11000
+ 51 11005
= 11006 265
= 11005 1
+ 10519 10997
+ 1 11009
+ 910 11000
+ 5 11011
= 11012 8
= 11011 1
+ 10519 10996
+ 51 11015
+ 910 10999
+ 51 11017
= 11018 265
= 11017 1
spec 10753 10729 10754
subst 11020 10747 10532 10758 11021
refl 11016
law 11023
subst 11019 11015 10532 11022 11024
spec 10590 10996 10596
subst 11014 11016 10559 11025 11026
refl 11010
law 11028
subst 11013 11009 10559 11027 11029
spec 10760 10997 10761
subst 11008 11010 10560 11030 11031
subst 11008 10560 10534 10561 11032
refl 11004
law 11034
subst 11007 11003 10534 11033 11035
+ 10993 1
+ 51 10759
= 11037 11038
spec 9159 10720 9160
spec 11039 10997 11040
subst 11002 11004 10535 11036 11041
* 51 10990
* 265 10990
+ 11043 11044
* 51 10993
* 7297 10993
+ 11046 11047
= 11048 1
+ 10990 11044
+ 10993 11047
= 11051 11037
= 11047 1
+ 1 10528
+ 10990 11054
+ 5 10544
+ 10993 11056
= 11057 1
+ 10720 11054
+ 51 11059
+ 10724 11056
+ 51 11061
= 11062 265
= 11061 1
+ 10519 11054
+ 1 11065
+ 910 11056
+ 5 11067
= 11068 8
spec 10753 10528 10754
refl 11066
law 11071
subst 11069 11065 10729 11070 11072
spec 10760 11054 10761
subst 11064 11066 10996 11073 11074
refl 11060
law 11076
subst 11063 11059 10996 11075 11077
spec 11039 11054 11040
subst 11058 11060 10997 11078 11079
* 1 10990
+ 11043 11081
* 5 10993
+ 11046 11083
= 11084 1
+ 10990 11081
+ 10993 11083
= 11087 11037
= 11083 1
+ 52 10802
+ 7130 10804
= 11091 1
+ 1 10802
+ 5 10804
= 11094 8
refl 11093
law 11096
subst 11095 10802 10528 10811 11097
+ 1 10804
= 11091 11099
refl 11090
law 11101
subst 11100 52 1 7192 11102
subst 11092 11093 11054 11098 11103
spec 7199 10720 7200
subst 11089 11090 11054 11104 11105
refl 11086
law 11107
subst 11088 11081 11054 11106 11108
+ 1 11083
= 11084 11110
= 11046 1
+ 898 10843
+ 898 10845
= 11114 1
+ 51 10843
+ 51 10845
= 11117 265
refl 11116
law 11119
subst 11118 10843 10720 10872 11120
= 11114 10876
refl 11113
law 11123
subst 11122 898 51 9295 11124
subst 11115 11116 10990 11121 11125
spec 9302 10720 9303
subst 11112 11113 10990 11126 11127
refl 11082
law 11129
subst 11111 11043 10990 11128 11130
subst 11085 11086 11055 11109 11131
spec 7300 10990 10899
subst 11053 11082 11055 11132 11133
subst 11053 11055 10997 11080 11134
refl 11050
law 11136
subst 11052 11044 10997 11135 11137
+ 1 11047
= 11048 11139
refl 11045
law 11141
subst 11140 11043 10990 11128 11142
subst 11049 11050 10998 11138 11143
* 10992 1
+ 55 7298
= 11145 11146
spec 7301 265 7302
spec 11147 10990 11148
subst 10995 11045 10998 11144 11149
subst 10995 10998 10535 11042 11150
* 208 1
s 11152
* 10989 11153
* 10992 10525
= 11155 11145
= 10525 1
+ 10720 51
+ 10724 51
= 11159 1
+ 51 10519
+ 1 11161
spec 8618 10519 8620
+ 10519 51
+ 1 11164
+ 910 51
+ 5 11166
= 11167 8
= 919 10924
spec 15 10519 1904
spec 11169 51 11170
refl 11165
law 11172
subst 11168 11164 11161 11171 11173
spec 10760 51 10761
subst 11160 11165 11162 11174 11175
subst 11160 11162 10990 11163 11176
s 10720
= 1 11159
+ 10720 0
s 11180
+ 10724 0
s 11182
= 11183 208
add0 10720
law 11185
refl 11181
law 11187
subst 11184 11180 10720 11186 11188
addS 10720 0
law 11190
subst 11160 11181 11178 11189 11191
refl 11158
law 11193
subst 11179 11158 11178 11192 11194
= 10525 208
= 10524 1
* 265 1
* 7297 5
= 11199 1
+ 55 10519
+ 1183 910
= 11202 10924
refl 11201
law 11204
subst 11203 55 1 7696 11205
spec 7300 1 10899
subst 11200 11201 10720 11206 11207
= 10524 64
refl 11152
law 11210
subst 11209 208 265 9770 11211
subst 11197 11198 10720 11208 11212
refl 11153
law 11214
subst 11196 11152 10720 11213 11215
subst 11157 11178 11158 11195 11216
subst 11157 11158 10990 11177 11217
refl 11154
law 11219
subst 11156 11153 10990 11218 11220
* 1 10525
= 10526 11222
s 208
= 4710 1
+ 265 51
+ 7297 51
= 11227 1
+ 51 9751
+ 51 9719
= 11230 265
refl 11229
law 11232
subst 11231 9751 265 9753 11233
spec 9158 51 9747
subst 11228 11229 10989 11234 11235
s 265
= 1 11227
+ 265 0
s 11239
+ 7297 0
s 11241
= 11242 208
add0 265
law 11244
refl 11240
law 11246
subst 11243 11239 265 11245 11247
addS 265 0
law 11249
subst 11228 11240 11237 11248 11250
refl 11226
law 11252
subst 11238 11226 11237 11251 11253
= 4710 208
refl 11224
law 11256
subst 11255 208 265 9770 11257
subst 11225 11237 11226 11254 11258
subst 11225 11226 10989 11236 11259
* 11224 11153
refl 11261
law 11262
subst 11223 11224 10989 11260 11263
subst 10527 11154 10991 11221 11264
subst 10527 10991 10535 11151 11265
subst 10527 10535 10538 10988 11266
subst 10522 208 5 10523 11267
mp 10515 10516 11268
intro 11269
mp 10512 1904 11270
intro 11271
gen 11272
mp 211 10505 11273
intro 11274
dne 11275
intro 11276
gen 11277
mp 1328 10503 11278
intro 11279
imp 1143 89
all 11281
+ 1410 5
= 11283 17
imp 11284 89
all 11285
imp 11286 89
imp 11287 89
imp 1167 11288
imp 11289 89
imp 11290 89
all 11291
imp 11292 89
* 208 5
spec 294 11294 1904
spec 11293 17 11295
imp 1175 89
all 11297
imp 11298 89
spec 11297 1 1904
= 11283 438
imp 11301 89
all 11302
imp 11303 89
imp 11304 89
imp 1167 11305
imp 11306 89
imp 11307 1175
* 1344 1
+ 11309 5
= 11310 730
imp 11311 89
all 11312
imp 11313 89
imp 11314 89
imp 4164 11315
imp 11316 89
imp 11317 4173
all 11318
= 1136 1450
imp 11320 89
all 11321
imp 11322 89
imp 11323 89
imp 1125 11324
imp 11325 89
= 1450 1127
imp 11327 89
all 11328
imp 11329 89
imp 11330 89
imp 1125 11331
imp 11332 89
imp 11326 11333
all 11334
all 11335
spec 1313 127 1904
spec 11336 17 11337
spec 11319 5 11338
spec 11308 1 11339
mp 1143 11340 1904
mp 1134 11300 11341
intro 11342
mp 11299 1904 11343
intro 11344
gen 11345
mp 11282 11296 11346
intro 11347
dne 11348
gen 11349
gen 11350
gen 11351
mp 1320 11280 11352
intro 11353
mp 1125 1904 1904
intro 11355
intro 11356
mp 1142 1904 11357
intro 11358
dne 11359
mp 1125 1904 11360
mp 1140 1904 1904
intro 11362
intro 11363
mp 1142 1904 11364
intro 11365
dne 11366
spec 1158 1 1904
= 438 1
+ 6524 17
= 11370 42
= 1410 1155
spec 66 1121 1904
spec 11372 1 11373
refl 1136
law 11375
subst 11371 1135 1126 11374 11376
= 1 11370
subst 11378 1136 142 1904 11376
subst 11369 1136 1127 11377 11379
mp 1128 11368 11380
intro 11381
mp 1160 1904 11382
intro 11383
gen 11384
mp 1139 11367 11385
intro 11386
dne 11387
mp 1131 11361 11388
intro 11389
intro 11390
gen 11391
gen 11392
gen 11393
gen 11394
mp 1314 11354 11395
intro 11396
= 8 277
imp 11398 89
all 11399
imp 11400 89
imp 11401 254
imp 269 11402
all 11403
imp 11404 1299
imp 11405 89
imp 11406 89
imp 269 11407
imp 11408 89
imp 11409 89
all 11410
imp 11411 89
imp 1307 11412
all 11413
imp 248 254
imp 269 11415
all 11416
imp 11417 215
imp 11418 89
imp 11419 89
imp 269 11420
imp 11421 89
imp 11422 89
all 11423
imp 11424 89
ind 1307
= 59 183
imp 11427 89
all 11428
imp 11429 89
imp 248 11430
imp 269 11431
all 11432
imp 117 89
imp 11433 11434
imp 11435 89
imp 11436 89
imp 275 11437
imp 11438 89
spec 11423 208 1904
mp 275 1904 9684
= 265 0
imp 11442 89
all 11443
imp 11444 89
spec 196 0 1904
imp 123 269
imp 345 11447
all 11448
spec 140 51 1904
spec 11449 1 11450
spec 11448 0 11451
mp 269 11452 1904
mp 248 11453 1904
mp 11445 11446 11454
intro 11455
dne 11456
intro 11457
intro 11458
gen 11459
mp 11433 1904 11460
mp 117 11461 6414
intro 11462
mp 11436 11441 11463
intro 11464
mp 11439 11440 11465
intro 11466
mp 11425 11426 11467
= 8 572
imp 11469 89
all 11470
imp 11471 89
imp 11472 254
imp 269 11473
all 11474
imp 1492 89
imp 11475 11476
imp 11477 89
imp 11478 89
imp 269 11479
imp 11480 89
imp 11481 89
all 11482
imp 11483 89
* 5 183
= 265 11485
imp 11486 89
all 11487
imp 11488 89
* 17 277
= 59 11490
imp 11491 89
all 11492
imp 11493 89
imp 11401 11494
imp 269 11495
all 11496
= 128 11485
imp 11498 89
all 11499
imp 11500 89
imp 11501 89
imp 11497 11502
imp 11503 89
imp 11504 89
imp 11489 11505
imp 11506 89
spec 11482 10966 1904
= 265 183
imp 11509 89
all 11510
imp 11511 89
spec 1290 1 1904
spec 1289 6 11513
mp 269 11514 1904
spec 275 5 1904
mp 11512 11515 11516
mp 11489 1904 11517
= 1 183
imp 11519 89
= 70 163
imp 11521 89
all 11522
imp 11523 89
imp 2153 11524
spec 800 1 1904
spec 799 5 11526
spec 11525 183 11527
imp 1339 373
imp 269 11529
spec 11530 1 1904
mp 269 11531 1904
spec 367 17 8993
spec 224 183 8991
mp 11401 11534 1904
mp 11520 11535 1904
mp 281 11533 11536
mp 1295 11532 11537
mp 254 11528 11538
mp 11494 1904 11539
intro 11540
= 64 11485
spec 11492 5 1904
= 2283 11490
subst 837 1 183 1904 3227
* 1 277
= 282 11546
spec 66 183 1904
spec 11547 5 11548
subst 11544 183 1 11545 11549
mp 11542 11543 11550
intro 11551
mp 11494 1904 11552
intro 11553
mp 11520 11541 11554
intro 11555
dne 11556
intro 11557
intro 11558
gen 11559
mp 11497 1904 11560
= 8 11485
imp 11562 89
all 11563
imp 11564 89
spec 5567 1 5568
spec 6589 10966 11566
mp 136 11567 1904
spec 874 1 1904
spec 873 6 11569
mp 11512 11570 11516
mp 11565 11568 11571
mp 11501 11561 11572
intro 11573
mp 11504 11518 11574
intro 11575
mp 11507 11508 11576
intro 11577
intro 11578
mp 136 1904 1904
intro 11580
intro 11581
mp 1300 1904 11582
intro 11583
dne 11584
mp 136 11579 11585
intro 11586
mp 1298 1904 1904
intro 11588
intro 11589
mp 1300 1904 11590
intro 11591
dne 11592
mp 1298 11587 11593
intro 11594
mp 1301 1904 1904
intro 11596
intro 11597
mp 1303 1904 11598
intro 11599
dne 11600
mp 1301 11595 11601
intro 11602
mp 1303 1904 2211
intro 11604
dne 11605
mp 269 11603 11606
intro 11607
mp 1304 11608 1904
mp 11484 1904 11609
intro 11610
gen 11611
mp 1306 1904 11612
intro 11613
dne 11614
intro 11615
gen 11616
mp 11414 11468 11617
gen 11618
mp 1309 11397 11619
intro 11620
+ 898 1
= 11622 69
imp 11623 89
all 11624
imp 11625 89
= 11622 5
imp 11627 89
all 11628
imp 11629 89
imp 11630 269
imp 902 11631
spec 11449 898 11450
spec 11632 59 11633
= 51 898
imp 2159 269
spec 125 51 1904
spec 11636 898 11637
= 1 898
refl 898
law 11640
subst 11639 898 51 9295 11641
mp 11635 11638 11642
mp 902 11634 11643
= 11622 163
imp 11645 89
all 11646
imp 11647 89
imp 269 11648
imp 320 11649
= 6659 472
imp 11651 89
all 11652
imp 11653 89
imp 123 11654
imp 658 11655
all 11656
spec 6674 5 6675
spec 11657 51 11658
spec 11650 1 11659
mp 345 11660 1904
mp 269 11661 1904
mp 11626 11644 11662
intro 11663
intro 11664
gen 11665
gen 11666
mp 1291 11621 11667
intro 11668
= 51 1190
imp 11670 89
all 11671
imp 11672 89
imp 11673 89
imp 1188 11674
imp 11675 89
= 51 1127
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
imp 1125 11681
imp 11682 89
s 2648
+ 11684 1
= 11685 1207
imp 11686 89
all 11687
imp 11688 89
+ 1212 2648
= 51 11690
imp 11691 89
all 11692
imp 11693 89
imp 11694 89
imp 11689 11695
imp 11696 89
imp 11683 11697
imp 1201 11698
all 11699
all 11700
imp 11676 89
imp 11701 11702
imp 11703 89
imp 11704 89
imp 11676 11705
imp 11706 89
imp 11707 89
all 11708
imp 11709 89
spec 1280 51 1904
s 898
= 831 11712
imp 11713 89
all 11714
imp 11715 89
* 1 11712
+ 11717 51
= 51 11718
imp 11719 89
all 11720
imp 11721 89
imp 11722 89
imp 11716 11723
imp 11724 89
* 183 51
s 11726
= 7 11727
imp 11728 89
all 11729
imp 11730 89
* 1 11727
+ 11732 5
= 51 11733
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
imp 11731 11738
imp 11739 89
s 1866
+ 11741 1
* 1205 51
s 11743
= 11742 11744
imp 11745 89
all 11746
imp 11747 89
* 1 11744
+ 11749 1866
= 51 11750
imp 11751 89
all 11752
imp 11753 89
imp 11754 89
imp 11748 11755
imp 11756 89
imp 11740 11757
imp 1201 11758
all 11759
all 11760
imp 11725 89
imp 11761 11762
imp 11763 89
imp 11764 89
imp 11725 11765
imp 11766 89
spec 11708 51 1904
+ 830 0
= 11769 11712
spec 11714 0 1904
= 11769 1
+ 51 51
= 1 11712
= 11712 1
= 1 11773
= 11773 1
+ 51 0
s 11778
= 11779 208
add0 51
law 11781
refl 11779
law 11783
subst 11780 11778 51 11782 11784
addS 51 0
law 11786
subst 11777 11779 830 11785 11787
refl 11773
law 11789
subst 11776 11773 830 11788 11790
= 11712 208
refl 11712
law 11793
subst 11792 898 51 9295 11794
subst 11775 830 11773 11791 11795
subst 11774 11712 11773 11796 11794
+ 11773 0
add0 11773
law 11799
= 11769 9756
refl 11769
law 11802
subst 11801 830 11773 11791 11803
subst 11772 11798 11773 11800 11804
subst 11772 11773 11712 11797 11805
mp 11770 11771 11806
intro 11807
mp 11716 1904 11808
* 0 11712
+ 11810 51
= 51 11811
spec 11720 0 1904
= 1 11811
= 11811 1
+ 0 51
spec 3 51 1904
= 11811 9751
= 11810 1
* 0 11773
spec 49 11773 1904
= 11810 48
refl 11810
law 11823
subst 11822 11712 11773 11796 11824
subst 11819 11820 0 11821 11825
refl 11811
law 11827
subst 11818 11810 0 11826 11828
subst 11815 11816 51 11817 11829
subst 11814 11811 51 11830 11828
mp 11812 11813 11831
intro 11832
mp 11722 11809 11833
intro 11834
mp 11725 1904 11835
mp 11761 1904 5818
mp 11725 11837 11835
intro 11838
mp 11764 11836 11839
intro 11840
mp 11767 11768 11841
intro 11842
mp 11710 11711 11843
intro 11844
gen 11845
mp 1283 11669 11846
intro 11847
= 573 3605
imp 11849 89
all 11850
imp 11851 89
+ 3610 142
= 127 11853
imp 11854 89
all 11855
imp 11856 89
imp 11857 89
imp 11852 11858
imp 11859 89
= 127 1
imp 4376 11861
imp 11860 11862
= 184 4328
imp 11864 89
all 11865
imp 11866 89
+ 4333 17
= 142 11868
imp 11869 89
all 11870
imp 11871 89
imp 11872 89
imp 11867 11873
imp 11874 89
= 7 4328
imp 11876 89
all 11877
imp 11878 89
+ 4333 5
= 142 11880
imp 11881 89
all 11882
imp 11883 89
imp 11884 89
imp 11879 11885
imp 11886 89
imp 11887 119
imp 11875 11888
all 11889
= 730 1156
imp 11891 89
all 11892
imp 11893 89
imp 11894 89
imp 1154 11895
imp 11896 89
= 730 1168
imp 11898 89
all 11899
imp 11900 89
imp 11901 89
imp 1167 11902
imp 11903 89
imp 11904 119
imp 11897 11905
all 11906
all 11907
all 11908
spec 1181 5 1904
spec 11909 1 11910
spec 1179 0 11911
spec 11890 17 11912
spec 11863 51 11913
mp 1236 11914 1904
mp 1197 11915 1904
intro 11916
mp 1236 1904 1904
intro 11918
intro 11919
mp 1238 1904 11920
intro 11921
dne 11922
mp 1236 11917 11923
intro 11924
mp 1224 1904 1904
intro 11926
intro 11927
mp 1238 1904 11928
intro 11929
dne 11930
mp 1224 11925 11931
intro 11932
mp 1239 1904 1904
intro 11934
intro 11935
mp 1241 1904 11936
intro 11937
dne 11938
mp 1239 11933 11939
intro 11940
mp 1241 1904 3961
intro 11942
dne 11943
mp 1197 11941 11944
intro 11945
mp 1242 11946 1904
mp 2580 1904 11947
intro 11948
gen 11949
mp 1244 1904 11950
intro 11951
dne 11952
mp 962 1904 11953
intro 11954
gen 11955
mp 1247 1904 11956
intro 11957
dne 11958
intro 11959
gen 11960
gen 11961
mp 1251 11848 11962
intro 11963
+ 1410 17
= 11965 438
imp 11966 89
all 11967
imp 11968 89
imp 11969 89
imp 1154 11970
imp 11971 89
+ 6701 127
= 11973 730
imp 11974 89
all 11975
imp 11976 89
imp 11977 89
imp 6505 11978
imp 11979 89
= 7 5862
imp 11981 89
all 11982
imp 11983 89
+ 6701 5
= 11985 730
imp 11986 89
all 11987
imp 11988 89
imp 11989 89
imp 11984 11990
imp 11991 89
imp 11992 615
imp 11980 11993
+ 6713 17
= 11995 1450
imp 11996 89
all 11997
imp 11998 89
imp 11999 89
imp 5897 12000
imp 12001 89
= 7 5893
imp 12003 89
all 12004
imp 12005 89
+ 6713 5
= 12007 1450
imp 12008 89
all 12009
imp 12010 89
imp 12011 89
imp 12006 12012
imp 12013 89
imp 12014 119
imp 12002 12015
all 12016
= 1099 1546
imp 12018 89
all 12019
imp 12020 89
imp 12021 89
imp 1098 12022
imp 12023 89
= 283 1546
imp 12025 89
all 12026
imp 12027 89
imp 12028 89
imp 281 12029
imp 12030 89
imp 12031 119
imp 12024 12032
all 12033
all 12034
spec 1118 142 1904
spec 12035 1120 12036
spec 12017 5 12037
spec 11994 1 12038
+ 5867 5
= 730 12040
imp 12041 89
all 12042
imp 12043 89
imp 12044 89
imp 11984 12045
imp 12046 89
imp 12047 11992
+ 6735 5
= 12049 1450
imp 12050 89
all 12051
imp 12052 89
imp 12053 89
imp 1449 12054
imp 12055 89
imp 1459 12056
all 12057
= 1546 1127
imp 12059 89
all 12060
imp 12061 89
imp 12062 89
imp 1125 12063
imp 12064 89
= 1136 1546
imp 12066 89
all 12067
imp 12068 89
imp 12069 89
imp 1125 12070
imp 12071 89
imp 12065 12072
all 12073
all 12074
spec 1147 142 1904
spec 12075 127 12076
spec 12058 17 12077
spec 12048 5 12078
mp 1163 12079 1904
mp 11972 12039 12080
spec 12048 1 12078
mp 1175 12082 1904
mp 11307 12081 12083
intro 12084
intro 12085
gen 12086
gen 12087
gen 12088
gen 12089
gen 12090
mp 1182 11964 12091
intro 12092
mp 1133 1904 11357
intro 12094
dne 12095
mp 1125 1904 12096
spec 11967 1 1904
= 11370 1
subst 12099 1127 142 6446 11377
mp 1137 12098 12100
intro 12101
mp 11969 1904 12102
intro 12103
gen 12104
mp 1130 6437 12105
intro 12106
dne 12107
mp 1140 12097 12108
intro 12109
intro 12110
gen 12111
gen 12112
gen 12113
gen 12114
mp 1148 12093 12115
intro 12116
imp 584 89
all 12118
+ 579 17
= 580 12120
= 7082 5574
= 142 127
imp 12122 12123
= 7310 13
= 438 5
imp 12125 12126
all 12127
spec 46 127 1904
spec 12128 17 12129
spec 12124 579 12130
+ 3518 142
= 12132 1
= 730 1
+ 9898 127
+ 3518 127
= 12135 12136
imp 1295 615
imp 136 12138
spec 229 5 1904
spec 12139 1 12140
= 594 574
imp 12142 89
all 12143
imp 12144 89
= 573 1645
imp 12146 89
all 12147
imp 12148 89
+ 1761 127
= 12150 730
+ 9898 142
= 12152 730
imp 12153 219
imp 12151 12154
imp 12149 12155
= 3370 1830
imp 12157 89
all 12158
imp 12159 89
+ 2756 142
= 12161 1450
* 1645 1
+ 12163 438
= 12164 1450
imp 12165 219
imp 12162 12166
imp 12160 12167
all 12168
= 2391 2025
imp 12170 89
all 12171
imp 12172 89
+ 2392 438
= 12174 1546
* 1830 1
+ 12176 17
= 12177 1546
imp 12178 219
imp 12175 12179
imp 12173 12180
all 12181
all 12182
= 573 2845
imp 12184 89
all 12185
imp 12186 89
+ 2443 127
= 12188 1579
* 2025 1
+ 12190 17
= 12191 1579
imp 12192 219
imp 12189 12193
imp 12187 12194
all 12195
all 12196
all 12197
= 580 2371
= 583 2371
imp 12200 219
imp 12199 12201
imp 578 12202
all 12203
all 12204
all 12205
all 12206
spec 592 438 1904
spec 12207 142 12208
spec 12198 17 12209
spec 12183 127 12210
spec 12169 1 12211
spec 12156 5 12212
mp 12145 12213 1904
mp 584 12214 1904
mp 581 12215 1904
mp 123 12141 12216
= 3370 1645
imp 12218 89
all 12219
imp 12220 89
= 12132 730
= 12135 730
imp 12223 1295
imp 12222 12224
imp 12221 12225
= 2391 1830
imp 12227 89
all 12228
imp 12229 89
+ 2756 438
= 12231 1450
+ 12163 142
= 12233 1450
imp 12234 219
imp 12232 12235
imp 12230 12236
all 12237
= 1912 2025
imp 12239 89
all 12240
imp 12241 89
+ 2392 730
= 12243 1546
imp 12244 12179
imp 12242 12245
all 12246
all 12247
spec 12198 127 12209
spec 12248 17 12249
spec 12238 5 12250
spec 12226 1 12251
mp 578 12252 1904
mp 581 12253 1904
mp 584 12254 1904
mp 219 12217 12255
subst 340 5 1 12256 2172
subst 837 1 5 12257 3227
refl 12120
law 12259
subst 12137 5 1 12258 12260
= 1 12150
refl 583
law 12263
subst 12262 583 438 1904 12264
subst 12134 583 12120 12261 12265
subst 12133 438 12120 12266 1904
mp 12121 12131 12267
mp 3356 1904 12268
intro 12269
gen 12270
mp 12119 1904 12271
intro 12272
dne 12273
mp 37 1904 12274
intro 12275
gen 12276
mp 1102 1904 12277
intro 12278
dne 12279
intro 12280
mp 1110 1904 1904
intro 12282
intro 12283
mp 1112 1904 12284
intro 12285
dne 12286
mp 1110 12281 12287
intro 12288
mp 281 1904 1904
intro 12290
intro 12291
mp 1112 1904 12292
intro 12293
dne 12294
mp 281 12289 12295
intro 12296
mp 1113 12297 1904
intro 12298
mp 1103 1904 1904
intro 12300
intro 12301
mp 1105 1904 12302
intro 12303
dne 12304
mp 1103 12299 12305
intro 12306
mp 1098 1904 1904
intro 12308
intro 12309
mp 1105 1904 12310
intro 12311
dne 12312
mp 1098 12307 12313
intro 12314
mp 1106 12315 1904
intro 12316
intro 12317
gen 12318
gen 12319
gen 12320
gen 12321
mp 1119 12117 12322
intro 12323
spec 1091 1 1904
spec 1090 51 12325
mp 781 12326 1904
spec 97 1 1904
mp 97 12327 12328
intro 12329
gen 12330
mp 1094 12324 12331
intro 12332
imp 207 136
imp 411 12334
spec 878 5 1904
spec 12335 1 12336
mp 434 12337 1904
mp 207 12338 1904
mp 123 12141 12339
spec 878 1 1904
spec 877 5 12341
mp 254 12342 1904
mp 864 12343 1904
mp 219 12340 12344
mp 119 1904 12345
intro 12346
subst 340 5 0 1904 2172
subst 119 0 5 12348 1904
intro 12349
= 48 17
imp 12351 89
all 12352
imp 12353 89
spec 862 5 1904
subst 373 1 0 1904 1904
mp 12354 12355 12356
mp 339 12350 12357
subst 837 1 5 12358 3227
mp 119 1904 12359
intro 12360
mp 207 12347 12361
intro 12362
dne 12363
mp 119 1904 12364
intro 12365
subst 837 1 0 1904 3227
subst 615 0 1 12367 1904
intro 12368
spec 862 1 1904
subst 254 5 0 1904 1904
mp 861 12370 12371
mp 206 12369 12372
mp 119 1904 12373
intro 12374
mp 864 12366 12375
intro 12376
dne 12377
intro 12378
intro 12379
gen 12380
gen 12381
mp 1092 12333 12382
intro 12383
mp 840 1904 1904
intro 12385
intro 12386
mp 842 1904 12387
intro 12388
dne 12389
spec 839 5 12390
mp 434 12391 1904
mp 963 12392 2175
intro 12393
mp 1081 1904 12394
spec 92 5 1904
subst 411 5 1 1904 12396
intro 12397
mp 767 12395 12398
intro 12399
intro 12400
intro 12401
gen 12402
gen 12403
mp 1088 12384 12404
intro 12405
imp 349 1079
all 12407
all 12408
= 7 6
imp 12410 89
all 12411
imp 12412 89
= 7 183
imp 12414 89
all 12415
imp 12416 89
imp 12417 1079
spec 12408 208 1904
spec 12418 1 12419
spec 107 208 1904
mp 12413 12420 12421
gen 12422
intro 12423
all 12418
imp 12408 12425
all 12426
imp 8735 1079
all 12428
ind 12408
mp 12429 12430 8775
spec 890 1 1904
imp 2160 835
imp 269 12433
spec 225 51 1904
spec 12434 1 12435
= 0 1
imp 12437 89
imp 12438 269
imp 112 12439
spec 225 0 1904
spec 12440 1 12441
mp 112 12442 8769
refl 0
law 12444
subst 206 0 1 1904 12445
mp 206 1904 12446
intro 12447
mp 12438 12443 12448
mp 269 12436 12449
refl 51
law 12451
subst 770 51 1 1904 12452
mp 770 1904 12453
intro 12454
mp 2160 12450 12455
mp 835 12432 12456
mp 844 12457 1904
imp 843 1044
imp 12459 89
imp 12460 89
all 12461
imp 12462 89
imp 299 1079
spec 12464 1 1904
mp 349 12465 1904
spec 2161 1 2162
mp 835 12467 1904
subst 837 1 51 1904 3227
mp 2159 12468 12469
intro 12470
mp 836 12466 12471
imp 377 89
imp 843 12473
imp 12474 89
imp 12475 89
all 12476
imp 12477 89
spec 12476 1 1904
mp 373 2543 2531
intro 12480
mp 12460 12479 12481
intro 12482
intro 12483
mp 254 12484 2540
intro 12485
mp 843 12486 2548
intro 12487
mp 1075 12488 1904
mp 12478 1904 12489
intro 12490
gen 12491
mp 1077 12472 12492
intro 12493
dne 12494
intro 12495
mp 349 1904 1904
intro 12497
intro 12498
mp 881 1904 12499
intro 12500
dne 12501
mp 349 12496 12502
intro 12503
mp 835 1904 1904
intro 12505
intro 12506
mp 881 1904 12507
intro 12508
dne 12509
mp 835 12504 12510
intro 12511
mp 882 1904 1904
intro 12513
intro 12514
mp 884 1904 12515
intro 12516
dne 12517
mp 882 12512 12518
intro 12519
mp 884 1904 2537
intro 12521
dne 12522
mp 254 12520 12523
intro 12524
mp 885 12525 1904
mp 12463 1904 12526
intro 12527
gen 12528
mp 887 12458 12529
intro 12530
dne 12531
mp 1078 1904 12532
intro 12533
imp 92 89
imp 843 12535
imp 12536 89
spec 1076 1 1904
spec 92 1 1904
mp 92 2543 12539
intro 12540
mp 12537 12538 12541
intro 12542
mp 1078 1904 12543
intro 12544
mp 844 12534 12545
intro 12546
dne 12547
mp 1078 1904 12548
intro 12549
* 830 1
= 12551 5
imp 12552 89
all 12553
imp 12554 89
imp 12555 89
imp 1073 12556
imp 12557 89
spec 1076 830 1904
mp 1073 1904 1904
spec 102 830 1904
subst 12555 0 1 12367 12561
mp 12555 12560 12562
intro 12563
mp 12558 12559 12564
intro 12565
mp 1078 1904 12566
intro 12567
mp 207 12550 12568
intro 12569
dne 12570
intro 12571
intro 12572
imp 540 1079
spec 12574 1 1904
imp 136 201
imp 1596 12576
spec 8764 5 8765
spec 12577 17 12578
mp 349 12579 1904
spec 4698 17 4699
mp 1098 12581 1904
mp 692 12580 12582
mp 299 12575 12583
intro 12584
gen 12585
mp 12408 12573 12586
intro 12587
gen 12588
intro 12589
gen 12590
mp 12427 12431 12591
mp 12409 12424 12592
mp 1080 12406 12593
intro 12594
= 8 51
imp 12596 89
all 12597
imp 12598 89
imp 1066 89
imp 12599 12600
imp 835 12601
all 12602
s 830
+ 12604 1
* 830 830
= 12605 12606
imp 12607 89
all 12608
imp 12609 89
= 12605 913
imp 12611 89
all 12612
imp 12613 89
imp 219 12600
imp 835 12615
all 12616
imp 12617 1073
imp 12614 12618
imp 1062 12619
spec 1057 830 1904
spec 12620 51 12621
= 11769 830
spec 1060 0 1904
refl 830
law 12625
subst 1067 830 11773 11791 12626
subst 11772 11773 830 12627 11805
mp 12623 12624 12628
intro 12629
mp 1062 12622 12630
+ 12604 51
= 12632 12606
spec 12608 51 1904
= 12632 1
+ 51 11773
+ 51 12636
= 1 12606
= 12606 1
* 11773 11773
= 12640 1
+ 11773 11773
+ 11773 1
= 12643 10989
spec 9159 51 9160
spec 12644 11773 12645
* 51 11773
+ 12647 12647
= 12648 1
+ 11773 12647
= 12650 12643
= 12647 1
+ 898 898
= 12653 1
+ 51 898
= 12655 265
refl 12655
law 12657
subst 12656 898 51 9295 12658
+ 1 898
= 12653 12660
refl 12653
law 12662
subst 12661 898 51 9295 12663
subst 12654 12655 11773 12659 12664
spec 9302 51 9303
subst 12652 12653 11773 12665 12666
refl 12650
law 12668
subst 12651 12647 11773 12667 12669
+ 1 12647
= 12648 12671
refl 12648
law 12673
subst 12672 12647 11773 12667 12674
subst 12649 12650 12642 12670 12675
* 11773 1
+ 55 55
= 12677 12678
spec 7301 51 7302
spec 12679 11773 12680
subst 12641 12648 12642 12676 12681
subst 12641 12642 12637 12646 12682
* 11773 830
= 12684 12677
refl 12684
law 12686
subst 12685 830 11773 11791 12687
* 1 830
= 12606 12689
refl 12606
law 12691
subst 12690 830 11773 11791 12692
subst 12639 12684 12640 12688 12693
subst 12639 12640 12637 12683 12694
subst 12638 12606 12637 12695 12692
+ 12636 51
= 12697 1
+ 11773 51
+ 51 12699
= 12700 265
spec 12644 51 12645
refl 12700
law 12703
subst 12701 12699 12636 12702 12704
+ 12636 1
+ 51 12643
= 12706 12707
spec 9159 11773 9160
spec 12708 51 12709
subst 12698 12700 12637 12705 12710
= 12632 9751
= 12604 1
s 11773
= 1 12699
= 12699 1
s 11798
= 12717 208
refl 12717
law 12719
subst 12718 11798 11773 11800 12720
addS 11773 0
law 12722
subst 12716 12717 12714 12721 12723
refl 12699
law 12725
subst 12715 12699 12714 12724 12726
= 12604 208
refl 12604
law 12729
subst 12728 830 11773 11791 12730
subst 12713 12714 12699 12727 12731
subst 12713 12699 12636 12702 12732
refl 12632
law 12734
subst 12712 12604 12636 12733 12735
subst 12635 12697 12637 12711 12736
subst 12635 12637 12606 12696 12737
mp 12633 12634 12738
intro 12739
mp 12610 12631 12740
imp 123 835
imp 972 12742
all 12743
spec 140 830 1904
spec 12744 1 12745
spec 12743 51 12746
mp 835 12747 1904
mp 12599 12748 1904
mp 2584 2585 12749
intro 12750
intro 12751
intro 12752
gen 12753
mp 12603 12741 12754
mp 1073 12595 12755
intro 12756
= 919 142
imp 12758 89
all 12759
imp 12760 89
= 573 913
imp 12762 89
all 12763
imp 12764 89
imp 12765 89
imp 12761 12766
imp 12767 89
imp 12768 123
all 12769
imp 12770 1044
imp 835 12771
all 12772
imp 12773 89
imp 972 12774
imp 12775 89
imp 1053 12776
imp 12776 1053
imp 12778 89
imp 12777 12779
spec 1042 5 1904
mp 12778 1904 1904
intro 12782
intro 12783
mp 12780 12781 12784
intro 12785
dne 12786
imp 1295 12473
imp 835 12788
spec 12789 1 1904
mp 835 12790 1904
imp 3716 89
imp 12792 1295
spec 908 5 1904
spec 12793 1 12794
imp 12768 89
all 12796
spec 960 17 1904
= 573 142
imp 12799 89
all 12800
imp 12801 89
spec 196 127 1904
* 277 277
+ 12804 1
= 12805 142
imp 12806 89
all 12807
imp 12808 89
= 573 12804
imp 12810 89
all 12811
imp 12812 89
* 572 572
= 3370 12814
imp 12815 89
all 12816
imp 12817 89
+ 12814 1
= 12819 5
imp 12820 89
all 12821
imp 12822 89
= 3370 5
imp 12824 89
all 12825
imp 12826 89
imp 12823 12827
imp 12818 12828
= 2391 17
imp 12830 89
all 12831
imp 12832 89
= 2391 5
imp 12834 89
all 12835
imp 12836 89
imp 123 12837
imp 12833 12838
all 12839
* 183 183
spec 140 277 1904
spec 12840 12841 12842
spec 12829 127 12843
mp 12813 12844 1904
= 12805 910
imp 12846 89
all 12847
imp 12848 89
= 12819 1008
imp 12850 89
all 12851
imp 12852 89
= 1009 5
imp 12854 89
all 12855
imp 12856 89
imp 12857 12823
imp 12853 12858
* 574 574
+ 12860 1
= 12861 17
imp 12862 89
all 12863
imp 12864 89
= 12861 5
imp 12866 89
all 12867
imp 12868 89
imp 123 12869
imp 12865 12870
all 12871
spec 140 12841 1904
spec 12872 10519 12873
spec 12859 127 12874
= 12819 69
imp 12876 89
all 12877
imp 12878 89
imp 3726 12879
imp 3722 12880
= 3370 127
imp 12882 89
all 12883
imp 12884 89
+ 3518 1
= 12886 163
imp 12887 89
all 12888
imp 12889 89
imp 123 12890
imp 12885 12891
all 12892
= 2391 127
imp 12894 89
all 12895
imp 12896 89
* 1645 17
+ 12898 1
= 12899 163
imp 12900 89
all 12901
imp 12902 89
imp 123 12903
imp 12897 12904
all 12905
all 12906
spec 172 183 1904
spec 12907 1 12908
spec 12893 183 12909
spec 12881 1 12910
imp 136 3726
imp 981 12912
= 3370 17
imp 12914 89
all 12915
imp 12916 89
imp 123 12827
imp 12917 12918
all 12919
spec 140 183 1904
spec 12920 5 12921
spec 12913 1 12922
mp 8761 12923 1904
= 919 438
imp 12925 89
all 12926
imp 12927 89
= 3370 913
imp 12929 89
all 12930
imp 12931 89
imp 12932 89
imp 12928 12933
imp 12934 89
imp 12935 136
spec 12936 1 1904
mp 12768 12937 1904
mp 123 12924 12938
mp 3716 12911 12939
mp 3716 12940 12939
mp 12849 12875 12941
mp 12761 1904 1904
intro 12943
intro 12944
mp 12767 1904 12945
intro 12946
dne 12947
mp 12761 12942 12948
mp 12809 12845 12949
mp 12802 12803 12950
mp 89 1904 12951
intro 12952
gen 12953
mp 12797 12798 12954
intro 12955
dne 12956
intro 12957
mp 906 12795 12958
mp 219 12791 12959
mp 373 12960 1904
intro 12961
intro 12962
intro 12963
gen 12964
mp 12773 2164 12965
intro 12966
mp 12776 12787 12967
intro 12968
intro 12969
intro 12970
gen 12971
gen 12972
mp 1058 12757 12973
intro 12974
mp 842 1904 12507
intro 12976
dne 12977
mp 835 1904 12978
imp 1024 89
all 12980
spec 960 5 1904
imp 3716 844
imp 1696 12983
imp 411 12984
spec 976 5 1904
spec 12985 17 12986
mp 2153 12987 1904
mp 972 12988 1904
= 594 183
imp 12990 89
all 12991
imp 12992 89
imp 201 3716
imp 12993 12994
spec 3729 208 3730
spec 12995 17 12996
spec 6567 1 6568
imp 12768 136
spec 12999 1 1904
mp 1024 13000 1904
mp 123 12998 13001
mp 188 12997 13002
imp 12768 540
spec 1006 17 1904
mp 1696 13005 2591
spec 13004 1 13006
mp 1024 13007 1904
mp 299 13003 13008
mp 1596 12989 13009
mp 1702 13010 1904
mp 89 1904 13011
intro 13012
gen 13013
mp 12981 12982 13014
intro 13015
dne 13016
intro 13017
intro 13018
intro 13019
gen 13020
mp 1034 12979 13021
intro 13022
intro 13023
mp 1038 1904 13024
mp 835 12432 1904
mp 844 13026 1904
imp 12935 123
all 13028
imp 13029 12473
imp 835 13030
spec 13031 1 1904
spec 867 1 1904
spec 866 17 13033
= 64 17
spec 371 5 1904
= 7786 1
subst 13037 59 17 1904 2289
mp 13035 13036 13038
intro 13039
mp 373 13034 13040
= 0 17
imp 269 12438
spec 204 0 1904
spec 13043 17 13044
= 265 830
imp 13046 89
all 13047
imp 13048 89
imp 835 269
imp 13049 13050
spec 11449 830 11450
spec 13051 17 13052
spec 117 51 1904
mp 13049 13053 13054
mp 1696 13055 1904
mp 320 13045 13056
subst 315 17 0 1904 3367
mp 13042 13057 13058
intro 13059
mp 716 13041 13060
mp 206 13061 12446
intro 13062
mp 12438 12443 13063
mp 269 12436 13064
imp 3716 616
spec 204 5 1904
spec 13066 17 13067
mp 1596 13068 1904
= 70 17
subst 13070 51 1 12469 7156
subst 2282 59 5 13071 2288
subst 615 59 17 1904 13072
mp 653 13069 13073
intro 13074
mp 770 13075 12453
intro 13076
mp 2160 13065 13077
mp 835 13032 13078
= 1009 142
imp 13080 89
all 13081
imp 13082 89
+ 7766 1
= 13084 438
imp 13085 89
all 13086
imp 13087 89
imp 13088 12936
= 1009 730
imp 13090 89
all 13091
imp 13092 89
= 919 730
imp 13094 89
all 13095
imp 13096 89
= 2391 913
imp 13098 89
all 13099
imp 13100 89
imp 13101 89
imp 13097 13102
imp 13103 89
imp 13104 123
imp 13093 13105
all 13106
spec 1028 127 1904
spec 13107 5 13108
spec 13089 1 13109
all 544
imp 13111 89
= 1009 541
imp 13113 89
all 13114
imp 13115 89
= 13084 599
imp 13117 89
all 13118
imp 13119 89
+ 599 1
= 13121 5
imp 13122 89
all 13123
imp 13124 89
= 13084 5
imp 13126 89
all 13127
imp 13128 89
imp 13125 13129
imp 13120 13130
+ 7790 1
= 13132 17
imp 13133 89
all 13134
imp 13135 89
= 13132 5
imp 13137 89
all 13138
imp 13139 89
imp 123 13140
imp 13136 13141
all 13142
spec 140 910 1904
spec 13143 69 13144
spec 13131 127 13145
= 13084 472
imp 13147 89
all 13148
imp 13149 89
imp 136 13150
imp 9689 13151
= 143 438
imp 13153 89
all 13154
imp 13155 89
= 162 439
imp 13157 89
all 13158
imp 13159 89
imp 123 13160
imp 13156 13161
all 13162
= 5296 127
imp 13164 89
all 13165
imp 13166 89
* 438 17
+ 13168 1
= 13169 163
imp 13170 89
all 13171
imp 13172 89
imp 123 13173
imp 13167 13174
all 13175
all 13176
spec 172 5 1904
spec 13177 17 13178
spec 13163 5 13179
spec 13152 5 13180
imp 132 89
imp 11476 1339
spec 221 17 1904
spec 13183 5 13184
mp 13182 13185 1904
mp 692 13181 13186
mp 5754 13187 5756
mp 13116 13146 13188
= 69 127
= 541 1
imp 13191 13125
spec 125 69 1904
spec 13192 127 13193
mp 13190 13194 1904
mp 13112 13189 13195
mp 13083 13110 13196
mp 12768 13197 1904
intro 13198
gen 13199
mp 12770 13079 13200
mp 373 13201 13040
mp 89 1904 13202
intro 13203
all 12999
spec 13031 5 1904
mp 972 13206 1904
= 13084 142
imp 13208 89
all 13209
imp 13210 89
= 13132 438
imp 13212 89
all 13213
imp 13214 89
imp 12935 1492
imp 13215 13216
spec 13107 17 13108
spec 13217 1 13218
= 13084 541
imp 13220 89
all 13221
imp 13222 89
= 13132 599
imp 13224 89
all 13225
imp 13226 89
imp 13125 13140
imp 13227 13228
+ 7867 1
= 13230 17
imp 13231 89
all 13232
imp 13233 89
= 13230 5
imp 13235 89
all 13236
imp 13237 89
imp 123 13238
imp 13234 13239
all 13240
spec 140 1008 1904
spec 13241 69 13242
spec 13229 127 13243
= 13132 472
imp 13245 89
all 13246
imp 13247 89
imp 1492 13248
imp 6640 13249
= 5296 438
imp 13251 89
all 13252
imp 13253 89
= 13169 439
imp 13255 89
all 13256
imp 13257 89
imp 123 13258
imp 13254 13259
all 13260
= 5304 127
imp 13262 89
all 13263
imp 13264 89
+ 2010 1
= 13266 163
imp 13267 89
all 13268
imp 13269 89
imp 123 13270
imp 13265 13271
all 13272
all 13273
spec 172 17 1904
spec 13274 17 13275
spec 13261 17 13276
spec 13250 5 13277
mp 8809 13278 8868
mp 132 13279 1904
mp 13223 13244 13280
mp 13112 13281 13195
mp 13211 13219 13282
mp 12768 13283 1904
intro 13284
gen 13285
mp 13205 13207 13286
mp 2153 13287 1904
mp 89 1904 13288
intro 13289
mp 215 13204 13290
intro 13291
dne 13292
mp 89 1904 13293
intro 13294
gen 13295
mp 253 1904 13296
intro 13297
dne 13298
intro 13299
mp 349 13300 12502
intro 13301
mp 835 13302 12510
intro 13303
mp 882 13304 12518
intro 13305
mp 254 13306 12523
intro 13307
mp 885 13308 1904
mp 89 1904 13309
intro 13310
gen 13311
mp 887 13027 13312
intro 13313
dne 13314
intro 13315
dne 13316
intro 13317
mp 1034 1904 1904
intro 13319
intro 13320
mp 1036 1904 13321
intro 13322
dne 13323
mp 1034 13318 13324
intro 13325
mp 1036 1904 12507
intro 13327
dne 13328
mp 835 13326 13329
intro 13330
mp 1037 13331 1904
intro 13332
mp 1039 13025 13333
intro 13334
gen 13335
mp 1043 12975 13336
intro 13337
spec 908 1 1904
spec 907 5 13339
= 594 127
imp 13341 89
all 13342
imp 13343 89
spec 196 17 1904
+ 913 1
= 13346 127
imp 13347 89
all 13348
imp 13349 89
= 573 12841
imp 13351 89
all 13352
imp 13353 89
+ 12841 1
= 13355 5
imp 13356 89
all 13357
imp 13358 89
imp 13359 3726
imp 13354 13360
spec 12920 10536 12921
spec 13361 17 13362
mp 1021 1904 1904
intro 13364
intro 13365
mp 1023 1904 13366
intro 13367
dne 13368
mp 1021 13363 13369
= 13346 1008
imp 13371 89
all 13372
imp 13373 89
= 13355 7766
imp 13375 89
all 13376
imp 13377 89
imp 13129 13359
imp 13378 13379
= 12805 17
imp 13381 89
all 13382
imp 13383 89
= 12805 5
imp 13385 89
all 13386
imp 13387 89
imp 123 13388
imp 13384 13389
all 13390
spec 140 10536 1904
spec 13391 910 13392
spec 13380 17 13393
= 13355 163
imp 13395 89
all 13396
imp 13397 89
imp 201 13398
imp 1596 13399
+ 9982 1
= 13401 472
imp 13402 89
all 13403
imp 13404 89
imp 123 13405
imp 5209 13406
all 13407
+ 9825 1
= 13409 163
imp 13410 89
all 13411
imp 13412 89
imp 123 13413
imp 981 13414
all 13415
all 13416
spec 172 208 1904
spec 13417 5 13418
spec 13408 208 13419
spec 13400 5 13420
mp 349 13421 1904
mp 349 13422 1904
mp 13374 13394 13423
mp 1013 13424 1904
mp 13350 13370 13425
mp 13344 13345 13426
intro 13427
mp 880 13340 13428
intro 13429
intro 13430
gen 13431
gen 13432
gen 13433
mp 1029 13338 13434
intro 13435
imp 1024 299
imp 1696 13437
spec 1003 5 1904
spec 13438 1 13439
mp 972 13440 1904
mp 938 13441 1904
intro 13442
gen 13443
intro 13444
gen 13445
mp 1007 13436 13446
intro 13447
imp 1299 299
spec 570 5 1904
spec 13449 1 13450
= 1009 17
imp 13452 89
all 13453
imp 13454 89
= 184 1008
imp 13456 89
all 13457
imp 13458 89
= 594 7766
imp 13460 89
all 13461
imp 13462 89
imp 13129 3716
imp 13463 13464
spec 3729 910 3730
spec 13465 5 13466
spec 999 5 1904
mp 972 13468 1904
mp 13459 13467 13469
= 1009 910
imp 13471 89
all 13472
imp 13473 89
= 13084 1008
imp 13475 89
all 13476
imp 13477 89
imp 12857 13129
imp 13478 13479
spec 13143 10519 13144
spec 13480 5 13481
= 13084 69
imp 13483 89
all 13484
imp 13485 89
imp 136 13486
imp 132 13487
spec 13177 1 13178
spec 170 5 13489
spec 13488 1 13490
mp 123 13491 1904
mp 123 13492 1904
mp 13474 13482 13493
mp 931 1904 1904
intro 13495
intro 13496
mp 937 1904 13497
intro 13498
dne 13499
mp 931 13494 13500
mp 13455 13470 13501
mp 5799 5800 13502
intro 13503
mp 215 13451 13504
intro 13505
intro 13506
gen 13507
gen 13508
mp 1004 13448 13509
intro 13510
+ 1184 1
= 13512 910
imp 13513 89
all 13514
imp 13515 89
= 7 1184
imp 13517 89
all 13518
imp 13519 89
= 184 3605
imp 13521 89
all 13522
imp 13523 89
+ 3605 1
= 13525 5
imp 13526 89
all 13527
imp 13528 89
imp 13529 201
imp 13524 13530
s 55
spec 8764 13532 8765
spec 13531 10519 13533
= 208 13532
imp 9750 201
spec 125 208 1904
spec 13536 13532 13537
= 1 1184
= 1184 1
= 1184 208
refl 13532
law 13542
subst 13541 55 1 7696 13543
subst 13540 208 9751 9769 13544
subst 13540 9751 265 9753 13545
subst 13539 13532 265 13546 13543
subst 9750 265 13532 13547 9770
mp 13535 13538 13548
mp 13520 13534 13549
= 13525 1008
imp 13551 89
all 13552
imp 13553 89
imp 12857 13529
imp 13554 13555
+ 4328 1
= 13557 17
imp 13558 89
all 13559
imp 13560 89
= 13557 5
imp 13562 89
all 13563
imp 13564 89
imp 123 13565
imp 13561 13566
all 13567
spec 140 13532 1904
spec 13568 10519 13569
spec 13556 10519 13570
= 13525 69
imp 13572 89
all 13573
imp 13574 89
imp 123 13575
imp 345 13576
imp 972 13577
= 13525 163
imp 13579 89
all 13580
imp 13581 89
imp 123 13582
imp 345 13583
imp 1696 13584
all 13585
all 13586
spec 993 51 1904
spec 13587 1 13588
spec 13586 1 13589
spec 13578 1 13590
mp 835 13591 1904
spec 13051 1 13052
mp 13049 13593 13054
mp 835 13594 1904
mp 269 13592 13595
mp 107 13596 8721
mp 13516 13571 13597
= 10519 10519
= 910 1
imp 13600 12857
spec 125 10519 1904
spec 13601 10519 13602
refl 10519
law 13604
mp 13599 13603 13605
mp 923 13598 13606
mp 13516 13550 13607
intro 13608
gen 13609
mp 1000 13511 13610
intro 13611
= 983 9825
imp 13613 89
all 13614
imp 13615 89
* 438 127
s 13617
+ 13618 1
= 13619 5414
imp 13620 89
all 13621
imp 13622 89
+ 5414 1
= 13624 5
imp 13625 89
all 13626
imp 13627 89
= 13619 5
imp 13629 89
all 13630
imp 13631 89
imp 13628 13632
imp 13623 13633
* 730 142
s 13635
+ 13636 1
= 13637 17
imp 13638 89
all 13639
imp 13640 89
= 13637 5
imp 13642 89
all 13643
imp 13644 89
imp 123 13645
imp 13641 13646
all 13647
spec 140 9105 1904
spec 13648 1913 13649
spec 13634 70 13650
+ 161 51
+ 13652 1
= 13653 9825
imp 13654 89
all 13655
imp 13656 89
= 983 13652
imp 13658 89
all 13659
imp 13660 89
+ 13617 51
= 13619 13662
imp 13663 89
all 13664
imp 13665 89
+ 13662 1
= 13667 5
imp 13668 89
all 13669
imp 13670 89
imp 13671 13632
imp 13666 13672
+ 163 51
spec 13648 13674 13649
spec 13673 1913 13675
= 9105 13674
= 982 1
imp 13678 13632
spec 125 9105 1904
spec 13679 13674 13680
= 1 13652
= 13652 1
spec 10016 51 10017
= 13652 9751
refl 13674
law 13686
subst 13685 163 1866 8516 13687
subst 13683 9327 9124 13684 13688
subst 13682 13674 9124 13689 13687
+ 749 51
= 1 13691
= 13691 1
+ 749 0
s 13694
= 13695 208
add0 1866
law 13697
refl 9333
law 13699
subst 13696 9332 1866 13698 13700
addS 1866 0
law 13702
subst 13693 9333 11741 13701 13703
refl 9327
law 13705
subst 13692 9327 11741 13704 13706
= 982 208
refl 9105
law 13709
subst 13708 163 1866 8516 13710
subst 13678 11741 9327 13707 13711
subst 13678 9327 9124 13684 13712
subst 13678 9124 13674 13690 13713
mp 13677 13681 13714
mp 13661 13676 13715
+ 161 17
+ 13717 1
= 13718 9825
imp 13719 89
all 13720
imp 13721 89
= 13653 13717
imp 13723 89
all 13724
imp 13725 89
+ 13617 127
= 13667 13727
imp 13728 89
all 13729
imp 13730 89
+ 13727 1
= 13732 5
imp 13733 89
all 13734
imp 13735 89
imp 13736 13671
imp 13731 13737
+ 13635 51
+ 13739 1
= 13740 17
imp 13741 89
all 13742
imp 13743 89
= 13740 5
imp 13745 89
all 13746
imp 13747 89
imp 123 13748
imp 13744 13749
all 13750
+ 163 5
spec 140 13674 1904
spec 13751 13752 13753
spec 13738 1913 13754
= 162 161
imp 13756 89
all 13757
imp 13758 89
+ 13617 1
= 13760 13617
imp 13761 89
all 13762
imp 13763 89
+ 13617 5
= 13667 13765
imp 13766 89
all 13767
imp 13768 89
imp 269 13769
imp 13764 13770
+ 13635 1
= 13772 13635
imp 13773 89
all 13774
imp 13775 89
+ 13635 17
+ 13777 1
+ 13635 5
= 13778 13779
imp 13780 89
all 13781
imp 13782 89
imp 123 13783
imp 13776 13784
all 13785
* 1450 438
+ 13787 1
= 13788 127
imp 13789 89
all 13790
imp 13791 89
+ 13787 17
+ 13793 1
= 13794 150
imp 13795 89
all 13796
imp 13797 89
imp 123 13798
imp 13792 13799
all 13800
all 13801
spec 159 163 1904
spec 13802 163 13803
spec 13786 51 13804
spec 13771 5 13805
spec 107 163 1904
mp 13759 13806 13807
mp 345 13808 1904
mp 13726 13755 13809
= 13752 1913
= 13717 1
imp 13812 13736
spec 125 13752 1904
spec 13813 1913 13814
= 1 9825
subst 13816 1913 10165 10315 10313
+ 1866 5
spec 10016 5 10017
= 13717 42
refl 13752
law 13821
subst 13820 163 1866 8516 13822
subst 13812 13818 10165 13819 13823
subst 13812 10165 1913 13817 13824
mp 13811 13815 13825
mp 13722 13810 13826
mp 13657 13716 13827
mp 13616 13651 13828
= 3370 142
imp 13830 89
all 13831
imp 13832 89
= 13624 472
imp 13834 89
all 13835
imp 13836 89
imp 136 13837
imp 13833 13838
= 2391 438
imp 13840 89
all 13841
imp 13842 89
= 12899 439
imp 13844 89
all 13845
imp 13846 89
imp 123 13847
imp 13843 13848
all 13849
= 1912 127
imp 13851 89
all 13852
imp 13853 89
* 1830 17
+ 13855 1
= 13856 163
imp 13857 89
all 13858
imp 13859 89
imp 123 13860
imp 13854 13861
all 13862
all 13863
spec 172 277 1904
spec 13864 17 13865
spec 13850 5 13866
spec 13839 1 13867
mp 981 13868 1904
mp 123 13869 1904
mp 13413 13829 13870
intro 13871
intro 13872
intro 13873
gen 13874
gen 13875
gen 13876
gen 13877
mp 994 13612 13878
intro 13879
imp 2580 89
imp 616 844
imp 13881 13882
imp 411 13883
spec 967 5 1904
spec 13884 1 13885
mp 434 13886 1904
mp 972 2163 1904
mp 2158 13888 2173
intro 13889
mp 963 13887 13890
spec 13066 1 13067
mp 201 13892 1904
mp 202 13891 13893
intro 13894
intro 13895
intro 13896
gen 13897
gen 13898
mp 977 13880 13899
intro 13900
mp 963 12392 1904
mp 119 1904 13902
intro 13903
intro 13904
intro 13905
intro 13906
gen 13907
gen 13908
mp 968 13901 13909
intro 13910
= 919 183
imp 13912 89
all 13913
imp 13914 89
= 4402 913
imp 13916 89
all 13917
imp 13918 89
imp 13919 89
imp 13915 13920
imp 13921 89
imp 13922 89
all 13923
imp 13924 89
imp 960 13925
all 13926
= 919 0
imp 13928 89
all 13929
imp 13930 89
= 265 913
imp 13932 89
all 13933
imp 13934 89
imp 13935 89
imp 13931 13936
imp 13937 89
imp 13938 89
all 13939
imp 13940 89
ind 960
spec 13939 0 1904
mp 905 13943 1904
intro 13944
mp 13941 13942 13945
= 919 572
imp 13947 89
all 13948
imp 13949 89
+ 1656 1
= 13951 913
imp 13952 89
all 13953
imp 13954 89
imp 13955 89
imp 13950 13956
imp 13957 89
imp 13958 89
all 13959
imp 13960 89
imp 1024 13961
spec 956 5 1904
spec 13962 1 13963
mp 938 13964 1904
mp 954 1904 13965
intro 13966
gen 13967
mp 959 1904 13968
intro 13969
dne 13970
intro 13971
gen 13972
mp 13927 13946 13973
mp 961 13911 13974
intro 13975
= 13346 183
imp 13977 89
all 13978
imp 13979 89
* 4710 4710
= 4402 13981
imp 13982 89
all 13983
imp 13984 89
imp 13985 89
imp 13980 13986
imp 13987 89
spec 952 208 1904
* 1205 1205
= 7 13990
imp 13991 89
all 13992
imp 13993 89
imp 13994 89
imp 13359 13995
imp 13996 89
= 8 12841
imp 13998 89
all 13999
imp 14000 89
imp 14001 10906
imp 13359 14002
spec 229 10536 1904
spec 14003 6 14004
= 944 5
imp 14006 89
all 14007
imp 14008 89
imp 14009 89
imp 14010 11401
spec 908 6 1904
spec 14011 10536 14012
mp 13920 14013 1904
mp 13980 14005 14014
mp 935 1904 1904
intro 14016
intro 14017
mp 937 1904 14018
intro 14019
dne 14020
mp 935 14015 14021
spec 926 208 1904
subst 13997 10536 6 14022 14023
mp 13988 13989 14024
intro 14025
mp 954 1904 14026
intro 14027
spec 952 1 1904
imp 136 12857
imp 1013 14030
= 13084 17
imp 14032 89
all 14033
imp 14034 89
imp 123 13129
imp 14035 14036
all 14037
spec 140 10519 1904
spec 14038 5 14039
spec 14031 6 14040
mp 931 14041 13500
spec 117 5 1904
mp 6409 14042 14043
mp 13915 1904 14044
mp 13919 14045 1904
intro 14046
mp 13922 14029 14047
intro 14048
mp 954 1904 14049
intro 14050
mp 13920 14028 14051
intro 14052
dne 14053
intro 14054
gen 14055
gen 14056
mp 957 13976 14057
intro 14058
spec 107 10519 1904
mp 923 1904 14060
spec 917 1 1904
mp 917 14061 14062
intro 14063
gen 14064
mp 927 14059 14065
intro 14066
s 10519
+ 1 1
+ 14068 14069
= 14070 10536
spec 915 14069 1904
+ 5 5
+ 911 14073
= 14074 1
= 1 913
subst 14076 10536 10722 10972 10969
+ 11161 14069
+ 51 910
+ 14079 14073
= 14080 1
+ 10519 14069
+ 51 14082
+ 910 14073
+ 51 14084
= 14085 265
= 14084 1
+ 10519 1
+ 1 14088
+ 910 5
+ 5 14090
= 14091 8
spec 11169 1 11170
refl 14089
law 14094
subst 14092 14088 10720 14093 14095
spec 10753 1 10754
subst 14087 14089 10721 14096 14097
refl 14083
law 14099
subst 14086 14082 10721 14098 14100
+ 14079 1
= 14102 10589
spec 9159 10519 9160
spec 14103 14069 14104
subst 14081 14083 10722 14101 14105
+ 1 14073
= 14074 14107
= 911 1
= 1 11166
= 11166 1
+ 10519 0
s 14112
+ 910 0
s 14114
= 14115 208
add0 10519
law 14117
refl 14113
law 14119
subst 14116 14112 10519 14118 14120
addS 10519 0
law 14122
subst 14111 14113 14068 14121 14123
refl 11164
law 14125
subst 14110 11164 14068 14124 14126
subst 14109 11164 11161 11171 14127
refl 14070
law 14129
subst 14108 14068 11161 14128 14130
subst 14075 14078 10722 14106 14131
subst 14075 10722 10536 14077 14132
mp 14071 14072 14133
intro 14134
gen 14135
mp 918 14067 14136
intro 14137
imp 219 89
spec 570 1 1904
spec 569 5 14140
mp 14139 14141 1904
mp 201 1904 14142
intro 14143
dne 14144
intro 14145
gen 14146
gen 14147
mp 909 14138 14148
intro 14149
+ 892 0
= 14151 0
spec 895 0 1904
= 14151 1
+ 0 0
add0 0
law 14156
= 14151 9756
mul0 0
law 14159
refl 14151
law 14161
subst 14158 892 0 14160 14162
subst 14154 14155 0 14157 14163
mp 14152 14153 14164
intro 14165
mp 897 1904 14166
= 11778 898
spec 900 0 1904
= 11778 1
subst 14170 51 898 11642 11782
mp 14168 14169 14171
intro 14172
mp 902 14167 14173
intro 14174
mp 905 14150 14175
intro 14176
spec 856 1 1904
mp 835 14178 1904
mp 844 14179 1904
imp 299 89
imp 835 14181
imp 14182 89
imp 14183 89
imp 373 14184
imp 14185 89
imp 14186 89
all 14187
imp 14188 89
spec 14187 1 1904
spec 866 5 13033
mp 254 14191 1904
= 0 5
spec 13043 5 13044
spec 13051 5 13052
mp 13049 14195 13054
mp 972 14196 1904
mp 345 14194 14197
mp 14193 14198 12348
intro 14199
mp 864 14192 14200
mp 206 14201 12446
intro 14202
mp 12438 12443 14203
mp 269 12436 14204
mp 2160 14205 12455
mp 835 1904 14206
spec 224 5 8991
mp 864 12343 14200
mp 219 14208 14209
mp 845 14210 1904
mp 349 14207 14211
intro 14212
mp 882 2535 14213
intro 14214
mp 885 14190 14215
intro 14216
intro 14217
mp 845 1904 1904
intro 14219
intro 14220
mp 847 1904 14221
intro 14222
dne 14223
mp 845 14218 14224
intro 14225
mp 836 1904 1904
intro 14227
intro 14228
mp 847 1904 14229
intro 14230
dne 14231
mp 836 14226 14232
intro 14233
mp 848 1904 1904
intro 14235
intro 14236
mp 850 1904 14237
intro 14238
dne 14239
mp 848 14234 14240
intro 14241
mp 850 1904 2537
intro 14243
dne 14244
mp 254 14242 14245
intro 14246
mp 851 14247 1904
mp 14189 1904 14248
intro 14249
gen 14250
mp 853 14180 14251
intro 14252
dne 14253
intro 14254
intro 14255
gen 14256
mp 891 14177 14257
intro 14258
+ 163 1
= 14260 17
imp 14261 89
all 14262
imp 14263 89
= 128 163
imp 14265 89
all 14266
imp 14267 89
= 143 161
imp 14269 89
all 14270
imp 14271 89
= 162 5
imp 14273 89
all 14274
imp 14275 89
imp 14276 1492
imp 14272 14277
spec 5567 70 5568
spec 14278 5 14279
= 143 472
imp 14281 89
all 14282
imp 14283 89
imp 269 14284
spec 874 17 1904
spec 14285 1 14286
mp 269 14287 12449
mp 14268 14280 14288
= 163 1
imp 14290 14276
spec 125 70 1904
spec 14291 5 14292
mp 431 14293 1904
mp 14264 14289 14294
intro 14295
* 17 0
mul0 17
law 14298
= 163 321
refl 70
law 14301
subst 14300 1 0 1904 14302
subst 14290 14297 0 14299 14303
= 1 163
subst 14305 70 5 1904 14302
subst 615 70 0 14304 14306
mp 339 1904 14307
intro 14308
mp 207 14296 14309
mp 132 1904 14310
intro 14311
gen 14312
mp 433 1904 14313
intro 14314
dne 14315
intro 14316
intro 14317
gen 14318
gen 14319
mp 879 14259 14320
intro 14321
+ 7133 1
= 14323 69
imp 14324 89
all 14325
imp 14326 89
= 25 7133
imp 14328 89
all 14329
imp 14330 89
= 128 7974
imp 14332 89
all 14333
imp 14334 89
+ 7974 1
= 14336 5
imp 14337 89
all 14338
imp 14339 89
imp 14340 136
imp 14335 14341
spec 6590 7130 6591
spec 14342 59 14343
= 5 7130
imp 615 136
spec 125 5 1904
spec 14346 7130 14347
= 1 7133
refl 7130
law 14350
subst 14349 7130 5 7156 14351
mp 14345 14348 14352
mp 14331 14344 14353
= 14336 163
imp 14355 89
all 14356
imp 14357 89
imp 269 14358
imp 8809 14359
= 162 472
imp 14361 89
all 14362
imp 14363 89
imp 123 14364
imp 6640 14365
all 14366
spec 13177 5 13178
spec 14367 51 14368
spec 14360 1 14369
mp 5754 14370 5756
mp 269 14371 1904
mp 14327 14354 14372
intro 14373
gen 14374
gen 14375
mp 875 14322 14376
intro 14377
mp 206 1904 12372
intro 14379
intro 14380
intro 14381
gen 14382
gen 14383
mp 868 14378 14384
intro 14385
spec 49 1 1904
* 0 5
= 1 14388
refl 48
law 14390
subst 14389 48 5 1904 14391
subst 615 48 0 14387 14392
mp 339 1904 14393
intro 14394
gen 14395
mp 860 1904 14396
intro 14397
dne 14398
intro 14399
gen 14400
mp 863 14386 14401
intro 14402
imp 340 89
imp 14404 89
imp 836 14405
imp 14406 89
imp 14407 89
imp 373 14408
imp 14409 89
imp 14410 89
all 14411
imp 14412 89
spec 14411 1 1904
mp 845 14227 1904
intro 14415
mp 848 2535 14416
intro 14417
mp 851 14414 14418
intro 14419
mp 14413 1904 14420
intro 14421
dne 14422
intro 14423
intro 14424
gen 14425
mp 840 12505 14426
intro 14427
mp 843 1904 14428
intro 14429
dne 14430
intro 14431
intro 14432
gen 14433
mp 857 14403 14434
intro 14435
imp 758 254
imp 254 758
imp 14438 89
imp 14437 14439
= 59 7788
imp 14441 89
all 14442
imp 14443 89
imp 14444 373
imp 373 14444
imp 14446 89
imp 14445 14447
imp 14448 89
imp 2133 14449
imp 3995 377
imp 377 3995
imp 14452 89
imp 14451 14453
imp 14454 89
imp 804 14455
all 14456
spec 816 5 1904
spec 14457 17 14458
spec 14450 1 14459
mp 820 14460 1904
mp 14437 1904 1904
intro 14462
intro 14463
mp 14440 14461 14464
intro 14465
dne 14466
subst 434 69 7786 9381 1904
mp 758 14467 14468
intro 14469
mp 821 1904 14470
= 1 541
refl 69
law 14473
subst 14472 69 7786 9381 14474
spec 11525 17 11527
mp 254 14476 1904
subst 434 7786 69 14475 14477
intro 14478
mp 822 14471 14479
intro 14480
intro 14481
gen 14482
gen 14483
gen 14484
mp 829 14436 14485
intro 14486
= 59 163
imp 14488 89
all 14489
imp 14490 89
imp 373 781
imp 254 14492
all 14493
imp 14494 89
imp 777 14495
imp 14496 89
imp 14497 89
imp 97 14498
imp 14499 89
= 55 127
imp 14501 89
all 14502
imp 14503 89
imp 377 781
imp 373 14505
all 14506
imp 14507 89
imp 14504 14508
imp 14509 89
imp 14510 89
imp 777 14511
imp 14512 89
= 59 599
imp 14514 89
all 14515
imp 14516 89
* 142 51
= 59 14518
imp 14519 89
all 14520
imp 14521 89
imp 14517 14522
imp 3995 14523
imp 14513 14524
= 55 142
imp 14526 89
all 14527
imp 14528 89
imp 512 781
imp 377 14530
all 14531
imp 14532 89
imp 14529 14533
imp 14534 89
imp 14535 89
imp 14504 14536
imp 14537 89
= 59 7133
imp 14539 89
all 14540
imp 14541 89
imp 753 14542
imp 758 14543
imp 14538 14544
all 14545
imp 734 377
imp 512 14547
all 14548
imp 14549 89
imp 725 14550
imp 14551 89
imp 14552 89
imp 729 14553
imp 14554 89
imp 748 758
imp 753 14556
imp 14555 14557
all 14558
all 14559
spec 765 1 1904
spec 764 5 14561
spec 14560 51 14562
spec 14546 17 14563
spec 14525 1 14564
spec 792 1 1904
spec 791 5 14566
mp 804 14567 1904
mp 14500 14565 14568
= 2283 70
spec 14489 17 1904
subst 14305 70 2283 9233 14302
mp 14570 14571 14572
intro 14573
mp 14491 14569 14574
mp 808 14575 1904
subst 434 7133 17 7977 14576
intro 14577
mp 809 1904 14578
= 70 472
imp 14580 89
all 14581
imp 14582 89
imp 1976 14583
spec 799 17 11526
spec 14584 5 14585
mp 373 14586 1904
intro 14587
mp 810 14579 14588
intro 14589
intro 14590
gen 14591
gen 14592
gen 14593
mp 817 14487 14594
intro 14595
= 474 541
imp 14597 89
all 14598
imp 14599 89
* 127 64
= 14601 69
spec 14598 64 1904
* 142 7786
= 14604 1
* 321 5
* 472 17
= 14607 2283
refl 14606
law 14609
subst 14608 321 17 1904 14610
= 1 14607
spec 8491 1 8492
spec 8019 5 14613
subst 14612 14606 14601 14614 14610
subst 14605 14606 69 14611 14615
mp 14602 14603 14616
intro 14617
mp 14600 1904 14618
intro 14619
gen 14620
mp 402 1904 14621
intro 14622
dne 14623
intro 14624
gen 14625
gen 14626
gen 14627
mp 801 14596 14628
intro 14629
spec 97 5 1904
mp 777 1904 14631
mp 97 1904 12328
spec 768 1 1904
spec 767 51 14634
spec 3990 1 1904
mp 373 14636 1904
mp 254 14637 1904
mp 770 14635 14638
intro 14639
intro 14640
gen 14641
mp 784 14633 14642
intro 14643
mp 787 14632 14644
intro 14645
intro 14646
gen 14647
gen 14648
mp 793 14630 14649
intro 14650
gen 12398
gen 14652
mp 769 14651 14653
intro 14654
= 59 4059
imp 14656 89
all 14657
imp 14658 89
= 59 1653
imp 14660 89
all 14661
imp 14662 89
* 142 1450
= 59 14664
imp 14665 89
all 14666
imp 14667 89
= 59 2986
imp 14669 89
all 14670
imp 14671 89
imp 14672 254
imp 14668 14673
all 14674
imp 14675 89
imp 14663 14676
imp 14677 89
imp 14678 89
imp 14659 14679
imp 14680 89
imp 14681 89
all 14682
* 438 1546
= 59 14684
imp 14685 89
all 14686
imp 14687 89
imp 14688 378
all 14689
imp 14690 89
imp 254 14691
imp 14692 89
imp 14693 89
imp 14668 14694
imp 14695 89
imp 14696 89
all 14697
imp 14698 89
spec 700 2648 1904
spec 14699 1866 14700
= 70 7788
imp 14702 89
all 14703
imp 14704 89
= 321 1653
imp 14706 89
all 14707
imp 14708 89
= 321 4059
imp 14710 89
all 14711
imp 14712 89
mp 14678 1904 1904
intro 14714
intro 14715
mp 14680 1904 14716
intro 14717
dne 14718
mp 14675 1904 1904
intro 14720
intro 14721
mp 14677 14719 14722
intro 14723
dne 14724
spec 14674 17 14725
= 744 744
spec 14711 438 1904
refl 744
law 14729
mp 14727 14728 14730
intro 14731
mp 14713 14726 14732
= 749 749
spec 14707 142 1904
refl 749
law 14736
mp 14734 14735 14737
intro 14738
mp 14709 14733 14739
= 321 6961
imp 14741 89
all 14742
imp 14743 89
= 70 6961
imp 14745 89
all 14746
imp 14747 89
imp 411 1877
imp 499 14749
imp 434 2101
imp 2298 14751
all 14752
spec 705 17 1904
spec 14753 5 14754
spec 14750 7788 14755
= 321 2986
imp 14757 89
all 14758
imp 14759 89
= 321 14664
imp 14761 89
all 14762
imp 14763 89
= 59 4134
imp 14765 89
all 14766
imp 14767 89
imp 14768 373
imp 14688 14769
= 70 2986
imp 14771 89
all 14772
imp 14773 89
all 14770
imp 14775 89
imp 14774 14776
= 70 14664
imp 14778 89
all 14779
imp 14780 89
imp 14777 89
imp 14782 89
imp 14781 14783
mp 14782 1904 1904
intro 14785
intro 14786
mp 14784 1904 14787
intro 14788
dne 14789
mp 14775 1904 1904
intro 14791
intro 14792
mp 14777 14790 14793
intro 14794
dne 14795
spec 14770 17 14796
mp 14764 14797 1904
mp 14760 14798 1904
mp 403 14756 14799
= 59 6978
imp 14801 89
all 14802
imp 14803 89
* 13168 1
= 14805 439
imp 14806 89
all 14807
imp 14808 89
imp 434 14809
* 2010 1
= 14811 7614
imp 14812 89
all 14813
imp 14814 89
imp 434 14815
all 14816
spec 714 127 1904
spec 14817 1 14818
spec 14810 142 14819
imp 2006 734
imp 2685 14821
= 441 730
imp 14823 89
all 14824
imp 14825 89
all 14822
imp 14827 89
imp 14826 14828
= 441 1450
imp 14830 89
all 14831
imp 14832 89
imp 14829 89
imp 14834 89
imp 14833 14835
mp 14834 1904 1904
intro 14837
intro 14838
mp 14836 1904 14839
intro 14840
dne 14841
mp 14827 1904 1904
intro 14843
intro 14844
mp 14829 14842 14845
intro 14846
dne 14847
spec 14822 1 14848
= 8017 14664
imp 14850 89
all 14851
imp 14852 89
imp 652 89
= 142 0
imp 14855 89
imp 14809 434
imp 14856 14857
= 438 0
imp 14859 89
imp 14815 434
imp 14860 14861
all 14862
spec 720 127 1904
spec 14863 1 14864
spec 14858 730 14865
mp 14854 14866 1904
= 1 472
refl 321
law 14869
subst 14868 321 5 1904 14870
mp 14781 1904 1904
intro 14872
intro 14873
mp 14784 1904 14874
intro 14875
dne 14876
subst 14688 5 321 14871 14877
mp 14853 14867 14878
mp 2006 14849 14879
= 8017 2986
imp 14881 89
all 14882
imp 14883 89
spec 14858 438 14865
mp 14854 14885 1904
mp 14774 1904 1904
intro 14887
intro 14888
mp 14777 14790 14889
intro 14890
dne 14891
subst 14768 5 321 14871 14892
mp 14884 14886 14893
mp 734 14880 14894
mp 512 14820 14895
subst 14804 321 5 1904 14896
mp 14748 14800 14897
mp 14744 1904 14898
intro 14899
gen 14900
mp 410 14740 14901
intro 14902
dne 14903
mp 14705 1904 14904
intro 14905
gen 14906
mp 14683 14701 14907
intro 14908
dne 14909
mp 758 1904 14910
intro 14911
= 1 754
= 1788 0
spec 49 17 1904
subst 14914 0 5 12348 14915
refl 7786
law 14917
subst 14913 7786 0 14916 14918
spec 102 1 1904
subst 434 0 7786 14919 14920
mp 758 1904 14921
intro 14922
mp 864 14912 14923
intro 14924
dne 14925
intro 14926
intro 14927
intro 14928
gen 14929
gen 14930
gen 14931
gen 14932
gen 14933
mp 766 14655 14934
intro 14935
spec 401 1 1904
= 142 208
imp 14938 89
all 14939
spec 213 127 1904
mp 14854 14941 1904
= 163 17
* 163 208
= 14944 235
* 161 208
* 127 208
= 14946 14947
= 161 127
imp 14948 14949
* 13617 208
= 14951 236
= 13617 5
imp 14952 14953
all 14954
spec 244 163 1904
spec 14955 17 14956
spec 14950 1 14957
= 10047 321
* 161 438
= 14960 1
* 599 5
* 1992 17
= 14963 1
spec 7642 17 7643
subst 14964 161 749 14965 1904
= 1 14963
* 6961 17
= 14968 1
* 127 2648
* 142 744
= 14971 1
* 1866 142
spec 10037 142 10038
* 163 142
= 14960 3268
refl 14975
law 14977
subst 14976 163 1866 8516 14978
= 1 14960
spec 10049 142 10050
subst 14980 14975 14970 14981 14978
subst 14972 14975 14973 14979 14982
subst 14972 14973 7789 14974 14983
* 127 472
* 142 13168
= 14986 474
spec 7642 5 7643
refl 14985
law 14989
subst 14987 472 2648 14988 14990
= 7611 7662
spec 8491 142 8492
spec 14992 5 14993
subst 14969 14985 14970 14991 14994
subst 14969 14970 7789 14984 14995
= 14963 2283
spec 7642 127 7643
refl 14962
law 14999
subst 14997 599 7788 14998 15000
subst 14964 9266 7789 14996 15001
subst 14967 14962 7789 15002 15000
subst 14961 14973 7789 14974 14979
subst 14961 7789 14962 15003 15004
subst 14961 14962 749 14966 15005
subst 14959 142 208 1904 15006
mp 14945 14958 15007
mp 14943 1904 15008
intro 15009
gen 15010
mp 14940 14942 15011
intro 15012
dne 15013
mp 431 14937 15014
intro 15015
mp 403 1904 15016
intro 15017
gen 15018
mp 710 1904 15019
intro 15020
dne 15021
intro 15022
intro 15023
gen 15024
gen 15025
gen 15026
mp 721 14936 15027
intro 15028
= 8488 161
imp 15030 89
all 15031
imp 15032 89
spec 15031 1 1904
= 14962 1
* 142 163
= 15036 474
refl 9521
law 15038
subst 15037 70 5 1904 15039
= 1 15036
= 15036 1
* 127 2283
* 142 1866
= 15044 1
* 1 541
* 5 599
= 15047 59
refl 15046
law 15049
subst 15048 541 754 8182 15050
* 1788 17
spec 8503 17 8504
* 321 17
* 472 127
= 15055 1788
refl 15054
law 15057
subst 15056 321 1788 8671 15058
= 1 15055
spec 8019 17 14613
subst 15060 15054 15043 15061 15058
subst 15045 15054 15052 15059 15062
subst 15045 15052 15046 15053 15063
subst 15045 15046 7765 15051 15064
subst 15037 70 2283 9233 15039
subst 15042 15043 7765 15065 15066
subst 15041 9521 7765 15067 15039
= 9266 1
* 17 1788
= 14970 1
* 2283 127
spec 9225 127 9226
* 70 127
= 14975 3237
refl 15074
law 15076
subst 15075 70 2283 9233 15077
= 1 14975
spec 9208 127 9238
subst 15079 15074 15070 15080 15077
subst 15071 15074 15072 15078 15081
subst 15071 15072 7765 15073 15082
= 14985 321
refl 9246
law 15085
subst 15084 321 1788 8671 15086
spec 8016 1 8022
subst 15069 9246 15070 15087 15088
subst 15069 15070 7765 15083 15089
= 14962 64
refl 707
law 15092
subst 15091 541 754 8182 15093
subst 15035 8108 7765 15090 15094
subst 15035 7765 9521 15068 15095
subst 15035 9521 163 15040 15096
mp 708 15034 15097
intro 15098
mp 15033 1904 15099
intro 15100
gen 15101
mp 433 1904 15102
intro 15103
dne 15104
intro 15105
gen 15106
gen 15107
gen 15108
mp 715 15029 15109
intro 15110
= 8018 17
spec 1969 59 1904
* 438 69
= 15114 1
* 13168 5
= 15116 1
= 15116 64
refl 8017
law 15119
subst 15118 472 127 1904 15120
subst 15117 321 17 1904 15121
= 1 15116
* 438 70
= 14805 15124
spec 7655 5 7656
spec 15125 1 15126
subst 15123 8017 8018 15127 15120
subst 15115 8017 17 15122 15128
mp 15112 15113 15129
intro 15130
mp 1971 1904 15131
intro 15132
gen 15133
mp 402 1904 15134
intro 15135
dne 15136
mp 1961 1904 15137
intro 15138
gen 15139
mp 402 1904 15140
intro 15141
dne 15142
intro 15143
intro 15144
gen 15145
gen 15146
gen 15147
mp 706 15111 15148
intro 15149
imp 512 378
all 15151
imp 15152 89
imp 254 15153
imp 15154 89
imp 15155 89
imp 377 15156
imp 15157 89
imp 15158 89
all 15159
imp 15160 89
imp 8809 15161
imp 6577 695
all 15163
spec 698 5 1904
spec 15164 5 15165
spec 15162 1 15166
mp 5754 15167 5756
gen 15168
gen 15169
mp 701 15150 15170
intro 15171
= 25 277
imp 15173 89
all 15174
imp 15175 89
imp 15176 695
all 15177
all 15178
imp 698 15179
all 15180
= 25 0
imp 15182 89
all 15183
imp 15184 89
imp 15185 695
all 15186
all 15187
ind 698
imp 373 255
all 15190
imp 15191 89
imp 92 15192
imp 15193 89
imp 15194 89
imp 254 15195
imp 15196 89
spec 693 1 1904
imp 13070 89
all 15199
imp 15200 89
imp 373 373
imp 254 15202
all 15203
imp 15204 89
imp 15201 15205
imp 15206 89
imp 15207 89
imp 434 15208
imp 15209 89
spec 249 5 1904
mp 15185 15211 1904
subst 340 5 0 15212 2172
spec 263 1 1904
subst 15210 0 5 15213 15214
mp 15197 15198 15215
intro 15216
intro 15217
gen 15218
gen 15219
mp 15188 15189 15220
imp 314 837
= 322 17
imp 15223 89
all 15224
imp 15225 89
imp 15226 89
imp 299 15227
imp 15228 89
imp 320 15229
imp 15230 89
imp 15222 15231
imp 15232 89
imp 15233 89
all 15234
spec 365 1 1904
spec 364 5 15236
imp 682 89
all 15238
imp 15239 89
imp 529 89
all 15241
imp 6018 695
imp 6152 695
all 15244
spec 15245 1 1904
spec 15243 17 15246
spec 367 127 8993
= 128 572
imp 15249 89
all 15250
imp 15251 89
spec 9691 277 9692
mp 15230 1904 1904
intro 15254
intro 15255
mp 15232 1904 15256
intro 15257
dne 15258
imp 13042 89
= 2 127
imp 15261 89
all 15262
imp 15263 89
spec 12440 17 12441
spec 112 17 1904
mp 15264 15265 15266
subst 206 0 17 1904 12445
mp 314 1904 15268
intro 15269
mp 15260 15267 15270
mp 320 15259 15271
mp 299 1904 1904
intro 15273
intro 15274
mp 15228 15272 15275
intro 15276
dne 15277
mp 299 15253 15278
mp 15252 15279 1904
mp 8787 15248 15280
mp 1339 15247 15281
imp 734 513
all 15283
imp 15284 89
imp 377 15285
imp 15286 89
imp 15287 89
imp 512 15288
imp 15289 89
imp 15290 89
all 15291
imp 15292 89
spec 15291 1 1904
= 17 127
imp 14855 15295
+ 441 127
= 15297 142
imp 15298 89
all 15299
imp 15300 89
imp 15301 89
imp 598 15302
imp 15303 89
imp 5888 15304
imp 15305 89
imp 15296 15306
imp 15307 89
imp 734 254
imp 377 15309
all 15310
imp 15311 89
imp 512 15312
imp 15313 89
imp 15314 89
imp 373 15315
imp 15316 89
imp 15317 15290
imp 15308 15318
= 5 142
imp 14859 15320
+ 2337 17
= 15322 438
imp 15323 89
all 15324
imp 15325 89
imp 15326 89
imp 1539 15327
imp 15328 89
imp 5937 15329
imp 15330 89
imp 15321 15331
imp 15332 89
imp 2006 254
imp 373 15334
all 15335
imp 15336 89
imp 734 15337
imp 15338 89
imp 15339 89
imp 254 15340
imp 15341 89
imp 2006 15309
all 15343
imp 15344 89
imp 512 15345
imp 15346 89
imp 15347 89
imp 734 15348
imp 15349 89
imp 15342 15350
imp 15333 15351
all 15352
= 730 0
imp 15354 653
+ 2693 17
= 15356 127
imp 15357 89
all 15358
imp 15359 89
imp 15360 89
imp 1741 15361
imp 15362 89
imp 8842 15363
imp 15364 89
imp 15355 15365
imp 15366 89
imp 2685 254
imp 373 15368
all 15369
imp 15370 89
imp 2006 15371
imp 15372 89
imp 15373 89
imp 254 15374
imp 15375 89
imp 2685 387
all 15377
imp 15378 89
imp 373 15379
imp 15380 89
imp 15381 89
imp 2006 15382
imp 15383 89
imp 15376 15384
imp 15367 15385
all 15386
all 15387
spec 687 127 1904
spec 15388 17 15389
spec 15353 5 15390
spec 15319 1 15391
mp 674 15392 1904
mp 529 15393 1904
mp 682 15294 15394
intro 15395
mp 15293 1904 15396
intro 15397
gen 15398
mp 15242 15282 15399
intro 15400
dne 15401
mp 15240 1904 15402
intro 15403
gen 15404
mp 15235 15237 15405
intro 15406
dne 15407
mp 695 1904 15408
intro 15409
subst 15210 0 5 12348 15214
mp 15197 15198 15411
intro 15412
mp 695 1904 15413
intro 15414
mp 864 15410 15415
intro 15416
dne 15417
intro 15418
gen 15419
gen 15420
intro 15421
gen 15422
mp 15181 15221 15423
mp 699 15172 15424
intro 15425
imp 512 15309
all 15427
imp 15428 89
imp 512 15429
imp 15430 89
imp 15431 89
imp 377 15432
imp 15433 89
imp 15434 15290
imp 734 378
all 15436
imp 15437 89
imp 254 15438
imp 15439 89
imp 15440 89
imp 512 15441
imp 15442 89
imp 373 15309
all 15444
imp 15445 89
imp 512 15446
imp 15447 89
imp 15448 89
imp 254 15449
imp 15450 89
imp 15443 15451
all 15452
spec 398 17 1904
spec 15453 127 15454
spec 15435 1 15455
+ 142 441
= 450 15457
imp 15458 89
all 15459
imp 15460 89
imp 15461 89
all 15462
imp 15463 89
+ 142 7614
+ 438 2337
= 15465 15466
imp 15467 89
all 15468
imp 15469 89
imp 15470 89
all 15471
imp 15472 89
imp 15317 15434
imp 15473 15474
* 1450 5
+ 438 15476
+ 127 2693
= 15477 15478
imp 15479 89
all 15480
imp 15481 89
imp 15482 89
all 15483
imp 15484 89
imp 512 15334
all 15486
imp 15487 89
imp 734 15488
imp 15489 89
imp 15490 89
imp 377 15491
imp 15492 89
imp 15493 15342
imp 15485 15494
all 15495
+ 142 10349
+ 127 10371
= 15497 15498
imp 15499 89
all 15500
imp 15501 89
imp 15502 89
all 15503
imp 15504 89
imp 377 15368
all 15506
imp 15507 89
imp 2006 15508
imp 15509 89
imp 15510 89
imp 373 15511
imp 15512 89
imp 15513 15376
imp 15505 15514
all 15515
all 15516
spec 534 127 1904
spec 15517 5 15518
spec 15496 17 15519
spec 15475 1 15520
imp 14855 315
+ 441 5
= 15523 142
imp 15524 89
all 15525
imp 15526 89
imp 15527 89
imp 608 15528
imp 15529 89
imp 5888 15530
imp 15531 89
imp 15522 15532
imp 15533 89
+ 17 7614
= 15535 15466
imp 15536 89
all 15537
imp 15538 89
imp 15539 89
all 15540
imp 15541 89
imp 15534 15542
imp 339 1889
= 350 438
imp 15545 89
all 15546
imp 15547 89
imp 15548 89
imp 349 15549
imp 15550 89
imp 345 15551
imp 15552 89
imp 15544 15553
imp 15554 89
+ 730 321
= 422 15556
imp 15557 89
all 15558
imp 15559 89
imp 15560 89
all 15561
imp 15562 89
imp 15555 15563
all 15564
spec 650 17 1904
spec 15565 127 15566
spec 15543 5 15567
mp 674 15568 1904
mp 15464 15521 15569
mp 529 15570 1904
mp 521 15456 15571
intro 15572
intro 15573
gen 15574
gen 15575
gen 15576
gen 15577
mp 688 15426 15578
intro 15579
imp 314 206
= 14260 142
imp 15582 89
imp 540 15583
imp 15584 89
imp 15585 89
all 15586
imp 15587 89
imp 320 15588
imp 15589 89
imp 15581 15590
imp 15591 89
imp 15592 89
all 15593
= 300 438
imp 15595 89
imp 299 15596
imp 15597 89
imp 15598 89
all 15599
imp 15600 89
imp 345 15601
imp 15602 89
imp 559 15603
imp 15604 89
imp 15605 89
all 15606
imp 15607 89
spec 567 17 1904
spec 15608 5 15609
+ 438 474
= 473 15611
imp 15612 89
all 15613
imp 15614 89
imp 15615 89
all 15616
imp 15617 89
spec 15616 1 1904
+ 5 70
+ 127 14297
= 15620 15621
spec 642 0 1904
= 422 1
+ 163 17
= 15625 1
* 127 0
+ 142 15627
= 1 15628
= 15628 1
= 15628 143
refl 15621
law 15632
subst 15631 14297 0 14299 15633
subst 15630 8140 127 8144 15634
subst 15629 15621 127 15635 15633
= 5 127
imp 314 15637
+ 321 17
= 15639 142
imp 15640 89
all 15641
imp 15642 89
imp 15643 89
imp 1596 15644
imp 15645 89
imp 320 15646
imp 15647 89
imp 15638 15648
imp 15649 89
imp 652 339
= 162 438
imp 15652 89
imp 608 15653
imp 15654 89
imp 15655 89
all 15656
imp 15657 89
imp 658 15658
imp 15659 89
imp 15651 15660
imp 15661 89
imp 652 1889
+ 474 5
= 15664 438
imp 15665 89
all 15666
imp 15667 89
imp 15668 89
imp 540 15669
imp 15670 89
imp 658 15671
imp 15672 89
imp 15663 15673
imp 15674 89
imp 15675 15582
imp 15662 15676
imp 14855 339
= 13169 730
imp 15679 89
imp 6874 15680
imp 15681 89
imp 15682 89
all 15683
imp 15684 89
imp 5888 15685
imp 15686 89
imp 15678 15687
imp 15688 89
imp 14855 2061
= 15523 730
imp 15691 89
all 15692
imp 15693 89
imp 15694 89
imp 608 15695
imp 15696 89
imp 5888 15697
imp 15698 89
imp 15690 15699
imp 15700 89
imp 15701 610
imp 15689 15702
all 15703
= 542 1450
imp 15705 89
imp 540 15706
imp 15707 89
imp 15708 89
all 15709
imp 15710 89
imp 320 15711
imp 15712 89
imp 536 15713
imp 15714 89
imp 314 2350
= 322 1450
imp 15717 89
all 15718
imp 15719 89
imp 15720 89
imp 299 15721
imp 15722 89
imp 320 15723
imp 15724 89
imp 15716 15725
imp 15726 89
= 300 730
imp 15727 15728
imp 15715 15729
all 15730
all 15731
spec 638 127 1904
spec 15732 17 15733
spec 15704 1 15734
spec 15677 5 15735
mp 15592 15736 1904
mp 15650 15737 1904
subst 15626 127 15621 15636 15738
+ 2283 5
= 1 15625
= 15625 42
refl 350
law 15743
subst 15742 70 2283 9233 15744
subst 15741 350 15740 15745 15744
+ 5 2283
spec 6447 2283 6448
= 422 25
refl 15620
law 15750
subst 15749 70 2283 9233 15751
subst 15624 15747 15740 15748 15752
subst 15624 15740 350 15746 15753
subst 15624 350 15621 15739 15754
mp 15622 15623 15755
intro 15756
mp 644 15619 15757
intro 15758
mp 15618 1904 15759
intro 15760
gen 15761
mp 15594 15610 15762
intro 15763
dne 15764
intro 15765
gen 15766
gen 15767
gen 15768
mp 651 15580 15769
intro 15770
imp 652 314
= 13121 438
imp 15773 89
imp 608 15774
imp 15775 89
imp 15776 89
all 15777
imp 15778 89
imp 658 15779
imp 15780 89
imp 15772 15781
imp 15782 89
imp 15675 546
imp 15783 15784
imp 658 15785
imp 15701 613
imp 15689 15787
imp 5888 15788
all 15789
imp 15728 89
imp 299 15791
imp 15792 89
imp 15727 15793
imp 15715 15794
imp 320 15795
all 15796
all 15797
spec 632 127 1904
spec 15798 17 15799
spec 15790 5 15800
spec 15786 1 15801
mp 320 15802 15271
mp 553 15803 1904
mp 333 15804 1904
mp 301 1904 1904
intro 15806
intro 15807
mp 303 15805 15808
intro 15809
dne 15810
mp 301 1904 15811
intro 15812
= 1398 1
mp 316 1904 1904
intro 15815
intro 15816
mp 332 1904 15817
intro 15818
dne 15819
mp 314 15820 1904
spec 3 1 1904
= 1398 13
spec 49 5 1904
= 541 2283
subst 15825 17 0 1904 14474
subst 13191 14388 0 15824 15826
refl 300
law 15828
subst 15823 69 0 15827 15829
subst 15814 2 1 15822 15830
subst 15814 1 127 15821 15831
mp 301 1904 15832
intro 15833
mp 716 15813 15834
intro 15835
dne 15836
intro 15837
intro 15838
gen 15839
gen 15840
gen 15841
gen 15842
mp 639 15771 15843
intro 15844
mp 550 1904 1904
intro 15846
intro 15847
mp 552 1904 15848
intro 15849
dne 15850
mp 320 15851 1904
= 1398 142
imp 15853 89
imp 662 15854
imp 15855 89
= 663 438
imp 15857 89
all 15858
imp 15859 89
imp 15860 89
imp 662 15861
imp 15862 89
imp 598 15858
imp 15864 89
+ 1992 1
= 15866 730
imp 15867 89
imp 6874 15868
imp 15869 89
imp 653 89
imp 11861 15871
+ 599 5
= 15873 438
imp 15874 89
imp 1443 15875
imp 15876 89
= 594 730
imp 15878 89
all 15879
imp 15880 89
+ 1992 17
= 15882 730
imp 15883 89
imp 15881 15884
imp 15885 89
+ 439 1
= 15887 730
imp 15888 89
imp 6874 15889
imp 15890 89
= 142 5
imp 15892 616
imp 15893 89
imp 15891 15894
imp 15886 15895
= 573 1450
imp 15897 89
all 15898
imp 15899 89
* 730 438
+ 15901 127
= 15902 1450
imp 15903 89
imp 15900 15904
imp 15905 89
= 7 1450
imp 15907 89
all 15908
imp 15909 89
+ 7614 1
= 15911 1450
imp 15912 89
imp 15910 15913
imp 15914 89
imp 11861 89
imp 12126 15916
imp 15917 89
imp 15915 15918
imp 15906 15919
all 15920
* 1450 730
+ 15922 17
= 15923 1546
imp 15924 89
imp 3707 15925
imp 15926 89
= 7 1546
imp 15928 89
all 15929
imp 15930 89
+ 15476 1
= 15932 1546
imp 15933 89
imp 15931 15934
imp 15935 89
= 730 5
imp 15937 616
imp 15938 89
imp 15936 15939
imp 15927 15940
all 15941
all 15942
* 1546 127
+ 15944 17
= 15945 1579
imp 15946 89
imp 4461 15947
imp 15948 89
= 7 1579
imp 15950 89
all 15951
imp 15952 89
+ 10349 1
= 15954 1579
imp 15955 89
imp 15953 15956
imp 15957 89
imp 15958 618
imp 15949 15959
all 15960
all 15961
all 15962
= 600 2371
imp 15964 89
imp 598 15965
imp 15966 89
= 609 2371
imp 15968 89
imp 608 15969
imp 15970 89
imp 15971 618
imp 15967 15972
all 15973
all 15974
all 15975
all 15976
spec 625 438 1904
spec 15977 142 15978
spec 15963 127 15979
spec 15943 5 15980
spec 15921 1 15981
spec 15896 17 15982
mp 15877 15983 1904
mp 15865 15984 1904
mp 653 1904 1904
intro 15986
intro 15987
mp 15872 15985 15988
intro 15989
dne 15990
subst 15870 5 17 15991 1904
intro 15992
mp 598 1904 1904
mp 15857 15994 1904
intro 15995
mp 15865 15993 15996
mp 604 1904 15997
intro 15998
gen 15999
mp 15859 1904 16000
intro 16001
dne 16002
intro 16003
mp 15860 1904 1904
intro 16005
intro 16006
mp 15862 1904 16007
intro 16008
dne 16009
mp 15860 16004 16010
intro 16011
mp 662 1904 1904
intro 16013
intro 16014
mp 15862 1904 16015
intro 16016
dne 16017
mp 662 16012 16018
intro 16019
imp 652 15320
imp 658 15863
imp 16022 89
imp 16021 16023
mp 16022 1904 1904
intro 16025
intro 16026
mp 16024 1904 16027
intro 16028
dne 16029
mp 658 16030 1904
mp 15863 16020 16031
intro 16032
mp 543 1904 1904
intro 16034
intro 16035
mp 545 1904 16036
intro 16037
dne 16038
mp 543 16033 16039
intro 16040
mp 540 1904 1904
intro 16042
intro 16043
mp 545 1904 16044
intro 16045
dne 16046
mp 540 16041 16047
intro 16048
mp 546 16049 1904
mp 15856 1904 16050
intro 16051
gen 16052
mp 548 15852 16053
intro 16054
dne 16055
intro 16056
intro 16057
intro 16058
gen 16059
gen 16060
gen 16061
gen 16062
mp 633 15845 16063
intro 16064
= 438 208
imp 16066 89
all 16067
spec 270 142 1904
imp 3726 269
imp 6648 16070
spec 11449 183 11450
spec 16071 142 16072
imp 112 275
spec 190 0 1904
spec 16074 17 16075
mp 15264 16076 15266
mp 6644 16073 16077
intro 15994
intro 16079
mp 603 1904 16080
intro 16081
dne 16082
mp 598 16078 16083
mp 5888 16069 16084
= 142 17
imp 614 89
imp 16086 16087
imp 16088 89
= 573 6
imp 16090 89
all 16091
imp 16092 89
* 208 142
+ 16094 127
= 16095 730
imp 16096 89
imp 16093 16097
imp 16098 89
* 208 17
+ 16100 5
= 16101 730
imp 16102 89
imp 188 16103
imp 16104 89
imp 5458 11369
imp 5308 16106
spec 229 142 1904
spec 16107 17 16108
+ 8743 17
= 16110 1450
+ 58 142
= 16112 1450
imp 16113 1339
imp 16111 16114
imp 12993 16115
= 573 277
imp 16117 89
all 16118
imp 16119 89
+ 9980 127
= 16121 1546
+ 10506 438
= 16123 1546
imp 16124 219
imp 16122 16125
imp 16120 16126
all 16127
= 3370 572
imp 16129 89
all 16130
imp 16131 89
+ 1913 142
= 16133 1579
= 1099 1579
imp 16135 219
imp 16134 16136
imp 16132 16137
all 16138
all 16139
= 580 2423
= 583 2423
imp 16142 219
imp 16141 16143
imp 578 16144
all 16145
all 16146
all 16147
all 16148
spec 592 730 1904
spec 16149 1 16150
spec 12206 5 16151
spec 16140 127 16152
spec 16128 17 16153
spec 16116 142 16154
mp 188 16155 1904
mp 16102 16156 1904
mp 16096 16157 1904
mp 13167 16109 16158
= 3370 183
imp 16160 89
all 16161
imp 16162 89
+ 6466 142
= 16164 1450
+ 58 17
= 16166 1450
imp 16167 5458
imp 16165 16168
imp 16163 16169
= 2391 277
imp 16171 89
all 16172
imp 16173 89
+ 9980 438
= 16175 1546
+ 10506 127
= 16177 1546
imp 16178 219
imp 16176 16179
imp 16174 16180
all 16181
= 1912 572
imp 16183 89
all 16184
imp 16185 89
+ 1913 730
= 16187 1579
imp 16188 16136
imp 16186 16189
all 16190
all 16191
spec 12206 127 16151
spec 16192 5 16193
spec 16182 142 16194
spec 16170 17 16195
mp 16093 16196 1904
mp 16096 16197 1904
mp 16102 16198 1904
mp 6581 16159 16199
mp 16086 1904 16200
+ 16094 5
= 16095 16202
= 7082 42
imp 16204 16086
spec 12128 5 12129
spec 16205 16094 16206
= 16164 1
= 16110 16166
subst 2061 142 17 16200 6445
refl 16101
law 16211
subst 16209 17 142 16210 16212
= 1 16110
subst 16214 16101 730 1904 16212
subst 4797 16101 16202 16213 16215
subst 16208 730 16202 16216 1904
mp 16203 16207 16217
mp 614 16201 16218
intro 16219
intro 16220
mp 16102 1904 1904
intro 16222
intro 16223
mp 16104 1904 16224
intro 16225
dne 16226
mp 16102 16221 16227
intro 16228
mp 188 1904 1904
intro 16230
intro 16231
mp 16104 1904 16232
intro 16233
dne 16234
mp 188 16229 16235
intro 16236
+ 1788 17
= 16238 1450
imp 16239 89
imp 3716 16240
imp 16241 89
subst 16242 438 208 1904 1904
mp 16105 16237 16243
intro 16244
mp 16096 1904 1904
intro 16246
intro 16247
mp 16098 1904 16248
intro 16249
dne 16250
mp 16096 16245 16251
intro 16252
mp 16093 1904 1904
intro 16254
intro 16255
mp 16098 1904 16256
intro 16257
dne 16258
mp 16093 16253 16259
intro 16260
+ 3268 142
= 16262 1450
imp 16263 89
imp 12827 16264
imp 16265 89
subst 16266 438 208 1904 1904
mp 16099 16261 16267
mp 16089 1904 16268
intro 16269
gen 16270
mp 16068 16085 16271
intro 16272
dne 16273
intro 16274
intro 16275
gen 16276
gen 16277
gen 16278
gen 16279
gen 16280
gen 16281
mp 626 16065 16282
intro 16283
s 12132
+ 16285 1
= 16286 12132
imp 16287 89
all 16288
imp 16289 89
spec 196 580 1904
+ 12150 1
= 16292 12132
imp 16293 89
all 16294
imp 16295 89
= 16286 12150
imp 16297 89
all 16298
imp 16299 89
+ 3887 438
s 16301
+ 16302 1
+ 12898 142
= 16303 16304
imp 16305 89
all 16306
imp 16307 89
+ 16304 1
= 16309 5
imp 16310 89
all 16311
imp 16312 89
= 16303 5
imp 16314 89
all 16315
imp 16316 89
imp 16313 16317
imp 16308 16318
* 1830 142
+ 16320 730
s 16321
+ 16322 1
= 16323 17
imp 16324 89
all 16325
imp 16326 89
= 16323 5
imp 16328 89
all 16329
imp 16330 89
imp 123 16331
imp 16327 16332
all 16333
s 580
spec 140 16335 1904
spec 16334 583 16336
spec 16319 580 16337
+ 3518 574
+ 16339 1
= 16340 12150
imp 16341 89
all 16342
imp 16343 89
= 16286 16339
imp 16345 89
all 16346
imp 16347 89
+ 3887 1645
= 16303 16349
imp 16350 89
all 16351
imp 16352 89
+ 16349 1
= 16354 5
imp 16355 89
all 16356
imp 16357 89
imp 16358 16317
imp 16353 16359
+ 579 572
spec 16334 16361 16336
spec 16360 583 16362
+ 3518 572
+ 16364 1
= 16365 16339
imp 16366 89
all 16367
imp 16368 89
= 16286 16364
imp 16370 89
all 16371
imp 16372 89
+ 3887 574
= 16303 16374
imp 16375 89
all 16376
imp 16377 89
+ 16374 1
= 16379 5
imp 16380 89
all 16381
imp 16382 89
imp 16383 16317
imp 16378 16384
+ 579 277
spec 16334 16386 16336
spec 16385 16361 16387
= 16335 16386
= 16285 1
imp 16390 16317
spec 125 16335 1904
spec 16391 16386 16392
= 1 16364
addS 579 127
law 16395
refl 16386
law 16397
subst 16394 16386 16335 16396 16398
mp 16389 16393 16399
mp 16373 16388 16400
= 12886 3518
imp 16402 89
all 16403
imp 16404 89
+ 3887 1
= 16406 3887
imp 16407 89
all 16408
imp 16409 89
+ 3887 5
= 16379 16411
imp 16412 89
all 16413
imp 16414 89
imp 12827 16415
imp 16410 16416
+ 16320 1
= 16418 16320
imp 16419 89
all 16420
imp 16421 89
+ 16320 17
+ 16423 1
+ 16320 5
= 16424 16425
imp 16426 89
all 16427
imp 16428 89
imp 123 16429
imp 16422 16430
all 16431
+ 4870 1
= 16433 127
imp 16434 89
all 16435
imp 16436 89
+ 4870 17
+ 16438 1
= 16439 150
imp 16440 89
all 16441
imp 16442 89
imp 123 16443
imp 16437 16444
all 16445
all 16446
spec 159 579 1904
spec 16447 579 16448
spec 16432 277 16449
spec 16417 572 16450
spec 107 579 1904
mp 16405 16451 16452
mp 578 16453 1904
mp 16369 16401 16454
mp 16348 16363 16455
+ 1761 1
= 16457 12150
imp 16458 89
all 16459
imp 16460 89
= 16340 1761
imp 16462 89
all 16463
imp 16464 89
= 16354 12898
imp 16466 89
all 16467
imp 16468 89
= 12899 5
imp 16470 89
all 16471
imp 16472 89
imp 16473 16358
imp 16469 16474
+ 16320 1830
+ 16476 1
= 16477 17
imp 16478 89
all 16479
imp 16480 89
= 16477 5
imp 16482 89
all 16483
imp 16484 89
imp 123 16485
imp 16481 16486
all 16487
spec 140 16361 1904
spec 16488 582 16489
spec 16475 583 16490
* 574 183
+ 16492 1
= 16493 1761
imp 16494 89
all 16495
imp 16496 89
= 16340 16492
imp 16498 89
all 16499
imp 16500 89
* 1645 277
= 16354 16502
imp 16503 89
all 16504
imp 16505 89
+ 16502 1
= 16507 5
imp 16508 89
all 16509
imp 16510 89
imp 16511 16358
imp 16506 16512
* 572 6
spec 16488 16514 16489
spec 16513 582 16515
= 16361 16514
= 16339 1
imp 16518 16358
spec 125 16361 1904
spec 16519 16514 16520
= 1 16492
mulS 572 5
law 16523
refl 16514
law 16525
subst 16522 16514 16361 16524 16526
mp 16517 16521 16527
mp 16501 16516 16528
= 16507 2756
imp 16530 89
all 16531
imp 16532 89
imp 3716 16533
imp 3886 16534
= 1912 1830
imp 16536 89
all 16537
imp 16538 89
= 13856 2392
imp 16540 89
all 16541
imp 16542 89
imp 123 16543
imp 16539 16544
all 16545
= 2026 127
imp 16547 89
all 16548
imp 16549 89
* 2025 17
+ 16551 1
= 16552 163
imp 16553 89
all 16554
imp 16555 89
imp 123 16556
imp 16550 16557
all 16558
all 16559
spec 172 572 1904
spec 16560 572 16561
spec 16546 6 16562
spec 16535 1 16563
mp 3882 16564 3920
mp 201 16565 1904
mp 16497 16529 16566
mp 16465 16491 16567
= 583 583
spec 16459 17 1904
mp 16569 16570 12264
intro 16571
mp 16461 16568 16572
mp 16344 16456 16573
mp 16300 16338 16574
= 583 580
= 12150 1
imp 16577 16313
spec 125 583 1904
spec 16578 580 16579
= 1 12132
refl 580
law 16582
subst 16581 580 438 1904 16583
subst 16577 438 580 16584 1904
mp 16576 16580 16585
mp 16296 16575 16586
mp 16290 16291 16587
intro 16588
mp 201 16589 14142
intro 16590
dne 16591
intro 16592
intro 16593
intro 16594
gen 16595
gen 16596
gen 16597
gen 16598
gen 16599
gen 16600
mp 593 16284 16601
intro 16602
imp 1299 1295
spec 221 5 1904
spec 16604 1 16605
mp 215 16606 1904
mp 219 14208 16607
spec 14346 1 14347
subst 837 1 5 1904 3227
mp 119 16609 16610
mp 123 1904 16611
intro 16612
mp 845 16608 16613
intro 16614
gen 16615
gen 16616
mp 571 16603 16617
intro 16618
= 300 142
imp 16620 89
imp 299 16621
imp 16622 89
imp 16623 89
all 16624
imp 16625 89
imp 16626 89
all 16627
imp 16628 89
imp 269 16629
spec 312 5 1904
spec 16630 1 16631
mp 269 16632 12449
imp 15594 89
imp 652 206
imp 613 89
all 16636
imp 16637 89
imp 658 16638
imp 16639 89
imp 16635 16640
imp 16641 89
imp 16642 89
all 16643
imp 16644 89
spec 16643 5 1904
imp 546 15783
imp 613 15689
all 16648
imp 15793 15715
all 16650
all 16651
spec 557 127 1904
spec 16652 17 16653
spec 16649 5 16654
spec 16647 1 16655
mp 304 16656 1904
mp 553 16646 16657
intro 16658
mp 16645 1904 16659
intro 16660
gen 16661
mp 306 1904 16662
intro 16663
dne 16664
mp 16634 1904 16665
intro 16666
gen 16667
mp 309 16633 16668
intro 16669
dne 16670
mp 566 1904 16671
intro 16672
= 0 0
imp 206 16674
* 5 0
+ 16676 1
= 16677 17
imp 16678 89
imp 349 16679
imp 16680 89
imp 16681 89
all 16682
imp 16683 89
imp 269 16684
imp 16685 89
imp 16675 16686
imp 16687 89
spec 564 0 1904
intro 12445
mp 16675 1904 16690
spec 13043 1 13044
mp 269 16692 1904
mp 12437 16693 12367
intro 16694
dne 16695
intro 16696
mp 16685 16691 16697
intro 16698
mp 16688 16689 16699
intro 16700
mp 566 1904 16701
intro 16702
mp 207 16673 16703
intro 16704
dne 16705
gen 16706
gen 16707
mp 568 16619 16708
intro 16709
imp 201 269
imp 11512 16711
spec 11449 208 11450
spec 16712 17 16713
spec 16074 1 16075
mp 112 16715 8769
mp 275 16714 16716
mp 303 1904 15275
intro 16718
dne 16719
mp 299 16717 16720
mp 320 13045 16721
mp 13042 16722 13058
intro 16723
dne 16724
intro 16725
mp 536 1904 16726
spec 547 1 1904
mp 304 16728 1904
intro 16729
intro 16730
mp 550 16727 16731
intro 16732
intro 16733
gen 16734
gen 16735
gen 16736
gen 16737
mp 558 16710 16738
intro 16739
+ 127 69
+ 0 70
= 16741 16742
imp 16743 89
all 16744
imp 16745 89
imp 16746 89
all 16747
imp 16748 89
spec 436 1 1904
spec 435 5 16750
+ 142 69
= 16752 16742
imp 16753 89
all 16754
imp 16755 89
imp 16756 89
all 16757
imp 16758 89
+ 142 70
= 16741 16760
imp 16761 89
all 16762
imp 16763 89
imp 16764 89
all 16765
imp 16766 89
+ 142 163
+ 438 321
= 16768 16769
imp 16770 89
all 16771
imp 16772 89
imp 16773 89
all 16774
imp 16775 89
+ 438 163
+ 17 321
= 16777 16778
imp 16779 89
all 16780
imp 16781 89
imp 16782 89
all 16783
imp 16784 89
= 16768 16778
imp 16786 89
all 16787
imp 16788 89
imp 16789 89
all 16790
imp 16791 89
imp 16785 16792
imp 16776 16793
+ 438 472
= 16795 484
imp 16796 89
all 16797
imp 16798 89
imp 16799 89
all 16800
imp 16801 89
= 16795 475
imp 16803 89
all 16804
imp 16805 89
imp 16806 89
all 16807
imp 16808 89
imp 482 16809
imp 16802 16810
all 16811
spec 470 1 1904
spec 469 5 16813
spec 16812 17 16814
spec 16794 0 16815
+ 127 70
= 16752 16817
imp 16818 89
all 16819
imp 16820 89
imp 16821 89
all 16822
imp 16823 89
= 422 16769
imp 16825 89
all 16826
imp 16827 89
imp 16828 89
all 16829
imp 16830 89
imp 16785 16831
spec 494 1 1904
spec 493 17 16833
spec 16832 5 16834
= 70 438
imp 16836 89
all 16837
imp 16838 89
+ 438 7614
+ 17 2337
= 16840 16841
imp 16842 89
all 16843
imp 16844 89
imp 16845 89
all 16846
imp 16847 89
imp 16848 16785
imp 16839 16849
= 321 730
imp 16851 89
all 16852
imp 16853 89
+ 127 15476
+ 17 2693
= 16855 16856
imp 16857 89
all 16858
imp 16859 89
imp 16860 89
all 16861
imp 16862 89
imp 16863 482
imp 16854 16864
all 16865
spec 504 1 1904
spec 503 127 16867
spec 16866 17 16868
spec 16850 5 16869
mp 518 1904 1904
intro 16871
intro 16872
mp 520 1904 16873
intro 16874
dne 16875
mp 377 1904 1904
intro 16877
intro 16878
mp 517 16876 16879
intro 16880
dne 16881
mp 377 16870 16882
mp 449 16883 1904
mp 16824 16835 16884
mp 16767 16816 16885
spec 507 1 1904
spec 506 17 16887
mp 373 1904 1904
intro 16889
intro 16890
mp 520 1904 16891
intro 16892
dne 16893
mp 373 16888 16894
mp 16759 16886 16895
mp 16749 16751 16896
mp 254 1904 16897
mp 377 1904 16882
imp 734 373
imp 512 16900
all 16901
imp 16902 89
imp 16839 16903
imp 16904 89
imp 16905 89
imp 1976 16906
mp 16905 1904 1904
intro 16908
intro 16909
mp 16907 1904 16910
intro 16911
dne 16912
mp 16902 1904 1904
intro 16914
intro 16915
mp 16904 16913 16916
intro 16917
dne 16918
spec 16901 1 16919
+ 438 69
= 16921 16742
imp 16922 89
all 16923
imp 16924 89
imp 16925 89
all 16926
imp 16927 89
spec 435 127 16750
= 16921 16760
imp 16930 89
all 16931
imp 16932 89
imp 16933 89
all 16934
imp 16935 89
+ 730 163
= 16937 16769
imp 16938 89
all 16939
imp 16940 89
imp 16941 89
all 16942
imp 16943 89
= 16937 16778
imp 16945 89
all 16946
imp 16947 89
imp 16948 89
all 16949
imp 16950 89
imp 16785 16951
imp 16944 16952
+ 1450 472
= 16954 484
imp 16955 89
all 16956
imp 16957 89
imp 16958 89
all 16959
imp 16960 89
= 16954 475
imp 16962 89
all 16963
imp 16964 89
imp 16965 89
all 16966
imp 16967 89
imp 482 16968
imp 16961 16969
all 16970
spec 469 127 16813
spec 16971 17 16972
spec 16953 0 16973
+ 438 70
= 16752 16975
imp 16976 89
all 16977
imp 16978 89
imp 16979 89
all 16980
imp 16981 89
spec 16832 127 16834
= 70 730
imp 16984 89
all 16985
imp 16986 89
= 15477 16856
imp 16988 89
all 16989
imp 16990 89
imp 16991 89
all 16992
imp 16993 89
imp 16994 16785
imp 16987 16995
= 321 1450
imp 16997 89
all 16998
imp 16999 89
+ 127 10349
+ 17 10371
= 17001 17002
imp 17003 89
all 17004
imp 17005 89
imp 17006 89
all 17007
imp 17008 89
imp 17009 482
imp 17000 17010
all 17011
spec 503 142 16867
spec 17012 17 17013
spec 16996 127 17014
mp 512 17015 1904
+ 142 2337
= 16840 17017
imp 17018 89
all 17019
imp 17020 89
imp 17021 89
all 17022
imp 17023 89
+ 730 15476
= 17025 16856
imp 17026 89
all 17027
imp 17028 89
imp 17029 89
all 17030
imp 17031 89
+ 17 15476
+ 730 2693
= 17033 17034
imp 17035 89
all 17036
imp 17037 89
imp 17038 89
all 17039
imp 17040 89
imp 17032 17041
+ 17 10349
= 17043 15498
imp 17044 89
all 17045
imp 17046 89
imp 17047 89
all 17048
imp 17049 89
imp 17009 17050
all 17051
spec 494 142 1904
spec 17052 127 17053
spec 17042 17 17054
mp 17024 17055 1904
mp 15473 17016 17056
mp 16982 16983 17057
mp 16936 16974 17058
mp 373 16888 1904
mp 16759 17059 17060
mp 16928 16929 17061
mp 377 16920 17062
mp 512 17063 1904
intro 17064
intro 17065
gen 17066
mp 523 16899 17067
intro 17068
mp 526 16898 17069
intro 17070
intro 17071
intro 17072
gen 17073
gen 17074
gen 17075
gen 17076
mp 535 16740 17077
intro 17078
+ 0 474
= 473 17080
imp 17081 89
all 17082
imp 17083 89
imp 17084 89
all 17085
imp 17086 89
+ 17 15627
= 17088 423
imp 17089 89
all 17090
imp 17091 89
spec 17085 0 1904
+ 5 14297
= 17094 16742
spec 17090 1 1904
= 17088 1
+ 0 163
= 1 17098
= 17098 1
+ 0 2283
spec 3 2283 1904
= 17098 2
refl 16742
law 17104
subst 17103 70 2283 9233 17105
subst 17100 17101 2283 17102 17106
subst 17099 16742 2283 17107 17105
subst 14290 2283 16742 17108 9233
subst 615 70 16742 17109 14306
= 17088 25
refl 17094
law 17112
subst 17111 14297 0 14299 17113
subst 17097 9724 5 9730 17114
subst 17097 5 16742 17110 17115
mp 17095 17096 17116
intro 17117
mp 17092 17093 17118
intro 17119
mp 17087 1904 17120
intro 17121
gen 17122
mp 433 1904 17123
intro 17124
dne 17125
intro 17126
gen 17127
gen 17128
mp 508 17079 17129
intro 17130
+ 127 2337
= 15465 17132
imp 17133 89
all 17134
imp 17135 89
imp 17136 89
all 17137
imp 17138 89
+ 142 2693
= 15477 17140
imp 17141 89
all 17142
imp 17143 89
imp 17144 89
all 17145
imp 17146 89
+ 730 10349
+ 438 10371
= 17148 17149
imp 17150 89
all 17151
imp 17152 89
imp 17153 89
all 17154
imp 17155 89
* 1450 541
+ 438 17157
= 17158 17140
imp 17159 89
all 17160
imp 17161 89
spec 17154 69 1904
* 730 69
+ 142 17164
* 730 70
+ 127 17166
= 17165 17167
spec 17160 70 1904
= 17158 1
* 2010 5
+ 142 17171
* 1450 127
* 17173 17
+ 438 17174
= 17175 1
+ 438 2010
= 17177 1
= 15465 1
+ 127 14811
* 17173 5
+ 142 17181
= 17182 1
* 1 3358
+ 17184 127
* 1450 163
+ 142 17186
= 1 17187
= 17187 1
+ 127 17184
spec 7534 17184 7535
= 17187 143
= 17186 1
* 730 2283
* 1450 1866
= 17195 1
* 1 2010
* 5 17173
= 17198 59
spec 10339 17 10340
refl 17197
law 17201
subst 17199 2010 3358 17200 17202
* 3288 17
* 1614 1
* 5 2693
= 17205 17206
spec 85 730 7636
spec 17207 17 17208
* 2337 17
* 15476 127
= 17211 1788
spec 10339 1 10340
refl 17210
law 17214
subst 17212 2337 3288 17213 17215
= 1 17211
* 15476 1
* 1450 59
= 17218 17219
spec 10353 1 10354
spec 17220 17 17221
subst 17217 17210 17194 17222 17215
subst 17196 17210 17204 17216 17223
subst 17196 17204 17197 17209 17224
subst 17196 17197 17184 17203 17225
= 17186 2693
refl 17166
law 17228
subst 17227 70 2283 9233 17229
subst 17193 17194 17184 17226 17230
refl 17167
law 17232
subst 17192 17166 17184 17231 17233
subst 17189 17190 17185 17191 17234
subst 17188 17167 17185 17235 17233
= 17182 143
= 17181 1
* 3358 1
* 3086 5
= 17240 1
* 17 3288
* 127 1614
= 17243 1
* 2283 730
spec 9225 730 9226
* 70 730
* 163 1450
= 17248 3342
refl 17247
law 17250
subst 17249 70 2283 9233 17251
= 1 17248
spec 9208 730 9238
subst 17253 17247 17242 17254 17251
subst 17244 17247 17245 17252 17255
subst 17244 17245 17184 17246 17256
* 17 2337
* 127 15476
= 17259 321
refl 17258
law 17261
subst 17260 2337 3288 17213 17262
* 3086 1
* 127 2693
= 17264 17265
spec 8020 730 8021
spec 17266 1 17267
subst 17241 17258 17242 17263 17268
subst 17241 17242 17184 17257 17269
= 17181 64
refl 14811
law 17272
subst 17271 2010 3358 17200 17273
subst 17238 17239 17184 17270 17274
refl 17180
law 17276
subst 17237 14811 17184 17275 17277
subst 17183 17190 17185 17191 17278
subst 17183 17185 17167 17236 17279
+ 142 64
= 15465 17281
= 1 17173
refl 2010
law 17284
subst 17283 2010 438 1904 17285
refl 442
law 17287
subst 17282 438 2010 17286 17288
subst 17179 17180 17167 17280 17289
subst 17178 442 17167 17290 1904
+ 438 2283
= 17175 17292
refl 17172
law 17294
subst 17293 2010 438 1904 17295
subst 17176 440 17167 17291 17296
* 5 3358
+ 17298 142
= 1 17175
+ 142 17298
spec 7311 17298 7312
= 17175 5296
= 17174 1
* 3358 5
* 3086 17
= 17306 1
* 17 1202
* 127 7046
= 17309 1
* 7786 730
spec 9247 730 9248
* 69 730
* 541 1450
= 17314 3342
refl 17313
law 17316
subst 17315 69 7786 9381 17317
= 1 17314
spec 9522 730 9523
subst 17319 17313 17308 17320 17317
subst 17310 17313 17311 17318 17321
subst 17310 17311 17298 17312 17322
* 17 7614
* 1450 17
* 127 17325
= 17326 321
spec 10339 5 10340
refl 17324
law 17329
subst 17327 7614 1202 17328 17330
spec 17266 5 17267
subst 17307 17324 17308 17331 17332
subst 17307 17308 17298 17323 17333
= 17174 2283
refl 17171
law 17336
subst 17335 2010 3358 17200 17337
subst 17304 17305 17298 17334 17338
subst 17303 17171 17298 17339 17295
subst 17176 17301 17299 17302 17340
subst 17300 17172 17299 17341 17295
= 17158 5296
= 17157 1
* 730 7786
* 1450 754
= 17346 1
* 5 2010
* 17 17173
= 17349 70
refl 17348
law 17351
subst 17350 2010 3358 17200 17352
* 1202 17
* 7046 1
* 17 2693
= 17355 17356
spec 9209 730 9210
spec 17357 17 17358
* 7614 17
* 17325 127
= 17361 1788
refl 17360
law 17363
subst 17362 7614 1202 17328 17364
= 1 17361
* 17325 1
* 1450 70
= 17367 17368
spec 10353 5 10354
spec 17369 17 17370
subst 17366 17360 17345 17371 17364
subst 17347 17360 17354 17365 17372
subst 17347 17354 17348 17359 17373
subst 17347 17348 17298 17353 17374
= 17157 2693
refl 17164
law 17377
subst 17376 69 7786 9381 17378
subst 17344 17345 17298 17375 17379
refl 17165
law 17381
subst 17343 17164 17298 17380 17382
subst 17170 17301 17299 17302 17383
subst 17170 17299 17172 17342 17384
subst 17170 17172 17167 17297 17385
mp 17168 17169 17386
intro 17387
mp 17162 17163 17388
intro 17389
mp 17156 1904 17390
intro 17391
gen 17392
mp 445 1904 17393
intro 17394
dne 17395
mp 17147 1904 17396
intro 17397
gen 17398
mp 448 1904 17399
intro 17400
dne 17401
mp 17139 1904 17402
intro 17403
gen 17404
mp 498 1904 17405
intro 17406
dne 17407
intro 17408
intro 17409
gen 17410
gen 17411
gen 17412
gen 17413
mp 505 17131 17414
intro 17415
spec 15471 1 1904
= 475 473
spec 15459 5 1904
+ 142 13168
= 1 17420
refl 473
law 17422
subst 17421 473 475 1904 17423
mp 17418 17419 17424
intro 17425
mp 15461 17417 17426
intro 17427
mp 15473 1904 17428
intro 17429
gen 17430
mp 478 1904 17431
intro 17432
dne 17433
mp 15464 1904 17434
intro 17435
gen 17436
mp 481 1904 17437
intro 17438
dne 17439
intro 17440
gen 17441
gen 17442
gen 17443
mp 495 17416 17444
intro 17445
= 16840 17132
imp 17447 89
all 17448
imp 17449 89
imp 17450 89
all 17451
imp 17452 89
= 17025 17140
imp 17454 89
all 17455
imp 17456 89
imp 17457 89
all 17458
imp 17459 89
+ 1450 10349
= 17461 17149
imp 17462 89
all 17463
imp 17464 89
imp 17465 89
all 17466
imp 17467 89
* 1579 5
+ 1546 17469
* 1579 1
+ 730 17471
= 17470 17472
imp 17473 89
all 17474
imp 17475 89
imp 17476 89
all 17477
imp 17478 89
* 1546 148
+ 1450 17480
= 17481 17149
imp 17482 89
all 17483
imp 17484 89
spec 17477 150 1904
* 1450 150
+ 730 17487
* 1450 25
+ 142 17489
= 17488 17490
spec 17483 25 1904
= 17481 1
+ 730 17173
+ 17494 15476
* 1546 142
+ 1450 17496
* 1546 17
+ 17497 17498
= 17499 1
+ 438 17325
+ 17501 15476
+ 730 15944
+ 17503 17498
= 17504 1
+ 15477 17325
+ 730 17498
+ 17507 15944
= 17508 1
+ 17140 17325
+ 438 10349
+ 17511 15944
= 17512 1
+ 7046 142
+ 3342 17514
* 1546 150
+ 438 17516
= 1 17517
= 17517 1
+ 3342 7046
+ 142 17520
+ 1742 3131
+ 438 17522
= 17523 1
+ 142 7046
+ 3342 17525
+ 438 3131
+ 1742 17527
+ 1742 1
= 17528 17529
spec 7311 7046 7312
refl 17526
law 17532
subst 17530 17525 17514 17531 17533
+ 438 17529
+ 1742 5296
= 17535 17536
+ 730 8
+ 5 5304
= 17538 17539
all 17540
spec 34 142 1904
spec 17541 3342 17542
spec 17537 7046 17543
subst 17524 17526 17515 17534 17544
= 17517 5296
= 17516 1
* 1450 42
+ 5 127
* 1546 17549
= 17550 1
+ 2693 17325
+ 10349 15944
= 17553 1
+ 3342 17325
+ 1742 15944
= 17556 17529
= 10371 4443
spec 66 1450 1904
spec 17558 17 17559
refl 17555
law 17561
subst 17557 17325 7046 17560 17562
+ 1 15944
= 17553 17564
spec 17558 1 17559
refl 17552
law 17567
subst 17565 2693 3342 17566 17568
subst 17554 17555 17520 17563 17569
* 1546 8
+ 10349 10371
= 17571 17572
* 1579 8
+ 17469 17471
= 17574 17575
all 17576
spec 74 1450 1904
spec 17577 1 17578
spec 17573 17 17579
subst 17551 17552 17520 17570 17580
= 17516 10371
spec 5575 1 5576
refl 17489
law 17584
subst 17582 25 42 17583 17585
subst 17547 17548 17520 17581 17586
refl 17490
law 17588
subst 17546 17489 17520 17587 17589
subst 17519 17521 17515 17545 17590
subst 17518 17490 17515 17591 17589
+ 3342 142
+ 17593 7046
+ 1742 438
+ 17595 3131
= 17596 1
+ 17595 1
= 17598 17536
* 17 1579
+ 17600 5
+ 17601 1
+ 17600 8
= 17602 17603
all 17604
spec 23 3342 1904
spec 17605 142 17606
spec 17599 7046 17607
subst 17597 17526 17515 17534 17608
+ 17593 17325
+ 17595 15944
= 17611 17598
refl 17610
law 17613
subst 17612 17325 7046 17560 17614
= 17512 17564
= 17511 1
+ 142 3342
spec 7311 3342 7312
= 17511 5296
refl 17140
law 17621
subst 17620 2693 3342 17566 17622
subst 17617 17618 17593 17619 17623
refl 17510
law 17625
subst 17616 17140 17593 17624 17626
subst 17513 17610 17594 17615 17627
subst 17513 17594 17515 17609 17628
subst 17513 17515 17490 17592 17629
= 17508 17564
refl 17506
law 17632
subst 17631 15477 17140 1904 17633
subst 17509 17510 17490 17630 17634
+ 7046 438
+ 1614 17636
= 1 17508
+ 1614 438
+ 17639 7046
* 17 1546
+ 17641 730
+ 17642 3131
= 17643 1
+ 438 7046
+ 1614 17645
+ 730 3131
+ 17641 17647
+ 17641 1
= 17648 17649
spec 7241 7046 7242
refl 17646
law 17652
subst 17650 17645 17636 17651 17653
+ 17642 1
+ 17641 5304
= 17655 17656
* 127 1579
+ 17658 5
+ 17659 1
+ 17658 8
= 17660 17661
all 17662
spec 23 1614 1904
spec 17663 438 17664
spec 17657 7046 17665
subst 17644 17646 17637 17654 17666
+ 17639 17325
+ 17642 15944
= 17669 17655
refl 17668
law 17671
subst 17670 17325 7046 17560 17672
= 17507 1
+ 438 1614
spec 7241 1614 7242
= 17507 5304
spec 17558 5 17559
refl 15477
law 17679
subst 17677 15476 1614 17678 17680
subst 17674 17675 17639 17676 17681
subst 17631 15477 17639 17682 17633
subst 17509 17668 17640 17673 17683
subst 17509 17640 17637 17667 17684
subst 17638 17506 17637 17685 17633
+ 17636 1614
+ 3131 730
+ 17688 17641
= 17689 1
+ 7046 17639
+ 3131 17649
+ 3131 1
+ 17641 17693
= 17692 17694
* 142 1579
+ 17696 8
+ 17696 1
+ 5 17698
= 17697 17699
all 17700
spec 34 7046 1904
spec 17701 1614 17702
spec 17695 438 17703
+ 7046 17675
+ 730 17641
+ 3131 17706
= 17707 17693
refl 17705
law 17709
subst 17708 17675 17639 17676 17710
+ 17688 1
+ 3131 5304
= 17712 17713
+ 17696 5
+ 17715 1
= 17716 17697
all 17717
spec 23 7046 1904
spec 17718 438 17719
spec 17714 1614 17720
subst 17690 17705 17691 17711 17721
subst 17690 17691 17637 17704 17722
+ 17636 15476
+ 17688 17498
= 17725 17712
refl 17724
law 17727
subst 17726 15476 1614 17678 17728
+ 1 17498
= 17504 17730
= 17503 1
= 17503 5304
refl 17501
law 17734
subst 17733 17325 7046 17560 17735
subst 17732 17645 17636 17651 17736
refl 17502
law 17738
subst 17731 17501 17636 17737 17739
subst 17505 17724 17687 17729 17740
subst 17505 17687 17637 17723 17741
subst 17505 17637 17506 17686 17742
subst 17505 17506 17490 17635 17743
= 17499 17730
refl 17495
law 17746
subst 17745 17494 17501 1904 17747
subst 17500 17502 17490 17744 17748
+ 3086 730
+ 1614 17750
= 1 17499
+ 17750 1614
* 142 1546
+ 17754 1450
+ 17755 17641
= 17756 1
+ 1614 730
+ 3086 17758
+ 17754 17649
+ 17754 1
+ 17641 17761
= 17760 17762
* 438 1579
+ 17764 8
+ 17764 1
+ 5 17766
= 17765 17767
all 17768
spec 34 3086 1904
spec 17769 1614 17770
spec 17763 730 17771
+ 730 1614
+ 3086 17773
+ 1450 17641
+ 17754 17775
= 17776 17761
+ 1 1450
= 3699 17778
spec 15 730 1904
spec 17779 1614 17780
refl 17774
law 17782
subst 17777 17773 17758 17781 17783
+ 17755 1
+ 17754 3699
= 17785 17786
+ 17764 5
+ 17788 1
= 17789 17765
all 17790
spec 23 3086 1904
spec 17791 730 17792
spec 17787 1614 17793
subst 17757 17774 17759 17784 17794
subst 17757 17759 17751 17772 17795
+ 17750 15476
+ 17755 17498
= 17798 17785
refl 17797
law 17800
subst 17799 15476 1614 17678 17801
= 17497 1
+ 730 3086
spec 17779 3086 17780
= 17497 3699
spec 17558 127 17559
refl 17494
law 17808
subst 17806 17173 3086 17807 17809
subst 17803 17804 17750 17805 17810
subst 17745 17494 17750 17811 17747
subst 17500 17797 17753 17802 17812
subst 17500 17753 17751 17796 17813
subst 17752 17495 17751 17814 17747
+ 1614 3086
+ 730 17816
+ 17641 17754
+ 1450 17818
= 17819 1
+ 1614 17804
+ 1450 17754
+ 17641 17822
= 17823 17649
refl 17821
law 17825
subst 17824 17804 17750 17805 17826
+ 1450 17649
+ 17641 3699
= 17828 17829
+ 1546 8
+ 5 3708
= 17831 17832
all 17833
spec 34 730 1904
spec 17834 1614 17835
spec 17830 3086 17836
subst 17820 17821 17751 17827 17837
= 17481 3699
= 17480 1
* 1450 17549
+ 17 142
* 1546 17842
= 17843 1
+ 15476 17173
+ 17498 17496
= 17846 1
+ 1614 17173
+ 17641 17496
= 17849 17649
refl 17848
law 17851
subst 17850 17173 3086 17807 17852
+ 1 17496
= 17846 17854
refl 17845
law 17856
subst 17855 15476 1614 17678 17857
subst 17847 17848 17816 17853 17858
* 1546 25
+ 17498 10371
= 17860 17861
spec 17577 5 17578
spec 17862 127 17863
subst 17844 17845 17816 17859 17864
= 17480 10371
spec 7534 5 7535
refl 17487
law 17868
subst 17866 150 17549 17867 17869
subst 17840 17841 17816 17865 17870
refl 17488
law 17872
subst 17839 17487 17816 17871 17873
subst 17493 17817 17751 17838 17874
subst 17493 17751 17495 17815 17875
subst 17493 17495 17490 17749 17876
mp 17491 17492 17877
intro 17878
mp 17485 17486 17879
intro 17880
mp 17479 1904 17881
intro 17882
gen 17883
mp 17143 1904 17884
intro 17885
dne 17886
mp 17468 1904 17887
intro 17888
gen 17889
mp 17146 1904 17890
intro 17891
dne 17892
mp 17460 1904 17893
intro 17894
gen 17895
mp 445 1904 17896
intro 17897
dne 17898
mp 17453 1904 17899
intro 17900
gen 17901
mp 448 1904 17902
intro 17903
dne 17904
intro 17905
intro 17906
gen 17907
gen 17908
gen 17909
gen 17910
mp 471 17446 17911
intro 17912
+ 127 161
= 474 17914
imp 17915 89
all 17916
imp 17917 89
= 474 161
imp 17919 89
all 17920
imp 17921 89
= 441 5376
imp 17923 89
all 17924
imp 17925 89
imp 17926 1966
imp 2101 17927
= 2337 18
imp 17929 89
all 17930
imp 17931 89
imp 17932 2665
imp 2670 17933
all 17934
spec 420 127 1904
spec 17935 17 17936
spec 17928 163 17937
= 163 163
spec 17920 5 1904
refl 163
law 17941
mp 17939 17940 17942
intro 17943
mp 17922 17938 17944
= 321 422
spec 17916 1 1904
= 472 1
= 1 17914
refl 422
law 17950
subst 17949 422 423 1904 17951
+ 0 472
= 1 17953
= 17953 1
+ 0 1788
spec 3 1788 1904
= 17953 2
refl 423
law 17959
subst 17958 321 1788 8671 17960
subst 17955 17956 1788 17957 17961
subst 17954 423 1788 17962 17960
subst 17948 1788 423 17963 8671
subst 17948 423 422 17952 17964
mp 17946 17947 17965
intro 17966
mp 17918 17945 17967
mp 499 1904 17968
intro 17969
gen 17970
mp 426 1904 17971
intro 17972
dne 17973
mp 403 1904 17974
intro 17975
gen 17976
mp 429 1904 17977
intro 17978
dne 17979
intro 17980
gen 17981
gen 17982
mp 437 17913 17983
intro 17984
= 321 7088
imp 17986 89
all 17987
imp 17988 89
= 474 18
imp 17990 89
all 17991
imp 17992 89
imp 17993 1877
imp 1961 17994
= 441 18
imp 17996 89
all 17997
imp 17998 89
imp 17999 2101
imp 2298 18000
all 18001
spec 415 17 1904
spec 18002 1 18003
spec 17995 5 18004
mp 411 18005 1904
subst 1877 8 13 7346 1904
mp 17989 18006 18007
intro 18008
intro 18009
gen 18010
gen 18011
gen 18012
mp 421 17985 18013
intro 18014
+ 127 17
= 474 18016
imp 18017 89
all 18018
+ 142 127
+ 18020 1
= 18021 142
imp 18022 89
all 18023
imp 18024 89
spec 102 142 1904
subst 2670 0 17 13058 18026
intro 18027
= 128 0
imp 18029 89
all 18030
imp 18031 89
spec 249 17 1904
+ 127 142
+ 18034 1
+ 0 142
= 18035 18036
imp 18037 89
all 18038
imp 18039 89
+ 0 5
= 7853 18041
imp 18042 89
all 18043
imp 18044 89
= 143 0
imp 18046 89
all 18047
imp 18048 89
imp 18045 18049
+ 1415 1
= 18051 18
imp 18052 89
all 18053
imp 18054 89
imp 18055 5564
all 18056
spec 181 17 1904
spec 18057 0 18058
spec 18050 127 18059
= 18021 18036
imp 18061 89
all 18062
imp 18063 89
= 18035 18020
imp 18065 89
all 18066
imp 18067 89
+ 142 438
+ 18069 1
+ 438 142
= 18070 18071
imp 18072 89
all 18073
imp 18074 89
+ 18071 1
= 18076 5
imp 18077 89
all 18078
imp 18079 89
= 18070 5
imp 18081 89
all 18082
imp 18083 89
imp 18080 18084
imp 18075 18085
+ 0 127
+ 438 730
+ 18088 1
= 18089 17
imp 18090 89
all 18091
imp 18092 89
= 18089 5
imp 18094 89
all 18095
imp 18096 89
imp 123 18097
imp 18093 18098
all 18099
+ 17 127
spec 140 18101 1904
spec 18100 18016 18102
spec 18086 18087 18103
= 18101 18016
= 18034 1
imp 18106 18084
spec 125 18101 1904
spec 18107 18016 18108
= 1 18020
spec 7534 17 7535
refl 18016
law 18112
subst 18110 18016 18101 18111 18113
mp 18105 18109 18114
mp 18068 18104 18115
= 143 18036
imp 18117 89
all 18118
imp 18119 89
= 18076 438
imp 18121 89
all 18122
imp 18123 89
imp 5300 18080
imp 18124 18125
+ 730 438
+ 18127 1
= 18128 17
imp 18129 89
all 18130
imp 18131 89
= 18128 5
imp 18133 89
all 18134
imp 18135 89
imp 123 18136
imp 18132 18137
all 18138
spec 140 18016 1904
spec 18139 127 18140
spec 18126 18087 18141
mp 18025 18142 1904
= 127 18087
spec 6627 18087 6628
= 1 18036
spec 3 127 1904
refl 18087
law 18148
subst 18146 18087 127 18147 18149
mp 18144 18145 18150
mp 18120 18143 18151
mp 18064 18116 18152
mp 18040 18060 18153
mp 18032 18033 18154
mp 314 18028 18155
intro 18156
= 15887 142
imp 18158 89
all 18159
imp 18160 89
= 18021 439
imp 18162 89
all 18163
imp 18164 89
= 18076 2010
imp 18166 89
all 18167
imp 18168 89
= 13266 5
imp 18170 89
all 18171
imp 18172 89
imp 18173 18080
imp 18169 18174
spec 18139 474 18140
spec 18175 127 18176
= 18016 474
= 18020 1
imp 18179 18080
spec 125 18016 1904
spec 18180 474 18181
= 1 439
refl 474
law 18184
subst 18183 474 18016 1904 18185
mp 18178 18182 18186
mp 18165 18177 18187
= 13169 142
imp 18189 89
all 18190
imp 18191 89
= 15887 13168
imp 18193 89
all 18194
imp 18195 89
* 730 127
= 13266 18197
imp 18198 89
all 18199
imp 18200 89
+ 18197 1
= 18202 5
imp 18203 89
all 18204
imp 18205 89
imp 18206 18173
imp 18201 18207
+ 17173 1
= 18209 17
imp 18210 89
all 18211
imp 18212 89
= 18209 5
imp 18214 89
all 18215
imp 18216 89
imp 123 18217
imp 18213 18218
all 18219
spec 140 474 1904
spec 18220 472 18221
spec 18208 127 18222
= 5304 730
imp 18224 89
all 18225
imp 18226 89
= 13266 7614
imp 18228 89
all 18229
imp 18230 89
imp 123 18231
imp 18227 18232
= 3699 1450
imp 18234 89
all 18235
imp 18236 89
+ 17325 1
= 18238 15476
imp 18239 89
all 18240
imp 18241 89
imp 123 18242
imp 18237 18243
all 18244
= 3708 127
imp 18246 89
all 18247
imp 18248 89
+ 17498 1
= 18250 163
imp 18251 89
all 18252
imp 18253 89
imp 123 18254
imp 18249 18255
all 18256
all 18257
spec 172 142 1904
spec 18258 142 18259
spec 18245 1 18260
spec 18233 5 18261
spec 107 142 1904
mp 13254 18262 18263
mp 219 18264 16607
mp 18196 18223 18265
= 472 127
= 13168 1
imp 18268 18206
spec 125 472 1904
spec 18269 127 18270
mp 18267 18271 1904
mp 18192 18266 18272
mp 18161 18188 18273
mp 18025 18157 18274
mp 1971 1904 18275
intro 18276
= 2337 142
imp 18278 89
all 18279
imp 18280 89
spec 18279 1 1904
= 15457 18020
= 7626 7082
= 7614 142
imp 18284 18285
+ 1 17325
= 18287 13
= 17325 5
imp 18288 18289
all 18290
spec 46 441 1904
spec 18291 127 18292
spec 18286 142 18293
= 16840 1
+ 13168 441
+ 18197 7614
= 18297 1
* 438 25
* 730 150
= 18300 1
= 18300 2337
refl 18299
law 18303
subst 18302 25 5 1904 18304
subst 18301 439 18020 1904 18305
= 1 18300
* 730 128
+ 18197 2337
= 18308 18309
* 1450 8
+ 15476 2693
= 18311 18312
all 18313
spec 74 438 1904
spec 18314 17 18315
spec 18310 1 18316
subst 18307 18299 18296 18317 18304
subst 18298 18299 18020 18306 18318
= 16840 7626
= 1 18197
refl 13168
law 18322
subst 18321 13168 142 1904 18323
refl 15457
law 18325
subst 18320 142 13168 18324 18326
subst 18295 18296 18020 18319 18327
mp 18283 18294 18328
mp 1968 18282 18329
intro 18330
mp 18281 1904 18331
intro 18332
gen 18333
mp 122 1904 18334
intro 18335
dne 18336
mp 1971 1904 18337
intro 18338
mp 215 18277 18339
intro 18340
dne 18341
mp 1971 1904 18342
intro 18343
gen 18344
mp 18019 1904 18345
intro 18346
dne 18347
mp 1961 1904 18348
intro 18349
gen 18350
mp 402 1904 18351
intro 18352
dne 18353
intro 18354
intro 18355
gen 18356
gen 18357
gen 18358
mp 416 18015 18359
intro 18360
mp 383 1904 1904
intro 18362
intro 18363
mp 385 1904 18364
intro 18365
dne 18366
mp 382 18367 2537
intro 18368
dne 18369
mp 254 1904 18370
mp 385 1904 16891
intro 18372
dne 18373
mp 373 1904 18374
imp 377 373
imp 512 18376
all 18377
imp 18378 89
imp 2153 18379
imp 18380 89
imp 18381 89
imp 1976 18382
mp 18381 1904 1904
intro 18384
intro 18385
mp 18383 1904 18386
intro 18387
dne 18388
mp 18378 1904 1904
intro 18390
intro 18391
mp 18380 18389 18392
intro 18393
dne 18394
spec 18377 1 18395
mp 377 18396 1904
mp 373 18397 1904
intro 18398
intro 18399
gen 18400
mp 389 18375 18401
intro 18402
mp 392 18371 18403
intro 18404
intro 18405
gen 18406
gen 18407
gen 18408
mp 399 18361 18409
intro 18410
+ 9721 1
= 18412 9719
imp 18413 89
all 18414
imp 18415 89
= 7853 18
imp 18417 89
all 18418
imp 18419 89
imp 18420 6587
all 18421
spec 181 5 1904
spec 18422 1 18423
spec 179 51 18424
= 184 9719
imp 18426 89
all 18427
imp 18428 89
= 18412 183
imp 18430 89
all 18431
imp 18432 89
+ 8136 1
= 18434 277
imp 18435 89
all 18436
imp 18437 89
= 18434 5
imp 18439 89
all 18440
imp 18441 89
imp 3716 18442
imp 18438 18443
+ 7309 1
= 18445 17
imp 18446 89
all 18447
imp 18448 89
= 18445 5
imp 18450 89
all 18451
imp 18452 89
imp 123 18453
imp 18449 18454
all 18455
spec 140 9719 1904
spec 18456 6 18457
spec 18444 9751 18458
= 9719 6
imp 9723 18442
spec 125 9719 1904
spec 18461 6 18462
refl 6
law 18464
subst 11519 6 7297 9740 18465
subst 9723 7297 6 18466 9720
mp 18460 18463 18467
mp 18433 18459 18468
= 7 9719
imp 18470 89
all 18471
imp 18472 89
spec 12995 9751 12996
mp 188 18474 1904
= 208 9751
spec 13536 9751 13537
subst 9754 9751 265 9753 9768
subst 9750 265 9751 18478 9770
mp 18476 18477 18479
mp 18473 18475 18480
mp 18429 18469 18481
mp 18416 18425 18482
intro 18483
gen 18484
gen 18485
mp 369 18411 18486
intro 18487
imp 333 89
all 18489
imp 18490 89
imp 15675 89
all 18492
imp 18493 89
spec 18492 1 1904
imp 546 15675
imp 613 15701
all 18497
imp 15793 15727
all 18499
all 18500
spec 337 127 1904
spec 18501 17 18502
spec 18498 5 18503
spec 18496 1 18504
mp 304 18505 1904
mp 333 18495 18506
intro 18507
mp 18494 1904 18508
intro 18509
gen 18510
mp 306 1904 18511
intro 18512
dne 18513
mp 18491 1904 18514
intro 18515
gen 18516
mp 309 16633 18517
intro 18518
dne 18519
mp 364 1904 18520
intro 18521
= 5 5
imp 206 18523
+ 59 17
= 18525 17
imp 18526 89
all 18527
imp 18528 89
imp 18529 89
imp 201 18530
imp 18531 89
imp 269 18532
imp 18533 89
imp 18524 18534
imp 18535 89
spec 362 5 1904
intro 2172
mp 18524 1904 18538
mp 18533 18539 16697
intro 18540
mp 18536 18537 18541
intro 18542
mp 364 1904 18543
intro 18544
mp 207 18522 18545
intro 18546
dne 18547
gen 18548
gen 18549
mp 366 18488 18550
intro 18551
mp 316 1904 16726
mp 299 1904 16720
spec 324 5 1904
mp 303 1904 15808
intro 18556
dne 18557
mp 301 18555 18558
intro 18559
mp 326 18554 18560
intro 18561
intro 18562
mp 330 18553 18563
intro 18564
intro 18565
gen 18566
gen 18567
gen 18568
gen 18569
mp 338 18552 18570
intro 18571
imp 15588 89
all 18573
imp 18574 89
imp 15601 89
all 18576
imp 18577 89
+ 10506 5
= 18579 142
imp 18580 89
all 18581
imp 18582 89
imp 18583 89
imp 12417 18584
imp 18585 89
imp 18586 89
all 18587
spec 294 1 1904
spec 293 17 18589
+ 1913 1
= 18591 438
imp 18592 89
imp 8787 18593
imp 18594 89
imp 18595 89
all 18596
imp 18597 89
imp 18598 89
all 18599
imp 18600 89
+ 579 1
= 18602 730
imp 18603 89
imp 8874 18604
imp 18605 89
imp 18606 89
all 18607
imp 18608 89
imp 18609 89
all 18610
imp 18611 89
spec 18610 1 1904
imp 1098 18581
imp 18614 89
spec 18596 5 1904
mp 18580 12308 1904
intro 18617
mp 18615 18616 18618
intro 18619
mp 18598 18613 18620
intro 18621
mp 18612 1904 18622
intro 18623
gen 18624
mp 18582 1904 18625
intro 18626
dne 18627
intro 18628
mp 18583 1904 1904
intro 18630
intro 18631
mp 18585 1904 18632
intro 18633
dne 18634
mp 18583 18629 18635
intro 18636
mp 12417 1904 1904
intro 18638
intro 18639
mp 18585 1904 18640
intro 18641
dne 18642
mp 12417 18637 18643
intro 18644
mp 18586 18645 1904
mp 18601 1904 18646
intro 18647
gen 18648
mp 18588 18590 18649
intro 18650
dne 18651
subst 18578 208 5 10523 18652
mp 18575 1904 18653
intro 18654
gen 18655
mp 211 10505 18656
intro 18657
dne 18658
intro 18659
gen 18660
gen 18661
mp 313 18572 18662
intro 18663
= 283 183
imp 18665 89
all 18666
imp 18667 89
imp 18668 89
imp 281 18669
imp 18670 89
imp 18671 89
all 18672
imp 18673 89
imp 293 18674
all 18675
= 18579 0
imp 18677 89
all 18678
imp 18679 89
imp 18680 89
imp 12417 18681
imp 18682 89
imp 18683 89
all 18684
imp 18685 89
ind 293
+ 58 0
= 18688 0
imp 18689 89
all 18690
imp 18691 89
imp 18692 89
imp 275 18693
imp 18694 89
spec 18684 0 1904
* 208 0
+ 18697 0
= 18698 0
spec 18690 0 1904
* 6 0
+ 18701 0
= 18702 1
mul0 208
law 18704
add0 18697
law 18706
subst 18703 18697 0 18705 18707
mp 18699 18700 18708
intro 18709
mp 18692 11441 18710
intro 18711
mp 18695 18696 18712
intro 18713
mp 18686 18687 18714
+ 582 5
= 18716 277
imp 18717 89
all 18718
imp 18719 89
imp 18720 89
imp 8787 18721
imp 18722 89
imp 18723 89
all 18724
imp 18725 89
mp 287 1904 1904
intro 18727
intro 18728
mp 289 1904 18729
intro 18730
dne 18731
+ 9898 5
= 18733 572
imp 18734 89
all 18735
imp 18736 89
imp 18737 89
imp 8874 18738
imp 18739 89
imp 18740 89
all 18741
imp 18742 89
= 6 277
imp 18744 89
= 4402 572
imp 18746 89
all 18747
imp 18748 89
+ 582 183
= 18750 277
imp 18751 89
all 18752
imp 18753 89
imp 18754 89
imp 18749 18755
imp 18756 89
spec 18741 6 1904
imp 9718 89
imp 18759 14009
imp 3716 18760
spec 225 6 1904
spec 18761 277 18762
mp 5762 18763 1904
mp 18745 18764 1904
mp 18749 1904 18765
+ 282 6
= 18767 183
spec 18752 1 1904
+ 579 183
= 18770 1
s 283
s 12120
= 18773 208
refl 18772
law 18775
subst 18774 283 17 1904 18776
addS 282 5
law 18778
subst 18771 18772 183 18777 18779
mp 18768 18769 18780
intro 18781
mp 18754 18766 18782
intro 18783
mp 18757 18758 18784
intro 18785
mp 18743 1904 18786
intro 18787
+ 582 0
= 18789 277
imp 18790 89
all 18791
imp 18792 89
imp 18793 89
imp 6648 18794
imp 18795 89
spec 18741 0 1904
spec 275 127 1904
mp 6648 1904 18798
* 277 208
+ 18800 0
= 18801 183
spec 18791 208 1904
+ 16514 0
= 18804 1
+ 282 277
= 16361 1
+ 64 1
+ 64 183
= 18808 18809
= 1 572
subst 11519 6 277 1904 18465
refl 277
law 18813
subst 18811 277 6 18812 18814
+ 58 6
refl 18816
law 18817
subst 18810 6 277 18815 18818
subst 18807 18767 183 18780 18819
mulS 277 1
law 18821
add0 18800
law 18823
subst 18805 18800 18806 18822 18824
subst 18805 18806 183 18820 18825
mp 18802 18803 18826
intro 18827
mp 18793 18799 18828
intro 18829
mp 18796 18797 18830
intro 18831
mp 18743 1904 18832
intro 18833
mp 18745 18788 18834
intro 18835
dne 18836
mp 18743 1904 18837
intro 18838
gen 18839
mp 286 18732 18840
intro 18841
dne 18842
intro 18843
mp 289 1904 12292
intro 18845
dne 18846
mp 281 18844 18847
mp 18726 1904 18848
intro 18849
gen 18850
mp 292 1904 18851
intro 18852
dne 18853
intro 18854
gen 18855
mp 18676 18715 18856
gen 18857
mp 295 18664 18858
intro 18859
gen 16716
mp 276 18860 18861
intro 18862
spec 213 1 1904
mp 207 18864 16695
intro 18865
gen 18866
mp 271 18863 18867
intro 18868
mp 102 1904 14920
mp 92 1904 12539
intro 1904
intro 18872
gen 18873
mp 257 18871 18874
intro 18875
mp 260 18870 18876
intro 18877
gen 18878
mp 264 18869 18879
intro 18880
spec 229 1 1904
spec 228 0 18882
mp 248 18883 1904
mp 112 18884 8769
intro 18885
gen 18886
mp 250 18881 18887
intro 18888
= 236 235
= 235 14947
imp 18891 15295
imp 9689 18892
= 14947 236
imp 18894 614
imp 6587 18895
all 18896
spec 241 5 1904
spec 18897 17 18898
spec 18893 1 18899
mp 692 18900 13186
* 127 6
= 1 18902
refl 235
law 18904
subst 18903 235 236 1904 18905
mp 18890 18901 18906
subst 340 5 17 18907 2172
mp 37 1904 18908
intro 18909
= 14947 235
imp 18911 3356
imp 147 18912
* 142 208
= 18914 236
imp 18915 15892
imp 5564 18916
all 18917
spec 241 17 1904
spec 18918 5 18919
spec 18913 1 18920
mp 132 18921 1904
mp 237 18922 1904
mp 37 1904 18923
intro 18924
mp 13182 18910 18925
intro 18926
dne 18927
intro 18928
gen 18929
gen 18930
gen 18931
mp 245 18889 18932
intro 18933
= 10966 0
= 142 143
= 1 7316
refl 8140
law 18938
subst 18937 8140 127 8144 18939
subst 18936 0 1 12367 18940
subst 3357 128 17 1904 18941
intro 18942
= 18808 0
= 7804 0
imp 18945 206
spec 233 64 1904
spec 18946 1 18947
+ 7786 5
= 18949 1
= 1 11485
mulS 1 5
law 18952
refl 10966
law 18954
subst 18951 10966 18808 18953 18955
subst 18950 10966 0 1904 18956
mp 18944 18948 18957
mp 206 18943 18958
intro 18959
+ 18902 10966
+ 18902 0
= 18961 18962
+ 1 11485
= 18964 9756
= 11485 0
imp 18965 18966
+ 1 11490
= 18968 13
= 11490 5
imp 18969 18970
all 18971
spec 46 10966 1904
spec 18972 0 18973
spec 18967 18902 18974
* 142 183
+ 18976 11485
= 18977 1
* 128 6
* 5376 183
= 18980 1
* 17 6
* 127 183
= 18983 1
+ 18976 0
= 1 18985
add0 18902
law 18987
refl 18962
law 18989
subst 18986 18962 18902 18988 18990
= 1 18976
refl 18902
law 18993
subst 18992 18902 18982 1904 18994
subst 18984 18902 18962 18991 18995
* 1 183
= 18980 18997
refl 18979
law 18999
subst 18998 128 17 1904 19000
subst 18981 18982 18962 18996 19001
+ 1866 127
+ 64 19003
+ 1 19004
= 1 18980
* 5574 7297
+ 5 142
* 19008 9703
= 19009 1
+ 1 64
+ 19011 19003
+ 9993 1
+ 5 7804
= 19013 19014
spec 22 64 7078
spec 19015 19003 19016
* 1 7297
* 127 7297
+ 19018 19019
* 5 9703
* 142 9703
+ 19021 19022
= 19023 1
+ 19011 19019
+ 9993 19022
= 19026 19013
= 19022 1
+ 127 1866
spec 7534 1866 7535
+ 7974 163
+ 14518 161
= 19032 1
+ 127 163
+ 142 161
= 19035 143
refl 19034
law 19037
subst 19036 163 1866 8516 19038
= 19032 10303
spec 53 127 1904
refl 19031
law 19042
subst 19040 7974 127 19041 19043
subst 19033 19034 19029 19039 19044
* 142 265
+ 14518 474
= 19046 19047
spec 10071 51 10072
spec 19048 5 19049
subst 19028 19031 19029 19045 19050
subst 19028 19029 19003 19030 19051
refl 19025
law 19053
subst 19027 19019 19003 19052 19054
+ 1 19022
= 19023 19056
= 19021 1
+ 52 64
+ 7130 7786
+ 1 7786
= 19060 19061
refl 19059
law 19063
subst 19062 52 1 7192 19064
spec 7199 5 7200
subst 19058 19059 19011 19065 19066
refl 19020
law 19068
subst 19057 19018 19011 19067 19069
subst 19024 19025 19012 19055 19070
* 19008 1
+ 59 474
= 19072 19073
spec 79 127 7210
spec 19074 7297 19075
subst 19010 19020 19012 19071 19076
subst 19010 19012 19005 19017 19077
* 5574 6
* 19008 183
= 19080 19072
refl 19079
law 19082
subst 19081 6 7297 9740 19083
spec 7534 1 7535
subst 18998 128 5574 19085 19000
subst 18981 19079 19007 19084 19086
subst 18981 19007 19005 19078 19087
subst 19006 18979 19005 19088 19000
+ 19003 19011
+ 749 142
+ 19091 9993
= 19092 1
+ 64 127
+ 1 19094
+ 1866 19095
+ 7786 142
+ 5 19097
+ 749 19098
= 19099 1
+ 1866 19094
+ 1 19101
+ 749 19097
+ 5 19103
= 19104 8
+ 749 7804
+ 7786 9144
= 19106 19107
spec 10195 64 10196
spec 19108 127 19109
refl 19102
law 19111
subst 19105 19101 19004 19110 19112
spec 10195 1 10196
spec 9146 19094 19114
subst 19100 19102 19005 19113 19115
+ 127 19011
+ 1866 19117
+ 142 9993
+ 749 19119
= 19120 9144
= 19119 1
+ 127 64
+ 1 19123
+ 142 7786
+ 5 19125
= 19126 8
spec 7534 64 7535
refl 19124
law 19129
subst 19127 19123 19094 19128 19130
spec 7556 64 7557
subst 19122 19124 19095 19131 19132
refl 19118
law 19134
subst 19121 19117 19095 19133 19135
+ 19091 1
+ 749 143
= 19137 19138
+ 1653 5
+ 19140 1
= 19141 10191
all 19142
spec 23 1866 1904
spec 19143 127 19144
spec 19139 19011 19145
subst 19093 19118 19096 19136 19146
subst 19093 19096 19005 19116 19147
+ 19003 10966
+ 19091 11485
= 19150 19137
= 11485 1
= 11485 59
subst 19153 6 7297 9740 18955
subst 19152 19018 19011 19067 19154
refl 19149
law 19156
subst 19151 10966 19011 19155 19157
= 18977 18964
= 18976 1
= 18976 474
subst 19161 6 7297 9740 18994
subst 19160 19019 19003 19052 19162
refl 18961
law 19164
subst 19159 18902 19003 19163 19165
subst 18978 19149 19090 19158 19166
subst 18978 19090 19005 19148 19167
subst 18978 19005 18979 19089 19168
subst 18978 18979 18962 19002 19169
mp 18963 18975 19170
mp 18935 18960 19171
mp 3356 1904 19172
intro 19173
gen 19174
mp 131 1904 19175
intro 19176
dne 19177
intro 19178
intro 19179
gen 19180
gen 19181
gen 19182
mp 242 18934 19183
intro 19184
+ 5 208
= 19186 0
= 208 0
imp 19187 19188
imp 232 19189
all 19190
= 9756 0
imp 19192 16674
ind 232
mp 19193 19194 16690
= 9 0
nz 8
law 19197
s 18
= 19199 1
+ 17 6
= 1 19201
addS 5 1
law 19203
refl 19186
law 19205
subst 19202 19186 9 19204 19206
subst 19200 19186 0 1904 19207
mp 19196 19198 19208
intro 19209
dne 19210
intro 19211
intro 19212
gen 19213
mp 19191 19195 19214
gen 19215
mp 234 19185 19216
intro 19217
spec 3729 1 3730
spec 8763 5 19219
spec 4691 1 4692
mp 123 19221 1904
mp 202 19222 1904
mp 201 19220 19223
mp 219 19224 1904
mp 5799 5800 19225
intro 19226
dne 19227
intro 19228
intro 19229
gen 19230
gen 19231
mp 230 19218 19232
intro 19233
mp 207 18864 1904
spec 979 1 1904
+ 572 5
= 19237 1
= 1 148
refl 150
law 19240
subst 19239 150 17 1904 19241
subst 315 17 150 19242 3367
= 19237 143
+ 51 5574
+ 127 208
+ 142 6
= 1 19247
= 19247 1
+ 127 265
+ 142 7297
= 19251 1
+ 51 128
+ 51 5376
= 19254 265
refl 19253
law 19256
subst 19255 128 5574 19085 19257
+ 142 265
+ 51 143
= 19259 19260
spec 7546 51 7547
spec 19261 1 19262
subst 19252 19253 19245 19258 19263
= 19247 143
refl 19246
law 19266
subst 19265 208 265 9770 19267
subst 19249 19250 19245 19264 19268
subst 19248 19246 19245 19269 19267
+ 7929 1
+ 7279 5
= 19272 1
+ 7279 1
= 19274 19260
spec 9159 127 9160
spec 19275 1 19276
subst 19273 19253 19245 19258 19277
= 19237 13
refl 594
law 19280
subst 19279 277 7929 8154 19281
subst 19238 19271 19245 19278 19282
subst 19238 19245 19246 19270 19283
subst 19244 208 5 10523 19284
subst 19238 150 17 19243 19285
mp 8758 19236 19286
intro 19287
mp 981 1904 19288
intro 19289
gen 19290
mp 211 19235 19291
intro 19292
dne 19293
mp 8761 1904 19294
intro 19295
= 127 128
= 1 8140
refl 9726
law 19299
subst 19298 9726 17 10141 19300
subst 19297 0 1 12367 19301
subst 11861 25 5 1904 19302
mp 37 1904 19303
intro 19304
dne 19305
mp 8761 1904 19306
intro 19307
mp 207 19296 19308
intro 19309
dne 19310
mp 8761 1904 19311
intro 19312
gen 19313
mp 122 1904 19314
intro 19315
dne 19316
intro 19317
intro 19318
gen 19319
gen 19320
mp 226 19234 19321
intro 19322
= 8 183
imp 19324 89
all 19325
imp 19326 89
imp 906 19327
all 19328
imp 221 19329
all 19330
imp 112 89
imp 19332 248
all 19333
ind 221
mp 112 1904 8769
intro 19336
dne 19337
intro 19338
gen 19339
mp 19334 19335 19340
spec 190 1 1904
spec 189 17 19342
spec 13183 1 1904
imp 1492 16093
spec 190 17 1904
spec 19345 1 19346
mp 136 19347 1904
subst 3726 208 5 10523 19348
mp 8761 1904 19349
intro 19350
mp 1299 19344 19351
mp 1295 19343 19352
subst 11472 208 5 10523 19353
mp 15176 1904 19354
intro 19355
gen 19356
mp 211 19235 19357
intro 19358
dne 19359
mp 19327 1904 19360
intro 19361
spec 112 6 1904
subst 11401 0 1 12367 19363
mp 19327 1904 19364
intro 19365
mp 207 19362 19366
intro 19367
dne 19368
intro 19369
gen 19370
intro 19371
gen 19372
mp 19331 19341 19373
mp 222 19323 19374
intro 19375
imp 19188 89
= 6 208
imp 19378 89
all 19379
imp 19380 89
imp 19377 19381
imp 213 19382
all 19383
imp 16674 89
= 0 208
imp 19386 89
all 19387
imp 19388 89
imp 19385 19389
ind 213
mp 16674 1904 12445
intro 19392
dne 19393
intro 19394
mp 19390 19391 19395
= 208 208
spec 19379 1 1904
refl 208
law 19399
mp 19397 19398 19400
intro 19401
intro 19402
intro 19403
gen 19404
mp 19384 19396 19405
mp 214 19376 19406
intro 19407
mp 201 19220 1904
spec 125 1 1904
spec 124 5 19410
subst 340 5 1 1904 2172
mp 837 19411 19412
mp 219 19409 19413
mp 5799 5800 19414
intro 19415
intro 19416
gen 19417
gen 19418
mp 205 19408 19419
intro 19420
nz 1
law 19422
= 19186 9724
+ 1 6
= 19425 9756
= 6 0
imp 19426 19427
+ 1 183
= 19429 13
= 183 5
imp 19430 19431
all 19432
spec 46 208 1904
spec 19433 0 19434
spec 19428 5 19435
= 19201 1
= 1 9726
refl 9724
law 19439
subst 19438 9724 5 9730 19440
subst 9702 5 9724 19441 1904
+ 17 7297
= 19443 1
+ 17 265
= 19445 9712
spec 7388 51 7389
spec 19446 1 19447
subst 19444 8617 9699 9710 19448
= 19201 25
subst 19450 208 265 9770 19206
subst 19437 8616 9699 19449 19451
subst 19437 9699 7 9745 19452
subst 19437 7 9724 19442 19453
mp 19424 19436 19454
mp 19188 19423 19455
mp 89 1904 19456
intro 19457
gen 19458
mp 194 1904 19459
intro 19460
dne 19461
intro 19462
gen 19463
mp 197 19421 19464
intro 19465
spec 12991 1 1904
+ 277 5
= 19468 208
= 1 150
refl 25
law 19471
subst 19470 25 5 1904 19472
subst 340 5 25 19473 2172
= 19468 1
+ 51 42
s 25
s 150
= 1 19478
= 19478 1
+ 42 51
+ 17549 51
= 19482 1
+ 1 9703
spec 8618 17 8620
+ 1 9721
+ 5 8136
= 19487 8
refl 19486
law 19489
subst 19488 9721 9703 10136 19490
+ 17549 1
= 19492 7386
spec 22 17 7078
spec 19493 51 19494
subst 19483 19486 19484 19491 19495
subst 19483 19484 19476 19485 19496
s 42
= 1 19482
+ 42 0
s 19500
+ 17549 0
s 19502
= 19503 208
add0 42
law 19505
refl 19501
law 19507
subst 19504 19500 42 19506 19508
addS 42 0
law 19510
subst 19483 19501 19498 19509 19511
refl 19481
law 19513
subst 19499 19481 19498 19512 19514
= 19478 208
refl 19477
law 19517
subst 19516 25 42 17583 19518
subst 19480 19498 19481 19515 19519
subst 19480 19481 19476 19497 19520
subst 19479 19477 19476 19521 19518
+ 7929 5
= 19523 1
+ 51 150
= 19525 265
refl 9712
law 19527
subst 19526 25 42 17583 19528
= 19271 19253
spec 9159 17 9160
spec 19530 1 19531
subst 19524 9712 19476 19529 19532
= 19468 13
refl 184
law 19535
subst 19534 183 9703 10151 19536
subst 19475 9711 19476 19533 19537
subst 19475 19476 19477 19522 19538
subst 19469 25 5 19474 19539
mp 185 19467 19540
intro 19541
mp 12993 1904 19542
intro 19543
gen 19544
mp 122 1904 19545
intro 19546
dne 19547
intro 19548
gen 19549
gen 19550
mp 191 19466 19551
intro 19552
spec 145 1 1904
+ 128 5
= 19555 18
= 7853 128
= 5376 127
imp 19557 19558
= 5247 8
= 5246 5
imp 19560 19561
all 19562
spec 40 128 1904
spec 19563 17 19564
spec 19559 5 19565
+ 5376 17
= 19567 1
+ 1 17549
+ 148 5
= 1 19570
= 19570 1
+ 17842 5
= 19573 1
+ 5 5574
spec 32 127 7404
+ 17 5376
= 19577 25
refl 7386
law 19579
subst 19578 128 5574 19085 19580
+ 17842 1
+ 17 143
= 19582 19583
spec 7035 127 7036
spec 19584 1 19585
subst 19574 7386 19575 19581 19586
subst 19574 19575 19569 19576 19587
= 19570 13
refl 174
law 19590
subst 19589 150 17549 17867 19591
subst 19572 19492 19569 19588 19592
subst 19571 174 19569 19593 19591
+ 5574 5
+ 19008 17
= 19596 1
+ 1 150
+ 5 148
= 19599 8
refl 19598
law 19601
subst 19600 150 17549 17867 19602
+ 19008 1
= 19604 7555
spec 22 127 7078
spec 19605 5 19606
subst 19597 19598 19569 19603 19607
= 19567 42
refl 19555
law 19610
subst 19609 128 5574 19085 19611
subst 19568 19595 19569 19608 19612
subst 19568 19569 174 19594 19613
subst 19568 174 18 1904 19614
mp 19556 19566 19615
mp 129 19554 19616
intro 19617
mp 147 1904 19618
intro 19619
gen 19620
mp 177 1904 19621
intro 19622
dne 19623
intro 19624
gen 19625
gen 19626
gen 19627
mp 182 19553 19628
intro 19629
= 13760 161
imp 19631 89
all 19632
imp 19633 89
= 13772 13617
imp 19635 89
all 19636
imp 19637 89
+ 1866 474
+ 13617 19639
= 19640 161
spec 19636 19639 1904
+ 749 64
+ 13635 19643
= 19644 1788
= 1 6923
refl 1415
law 19647
subst 19646 1415 142 1904 19648
subst 2061 142 1415 19649 6445
* 6923 5
+ 749 19651
+ 13635 19652
* 6923 1
= 19653 19654
= 1 5376
refl 128
law 19657
subst 19656 128 17 1904 19658
subst 315 17 128 19659 3367
= 19653 1
+ 1866 1653
+ 3268 19662
+ 64 19663
* 1415 128
* 6923 5376
= 1 19666
= 19666 1
+ 5 438
* 19669 5574
+ 17 730
* 19671 19008
= 19672 1
+ 64 1866
+ 3268 1653
+ 19674 19675
+ 7786 749
+ 1202 2986
+ 19677 19678
= 19679 1
+ 1866 19675
+ 64 19681
+ 749 19678
+ 7786 19683
= 19684 7804
+ 749 7005
+ 1202 9144
= 19686 19687
spec 10195 3268 10196
spec 19688 1653 19689
refl 19682
law 19691
subst 19685 19681 19663 19690 19692
+ 19677 1
= 19694 19107
spec 7920 1866 7921
spec 19695 19675 19696
subst 19680 19682 19664 19693 19697
* 5 5574
* 438 5574
+ 19699 19700
* 17 19008
* 730 19008
+ 19702 19703
= 19704 1
+ 19674 19700
+ 19677 19703
= 19707 19694
= 19703 1
+ 441 13617
+ 7614 13635
= 19711 1
+ 3268 13617
+ 1202 13635
= 19714 7005
spec 7620 127 7621
refl 19713
law 19717
subst 19715 13617 1653 19716 19718
+ 1 13635
= 19711 19720
refl 19710
law 19722
subst 19721 441 3268 7622 19723
subst 19712 19713 19675 19719 19724
* 730 8
+ 7614 2337
= 19726 19727
spec 18314 1 18315
spec 19728 127 19729
subst 19709 19710 19675 19725 19730
refl 19706
law 19732
subst 19708 19700 19675 19731 19733
+ 1 19703
= 19704 19735
= 19702 1
+ 59 1866
+ 69 749
= 19739 10015
refl 19738
law 19741
subst 19740 59 64 2286 19742
spec 7147 1 7148
spec 72 127 19744
subst 19737 19738 19674 19743 19745
refl 19701
law 19747
subst 19736 19699 19674 19746 19748
subst 19705 19706 19676 19734 19749
* 19671 1
+ 70 2337
= 19751 19752
* 150 1
+ 321 59
= 19754 19755
all 19756
spec 80 5 1904
spec 19757 438 19758
spec 19753 5574 19759
subst 19673 19701 19676 19750 19760
subst 19673 19676 19664 19698 19761
* 19669 128
* 19671 5376
= 19764 19751
refl 19763
law 19766
subst 19765 128 5574 19085 19767
* 1 5376
= 19666 19769
spec 7241 5 7242
refl 19665
law 19772
subst 19770 1415 19669 19771 19773
subst 19668 19763 19670 19768 19774
subst 19668 19670 19664 19762 19775
subst 19667 19665 19664 19776 19773
+ 3268 1866
+ 64 19778
+ 1653 19779
+ 1202 749
+ 7786 19781
+ 2986 19782
= 19783 1
+ 1653 19778
+ 64 19785
+ 2986 19781
+ 7786 19787
= 19788 7804
= 19787 1
+ 1653 1866
+ 3268 19791
+ 2986 749
+ 1202 19793
= 19794 7005
+ 2986 1
+ 1 2986
= 19796 19797
spec 15 1653 1904
spec 19798 1866 19799
refl 19792
law 19801
subst 19795 19791 19662 19800 19802
+ 2986 7005
+ 1202 19796
= 19804 19805
+ 4134 8
+ 4134 1
+ 5 19808
= 19807 19809
all 19810
spec 34 1653 1904
spec 19811 3268 19812
spec 19806 1866 19813
subst 19790 19792 19663 19803 19814
refl 19786
law 19816
subst 19789 19785 19663 19815 19817
+ 2986 7804
+ 7786 19796
= 19819 19820
spec 19811 64 19812
spec 19821 19778 19822
subst 19784 19786 19664 19818 19823
* 1415 1
+ 1866 19825
+ 1653 19826
+ 2986 19652
= 19828 19796
= 19652 1
+ 64 3268
+ 1866 19831
+ 7786 1202
+ 749 19833
= 19834 1
+ 1866 3268
+ 64 19836
+ 749 1202
+ 7786 19838
= 19839 7804
spec 10016 3268 10017
refl 19837
law 19842
subst 19840 19836 19778 19841 19843
spec 19108 3268 19109
subst 19835 19837 19779 19844 19845
= 19652 9144
= 19651 1
* 19669 1
* 19671 5
= 19850 1
+ 59 441
+ 69 7614
= 19853 1
+ 64 441
+ 7786 7614
= 19856 7804
refl 19855
law 19858
subst 19857 441 3268 7622 19859
= 19853 7626
refl 19852
law 19862
subst 19861 59 64 2286 19863
subst 19854 19855 19831 19860 19864
spec 19753 1 19759
subst 19851 19852 19831 19865 19866
= 19651 64
refl 19825
law 19869
subst 19868 1415 19669 19771 19870
subst 19848 19849 19831 19867 19871
refl 19826
law 19873
subst 19847 19825 19831 19872 19874
subst 19830 19832 19779 19846 19875
refl 19827
law 19877
subst 19829 19826 19779 19876 19878
+ 1 19652
= 19653 19880
+ 13617 19826
refl 19882
law 19883
subst 19881 13617 1653 19716 19884
subst 19661 19827 19780 19879 19885
subst 19661 19780 19664 19824 19886
subst 19661 19664 19665 19777 19887
subst 19655 128 17 19660 19888
subst 19645 1415 142 19650 19889
mp 19641 19642 19890
intro 19891
mp 19638 1904 19892
intro 19893
gen 19894
mp 131 1904 19895
intro 19896
dne 19897
mp 19634 1904 19898
intro 19899
gen 19900
mp 146 1904 19901
intro 19902
dne 19903
intro 19904
intro 19905
gen 19906
gen 19907
gen 19908
gen 19909
mp 173 19630 19910
intro 19911
+ 438 127
+ 19913 1
= 19914 148
imp 19915 89
all 19916
imp 19917 89
+ 730 142
+ 19919 1
= 19920 19913
imp 19921 89
all 19922
imp 19923 89
+ 19913 8
= 19925 148
spec 19922 8 1904
+ 19919 18
= 19928 5574
+ 6923 1
= 19928 19930
= 19928 1
+ 127 438
+ 5 19933
+ 1 19934
+ 1415 128
+ 6923 5376
= 1 19937
= 19937 1
+ 19669 5574
+ 19671 19008
= 19941 1
+ 1 19933
+ 5 19943
spec 32 19933 7404
+ 438 5574
+ 5 19946
+ 730 19008
+ 17 19948
= 19949 25
= 19948 1
+ 1 19913
+ 5 19919
= 19953 8
spec 7241 127 7242
refl 19952
law 19956
subst 19954 19913 19933 19955 19957
+ 1450 8
+ 5 3699
= 19959 19960
all 19961
spec 34 438 1904
spec 19962 1 19963
spec 17540 127 19964
subst 19951 19952 19943 19958 19965
refl 19947
law 19967
subst 19950 19946 19943 19966 19968
+ 19671 1
+ 17 5304
= 19970 19971
spec 7035 438 7036
spec 19972 5574 19973
subst 19942 19947 19944 19969 19974
subst 19942 19944 19935 19945 19975
+ 19669 128
+ 19671 5376
= 19978 19970
refl 19977
law 19980
subst 19979 128 5574 19085 19981
+ 1 5376
= 19937 19983
refl 19936
law 19985
subst 19984 1415 19669 19771 19986
subst 19939 19977 19940 19982 19987
subst 19939 19940 19935 19976 19988
subst 19938 19936 19935 19989 19986
+ 19933 13
+ 142 730
+ 19992 7088
= 19993 1
+ 1 19669
+ 127 19995
+ 5 19671
+ 142 19997
= 19998 1
+ 127 19669
+ 1 20000
+ 142 19671
+ 5 20002
= 20003 8
+ 142 25
= 20005 19583
spec 7546 5 7547
spec 20006 438 20007
refl 20001
law 20009
subst 20004 20000 19934 20008 20010
spec 7556 19669 7557
subst 19999 20001 19935 20011 20012
+ 438 13
+ 127 20014
+ 730 7088
+ 142 20016
= 20017 143
= 20016 1
+ 1 1415
+ 5 6923
= 20021 8
refl 20020
law 20023
subst 20022 1415 19669 19771 20024
spec 17540 5 19964
subst 20019 20020 19995 20025 20026
refl 20015
law 20028
subst 20018 20014 19995 20027 20029
+ 19992 1
+ 142 5304
= 20031 20032
= 18051 7543
all 20034
spec 23 127 1904
spec 20035 438 20036
spec 20033 13 20037
subst 19994 20015 19996 20030 20038
subst 19994 19996 19935 20013 20039
+ 19933 8
+ 19992 18
= 20042 20031
refl 20041
law 20044
subst 20043 8 13 7346 20045
+ 1 18
= 19928 20047
refl 19925
law 20049
subst 20048 19913 19933 19955 20050
subst 19932 20041 19991 20046 20051
subst 19932 19991 19935 20040 20052
subst 19932 19935 19936 19990 20053
subst 19931 128 17 19660 20054
subst 19929 1415 142 19650 20055
mp 19926 19927 20056
intro 20057
mp 19924 1904 20058
intro 20059
gen 20060
mp 131 1904 20061
intro 20062
dne 20063
mp 19918 1904 20064
intro 20065
gen 20066
mp 146 1904 20067
intro 20068
dne 20069
intro 20070
intro 20071
gen 20072
gen 20073
gen 20074
gen 20075
mp 160 19912 20076
intro 20077
= 7554 17
spec 13165 8 1904
+ 438 18
= 20081 1
= 20081 13
= 1 5246
subst 20084 5376 127 1904 5383
refl 127
law 20086
subst 1889 127 5376 20085 20087
+ 1 19008
+ 5246 5
= 1 20090
= 20090 1
+ 5571 5
= 20093 1
+ 5 7082
spec 32 142 7404
+ 17 1415
= 20097 25
spec 7311 1 7312
refl 7555
law 20100
subst 20098 143 7082 20099 20101
+ 5571 1
+ 17 5296
= 20103 20104
spec 7035 142 7036
spec 20105 1 20106
subst 20094 7555 20095 20102 20107
subst 20094 20095 20089 20096 20108
= 20090 13
spec 7311 5 7312
refl 7853
law 20112
subst 20110 5376 19008 20111 20113
subst 20092 19604 20089 20109 20114
subst 20091 7853 20089 20115 20113
+ 142 13
+ 438 7088
= 20118 1
+ 5 5246
= 20120 8
refl 19983
law 20122
subst 20121 5376 19008 20111 20123
spec 17541 1 17542
spec 7545 5 20125
subst 20119 19983 20089 20124 20126
= 20081 5296
refl 7554
law 20129
subst 20128 8 13 7346 20130
subst 20082 20117 20089 20127 20131
subst 20082 20089 7853 20116 20132
subst 20083 5376 127 20088 20133
subst 20082 128 17 19660 20134
mp 20079 20080 20135
intro 20136
mp 13167 1904 20137
intro 20138
gen 20139
mp 131 1904 20140
intro 20141
dne 20142
mp 6587 1904 20143
intro 20144
gen 20145
mp 131 1904 20146
intro 20147
dne 20148
intro 20149
intro 20150
gen 20151
gen 20152
gen 20153
mp 141 20078 20154
intro 20155
= 9724 1
spec 121 0 1904
= 9726 1
subst 20159 5 1 1904 9730
mp 20157 20158 20160
intro 20161
intro 20162
gen 20163
gen 20164
mp 126 20156 20165
intro 20166
= 9751 208
spec 115 51 1904
= 1 6
subst 20170 208 265 9770 19400
subst 9755 265 208 20171 9753
mp 20168 20169 20172
intro 20173
gen 20174
mp 118 20167 20175
intro 20176
spec 110 1 1904
mp 3 20178 15822
intro 20179
gen 20180
mp 113 20177 20181
intro 20182
= 9756 1
spec 105 0 1904
mp 20184 20185 9760
intro 20186
gen 20187
mp 108 20183 20188
intro 20189
* 1 0
= 20191 0
spec 100 0 1904
mul0 1
law 20194
mp 20192 20193 20195
intro 20196
gen 20197
mp 103 20190 20198
intro 20199
spec 95 1 1904
mp 56 20201 7696
intro 20202
gen 20203
mp 98 20200 20204
intro 20205
spec 90 51 1904
mp 53 20207 7192
intro 20208
gen 20209
mp 93 20206 20210
intro 20211
* 69 208
* 17 236
= 20213 20214
imp 84 20215
all 20216
* 59 0
* 5 20191
= 20218 20219
ind 84
* 69 0
= 20222 1
= 14297 70
= 1 16676
refl 20191
law 20226
subst 20225 20191 0 20195 20227
refl 16676
law 20229
subst 20224 0 20191 20228 20230
= 1 14297
mul0 5
law 20233
subst 20232 16676 0 20234 20230
subst 12437 16676 20219 20231 20235
mul0 59
law 20237
subst 20223 0 20219 20236 20238
mp 20220 20221 20239
* 541 6
= 20241 1
+ 82 69
* 541 5
+ 20244 541
= 20245 1
+ 83 69
+ 10445 541
= 20248 1
+ 59 5
* 17 20250
+ 69 17
* 127 20252
= 20253 321
= 1 18982
mulS 5 1
law 20256
refl 236
law 20258
subst 20255 236 20250 20257 20259
refl 20251
law 20261
subst 20254 20250 236 20260 20262
= 1 20253
* 127 300
+ 10445 321
= 20265 20266
spec 7987 59 7988
spec 20267 5 20268
subst 20264 20251 20247 20269 20262
subst 20249 20251 20214 20263 20270
= 20245 9505
refl 20243
law 20273
subst 20272 82 83 1904 20274
subst 20246 20247 20214 20271 20275
mulS 69 1
law 20277
subst 20242 20243 20214 20276 20278
intro 20279
gen 20280
mp 20217 20240 20281
gen 20282
gen 20283
mp 87 20212 20284
intro 20285
* 18016 5
= 20287 1
* 1 18
* 5 18016
= 20290 1
+ 2283 64
+ 1866 7786
= 20293 1
+ 70 64
+ 163 7786
= 20296 14260
spec 66 1 1904
spec 65 5 20298
refl 20295
law 20300
subst 20297 64 59 20299 20301
= 20293 19061
spec 65 17 20298
refl 20292
law 20305
subst 20303 2283 70 20304 20306
subst 20294 20295 77 20302 20307
* 5 128
+ 1866 59
= 20309 20310
spec 73 17 7184
spec 20311 5 20312
subst 20291 20292 77 20308 20313
* 18016 1
* 1 18016
= 20315 20316
spec 66 18 1904
spec 20317 1 20318
subst 20288 20289 77 20314 20319
gen 20320
gen 20321
gen 20322
mp 81 20286 20323
intro 20324
* 17 19186
+ 69 235
= 20326 20327
imp 72 20328
all 20329
* 5 9756
+ 59 16676
= 20331 20332
ind 72
* 17 9724
= 20335 1
= 69 1
+ 59 0
+ 69 0
= 20339 300
refl 20338
law 20341
subst 20340 0 16676 20235 20342
= 1 20339
add0 59
law 20345
subst 20344 20338 59 20346 20342
subst 20337 20338 20332 20343 20347
= 20335 70
refl 20331
law 20350
subst 20349 9756 1 9760 20351
subst 20336 59 20332 20348 20352
mp 20333 20334 20353
* 127 19201
= 20355 1
* 17 9
* 127 19199
= 20358 1
+ 68 17
* 127 18
+ 20361 127
= 20362 1
+ 71 17
+ 541 163
+ 20365 127
= 20366 1
+ 70 17
+ 69 20368
+ 163 127
+ 541 20370
= 20371 542
mulS 17 1
law 20373
subst 18903 235 20368 20374 18905
refl 20369
law 20376
subst 20372 20368 235 20375 20377
+ 20365 1
+ 541 14260
= 20379 20380
+ 15873 1
+ 599 8
= 20382 20383
all 20384
spec 23 69 1904
spec 20385 70 20386
spec 20381 17 20387
subst 20367 20369 20327 20378 20388
= 20362 5574
refl 20360
law 20391
subst 20390 68 71 1904 20392
subst 20363 20364 20327 20389 20393
mulS 17 8
law 20395
subst 20359 20360 20327 20394 20396
= 20355 321
refl 20326
law 20399
subst 20398 19186 9 19204 20400
subst 20356 20357 20327 20397 20401
intro 20402
gen 20403
mp 20330 20354 20404
gen 20405
gen 20406
mp 75 20325 20407
intro 20408
= 236 11294
imp 65 20410
all 20411
= 20191 48
ind 65
= 16676 1
subst 14389 48 0 14387 14391
subst 20415 0 48 20416 20195
mp 20413 20414 20417
= 18982 1
= 20252 1
+ 64 5
* 6 17
= 1 20422
spec 62 1 1904
spec 61 5 20424
refl 11294
law 20426
subst 20423 11294 20421 20425 20427
= 20252 42
refl 20250
law 20430
subst 20429 59 64 1904 20431
subst 20420 20421 11294 20428 20432
subst 20419 20250 11294 20433 20257
intro 20434
gen 20435
mp 20412 20418 20436
gen 20437
mp 67 20409 20438
intro 20439
* 6 208
+ 236 208
= 20441 20442
imp 61 20443
all 20444
+ 20191 0
= 18697 20446
ind 61
= 18701 1
+ 16676 0
= 1 20450
add0 20191
law 20452
refl 20446
law 20454
subst 20451 20446 20191 20453 20455
subst 12437 20191 20446 20456 20228
subst 20449 0 20446 20457 18705
mp 20447 20448 20458
* 183 6
= 20460 1
+ 9980 183
= 20462 1
+ 60 6
+ 69 5
+ 20465 183
= 20466 1
+ 60 5
s 20468
+ 20465 17
s 20470
= 20471 1
+ 20250 1
s 20473
+ 20252 5
s 20475
= 20476 1
+ 20250 208
+ 20252 6
= 20479 19425
refl 20478
law 20481
subst 20480 20250 236 20260 20482
= 1 20479
addS 20250 1
law 20485
subst 20484 20478 20474 20486 20482
subst 20477 20478 20442 20483 20487
= 20471 208
+ 20465 1
+ 300 5
= 20490 20491
+ 1398 1
+ 542 5
= 20493 20494
all 20495
spec 29 59 1904
spec 20496 1 20497
spec 20492 5 20498
refl 20469
law 20500
subst 20489 20468 20473 20499 20501
subst 20472 20474 20442 20488 20502
addS 60 5
law 20504
subst 20467 20469 20442 20503 20505
= 20462 19429
subst 20507 58 60 1904 18818
subst 20463 20464 20442 20506 20508
mulS 6 1
law 20510
subst 20461 18816 20442 20509 20511
intro 20512
gen 20513
mp 20445 20459 20514
gen 20515
mp 63 20440 20516
intro 20517
* 51 208
= 20519 208
imp 56 20520
all 20521
* 51 0
= 20523 0
ind 56
mul0 51
law 20526
mp 20524 20525 20527
* 51 6
= 20529 1
+ 55 51
+ 1183 51
= 20532 1
+ 55 0
s 20534
+ 1183 0
s 20536
= 20537 1
subst 13541 55 1 1904 13543
= 20537 208
add0 55
law 20541
refl 20535
law 20543
subst 20540 20534 55 20542 20544
subst 20538 13532 208 20539 20545
addS 55 0
law 20547
subst 20533 20535 208 20546 20548
mulS 51 1
law 20550
subst 20530 20531 208 20549 20551
intro 20552
gen 20553
mp 20522 20528 20554
mp 57 20518 20555
intro 20556
= 7130 1
+ 20191 1
+ 16676 5
= 20560 1
= 20560 13
refl 20559
law 20563
subst 20562 20191 0 20195 20564
subst 20561 2 1 15822 20565
mulS 1 0
law 20567
subst 20558 20559 1 20566 20568
gen 20569
mp 54 20557 20570
intro 20571
* 0 208
= 20573 0
imp 49 20574
all 20575
= 892 0
ind 49
mp 20577 20578 14160
* 0 6
= 20580 1
+ 48 0
+ 14388 0
= 20583 1
add0 48
law 20585
subst 20584 48 0 1904 20586
mulS 0 1
law 20588
subst 20581 20582 0 20587 20589
intro 20590
gen 20591
mp 20576 20579 20592
mp 50 20572 20593
intro 20594
= 128 25
imp 20596 3356
= 143 8
imp 20598 15892
all 20599
spec 40 17 1904
spec 20600 5 20601
spec 20597 1 20602
= 150 1
= 17549 1
spec 14 5 9752
subst 20605 13 8 20606 1904
subst 20604 42 8 20607 17583
mp 36 20603 20608
intro 20609
gen 20610
gen 20611
gen 20612
mp 47 20595 20613
intro 20614
+ 17 208
= 20616 19186
imp 20617 37
imp 38 20618
all 20619
= 9724 9756
imp 20621 119
ind 38
subst 20159 9756 1 9760 1904
subst 615 9724 1 20624 19441
intro 20625
mp 20622 20623 20626
= 19477 9
inj 25 8
law 20629
+ 127 6
= 20631 1
subst 20632 19186 9 19204 1904
= 1 20631
addS 17 1
law 20635
refl 20616
law 20637
subst 20634 20616 19477 20636 20638
subst 19480 20616 9 20633 20639
mp 20628 20630 20640
mp 36 1904 20641
intro 20642
intro 20643
gen 20644
mp 20620 20627 20645
gen 20646
gen 20647
mp 41 20615 20648
intro 20649
+ 127 18
= 20651 1
+ 18016 5
= 20653 1
+ 7088 1
+ 18101 1
= 20656 7831
spec 7035 17 7036
spec 20657 1 20658
= 20653 13
spec 5575 5 5576
refl 19
law 20662
subst 20660 18 7088 20661 20663
subst 20654 20655 31 20659 20664
= 1 20653
+ 18016 1
= 20667 7830
spec 7855 5 7856
spec 20668 1 20669
subst 20666 19 20 20670 20663
subst 20652 19 31 20665 20671
gen 20672
gen 20673
gen 20674
mp 35 20650 20675
intro 20676
+ 17 13
+ 150 17
= 1 20679
spec 7855 1 7856
spec 7034 5 20681
refl 26
law 20683
subst 20680 26 20678 20682 20684
= 20651 128
refl 20
law 20687
subst 20686 8 13 7346 20688
subst 20652 20678 26 20685 20689
subst 20654 20 26 20690 20670
gen 20691
gen 20692
gen 20693
mp 30 20677 20694
intro 20695
+ 18 208
+ 17 19186
= 20697 20698
imp 21 20699
all 20700
+ 8 0
+ 5 9756
= 20702 20703
ind 21
+ 18 0
= 20706 1
= 18 25
= 1 9724
refl 9756
law 20710
subst 20709 9756 1 9760 20711
refl 8
law 20713
subst 20708 1 9756 20712 20714
add0 8
law 20716
subst 20707 8 20703 20715 20717
mp 20704 20705 20718
+ 18016 6
= 20720 1
s 19
s 20653
= 20723 1
s 20
s 20651
= 20726 1
+ 17 9
+ 127 19199
= 20729 128
refl 20728
law 20731
subst 20730 9 19186 19207 20732
= 1 20729
addS 17 8
law 20735
subst 20734 20728 20725 20736 20732
subst 20727 20728 20698 20733 20737
= 20723 208
refl 20722
law 20740
subst 20739 19 20 1904 20741
subst 20724 20725 20698 20738 20742
addS 18 1
law 20744
subst 20721 20722 20698 20743 20745
intro 20746
gen 20747
mp 20701 20719 20748
gen 20749
gen 20750
mp 24 20696 20751
intro 20752
= 19186 9694
imp 14 20754
all 20755
= 9756 2
ind 14
= 1 18041
refl 2
law 20760
subst 20759 2 1 15822 20761
subst 20157 1 2 20762 9760
mp 20757 20758 20763
s 13
= 1 9697
spec 11 1 1904
spec 10 5 20767
subst 20766 9694 20765 20768 9772
= 19199 208
refl 9
law 20771
subst 20770 8 13 1904 20772
subst 19200 20765 9694 20769 20773
subst 19437 9 9694 20774 19204
intro 20775
gen 20776
mp 20756 20764 20777
gen 20778
mp 16 20753 20779
intro 20780
+ 6 208
s 19186
= 20782 20783
imp 10 20784
all 20785
+ 208 0
= 20787 9757
ind 10
+ 6 0
= 20790 1
subst 19378 1 9756 20712 19400
add0 208
law 20793
subst 20791 208 9757 20792 20794
mp 20788 20789 20795
+ 183 6
= 20797 1
s 7
s 9700
= 20800 1
s 9
s 19199
= 20803 208
refl 20802
law 20805
subst 20804 9 19186 19207 20806
= 20800 208
refl 20799
law 20809
subst 20808 7 9 1904 20810
subst 20801 20802 20783 20807 20811
addS 6 1
law 20813
subst 20798 20799 20783 20812 20814
intro 20815
gen 20816
mp 20786 20796 20817
gen 20818
mp 12 20781 20819
intro 20820
+ 0 208
= 20822 208
imp 3 20823
all 20824
= 14155 0
ind 3
mp 20826 20827 14157
+ 0 6
= 20829 1
s 2
s 18041
= 20832 208
refl 20831
law 20834
subst 20833 2 1 1904 20835
addS 0 1
law 20837
subst 20830 20831 208 20836 20838
intro 20839
gen 20840
mp 20825 20828 20841
mp 4 20821 20842"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 15
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 16
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 9
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 2
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 2
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 3
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 6
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 5
theorem result15 : part15.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part15.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 15 result5
    (link Peanis.Theory.pa target part5.rest 16 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 5 result9
    (link Peanis.Theory.pa target part9.rest 2 result10
    (link Peanis.Theory.pa target part10.rest 2 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 3 result13
    (link Peanis.Theory.pa target part13.rest 6 result14
    (link Peanis.Theory.pa target part14.rest 5 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → (((∀ n3 : Nat, (((((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((((∀ n5 : Nat, (((n4 + n5) = n0) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n3)))) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n0) + n7) = (Nat.succ ((Nat.succ n4) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n4) * n6))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, (((n0 * n3) = (n1 * n2)) → False)) → False) → ((((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False))) → ((((((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False)) → ((∀ n3 : Nat, (((n0 * n3) = (n1 * n2)) → False)) → False)) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) → ((∃ n3 : Nat, ((∃ n4 : Nat, ((n3 + n4) = n0)) ∧ (∃ n4 : Nat, ((∃ n5 : Nat, ((n4 + n5) = n0)) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n3)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n3))))) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n4)) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n0) + n7) = (Nat.succ ((Nat.succ n4) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n4) * n6))) + n0)))))))))))))) → (((∃ n3 : Nat, ((n0 * n3) = (n1 * n2))) → (((∃ n3 : Nat, ((n0 * n3) = n1)) → False) → (∃ n3 : Nat, ((n0 * n3) = n2)))) ∧ ((((∃ n3 : Nat, ((n0 * n3) = n1)) → False) → (∃ n3 : Nat, ((n0 * n3) = n2))) → (∃ n3 : Nat, ((n0 * n3) = (n1 * n2)))))))))) :=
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
