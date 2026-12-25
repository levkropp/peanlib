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
= 17 15
imp 153 5
all 154
imp 155 5
= 1 14
imp 156 157
= 3 14
imp 159 157
= 17 16
imp 161 5
all 162
imp 163 5
= 36 9
imp 165 5
all 166
imp 167 5
= 57 81
imp 169 5
all 170
imp 171 5
* 0 16
s 173
+ 174 1
= 175 87
imp 176 5
all 177
imp 178 5
+ 92 173
= 71 180
imp 181 5
all 182
imp 183 5
imp 184 5
imp 179 185
imp 186 5
imp 80 187
imp 172 188
all 189
all 190
+ 107 1
s 71
* 193 0
s 194
= 192 195
imp 196 5
all 197
imp 198 5
* 1 195
+ 200 9
= 3 201
imp 202 5
all 203
imp 204 5
imp 205 5
imp 199 206
imp 207 5
imp 208 5
imp 191 209
imp 210 5
imp 211 5
imp 55 212
imp 213 5
imp 214 5
all 215
imp 216 5
imp 217 5
all 218
imp 219 5
= 2 71
imp 221 5
all 222
imp 223 5
+ 193 1
= 225 173
imp 226 5
all 227
imp 228 5
imp 229 5
imp 224 230
imp 231 5
imp 232 5
imp 220 233
imp 234 5
imp 235 5
all 236
imp 237 5
imp 168 238
imp 164 239
imp 240 5
imp 160 241
imp 242 5
imp 243 5
imp 158 244
imp 245 5
+ 3 1
= 247 0
imp 248 5
all 249
imp 250 5
imp 246 251
all 252
= 9 15
= 0 15
imp 254 255
imp 254 5
* 3 1
= 258 71
imp 259 5
all 260
imp 261 5
= 17 0
imp 263 5
all 264
imp 265 5
= 64 9
imp 267 5
all 268
imp 269 5
= 22 58
imp 271 5
all 272
imp 273 5
imp 274 5
imp 270 275
imp 266 276
all 277
imp 278 5
imp 262 279
imp 280 5
imp 281 5
imp 21 282
imp 283 5
imp 257 284
imp 285 5
imp 256 286
imp 287 5
v n7
= 57 289
imp 290 5
all 291
imp 292 5
imp 293 101
all 294
all 295
* 105 0
s 297
= 192 298
imp 299 5
all 300
imp 301 5
* 1 298
+ 303 9
= 3 304
imp 305 5
all 306
imp 307 5
imp 308 5
imp 302 309
imp 310 5
imp 311 5
imp 296 312
imp 313 5
imp 314 5
imp 55 315
imp 316 5
imp 317 5
all 318
imp 319 5
imp 320 5
all 321
imp 322 5
= 9 1
imp 323 324
imp 288 325
all 326
all 327
imp 328 5
imp 40 329
imp 330 5
imp 331 5
imp 253 332
imp 333 5
imp 334 5
all 335
imp 336 5
imp 152 337
imp 337 152
imp 339 5
imp 338 340
imp 341 5
all 342"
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
imp 201 89
imp 924 219
all 925
all 926
= 247 127
imp 928 89
all 929
imp 930 89
= 128 51
imp 932 89
all 933
imp 934 89
imp 935 206
= 5 0
imp 937 206
* 5 777
s 939
+ 940 1
= 941 288
imp 942 89
all 943
imp 944 89
+ 293 939
= 142 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 945 951
imp 952 89
imp 281 953
imp 770 954
all 955
all 956
imp 957 864
imp 958 89
imp 959 89
imp 262 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 965 89
all 966
imp 967 89
* 5 142
= 752 969
imp 970 89
all 971
imp 972 89
imp 973 89
imp 367 974
imp 975 89
imp 976 89
imp 968 977
imp 978 89
imp 979 89
all 980
imp 981 89
imp 328 982
imp 931 983
imp 984 89
imp 938 985
imp 986 89
imp 987 89
imp 936 988
imp 989 89
imp 990 982
imp 328 991
imp 931 992
all 993
all 994
all 995
= 70 5
imp 997 89
all 998
imp 999 89
imp 207 123
imp 1000 1001
all 1002
all 1003
* 5 599
s 1005
+ 1006 1
= 1007 288
imp 1008 89
all 1009
imp 1010 89
+ 293 1005
= 142 1012
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
imp 1011 1017
imp 1018 89
imp 281 1019
imp 266 1020
all 1021
all 1022
= 752 249
imp 1024 89
all 1025
imp 1026 89
+ 254 127
= 17 1028
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
imp 1027 1033
imp 1034 89
imp 1035 89
imp 1023 1036
imp 1037 89
imp 1038 89
imp 262 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
= 1 51
imp 1047 1048
all 1049
all 1050
= 752 889
imp 1052 89
all 1053
imp 1054 89
+ 894 127
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1055 1061
imp 1062 89
imp 1063 89
imp 883 1064
imp 1065 89
imp 1066 89
imp 262 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
= 184 606
imp 1076 89
all 1077
imp 1078 89
imp 1079 954
all 1080
all 1081
* 650 5
s 1083
= 752 1084
imp 1085 89
all 1086
imp 1087 89
* 1 1084
+ 1089 127
= 17 1090
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
imp 1088 1095
imp 1096 89
imp 1097 89
imp 1082 1098
imp 1099 89
imp 1100 89
imp 262 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
* 1 127
= 5 1110
imp 1111 89
imp 1109 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
imp 1075 1117
all 1118
all 1119
all 1120
= 649 1084
imp 1122 89
all 1123
imp 1124 89
+ 1089 142
= 17 1126
imp 1127 89
all 1128
imp 1129 89
imp 1130 89
imp 1125 1131
imp 1132 89
imp 1133 89
imp 1082 1134
imp 1135 89
imp 1136 89
imp 262 1137
imp 1138 89
imp 1139 89
all 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
imp 1109 119
imp 1145 1146
all 1147
all 1148
all 1149
all 1150
* 5 810
s 1152
+ 1153 1
= 1154 288
imp 1155 89
all 1156
imp 1157 89
+ 293 1152
= 142 1159
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
imp 1158 1164
imp 1165 89
imp 281 1166
imp 770 1167
all 1168
all 1169
imp 1170 864
imp 1171 89
imp 1172 89
imp 262 1173
imp 1174 89
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
+ 777 599
= 184 1182
imp 1183 89
all 1184
imp 1185 89
imp 1186 1167
all 1187
all 1188
* 282 127
s 1190
+ 1191 1
+ 599 142
s 1193
* 1194 5
s 1195
= 1192 1196
imp 1197 89
all 1198
imp 1199 89
* 1 1196
+ 1201 1190
= 17 1202
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
imp 1200 1207
imp 1208 89
imp 1209 89
imp 1189 1210
imp 1211 89
imp 1212 89
imp 262 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
imp 1181 1221
all 1222
all 1223
imp 875 1224
all 1225
all 1226
all 1227
= 184 777
imp 1229 89
all 1230
imp 1231 89
imp 1232 1167
all 1233
all 1234
* 876 5
s 1236
= 649 1237
imp 1238 89
all 1239
imp 1240 89
* 1 1237
+ 1242 142
= 17 1243
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
imp 1241 1248
imp 1249 89
imp 1250 89
imp 1235 1251
imp 1252 89
imp 1253 89
imp 262 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
imp 1079 1167
all 1263
all 1264
imp 1265 1098
imp 1266 89
imp 1267 89
imp 262 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1276 1000
imp 1262 1277
imp 147 1278
all 1279
all 1280
all 1281
all 1282
all 1283
imp 875 332
all 1285
all 1286
imp 332 1287
all 1288
= 319 282
imp 1290 89
all 1291
imp 1292 89
imp 1276 123
imp 1262 1294
imp 147 1295
imp 1293 1296
all 1297
all 1298
all 1299
all 1300
all 1301
= 247 282
imp 1303 89
all 1304
imp 1305 89
+ 282 1
= 1307 51
imp 1308 89
all 1309
imp 1310 89
= 17 0
imp 1311 1312
= 127 0
imp 1314 1312
v n10
* 5 1316
s 1317
+ 1318 1
= 1319 288
imp 1320 89
all 1321
imp 1322 89
+ 293 1317
= 142 1324
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
imp 1323 1329
imp 1330 89
imp 281 1331
imp 1232 1332
all 1333
all 1334
= 752 1237
imp 1336 89
all 1337
imp 1338 89
+ 1242 127
= 17 1340
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
imp 1339 1345
imp 1346 89
imp 1347 89
imp 1335 1348
imp 1349 89
imp 1350 89
imp 262 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1356 89
all 1357
imp 1358 89
= 8 282
imp 1360 89
all 1361
imp 1362 89
+ 650 1
= 1364 1005
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
imp 1363 1369
imp 1370 89
imp 1371 89
imp 1359 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
imp 447 1377
imp 1306 1378
imp 1379 89
imp 1315 1380
imp 1381 89
imp 1382 89
imp 1313 1383
imp 1384 89
= 752 17
imp 1386 89
all 1387
imp 1388 89
= 649 5
imp 1390 89
all 1391
imp 1392 89
imp 1181 1393
imp 1389 1394
imp 1385 1395
imp 447 1396
imp 1306 1397
all 1398
all 1399
all 1400
all 1401
all 1402
imp 451 462
imp 1181 1404
imp 1385 1405
imp 1306 1406
all 1407
all 1408
all 1409
all 1410
all 1411
imp 1265 1134
imp 1413 89
imp 1414 89
imp 262 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1109 123
imp 1423 1424
all 1425
all 1426
all 1427
imp 123 1428
all 1429
all 1430
= 247 142
imp 1432 89
all 1433
imp 1434 89
imp 1048 89
= 1 142
imp 1436 1437
imp 455 1438
all 1439
imp 1440 89
imp 1435 1441
imp 1442 89
= 247 51
imp 1444 89
all 1445
imp 1446 89
imp 1447 206
= 247 246
imp 1449 89
all 1450
imp 1451 89
* 5 246
s 1453
+ 1454 1
= 1455 288
imp 1456 89
all 1457
imp 1458 89
+ 293 1453
= 142 1460
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
imp 1459 1465
imp 1466 89
imp 281 1467
imp 770 1468
all 1469
all 1470
imp 1471 864
imp 1472 89
imp 1473 89
imp 262 1474
imp 1475 89
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
= 752 1453
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
imp 367 1487
imp 1488 89
imp 1489 89
imp 1482 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
imp 328 1495
imp 1452 1496
imp 1497 89
imp 938 1498
imp 1499 89
imp 1500 89
imp 1448 1501
imp 1502 89
imp 1503 136
imp 1145 1504
imp 1443 1505
all 1506
all 1507
all 1508
all 1509
= 247 5
imp 1511 89
all 1512
imp 1513 89
imp 503 89
imp 466 1515
imp 1514 1516
all 1517
imp 1518 89
imp 371 1519
imp 1520 89
imp 1521 89
imp 1514 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
all 1518
imp 1528 1529
all 1530
imp 584 89
imp 466 1532
imp 1514 1533
all 1534
imp 1535 89
imp 503 1536
imp 1537 89
imp 1538 89
imp 1514 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
imp 371 1544
imp 1514 1545
all 1546
all 1547
= 5 51
imp 1549 1048
imp 1549 89
imp 1551 1524
imp 1552 89
imp 1550 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
all 1558
= 17 51
imp 1560 1048
imp 1560 89
imp 1562 1541
imp 1563 89
imp 1561 1564
imp 1565 89
imp 1566 219
all 1567
imp 371 1568
imp 1514 1569
all 1570
all 1571
= 1 5
imp 1436 1573
imp 371 1574
all 1575
imp 1576 89
imp 1514 1577
imp 1578 89
imp 1579 89
imp 202 1580
imp 1551 1581
imp 1000 1582
all 1583
all 1584
= 247 17
imp 1586 89
all 1587
imp 1588 89
imp 201 1580
imp 1589 1590
imp 1000 1591
all 1592
all 1593
imp 1573 89
imp 1595 89
imp 1436 1596
imp 1597 89
imp 1598 89
imp 371 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
imp 1580 1604
imp 1514 1605
all 1606
= 48 5
imp 1608 89
all 1609
imp 1610 89
imp 1611 206
all 1612
imp 937 89
imp 207 1614
imp 1000 1615
all 1616
all 1617
imp 466 89
imp 1514 1619
imp 1620 89
imp 1621 89
imp 371 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1580 1627
imp 1514 1628
all 1629
imp 371 89
imp 466 1631
imp 1514 1632
all 1633
imp 1634 89
imp 1514 1635
imp 1636 89
imp 1579 1637
imp 1637 1579
imp 1639 89
imp 1638 1640
imp 1641 89
all 1642
= 341 5
imp 1644 89
all 1645
imp 1646 89
imp 1000 1647
imp 345 1648
all 1649
all 1650
all 1651
imp 1524 1579
all 1653
all 1654
imp 1555 1579
all 1656
imp 1436 1657
all 1658
imp 1555 371
all 1660
all 1661
= 184 51
imp 1663 89
all 1664
imp 1665 89
imp 1666 302
all 1667
all 1668
* 246 5
s 1670
= 752 1671
imp 1672 89
all 1673
imp 1674 89
* 1 1671
+ 1676 127
= 17 1677
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
imp 1675 1682
imp 1683 89
imp 1684 89
imp 1669 1685
imp 1686 89
imp 1687 89
imp 262 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
all 1696
imp 371 119
imp 1000 1698
all 1699
all 1700
= 59 51
imp 1702 89
all 1703
imp 1704 89
imp 1705 1048
all 1706
imp 231 89
all 1708
imp 1709 89
imp 1710 206
all 1711
imp 371 371
imp 102 1713
all 1714
imp 1715 89
imp 92 1716
imp 1717 89
imp 1718 89
imp 102 1719
imp 1720 89
all 1721
+ 69 1
= 1723 127
imp 1724 89
imp 510 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 332 1733
all 1734
all 1735
= 1 127
imp 1312 1737
+ 341 5
= 1739 142
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
imp 510 1744
imp 1745 89
imp 580 1746
imp 1747 89
imp 1738 1748
imp 1749 89
imp 1727 1750
all 1751
all 1752
all 1753
all 1754
= 1 17
imp 937 1756
+ 70 5
= 1758 127
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
imp 466 1763
imp 1764 89
imp 328 1765
imp 1766 89
imp 1757 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
all 1772
all 1773
imp 503 371
imp 584 1775
all 1776
imp 1777 89
imp 371 1778
imp 1779 89
imp 1780 89
imp 503 1781
imp 1782 89
imp 584 371
imp 503 1784
all 1785
imp 1786 89
imp 503 1787
imp 1788 89
imp 1789 89
imp 371 1790
imp 1791 89
imp 1783 1792
all 1793
all 1794
all 1795
= 341 18
imp 1797 89
all 1798
imp 1799 89
imp 1800 1647
imp 345 1801
all 1802
all 1803
all 1804
imp 1800 345
imp 1647 1806
all 1807
all 1808
all 1809
+ 17 163
+ 0 341
= 1811 1812
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1819 1000
all 1820
all 1821
* 282 5
+ 142 1823
* 282 1
+ 127 1825
= 1824 1826
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
+ 127 1823
+ 17 1825
= 1834 1835
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
= 1824 1835
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1842 1849
imp 1833 1850
all 1851
all 1852
all 1853
all 1854
* 142 5
+ 127 1856
* 142 1
+ 17 1858
= 1857 1859
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
+ 17 1856
+ 127 1858
= 1867 1868
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1866 1875
all 1876
all 1877
all 1878
= 1858 127
imp 1880 89
all 1881
imp 1882 89
imp 1866 1842
imp 1883 1884
all 1885
all 1886
all 1887
all 1888
imp 1000 1819
all 1890
all 1891
imp 455 371
imp 584 1893
all 1894
imp 1895 89
imp 584 1896
imp 1897 89
imp 1898 89
imp 503 1899
imp 1900 89
imp 503 1893
all 1902
imp 1903 89
imp 584 1904
imp 1905 89
imp 1906 89
imp 371 1907
imp 1908 89
imp 1901 1909
imp 1833 1910
all 1911
all 1912
all 1913
all 1914
imp 1312 937
= 7 142
imp 1917 89
all 1918
imp 1919 89
+ 436 1
= 1921 142
imp 1922 89
imp 1920 1923
imp 1924 89
imp 1925 89
all 1926
imp 1927 89
imp 580 1928
imp 1929 89
imp 1916 1930
imp 1931 89
imp 1727 1932
all 1933
all 1934
all 1935
all 1936
imp 328 1730
imp 1938 89
imp 938 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
all 1944
all 1945
= 752 282
imp 1947 89
all 1948
imp 1949 89
* 142 127
+ 1951 17
= 1952 282
imp 1953 89
imp 1950 1954
imp 1955 89
= 7 282
imp 1957 89
all 1958
imp 1959 89
+ 1856 1
= 1961 282
imp 1962 89
imp 1960 1963
imp 1964 89
= 127 5
= 17 1
imp 1967 89
imp 1966 1968
imp 1969 89
imp 1965 1970
imp 1956 1971
all 1972
all 1973
all 1974
all 1975
all 1976
all 1977
imp 1750 1727
imp 1932 1979
imp 580 1980
all 1981
all 1982
all 1983
all 1984
imp 1750 1724
imp 1932 1986
all 1987
all 1988
all 1989
all 1990
+ 142 341
= 1811 1992
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1769 1999
all 2000
all 2001
all 2002
= 5 17
imp 1314 2004
= 184 142
imp 2006 89
all 2007
imp 2008 89
+ 1858 17
= 2010 127
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
imp 2009 2015
imp 2016 89
imp 447 2017
imp 2018 89
imp 2005 2019
imp 2020 89
imp 455 1784
all 2022
imp 2023 89
imp 503 2024
imp 2025 89
imp 2026 89
imp 584 2027
imp 2028 89
imp 1909 2029
imp 2021 2030
all 2031
all 2032
all 2033
all 2034
imp 1783 89
all 2036
imp 2037 89
imp 462 2038
all 2039
all 2040
all 2041
all 2038
all 2043
* 436 1
= 2045 163
imp 2046 89
all 2047
imp 2048 89
imp 1000 2049
all 2050
all 2051
all 2052
imp 1312 89
imp 2049 1000
imp 2054 2055
all 2056
all 2057
all 2058
= 341 282
imp 2060 89
all 2061
imp 2062 89
= 341 142
imp 2064 89
all 2065
imp 2066 89
= 59 599
imp 2068 89
all 2069
imp 2070 89
imp 455 584
imp 2071 2072
all 2073
imp 2074 89
imp 2067 2075
imp 2076 89
imp 2077 89
imp 2063 2078
imp 2079 89
* 17 282
= 59 2081
imp 2082 89
all 2083
imp 2084 89
* 17 142
= 59 2086
imp 2087 89
all 2088
imp 2089 89
* 17 127
= 59 2091
imp 2092 89
all 2093
imp 2094 89
imp 2090 2095
imp 2085 2096
imp 2080 2097
all 2098
all 2099
all 2100
all 2101
all 2102
imp 119 1000
all 2104
all 2105
imp 371 1048
imp 503 2107
all 2108
= 55 17
imp 2110 89
all 2111
imp 2112 89
imp 371 1705
imp 503 2114
all 2115
imp 2116 89
imp 97 2117
imp 2118 89
imp 2119 89
imp 2113 2120
imp 2121 89
imp 2109 2122
all 2123
all 2124
imp 503 1048
imp 371 2126
all 2127
= 59 436
imp 2129 89
all 2130
imp 2131 89
imp 2132 503
imp 503 2132
imp 2134 89
imp 2133 2135
imp 2136 89
imp 2128 2137
all 2138
all 2139
all 2140
imp 584 1048
imp 371 2142
all 2143
imp 2132 371
imp 371 2132
imp 2146 89
imp 2145 2147
imp 2148 89
imp 2144 2149
all 2150
all 2151
all 2152
imp 1436 1737
imp 584 2154
all 2155
imp 2156 89
imp 931 2157
imp 2158 89
imp 345 89
imp 2160 1647
imp 349 2161
imp 2161 349
imp 2163 89
imp 2162 2164
imp 2165 89
imp 2159 2166
all 2167
all 2168
all 2169
s 606
= 184 2171
imp 2172 89
all 2173
imp 2174 89
imp 2175 954
all 2176
all 2177
s 650
* 2179 5
s 2180
= 752 2181
imp 2182 89
all 2183
imp 2184 89
* 1 2181
+ 2186 127
= 17 2187
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
imp 2185 2192
imp 2193 89
imp 2194 89
imp 2178 2195
imp 2196 89
imp 2197 89
imp 262 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
* 5 127
= 1 2207
imp 2206 2208
imp 1145 2209
all 2210
all 2211
all 2212
all 2213
imp 1436 1756
imp 503 2215
all 2216
imp 2217 89
imp 1589 2218
imp 2219 89
= 1858 5
imp 2221 89
all 2222
imp 2223 89
imp 2224 1883
imp 875 2225
all 2226
all 2227
imp 2220 2228
all 2229
all 2230
* 5 51
s 2232
+ 2233 1
= 2234 288
imp 2235 89
all 2236
imp 2237 89
+ 293 2232
= 142 2239
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
imp 2238 2244
imp 2245 89
imp 281 2246
imp 598 2247
all 2248
all 2249
* 386 5
s 2251
= 247 2252
imp 2253 89
all 2254
imp 2255 89
* 1 2252
+ 2257 51
= 17 2258
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
imp 2256 2263
imp 2264 89
imp 2265 89
imp 2250 2266
imp 2267 89
imp 2268 89
imp 262 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
all 2277
= 1364 1237
imp 2279 89
all 2280
imp 2281 89
+ 1242 282
= 17 2283
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
imp 2282 2288
imp 2289 89
imp 2290 89
imp 1235 2291
imp 2292 89
imp 2293 89
imp 262 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 1560 1549
= 70 127
imp 2304 89
all 2305
imp 2306 89
imp 510 1532
imp 1514 2308
all 2309
imp 2310 89
imp 2307 2311
imp 2312 89
imp 2313 89
imp 1589 2314
imp 2315 89
imp 1562 2316
imp 2317 89
imp 2303 2318
imp 2319 89
= 142 51
imp 2321 1048
imp 2321 89
imp 2071 89
imp 466 2324
imp 1514 2325
all 2326
imp 2327 89
imp 455 2328
imp 2329 89
imp 2330 89
imp 1514 2331
imp 2332 89
imp 2323 2333
imp 2334 89
imp 2322 2335
imp 2336 89
imp 2337 119
imp 2320 2338
imp 2302 2339
all 2340
all 2341
all 2342
imp 207 2343
all 2344
all 2345
imp 1555 1573
all 2347
imp 1579 2348
all 2349
imp 1555 1737
imp 1145 2351
all 2352
all 2353
imp 207 2354
imp 2220 2355
all 2356
all 2357
= 1921 5
imp 2359 89
all 2360
imp 2361 89
imp 875 2362
all 2363
all 2364
imp 1436 2365
all 2366
imp 598 1020
all 2368
all 2369
= 1364 2252
imp 2371 89
all 2372
imp 2373 89
+ 2257 282
= 17 2375
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
imp 2374 2380
imp 2381 89
imp 2382 89
imp 2370 2383
imp 2384 89
imp 2385 89
imp 262 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
imp 332 2395
imp 2396 89
imp 2397 89
imp 2220 2398
imp 2399 89
imp 2400 89
imp 367 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
imp 219 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 875 2412
imp 328 2413
imp 2159 2414
all 2415
all 2416
all 2417
= 25 51
imp 2419 89
all 2420
imp 2421 89
= 0 0
imp 2422 2423
imp 206 2423
imp 266 860
all 2426
all 2427
imp 2428 1036
imp 2429 89
imp 2430 89
imp 262 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
= 184 2207
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
imp 219 2444
imp 2445 89
imp 2446 89
imp 2439 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 332 2452
imp 1589 2453
imp 2454 89
imp 2425 2455
imp 2456 89
imp 2457 89
imp 2424 2458
imp 2459 89
imp 466 2460
all 2461
all 2462
= 143 51
imp 2464 89
all 2465
imp 2466 89
imp 2467 937
= 649 283
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
imp 451 2473
imp 2474 89
imp 2475 89
imp 1276 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 580 2481
imp 1435 2482
imp 2483 89
imp 1916 2484
imp 2485 89
imp 2486 89
imp 2468 2487
imp 2488 89
imp 973 2489
imp 367 2490
imp 968 2491
imp 580 2492
imp 1435 2493
all 2494
all 2495
all 2496
all 2497
= 649 127
imp 2499 89
all 2500
imp 2501 89
s 161
+ 2503 1
= 2504 163
imp 2505 89
all 2506
imp 2507 89
imp 123 2508
imp 328 2509
imp 2502 2510
all 2511
all 2512
all 2513
all 2514
imp 935 937
imp 206 937
= 184 969
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
imp 219 2522
imp 2523 89
imp 2524 89
imp 1109 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 332 2530
imp 931 2531
imp 2532 89
imp 2517 2533
imp 2534 89
imp 2535 89
imp 2516 2536
imp 2537 89
imp 875 2538
imp 931 2539
all 2540
all 2541
all 2542
= 6 0
imp 2544 206
= 319 183
imp 2546 89
all 2547
imp 2548 89
= 8 386
imp 2550 89
all 2551
imp 2552 89
s 386
+ 2554 1
= 2555 969
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
imp 2553 2560
imp 2561 89
imp 2562 89
imp 968 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 2549 2568
imp 931 2569
imp 2570 89
imp 2545 2571
imp 2572 89
imp 2573 89
imp 936 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
all 2579
imp 1514 2580
all 2581
= 8 51
imp 2583 89
all 2584
imp 2585 89
imp 2586 2423
imp 2423 2423
= 319 0
imp 2589 89
all 2590
imp 2591 89
* 5 17
= 319 2593
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
imp 1710 2598
imp 2599 89
imp 2600 89
imp 1047 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
imp 2592 2606
imp 1514 2607
imp 2608 89
imp 2588 2609
imp 2610 89
imp 2611 89
imp 2587 2612
imp 2613 89
all 2614
imp 2422 2460
all 2616
all 2617
imp 990 89
all 2619
imp 2620 89
all 2621
all 2622
imp 2422 206
imp 2423 206
= 319 2207
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
imp 1710 2630
imp 2631 89
imp 2632 89
imp 875 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2592 2638
imp 1589 2639
imp 2640 89
imp 2625 2641
imp 2642 89
imp 2643 89
imp 2624 2644
imp 2645 89
imp 2646 206
all 2647
all 2648
imp 990 206
imp 935 2650
all 2651
all 2652
all 2653
imp 2467 206
imp 1312 206
imp 1181 2476
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 580 2661
imp 1435 2662
imp 2663 89
imp 2656 2664
imp 2665 89
imp 2666 89
imp 2655 2667
imp 2668 89
imp 2669 119
imp 2489 2670
all 2671
all 2672
all 2673
all 2674
= 649 1453
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
imp 451 2680
imp 2681 89
imp 2682 89
imp 1482 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 580 2688
imp 1452 2689
imp 2690 89
imp 2656 2691
imp 2692 89
imp 2693 89
imp 1448 2694
imp 2695 89
imp 2696 123
all 2697
= 127 51
imp 2699 1549
imp 2699 89
= 70 142
imp 2702 89
all 2703
imp 2704 89
imp 455 89
imp 510 2706
imp 1514 2707
all 2708
imp 2709 89
imp 2705 2710
imp 2711 89
imp 2712 89
imp 1589 2713
imp 2714 89
imp 2701 2715
imp 2716 89
imp 2700 2717
imp 2718 89
imp 1079 1020
all 2720
all 2721
imp 2722 1098
imp 2723 89
imp 2724 89
imp 262 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
= 127 1
imp 2733 2734
imp 2719 2735
all 2736
all 2737
imp 2738 89
imp 332 2739
imp 2740 89
imp 2741 89
imp 2698 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2747 2412
imp 2412 2747
hyp
imp 1314 206
= 1364 1453
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
imp 1363 2756
imp 2757 89
imp 2758 89
imp 1482 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 447 2764
imp 1452 2765
imp 2766 89
imp 2751 2767
imp 2768 89
imp 2769 89
imp 1448 2770
imp 2771 89
imp 2772 123
all 2773
imp 2321 1549
= 70 282
imp 2776 89
all 2777
imp 2778 89
imp 510 2324
imp 1514 2780
all 2781
imp 2782 89
imp 2779 2783
imp 2784 89
imp 2785 89
imp 1589 2786
imp 2787 89
imp 2323 2788
imp 2789 89
imp 2775 2790
imp 2791 89
= 142 1
imp 2733 2793
imp 2792 2794
all 2795
all 2796
imp 2797 89
imp 332 2798
imp 2799 89
imp 2800 89
imp 2774 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
= 142 0
imp 2807 206
= 8 599
imp 2809 89
all 2810
imp 2811 89
+ 876 1
= 2813 1453
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
imp 2812 2818
imp 2819 89
imp 2820 89
imp 1482 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
imp 1293 2826
imp 1452 2827
imp 2828 89
imp 2808 2829
imp 2830 89
imp 2831 89
imp 1448 2832
imp 2833 89
imp 2834 123
all 2835
= 282 51
imp 2837 1549
imp 2837 89
= 70 599
imp 2840 89
all 2841
imp 2842 89
= 59 606
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
imp 510 2848
imp 1514 2849
all 2850
imp 2851 89
imp 2843 2852
imp 2853 89
imp 2854 89
imp 1589 2855
imp 2856 89
imp 2839 2857
imp 2858 89
imp 2838 2859
imp 2860 89
= 282 1
imp 2733 2862
imp 2861 2863
all 2864
all 2865
imp 2866 89
imp 332 2867
imp 2868 89
imp 2869 89
imp 2836 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
spec 2873 1 2750
= 2813 753
imp 2877 89
all 2878
imp 2879 89
+ 758 599
= 17 2881
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
imp 2880 2886
imp 2887 89
imp 2888 89
imp 863 2889
imp 2890 89
imp 2891 89
imp 262 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
+ 2171 1
= 2901 1084
imp 2902 89
all 2903
imp 2904 89
+ 1089 606
= 17 2906
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
imp 2905 2911
imp 2912 89
imp 2913 89
imp 1082 2914
imp 2915 89
imp 2916 89
imp 262 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2834 136
imp 2925 2926
imp 1443 2927
= 1 282
imp 1436 2929
imp 2071 2930
all 2931
imp 2932 89
imp 1306 2933
imp 2934 89
imp 1503 722
imp 1262 2936
imp 2935 2937
all 2938
= 247 599
imp 2940 89
all 2941
imp 2942 89
= 1 599
imp 1436 2944
imp 2847 2945
all 2946
imp 2947 89
imp 2943 2948
imp 2949 89
imp 1079 1332
all 2951
all 2952
imp 2953 1134
imp 2954 89
imp 2955 89
imp 262 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2964 1504
imp 2950 2965
all 2966
all 2967
spec 1509 17 2750
spec 2968 5 2969
spec 2939 127 2970
spec 2928 1 2971
mp 2159 2972 2750
mp 2900 2973 2750
mp 2772 2974 2750
intro 2975
gen 2976
mp 2774 2750 2977
mp 332 2750 2750
imp 2722 2914
imp 2980 89
imp 2981 89
imp 262 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 1232 860
all 2991
all 2992
s 777
+ 2994 1
= 2995 1237
imp 2996 89
all 2997
imp 2998 89
+ 1242 777
= 17 3000
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
imp 2999 3005
imp 3006 89
imp 3007 89
imp 2993 3008
imp 3009 89
imp 3010 89
imp 262 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 2993 1348
imp 3020 89
imp 3021 89
imp 262 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 2862
imp 3019 3031
= 184 810
imp 3033 89
all 3034
imp 3035 89
imp 3036 954
all 3037
all 3038
* 2171 5
s 3040
= 649 3041
imp 3042 89
all 3043
imp 3044 89
* 1 3041
+ 3046 142
= 17 3047
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
imp 3045 3052
imp 3053 89
imp 3054 89
imp 3039 3055
imp 3056 89
imp 3057 89
imp 262 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
= 752 3041
imp 3067 89
all 3068
imp 3069 89
+ 3046 127
= 17 3071
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
imp 3070 3076
imp 3077 89
imp 3078 89
imp 3039 3079
imp 3080 89
imp 3081 89
imp 262 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
imp 3090 119
imp 3066 3091
all 3092
imp 1276 119
imp 1423 3094
all 3095
all 3096
spec 1150 5 2750
spec 3097 17 3098
spec 3093 142 3099
spec 3032 1 3100
imp 1232 302
all 3102
all 3103
imp 3104 3008
imp 3105 89
imp 3106 89
imp 262 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 1235 3008
imp 3116 89
imp 3117 89
imp 262 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 2837 1048
imp 466 2848
imp 1514 3128
all 3129
imp 3130 89
imp 2071 3131
imp 3132 89
imp 3133 89
imp 1514 3134
imp 3135 89
imp 2839 3136
imp 3137 89
imp 3127 3138
imp 3139 89
imp 3140 1437
imp 3126 3141
imp 3036 1332
all 3143
all 3144
imp 3145 3055
imp 3146 89
imp 3147 89
imp 262 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
imp 1555 2929
imp 3156 3157
all 3158
v n11
* 5 3160
s 3161
+ 3162 1
= 3163 288
imp 3164 89
all 3165
imp 3166 89
+ 293 3161
= 142 3168
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
imp 3167 3173
imp 3174 89
imp 281 3175
imp 1079 3176
all 3177
all 3178
imp 3179 1134
imp 3180 89
imp 3181 89
imp 262 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 1555 2944
imp 3190 3191
all 3192
all 3193
imp 207 3194
imp 2935 3195
spec 2357 127 2750
spec 3196 17 3197
mp 1443 3198 2750
= 0 17
= 0 1
imp 3201 89
imp 332 3202
spec 204 0 2750
spec 3203 17 3204
mp 580 3205 2750
refl 17
law 3207
subst 1737 17 0 2750 3208
mp 3200 3206 3209
intro 3210
mp 2054 3199 3211
spec 3159 142 3212
spec 3142 5 3213
mp 2925 3214 2750
mp 2792 3215 2750
refl 5
law 3217
subst 1756 5 127 3216 3218
subst 3115 127 5 3219 2750
mp 2990 3101 3220
mp 2733 3221 2750
intro 3222
intro 3223
gen 3224
gen 3225
mp 2797 2979 3226
intro 3227
mp 2800 2978 3228
intro 3229
mp 2803 2876 3230
intro 3231
intro 3232
mp 2394 2750 2750
intro 3234
intro 3235
mp 2396 2750 3236
intro 3237
dne 3238
mp 2394 3233 3239
intro 3240
intro 2979
intro 3242
mp 2396 2750 3243
intro 3244
dne 3245
mp 332 3241 3246
intro 3247
mp 2397 2750 2750
intro 3249
intro 3250
mp 2399 2750 3251
intro 3252
dne 3253
mp 2397 3248 3254
intro 3255
mp 2220 2750 2750
intro 3257
intro 3258
mp 2399 2750 3259
intro 3260
dne 3261
mp 2220 3256 3262
intro 3263
mp 2400 2750 2750
intro 3265
intro 3266
mp 2402 2750 3267
intro 3268
dne 3269
mp 2400 3264 3270
intro 3271
mp 367 2750 2750
intro 3273
intro 3274
mp 2402 2750 3275
intro 3276
dne 3277
mp 367 3272 3278
intro 3279
mp 2403 3280 2750
mp 2875 2750 3281
intro 3282
gen 3283
mp 2405 2750 3284
intro 3285
dne 3286
intro 3287
mp 2406 2750 2750
intro 3289
intro 3290
mp 2408 2750 3291
intro 3292
dne 3293
mp 2406 3288 3294
intro 3295
mp 219 2750 2750
intro 3297
intro 3298
mp 2408 2750 3299
intro 3300
dne 3301
mp 219 3296 3302
intro 3303
mp 2409 3304 2750
mp 2806 2750 3305
intro 3306
gen 3307
mp 2411 2750 3308
intro 3309
dne 3310
intro 3311
mp 2749 2750 3312
= 2813 2252
imp 3314 89
all 3315
imp 3316 89
+ 2257 599
= 17 3318
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
imp 3317 3323
imp 3324 89
imp 3325 89
imp 2370 3326
imp 3327 89
imp 3328 89
imp 262 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 3337 89
imp 332 3338
imp 3339 89
imp 3340 89
imp 2220 3341
imp 3342 89
imp 3343 89
imp 451 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
imp 367 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
imp 1566 89
all 3356
spec 1558 5 2750
= 2901 2252
imp 3359 89
all 3360
imp 3361 89
+ 2257 606
= 17 3363
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
imp 3362 3368
imp 3369 89
imp 3370 89
imp 2370 3371
imp 3372 89
imp 3373 89
imp 262 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
imp 332 3383
imp 3384 89
imp 3385 89
imp 2220 3386
imp 3387 89
imp 3388 89
imp 1363 3389
imp 3390 89
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
imp 451 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 2733 89
all 3401
spec 922 1 2750
spec 921 5 3403
= 2995 2252
imp 3405 89
all 3406
imp 3407 89
+ 2257 777
= 17 3409
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
imp 3408 3414
imp 3415 89
imp 3416 89
imp 2370 3417
imp 3418 89
imp 3419 89
imp 262 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
imp 332 3429
imp 3430 89
imp 3431 89
imp 2220 3432
imp 3433 89
imp 3434 89
imp 2812 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
imp 1363 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
= 2813 1084
imp 3447 89
all 3448
imp 3449 89
+ 1089 599
= 17 3451
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
imp 3450 3456
imp 3457 89
imp 3458 89
imp 2722 3459
imp 3460 89
imp 3461 89
imp 262 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
imp 3030 2412
imp 447 3471
imp 2159 3472
imp 968 2412
imp 328 3474
imp 1443 3475
all 3476
spec 2417 5 2750
spec 3477 17 3478
spec 3473 127 3479
imp 2337 1579
spec 1658 127 2750
imp 2834 89
all 3483
imp 1503 89
all 3485
imp 3486 89
spec 2622 246 2750
spec 3487 127 3488
spec 196 0 2750
= 143 0
imp 3491 89
all 3492
imp 3493 89
= 1307 5
imp 3495 89
all 3496
imp 3497 89
imp 3498 332
imp 1293 3499
imp 123 332
imp 328 3501
all 3502
spec 140 51 2750
spec 3503 127 3504
spec 3500 0 3505
mp 447 3506 2750
imp 1447 2423
imp 2807 2423
imp 266 1468
all 3510
all 3511
imp 3512 1036
imp 3513 89
imp 3514 89
imp 262 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3523 2821
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 1293 3528
imp 1452 3529
imp 3530 89
imp 3509 3531
imp 3532 89
imp 3533 89
imp 3508 3534
imp 3535 89
imp 1447 937
= 282 0
imp 3538 937
= 319 599
imp 3540 89
all 3541
imp 3542 89
imp 1079 1468
all 3544
all 3545
imp 3546 1098
imp 3547 89
imp 3548 89
imp 262 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
= 8 606
imp 3558 89
all 3559
imp 3560 89
= 2901 1453
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
imp 3561 3566
imp 3567 89
imp 3568 89
imp 3557 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 3543 3574
imp 1452 3575
imp 3576 89
imp 3539 3577
imp 3578 89
imp 3579 89
imp 3537 3580
imp 3581 89
imp 3538 206
imp 1482 3569
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
imp 3543 3588
imp 1452 3589
imp 3590 89
imp 3583 3591
imp 3592 89
imp 3593 89
imp 1448 3594
imp 3595 89
imp 3596 119
imp 3582 3597
= 599 0
imp 3599 937
= 319 606
imp 3601 89
all 3602
imp 3603 89
= 8 777
imp 3605 89
all 3606
imp 3607 89
= 2995 1453
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
imp 3608 3613
imp 3614 89
imp 3615 89
imp 3557 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 3604 3621
imp 1452 3622
imp 3623 89
imp 3600 3624
imp 3625 89
imp 3626 89
imp 3537 3627
imp 3628 89
imp 3599 206
imp 1482 3616
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 3604 3635
imp 1452 3636
imp 3637 89
imp 3630 3638
imp 3639 89
imp 3640 89
imp 1448 3641
imp 3642 89
imp 3643 119
imp 3629 3644
all 3645
imp 3557 2683
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 580 3651
imp 1452 3652
imp 3653 89
imp 1916 3654
imp 3655 89
imp 3656 89
imp 3537 3657
imp 3658 89
imp 2696 119
imp 3659 3660
all 3661
all 3662
spec 2674 246 2750
spec 3663 142 3664
spec 3646 1 3665
spec 3598 0 3666
mp 2834 3667 2750
= 184 1453
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
imp 219 3673
imp 3674 89
imp 3675 89
imp 3523 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
imp 332 3681
imp 1452 3682
imp 3683 89
imp 2425 3684
imp 3685 89
imp 3686 89
imp 3508 3687
imp 3688 89
refl 142
law 3690
subst 2929 142 51 2750 3691
= 7 246
imp 3693 89
all 3694
imp 3695 89
imp 3696 3689
spec 2462 246 2750
spec 3697 51 3698
spec 107 246 2750
mp 1452 3699 3700
subst 3689 51 142 3692 3701
mp 3536 3668 3702
imp 3596 3498
spec 3704 1 2750
mp 2834 3705 2750
subst 3498 1 0 3703 3706
mp 3494 3507 3707
mp 2592 3490 3708
mp 89 2750 3709
intro 3710
gen 3711
mp 3484 3489 3712
intro 3713
dne 3714
intro 3715
mp 2701 3482 3716
spec 3481 5 3717
mp 2719 3718 2750
mp 2220 3480 3719
mp 580 3720 2750
imp 2321 1560
imp 1920 2324
imp 1514 3723
all 3724
imp 3725 89
imp 2063 3726
imp 3727 89
imp 3728 89
imp 931 3729
imp 3730 89
imp 2323 3731
imp 3732 89
imp 3722 3733
imp 3734 89
imp 3030 2793
imp 3735 3736
imp 3036 1020
all 3738
all 3739
imp 3740 3079
imp 3741 89
imp 3742 89
imp 262 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3751 2862
imp 2861 3752
all 3753
spec 3754 5 2750
spec 3737 1 3755
mp 2719 3756 2750
mp 2733 3757 2750
refl 127
law 3759
subst 1437 127 1 3758 3760
subst 3030 1 127 3761 2750
mp 3470 3721 3762
mp 3446 2750 3763
intro 3764
gen 3765
mp 3402 3404 3766
intro 3767
dne 3768
mp 3400 2750 3769
intro 3770
gen 3771
mp 3357 3358 3772
intro 3773
dne 3774
intro 3775
mp 2738 2750 2750
intro 3777
intro 3778
mp 2740 2750 3779
intro 3780
dne 3781
mp 2738 3776 3782
intro 3783
mp 2740 2750 3243
intro 3785
dne 3786
mp 332 3784 3787
intro 3788
mp 2741 2750 2750
intro 3790
intro 3791
mp 2743 2750 3792
intro 3793
dne 3794
mp 2741 3789 3795
intro 3796
mp 2698 2750 2750
intro 3798
intro 3799
mp 2743 2750 3800
intro 3801
dne 3802
mp 2698 3797 3803
intro 3804
mp 2744 3805 2750
mp 3355 2750 3806
intro 3807
gen 3808
mp 2746 2750 3809
intro 3810
dne 3811
intro 3812
mp 2748 3313 3813
intro 3814
gen 3815
intro 3816
imp 2467 89
imp 367 1967
imp 136 3819
spec 229 5 2750
spec 3820 1 3821
spec 926 1 2750
spec 925 5 3823
imp 1311 206
imp 770 1332
all 3826
all 3827
imp 3828 864
imp 3829 89
imp 3830 89
imp 262 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 1372
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 447 3844
imp 1306 3845
imp 3846 89
imp 2751 3847
imp 3848 89
imp 3849 89
imp 3825 3850
imp 3851 89
imp 3852 3844
imp 447 3853
imp 1306 3854
+ 599 1
= 3856 51
imp 3857 89
all 3858
imp 3859 89
imp 3860 206
imp 770 3176
all 3862
all 3863
imp 3864 864
imp 3865 89
imp 3866 89
imp 262 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
= 752 845
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
imp 367 3880
imp 3881 89
imp 3882 89
imp 3875 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 328 3888
imp 2943 3889
imp 3890 89
imp 938 3891
imp 3892 89
imp 3893 89
imp 3861 3894
imp 3895 89
imp 3896 3888
imp 328 3897
imp 2943 3898
all 3899
spec 995 127 2750
spec 3900 17 3901
spec 3855 5 3902
mp 1435 3903 2750
mp 580 3904 2750
mp 2489 3905 2750
= 649 142
imp 3907 89
all 3908
imp 3909 89
spec 196 127 2750
= 1364 17
imp 3912 89
all 3913
imp 3914 89
= 1364 5
imp 3916 89
all 3917
imp 3918 89
imp 123 3919
imp 3915 3920
= 2813 17
imp 3922 89
all 3923
imp 3924 89
= 2813 5
imp 3926 89
all 3927
imp 3928 89
imp 123 3929
imp 3925 3930
all 3931
spec 140 386 2750
spec 3932 1 3933
spec 3921 127 3934
imp 1311 937
imp 1314 937
imp 2953 1098
imp 3938 89
imp 3939 89
imp 262 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 3948 1372
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 447 3953
imp 1306 3954
imp 3955 89
imp 3937 3956
imp 3957 89
imp 3958 89
imp 3936 3959
imp 3960 89
imp 3860 1312
imp 2807 1312
imp 1232 3176
all 3964
all 3965
imp 3966 1348
imp 3967 89
imp 3968 89
imp 262 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
= 2813 845
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
imp 2812 3982
imp 3983 89
imp 3984 89
imp 3977 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
imp 1293 3990
imp 2943 3991
imp 3992 89
imp 3963 3993
imp 3994 89
imp 3995 89
imp 3962 3996
imp 3997 89
= 752 142
imp 3999 89
all 4000
imp 4001 89
imp 1359 3919
imp 4002 4003
imp 3998 4004
imp 1293 4005
imp 2943 4006
= 247 606
imp 4008 89
all 4009
imp 4010 89
+ 606 1
= 4012 51
imp 4013 89
all 4014
imp 4015 89
imp 4016 1314
imp 3538 1314
v n12
* 5 4019
s 4020
+ 4021 1
= 4022 288
imp 4023 89
all 4024
imp 4025 89
+ 293 4020
= 142 4027
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
imp 4026 4032
imp 4033 89
imp 281 4034
imp 3036 4035
all 4036
all 4037
imp 4038 3079
imp 4039 89
imp 4040 89
imp 262 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
= 2901 939
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
imp 3561 4054
imp 4055 89
imp 4056 89
imp 4049 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 3543 4062
imp 4011 4063
imp 4064 89
imp 4018 4065
imp 4066 89
imp 4067 89
imp 4017 4068
imp 4069 89
= 649 17
imp 4071 89
all 4072
imp 4073 89
imp 3875 3929
imp 4074 4075
imp 4070 4076
imp 3543 4077
imp 4011 4078
all 4079
= 247 777
imp 4081 89
all 4082
imp 4083 89
+ 777 1
= 4085 51
imp 4086 89
all 4087
imp 4088 89
imp 4089 1312
imp 3599 1312
v n13
* 5 4092
s 4093
+ 4094 1
= 4095 288
imp 4096 89
all 4097
imp 4098 89
+ 293 4093
= 142 4100
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
imp 4099 4105
imp 4106 89
imp 281 4107
imp 1232 4108
all 4109
all 4110
imp 4111 1348
imp 4112 89
imp 4113 89
imp 262 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
= 2995 1152
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
imp 3608 4127
imp 4128 89
imp 4129 89
imp 4122 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
imp 3604 4135
imp 4084 4136
imp 4137 89
imp 4091 4138
imp 4139 89
imp 4140 89
imp 4090 4141
imp 4142 89
imp 770 4035
all 4144
all 4145
imp 4146 864
imp 4147 89
imp 4148 89
imp 262 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
= 2901 5
imp 4158 89
all 4159
imp 4160 89
imp 4157 4161
imp 1389 4162
imp 4143 4163
imp 3604 4164
imp 4084 4165
all 4166
all 4167
= 247 810
imp 4169 89
all 4170
imp 4171 89
+ 810 1
= 4173 51
imp 4174 89
all 4175
imp 4176 89
imp 4177 1312
v n14
* 5 4179
s 4180
+ 4181 1
= 4182 288
imp 4183 89
all 4184
imp 4185 89
+ 293 4180
= 142 4187
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
imp 4186 4192
imp 4193 89
imp 281 4194
imp 1232 4195
all 4196
all 4197
imp 4198 1348
imp 4199 89
imp 4200 89
imp 262 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
= 1364 1317
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
imp 1363 4214
imp 4215 89
imp 4216 89
imp 4209 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
imp 447 4222
imp 4172 4223
imp 4224 89
imp 1315 4225
imp 4226 89
imp 4227 89
imp 4178 4228
imp 4229 89
imp 770 4108
all 4231
all 4232
imp 4233 864
imp 4234 89
imp 4235 89
imp 262 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4244 1393
imp 1389 4245
imp 4230 4246
imp 447 4247
imp 4172 4248
all 4249
all 4250
all 4251
spec 1402 142 2750
spec 4252 127 4253
spec 4168 5 4254
spec 4080 17 4255
spec 4007 1 4256
mp 1306 4257 2750
mp 447 4258 2750
mp 3961 4259 2750
mp 827 4260 2750
mp 1276 4261 2750
mp 1393 3935 4262
mp 451 4263 2750
mp 3910 3911 4264
intro 4265
mp 2472 2750 2750
intro 4267
intro 4268
mp 2474 2750 4269
intro 4270
dne 4271
mp 2472 4266 4272
intro 4273
mp 451 2750 2750
intro 4275
intro 4276
mp 2474 2750 4277
intro 4278
dne 4279
mp 451 4274 4280
intro 4281
mp 2475 2750 2750
intro 4283
intro 4284
mp 2477 2750 4285
intro 4286
dne 4287
mp 2475 4282 4288
intro 4289
mp 1276 2750 2750
intro 4291
intro 4292
mp 2477 2750 4293
intro 4294
dne 4295
mp 1276 4290 4296
intro 4297
mp 2478 4298 2750
mp 89 2750 4299
intro 4300
gen 4301
mp 2480 3906 4302
intro 4303
dne 4304
intro 4305
mp 1619 3824 4306
mp 123 3822 4307
= 752 5
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
imp 4313 367
spec 926 5 2750
spec 4314 1 4315
spec 3855 1 3902
mp 1435 4317 2750
mp 580 4318 2750
mp 2669 4319 2750
imp 3860 1314
imp 2807 1314
imp 3036 3176
all 4323
all 4324
imp 4325 3079
imp 4326 89
imp 4327 89
imp 262 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 4336 3985
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 1293 4341
imp 2943 4342
imp 4343 89
imp 4322 4344
imp 4345 89
imp 4346 89
imp 4321 4347
imp 4348 89
imp 3948 3919
imp 2502 4350
imp 4349 4351
imp 1293 4352
imp 2943 4353
imp 4016 2807
imp 3538 2807
= 184 1316
imp 4357 89
all 4358
imp 4359 89
imp 4360 4035
all 4361
all 4362
* 2994 5
s 4364
= 752 4365
imp 4366 89
all 4367
imp 4368 89
* 1 4365
+ 4370 127
= 17 4371
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
imp 4369 4376
imp 4377 89
imp 4378 89
imp 4363 4379
imp 4380 89
imp 4381 89
imp 262 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
imp 4390 4057
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 3543 4395
imp 4011 4396
imp 4397 89
imp 4356 4398
imp 4399 89
imp 4400 89
imp 4355 4401
imp 4402 89
imp 3915 4075
imp 4403 4404
imp 3543 4405
imp 4011 4406
all 4407
spec 4168 17 4254
spec 4408 5 4409
spec 4354 1 4410
mp 1306 4411 2750
mp 447 4412 2750
mp 1385 4413 2750
mp 1389 4414 2750
mp 1181 4415 2750
mp 1393 3935 4416
mp 451 4417 2750
mp 3910 3911 4418
intro 4419
mp 2472 4420 4272
intro 4421
mp 451 4422 4280
intro 4423
mp 2657 2750 4285
intro 4425
dne 4426
mp 2475 4424 4427
intro 4428
mp 1181 2750 2750
intro 4430
intro 4431
mp 2657 2750 4432
intro 4433
dne 4434
mp 1181 4429 4435
intro 4436
mp 2658 4437 2750
mp 89 2750 4438
intro 4439
gen 4440
mp 2660 4320 4441
intro 4442
dne 4443
intro 4444
mp 924 4316 4445
mp 219 4308 4446
intro 4447
imp 3200 89
= 2 127
imp 4450 89
all 4451
imp 4452 89
imp 3202 332
imp 112 4454
spec 225 0 2750
spec 4455 17 4456
spec 112 17 2750
mp 4453 4457 4458
refl 0
law 4460
subst 206 0 17 2750 4461
mp 1312 2750 4462
intro 4463
mp 4449 4459 4464
mp 580 4448 4465
intro 4466
imp 3498 89
imp 4468 1960
spec 646 127 2750
spec 4469 51 4470
mp 3818 4471 2750
mp 1435 4467 4472
mp 119 2750 4473
intro 4474
= 319 283
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
imp 1710 4480
imp 4481 89
imp 4482 89
imp 1181 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
imp 2592 4488
imp 1435 4489
imp 4490 89
imp 2625 4491
imp 4492 89
imp 4493 89
imp 2655 4494
imp 4495 89
= 319 1005
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
imp 1710 4501
imp 4502 89
imp 4503 89
imp 3839 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 2592 4509
imp 1306 4510
imp 4511 89
imp 2625 4512
imp 4513 89
imp 4514 89
imp 3825 4515
imp 4516 89
imp 4517 206
spec 2648 127 2750
spec 4518 1 4519
= 184 1005
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
imp 219 4525
imp 4526 89
imp 4527 89
imp 3948 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 332 4533
imp 1306 4534
imp 4535 89
imp 2517 4536
imp 4537 89
imp 4538 89
imp 3936 4539
imp 4540 89
subst 4541 17 0 2750 2750
mp 4496 4520 4542
refl 1
law 4544
subst 1573 1 0 4543 4545
imp 2423 937
imp 1276 4483
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
imp 2592 4552
imp 1435 4553
imp 4554 89
imp 4547 4555
imp 4556 89
imp 4557 89
imp 2468 4558
imp 4559 89
spec 4518 5 4519
imp 206 1312
imp 1359 4528
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 332 4567
imp 1306 4568
imp 4569 89
imp 4562 4570
imp 4571 89
imp 4572 89
imp 1313 4573
imp 4574 89
subst 4575 17 0 2750 2750
mp 4560 4561 4576
subst 1967 0 1 4546 4577
mp 119 2750 4578
intro 4579
mp 2054 4475 4580
intro 4581
dne 4582
mp 119 2750 4583
intro 4584
imp 3852 206
imp 1311 4586
imp 3896 206
imp 3860 4588
all 4589
spec 2653 127 2750
spec 4590 17 4591
spec 4587 1 4592
mp 2467 4593 2750
mp 2669 4594 2750
subst 1573 1 0 4595 4545
spec 4587 5 4592
mp 2467 4597 2750
mp 2489 4598 2750
subst 1967 0 1 4596 4599
mp 119 2750 4600
intro 4601
mp 3818 4585 4602
intro 4603
dne 4604
intro 4605
intro 4606
gen 4607
gen 4608
gen 4609
gen 4610
mp 2675 3817 4611
intro 4612
mp 936 2750 2750
intro 4614
intro 4615
mp 989 2750 4616
intro 4617
dne 4618
mp 935 4619 2750
intro 4620
intro 4621
gen 4622
gen 4623
gen 4624
mp 2654 4613 4625
intro 4626
mp 2643 2750 2750
intro 4628
intro 4629
mp 2645 2750 4630
intro 4631
dne 4632
mp 2625 2750 2750
intro 4634
intro 4635
mp 2642 4633 4636
intro 4637
dne 4638
mp 2423 4639 4461
intro 4640
gen 4641
gen 4642
mp 2649 4627 4643
intro 4644
imp 2422 89
spec 213 1 2750
mp 207 4647 2750
imp 2669 89
all 4649
imp 4650 89
= 752 1005
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
imp 367 4656
imp 4657 89
imp 4658 89
imp 3839 4659
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
imp 328 4664
imp 1306 4665
imp 4666 89
imp 938 4667
imp 4668 89
imp 4669 89
imp 3825 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
subst 1756 5 208 2750 3218
= 2555 1005
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
imp 2553 4681
imp 4682 89
imp 4683 89
imp 3839 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
imp 2549 4689
imp 1306 4690
imp 4691 89
imp 2545 4692
imp 4693 89
imp 4694 89
imp 3825 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
spec 2581 17 2750
imp 935 89
imp 722 89
imp 4703 1920
spec 646 17 2750
spec 4704 51 4705
mp 4702 4706 2750
mp 931 4701 4707
spec 4700 1 4708
subst 4675 208 5 4676 4709
mp 4651 2750 4710
intro 4711
gen 4712
mp 211 4648 4713
intro 4714
dne 4715
mp 2621 2750 4716
intro 4717
spec 2619 0 2750
imp 935 2423
imp 266 954
all 4721
all 4722
imp 4723 1036
imp 4724 89
imp 4725 89
imp 262 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4734 2525
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 332 4739
imp 931 4740
imp 4741 89
imp 2425 4742
imp 4743 89
imp 4744 89
imp 4720 4745
imp 4746 89
subst 1573 1 0 2750 4545
spec 2614 5 2750
subst 4747 0 1 4748 4749
mp 2460 4719 4750
intro 4751
mp 2621 2750 4752
intro 4753
mp 207 4718 4754
intro 4755
dne 4756
mp 2621 2750 4757
intro 4758
imp 935 4747
spec 2617 5 2750
spec 4760 1 4761
mp 2422 4762 2750
mp 2460 4719 4763
intro 4764
mp 2621 2750 4765
intro 4766
mp 4646 4759 4767
intro 4768
dne 4769
gen 4770
gen 4771
mp 2623 4645 4772
intro 4773
intro 4461
mp 2424 2750 4775
mp 2425 2750 4775
spec 196 51 2750
imp 136 1514
imp 931 4779
imp 123 1514
imp 1589 4781
all 4782
spec 140 246 2750
spec 4783 5 4784
spec 4780 51 4785
mp 1589 4786 2750
mp 2422 4787 2750
mp 1447 4778 4788
intro 4789
dne 4790
intro 4791
intro 4792
mp 2454 4777 4793
intro 4794
mp 2457 4776 4795
intro 4796
intro 4797
gen 4798
gen 4799
mp 2618 4774 4800
intro 4801
mp 2587 2750 4775
mp 2588 2750 4775
= 2 0
imp 4805 89
all 4806
imp 4807 89
imp 112 332
imp 2592 4809
spec 3503 0 3504
spec 4810 0 4811
mp 2592 4812 2750
spec 107 0 2750
mp 4808 4813 4814
mp 2592 3490 4815
intro 4816
dne 4817
intro 4818
intro 4819
mp 2608 4804 4820
intro 4821
mp 2611 4803 4822
intro 4823
gen 4824
mp 2615 4802 4825
intro 4826
s 6
= 4828 0
imp 4829 206
= 319 286
imp 4831 89
all 4832
imp 4833 89
= 8 2554
imp 4835 89
all 4836
imp 4837 89
s 2554
+ 4839 1
= 4840 969
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
imp 4838 4845
imp 4846 89
imp 4847 89
imp 968 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4834 4853
imp 931 4854
imp 4855 89
imp 4830 4856
imp 4857 89
imp 4858 89
imp 936 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 2579 4864
all 4865
= 51 0
imp 4867 206
= 319 51
imp 4869 89
all 4870
imp 4871 89
= 247 2207
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
imp 2586 4877
imp 4878 89
imp 4879 89
imp 875 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
imp 4872 4885
imp 1589 4886
imp 4887 89
imp 4868 4888
imp 4889 89
imp 4890 89
imp 2624 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
ind 2579
imp 4867 2423
= 247 2593
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
imp 2586 4903
imp 4904 89
imp 4905 89
imp 1047 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 4872 4911
imp 1514 4912
imp 4913 89
imp 4898 4914
imp 4915 89
imp 4916 89
imp 2587 4917
imp 4918 89
spec 4894 0 2750
spec 2462 1 2750
spec 2461 51 4921
mp 1514 4922 2750
mp 4919 4920 4923
intro 4924
mp 4896 4897 4925
= 286 0
imp 4927 206
= 319 2554
imp 4929 89
all 4930
imp 4931 89
= 8 887
imp 4933 89
all 4934
imp 4935 89
s 887
+ 4937 1
= 4938 283
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
imp 4936 4943
imp 4944 89
imp 4945 89
imp 1181 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 4932 4951
imp 1435 4952
imp 4953 89
imp 4928 4954
imp 4955 89
imp 4956 89
imp 2655 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
= 319 386
imp 4963 89
all 4964
imp 4965 89
= 183 0
imp 4967 206
= 8 648
imp 4969 89
all 4970
imp 4971 89
+ 887 1
= 4973 283
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
imp 4972 4978
imp 4979 89
imp 4980 89
imp 1181 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
imp 4966 4986
imp 1435 4987
imp 4988 89
imp 4968 4989
imp 4990 89
imp 4991 89
imp 2655 4992
imp 4993 89
imp 4994 4986
imp 4966 4995
imp 1435 4996
imp 4672 4664
imp 328 4998
imp 1306 4999
all 5000
spec 995 17 2750
spec 5001 6 5002
spec 4997 1 5003
mp 931 5004 2750
spec 323 5 2750
mp 2549 5005 5006
mp 2576 5007 2750
= 2554 0
imp 5009 206
= 319 887
imp 5011 89
all 5012
imp 5013 89
= 8 2179
imp 5015 89
all 5016
imp 5017 89
s 2179
+ 5019 1
= 5020 1005
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
imp 5018 5025
imp 5026 89
imp 5027 89
imp 3839 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 5014 5033
imp 1306 5034
imp 5035 89
imp 5010 5036
imp 5037 89
imp 5038 89
imp 3825 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 2467 2544
imp 4927 2544
imp 2175 1167
all 5047
all 5048
imp 5049 2195
imp 5050 89
imp 5051 89
imp 262 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
all 5058
imp 5059 89
imp 5060 4946
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 4932 5065
imp 1435 5066
imp 5067 89
imp 5046 5068
imp 5069 89
imp 5070 89
imp 5045 5071
imp 5072 89
spec 5042 6 2750
imp 1311 4967
imp 206 4967
= 184 2994
imp 5077 89
all 5078
imp 5079 89
imp 5080 1332
all 5081
all 5082
s 876
* 5084 5
s 5085
= 752 5086
imp 5087 89
all 5088
imp 5089 89
* 1 5086
+ 5091 127
= 17 5092
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
imp 5090 5097
imp 5098 89
imp 5099 89
imp 5083 5100
imp 5101 89
imp 5102 89
imp 262 5103
imp 5104 89
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
all 5109
imp 5110 89
imp 5111 4528
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 332 5116
imp 1306 5117
imp 5118 89
imp 5076 5119
imp 5120 89
imp 5121 89
imp 5075 5122
imp 5123 89
+ 969 1
= 5125 2554
imp 5126 89
all 5127
imp 5128 89
+ 2081 1
= 5130 5
imp 5131 89
all 5132
imp 5133 89
= 8 2081
imp 5135 89
all 5136
imp 5137 89
= 969 1
imp 5138 5139
imp 5134 5140
spec 229 1110 2750
spec 5141 286 5142
= 4938 5
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
imp 5148 4936
spec 926 286 2750
spec 5149 1110 5150
mp 4845 5151 2750
mp 5129 5143 5152
mp 2559 5153 2750
imp 880 954
all 5155
all 5156
* 127 599
s 5158
+ 5159 1
= 5160 889
imp 5161 89
all 5162
imp 5163 89
+ 894 5158
= 17 5165
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
imp 5164 5170
imp 5171 89
imp 5172 89
imp 5157 5173
imp 5174 89
imp 5175 89
imp 262 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
imp 5060 5124
imp 1306 5185
imp 3860 937
imp 3179 1098
imp 5188 89
imp 5189 89
imp 262 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
= 184 845
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
imp 219 5203
imp 5204 89
imp 5205 89
imp 5198 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
imp 332 5211
imp 2943 5212
imp 5213 89
imp 2517 5214
imp 5215 89
imp 5216 89
imp 5187 5217
imp 5218 89
imp 3839 5219
imp 2943 5220
all 5221
spec 2542 127 2750
spec 5222 6 5223
spec 5186 1110 5224
mp 1435 5225 2750
* 127 606
s 5227
+ 5228 1
= 5229 2181
imp 5230 89
all 5231
imp 5232 89
+ 2186 5227
= 17 5234
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
imp 5233 5239
imp 5240 89
imp 5241 89
imp 5049 5242
imp 5243 89
imp 5244 89
imp 262 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 1276 5253
imp 880 1332
all 5255
all 5256
* 127 777
s 5258
+ 5259 1
= 5260 889
imp 5261 89
all 5262
imp 5263 89
+ 894 5258
= 17 5265
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
imp 5264 5270
imp 5271 89
imp 5272 89
imp 5257 5273
imp 5274 89
imp 5275 89
imp 262 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 3839 5284
all 5285
spec 917 127 2750
spec 5286 5 5287
spec 5254 1 5288
mp 968 5289 2750
mp 5184 5226 5290
subst 5124 1110 286 5154 5291
mp 5073 5074 5292
intro 5293
mp 5044 2750 5294
intro 5295
imp 4927 937
imp 1276 4946
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 4932 5302
imp 1435 5303
imp 5304 89
imp 5297 5305
imp 5306 89
imp 5307 89
imp 2468 5308
imp 5309 89
spec 5042 5 2750
imp 5009 1312
imp 1359 5028
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5014 5317
imp 1306 5318
imp 5319 89
imp 5312 5320
imp 5321 89
imp 5322 89
imp 1313 5323
imp 5324 89
imp 4942 5325
imp 4936 5326
imp 1276 5327
imp 5014 5328
imp 1306 5329
= 319 2179
imp 5331 89
all 5332
imp 5333 89
= 887 0
imp 5335 937
= 8 5084
imp 5337 89
all 5338
imp 5339 89
s 5084
+ 5341 1
= 5342 845
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
imp 5340 5347
imp 5348 89
imp 5349 89
imp 5198 5350
imp 5351 89
imp 5352 89
all 5353
imp 5354 89
imp 5334 5355
imp 2943 5356
imp 5357 89
imp 5336 5358
imp 5359 89
imp 5360 89
imp 5187 5361
imp 5362 89
imp 5024 5363
imp 5018 5364
imp 3839 5365
imp 5334 5366
imp 2943 5367
all 5368
imp 4016 937
imp 1079 4035
all 5371
all 5372
imp 5373 1098
imp 5374 89
imp 5375 89
imp 262 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
= 649 939
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
imp 451 5389
imp 5390 89
imp 5391 89
imp 5384 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 580 5397
imp 4011 5398
imp 5399 89
imp 1916 5400
imp 5401 89
imp 5402 89
imp 5370 5403
imp 5404 89
imp 3879 5405
imp 367 5406
imp 3875 5407
imp 580 5408
imp 4011 5409
all 5410
all 5411
spec 2497 127 2750
spec 5412 286 5413
spec 5369 5 5414
spec 5330 1 5415
mp 1435 5416 2750
spec 323 183 2750
mp 4932 5417 5418
mp 968 5419 2750
= 752 2554
imp 5421 89
all 5422
imp 5423 89
= 25 648
imp 5425 89
all 5426
imp 5427 89
imp 1393 123
imp 5428 5429
spec 140 1 2750
spec 139 183 5431
spec 5430 286 5432
mp 2553 5433 2750
spec 117 183 2750
mp 5424 5434 5435
mp 4838 5420 5436
mp 4844 5437 2750
mp 5310 5311 5438
intro 5439
mp 5044 2750 5440
intro 5441
mp 4845 5296 5442
intro 5443
dne 5444
intro 5445
mp 2559 2750 2750
intro 5447
intro 5448
mp 2561 2750 5449
intro 5450
dne 5451
mp 2559 5446 5452
intro 5453
mp 2553 2750 2750
intro 5455
intro 5456
mp 2561 2750 5457
intro 5458
dne 5459
mp 2553 5454 5460
intro 5461
mp 2562 2750 2750
intro 5463
intro 5464
mp 2564 2750 5465
intro 5466
dne 5467
mp 2562 5462 5468
intro 5469
mp 968 2750 2750
intro 5471
intro 5472
mp 2564 2750 5473
intro 5474
dne 5475
mp 968 5470 5476
intro 5477
mp 2565 5478 2750
mp 5044 2750 5479
intro 5480
gen 5481
mp 2567 5008 5482
intro 5483
dne 5484
mp 4962 2750 5485
intro 5486
gen 5487
mp 2578 2750 5488
intro 5489
dne 5490
intro 5491
gen 5492
mp 4866 4926 5493
intro 5494
gen 5495
mp 2582 4827 5496
intro 5497
= 7 2207
imp 5499 89
all 5500
imp 5501 89
imp 2467 1312
imp 937 1312
imp 1235 1348
imp 5505 89
imp 5506 89
imp 262 5507
imp 5508 89
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
= 752 283
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
imp 367 5520
imp 5521 89
imp 5522 89
imp 5515 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
imp 328 5528
imp 1435 5529
imp 5530 89
imp 5504 5531
imp 5532 89
imp 5533 89
imp 5503 5534
imp 5535 89
imp 2521 5536
imp 219 5537
imp 1109 5538
imp 328 5539
imp 1435 5540
= 649 1005
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
imp 451 5546
imp 5547 89
imp 5548 89
imp 3948 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
imp 580 5554
imp 1306 5555
imp 5556 89
imp 1916 5557
imp 5558 89
imp 5559 89
imp 3936 5560
imp 5561 89
imp 5519 5562
imp 367 5563
imp 1181 5564
imp 580 5565
imp 1306 5566
all 5567
= 649 845
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
imp 451 5573
imp 5574 89
imp 5575 89
imp 5198 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 580 5581
imp 2943 5582
imp 5583 89
imp 1916 5584
imp 5585 89
imp 5586 89
imp 5187 5587
imp 5588 89
imp 4655 5589
imp 367 5590
imp 3839 5591
imp 580 5592
imp 2943 5593
all 5594
all 5595
spec 2497 17 2750
spec 5596 1 5597
spec 5568 5 5598
spec 5541 1 5599
mp 931 5600 2750
imp 1109 332
imp 1181 332
all 5603
spec 1288 17 2750
= 319 246
imp 5606 89
all 5607
imp 5608 89
imp 1514 332
imp 5609 5610
spec 3503 246 3504
spec 5611 17 5612
spec 117 51 2750
mp 5609 5613 5614
mp 931 5615 2750
mp 580 5605 5616
spec 5604 5 5617
spec 5602 1 5618
mp 875 5619 2750
mp 332 5601 5620
mp 875 5621 2750
spec 107 1 2750
mp 107 5622 5623
+ 249 1
= 5625 2207
imp 5626 89
all 5627
imp 5628 89
= 7 249
imp 5630 89
all 5631
imp 5632 89
* 51 17
s 5634
= 184 5635
imp 5636 89
all 5637
imp 5638 89
+ 5635 1
= 5640 5
imp 5641 89
all 5642
imp 5643 89
imp 5644 201
imp 5639 5645
* 1 17
imp 123 4312
imp 1389 5648
all 5649
s 55
spec 140 208 2750
spec 5650 5651 5652
spec 5646 5647 5653
= 208 5651
= 6 1
imp 5656 201
spec 125 208 2750
spec 5657 5651 5658
= 1 249
= 249 1
+ 1 51
spec 15 1 2750
spec 14 51 5663
+ 5 51
= 1 5665
= 5665 1
+ 1 0
s 5668
+ 5 0
s 5670
= 5671 208
add0 1
law 5673
refl 5669
law 5675
subst 5672 5668 1 5674 5676
addS 1 0
law 5678
subst 5667 5669 208 5677 5679
refl 5662
law 5681
subst 5666 5662 208 5680 5682
= 249 208
spec 56 1 2750
refl 5651
law 5686
subst 5684 55 1 5685 5687
subst 5661 208 5662 5683 5688
subst 5661 5662 319 5664 5689
subst 5660 5651 319 5690 5687
subst 5656 5662 319 5664 5683
subst 5656 319 5651 5691 5692
mp 5655 5659 5693
mp 5633 5654 5694
+ 163 1
= 5696 2207
imp 5697 89
all 5698
imp 5699 89
= 5625 163
imp 5701 89
all 5702
imp 5703 89
= 5640 161
imp 5705 89
all 5706
imp 5707 89
= 162 5
imp 5709 89
all 5710
imp 5711 89
imp 5712 5644
imp 5708 5713
* 51 127
s 5715
+ 5716 1
= 5717 17
imp 5718 89
all 5719
imp 5720 89
= 5717 5
imp 5722 89
all 5723
imp 5724 89
imp 123 5725
imp 5721 5726
all 5727
spec 140 5651 2750
spec 5728 70 5729
spec 5714 5647 5730
= 5640 1856
imp 5732 89
all 5733
imp 5734 89
imp 123 5735
imp 328 5736
imp 1435 5737
= 5640 1823
imp 5739 89
all 5740
imp 5741 89
imp 123 5742
imp 328 5743
imp 1306 5744
all 5745
= 5640 163
imp 5747 89
all 5748
imp 5749 89
imp 123 5750
imp 328 5751
imp 931 5752
all 5753
all 5754
spec 2514 51 2750
spec 5755 17 5756
spec 5746 1 5757
spec 5738 1 5758
mp 931 5759 2750
mp 332 5760 5620
mp 107 5761 5623
mp 5704 5731 5762
= 70 5647
= 163 1
imp 5765 5712
spec 125 70 2750
spec 5766 5647 5767
= 341 1110
spec 66 17 2750
spec 5769 1 5770
mp 5764 5768 5771
mp 5700 5763 5772
mp 5629 5695 5773
mp 5502 5624 5774
intro 5775
intro 5776
gen 5777
gen 5778
gen 5779
mp 2543 5498 5780
intro 5781
* 648 17
+ 5783 1
= 5784 163
imp 5785 89
all 5786
imp 5787 89
= 2504 5783
imp 5789 89
all 5790
imp 5791 89
* 650 127
= 1192 5793
imp 5794 89
all 5795
imp 5796 89
+ 5793 1
= 5798 5
imp 5799 89
all 5800
imp 5801 89
= 1192 5
imp 5803 89
all 5804
imp 5805 89
imp 5802 5806
imp 5797 5807
* 599 142
s 5809
+ 5810 1
= 5811 17
imp 5812 89
all 5813
imp 5814 89
= 5811 5
imp 5816 89
all 5817
imp 5818 89
imp 123 5819
imp 5815 5820
all 5821
s 163
spec 140 5823 2750
spec 5822 2251 5824
spec 5808 70 5825
+ 161 51
+ 5827 1
= 5828 5783
imp 5829 89
all 5830
imp 5831 89
= 2504 5827
imp 5833 89
all 5834
imp 5835 89
+ 1190 51
= 1192 5837
imp 5838 89
all 5839
imp 5840 89
+ 5837 1
= 5842 5
imp 5843 89
all 5844
imp 5845 89
imp 5846 5806
imp 5841 5847
+ 163 51
spec 5822 5849 5824
spec 5848 2251 5850
= 5823 5849
= 2503 1
imp 5853 5806
spec 125 5823 2750
spec 5854 5849 5855
+ 51 2207
= 1 5827
= 5827 1
+ 2207 51
+ 2086 1
+ 1 2086
= 5861 5862
spec 15 2207 2750
spec 5863 51 5864
= 5827 5662
* 1 142
= 1858 5867
spec 66 127 2750
spec 5868 5 5869
refl 5849
law 5871
subst 5866 163 2207 5870 5872
subst 5859 5860 5857 5865 5873
subst 5858 5849 5857 5874 5872
s 2207
+ 2086 51
= 1 5877
= 5877 1
+ 2207 0
s 5880
+ 2086 0
s 5882
= 5883 208
add0 2207
law 5885
refl 5881
law 5887
subst 5884 5880 2207 5886 5888
addS 2207 0
law 5890
subst 5879 5881 5876 5889 5891
refl 5860
law 5893
subst 5878 5860 5876 5892 5894
= 2503 208
refl 5823
law 5897
subst 5896 163 2207 5870 5898
subst 5853 5876 5860 5895 5899
subst 5853 5860 5857 5865 5900
subst 5853 5857 5849 5875 5901
mp 5852 5856 5902
mp 5836 5851 5903
+ 161 17
+ 5905 1
= 5906 5783
imp 5907 89
all 5908
imp 5909 89
= 5828 5905
imp 5911 89
all 5912
imp 5913 89
+ 1190 127
= 5842 5915
imp 5916 89
all 5917
imp 5918 89
+ 5915 1
= 5920 5
imp 5921 89
all 5922
imp 5923 89
imp 5924 5846
imp 5919 5925
+ 5809 51
+ 5927 1
= 5928 17
imp 5929 89
all 5930
imp 5931 89
= 5928 5
imp 5933 89
all 5934
imp 5935 89
imp 123 5936
imp 5932 5937
all 5938
+ 163 5
spec 140 5849 2750
spec 5939 5940 5941
spec 5926 2251 5942
= 162 161
imp 5944 89
all 5945
imp 5946 89
+ 1190 1
= 5948 1190
imp 5949 89
all 5950
imp 5951 89
+ 1190 5
= 5842 5953
imp 5954 89
all 5955
imp 5956 89
imp 332 5957
imp 5952 5958
+ 5809 1
= 5960 5809
imp 5961 89
all 5962
imp 5963 89
+ 5809 17
+ 5965 1
+ 5809 5
= 5966 5967
imp 5968 89
all 5969
imp 5970 89
imp 123 5971
imp 5964 5972
all 5973
* 606 282
+ 5975 1
= 5976 127
imp 5977 89
all 5978
imp 5979 89
+ 5975 17
+ 5981 1
= 5982 150
imp 5983 89
all 5984
imp 5985 89
imp 123 5986
imp 5980 5987
all 5988
all 5989
spec 159 163 2750
spec 5990 163 5991
spec 5974 51 5992
spec 5959 5 5993
spec 107 163 2750
mp 5947 5994 5995
mp 328 5996 2750
mp 5914 5943 5997
= 5940 2251
= 5905 1
imp 6000 5924
spec 125 5940 2750
spec 6001 2251 6002
+ 5 2207
= 1 5783
= 5783 1
+ 51 127
* 6007 5
+ 51 142
* 6009 17
= 6010 1
+ 248 163
+ 5634 161
= 6013 1
+ 5 163
+ 17 161
= 6016 25
refl 6015
law 6018
subst 6017 163 2207 5870 6019
+ 1 161
= 6013 6021
spec 56 5 2750
refl 6012
law 6024
subst 6022 248 5 6023 6025
subst 6014 6015 6004 6020 6026
* 6009 1
+ 55 1858
= 6028 6029
+ 51 5
* 6031 1
+ 55 59
= 6032 6033
all 6034
spec 80 51 2750
spec 6035 127 6036
spec 6030 5 6037
subst 6011 6012 6004 6027 6038
= 5783 5647
= 648 1
+ 127 51
+ 1 142
= 143 6043
spec 15 127 2750
spec 6044 51 6045
+ 142 51
= 1 6047
= 6047 1
+ 127 0
s 6050
+ 142 0
s 6052
= 6053 208
add0 127
law 6055
refl 6051
law 6057
subst 6054 6050 127 6056 6058
addS 127 0
law 6060
subst 6049 6051 386 6059 6061
refl 6042
law 6063
subst 6048 6042 386 6062 6064
subst 6041 6042 6007 6046 6065
refl 2251
law 6067
subst 6040 386 6007 6066 6068
subst 6006 6008 6004 6039 6069
subst 6005 2251 6004 6070 6068
+ 2207 5
spec 5863 5 5864
= 5905 42
refl 5940
law 6075
subst 6074 163 2207 5870 6076
subst 6000 6072 6004 6073 6077
subst 6000 6004 2251 6071 6078
mp 5999 6003 6079
mp 5910 5998 6080
mp 5832 5904 6081
mp 5792 5826 6082
= 1364 142
imp 6084 89
all 6085
imp 6086 89
= 5798 1856
imp 6088 89
all 6089
imp 6090 89
imp 136 6091
imp 6087 6092
= 2813 282
imp 6094 89
all 6095
imp 6096 89
* 876 17
+ 6098 1
= 6099 1823
imp 6100 89
all 6101
imp 6102 89
imp 123 6103
imp 6097 6104
all 6105
= 2901 127
imp 6107 89
all 6108
imp 6109 89
* 2171 17
+ 6111 1
= 6112 163
imp 6113 89
all 6114
imp 6115 89
imp 123 6116
imp 6110 6117
all 6118
all 6119
spec 172 386 2750
spec 6120 17 6121
spec 6106 5 6122
spec 6093 1 6123
mp 2502 6124 2750
mp 123 6125 2750
mp 5788 6083 6126
intro 6127
intro 6128
intro 6129
gen 6130
gen 6131
gen 6132
gen 6133
mp 2515 5782 6134
intro 6135
imp 3498 1514
imp 1306 6137
spec 4783 127 4784
spec 6138 51 6139
mp 1435 6140 2750
mp 2467 6141 2750
mp 1447 4778 6142
intro 6143
dne 6144
intro 6145
mp 2468 2750 6146
= 128 0
imp 6148 89
all 6149
imp 6150 89
imp 722 332
imp 447 6152
spec 3503 17 3504
spec 6153 0 6154
mp 580 6155 2750
imp 2734 722
spec 125 17 2750
spec 6157 0 6158
mp 1312 6159 2750
mp 6151 6156 6160
mp 2592 3490 6161
intro 6162
dne 6163
intro 6164
mp 1916 2750 6165
spec 2479 1 2750
mp 973 3273 2750
intro 6168
mp 976 5471 6169
intro 6170
mp 979 6167 6171
intro 6172
intro 6173
intro 6174
mp 2483 6166 6175
intro 6176
mp 2486 6147 6177
intro 6178
intro 6179
intro 6180
intro 6181
intro 6182
intro 6183
gen 6184
gen 6185
gen 6186
gen 6187
mp 2498 6136 6188
intro 6189
imp 1023 306
imp 6191 89
imp 6192 89
imp 262 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
= 7 5634
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
imp 332 6206
imp 6207 89
imp 6208 89
imp 6201 6209
imp 6210 89
spec 2450 51 2750
spec 317 5 2750
mp 6201 2750 6213
= 1 5634
refl 248
law 6216
subst 6215 248 5 6023 6217
subst 201 5 248 6218 2750
mp 6205 2979 6219
intro 6220
mp 6208 6214 6221
intro 6222
mp 6211 6212 6223
intro 6224
intro 6225
intro 6226
mp 2454 4777 6227
intro 6228
mp 2457 4776 6229
intro 6230
intro 6231
gen 6232
gen 6233
mp 2463 6190 6234
intro 6235
imp 598 954
all 6237
all 6238
= 649 2252
imp 6240 89
all 6241
imp 6242 89
+ 2257 142
= 17 6244
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
imp 6243 6249
imp 6250 89
imp 6251 89
imp 6239 6252
imp 6253 89
imp 6254 89
imp 262 6255
imp 6256 89
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
imp 332 6264
imp 6265 89
imp 6266 89
imp 1443 6267
imp 6268 89
imp 6269 89
imp 219 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
imp 136 6276
imp 6277 89
spec 2410 17 2750
= 128 436
imp 6280 89
all 6281
imp 6282 89
= 143 1951
imp 6284 89
all 6285
imp 6286 89
+ 1951 1
= 6288 5
imp 6289 89
all 6290
imp 6291 89
imp 6292 722
imp 6287 6293
= 1307 17
imp 6295 89
all 6296
imp 6297 89
imp 123 3498
imp 6298 6299
all 6300
spec 140 17 2750
spec 6301 69 6302
spec 6294 1 6303
* 127 51
+ 6305 1
= 6306 436
imp 6307 89
all 6308
imp 6309 89
= 128 6305
imp 6311 89
all 6312
imp 6313 89
* 142 51
= 143 6315
imp 6316 89
all 6317
imp 6318 89
+ 6315 1
= 6320 5
imp 6321 89
all 6322
imp 6323 89
imp 6324 722
imp 6319 6325
* 17 51
spec 6301 6327 6302
spec 6326 69 6328
= 17 6327
spec 6157 6327 6158
= 1 6305
spec 53 17 2750
refl 6327
law 6334
subst 6332 6327 17 6333 6335
mp 6330 6331 6336
mp 6314 6329 6337
= 1921 436
imp 6339 89
all 6340
imp 6341 89
= 6320 1951
imp 6343 89
all 6344
imp 6345 89
imp 6292 6324
imp 6346 6347
* 282 51
+ 6349 1
= 6350 17
imp 6351 89
all 6352
imp 6353 89
= 6350 5
imp 6355 89
all 6356
imp 6357 89
imp 123 6358
imp 6354 6359
all 6360
spec 140 6327 2750
spec 6361 69 6362
spec 6348 69 6363
= 128 127
imp 6365 89
all 6366
imp 6367 89
= 143 142
imp 6369 89
all 6370
imp 6371 89
= 6320 1856
imp 6373 89
all 6374
imp 6375 89
imp 332 6376
imp 6372 6377
= 1307 282
imp 6379 89
all 6380
imp 6381 89
* 282 17
+ 6383 1
= 6384 1823
imp 6385 89
all 6386
imp 6387 89
imp 123 6388
imp 6382 6389
all 6390
= 3856 127
imp 6392 89
all 6393
imp 6394 89
* 599 17
+ 6396 1
= 6397 163
imp 6398 89
all 6399
imp 6400 89
imp 123 6401
imp 6395 6402
all 6403
all 6404
spec 172 17 2750
spec 6405 17 6406
spec 6391 51 6407
spec 6378 5 6408
spec 107 17 2750
mp 6368 6409 6410
mp 328 6411 2750
mp 6310 6364 6412
= 69 69
= 436 1
imp 6415 6292
spec 125 69 2750
spec 6416 69 6417
refl 69
law 6419
mp 6414 6418 6420
mp 6342 6413 6421
mp 6310 6338 6422
mp 6283 6304 6423
imp 1109 6292
= 6384 5
imp 6426 89
all 6427
imp 6428 89
imp 1181 6429
all 6430
spec 2366 17 2750
= 51 17
= 51 1
imp 6434 89
imp 1514 6435
spec 204 51 2750
spec 6436 17 6437
mp 931 2750 2750
intro 6439
intro 6440
mp 2158 2750 6441
intro 6442
dne 6443
mp 931 6438 6444
subst 1737 17 51 2750 3208
mp 6433 6445 6446
intro 6447
mp 1562 6432 6448
spec 6431 5 6449
spec 6425 1 6450
mp 875 6451 2750
mp 2362 6424 6452
mp 136 2750 6453
imp 328 919
imp 6455 89
imp 6456 89
imp 2159 6457
imp 6458 89
imp 6459 89
imp 123 6460
imp 6461 89
spec 6273 5 2750
= 25 436
imp 6464 89
all 6465
imp 6466 89
= 128 1951
imp 6468 89
all 6469
imp 6470 89
imp 6292 136
imp 6471 6472
= 143 17
imp 6474 89
all 6475
imp 6476 89
imp 123 722
imp 6477 6478
all 6479
spec 140 5 2750
spec 6480 69 6481
spec 6473 1 6482
+ 5634 1
= 6484 436
imp 6485 89
all 6486
imp 6487 89
= 25 5634
imp 6489 89
all 6490
imp 6491 89
= 128 5715
imp 6493 89
all 6494
imp 6495 89
+ 5715 1
= 6497 5
imp 6498 89
all 6499
imp 6500 89
imp 6501 136
imp 6496 6502
spec 6480 248 6481
spec 6503 69 6504
= 5 248
imp 1967 136
spec 125 5 2750
spec 6507 248 6508
mp 6506 6509 6218
mp 6492 6505 6510
= 6497 1951
imp 6512 89
all 6513
imp 6514 89
imp 6292 6501
imp 6515 6516
* 51 142
+ 6518 1
= 6519 17
imp 6520 89
all 6521
imp 6522 89
= 6519 5
imp 6524 89
all 6525
imp 6526 89
imp 123 6527
imp 6523 6528
all 6529
spec 140 248 2750
spec 6530 69 6531
spec 6517 69 6532
= 25 17
imp 6534 89
all 6535
imp 6536 89
= 6497 1856
imp 6538 89
all 6539
imp 6540 89
imp 136 6541
imp 447 6542
= 6484 1823
imp 6544 89
all 6545
imp 6546 89
imp 123 6547
imp 1293 6548
all 6549
= 6484 163
imp 6551 89
all 6552
imp 6553 89
imp 123 6554
imp 580 6555
all 6556
all 6557
spec 172 51 2750
spec 6558 17 6559
spec 6550 5 6560
spec 6543 5 6561
mp 931 5615 6444
mp 580 6562 6563
spec 107 5 2750
mp 6537 6564 6565
mp 6488 6533 6566
mp 6342 6567 6421
mp 6488 6511 6568
mp 6467 6483 6569
mp 2362 6570 6452
mp 123 2750 6571
mp 2159 2750 2750
mp 328 2750 2750
mp 875 6574 2750
intro 6575
mp 6456 6573 6576
intro 6577
mp 6459 6572 6578
intro 6579
mp 6462 6463 6580
intro 6581
mp 6275 6454 6582
intro 6583
mp 6278 6279 6584
intro 6585
intro 6586
intro 6587
intro 6588
gen 6589
gen 6590
gen 6591
mp 2418 6236 6592
intro 6593
* 127 183
+ 6595 1
= 6596 5
imp 6597 89
all 6598
imp 6599 89
imp 1075 6600
all 6601
imp 2364 6602
all 6603
* 17 0
+ 6605 1
= 6606 5
imp 6607 89
all 6608
imp 6609 89
imp 1047 6610
all 6611
ind 2364
= 6606 0
imp 6614 89
all 6615
imp 6616 89
* 127 0
+ 6618 1
= 6619 0
imp 6620 89
all 6621
imp 6622 89
= 6619 5
imp 6624 89
all 6625
imp 6626 89
imp 112 6627
imp 6623 6628
* 142 0
+ 6630 1
= 6631 17
imp 6632 89
all 6633
imp 6634 89
= 6631 5
imp 6636 89
all 6637
imp 6638 89
imp 123 6639
imp 6635 6640
all 6641
* 5 0
spec 140 6643 2750
spec 6642 0 6644
spec 6629 1 6645
= 6643 0
= 6605 1
imp 6648 6627
spec 125 6643 2750
spec 6649 0 6650
mul0 5
law 6652
mp 6647 6651 6653
mp 6617 6646 6654
= 2 17
imp 6656 89
all 6657
imp 6658 89
imp 123 112
imp 6659 6660
all 6661
spec 140 0 2750
spec 6662 1 6663
spec 6661 1 6664
spec 112 1 2750
mp 112 6665 6666
= 1 1
spec 125 1 2750
spec 124 1 6669
mp 6668 6670 4545
mp 107 6667 6671
mp 112 6655 6672
intro 6673
gen 6674
mp 6612 6613 6675
= 5 5867
imp 6677 89
imp 5515 6678
imp 6679 89
imp 6680 89
all 6681
imp 6682 89
imp 2206 6683
imp 880 1167
all 6685
all 6686
imp 6687 1064
imp 6688 89
imp 6689 89
imp 262 6690
imp 6691 89
imp 6692 89
all 6693
imp 6694 89
imp 6695 89
all 6696
imp 6697 89
* 1 282
= 5 6699
imp 6700 89
imp 3948 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
imp 6698 6706
all 6707
spec 1120 17 2750
spec 6708 5 6709
spec 6684 1 6710
mp 1075 6711 2750
* 142 386
+ 6713 1
= 6714 17
imp 6715 89
all 6716
imp 6717 89
+ 1951 142
+ 6719 1
= 6720 17
imp 6721 89
all 6722
imp 6723 89
= 6714 6719
imp 6725 89
all 6726
imp 6727 89
* 282 648
+ 6729 1
* 282 142
+ 6731 282
= 6730 6732
imp 6733 89
all 6734
imp 6735 89
+ 6732 1
= 6737 5
imp 6738 89
all 6739
imp 6740 89
= 6730 5
imp 6742 89
all 6743
imp 6744 89
imp 6741 6745
imp 6736 6746
* 599 650
+ 6748 1
= 6749 17
imp 6750 89
all 6751
imp 6752 89
= 6749 5
imp 6754 89
all 6755
imp 6756 89
imp 123 6757
imp 6753 6758
all 6759
+ 436 127
spec 140 6595 2750
spec 6760 6761 6762
spec 6747 5 6763
= 6595 6761
= 6713 1
imp 6766 6745
spec 125 6595 2750
spec 6767 6761 6768
+ 2091 127
= 1 6719
= 6719 6043
spec 5868 17 5869
refl 6761
law 6774
subst 6772 436 2091 6773 6775
subst 6771 6761 6770 6776 6775
+ 51 17
* 127 6778
* 142 6007
= 6780 1
+ 127 2091
spec 6044 2091 6045
+ 6305 436
+ 6315 1951
= 6785 1
+ 127 436
+ 142 1951
= 6788 143
refl 6787
law 6790
subst 6789 436 2091 6773 6791
+ 1 1951
= 6785 6793
spec 53 127 2750
refl 6784
law 6796
subst 6794 6305 127 6795 6797
subst 6786 6787 6782 6792 6798
* 142 319
+ 6315 1858
= 6800 6801
* 282 8
+ 1823 1825
= 6803 6804
all 6805
spec 74 127 2750
spec 6806 51 6807
spec 6802 17 6808
subst 6781 6784 6782 6799 6809
subst 6781 6782 6770 6783 6810
= 6713 1858
= 386 1
+ 17 51
+ 1 127
= 128 6815
spec 15 17 2750
spec 6816 51 6817
= 1 6042
= 6042 1
+ 17 0
s 6821
= 6051 208
add0 17
law 6824
refl 6822
law 6826
subst 6823 6821 17 6825 6827
addS 17 0
law 6829
subst 6820 6822 183 6828 6830
refl 6814
law 6832
subst 6819 6814 183 6831 6833
subst 6813 6814 6778 6818 6834
refl 6595
law 6836
subst 6812 183 6778 6835 6837
subst 6766 6779 6770 6811 6838
subst 6766 6770 6761 6777 6839
mp 6765 6769 6840
mp 6728 6764 6841
= 5125 17
imp 6843 89
all 6844
imp 6845 89
= 6720 969
imp 6847 89
all 6848
imp 6849 89
= 6737 2081
imp 6851 89
all 6852
imp 6853 89
imp 5134 6741
imp 6854 6855
* 599 282
+ 6857 599
+ 6858 1
= 6859 17
imp 6860 89
all 6861
imp 6862 89
= 6859 5
imp 6864 89
all 6865
imp 6866 89
imp 123 6867
imp 6863 6868
all 6869
spec 140 6761 2750
spec 6870 1110 6871
spec 6856 5 6872
+ 5 5
+ 6874 1
= 6875 969
imp 6876 89
all 6877
imp 6878 89
= 6720 6874
imp 6880 89
all 6881
imp 6882 89
+ 17 17
= 6737 6884
imp 6885 89
all 6886
imp 6887 89
+ 6884 1
= 6889 5
imp 6890 89
all 6891
imp 6892 89
imp 6893 6741
imp 6888 6894
+ 1 1
spec 6870 6896 6871
spec 6895 1110 6897
+ 6731 1
= 6899 17
imp 6900 89
all 6901
imp 6902 89
= 6737 18
imp 6904 89
all 6905
imp 6906 89
imp 3498 6907
imp 6903 6908
+ 6857 1
= 6910 127
imp 6911 89
all 6912
imp 6913 89
+ 6857 17
+ 6915 1
= 6916 150
imp 6917 89
all 6918
imp 6919 89
imp 123 6920
imp 6914 6921
all 6922
* 606 599
+ 6924 1
= 6925 127
imp 6926 89
all 6927
imp 6928 89
+ 6924 17
+ 6930 1
= 6931 150
imp 6932 89
all 6933
imp 6934 89
imp 123 6935
imp 6929 6936
all 6937
all 6938
spec 159 436 2750
spec 6939 1 6940
spec 6923 127 6941
spec 6909 1 6942
= 6899 5
imp 6944 89
all 6945
imp 6946 89
imp 5515 6947
spec 6948 1 2750
mp 1109 6949 2750
mp 6292 6943 6950
= 1307 6731
imp 6952 89
all 6953
imp 6954 89
imp 6947 3498
imp 6955 6956
= 3856 17
imp 6958 89
all 6959
imp 6960 89
= 3856 5
imp 6962 89
all 6963
imp 6964 89
imp 123 6965
imp 6961 6966
all 6967
spec 140 127 2750
spec 6968 436 6969
spec 6957 1 6970
= 1307 6349
imp 6972 89
all 6973
imp 6974 89
imp 6358 3498
imp 6975 6976
spec 6968 6305 6969
spec 6977 436 6978
= 127 6305
imp 2793 3498
spec 125 127 2750
spec 6981 6305 6982
= 1 6315
refl 6305
law 6985
subst 6984 6305 127 6795 6986
mp 6980 6983 6987
mp 6319 6979 6988
= 6288 1951
imp 6990 89
all 6991
imp 6992 89
= 6350 6731
imp 6994 89
all 6995
imp 6996 89
imp 6947 6358
imp 6997 6998
* 599 51
+ 7000 1
= 7001 17
imp 7002 89
all 7003
imp 7004 89
= 7001 5
imp 7006 89
all 7007
imp 7008 89
imp 123 7009
imp 7005 7010
all 7011
spec 140 6305 2750
spec 7012 436 7013
spec 6999 436 7014
= 6350 1823
imp 7016 89
all 7017
imp 7018 89
imp 332 7019
imp 6382 7020
= 3856 599
imp 7022 89
all 7023
imp 7024 89
* 599 5
= 6397 7026
imp 7027 89
all 7028
imp 7029 89
imp 123 7030
imp 7025 7031
all 7032
= 4012 127
imp 7034 89
all 7035
imp 7036 89
* 606 17
+ 7038 1
= 7039 163
imp 7040 89
all 7041
imp 7042 89
imp 123 7043
imp 7037 7044
all 7045
all 7046
spec 172 127 2750
spec 7047 127 7048
spec 7033 51 7049
spec 7021 17 7050
spec 107 127 2750
mp 6372 7051 7052
mp 580 7053 4465
mp 6346 7015 7054
= 436 436
= 1951 1
imp 7057 6947
spec 125 436 2750
spec 7058 436 7059
refl 436
law 7061
mp 7056 7060 7062
mp 6993 7055 7063
mp 6346 6989 7064
mp 6287 6971 7065
mp 6292 7066 6950
mp 722 6951 7067
mp 6883 6898 7068
+ 1453 1
= 7070 969
imp 7071 89
all 7072
imp 7073 89
= 6875 1453
imp 7075 89
all 7076
imp 7077 89
* 17 246
= 6889 7079
imp 7080 89
all 7081
imp 7082 89
+ 7079 1
= 7084 5
imp 7085 89
all 7086
imp 7087 89
imp 7088 6893
imp 7083 7089
+ 127 127
+ 7091 1
= 7092 17
imp 7093 89
all 7094
imp 7095 89
= 7092 5
imp 7097 89
all 7098
imp 7099 89
imp 123 7100
imp 7096 7101
all 7102
* 1 246
spec 140 6896 2750
spec 7103 7104 7105
spec 7090 1110 7106
= 6896 7104
= 6874 1
imp 7109 6893
spec 125 6896 2750
spec 7110 7104 7111
= 1 1453
= 1453 1
+ 51 51
* 1 7115
* 5 7115
= 7117 1
+ 52 52
+ 2232 2232
= 7120 1
+ 1 52
+ 5 2232
= 7123 8
spec 53 1 2750
refl 7122
law 7126
subst 7124 52 1 7125 7127
+ 1 2232
= 7120 7129
refl 7119
law 7131
subst 7130 52 1 7125 7132
subst 7121 7122 6896 7128 7133
* 5 319
+ 2232 59
= 7135 7136
spec 74 1 2750
spec 73 51 7138
spec 7137 51 7139
subst 7118 7119 6896 7134 7140
= 1453 59
= 1 7115
= 7115 1
+ 51 0
s 7145
= 7146 208
add0 51
law 7148
refl 7146
law 7150
subst 7147 7145 51 7149 7151
addS 51 0
law 7153
subst 7144 7146 246 7152 7154
refl 7115
law 7156
subst 7143 7115 246 7155 7157
refl 7104
law 7159
subst 7142 246 7115 7158 7160
subst 7114 7116 6896 7141 7161
subst 7113 7104 6896 7162 7160
mp 7108 7112 7163
mp 7078 7107 7164
= 5125 969
imp 7166 89
all 7167
imp 7168 89
= 7084 2081
imp 7170 89
all 7171
imp 7172 89
imp 5134 7088
imp 7173 7174
* 127 246
+ 7176 1
= 7177 17
imp 7178 89
all 7179
imp 7180 89
= 7177 5
imp 7182 89
all 7183
imp 7184 89
imp 123 7185
imp 7181 7186
all 7187
spec 140 7104 2750
spec 7188 1110 7189
spec 7175 1110 7190
= 7084 69
imp 7192 89
all 7193
imp 7194 89
imp 1514 7195
imp 6537 7196
= 1921 163
imp 7198 89
all 7199
imp 7200 89
imp 123 7201
imp 6368 7202
all 7203
spec 172 1 2750
spec 171 1 7205
spec 7204 246 7206
spec 7197 127 7207
mp 107 7208 5623
= 51 127
imp 7210 89
imp 6435 1514
imp 332 7212
spec 225 51 2750
spec 7213 127 7214
= 0 127
imp 7216 89
= 2 142
imp 7218 89
all 7219
imp 7220 89
spec 4455 127 4456
spec 112 127 2750
mp 7221 7222 7223
subst 206 0 127 2750 4461
mp 1314 2750 7225
intro 7226
mp 7217 7224 7227
mp 447 7215 7228
refl 51
law 7230
subst 1048 51 127 2750 7231
mp 2699 2750 7232
intro 7233
mp 7211 7229 7234
mp 1435 7209 7235
mp 7074 7191 7236
= 1110 1110
imp 5139 5134
spec 125 1110 2750
spec 7239 1110 7240
refl 1110
law 7242
mp 7238 7241 7243
mp 7169 7237 7244
mp 7074 7165 7245
mp 6879 7069 7246
mp 6850 6873 7247
= 1110 5
spec 7239 5 7240
subst 1756 5 1110 2750 3218
mp 7249 7250 7251
mp 6846 7248 7252
mp 6724 6842 7253
intro 7254
mp 1111 2750 2750
intro 7256
intro 7257
mp 1113 2750 7258
intro 7259
dne 7260
mp 1111 7255 7261
intro 7262
mp 1109 2750 2750
intro 7264
intro 7265
mp 1113 2750 7266
intro 7267
dne 7268
mp 1109 7263 7269
intro 7270
mp 1114 7271 2750
mp 6718 2750 7272
intro 7273
gen 7274
mp 1116 6712 7275
intro 7276
dne 7277
mp 6600 2750 7278
intro 7279
* 142 6
+ 7281 1
= 7282 17
imp 7283 89
all 7284
imp 7285 89
subst 1756 5 0 2750 3218
= 6327 1
= 6305 1
imp 7289 6324
spec 125 6327 2750
spec 7290 1 7291
imp 1666 860
all 7293
all 7294
= 1364 1671
imp 7296 89
all 7297
imp 7298 89
+ 1676 282
= 17 7300
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
imp 7299 7305
imp 7306 89
imp 7307 89
imp 7295 7308
imp 7309 89
imp 7310 89
imp 262 7311
imp 7312 89
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
all 7317
imp 7318 89
imp 7295 1685
imp 7320 89
imp 7321 89
imp 262 7322
imp 7323 89
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
imp 1666 954
all 7331
all 7332
= 649 1671
imp 7334 89
all 7335
imp 7336 89
+ 1676 142
= 17 7338
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
imp 7337 7343
imp 7344 89
imp 7345 89
imp 7333 7346
imp 7347 89
imp 7348 89
imp 262 7349
imp 7350 89
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
imp 7333 1685
imp 7358 89
imp 7359 89
imp 262 7360
imp 7361 89
imp 7362 89
all 7363
imp 7364 89
imp 7365 89
all 7366
imp 7367 89
imp 7368 119
imp 7357 7369
imp 1666 1167
all 7371
all 7372
imp 7373 7346
imp 7374 89
imp 7375 89
imp 262 7376
imp 7377 89
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
imp 7373 1685
imp 7385 89
imp 7386 89
imp 262 7387
imp 7388 89
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
all 7393
imp 7394 89
imp 7395 119
imp 7384 7396
all 7397
imp 3948 119
imp 2964 7399
all 7400
all 7401
spec 1150 17 2750
spec 7402 51 7403
spec 7398 1 7404
spec 7370 17 7405
= 208 51
subst 7407 0 5 7287 7231
subst 6263 6 51 7408 2750
mp 7330 7406 7409
spec 1696 17 2750
mp 7319 7410 7411
subst 1573 1 17 7412 4545
subst 7289 17 1 7413 6333
mp 7288 7292 7414
subst 7286 0 5 7287 7415
mp 6600 2750 7416
intro 7417
mp 1614 7280 7418
intro 7419
dne 7420
mp 6600 2750 7421
intro 7422
* 5 386
+ 7424 1
= 7425 17
imp 7426 89
all 7427
imp 7428 89
* 0 183
+ 7430 1
= 7431 0
imp 7432 89
all 7433
imp 7434 89
* 0 386
+ 7436 1
= 7437 0
imp 7438 89
all 7439
imp 7440 89
= 7437 5
imp 7442 89
all 7443
imp 7444 89
imp 112 7445
imp 7441 7446
* 0 648
+ 7448 1
= 7449 17
imp 7450 89
all 7451
imp 7452 89
= 7449 5
imp 7454 89
all 7455
imp 7456 89
imp 123 7457
imp 7453 7458
all 7459
* 0 6
spec 140 7461 2750
spec 7460 0 7462
spec 7447 1 7463
= 7461 0
= 7430 1
imp 7466 7445
spec 125 7461 2750
spec 7467 0 7468
* 0 6031
spec 49 6031 2750
= 7430 48
= 183 1
= 25 42
spec 15 5 2750
spec 7474 51 7475
= 1 6814
= 6814 1
= 6822 208
add0 5
law 7480
refl 5671
law 7482
subst 7479 5670 5 7481 7483
addS 5 0
law 7485
subst 7478 5671 6 7484 7486
refl 5665
law 7488
subst 7477 5665 6 7487 7489
subst 7473 5665 6031 7476 7490
refl 7461
law 7492
subst 7472 6 6031 7491 7493
subst 7466 7470 0 7471 7494
mp 7465 7469 7495
mp 7435 7464 7496
mp 112 7497 6672
subst 7429 0 17 3209 7498
mp 6600 2750 7499
intro 7500
mp 2054 7423 7501
intro 7502
dne 7503
intro 7504
gen 7505
intro 7506
gen 7507
mp 6604 6676 7508
intro 7509
gen 7510
mp 2367 6594 7511
intro 7512
imp 2337 89
all 7514
spec 1558 127 2750
= 5 142
imp 3140 2929
spec 2349 142 2750
mp 2935 7519 2750
spec 7518 1 7520
mp 2337 7521 2750
= 2813 3041
imp 7523 89
all 7524
imp 7525 89
+ 3046 599
= 17 7527
imp 7528 89
all 7529
imp 7530 89
imp 7531 89
imp 7526 7532
imp 7533 89
imp 7534 89
imp 3145 7535
imp 7536 89
imp 7537 89
imp 262 7538
imp 7539 89
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
all 7544
imp 7545 89
imp 2699 1560
imp 1920 2706
imp 1514 7548
all 7549
imp 7550 89
imp 2067 7551
imp 7552 89
imp 7553 89
imp 931 7554
imp 7555 89
imp 2701 7556
imp 7557 89
imp 7547 7558
imp 7559 89
imp 3140 1967
imp 7560 7561
imp 7546 7562
imp 4360 3176
all 7564
all 7565
= 2901 4365
imp 7567 89
all 7568
imp 7569 89
+ 4370 606
= 17 7571
imp 7572 89
all 7573
imp 7574 89
imp 7575 89
imp 7570 7576
imp 7577 89
imp 7578 89
imp 7566 7579
imp 7580 89
imp 7581 89
imp 262 7582
imp 7583 89
imp 7584 89
all 7585
imp 7586 89
imp 7587 89
all 7588
imp 7589 89
= 599 51
imp 7591 1048
imp 7591 89
= 59 777
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
imp 466 7598
imp 1514 7599
all 7600
imp 7601 89
imp 2847 7602
imp 7603 89
imp 7604 89
imp 1514 7605
imp 7606 89
imp 7593 7607
imp 7608 89
imp 7592 7609
imp 7610 89
imp 7611 119
imp 2792 7612
imp 7590 7613
all 7614
= 184 3160
imp 7616 89
all 7617
imp 7618 89
imp 7619 4035
all 7620
all 7621
s 810
* 7623 5
s 7624
= 1364 7625
imp 7626 89
all 7627
imp 7628 89
* 1 7625
+ 7630 282
= 17 7631
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
imp 7629 7636
imp 7637 89
imp 7638 89
imp 7622 7639
imp 7640 89
imp 7641 89
imp 262 7642
imp 7643 89
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
all 7648
imp 7649 89
= 606 51
imp 7651 1048
imp 7651 89
= 59 810
imp 7654 89
all 7655
imp 7656 89
imp 7657 89
imp 466 7658
imp 1514 7659
all 7660
imp 7661 89
imp 7597 7662
imp 7663 89
imp 7664 89
imp 1514 7665
imp 7666 89
imp 7653 7667
imp 7668 89
imp 7652 7669
imp 7670 89
imp 7671 119
imp 2320 7672
imp 7650 7673
all 7674
all 7675
imp 1314 89
imp 4111 2291
imp 7678 89
imp 7679 89
imp 262 7680
imp 7681 89
imp 7682 89
all 7683
imp 7684 89
imp 7685 89
all 7686
imp 7687 89
= 777 51
imp 7689 1048
imp 7689 89
= 59 1316
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
imp 466 7696
imp 1514 7697
all 7698
imp 7699 89
imp 7657 7700
imp 7701 89
imp 7702 89
imp 1514 7703
imp 7704 89
imp 7691 7705
imp 7706 89
imp 7690 7707
imp 7708 89
imp 7709 119
imp 2320 7710
imp 7688 7711
all 7712
all 7713
all 7714
imp 207 7715
spec 2345 142 2750
spec 7716 127 7717
mp 7677 7718 2750
spec 7676 17 7719
spec 7615 5 7720
spec 7563 1 7721
mp 2302 7722 2750
mp 2320 7723 2750
mp 2337 7724 2750
subst 1967 1 142 7522 7725
mp 7517 2750 7726
intro 7727
gen 7728
mp 7515 7516 7729
intro 7730
dne 7731
intro 7732
intro 7733
gen 7734
gen 7735
intro 7736
intro 7737
gen 7738
gen 7739
mp 2358 7513 7740
intro 7741
spec 229 1 2750
spec 228 5 7743
imp 1566 367
= 70 17
imp 7746 89
all 7747
imp 7748 89
imp 2699 1048
imp 466 2706
imp 1514 7751
all 7752
imp 7753 89
imp 584 7754
imp 7755 89
imp 7756 89
imp 1514 7757
imp 7758 89
imp 2701 7759
imp 7760 89
imp 7750 7761
imp 7762 89
imp 7763 219
all 7764
imp 503 7765
imp 1514 7766
spec 1571 5 2750
spec 7767 5 7768
mp 1589 2750 2750
intro 7770
intro 7771
mp 2219 2750 7772
intro 7773
dne 7774
mp 1589 7769 7775
spec 92 5 2750
mp 7749 7776 7777
spec 7745 1 7778
mp 1555 7779 2750
mp 219 7744 7780
spec 1593 1 2750
spec 1592 5 7782
imp 1566 503
spec 1661 5 2750
spec 7784 1 7785
mp 1555 7786 2750
mp 371 7783 7787
mp 1552 2750 2750
intro 7789
intro 7790
mp 1554 2750 7791
intro 7792
dne 7793
subst 1514 5 51 2750 7775
mp 1447 4778 7795
intro 7796
mp 1551 7794 7797
mp 1514 2750 2750
intro 7799
intro 7800
mp 1523 7798 7801
intro 7802
dne 7803
mp 1514 7788 7804
mp 466 7805 2750
mp 2220 7806 2750
intro 7807
mp 1619 3824 7808
mp 123 7781 7809
intro 7810
gen 7811
intro 7812
gen 7813
mp 2350 7742 7814
intro 7815
imp 2337 219
all 7817
imp 584 7818
imp 1514 7819
spec 1571 17 2750
spec 7820 1 7821
imp 3140 1579
spec 1658 142 2750
mp 2323 7824 2750
spec 7823 1 7825
mp 2337 7826 2750
mp 1578 7827 7801
intro 7828
dne 7829
mp 1514 7822 7830
= 1825 127
imp 7832 89
all 7833
imp 7834 89
* 599 1
= 7836 5
imp 7837 89
all 7838
imp 7839 89
imp 7840 1000
imp 2843 7841
spec 1651 1 2750
spec 1650 142 7843
spec 7842 17 7844
imp 3140 2071
spec 1661 142 2750
spec 7846 1 7847
mp 2337 7848 2750
mp 455 7845 7849
= 2901 1671
imp 7851 89
all 7852
imp 7853 89
+ 1676 606
= 17 7855
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
imp 7854 7860
imp 7861 89
imp 7862 89
imp 7373 7863
imp 7864 89
imp 7865 89
imp 262 7866
imp 7867 89
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
all 7872
imp 7873 89
imp 1666 1332
all 7875
all 7876
= 2995 1671
imp 7878 89
all 7879
imp 7880 89
+ 1676 777
= 17 7882
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
imp 7881 7887
imp 7888 89
imp 7889 89
imp 7877 7890
imp 7891 89
imp 7892 89
imp 262 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 3145 3079
imp 7902 89
imp 7903 89
imp 262 7904
imp 7905 89
imp 7906 89
all 7907
imp 7908 89
imp 7909 89
all 7910
imp 7911 89
imp 7912 7840
imp 7901 7913
imp 1293 7914
imp 1666 3176
all 7916
all 7917
imp 7918 7346
imp 7919 89
imp 7920 89
imp 262 7921
imp 7922 89
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
all 7927
imp 7928 89
imp 7566 4379
imp 7930 89
imp 7931 89
imp 262 7932
imp 7933 89
imp 7934 89
all 7935
imp 7936 89
imp 7937 89
all 7938
imp 7939 89
imp 7940 1000
imp 7929 7941
imp 3543 7942
all 7943
imp 1666 4035
all 7945
all 7946
imp 7947 7346
imp 7948 89
imp 7949 89
imp 262 7950
imp 7951 89
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
all 7956
imp 7957 89
imp 5384 1000
imp 7958 7959
imp 580 7960
all 7961
all 7962
imp 4111 1251
imp 7964 89
imp 7965 89
imp 262 7966
imp 7967 89
imp 7968 89
all 7969
imp 7970 89
imp 7971 89
all 7972
imp 7973 89
imp 1079 4108
all 7975
all 7976
imp 7977 1098
imp 7978 89
imp 7979 89
imp 262 7980
imp 7981 89
imp 7982 89
all 7983
imp 7984 89
imp 7985 89
all 7986
imp 7987 89
imp 7988 1000
imp 7974 7989
imp 147 7990
all 7991
all 7992
all 7993
spec 1283 142 2750
spec 7994 51 7995
spec 7963 127 7996
spec 7944 142 7997
spec 7915 17 7998
mp 447 7999 7228
spec 1696 142 2750
mp 7874 8000 8001
mp 2302 8002 2750
mp 7835 7850 8003
mp 503 7831 8004
spec 7764 5 8005
mp 2320 8006 2750
mp 123 3822 8007
imp 3140 367
imp 7611 219
all 8010
imp 2071 8011
imp 1514 8012
spec 1571 142 2750
spec 8013 5 8014
imp 7763 1579
spec 1658 17 2750
= 1825 51
imp 8018 89
all 8019
imp 8020 89
spec 1706 142 2750
subst 7840 17 51 2750 8003
mp 8021 8022 8023
mp 2321 2750 8024
intro 8025
mp 1562 8017 8026
spec 8016 5 8027
mp 2320 8028 2750
mp 2219 8029 7772
intro 8030
dne 8031
mp 1589 8015 8032
= 341 599
imp 8034 89
all 8035
imp 8036 89
imp 1647 8037
imp 7912 8038
= 1858 606
imp 8040 89
all 8041
imp 8042 89
imp 2224 8043
imp 3875 8044
all 8045
= 1825 5
imp 8047 89
all 8048
imp 8049 89
imp 8050 7835
imp 875 8051
all 8052
all 8053
imp 2159 8054
spec 2230 5 2750
spec 8055 142 8056
mp 2220 8057 8029
spec 8046 127 8058
spec 8039 17 8059
mp 2302 8060 2750
imp 7763 584
spec 1661 17 2750
spec 8062 5 8063
mp 2320 8064 2750
mp 2307 8061 8065
mp 2779 8033 8066
spec 8009 1 8067
mp 2337 8068 2750
mp 219 8008 8069
mp 119 2750 8070
intro 8071
mp 2303 2750 2750
intro 8073
intro 8074
mp 2319 2750 8075
intro 8076
dne 8077
imp 1232 2247
all 8079
all 8080
= 247 1237
imp 8082 89
all 8083
imp 8084 89
+ 1242 51
= 17 8086
imp 8087 89
all 8088
imp 8089 89
imp 8090 89
imp 8085 8091
imp 8092 89
imp 8093 89
imp 8081 8094
imp 8095 89
imp 8096 89
imp 262 8097
imp 8098 89
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
all 8103
imp 8104 89
imp 8081 2291
imp 8106 89
imp 8107 89
imp 262 8108
imp 8109 89
imp 8110 89
all 8111
imp 8112 89
imp 8113 89
all 8114
imp 8115 89
imp 3036 2247
all 8117
all 8118
imp 8119 7535
imp 8120 89
imp 8121 89
imp 262 8122
imp 8123 89
imp 8124 89
all 8125
imp 8126 89
imp 8127 89
all 8128
imp 8129 89
imp 8119 3079
imp 8131 89
imp 8132 89
imp 262 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
imp 8141 2734
imp 8130 8142
imp 4360 2247
all 8144
all 8145
= 649 4365
imp 8147 89
all 8148
imp 8149 89
+ 4370 142
= 17 8151
imp 8152 89
all 8153
imp 8154 89
imp 8155 89
imp 8150 8156
imp 8157 89
imp 8158 89
imp 8146 8159
imp 8160 89
imp 8161 89
imp 262 8162
imp 8163 89
imp 8164 89
all 8165
imp 8166 89
imp 8167 89
all 8168
imp 8169 89
imp 8146 4379
imp 8171 89
imp 8172 89
imp 262 8173
imp 8174 89
imp 8175 89
all 8176
imp 8177 89
imp 8178 89
all 8179
imp 8180 89
imp 8181 119
imp 8170 8182
all 8183
imp 1079 2247
all 8185
all 8186
imp 8187 1134
imp 8188 89
imp 8189 89
imp 262 8190
imp 8191 89
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
all 8196
imp 8197 89
imp 8187 1098
imp 8199 89
imp 8200 89
imp 262 8201
imp 8202 89
imp 8203 89
all 8204
imp 8205 89
imp 8206 89
all 8207
imp 8208 89
imp 8209 119
imp 8198 8210
all 8211
all 8212
spec 1150 51 2750
spec 8213 127 8214
spec 8184 17 8215
spec 8143 51 8216
imp 3036 302
all 8218
all 8219
imp 8220 7535
imp 8221 89
imp 8222 89
imp 262 8223
imp 8224 89
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
all 8229
imp 8230 89
subst 8231 142 51 2750 2750
mp 8116 8217 8232
spec 2277 127 2750
mp 8105 8233 8234
mp 1560 8078 8235
subst 1756 5 51 8236 3218
mp 2322 2750 2750
intro 8238
intro 8239
mp 2336 2750 8240
intro 8241
dne 8242
mp 2321 8243 2750
subst 119 51 5 8237 8244
subst 1573 1 5 8245 4545
mp 119 2750 8246
intro 8247
mp 2323 8072 8248
intro 8249
dne 8250
intro 8251
intro 8252
intro 8253
gen 8254
gen 8255
gen 8256
intro 8257
gen 8258
gen 8259
mp 2346 7816 8260
intro 8261
= 184 650
imp 8263 89
all 8264
imp 8265 89
imp 8266 2247
all 8267
all 8268
* 2554 5
s 8270
= 247 8271
imp 8272 89
all 8273
imp 8274 89
* 1 8271
+ 8276 51
= 17 8277
imp 8278 89
all 8279
imp 8280 89
imp 8281 89
imp 8275 8282
imp 8283 89
imp 8284 89
imp 8269 8285
imp 8286 89
imp 8287 89
imp 262 8288
imp 8289 89
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
all 8294
imp 8295 89
imp 2277 8296
all 8297
imp 266 2247
all 8299
all 8300
imp 8301 306
imp 8302 89
imp 8303 89
imp 262 8304
imp 8305 89
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
all 8310
imp 8311 89
ind 2277
spec 317 51 2750
mp 8312 8313 8314
imp 880 2247
all 8316
all 8317
imp 8318 1064
imp 8319 89
imp 8320 89
imp 262 8321
imp 8322 89
imp 8323 89
all 8324
imp 8325 89
imp 8326 89
all 8327
imp 8328 89
* 51 51
spec 56 51 2750
imp 770 2247
all 8332
all 8333
imp 8334 864
imp 8335 89
imp 8336 89
imp 262 8337
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
s 6305
+ 8346 1
= 8347 889
imp 8348 89
all 8349
imp 8350 89
+ 894 6305
= 17 8352
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
imp 8351 8357
imp 8358 89
imp 8359 89
imp 8318 8360
imp 8361 89
imp 8362 89
imp 262 8363
imp 8364 89
imp 8365 89
all 8366
imp 8367 89
imp 8368 89
all 8369
imp 8370 89
imp 8345 8371
all 8372
spec 917 51 2750
spec 8373 1 8374
spec 8372 51 8375
mp 2277 8376 2750
subst 8329 8330 51 8331 8377
intro 8378
gen 8379
mp 8298 8315 8380
mp 2278 8262 8381
intro 8382
imp 1075 2225
all 8384
imp 2227 8385
all 8386
imp 1647 345
imp 1047 8388
all 8389
ind 2227
subst 1514 17 51 2750 6444
mp 1447 4778 8392
intro 8393
= 341 51
imp 8395 89
all 8396
imp 8397 89
spec 1706 17 2750
imp 2439 1048
spec 1050 5 2750
spec 8400 1 8401
mp 1047 8402 2750
subst 2224 1 51 8403 2750
mp 8398 8399 8404
mp 1560 8394 8405
intro 8406
dne 8407
intro 8408
intro 8409
gen 8410
mp 8390 8391 8411
imp 1109 89
all 8413
imp 1181 89
all 8415
imp 8416 89
spec 922 17 2750
spec 8417 5 8418
= 1825 142
imp 8420 89
all 8421
imp 8422 89
imp 8423 89
imp 8050 89
= 1825 969
imp 8426 89
all 8427
imp 8428 89
imp 8425 8423
imp 8429 8430
imp 8430 8429
imp 8432 89
imp 8431 8433
= 7836 69
imp 8435 89
all 8436
imp 8437 89
= 7836 17
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
imp 8443 7840
imp 8438 8444
imp 8444 8438
imp 8446 89
imp 8445 8447
imp 8448 89
imp 2950 8449
= 1 606
imp 1436 8451
imp 7597 8452
all 8453
imp 8454 89
imp 4011 8455
imp 8456 89
* 606 1
= 8458 69
imp 8459 89
all 8460
imp 8461 89
= 8458 17
imp 8463 89
all 8464
imp 8465 89
imp 8466 89
= 8458 5
imp 8468 89
all 8469
imp 8470 89
imp 8467 8471
imp 8462 8472
imp 8472 8462
imp 8474 89
imp 8473 8475
imp 8476 89
imp 8457 8477
all 8478
spec 2169 142 2750
spec 8479 1 8480
spec 8450 127 8481
mp 2935 8482 2750
mp 8431 2750 2750
intro 8484
intro 8485
mp 8434 8483 8486
intro 8487
dne 8488
= 649 2181
imp 8490 89
all 8491
imp 8492 89
+ 2186 142
= 17 8494
imp 8495 89
all 8496
imp 8497 89
imp 8498 89
imp 8493 8499
imp 8500 89
imp 8501 89
imp 2178 8502
imp 8503 89
imp 8504 89
imp 262 8505
imp 8506 89
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
all 8511
imp 8512 89
imp 5080 1167
all 8514
all 8515
imp 8516 5100
imp 8517 89
imp 8518 89
imp 262 8519
imp 8520 89
imp 8521 89
all 8522
imp 8523 89
imp 8524 89
all 8525
imp 8526 89
= 1 969
imp 8527 8528
imp 1262 8529
= 184 7623
imp 8531 89
all 8532
imp 8533 89
imp 8534 1332
all 8535
all 8536
s 2171
* 8538 5
s 8539
= 752 8540
imp 8541 89
all 8542
imp 8543 89
* 1 8540
+ 8545 127
= 17 8546
imp 8547 89
all 8548
imp 8549 89
imp 8550 89
imp 8544 8551
imp 8552 89
imp 8553 89
imp 8537 8554
imp 8555 89
imp 8556 89
imp 262 8557
imp 8558 89
imp 8559 89
all 8560
imp 8561 89
imp 8562 89
all 8563
imp 8564 89
= 1 283
imp 8565 8566
imp 3156 8567
all 8568
imp 2175 3176
all 8570
all 8571
imp 8572 2195
imp 8573 89
imp 8574 89
imp 262 8575
imp 8576 89
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
all 8581
imp 8582 89
= 1 1005
imp 8583 8584
imp 3190 8585
all 8586
all 8587
spec 2213 127 2750
spec 8588 17 8589
spec 8569 1 8590
spec 8530 5 8591
mp 1109 8592 2750
mp 8513 8593 2750
subst 7840 5 1110 8594 2750
mp 8429 8489 8595
= 7836 282
imp 8597 89
all 8598
imp 8599 89
imp 7840 8600
imp 5515 8601
spec 8602 1 2750
mp 1109 8603 2750
mp 8050 8604 2750
mp 8423 2750 8605
intro 8606
mp 8425 8596 8607
mp 8423 2750 8608
intro 8609
mp 8423 2750 2750
intro 8611
mp 8424 8610 8612
intro 8613
dne 8614
mp 8423 2750 8615
intro 8616
gen 8617
mp 8414 8419 8618
intro 8619
dne 8620
intro 8621
intro 8622
gen 8623
intro 8624
gen 8625
mp 8387 8412 8626
intro 8627
gen 8628
gen 8629
mp 2231 8383 8630
intro 8631
* 142 599
s 8633
+ 8634 1
= 8635 2181
imp 8636 89
all 8637
imp 8638 89
+ 2186 8633
= 17 8640
imp 8641 89
all 8642
imp 8643 89
imp 8644 89
imp 8639 8645
imp 8646 89
imp 8647 89
imp 2178 8648
imp 8649 89
imp 8650 89
imp 262 8651
imp 8652 89
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
all 8657
imp 8658 89
= 649 5086
imp 8660 89
all 8661
imp 8662 89
+ 5091 142
= 17 8664
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
imp 8663 8669
imp 8670 89
imp 8671 89
imp 8516 8672
imp 8673 89
imp 8674 89
imp 262 8675
imp 8676 89
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
all 8681
imp 8682 89
imp 8527 119
imp 8683 8684
= 649 8540
imp 8686 89
all 8687
imp 8688 89
+ 8545 142
= 17 8690
imp 8691 89
all 8692
imp 8693 89
imp 8694 89
imp 8689 8695
imp 8696 89
imp 8697 89
imp 8537 8698
imp 8699 89
imp 8700 89
imp 262 8701
imp 8702 89
imp 8703 89
all 8704
imp 8705 89
imp 8706 89
all 8707
imp 8708 89
imp 8565 119
imp 8709 8710
all 8711
imp 5198 119
imp 3190 8713
all 8714
all 8715
spec 1150 127 2750
spec 8716 183 8717
spec 8712 1 8718
spec 8685 2207 8719
mp 2206 8720 2750
= 5229 5086
imp 8722 89
all 8723
imp 8724 89
+ 5091 5227
= 17 8726
imp 8727 89
all 8728
imp 8729 89
imp 8730 89
imp 8725 8731
imp 8732 89
imp 8733 89
imp 8516 8734
imp 8735 89
imp 8736 89
imp 262 8737
imp 8738 89
imp 8739 89
all 8740
imp 8741 89
imp 8742 89
all 8743
imp 8744 89
imp 5515 8745
spec 5286 17 5287
spec 8746 5 8747
mp 1145 8748 2750
mp 8659 8721 8749
intro 8750
intro 8751
gen 8752
gen 8753
gen 8754
gen 8755
mp 2214 8632 8756
intro 8757
imp 349 1647
imp 1647 349
imp 8760 89
imp 8759 8761
imp 584 2126
all 8763
imp 455 1048
imp 371 8765
all 8766
= 59 161
imp 8768 89
all 8769
imp 8770 89
imp 8771 371
imp 371 8771
imp 8773 89
imp 8772 8774
imp 8775 89
imp 8767 8776
all 8777
spec 2152 5 2750
spec 8778 1 8779
spec 2150 17 8780
mp 1440 2750 2750
intro 8782
intro 8783
mp 1442 2750 8784
intro 8785
dne 8786
spec 1439 1 8787
mp 584 8788 2750
mp 1436 8789 2750
subst 584 1 127 8790 2750
mp 1883 2750 8791
intro 8792
dne 8793
intro 8794
intro 8795
gen 8796
mp 8764 8781 8797
mp 8759 2750 2750
intro 8799
intro 8800
mp 8762 8798 8801
intro 8802
dne 8803
mp 349 8804 2750
intro 8805
intro 8806
mp 2162 2750 8807
= 1 69
spec 66 5 2750
spec 5764 1 8810
refl 59
law 8812
subst 8809 59 64 8811 8813
= 1858 17
imp 8815 89
all 8816
imp 8817 89
= 1858 69
imp 8819 89
all 8820
imp 8821 89
imp 8818 8822
= 1825 17
imp 8824 89
all 8825
imp 8826 89
= 1825 69
imp 8828 89
all 8829
imp 8830 89
imp 8827 8831
all 8832
spec 352 17 2750
spec 8833 1 8834
spec 8823 5 8835
mp 2160 2750 2750
mp 1647 8836 8837
subst 2224 64 59 8814 8838
mp 349 2750 8839
intro 8840
= 1858 163
imp 8842 89
all 8843
imp 8844 89
imp 1883 8845
spec 8833 5 8834
spec 8846 1 8847
mp 345 8848 2750
mp 349 2750 8849
intro 8850
mp 2160 8841 8851
intro 8852
dne 8853
intro 8854
mp 2163 8808 8855
intro 8856
intro 8857
gen 8858
gen 8859
gen 8860
mp 2170 8758 8861
intro 8862
imp 2095 371
imp 371 2095
imp 8865 89
imp 8864 8866
* 127 142
= 59 8868
imp 8869 89
all 8870
imp 8871 89
imp 8872 503
imp 503 8872
imp 8874 89
imp 8873 8875
imp 8876 89
imp 8767 8877
imp 8771 584
imp 584 8771
imp 8880 89
imp 8879 8881
imp 8882 89
imp 2128 8883
all 8884
spec 2140 5 2750
spec 8885 17 8886
spec 8878 1 8887
mp 2144 8888 2750
mp 8864 2750 2750
intro 8890
intro 8891
mp 8867 8889 8892
intro 8893
dne 8894
spec 5769 5 5770
subst 1000 69 2593 8896 2750
mp 2095 8895 8897
intro 8898
mp 2145 2750 8899
= 1 436
subst 8901 69 2593 8896 6420
= 70 163
imp 8903 89
all 8904
imp 8905 89
imp 2307 8906
spec 352 1 2750
spec 351 5 8908
spec 8907 17 8909
mp 371 8910 2750
subst 1000 2593 69 8902 8911
intro 8912
mp 2146 8900 8913
intro 8914
intro 8915
gen 8916
gen 8917
gen 8918
mp 2153 8863 8919
intro 8920
= 59 163
imp 8922 89
all 8923
imp 8924 89
imp 503 1705
imp 371 8926
all 8927
imp 8928 89
imp 2113 8929
imp 8930 89
imp 8931 89
imp 97 8932
imp 8933 89
= 55 127
imp 8935 89
all 8936
imp 8937 89
imp 584 1705
imp 503 8939
all 8940
imp 8941 89
imp 8938 8942
imp 8943 89
imp 8944 89
imp 2113 8945
imp 8946 89
= 59 1951
imp 8948 89
all 8949
imp 8950 89
= 59 6315
imp 8952 89
all 8953
imp 8954 89
imp 8951 8955
imp 8771 8956
imp 8947 8957
= 55 142
imp 8959 89
all 8960
imp 8961 89
imp 455 1705
imp 584 8963
all 8964
imp 8965 89
imp 8962 8966
imp 8967 89
imp 8968 89
imp 8938 8969
imp 8970 89
= 59 6327
imp 8972 89
all 8973
imp 8974 89
imp 2090 8975
imp 2095 8976
imp 8971 8977
all 8978
imp 2071 584
imp 455 8980
all 8981
imp 8982 89
imp 2063 8983
imp 8984 89
imp 8985 89
imp 2067 8986
imp 8987 89
imp 2085 2095
imp 2090 8989
imp 8988 8990
all 8991
all 8992
spec 2102 1 2750
spec 2101 5 8994
spec 8993 51 8995
spec 8979 17 8996
spec 8958 1 8997
spec 2124 1 2750
spec 2123 5 8999
mp 2128 9000 2750
mp 8934 8998 9001
= 5647 70
spec 8923 17 2750
= 1 163
refl 70
law 9006
subst 9005 70 5647 5771 9007
mp 9003 9004 9008
intro 9009
mp 8925 9002 9010
mp 2132 9011 2750
subst 1000 6327 17 6333 9012
intro 9013
mp 2133 2750 9014
= 70 1856
imp 9016 89
all 9017
imp 9018 89
imp 2705 9019
spec 351 17 8908
spec 9020 5 9021
mp 503 9022 2750
intro 9023
mp 2134 9015 9024
intro 9025
intro 9026
gen 9027
gen 9028
gen 9029
mp 2141 8921 9030
intro 9031
spec 97 5 2750
mp 2113 2750 9033
spec 97 1 2750
mp 97 2750 9035
spec 2105 1 2750
spec 2104 51 9037
spec 8763 1 2750
mp 503 9039 2750
mp 371 9040 2750
mp 1048 9038 9041
intro 9042
intro 9043
gen 9044
mp 2116 9036 9045
intro 9046
mp 2119 9034 9047
intro 9048
intro 9049
gen 9050
gen 9051
mp 2125 9032 9052
intro 9053
subst 1647 5 1 2750 7777
intro 9055
gen 9056
gen 9057
mp 2106 9054 9058
intro 9059
= 59 5158
imp 9061 89
all 9062
imp 9063 89
= 59 884
imp 9065 89
all 9066
imp 9067 89
* 142 606
= 59 9069
imp 9070 89
all 9071
imp 9072 89
= 59 8633
imp 9074 89
all 9075
imp 9076 89
imp 9077 371
imp 9073 9078
all 9079
imp 9080 89
imp 9068 9081
imp 9082 89
imp 9083 89
imp 9064 9084
imp 9085 89
imp 9086 89
all 9087
* 282 777
= 59 9089
imp 9090 89
all 9091
imp 9092 89
imp 9093 1775
all 9094
imp 9095 89
imp 371 9096
imp 9097 89
imp 9098 89
imp 9073 9099
imp 9100 89
imp 9101 89
all 9102
imp 9103 89
spec 2043 969 2750
spec 9104 2207 9105
= 70 8868
imp 9107 89
all 9108
imp 9109 89
= 341 884
imp 9111 89
all 9112
imp 9113 89
= 341 5158
imp 9115 89
all 9116
imp 9117 89
mp 9083 2750 2750
intro 9119
intro 9120
mp 9085 2750 9121
intro 9122
dne 9123
mp 9080 2750 2750
intro 9125
intro 9126
mp 9082 9124 9127
intro 9128
dne 9129
spec 9079 17 9130
= 2081 2081
spec 9116 282 2750
refl 2081
law 9134
mp 9132 9133 9135
intro 9136
mp 9118 9131 9137
= 2086 2086
spec 9112 142 2750
refl 2086
law 9141
mp 9139 9140 9142
intro 9143
mp 9114 9138 9144
* 142 282
= 341 9146
imp 9147 89
all 9148
imp 9149 89
= 70 9146
imp 9151 89
all 9152
imp 9153 89
imp 1647 2224
imp 1883 9155
imp 1000 8050
imp 8827 9157
all 9158
spec 1651 17 2750
spec 9159 5 9160
spec 9156 8868 9161
= 341 8633
imp 9163 89
all 9164
imp 9165 89
= 341 9069
imp 9167 89
all 9168
imp 9169 89
* 282 606
= 59 9171
imp 9172 89
all 9173
imp 9174 89
imp 9175 503
imp 9093 9176
= 70 8633
imp 9178 89
all 9179
imp 9180 89
all 9177
imp 9182 89
imp 9181 9183
= 70 9069
imp 9185 89
all 9186
imp 9187 89
imp 9184 89
imp 9189 89
imp 9188 9190
mp 9189 2750 2750
intro 9192
intro 9193
mp 9191 2750 9194
intro 9195
dne 9196
mp 9182 2750 2750
intro 9198
intro 9199
mp 9184 9197 9200
intro 9201
dne 9202
spec 9177 17 9203
mp 9170 9204 2750
mp 9166 9205 2750
mp 345 9162 9206
* 282 599
= 59 9208
imp 9209 89
all 9210
imp 9211 89
* 6383 1
= 9213 1823
imp 9214 89
all 9215
imp 9216 89
imp 1000 9217
* 6396 1
= 9219 7026
imp 9220 89
all 9221
imp 9222 89
imp 1000 9223
all 9224
spec 2052 127 2750
spec 9225 1 9226
spec 9218 142 9227
imp 2847 2071
imp 7597 9229
= 1825 599
imp 9231 89
all 9232
imp 9233 89
all 9230
imp 9235 89
imp 9234 9236
= 1825 606
imp 9238 89
all 9239
imp 9240 89
imp 9237 89
imp 9242 89
imp 9241 9243
mp 9242 2750 2750
intro 9245
intro 9246
mp 9244 2750 9247
intro 9248
dne 9249
mp 9235 2750 2750
intro 9251
intro 9252
mp 9237 9250 9253
intro 9254
dne 9255
spec 9230 1 9256
* 1856 1
= 9258 9069
imp 9259 89
all 9260
imp 9261 89
imp 2807 89
imp 9217 1000
imp 9263 9264
imp 3538 89
imp 9223 1000
imp 9266 9267
all 9268
spec 2058 127 2750
spec 9269 1 9270
spec 9265 599 9271
mp 7677 9272 2750
= 1 1856
refl 341
law 9275
subst 9274 341 5 2750 9276
mp 9188 2750 2750
intro 9278
intro 9279
mp 9191 2750 9280
intro 9281
dne 9282
subst 9093 5 341 9277 9283
mp 9262 9273 9284
mp 2847 9257 9285
= 9258 8633
imp 9287 89
all 9288
imp 9289 89
spec 9265 282 9271
mp 7677 9291 2750
mp 9181 2750 2750
intro 9293
intro 9294
mp 9184 9197 9295
intro 9296
dne 9297
subst 9175 5 341 9277 9298
mp 9290 9292 9299
mp 2071 9286 9300
mp 455 9228 9301
subst 9212 341 5 2750 9302
mp 9154 9207 9303
mp 9150 2750 9304
intro 9305
gen 9306
mp 1646 9145 9307
intro 9308
dne 9309
mp 9110 2750 9310
intro 9311
gen 9312
mp 9088 9106 9313
intro 9314
dne 9315
mp 2095 2750 9316
intro 9317
= 1 2091
= 1110 0
spec 49 17 2750
subst 9320 0 5 7287 9321
refl 2593
law 9323
subst 9319 2593 0 9322 9324
spec 102 1 2750
subst 1000 0 2593 9325 9326
mp 2095 2750 9327
intro 9328
mp 1614 9318 9329
intro 9330
dne 9331
intro 9332
intro 9333
intro 9334
gen 9335
gen 9336
gen 9337
gen 9338
gen 9339
mp 2103 9060 9340
intro 9341
spec 343 1 2750
= 142 208
imp 9344 89
all 9345
spec 213 127 2750
mp 7677 9347 2750
= 163 17
* 163 208
= 9350 235
* 161 208
* 127 208
= 9352 9353
= 161 127
imp 9354 9355
* 1190 208
= 9357 236
= 1190 5
imp 9358 9359
all 9360
spec 244 163 2750
spec 9361 17 9362
spec 9356 1 9363
* 161 1
= 9365 341
* 161 282
= 9367 1
* 1951 5
* 6731 17
= 9370 1
= 1825 6699
spec 66 142 2750
spec 9372 17 9373
subst 9371 161 2086 9374 2750
* 5 8868
= 1 9370
* 8868 5
* 9146 17
= 9379 1
* 127 969
* 142 2081
= 9382 1
* 2207 142
* 2086 1
* 17 1858
= 9385 9386
* 163 1
* 127 59
= 9388 9389
all 9390
spec 86 5 2750
spec 9391 127 9392
spec 9387 142 9393
* 163 142
= 9367 6699
refl 9395
law 9397
subst 9396 163 2207 5870 9398
= 1 9367
* 142 70
= 9365 9401
* 1823 1
* 282 59
= 9403 9404
all 9405
spec 86 127 2750
spec 9406 5 9407
spec 9402 142 9408
subst 9400 9395 9381 9409 9398
subst 9383 9395 9384 9399 9410
subst 9383 9384 9376 9394 9411
* 127 1856
* 142 6383
= 9414 1858
spec 9372 5 9373
refl 9413
law 9417
subst 9415 1856 969 9416 9418
* 9146 1
* 142 1825
= 9420 9421
spec 9406 142 9407
spec 9422 5 9423
subst 9380 9413 9381 9419 9424
subst 9380 9381 9376 9412 9425
= 9370 5647
spec 9372 127 9373
refl 9369
law 9429
subst 9427 1951 8868 9428 9430
subst 9371 9378 9376 9426 9431
subst 9377 9369 9376 9432 9430
subst 9368 9384 9376 9394 9399
subst 9368 9376 9369 9433 9434
subst 9368 9369 2086 9375 9435
subst 9366 142 208 2750 9436
mp 9351 9364 9437
mp 9349 2750 9438
intro 9439
gen 9440
mp 9346 9348 9441
intro 9442
dne 9443
mp 997 9343 9444
intro 9445
mp 345 2750 9446
intro 9447
gen 9448
mp 2048 2750 9449
intro 9450
dne 9451
intro 9452
intro 9453
gen 9454
gen 9455
gen 9456
mp 2059 9342 9457
intro 9458
* 1951 1
= 9460 161
imp 9461 89
all 9462
imp 9463 89
spec 9462 1 2750
= 9369 1
* 127 70
* 142 163
= 9468 1858
refl 9467
law 9470
subst 9469 70 5 2750 9471
* 1 2091
= 1 9468
= 9468 1
* 127 5647
* 142 2207
= 9477 1
* 1 436
* 5 1951
= 9480 59
refl 9479
law 9482
subst 9481 436 2091 6773 9483
* 1110 17
* 969 1
* 5 1858
= 9486 9487
spec 86 1 2750
spec 85 127 9489
spec 9488 17 9490
* 341 17
* 1856 127
= 9493 1110
spec 5868 1 5869
refl 9492
law 9496
subst 9494 341 1110 9495 9497
= 1 9493
* 142 59
= 9258 9500
spec 9406 1 9407
spec 9501 17 9502
subst 9499 9492 9476 9503 9497
subst 9478 9492 9485 9498 9504
subst 9478 9485 9479 9491 9505
subst 9478 9479 9473 9484 9506
subst 9469 70 5647 5771 9471
subst 9475 9476 9473 9507 9508
subst 9474 9467 9473 9509 9471
* 2091 1
= 9378 1
* 17 1110
= 9381 1
* 5647 127
* 2207 1
* 5 341
= 9516 9517
spec 85 17 9489
spec 9518 127 9519
* 70 127
= 9395 5867
refl 9521
law 9523
subst 9522 70 5647 5771 9524
= 1 9395
all 9501
spec 86 17 2750
spec 9527 1 9528
spec 9390 127 9529
subst 9526 9521 9513 9530 9524
subst 9514 9521 9515 9525 9531
subst 9514 9515 9473 9520 9532
* 17 341
= 9413 341
refl 9534
law 9536
subst 9535 341 1110 9495 9537
* 8868 1
* 127 1858
= 9539 9540
spec 9527 127 9528
spec 9541 1 9542
subst 9512 9534 9513 9538 9543
subst 9512 9513 9473 9533 9544
= 9369 64
refl 2045
law 9547
subst 9546 436 2091 6773 9548
subst 9466 9511 9473 9545 9549
subst 9466 9473 9467 9510 9550
subst 9466 9467 163 9472 9551
mp 2046 9465 9552
intro 9553
mp 9464 2750 9554
intro 9555
gen 9556
mp 999 2750 9557
intro 9558
dne 9559
intro 9560
gen 9561
gen 9562
gen 9563
mp 2053 9459 9564
intro 9565
imp 455 1775
all 9567
imp 9568 89
imp 371 9569
imp 9570 89
imp 9571 89
imp 584 9572
imp 9573 89
imp 9574 89
all 9575
imp 9576 89
imp 6368 9577
= 25 142
imp 9579 89
all 9580
imp 9581 89
imp 9582 2038
all 9583
spec 2041 5 2750
spec 9584 5 9585
spec 9578 1 9586
mp 6537 9587 6565
gen 9588
gen 9589
mp 2044 9566 9590
intro 9591
= 25 386
imp 9593 89
all 9594
imp 9595 89
imp 9596 2038
all 9597
all 9598
imp 2041 9599
all 9600
= 25 0
imp 9602 89
all 9603
imp 9604 89
imp 9605 2038
all 9606
all 9607
ind 2041
imp 503 1713
all 9610
imp 9611 89
imp 92 9612
imp 9613 89
imp 9614 89
imp 371 9615
imp 9616 89
spec 2036 1 2750
imp 503 503
imp 371 9619
all 9620
imp 9621 89
imp 7749 9622
imp 9623 89
imp 9624 89
imp 1000 9625
imp 9626 89
spec 1711 5 2750
mp 9605 9628 2750
subst 1756 5 0 9629 3218
spec 1721 1 2750
subst 9627 0 5 9630 9631
mp 9617 9618 9632
intro 9633
intro 9634
gen 9635
gen 9636
mp 9608 9609 9637
imp 1312 1573
= 1739 17
imp 9640 89
all 9641
imp 9642 89
imp 9643 89
imp 510 9644
imp 9645 89
imp 580 9646
imp 9647 89
imp 9639 9648
imp 9649 89
imp 9650 89
all 9651
spec 1773 1 2750
spec 1772 5 9653
imp 2029 89
all 9655
imp 9656 89
imp 1909 89
all 9658
= 25 282
imp 9660 89
all 9661
imp 9662 89
imp 9663 2038
= 25 599
imp 9665 89
all 9666
imp 9667 89
imp 9668 2038
all 9669
spec 9670 1 2750
spec 9664 17 9671
= 7 648
imp 9673 89
all 9674
imp 9675 89
spec 355 1 2750
spec 354 127 9677
= 128 648
imp 9679 89
all 9680
imp 9681 89
imp 722 201
imp 2009 9683
spec 5650 17 5652
spec 9684 386 9685
mp 9647 2750 2750
intro 9687
intro 9688
mp 9649 2750 9689
intro 9690
dne 9691
mp 580 9692 4465
mp 510 2750 2750
intro 9694
intro 9695
mp 9645 9693 9696
intro 9697
dne 9698
mp 510 9686 9699
mp 9682 9700 2750
mp 9676 9678 9701
mp 451 9672 9702
imp 2071 1893
all 9704
imp 9705 89
imp 584 9706
imp 9707 89
imp 9708 89
imp 455 9709
imp 9710 89
imp 9711 89
all 9712
imp 9713 89
spec 9712 1 2750
= 17 127
imp 2807 9716
+ 1825 127
= 9718 142
imp 9719 89
all 9720
imp 9721 89
imp 9722 89
imp 1950 9723
imp 9724 89
imp 1293 9725
imp 9726 89
imp 9717 9727
imp 9728 89
imp 2071 371
imp 584 9730
all 9731
imp 9732 89
imp 455 9733
imp 9734 89
imp 9735 89
imp 503 9736
imp 9737 89
imp 9738 9711
imp 9729 9739
imp 3538 7517
+ 7836 17
= 9742 282
imp 9743 89
all 9744
imp 9745 89
imp 9746 89
imp 770 9747
imp 9748 89
imp 3543 9749
imp 9750 89
imp 9741 9751
imp 9752 89
imp 2847 371
imp 503 9754
all 9755
imp 9756 89
imp 2071 9757
imp 9758 89
imp 9759 89
imp 371 9760
imp 9761 89
imp 2847 9730
all 9763
imp 9764 89
imp 455 9765
imp 9766 89
imp 9767 89
imp 2071 9768
imp 9769 89
imp 9762 9770
imp 9753 9771
all 9772
imp 3599 2004
+ 8458 17
= 9775 127
imp 9776 89
all 9777
imp 9778 89
imp 9779 89
imp 1079 9780
imp 9781 89
imp 3604 9782
imp 9783 89
imp 9774 9784
imp 9785 89
imp 7597 371
imp 503 9787
all 9788
imp 9789 89
imp 2847 9790
imp 9791 89
imp 9792 89
imp 371 9793
imp 9794 89
imp 7597 1784
all 9796
imp 9797 89
imp 503 9798
imp 9799 89
imp 9800 89
imp 2847 9801
imp 9802 89
imp 9795 9803
imp 9786 9804
all 9805
all 9806
spec 2034 127 2750
spec 9807 17 9808
spec 9773 5 9809
spec 9740 1 9810
mp 2021 9811 2750
mp 1909 9812 2750
mp 2029 9715 9813
intro 9814
mp 9714 2750 9815
intro 9816
gen 9817
mp 9659 9703 9818
intro 9819
dne 9820
mp 9657 2750 9821
intro 9822
gen 9823
mp 9652 9654 9824
intro 9825
dne 9826
mp 2038 2750 9827
intro 9828
subst 9627 0 5 7287 9631
mp 9617 9618 9830
intro 9831
mp 2038 2750 9832
intro 9833
mp 1614 9829 9834
intro 9835
dne 9836
intro 9837
gen 9838
gen 9839
intro 9840
gen 9841
mp 9601 9638 9842
mp 2042 9592 9843
intro 9844
imp 455 9730
all 9846
imp 9847 89
imp 455 9848
imp 9849 89
imp 9850 89
imp 584 9851
imp 9852 89
imp 9853 9711
imp 2071 1775
all 9855
imp 9856 89
imp 371 9857
imp 9858 89
imp 9859 89
imp 455 9860
imp 9861 89
imp 503 9730
all 9863
imp 9864 89
imp 455 9865
imp 9866 89
imp 9867 89
imp 371 9868
imp 9869 89
imp 9862 9870
all 9871
spec 1795 17 2750
spec 9872 127 9873
spec 9854 1 9874
+ 142 1825
= 1834 9876
imp 9877 89
all 9878
imp 9879 89
imp 9880 89
all 9881
imp 9882 89
+ 142 7026
+ 282 7836
= 9884 9885
imp 9886 89
all 9887
imp 9888 89
imp 9889 89
all 9890
imp 9891 89
imp 9738 9853
imp 9892 9893
* 606 5
+ 282 9895
+ 127 8458
= 9896 9897
imp 9898 89
all 9899
imp 9900 89
imp 9901 89
all 9902
imp 9903 89
imp 455 9754
all 9905
imp 9906 89
imp 2071 9907
imp 9908 89
imp 9909 89
imp 584 9910
imp 9911 89
imp 9912 9762
imp 9904 9913
all 9914
* 777 5
+ 142 9916
* 777 1
+ 127 9918
= 9917 9919
imp 9920 89
all 9921
imp 9922 89
imp 9923 89
all 9924
imp 9925 89
imp 584 9787
all 9927
imp 9928 89
imp 2847 9929
imp 9930 89
imp 9931 89
imp 503 9932
imp 9933 89
imp 9934 9795
imp 9926 9935
all 9936
all 9937
spec 1914 127 2750
spec 9938 5 9939
spec 9915 17 9940
spec 9894 1 9941
imp 2807 1737
+ 1825 5
= 9944 142
imp 9945 89
all 9946
imp 9947 89
imp 9948 89
imp 1960 9949
imp 9950 89
imp 1293 9951
imp 9952 89
imp 9943 9953
imp 9954 89
+ 17 7026
= 9956 9885
imp 9957 89
all 9958
imp 9959 89
imp 9960 89
all 9961
imp 9962 89
imp 9955 9963
imp 937 1437
= 1758 282
imp 9966 89
all 9967
imp 9968 89
imp 9969 89
imp 466 9970
imp 9971 89
imp 328 9972
imp 9973 89
imp 9965 9974
imp 9975 89
+ 599 341
= 1811 9977
imp 9978 89
all 9979
imp 9980 89
imp 9981 89
all 9982
imp 9983 89
imp 9976 9984
all 9985
spec 2002 17 2750
spec 9986 127 9987
spec 9964 5 9988
mp 2021 9989 2750
mp 9883 9942 9990
mp 1909 9991 2750
mp 1901 9875 9992
intro 9993
intro 9994
gen 9995
gen 9996
gen 9997
gen 9998
mp 2035 9845 9999
intro 10000
= 5696 142
imp 10002 89
imp 1920 10003
imp 10004 89
imp 10005 89
all 10006
imp 10007 89
imp 580 10008
imp 10009 89
imp 2656 10010
imp 10011 89
imp 10012 89
all 10013
= 1723 282
imp 10015 89
imp 510 10016
imp 10017 89
imp 10018 89
all 10019
imp 10020 89
imp 328 10021
imp 10022 89
imp 938 10023
imp 10024 89
imp 10025 89
all 10026
imp 10027 89
spec 1945 17 2750
spec 10028 5 10029
+ 282 1858
= 1857 10031
imp 10032 89
all 10033
imp 10034 89
imp 10035 89
all 10036
imp 10037 89
spec 10036 1 2750
+ 5 70
+ 127 6605
= 10040 10041
spec 1994 0 2750
= 1811 1
+ 163 17
= 10045 1
+ 142 6618
= 1 10047
= 10047 1
= 10047 143
mul0 17
law 10051
refl 10041
law 10053
subst 10050 6605 0 10052 10054
subst 10049 6050 127 6056 10055
subst 10048 10041 127 10056 10054
= 5 127
imp 1312 10058
+ 341 17
= 10060 142
imp 10061 89
all 10062
imp 10063 89
imp 10064 89
imp 827 10065
imp 10066 89
imp 580 10067
imp 10068 89
imp 10059 10069
imp 10070 89
= 162 282
imp 10072 89
imp 1960 10073
imp 10074 89
imp 10075 89
all 10076
imp 10077 89
imp 447 10078
imp 10079 89
imp 3937 10080
imp 10081 89
imp 1314 1437
+ 1858 5
= 10084 282
imp 10085 89
all 10086
imp 10087 89
imp 10088 89
imp 1920 10089
imp 10090 89
imp 447 10091
imp 10092 89
imp 10083 10093
imp 10094 89
imp 10095 10002
imp 10082 10096
imp 2807 937
= 7 599
imp 10099 89
all 10100
imp 10101 89
= 6384 599
imp 10103 89
imp 10102 10104
imp 10105 89
imp 10106 89
all 10107
imp 10108 89
imp 1293 10109
imp 10110 89
imp 10098 10111
imp 10112 89
imp 2807 2929
= 9944 599
imp 10115 89
all 10116
imp 10117 89
imp 10118 89
imp 1960 10119
imp 10120 89
imp 1293 10121
imp 10122 89
imp 10114 10123
imp 10124 89
imp 10125 1962
imp 10113 10126
all 10127
= 1921 606
imp 10129 89
imp 1920 10130
imp 10131 89
imp 10132 89
all 10133
imp 10134 89
imp 580 10135
imp 10136 89
imp 1916 10137
imp 10138 89
imp 1312 2944
= 1739 606
imp 10141 89
all 10142
imp 10143 89
imp 10144 89
imp 510 10145
imp 10146 89
imp 580 10147
imp 10148 89
imp 10140 10149
imp 10150 89
= 1723 599
imp 10151 10152
imp 10139 10153
all 10154
all 10155
spec 1990 127 2750
spec 10156 17 10157
spec 10128 1 10158
spec 10097 5 10159
mp 10012 10160 2750
mp 10071 10161 2750
subst 10046 127 10041 10057 10162
+ 5647 5
= 1 10045
= 10045 42
refl 1758
law 10167
subst 10166 70 5647 5771 10168
subst 10165 1758 10164 10169 10168
+ 5 5647
spec 7474 5647 7475
= 1811 25
refl 10040
law 10174
subst 10173 70 5647 5771 10175
subst 10044 10171 10164 10172 10176
subst 10044 10164 1758 10170 10177
subst 10044 1758 10041 10163 10178
mp 10042 10043 10179
intro 10180
mp 1996 10039 10181
intro 10182
mp 10038 2750 10183
intro 10184
gen 10185
mp 10014 10030 10186
intro 10187
dne 10188
intro 10189
gen 10190
gen 10191
gen 10192
mp 2003 10001 10193
intro 10194
= 6288 282
imp 10196 89
imp 1960 10197
imp 10198 89
imp 10199 89
all 10200
imp 10201 89
imp 447 10202
imp 10203 89
imp 1315 10204
imp 10205 89
imp 10095 1925
imp 10206 10207
imp 447 10208
imp 10125 1965
imp 10113 10210
imp 1293 10211
all 10212
imp 10152 89
imp 510 10214
imp 10215 89
imp 10151 10216
imp 10139 10217
imp 580 10218
all 10219
all 10220
spec 1984 127 2750
spec 10221 17 10222
spec 10213 5 10223
spec 10209 1 10224
mp 580 10225 4465
mp 1932 10226 2750
mp 1750 10227 2750
mp 1724 2750 2750
intro 10229
intro 10230
mp 1726 10228 10231
intro 10232
dne 10233
mp 1724 2750 10234
intro 10235
= 532 1
mp 1738 2750 2750
intro 10238
intro 10239
mp 1749 2750 10240
intro 10241
dne 10242
mp 1312 10243 2750
spec 3 1 2750
= 532 13
* 0 5
spec 49 5 2750
= 436 5647
subst 10249 17 0 2750 6420
subst 6415 10247 0 10248 10250
refl 1723
law 10252
subst 10246 69 0 10251 10253
subst 10237 2 1 10245 10254
subst 10237 1 127 10244 10255
mp 1724 2750 10256
intro 10257
mp 2054 10236 10258
intro 10259
dne 10260
intro 10261
intro 10262
gen 10263
gen 10264
gen 10265
gen 10266
mp 1991 10195 10267
intro 10268
mp 1929 2750 2750
intro 10270
intro 10271
mp 1931 2750 10272
intro 10273
dne 10274
mp 580 10275 2750
= 532 142
imp 10277 89
imp 2009 10278
imp 10279 89
= 2010 282
imp 10281 89
all 10282
imp 10283 89
imp 10284 89
imp 2009 10285
imp 10286 89
imp 1950 10282
imp 10288 89
= 6899 599
imp 10290 89
imp 10102 10291
imp 10292 89
imp 2004 89
imp 2734 10294
+ 1951 5
= 10296 282
imp 10297 89
imp 598 10298
imp 10299 89
= 752 599
imp 10301 89
all 10302
imp 10303 89
+ 6731 17
= 10305 599
imp 10306 89
imp 10304 10307
imp 10308 89
+ 1823 1
= 10310 599
imp 10311 89
imp 10102 10312
imp 10313 89
= 142 5
imp 10315 1968
imp 10316 89
imp 10314 10317
imp 10309 10318
= 649 606
imp 10320 89
all 10321
imp 10322 89
+ 6857 127
= 10324 606
imp 10325 89
imp 10323 10326
imp 10327 89
= 7 606
imp 10329 89
all 10330
imp 10331 89
+ 7026 1
= 10333 606
imp 10334 89
imp 10332 10335
imp 10336 89
= 282 5
imp 2734 89
imp 10338 10339
imp 10340 89
imp 10337 10341
imp 10328 10342
all 10343
= 752 777
imp 10345 89
all 10346
imp 10347 89
= 6930 777
imp 10349 89
imp 10348 10350
imp 10351 89
= 7 777
imp 10353 89
all 10354
imp 10355 89
+ 9895 1
= 10357 777
imp 10358 89
imp 10356 10359
imp 10360 89
= 599 5
imp 10362 1968
imp 10363 89
imp 10361 10364
imp 10352 10365
all 10366
all 10367
= 752 810
imp 10369 89
all 10370
imp 10371 89
* 777 127
+ 10373 17
= 10374 810
imp 10375 89
imp 10372 10376
imp 10377 89
= 7 810
imp 10379 89
all 10380
imp 10381 89
+ 9916 1
= 10383 810
imp 10384 89
imp 10382 10385
imp 10386 89
imp 10387 1970
imp 10378 10388
all 10389
all 10390
all 10391
= 1952 1316
imp 10393 89
imp 1950 10394
imp 10395 89
= 1961 1316
imp 10397 89
imp 1960 10398
imp 10399 89
imp 10400 1970
imp 10396 10401
all 10402
all 10403
all 10404
all 10405
spec 1977 282 2750
spec 10406 142 10407
spec 10392 127 10408
spec 10368 5 10409
spec 10344 1 10410
spec 10319 17 10411
mp 10300 10412 2750
mp 10289 10413 2750
mp 2004 2750 2750
intro 10415
intro 10416
mp 10295 10414 10417
intro 10418
dne 10419
subst 10293 5 17 10420 2750
intro 10421
mp 1950 2750 2750
mp 10281 10423 2750
intro 10424
mp 10289 10422 10425
mp 1956 2750 10426
intro 10427
gen 10428
mp 10283 2750 10429
intro 10430
dne 10431
intro 10432
mp 10284 2750 2750
intro 10434
intro 10435
mp 10286 2750 10436
intro 10437
dne 10438
mp 10284 10433 10439
intro 10440
mp 2009 2750 2750
intro 10442
intro 10443
mp 10286 2750 10444
intro 10445
dne 10446
mp 2009 10441 10447
intro 10448
imp 1314 7517
imp 447 10287
imp 10451 89
imp 10450 10452
mp 10451 2750 2750
intro 10454
intro 10455
mp 10453 2750 10456
intro 10457
dne 10458
mp 447 10459 2750
mp 10287 10449 10460
intro 10461
mp 1922 2750 2750
intro 10463
intro 10464
mp 1924 2750 10465
intro 10466
dne 10467
mp 1922 10462 10468
intro 10469
mp 1920 2750 2750
intro 10471
intro 10472
mp 1924 2750 10473
intro 10474
dne 10475
mp 1920 10470 10476
intro 10477
mp 1925 10478 2750
mp 10280 2750 10479
intro 10480
gen 10481
mp 1927 10276 10482
intro 10483
dne 10484
intro 10485
intro 10486
intro 10487
gen 10488
gen 10489
gen 10490
gen 10491
mp 1985 10269 10492
intro 10493
= 282 208
imp 10495 89
all 10496
spec 425 142 2750
= 319 648
imp 10499 89
all 10500
imp 10501 89
imp 1393 332
imp 10502 10503
spec 3503 183 3504
spec 10504 142 10505
imp 112 323
spec 190 0 2750
spec 10507 17 10508
mp 4453 10509 4458
mp 4966 10506 10510
intro 10423
intro 10512
mp 1955 2750 10513
intro 10514
dne 10515
mp 1950 10511 10516
mp 1293 10498 10517
= 142 17
imp 1966 89
imp 10519 10520
imp 10521 89
= 649 6
imp 10523 89
all 10524
imp 10525 89
* 208 142
+ 10527 127
= 10528 599
imp 10529 89
imp 10526 10530
imp 10531 89
* 208 17
+ 10533 5
= 10534 599
imp 10535 89
imp 188 10536
imp 10537 89
= 128 282
imp 10539 89
all 10540
imp 10541 89
= 1307 127
imp 10543 89
all 10544
imp 10545 89
imp 2812 2862
imp 6965 10547
spec 229 142 2750
spec 10548 17 10549
= 752 183
imp 10551 89
all 10552
imp 10553 89
* 6 127
+ 10555 17
= 10556 606
+ 58 142
= 10558 606
imp 10559 451
imp 10557 10560
imp 10554 10561
= 649 386
imp 10563 89
all 10564
imp 10565 89
* 183 5
+ 10567 127
= 10568 777
* 183 1
+ 10570 282
= 10571 777
imp 10572 219
imp 10569 10573
imp 10566 10574
all 10575
= 1364 648
imp 10577 89
all 10578
imp 10579 89
+ 2251 142
= 10581 810
= 674 810
imp 10583 219
imp 10582 10584
imp 10580 10585
all 10586
all 10587
= 656 1316
= 659 1316
imp 10590 219
imp 10589 10591
imp 654 10592
all 10593
all 10594
all 10595
= 656 3160
= 659 3160
imp 10598 219
imp 10597 10599
imp 654 10600
all 10601
all 10602
all 10603
all 10604
spec 668 599 2750
spec 10605 1 10606
spec 10596 5 10607
spec 10588 127 10608
spec 10576 17 10609
spec 10562 142 10610
mp 188 10611 2750
mp 10535 10612 2750
mp 10529 10613 2750
mp 10546 10550 10614
= 1364 183
imp 10616 89
all 10617
imp 10618 89
* 6 282
+ 10620 142
= 10621 606
+ 58 17
= 10623 606
imp 10624 2812
imp 10622 10625
imp 10619 10626
= 2813 386
imp 10628 89
all 10629
imp 10630 89
+ 10567 282
= 10632 777
+ 10570 127
= 10634 777
imp 10635 219
imp 10633 10636
imp 10631 10637
all 10638
= 2901 648
imp 10640 89
all 10641
imp 10642 89
+ 2251 599
= 10644 810
imp 10645 10584
imp 10643 10646
all 10647
all 10648
spec 10596 127 10607
spec 10649 5 10650
spec 10639 142 10651
spec 10627 17 10652
mp 10526 10653 2750
mp 10529 10654 2750
mp 10535 10655 2750
mp 10542 10615 10656
mp 10519 2750 10657
+ 10527 5
= 10528 10659
= 6043 42
imp 10661 10519
+ 1 282
= 10663 13
imp 10664 10338
all 10665
spec 46 127 2750
spec 10666 5 10667
spec 10662 10527 10668
= 10621 1
= 606 1
= 10556 10623
subst 2929 142 17 10657 3691
refl 10534
law 10674
subst 10672 17 142 10673 10675
= 1 10556
subst 10677 10534 599 2750 10675
subst 10671 10534 10659 10676 10678
subst 10670 599 10659 10679 2750
mp 10660 10669 10680
mp 1966 10658 10681
intro 10682
intro 10683
mp 10535 2750 2750
intro 10685
intro 10686
mp 10537 2750 10687
intro 10688
dne 10689
mp 10535 10684 10690
intro 10691
mp 188 2750 2750
intro 10693
intro 10694
mp 10537 2750 10695
intro 10696
dne 10697
mp 188 10692 10698
intro 10699
+ 1110 17
= 10701 606
imp 10702 89
imp 4312 10703
imp 10704 89
subst 10705 282 208 2750 2750
mp 10538 10700 10706
intro 10707
mp 10529 2750 2750
intro 10709
intro 10710
mp 10531 2750 10711
intro 10712
dne 10713
mp 10529 10708 10714
intro 10715
mp 10526 2750 2750
intro 10717
intro 10718
mp 10531 2750 10719
intro 10720
dne 10721
mp 10526 10716 10722
intro 10723
+ 6699 142
= 10725 606
imp 10726 89
imp 3919 10727
imp 10728 89
subst 10729 282 208 2750 2750
mp 10532 10724 10730
mp 10522 2750 10731
intro 10732
gen 10733
mp 10497 10518 10734
intro 10735
dne 10736
intro 10737
intro 10738
gen 10739
gen 10740
gen 10741
gen 10742
gen 10743
gen 10744
mp 1978 10494 10745
intro 10746
= 1723 142
imp 10748 89
imp 510 10749
imp 10750 89
imp 10751 89
all 10752
imp 10753 89
imp 10754 89
all 10755
imp 10756 89
imp 332 10757
spec 1735 5 2750
spec 10758 1 10759
spec 4455 1 4456
mp 112 10761 6666
subst 206 0 1 2750 4461
mp 206 2750 10763
intro 10764
mp 3202 10762 10765
mp 332 10760 10766
imp 10014 89
imp 1965 89
all 10769
imp 10770 89
imp 447 10771
imp 10772 89
imp 2751 10773
imp 10774 89
imp 10775 89
all 10776
imp 10777 89
spec 10776 5 2750
imp 1925 10206
imp 1965 10113
all 10781
imp 10216 10139
all 10783
all 10784
spec 1936 127 2750
spec 10785 17 10786
spec 10782 5 10787
spec 10780 1 10788
mp 1727 10789 2750
mp 1932 10779 10790
intro 10791
mp 10778 2750 10792
intro 10793
gen 10794
mp 1729 2750 10795
intro 10796
dne 10797
mp 10768 2750 10798
intro 10799
gen 10800
mp 1732 10767 10801
intro 10802
dne 10803
mp 1944 2750 10804
intro 10805
+ 6643 1
= 10807 17
imp 10808 89
imp 466 10809
imp 10810 89
imp 10811 89
all 10812
imp 10813 89
imp 332 10814
imp 10815 89
imp 2425 10816
imp 10817 89
spec 1942 0 2750
spec 3203 1 3204
mp 332 10820 2750
mp 3201 10821 4748
intro 10822
dne 10823
intro 10824
mp 10815 4777 10825
intro 10826
mp 10818 10819 10827
intro 10828
mp 1944 2750 10829
intro 10830
mp 207 10806 10831
intro 10832
dne 10833
gen 10834
gen 10835
mp 1946 10747 10836
intro 10837
imp 201 332
imp 2549 10839
spec 3503 208 3504
spec 10840 17 10841
spec 10507 1 10508
mp 112 10843 6666
mp 323 10842 10844
mp 1726 2750 9696
intro 10846
dne 10847
mp 510 10845 10848
mp 580 3205 10849
mp 3200 10850 3209
intro 10851
dne 10852
intro 10853
mp 1916 2750 10854
spec 1926 1 2750
mp 1727 10856 2750
intro 10857
intro 10858
mp 1929 10855 10859
intro 10860
intro 10861
gen 10862
gen 10863
gen 10864
gen 10865
mp 1937 10838 10866
intro 10867
+ 127 69
+ 0 70
= 10869 10870
imp 10871 89
all 10872
imp 10873 89
imp 10874 89
all 10875
imp 10876 89
spec 1821 1 2750
spec 1820 5 10878
+ 142 69
= 10880 10870
imp 10881 89
all 10882
imp 10883 89
imp 10884 89
all 10885
imp 10886 89
+ 142 70
= 10869 10888
imp 10889 89
all 10890
imp 10891 89
imp 10892 89
all 10893
imp 10894 89
+ 142 163
+ 282 341
= 10896 10897
imp 10898 89
all 10899
imp 10900 89
imp 10901 89
all 10902
imp 10903 89
+ 282 163
+ 17 341
= 10905 10906
imp 10907 89
all 10908
imp 10909 89
imp 10910 89
all 10911
imp 10912 89
= 10896 10906
imp 10914 89
all 10915
imp 10916 89
imp 10917 89
all 10918
imp 10919 89
imp 10913 10920
imp 10904 10921
+ 282 1856
= 10923 1868
imp 10924 89
all 10925
imp 10926 89
imp 10927 89
all 10928
imp 10929 89
= 10923 1859
imp 10931 89
all 10932
imp 10933 89
imp 10934 89
all 10935
imp 10936 89
imp 1866 10937
imp 10930 10938
all 10939
spec 1854 1 2750
spec 1853 5 10941
spec 10940 17 10942
spec 10922 0 10943
+ 127 70
= 10880 10945
imp 10946 89
all 10947
imp 10948 89
imp 10949 89
all 10950
imp 10951 89
= 1811 10897
imp 10953 89
all 10954
imp 10955 89
imp 10956 89
all 10957
imp 10958 89
imp 10913 10959
spec 1878 1 2750
spec 1877 17 10961
spec 10960 5 10962
+ 282 7026
+ 17 7836
= 10964 10965
imp 10966 89
all 10967
imp 10968 89
imp 10969 89
all 10970
imp 10971 89
imp 10972 10913
imp 2779 10973
+ 127 9895
+ 17 8458
= 10975 10976
imp 10977 89
all 10978
imp 10979 89
imp 10980 89
all 10981
imp 10982 89
imp 10983 1866
imp 8037 10984
all 10985
spec 1888 1 2750
spec 1887 127 10987
spec 10986 17 10988
spec 10974 5 10989
mp 1898 2750 2750
intro 10991
intro 10992
mp 1900 2750 10993
intro 10994
dne 10995
mp 584 2750 2750
intro 10997
intro 10998
mp 1897 10996 10999
intro 11000
dne 11001
mp 584 10990 11002
mp 1833 11003 2750
mp 10952 10963 11004
mp 10895 10944 11005
spec 1891 1 2750
spec 1890 17 11007
mp 503 2750 2750
intro 11009
intro 11010
mp 1900 2750 11011
intro 11012
dne 11013
mp 503 11008 11014
mp 10887 11006 11015
mp 10877 10879 11016
mp 371 2750 11017
mp 584 2750 11002
imp 2071 503
imp 455 11020
all 11021
imp 11022 89
imp 2779 11023
imp 11024 89
imp 11025 89
imp 2705 11026
mp 11025 2750 2750
intro 11028
intro 11029
mp 11027 2750 11030
intro 11031
dne 11032
mp 11022 2750 2750
intro 11034
intro 11035
mp 11024 11033 11036
intro 11037
dne 11038
spec 11021 1 11039
+ 282 69
= 11041 10870
imp 11042 89
all 11043
imp 11044 89
imp 11045 89
all 11046
imp 11047 89
spec 1820 127 10878
= 11041 10888
imp 11050 89
all 11051
imp 11052 89
imp 11053 89
all 11054
imp 11055 89
+ 599 163
= 11057 10897
imp 11058 89
all 11059
imp 11060 89
imp 11061 89
all 11062
imp 11063 89
= 11057 10906
imp 11065 89
all 11066
imp 11067 89
imp 11068 89
all 11069
imp 11070 89
imp 10913 11071
imp 11064 11072
+ 606 1856
= 11074 1868
imp 11075 89
all 11076
imp 11077 89
imp 11078 89
all 11079
imp 11080 89
= 11074 1859
imp 11082 89
all 11083
imp 11084 89
imp 11085 89
all 11086
imp 11087 89
imp 1866 11088
imp 11081 11089
all 11090
spec 1853 127 10941
spec 11091 17 11092
spec 11073 0 11093
+ 282 70
= 10880 11095
imp 11096 89
all 11097
imp 11098 89
imp 11099 89
all 11100
imp 11101 89
spec 10960 127 10962
= 9896 10976
imp 11104 89
all 11105
imp 11106 89
imp 11107 89
all 11108
imp 11109 89
imp 11110 10913
imp 2843 11111
= 341 606
imp 11113 89
all 11114
imp 11115 89
+ 127 9916
+ 17 9918
= 11117 11118
imp 11119 89
all 11120
imp 11121 89
imp 11122 89
all 11123
imp 11124 89
imp 11125 1866
imp 11116 11126
all 11127
spec 1887 142 10987
spec 11128 17 11129
spec 11112 127 11130
mp 455 11131 2750
+ 142 7836
= 10964 11133
imp 11134 89
all 11135
imp 11136 89
imp 11137 89
all 11138
imp 11139 89
+ 599 9895
= 11141 10976
imp 11142 89
all 11143
imp 11144 89
imp 11145 89
all 11146
imp 11147 89
+ 17 9895
+ 599 8458
= 11149 11150
imp 11151 89
all 11152
imp 11153 89
imp 11154 89
all 11155
imp 11156 89
imp 11148 11157
+ 17 9916
= 11159 9919
imp 11160 89
all 11161
imp 11162 89
imp 11163 89
all 11164
imp 11165 89
imp 11125 11166
all 11167
spec 1878 142 2750
spec 11168 127 11169
spec 11158 17 11170
mp 11140 11171 2750
mp 9892 11132 11172
mp 11102 11103 11173
mp 11056 11094 11174
mp 503 11008 2750
mp 10887 11175 11176
mp 11048 11049 11177
mp 584 11040 11178
mp 455 11179 2750
intro 11180
intro 11181
gen 11182
mp 1903 11019 11183
intro 11184
mp 1906 11018 11185
intro 11186
intro 11187
intro 11188
gen 11189
gen 11190
gen 11191
gen 11192
mp 1915 10868 11193
intro 11194
+ 0 1858
= 1857 11196
imp 11197 89
all 11198
imp 11199 89
imp 11200 89
all 11201
imp 11202 89
+ 17 6618
= 11204 1812
imp 11205 89
all 11206
imp 11207 89
spec 11201 0 2750
+ 5 6605
= 11210 10870
spec 11206 1 2750
= 11204 1
+ 0 163
= 1 11214
= 11214 1
+ 0 5647
spec 3 5647 2750
= 11214 2
refl 10870
law 11220
subst 11219 70 5647 5771 11221
subst 11216 11217 5647 11218 11222
subst 11215 10870 5647 11223 11221
subst 5765 5647 10870 11224 5771
subst 9005 70 5 2750 9007
subst 1967 70 10870 11225 11226
= 11204 25
refl 11210
law 11229
subst 11228 6605 0 10052 11230
subst 11213 5670 5 7481 11231
subst 11213 5 10870 11227 11232
mp 11211 11212 11233
intro 11234
mp 11208 11209 11235
intro 11236
mp 11203 2750 11237
intro 11238
gen 11239
mp 999 2750 11240
intro 11241
dne 11242
intro 11243
gen 11244
gen 11245
mp 1892 11195 11246
intro 11247
+ 127 7836
= 9884 11249
imp 11250 89
all 11251
imp 11252 89
imp 11253 89
all 11254
imp 11255 89
+ 142 8458
= 9896 11257
imp 11258 89
all 11259
imp 11260 89
imp 11261 89
all 11262
imp 11263 89
+ 599 9916
+ 282 9918
= 11265 11266
imp 11267 89
all 11268
imp 11269 89
imp 11270 89
all 11271
imp 11272 89
* 606 436
+ 282 11274
= 11275 11257
imp 11276 89
all 11277
imp 11278 89
spec 11271 69 2750
* 599 69
+ 142 11281
* 599 70
+ 127 11283
= 11282 11284
spec 11277 70 2750
= 11275 1
* 6396 5
+ 142 11288
* 606 127
* 11290 17
+ 282 11291
= 11292 1
+ 282 6396
= 11294 1
= 9884 1
+ 127 9219
* 11290 5
+ 142 11298
= 11299 1
* 17 599
* 1 11301
+ 11302 127
* 606 163
+ 142 11304
= 1 11305
= 11305 1
+ 127 11302
spec 6044 11302 6045
= 11305 143
= 11304 1
* 599 5647
* 606 2207
= 11313 1
* 1 6396
* 5 11290
= 11316 59
* 1 606
= 8458 11318
spec 66 599 2750
spec 11319 17 11320
refl 11315
law 11322
subst 11317 6396 11301 11321 11323
* 1 599
* 11325 17
* 845 1
* 5 8458
= 11327 11328
spec 85 599 9489
spec 11329 17 11330
* 7836 17
* 9895 127
= 11333 1110
spec 11319 1 11320
refl 11332
law 11336
subst 11334 7836 11325 11335 11337
= 1 11333
* 9895 1
* 606 59
= 11340 11341
* 9916 1
* 777 59
= 11343 11344
all 11345
spec 86 599 2750
spec 11346 1 11347
spec 11342 17 11348
subst 11339 11332 11312 11349 11337
subst 11314 11332 11326 11338 11350
subst 11314 11326 11315 11331 11351
subst 11314 11315 11302 11324 11352
= 11304 8458
refl 11283
law 11355
subst 11354 70 5647 5771 11356
subst 11311 11312 11302 11353 11357
refl 11284
law 11359
subst 11310 11283 11302 11358 11360
subst 11307 11308 11303 11309 11361
subst 11306 11284 11303 11362 11360
= 11299 143
= 11298 1
* 11301 1
* 5227 5
= 11367 1
* 17 11325
* 127 845
= 11370 1
* 5647 599
spec 9518 599 9519
* 70 599
* 163 606
= 11375 11318
refl 11374
law 11377
subst 11376 70 5647 5771 11378
= 1 11375
spec 9390 599 9529
subst 11380 11374 11369 11381 11378
subst 11371 11374 11372 11379 11382
subst 11371 11372 11302 11373 11383
* 17 7836
* 127 9895
= 11386 341
refl 11385
law 11388
subst 11387 7836 11325 11335 11389
* 5227 1
* 127 8458
= 11391 11392
spec 9527 599 9528
spec 11393 1 11394
subst 11368 11385 11369 11390 11395
subst 11368 11369 11302 11384 11396
= 11298 64
refl 9219
law 11399
subst 11398 6396 11301 11321 11400
subst 11365 11366 11302 11397 11401
refl 11297
law 11403
subst 11364 9219 11302 11402 11404
subst 11300 11308 11303 11309 11405
subst 11300 11303 11284 11363 11406
+ 142 64
= 9884 11408
= 1 11290
refl 6396
law 11411
subst 11410 6396 282 2750 11412
refl 1826
law 11414
subst 11409 282 6396 11413 11415
subst 11296 11297 11284 11407 11416
subst 11295 1826 11284 11417 2750
+ 282 5647
= 11292 11419
refl 11289
law 11421
subst 11420 6396 282 2750 11422
subst 11293 1824 11284 11418 11423
* 5 11301
+ 11425 142
= 1 11292
+ 142 11425
= 1307 10663
spec 15 142 2750
spec 11429 11425 11430
= 11292 1307
= 11291 1
* 11301 5
* 5227 17
= 11435 1
* 17 1005
* 17 606
* 127 11438
= 11439 1
* 2593 599
= 9511 9534
spec 9391 17 9392
spec 11442 599 11443
* 69 599
* 436 606
= 11446 11318
refl 11445
law 11448
subst 11447 69 2593 8896 11449
= 1 11446
= 2045 9467
spec 9527 5 9528
spec 11452 599 11453
subst 11451 11445 11437 11454 11449
subst 11440 11445 11441 11450 11455
subst 11440 11441 11425 11444 11456
* 17 7026
* 127 7038
= 11459 341
spec 11319 5 11320
refl 11458
law 11462
subst 11460 7026 1005 11461 11463
spec 11393 5 11394
subst 11436 11458 11437 11464 11465
subst 11436 11437 11425 11457 11466
= 11291 5647
refl 11288
law 11469
subst 11468 6396 11301 11321 11470
subst 11433 11434 11425 11467 11471
subst 11432 11288 11425 11472 11422
subst 11293 11428 11426 11431 11473
subst 11427 11289 11426 11474 11422
= 11275 1307
= 11274 1
* 599 2593
* 606 2091
= 11479 1
* 5 6396
* 17 11290
= 11482 70
refl 11481
law 11484
subst 11483 6396 11301 11321 11485
* 1005 17
* 11438 1
* 17 8458
= 11488 11489
spec 9391 599 9392
spec 11490 17 11491
* 7026 17
* 7038 127
= 11494 1110
refl 11493
law 11496
subst 11495 7026 1005 11461 11497
= 1 11494
* 7038 1
* 606 70
= 11500 11501
spec 11346 5 11347
spec 11502 17 11503
subst 11499 11493 11478 11504 11497
subst 11480 11493 11487 11498 11505
subst 11480 11487 11481 11492 11506
subst 11480 11481 11425 11486 11507
= 11274 8458
refl 11281
law 11510
subst 11509 69 2593 8896 11511
subst 11477 11478 11425 11508 11512
refl 11282
law 11514
subst 11476 11281 11425 11513 11515
subst 11287 11428 11426 11431 11516
subst 11287 11426 11289 11475 11517
subst 11287 11289 11284 11424 11518
mp 11285 11286 11519
intro 11520
mp 11279 11280 11521
intro 11522
mp 11273 2750 11523
intro 11524
gen 11525
mp 1829 2750 11526
intro 11527
dne 11528
mp 11264 2750 11529
intro 11530
gen 11531
mp 1832 2750 11532
intro 11533
dne 11534
mp 11256 2750 11535
intro 11536
gen 11537
mp 1882 2750 11538
intro 11539
dne 11540
intro 11541
intro 11542
gen 11543
gen 11544
gen 11545
gen 11546
mp 1889 11248 11547
intro 11548
spec 9890 1 2750
= 1859 1857
spec 9878 5 2750
+ 142 6383
= 1 11553
refl 1857
law 11555
subst 11554 1857 1859 2750 11556
mp 11551 11552 11557
intro 11558
mp 9880 11550 11559
intro 11560
mp 9892 2750 11561
intro 11562
gen 11563
mp 1862 2750 11564
intro 11565
dne 11566
mp 9883 2750 11567
intro 11568
gen 11569
mp 1865 2750 11570
intro 11571
dne 11572
intro 11573
gen 11574
gen 11575
gen 11576
mp 1879 11549 11577
intro 11578
= 10964 11249
imp 11580 89
all 11581
imp 11582 89
imp 11583 89
all 11584
imp 11585 89
= 11141 11257
imp 11587 89
all 11588
imp 11589 89
imp 11590 89
all 11591
imp 11592 89
+ 606 9916
= 11594 11266
imp 11595 89
all 11596
imp 11597 89
imp 11598 89
all 11599
imp 11600 89
* 810 5
+ 777 11602
* 810 1
+ 599 11604
= 11603 11605
imp 11606 89
all 11607
imp 11608 89
imp 11609 89
all 11610
imp 11611 89
* 777 148
+ 606 11613
= 11614 11266
imp 11615 89
all 11616
imp 11617 89
spec 11610 150 2750
* 606 150
+ 599 11620
* 606 25
+ 142 11622
= 11621 11623
spec 11616 25 2750
= 11614 1
+ 599 11290
+ 11627 9895
* 777 142
+ 606 11629
* 777 17
+ 11630 11631
= 11632 1
+ 282 7038
+ 11634 9895
+ 599 10373
+ 11636 11631
= 11637 1
+ 9896 7038
+ 599 11631
+ 11640 10373
= 11641 1
+ 11257 7038
+ 282 9916
+ 11644 10373
= 11645 1
+ 11438 142
+ 11318 11647
* 777 150
+ 282 11649
= 1 11650
= 11650 1
+ 11318 11438
+ 142 11653
+ 939 5258
+ 282 11655
= 11656 1
+ 142 11438
+ 11318 11658
+ 282 5258
+ 939 11660
+ 939 1
= 11661 11662
spec 11429 11438 11430
refl 11659
law 11665
subst 11663 11658 11647 11664 11666
+ 282 11662
+ 939 1307
= 11668 11669
+ 599 8
+ 5 3856
= 11671 11672
all 11673
spec 34 142 2750
spec 11674 11318 11675
spec 11670 11438 11676
subst 11657 11659 11648 11667 11677
= 11650 1307
= 11649 1
* 606 42
+ 5 127
* 777 11682
= 11683 1
+ 8458 7038
+ 9916 10373
= 11686 1
+ 11318 7038
+ 939 10373
= 11689 11662
* 1 777
= 9918 11691
spec 66 606 2750
spec 11692 17 11693
refl 11688
law 11695
subst 11690 7038 11438 11694 11696
+ 1 10373
= 11686 11698
spec 11692 1 11693
refl 11685
law 11701
subst 11699 8458 11318 11700 11702
subst 11687 11688 11653 11697 11703
* 777 8
+ 9916 9918
= 11705 11706
* 810 8
+ 11602 11604
= 11708 11709
all 11710
spec 74 606 2750
spec 11711 1 11712
spec 11707 17 11713
subst 11684 11685 11653 11704 11714
= 11649 9918
spec 6816 1 6817
refl 11622
law 11718
subst 11716 25 42 11717 11719
subst 11680 11681 11653 11715 11720
refl 11623
law 11722
subst 11679 11622 11653 11721 11723
subst 11652 11654 11648 11678 11724
subst 11651 11623 11648 11725 11723
+ 11318 142
+ 11727 11438
+ 939 282
+ 11729 5258
= 11730 1
+ 11729 1
= 11732 11669
* 17 810
+ 11734 5
+ 11735 1
+ 11734 8
= 11736 11737
all 11738
spec 23 11318 2750
spec 11739 142 11740
spec 11733 11438 11741
subst 11731 11659 11648 11667 11742
+ 11727 7038
+ 11729 10373
= 11745 11732
refl 11744
law 11747
subst 11746 7038 11438 11694 11748
= 11645 11698
= 11644 1
+ 142 11318
spec 11429 11318 11430
= 11644 1307
refl 11257
law 11755
subst 11754 8458 11318 11700 11756
subst 11751 11752 11727 11753 11757
refl 11643
law 11759
subst 11750 11257 11727 11758 11760
subst 11646 11744 11728 11749 11761
subst 11646 11728 11648 11743 11762
subst 11646 11648 11623 11726 11763
= 11641 11698
refl 11639
law 11766
subst 11765 9896 11257 2750 11767
subst 11642 11643 11623 11764 11768
+ 11438 282
+ 845 11770
= 1 11641
+ 845 282
+ 11773 11438
* 17 777
+ 11775 599
+ 11776 5258
= 11777 1
+ 282 11438
+ 845 11779
+ 599 5258
+ 11775 11781
+ 11775 1
= 11782 11783
+ 1 599
= 3856 11785
spec 15 282 2750
spec 11786 11438 11787
refl 11780
law 11789
subst 11784 11779 11770 11788 11790
+ 11776 1
+ 11775 3856
= 11792 11793
* 127 810
+ 11795 5
+ 11796 1
+ 11795 8
= 11797 11798
all 11799
spec 23 845 2750
spec 11800 282 11801
spec 11794 11438 11802
subst 11778 11780 11771 11791 11803
+ 11773 7038
+ 11776 10373
= 11806 11792
refl 11805
law 11808
subst 11807 7038 11438 11694 11809
= 11640 1
+ 282 845
spec 11786 845 11787
= 11640 3856
spec 11692 5 11693
refl 9896
law 11816
subst 11814 9895 845 11815 11817
subst 11811 11812 11773 11813 11818
subst 11765 9896 11773 11819 11767
subst 11642 11805 11774 11810 11820
subst 11642 11774 11771 11804 11821
subst 11772 11639 11771 11822 11767
+ 11770 845
+ 5258 599
+ 11825 11775
= 11826 1
+ 11438 11773
+ 5258 11783
+ 5258 1
+ 11775 11830
= 11829 11831
* 142 810
+ 11833 8
+ 11833 1
+ 5 11835
= 11834 11836
all 11837
spec 34 11438 2750
spec 11838 845 11839
spec 11832 282 11840
+ 11438 11812
+ 599 11775
+ 5258 11843
= 11844 11830
refl 11842
law 11846
subst 11845 11812 11773 11813 11847
+ 11825 1
+ 5258 3856
= 11849 11850
+ 11833 5
+ 11852 1
= 11853 11834
all 11854
spec 23 11438 2750
spec 11855 282 11856
spec 11851 845 11857
subst 11827 11842 11828 11848 11858
subst 11827 11828 11771 11841 11859
+ 11770 9895
+ 11825 11631
= 11862 11849
refl 11861
law 11864
subst 11863 9895 845 11815 11865
+ 1 11631
= 11637 11867
= 11636 1
= 11636 3856
refl 11634
law 11871
subst 11870 7038 11438 11694 11872
subst 11869 11779 11770 11788 11873
refl 11635
law 11875
subst 11868 11634 11770 11874 11876
subst 11638 11861 11824 11866 11877
subst 11638 11824 11771 11860 11878
subst 11638 11771 11639 11823 11879
subst 11638 11639 11623 11769 11880
= 11632 11867
refl 11628
law 11883
subst 11882 11627 11634 2750 11884
subst 11633 11635 11623 11881 11885
+ 5227 599
+ 845 11887
= 1 11632
+ 11887 845
* 142 777
+ 11891 606
+ 11892 11775
= 11893 1
+ 845 599
+ 5227 11895
+ 11891 11783
+ 11891 1
+ 11775 11898
= 11897 11899
* 282 810
+ 11901 8
+ 11901 1
+ 5 11903
= 11902 11904
all 11905
spec 34 5227 2750
spec 11906 845 11907
spec 11900 599 11908
+ 599 845
+ 5227 11910
+ 606 11775
+ 11891 11912
= 11913 11898
+ 1 606
= 4012 11915
spec 15 599 2750
spec 11916 845 11917
refl 11911
law 11919
subst 11914 11910 11895 11918 11920
+ 11892 1
+ 11891 4012
= 11922 11923
+ 11901 5
+ 11925 1
= 11926 11902
all 11927
spec 23 5227 2750
spec 11928 599 11929
spec 11924 845 11930
subst 11894 11911 11896 11921 11931
subst 11894 11896 11888 11909 11932
+ 11887 9895
+ 11892 11631
= 11935 11922
refl 11934
law 11937
subst 11936 9895 845 11815 11938
= 11630 1
+ 599 5227
spec 11916 5227 11917
= 11630 4012
spec 11692 127 11693
refl 11627
law 11945
subst 11943 11290 5227 11944 11946
subst 11940 11941 11887 11942 11947
subst 11882 11627 11887 11948 11884
subst 11633 11934 11890 11939 11949
subst 11633 11890 11888 11933 11950
subst 11889 11628 11888 11951 11884
+ 845 5227
+ 599 11953
+ 11775 11891
+ 606 11955
= 11956 1
+ 845 11941
+ 606 11891
+ 11775 11959
= 11960 11783
refl 11958
law 11962
subst 11961 11941 11887 11942 11963
+ 606 11783
+ 11775 4012
= 11965 11966
+ 777 8
+ 5 4085
= 11968 11969
all 11970
spec 34 599 2750
spec 11971 845 11972
spec 11967 5227 11973
subst 11957 11958 11888 11964 11974
= 11614 4012
= 11613 1
* 606 11682
+ 17 142
* 777 11979
= 11980 1
+ 9895 11290
+ 11631 11629
= 11983 1
+ 845 11290
+ 11775 11629
= 11986 11783
refl 11985
law 11988
subst 11987 11290 5227 11944 11989
+ 1 11629
= 11983 11991
refl 11982
law 11993
subst 11992 9895 845 11815 11994
subst 11984 11985 11953 11990 11995
* 777 25
+ 11631 9918
= 11997 11998
spec 11711 5 11712
spec 11999 127 12000
subst 11981 11982 11953 11996 12001
= 11613 9918
spec 6044 5 6045
refl 11620
law 12005
subst 12003 150 11682 12004 12006
subst 11977 11978 11953 12002 12007
refl 11621
law 12009
subst 11976 11620 11953 12008 12010
subst 11626 11954 11888 11975 12011
subst 11626 11888 11628 11952 12012
subst 11626 11628 11623 11886 12013
mp 11624 11625 12014
intro 12015
mp 11618 11619 12016
intro 12017
mp 11612 2750 12018
intro 12019
gen 12020
mp 11260 2750 12021
intro 12022
dne 12023
mp 11601 2750 12024
intro 12025
gen 12026
mp 11263 2750 12027
intro 12028
dne 12029
mp 11593 2750 12030
intro 12031
gen 12032
mp 1829 2750 12033
intro 12034
dne 12035
mp 11586 2750 12036
intro 12037
gen 12038
mp 1832 2750 12039
intro 12040
dne 12041
intro 12042
intro 12043
gen 12044
gen 12045
gen 12046
gen 12047
mp 1855 11579 12048
intro 12049
+ 127 161
= 1858 12051
imp 12052 89
all 12053
imp 12054 89
= 1858 161
imp 12056 89
all 12057
imp 12058 89
+ 142 5
= 1825 12060
imp 12061 89
all 12062
imp 12063 89
imp 12064 8423
imp 8050 12065
= 7836 18
imp 12067 89
all 12068
imp 12069 89
imp 12070 8442
imp 7840 12071
all 12072
spec 1809 127 2750
spec 12073 17 12074
spec 12066 163 12075
= 163 163
spec 12057 5 2750
refl 163
law 12079
mp 12077 12078 12080
intro 12081
mp 12059 12076 12082
= 341 1811
spec 12053 1 2750
= 1856 1
= 1 12051
refl 1811
law 12088
subst 12087 1811 1812 2750 12089
+ 0 1856
= 1 12091
= 12091 1
+ 0 1110
spec 3 1110 2750
= 12091 2
refl 1812
law 12097
subst 12096 341 1110 9495 12098
subst 12093 12094 1110 12095 12099
subst 12092 1812 1110 12100 12098
subst 12086 1110 1812 12101 9495
subst 12086 1812 1811 12090 12102
mp 12084 12085 12103
intro 12104
mp 12055 12083 12105
mp 1883 2750 12106
intro 12107
gen 12108
mp 1815 2750 12109
intro 12110
dne 12111
mp 345 2750 12112
intro 12113
gen 12114
mp 1818 2750 12115
intro 12116
dne 12117
intro 12118
gen 12119
gen 12120
mp 1822 12050 12121
intro 12122
+ 5 17
= 341 12124
imp 12125 89
all 12126
imp 12127 89
= 1858 18
imp 12129 89
all 12130
imp 12131 89
imp 12132 2224
imp 8818 12133
= 1825 18
imp 12135 89
all 12136
imp 12137 89
imp 12138 8050
imp 8827 12139
all 12140
spec 1804 17 2750
spec 12141 1 12142
spec 12134 5 12143
mp 1647 12144 2750
spec 7474 1 7475
subst 2224 8 13 12146 2750
mp 12128 12145 12147
intro 12148
intro 12149
gen 12150
gen 12151
gen 12152
mp 1810 12123 12153
intro 12154
+ 127 17
= 1858 12156
imp 12157 89
all 12158
+ 142 127
+ 12160 1
= 12161 142
imp 12162 89
all 12163
imp 12164 89
spec 102 142 2750
subst 7840 0 17 3209 12166
intro 12167
spec 1711 17 2750
+ 127 142
+ 12170 1
+ 0 142
= 12171 12172
imp 12173 89
all 12174
imp 12175 89
+ 12060 1
+ 0 5
= 12177 12178
imp 12179 89
all 12180
imp 12181 89
imp 12182 3494
+ 562 1
= 12184 18
imp 12185 89
all 12186
imp 12187 89
imp 12188 6298
all 12189
spec 181 17 2750
spec 12190 0 12191
spec 12183 127 12192
= 12161 12172
imp 12194 89
all 12195
imp 12196 89
= 12171 12160
imp 12198 89
all 12199
imp 12200 89
+ 142 282
+ 12202 1
+ 282 142
= 12203 12204
imp 12205 89
all 12206
imp 12207 89
+ 12204 1
= 12209 5
imp 12210 89
all 12211
imp 12212 89
= 12203 5
imp 12214 89
all 12215
imp 12216 89
imp 12213 12217
imp 12208 12218
+ 0 127
+ 282 599
+ 12221 1
= 12222 17
imp 12223 89
all 12224
imp 12225 89
= 12222 5
imp 12227 89
all 12228
imp 12229 89
imp 123 12230
imp 12226 12231
all 12232
+ 17 127
spec 140 12234 2750
spec 12233 12156 12235
spec 12219 12220 12236
= 12234 12156
= 12170 1
imp 12239 12217
spec 125 12234 2750
spec 12240 12156 12241
= 1 12160
spec 6044 17 6045
refl 12156
law 12245
subst 12243 12156 12234 12244 12246
mp 12238 12242 12247
mp 12201 12237 12248
= 143 12172
imp 12250 89
all 12251
imp 12252 89
= 12209 282
imp 12254 89
all 12255
imp 12256 89
imp 3498 12213
imp 12257 12258
+ 599 282
+ 12260 1
= 12261 17
imp 12262 89
all 12263
imp 12264 89
= 12261 5
imp 12266 89
all 12267
imp 12268 89
imp 123 12269
imp 12265 12270
all 12271
spec 140 12156 2750
spec 12272 127 12273
spec 12259 12220 12274
mp 12165 12275 2750
= 127 12220
spec 6981 12220 6982
= 1 12172
spec 3 127 2750
refl 12220
law 12281
subst 12279 12220 127 12280 12282
mp 12277 12278 12283
mp 12253 12276 12284
mp 12197 12249 12285
mp 12176 12193 12286
mp 6151 12169 12287
mp 1312 12168 12288
intro 12289
= 10310 142
imp 12291 89
all 12292
imp 12293 89
= 12161 1823
imp 12295 89
all 12296
imp 12297 89
= 12209 6396
imp 12299 89
all 12300
imp 12301 89
= 6397 5
imp 12303 89
all 12304
imp 12305 89
imp 12306 12213
imp 12302 12307
spec 12272 1858 12273
spec 12308 127 12309
= 12156 1858
= 12160 1
imp 12312 12213
spec 125 12156 2750
spec 12313 1858 12314
= 1 1823
refl 1858
law 12317
subst 12316 1858 12156 2750 12318
mp 12311 12315 12319
mp 12298 12310 12320
= 6384 142
imp 12322 89
all 12323
imp 12324 89
= 10310 6383
imp 12326 89
all 12327
imp 12328 89
* 599 127
= 6397 12330
imp 12331 89
all 12332
imp 12333 89
+ 12330 1
= 12335 5
imp 12336 89
all 12337
imp 12338 89
imp 12339 12306
imp 12334 12340
+ 11290 1
= 12342 17
imp 12343 89
all 12344
imp 12345 89
= 12342 5
imp 12347 89
all 12348
imp 12349 89
imp 123 12350
imp 12346 12351
all 12352
spec 140 1858 2750
spec 12353 1856 12354
spec 12341 127 12355
= 4012 606
imp 12357 89
all 12358
imp 12359 89
= 7039 9895
imp 12361 89
all 12362
imp 12363 89
imp 123 12364
imp 12360 12365
all 12366
= 4085 127
imp 12368 89
all 12369
imp 12370 89
+ 11631 1
= 12372 163
imp 12373 89
all 12374
imp 12375 89
imp 123 12376
imp 12371 12377
all 12378
all 12379
spec 172 142 2750
spec 12380 142 12381
spec 12367 1 12382
spec 7032 5 12383
spec 107 142 2750
mp 6382 12384 12385
imp 375 367
spec 221 5 2750
spec 12387 1 12388
mp 215 12389 2750
mp 219 12386 12390
mp 12329 12356 12391
= 1856 127
= 6383 1
imp 12394 12339
spec 125 1856 2750
spec 12395 127 12396
mp 12393 12397 2750
mp 12325 12392 12398
mp 12294 12321 12399
mp 12165 12290 12400
mp 7835 2750 12401
intro 12402
= 7836 142
imp 12404 89
all 12405
imp 12406 89
spec 12405 1 2750
= 9876 12160
+ 1 7026
= 12410 6043
= 7026 142
imp 12411 12412
+ 1 7038
= 12414 13
= 7038 5
imp 12415 12416
all 12417
spec 46 1825 2750
spec 12418 127 12419
spec 12413 142 12420
= 10964 1
+ 6383 1825
+ 12330 7026
= 12424 1
* 282 25
* 599 150
= 12427 1
= 12427 7836
refl 12426
law 12430
subst 12429 25 5 2750 12431
subst 12428 1823 12160 2750 12432
= 1 12427
* 599 128
+ 12330 7836
= 12435 12436
* 606 8
+ 9895 8458
= 12438 12439
all 12440
spec 74 282 2750
spec 12441 17 12442
spec 12437 1 12443
subst 12434 12426 12423 12444 12431
subst 12425 12426 12160 12433 12445
= 10964 12410
= 1 12330
refl 6383
law 12449
subst 12448 6383 142 2750 12450
refl 9876
law 12452
subst 12447 142 6383 12451 12453
subst 12422 12423 12160 12446 12454
mp 12409 12421 12455
mp 7832 12408 12456
intro 12457
mp 12407 2750 12458
intro 12459
gen 12460
mp 122 2750 12461
intro 12462
dne 12463
mp 7835 2750 12464
intro 12465
mp 215 12403 12466
intro 12467
dne 12468
mp 7835 2750 12469
intro 12470
gen 12471
mp 12159 2750 12472
intro 12473
dne 12474
mp 8818 2750 12475
intro 12476
gen 12477
mp 344 2750 12478
intro 12479
dne 12480
intro 12481
intro 12482
gen 12483
gen 12484
gen 12485
mp 1805 12155 12486
intro 12487
mp 1780 2750 2750
intro 12489
intro 12490
mp 1782 2750 12491
intro 12492
dne 12493
mp 371 2750 2750
intro 12495
intro 12496
mp 1779 12494 12497
intro 12498
dne 12499
mp 371 2750 12500
mp 1782 2750 11011
intro 12502
dne 12503
mp 503 2750 12504
imp 584 503
imp 455 12506
all 12507
imp 12508 89
imp 2307 12509
imp 12510 89
imp 12511 89
imp 2705 12512
mp 12511 2750 2750
intro 12514
intro 12515
mp 12513 2750 12516
intro 12517
dne 12518
mp 12508 2750 2750
intro 12520
intro 12521
mp 12510 12519 12522
intro 12523
dne 12524
spec 12507 1 12525
mp 584 12526 2750
mp 503 12527 2750
intro 12528
intro 12529
gen 12530
mp 1786 12505 12531
intro 12532
mp 1789 12501 12533
intro 12534
intro 12535
gen 12536
gen 12537
gen 12538
mp 1796 12488 12539
intro 12540
imp 1750 89
all 12542
imp 12543 89
imp 10095 89
all 12545
imp 12546 89
spec 12545 1 2750
imp 1925 10095
imp 1965 10125
all 12550
imp 10216 10151
all 12552
all 12553
spec 1754 127 2750
spec 12554 17 12555
spec 12551 5 12556
spec 12549 1 12557
mp 1727 12558 2750
mp 1750 12548 12559
intro 12560
mp 12547 2750 12561
intro 12562
gen 12563
mp 1729 2750 12564
intro 12565
dne 12566
mp 12544 2750 12567
intro 12568
gen 12569
mp 1732 10767 12570
intro 12571
dne 12572
mp 1772 2750 12573
intro 12574
= 5 5
imp 206 12576
+ 59 17
= 12578 17
imp 12579 89
all 12580
imp 12581 89
imp 12582 89
imp 201 12583
imp 12584 89
imp 332 12585
imp 12586 89
imp 12577 12587
imp 12588 89
spec 1770 5 2750
intro 3218
mp 12577 2750 12591
mp 12586 12592 10825
intro 12593
mp 12589 12590 12594
intro 12595
mp 1772 2750 12596
intro 12597
mp 207 12575 12598
intro 12599
dne 12600
gen 12601
gen 12602
mp 1774 12541 12603
intro 12604
mp 1738 2750 10854
mp 510 2750 10848
spec 1741 5 2750
mp 1726 2750 10231
intro 12609
dne 12610
mp 1724 12608 12611
intro 12612
mp 1743 12607 12613
intro 12614
intro 12615
mp 1747 12606 12616
intro 12617
intro 12618
gen 12619
gen 12620
gen 12621
gen 12622
mp 1755 12605 12623
intro 12624
spec 425 1 2750
mp 332 12626 2750
imp 10008 89
all 12628
imp 12629 89
imp 10021 89
all 12631
imp 12632 89
= 7 183
imp 12634 89
all 12635
imp 12636 89
+ 10570 5
= 12638 142
imp 12639 89
all 12640
imp 12641 89
imp 12642 89
imp 12637 12643
imp 12644 89
imp 12645 89
all 12646
spec 403 1 2750
spec 402 17 12648
+ 2251 1
= 12650 282
imp 12651 89
imp 9676 12652
imp 12653 89
imp 12654 89
all 12655
imp 12656 89
imp 12657 89
all 12658
imp 12659 89
= 7 650
imp 12661 89
all 12662
imp 12663 89
+ 655 1
= 12665 599
imp 12666 89
imp 12664 12667
imp 12668 89
imp 12669 89
all 12670
imp 12671 89
imp 12672 89
all 12673
imp 12674 89
spec 12673 1 2750
imp 673 12640
imp 12677 89
spec 12655 5 2750
mp 673 2750 2750
mp 12639 12680 2750
intro 12681
mp 12678 12679 12682
intro 12683
mp 12657 12676 12684
intro 12685
mp 12675 2750 12686
intro 12687
gen 12688
mp 12641 2750 12689
intro 12690
dne 12691
intro 12692
mp 12642 2750 2750
intro 12694
intro 12695
mp 12644 2750 12696
intro 12697
dne 12698
mp 12642 12693 12699
intro 12700
mp 12637 2750 2750
intro 12702
intro 12703
mp 12644 2750 12704
intro 12705
dne 12706
mp 12637 12701 12707
intro 12708
mp 12645 12709 2750
mp 12660 2750 12710
intro 12711
gen 12712
mp 12647 12649 12713
intro 12714
dne 12715
subst 12633 208 5 4676 12716
mp 12630 2750 12717
intro 12718
gen 12719
mp 211 12627 12720
intro 12721
dne 12722
intro 12723
gen 12724
gen 12725
mp 1736 12625 12726
intro 12727
mp 102 2750 9326
spec 92 1 2750
mp 92 2750 12730
intro 2750
intro 12732
gen 12733
mp 1715 12731 12734
intro 12735
mp 1718 12729 12736
intro 12737
gen 12738
mp 1722 12728 12739
intro 12740
spec 228 0 7743
mp 1710 12742 2750
mp 112 12743 6666
intro 12744
gen 12745
mp 1712 12741 12746
intro 12747
spec 1700 1 2750
spec 1699 51 12749
mp 1705 12750 2750
mp 97 12751 9035
intro 12752
gen 12753
mp 1707 12748 12754
intro 12755
imp 207 136
imp 1647 12757
spec 1003 5 2750
spec 12758 1 12759
mp 1000 12760 2750
mp 207 12761 2750
mp 123 3822 12762
spec 1003 1 2750
spec 1002 5 12764
mp 371 12765 2750
mp 1614 12766 2750
mp 219 12763 12767
mp 119 2750 12768
intro 12769
subst 119 0 5 7287 2750
intro 12771
= 48 17
imp 12773 89
all 12774
imp 12775 89
spec 1612 5 2750
subst 503 1 0 2750 2750
mp 12776 12777 12778
mp 937 12772 12779
subst 1573 1 5 12780 4545
mp 119 2750 12781
intro 12782
mp 207 12770 12783
intro 12784
dne 12785
mp 119 2750 12786
intro 12787
subst 1967 0 1 4748 2750
intro 12789
spec 1612 1 2750
subst 371 5 0 2750 2750
mp 1611 12791 12792
mp 206 12790 12793
mp 119 2750 12794
intro 12795
mp 1614 12788 12796
intro 12797
dne 12798
intro 12799
intro 12800
gen 12801
gen 12802
mp 1701 12756 12803
intro 12804
imp 1666 1020
all 12806
all 12807
imp 12808 1685
imp 12809 89
imp 12810 89
imp 262 12811
imp 12812 89
imp 12813 89
all 12814
imp 12815 89
imp 12816 89
all 12817
imp 12818 89
s 8868
+ 12820 1
= 12821 1671
imp 12822 89
all 12823
imp 12824 89
+ 1676 8868
= 17 12826
imp 12827 89
all 12828
imp 12829 89
imp 12830 89
imp 12825 12831
imp 12832 89
imp 12833 89
imp 12808 12834
imp 12835 89
imp 12836 89
imp 262 12837
imp 12838 89
imp 12839 89
all 12840
imp 12841 89
imp 12842 89
all 12843
imp 12844 89
imp 1047 12845
spec 917 1 2750
spec 916 0 12847
spec 12846 51 12848
spec 317 1 2750
mp 317 12849 12850
subst 12819 55 1 5685 12851
gen 12852
mp 1697 12805 12853
intro 12854
mp 1551 7794 2750
mp 1521 2750 2750
intro 12857
intro 12858
mp 1523 12856 12859
intro 12860
dne 12861
mp 1520 12862 12497
intro 12863
dne 12864
mp 371 2750 12865
intro 12866
mp 1550 2750 2750
intro 12868
intro 12869
mp 1554 2750 12870
intro 12871
dne 12872
mp 1549 12873 2750
subst 1573 1 51 12874 4545
subst 503 51 1 12875 9033
mp 371 2750 12876
intro 12877
mp 1551 12867 12878
intro 12879
dne 12880
intro 12881
gen 12882
gen 12883
mp 1662 12855 12884
intro 12885
imp 1541 1579
spec 1654 5 2750
spec 12887 1 12888
mp 1524 12889 12856
intro 12890
gen 12891
intro 12892
gen 12893
mp 1659 12886 12894
intro 12895
spec 1642 1 2750
mp 1639 2750 2750
intro 12898
intro 12899
mp 1641 12897 12900
intro 12901
dne 12902
mp 2313 2750 2750
intro 12904
intro 12905
mp 2315 2750 12906
intro 12907
dne 12908
mp 2310 2750 2750
intro 12910
intro 12911
mp 2312 12909 12912
intro 12913
dne 12914
spec 2309 1 12915
mp 1514 12916 2750
mp 466 12917 2750
imp 1647 1000
imp 2307 12919
spec 1650 5 7843
spec 12920 17 12921
mp 371 12922 2750
mp 2307 12923 2750
mp 503 12918 12924
intro 12925
intro 12926
intro 12927
gen 12928
mp 1634 7799 12929
intro 12930
mp 1637 12903 12931
intro 12932
mp 1518 2750 2750
intro 12934
intro 12935
mp 1520 2750 12936
intro 12937
dne 12938
mp 1518 12933 12939
intro 12940
mp 1520 2750 12497
intro 12942
dne 12943
mp 371 12941 12944
intro 12945
mp 1523 2750 12859
intro 12947
dne 12948
mp 1521 12946 12949
intro 12950
mp 1523 2750 7801
intro 12952
dne 12953
mp 1514 12951 12954
intro 12955
mp 1524 12956 2750
intro 12957
gen 12958
gen 12959
mp 1655 12896 12960
intro 12961
= 9500 17
spec 7833 59 2750
* 282 69
= 12965 1
* 6383 5
= 12967 1
= 12967 64
refl 9258
law 12970
subst 12969 1856 127 2750 12971
subst 12968 341 17 2750 12972
= 1 12967
* 282 70
= 9213 12975
* 7026 1
* 599 59
= 12977 12978
all 12979
spec 86 142 2750
spec 12980 5 12981
spec 12976 1 12982
subst 12974 9258 9500 12983 12971
subst 12966 9258 17 12973 12984
mp 12963 12964 12985
intro 12986
mp 7835 2750 12987
intro 12988
gen 12989
mp 344 2750 12990
intro 12991
dne 12992
mp 8818 2750 12993
intro 12994
gen 12995
mp 344 2750 12996
intro 12997
dne 12998
intro 12999
intro 13000
gen 13001
gen 13002
gen 13003
mp 1652 12962 13004
intro 13005
mp 1578 2750 7801
intro 13007
dne 13008
mp 1514 2750 13009
mp 371 7783 2750
mp 1514 13011 2750
mp 466 13012 2750
mp 2220 13013 2750
intro 13014
intro 13015
intro 13016
gen 13017
mp 1634 13010 13018
intro 13019
intro 13020
mp 1638 2750 13021
spec 1629 1 2750
mp 1514 13023 2750
mp 1580 13024 2750
imp 510 1515
imp 1514 13026
spec 13027 1 2750
mp 1514 13028 2750
mp 466 13029 2750
mp 371 13030 2750
intro 13031
mp 466 2750 2750
intro 13033
intro 13034
mp 1620 2750 13035
intro 13036
dne 13037
mp 466 13032 13038
intro 13039
mp 1620 2750 7801
intro 13041
dne 13042
mp 1514 13040 13043
intro 13044
mp 1621 2750 2750
intro 13046
intro 13047
mp 1623 2750 13048
intro 13049
dne 13050
mp 1621 13045 13051
intro 13052
mp 1623 2750 12497
intro 13054
dne 13055
mp 371 13053 13056
intro 13057
mp 1624 13058 2750
mp 89 2750 13059
intro 13060
gen 13061
mp 1626 13025 13062
intro 13063
dne 13064
intro 13065
dne 13066
intro 13067
mp 1634 2750 2750
intro 13069
intro 13070
mp 1636 2750 13071
intro 13072
dne 13073
mp 1634 13068 13074
intro 13075
mp 1636 2750 7801
intro 13077
dne 13078
mp 1514 13076 13079
intro 13080
mp 1637 13081 2750
intro 13082
mp 1639 13022 13083
intro 13084
gen 13085
mp 1643 13006 13086
intro 13087
spec 1606 1 2750
mp 1514 13089 2750
mp 1580 13090 2750
imp 510 89
imp 1514 13092
imp 13093 89
imp 13094 89
imp 503 13095
imp 13096 89
imp 13097 89
all 13098
imp 13099 89
spec 13098 1 2750
spec 7213 1 7214
spec 1617 1 2750
spec 1616 5 13103
mp 371 13104 2750
= 0 5
spec 3203 5 3204
spec 5611 5 5612
mp 5609 13108 5614
mp 1589 13109 2750
mp 328 13107 13110
mp 13106 13111 7287
intro 13112
mp 1614 13105 13113
mp 206 13114 10763
intro 13115
mp 3202 10762 13116
mp 332 13102 13117
subst 1048 51 1 2750 7231
mp 1048 2750 13119
intro 13120
mp 6435 13118 13121
mp 1514 2750 13122
spec 225 1 2750
spec 224 5 13124
mp 1614 12766 13113
mp 219 13125 13126
mp 1595 13127 2750
mp 466 13123 13128
intro 13129
mp 1621 12495 13130
intro 13131
mp 1624 13101 13132
intro 13133
intro 13134
mp 1595 2750 2750
intro 13136
intro 13137
mp 1597 2750 13138
intro 13139
dne 13140
mp 1595 13135 13141
intro 13142
mp 1436 2750 2750
intro 13144
intro 13145
mp 1597 2750 13146
intro 13147
dne 13148
mp 1436 13143 13149
intro 13150
mp 1598 2750 2750
intro 13152
intro 13153
mp 1600 2750 13154
intro 13155
dne 13156
mp 1598 13151 13157
intro 13158
mp 1600 2750 12497
intro 13160
dne 13161
mp 371 13159 13162
intro 13163
mp 1601 13164 2750
mp 13100 2750 13165
intro 13166
gen 13167
mp 1603 13091 13168
intro 13169
dne 13170
intro 13171
intro 13172
gen 13173
mp 1630 13088 13174
intro 13175
mp 206 2750 12793
intro 13177
intro 13178
intro 13179
gen 13180
gen 13181
mp 1618 13176 13182
intro 13183
spec 49 1 2750
= 1 10247
refl 48
law 13187
subst 13186 48 5 2750 13188
subst 1967 48 0 13185 13189
mp 937 2750 13190
intro 13191
gen 13192
mp 1610 2750 13193
intro 13194
dne 13195
intro 13196
gen 13197
mp 1613 13184 13198
intro 13199
imp 1756 89
imp 13201 89
imp 1436 13202
imp 13203 89
imp 13204 89
imp 503 13205
imp 13206 89
imp 13207 89
all 13208
imp 13209 89
spec 13208 1 2750
mp 1595 13144 2750
intro 13212
mp 1598 12495 13213
intro 13214
mp 1601 13211 13215
intro 13216
mp 13210 2750 13217
intro 13218
dne 13219
intro 13220
intro 13221
gen 13222
mp 1576 7799 13223
intro 13224
mp 1579 2750 13225
intro 13226
dne 13227
intro 13228
intro 13229
gen 13230
mp 1607 13200 13231
intro 13232
imp 1968 1580
imp 1562 13234
imp 1647 13235
spec 1584 5 2750
spec 13236 1 13237
mp 1000 13238 2750
= 51 5
spec 6436 5 6437
mp 1589 13241 2750
subst 1756 5 51 2750 3218
mp 13240 13242 13243
intro 13244
mp 1551 13239 13245
imp 4312 1968
spec 204 5 2750
spec 13247 1 13248
mp 201 13249 2750
mp 202 13246 13250
intro 13251
intro 13252
intro 13253
gen 13254
gen 13255
mp 1594 13233 13256
intro 13257
mp 1576 2750 2750
intro 13259
intro 13260
mp 1578 2750 13261
intro 13262
dne 13263
spec 1575 5 13264
mp 1000 13265 2750
mp 1551 13266 2750
mp 119 2750 13267
intro 13268
intro 13269
intro 13270
intro 13271
gen 13272
gen 13273
mp 1585 13258 13274
intro 13275
mp 1538 2750 2750
intro 13277
intro 13278
mp 1540 2750 13279
intro 13280
dne 13281
mp 1535 2750 2750
intro 13283
intro 13284
mp 1537 13282 13285
intro 13286
dne 13287
spec 1534 5 13288
mp 1589 13289 2750
mp 201 13290 2750
mp 2307 13291 2750
intro 13292
mp 1563 2750 2750
intro 13294
intro 13295
mp 1565 2750 13296
intro 13297
dne 13298
mp 1562 13299 2750
mp 1541 13293 13300
intro 13301
mp 924 4316 13302
mp 219 2750 13303
intro 13304
mp 1561 2750 2750
intro 13306
intro 13307
mp 1565 2750 13308
intro 13309
dne 13310
mp 1560 13311 2750
subst 1573 1 51 13312 4545
subst 367 51 1 13313 13110
mp 219 2750 13314
intro 13315
mp 1562 13305 13316
intro 13317
dne 13318
intro 13319
gen 13320
intro 13321
intro 13322
gen 13323
gen 13324
mp 1572 13276 13325
intro 13326
spec 1547 1 2750
spec 1546 1 13328
mp 332 13102 10766
mp 6435 13330 13121
mp 1514 13329 13331
mp 92 13332 12730
imp 3357 89
spec 3356 1 2750
mp 1549 2750 2750
intro 13336
dne 13337
intro 13338
mp 1550 2750 13339
mp 1552 13340 12732
intro 13341
mp 1555 13335 13342
intro 13343
mp 13334 2750 13344
intro 13345
gen 13346
mp 1526 13333 13347
intro 13348
dne 13349
mp 1558 2750 13350
intro 13351
* 246 1
= 13353 5
imp 13354 89
all 13355
imp 13356 89
spec 1546 246 13328
mp 1452 13358 3700
* 246 0
= 13360 0
= 13353 0
imp 13362 89
spec 13363 0 2750
= 13360 1
* 7115 0
mul0 7115
law 13367
* 1 0
= 13360 13369
refl 13360
law 13371
subst 13370 246 7115 7158 13372
subst 13365 13366 0 13368 13373
mp 13361 13364 13374
intro 13375
subst 13357 0 1 4748 13376
mp 13357 13359 13377
mp 1526 13378 13347
intro 13379
dne 13380
mp 1558 2750 13381
intro 13382
mp 207 13352 13383
intro 13384
dne 13385
mp 1558 2750 13386
intro 13387
= 51 51
imp 1048 13389
= 7 51
imp 13391 89
all 13392
imp 13393 89
imp 13394 1631
imp 1514 13395
all 13396
imp 13397 89
imp 97 13398
imp 13399 89
imp 13400 89
imp 1447 13401
imp 13402 89
imp 1436 13403
imp 13404 89
imp 13390 13405
imp 13406 89
spec 1556 51 2750
intro 7231
mp 13390 2750 13409
mp 1048 2750 2750
intro 13411
dne 13412
intro 13413
mp 13404 13410 13414
intro 13415
mp 13407 13408 13416
intro 13417
mp 1558 2750 13418
intro 13419
mp 1436 13388 13420
intro 13421
dne 13422
gen 13423
mp 1559 13327 13424
intro 13425
= 7 6
imp 13427 89
all 13428
imp 13429 89
imp 12637 1515
imp 1514 13431
imp 1544 89
spec 1530 5 2750
mp 13433 13434 2750
spec 1535 208 13435
spec 13432 1 13436
mp 1514 13437 2750
spec 107 208 2750
mp 13430 13438 13439
mp 371 13440 2750
intro 13441
dne 13442
intro 13443
intro 13444
gen 13445
gen 13446
mp 1548 13426 13447
intro 13448
all 13432
imp 1518 13450
all 13451
= 7 0
imp 13453 89
all 13454
imp 13455 89
imp 13456 1631
imp 1514 13457
all 13458
ind 1518
spec 196 1 2750
imp 112 201
imp 266 13462
spec 5650 0 5652
spec 13463 1 13464
mp 13456 13465 2750
mp 112 13466 6666
mp 195 13461 13467
intro 13468
intro 13469
intro 13470
gen 13471
mp 13459 13460 13472
imp 7759 89
all 13474
imp 13475 89
spec 13474 5 2750
spec 354 5 9677
mp 12637 13478 2750
mp 219 7744 13479
mp 1619 3824 2750
mp 123 13480 13481
subst 1514 1 5 13482 2750
mp 1589 2750 13483
subst 584 1 5 13482 2750
mp 2307 2750 13485
mp 2310 13486 2750
intro 13487
mp 2313 13484 13488
intro 13489
mp 2316 13477 13490
intro 13491
mp 13476 2750 13492
mp 89 2750 13493
intro 13494
spec 2309 1 2750
mp 1514 13496 2750
mp 466 13497 2750
mp 503 13498 2750
mp 89 2750 13499
intro 13500
mp 1619 13495 13501
intro 13502
dne 13503
intro 13504
intro 13505
intro 13506
gen 13507
intro 13508
gen 13509
mp 13452 13473 13510
intro 13511
gen 13512
mp 1531 13449 13513
intro 13514
imp 1232 1468
all 13516
all 13517
imp 13518 1348
imp 13519 89
imp 13520 89
imp 262 13521
imp 13522 89
imp 13523 89
all 13524
imp 13525 89
imp 13526 89
all 13527
imp 13528 89
imp 13529 89
all 13530
imp 1482 89
all 13532
imp 13533 89
spec 922 246 2750
spec 13534 17 13535
imp 1447 1312
imp 13529 2759
imp 13538 89
imp 13539 89
all 13540
imp 13541 89
imp 447 13542
imp 1452 13543
imp 13544 89
imp 1315 13545
imp 13546 89
imp 13547 89
imp 13537 13548
imp 13549 89
imp 3036 1468
all 13551
all 13552
imp 13553 3079
imp 13554 89
imp 13555 89
imp 262 13556
imp 13557 89
imp 13558 89
all 13559
imp 13560 89
imp 13561 89
all 13562
imp 13563 89
imp 451 10546
imp 13564 13565
imp 13550 13566
imp 1452 13567
imp 1447 1314
imp 13564 2821
imp 13570 89
imp 13571 89
all 13572
imp 13573 89
imp 1293 13574
imp 1452 13575
imp 13576 89
imp 4322 13577
imp 13578 89
imp 13579 89
imp 13569 13580
imp 13581 89
imp 1363 9582
imp 1482 13583
imp 13582 13584
imp 1452 13585
all 13586
imp 3538 1312
imp 13529 3569
imp 13589 89
imp 13590 89
all 13591
imp 13592 89
imp 3543 13593
imp 1452 13594
imp 13595 89
imp 13588 13596
imp 13597 89
imp 13598 89
imp 13537 13599
imp 13600 89
imp 2812 462
imp 1482 13602
imp 13601 13603
imp 1452 13604
all 13605
all 13606
imp 1482 1404
imp 13550 13608
imp 1452 13609
all 13610
all 13611
all 13612
spec 1411 246 2750
spec 13613 17 13614
spec 13607 5 13615
spec 13587 127 13616
spec 13568 1 13617
mp 1452 13618 3700
mp 3659 13619 2750
mp 13529 13620 2750
imp 13553 3055
imp 13622 89
imp 13623 89
imp 262 13624
imp 13625 89
imp 13626 89
all 13627
imp 13628 89
imp 13629 89
all 13630
imp 13631 89
imp 7912 123
imp 13632 13633
imp 4360 1468
all 13635
all 13636
imp 13637 8159
imp 13638 89
imp 13639 89
imp 262 13640
imp 13641 89
imp 13642 89
all 13643
imp 13644 89
imp 13645 89
all 13646
imp 13647 89
imp 7940 123
imp 13648 13649
all 13650
imp 3546 1134
imp 13652 89
imp 13653 89
imp 262 13654
imp 13655 89
imp 13656 89
all 13657
imp 13658 89
imp 13659 89
all 13660
imp 13661 89
imp 5384 123
imp 13662 13663
all 13664
all 13665
imp 13662 1424
all 13667
all 13668
all 13669
imp 1514 13670
spec 1430 246 2750
spec 13671 142 13672
mp 1306 2750 2750
intro 13674
intro 13675
mp 2934 2750 13676
intro 13677
dne 13678
mp 1306 13673 13679
spec 13666 127 13680
spec 13651 1 13681
spec 13634 17 13682
mp 13529 13683 2750
mp 2302 13684 2750
mp 367 13621 13685
mp 6477 2750 13686
intro 13687
gen 13688
mp 13531 13536 13689
intro 13690
dne 13691
intro 13692
intro 13693
intro 13694
gen 13695
gen 13696
gen 13697
gen 13698
mp 1510 13515 13699
intro 13700
imp 5049 8502
imp 13702 89
imp 13703 89
imp 262 13704
imp 13705 89
imp 13706 89
all 13707
imp 13708 89
imp 13709 89
all 13710
imp 13711 89
imp 2206 123
imp 13712 13713
all 13714
all 13715
imp 1427 13716
all 13717
= 649 249
imp 13719 89
all 13720
imp 13721 89
+ 254 142
= 17 13723
imp 13724 89
all 13725
imp 13726 89
imp 13727 89
imp 13722 13728
imp 13729 89
imp 13730 89
imp 4723 13731
imp 13732 89
imp 13733 89
imp 262 13734
imp 13735 89
imp 13736 89
all 13737
imp 13738 89
imp 13739 89
all 13740
imp 13741 89
imp 2439 123
imp 13742 13743
all 13744
all 13745
ind 1427
spec 6507 1 6508
imp 266 1167
all 13749
all 13750
imp 13751 1036
imp 13752 89
imp 13753 89
imp 262 13754
imp 13755 89
imp 13756 89
all 13757
imp 13758 89
imp 13759 89
all 13760
imp 13761 89
imp 13762 1048
spec 1050 127 2750
spec 13763 5 13764
mp 13742 13765 2750
subst 1756 5 51 13766 3218
imp 4734 1048
spec 1050 17 2750
spec 13768 1 13769
mp 2439 13770 2750
subst 1573 1 51 13771 4545
subst 6434 51 1 13772 7231
subst 1573 51 5 13767 13773
mp 119 13748 13774
intro 13775
intro 13776
gen 13777
gen 13778
mp 13746 13747 13779
= 17 6699
imp 13781 89
imp 1359 13782
imp 13783 89
imp 13784 89
all 13785
= 5 11325
imp 13787 89
imp 4336 13788
imp 13789 89
imp 13790 89
all 13791
imp 13792 89
imp 5111 13793
imp 880 3176
all 13795
all 13796
imp 13797 1064
imp 13798 89
imp 13799 89
imp 262 13800
imp 13801 89
imp 13802 89
all 13803
imp 13804 89
imp 13805 89
all 13806
imp 13807 89
= 5 11318
imp 13809 89
imp 5384 13810
imp 13811 89
imp 13812 89
all 13813
imp 13814 89
imp 13808 13815
all 13816
spec 1120 142 2750
spec 13817 17 13818
spec 13794 5 13819
mp 13712 13820 2750
imp 7912 13782
imp 13822 89
imp 13823 89
all 13824
imp 7940 13788
imp 13826 89
imp 13827 89
all 13828
imp 13829 89
imp 8565 13830
spec 13817 127 13818
spec 13831 5 13832
mp 8683 13833 2750
+ 11438 1
= 13835 127
imp 13836 89
all 13837
imp 13838 89
= 143 11438
imp 13840 89
all 13841
imp 13842 89
= 1307 5258
imp 13844 89
all 13845
imp 13846 89
= 11830 5
imp 13848 89
all 13849
imp 13850 89
imp 13851 3498
imp 13847 13852
spec 6968 1005 6969
spec 13853 17 13854
= 127 1005
spec 6981 1005 6982
mp 13856 13857 2750
mp 13843 13855 13858
+ 1005 1
= 13860 127
imp 13861 89
all 13862
imp 13863 89
= 13835 1005
imp 13865 89
all 13866
imp 13867 89
= 11830 11438
imp 13869 89
all 13870
imp 13871 89
= 13835 5
imp 13873 89
all 13874
imp 13875 89
imp 13876 13851
imp 13872 13877
= 11835 17
imp 13879 89
all 13880
imp 13881 89
= 11835 5
imp 13883 89
all 13884
imp 13885 89
imp 123 13886
imp 13882 13887
all 13888
spec 140 1005 2750
spec 13889 6699 13890
spec 13878 17 13891
= 4012 599
imp 13893 89
all 13894
imp 13895 89
= 4085 5
imp 13897 89
all 13898
imp 13899 89
= 11830 69
imp 13901 89
all 13902
imp 13903 89
imp 13900 13904
imp 132 13905
= 6384 163
imp 13907 89
all 13908
imp 13909 89
imp 123 13910
imp 10546 13911
all 13912
all 13913
spec 172 5 2750
spec 13914 1 13915
spec 170 599 13916
spec 13906 282 13917
imp 4325 3055
imp 13919 89
imp 13920 89
imp 262 13921
imp 13922 89
imp 13923 89
all 13924
imp 13925 89
imp 13926 89
all 13927
imp 13928 89
= 1364 4365
imp 13930 89
all 13931
imp 13932 89
+ 4370 282
= 17 13934
imp 13935 89
all 13936
imp 13937 89
imp 13938 89
imp 13933 13939
imp 13940 89
imp 13941 89
imp 4363 13942
imp 13943 89
imp 13944 89
imp 262 13945
imp 13946 89
imp 13947 89
all 13948
imp 13949 89
imp 13950 89
all 13951
imp 13952 89
imp 7940 136
imp 13953 13954
imp 7619 4108
all 13956
all 13957
= 649 7625
imp 13959 89
all 13960
imp 13961 89
+ 7630 142
= 17 13963
imp 13964 89
all 13965
imp 13966 89
imp 13967 89
imp 13962 13968
imp 13969 89
imp 13970 89
imp 13958 13971
imp 13972 89
imp 13973 89
imp 262 13974
imp 13975 89
imp 13976 89
all 13977
imp 13978 89
imp 13979 89
all 13980
imp 13981 89
= 752 7625
imp 13983 89
all 13984
imp 13985 89
+ 7630 127
= 17 13987
imp 13988 89
all 13989
imp 13990 89
imp 13991 89
imp 13986 13992
imp 13993 89
imp 13994 89
imp 7622 13995
imp 13996 89
imp 13997 89
imp 262 13998
imp 13999 89
imp 14000 89
all 14001
imp 14002 89
imp 14003 89
all 14004
imp 14005 89
imp 14006 123
imp 13982 14007
all 14008
spec 14009 5 2750
spec 13955 1 14010
mp 13929 14011 2750
mp 7912 14012 2750
mp 123 13918 14013
mp 13896 14014 2750
mp 13868 13892 14015
= 6699 17
= 1005 1
imp 14018 13876
spec 125 6699 2750
spec 14019 17 14020
subst 1737 17 6699 2750 3208
mp 14017 14021 14022
mp 13864 14016 14023
mp 13839 13859 14024
intro 14025
mp 13781 2750 2750
intro 14027
intro 14028
mp 13822 2750 14029
intro 14030
dne 14031
mp 13781 14026 14032
intro 14033
mp 7912 2750 2750
intro 14035
intro 14036
mp 13822 2750 14037
intro 14038
dne 14039
mp 7912 14034 14040
intro 14041
mp 13823 14042 2750
mp 147 2750 14043
intro 14044
gen 14045
mp 13825 13834 14046
intro 14047
dne 14048
intro 14049
mp 13783 2750 14029
intro 14051
dne 14052
mp 13781 14050 14053
intro 14054
mp 1359 2750 2750
intro 14056
intro 14057
mp 13783 2750 14058
intro 14059
dne 14060
mp 1359 14055 14061
intro 14062
mp 13784 14063 2750
mp 132 2750 14064
intro 14065
gen 14066
mp 13786 13821 14067
intro 14068
dne 14069
intro 14070
intro 14071
gen 14072
gen 14073
intro 14074
gen 14075
mp 13718 13780 14076
intro 14077
gen 14078
gen 14079
mp 1431 13701 14080
intro 14081
imp 1389 89
imp 1393 89
imp 14084 451
spec 926 17 2750
spec 14085 5 14086
spec 3503 1 3504
spec 3502 127 14088
imp 3948 332
imp 3875 332
all 14091
spec 1288 142 2750
spec 5611 142 5612
mp 5609 14094 5614
mp 1306 14095 2750
mp 1293 14093 14096
spec 14092 5 14097
spec 14090 1 14098
mp 1181 14099 2750
mp 332 14089 14100
mp 451 14101 2750
mp 447 4412 14102
mp 1385 14103 2750
mp 1389 14104 2750
mp 1181 14105 2750
mp 1393 3935 14106
mp 451 14107 2750
mp 3910 3911 14108
intro 14109
mp 14083 14087 14110
intro 14111
intro 14112
intro 14113
intro 14114
gen 14115
gen 14116
gen 14117
gen 14118
gen 14119
mp 1412 14082 14120
intro 14121
imp 3875 3985
imp 14123 89
imp 14124 89
all 14125
imp 14126 89
imp 1293 14127
imp 2943 14128
imp 14129 89
imp 2808 14130
imp 14131 89
imp 14132 89
imp 3861 14133
imp 14134 89
imp 14135 14127
imp 1293 14136
imp 2943 14137
imp 4016 206
= 752 939
imp 14140 89
all 14141
imp 14142 89
imp 14143 89
imp 367 14144
imp 14145 89
imp 14146 89
imp 4157 14147
imp 14148 89
imp 14149 89
all 14150
imp 14151 89
imp 328 14152
imp 4011 14153
imp 14154 89
imp 938 14155
imp 14156 89
imp 14157 89
imp 14139 14158
imp 14159 89
imp 14160 14152
imp 328 14161
imp 4011 14162
all 14163
spec 995 142 2750
spec 14164 127 14165
spec 14138 17 14166
mp 1306 14167 2750
mp 447 14168 2750
mp 1385 14169 2750
= 13860 17
imp 14171 89
all 14172
imp 14173 89
= 2813 11438
imp 14175 89
all 14176
imp 14177 89
imp 13876 3929
imp 14178 14179
= 2901 17
imp 14181 89
all 14182
imp 14183 89
imp 123 4161
imp 14184 14185
all 14186
spec 140 648 2750
spec 14187 6699 14188
spec 14180 5 14189
mp 1368 14190 2750
= 5260 5086
imp 14192 89
all 14193
imp 14194 89
+ 5091 5258
= 17 14196
imp 14197 89
all 14198
imp 14199 89
imp 14200 89
imp 14195 14201
imp 14202 89
imp 14203 89
imp 5083 14204
imp 14205 89
imp 14206 89
imp 262 14207
imp 14208 89
imp 14209 89
all 14210
imp 14211 89
imp 14212 89
all 14213
imp 14214 89
imp 8534 3176
all 14216
all 14217
s 11833
+ 14219 1
= 14220 8540
imp 14221 89
all 14222
imp 14223 89
+ 8545 11833
= 17 14225
imp 14226 89
all 14227
imp 14228 89
imp 14229 89
imp 14224 14230
imp 14231 89
imp 14232 89
imp 14218 14233
imp 14234 89
imp 14235 89
imp 262 14236
imp 14237 89
imp 14238 89
all 14239
imp 14240 89
imp 14241 89
all 14242
imp 14243 89
imp 3977 13876
imp 14244 14245
imp 6087 14246
imp 3604 14247
= 319 777
imp 14249 89
all 14250
imp 14251 89
s 1316
= 184 14253
imp 14254 89
all 14255
imp 14256 89
imp 14257 4035
all 14258
all 14259
s 2994
* 14261 5
s 14262
= 649 14263
imp 14264 89
all 14265
imp 14266 89
* 1 14263
+ 14268 142
= 17 14269
imp 14270 89
all 14271
imp 14272 89
imp 14273 89
imp 14267 14274
imp 14275 89
imp 14276 89
imp 14260 14277
imp 14278 89
imp 14279 89
imp 262 14280
imp 14281 89
imp 14282 89
all 14283
imp 14284 89
imp 14285 89
all 14286
imp 14287 89
imp 4049 123
imp 14288 14289
imp 6097 14290
imp 14252 14291
all 14292
= 319 810
imp 14294 89
all 14295
imp 14296 89
s 3160
= 184 14298
imp 14299 89
all 14300
imp 14301 89
imp 14302 4108
all 14303
all 14304
s 7623
* 14306 5
s 14307
= 649 14308
imp 14309 89
all 14310
imp 14311 89
* 1 14308
+ 14313 142
= 17 14314
imp 14315 89
all 14316
imp 14317 89
imp 14318 89
imp 14312 14319
imp 14320 89
imp 14321 89
imp 14305 14322
imp 14323 89
imp 14324 89
imp 262 14325
imp 14326 89
imp 14327 89
all 14328
imp 14329 89
imp 14330 89
all 14331
imp 14332 89
imp 7988 123
imp 14333 14334
imp 6110 14335
imp 14297 14336
all 14337
all 14338
= 319 1316
imp 14340 89
all 14341
imp 14342 89
imp 4198 1251
imp 14344 89
imp 14345 89
imp 262 14346
imp 14347 89
imp 14348 89
all 14349
imp 14350 89
imp 14351 89
all 14352
imp 14353 89
imp 1079 4195
all 14355
all 14356
imp 14357 1098
imp 14358 89
imp 14359 89
imp 262 14360
imp 14361 89
imp 14362 89
all 14363
imp 14364 89
imp 14365 89
all 14366
imp 14367 89
imp 14368 123
imp 14354 14369
imp 147 14370
imp 14343 14371
all 14372
all 14373
all 14374
spec 1301 282 2750
spec 14375 386 14376
spec 14339 17 14377
spec 14293 6699 14378
spec 14248 5 14379
spec 5611 282 5612
mp 5609 14381 5614
mp 2943 14382 2750
mp 3543 14380 14383
mp 2502 14384 2750
s 11795
+ 14386 1
= 14387 8540
imp 14388 89
all 14389
imp 14390 89
+ 8545 11795
= 17 14392
imp 14393 89
all 14394
imp 14395 89
imp 14396 89
imp 14391 14397
imp 14398 89
imp 14399 89
imp 14218 14400
imp 14401 89
imp 14402 89
imp 262 14403
imp 14404 89
imp 14405 89
all 14406
imp 14407 89
imp 14408 89
all 14409
imp 14410 89
imp 4336 14411
imp 880 4035
all 14413
all 14414
* 127 1316
s 14416
+ 14417 1
= 14418 889
imp 14419 89
all 14420
imp 14421 89
+ 894 14416
= 17 14423
imp 14424 89
all 14425
imp 14426 89
imp 14427 89
imp 14422 14428
imp 14429 89
imp 14430 89
imp 14415 14431
imp 14432 89
imp 14433 89
imp 262 14434
imp 14435 89
imp 14436 89
all 14437
imp 14438 89
imp 14439 89
all 14440
imp 14441 89
imp 4157 14442
all 14443
spec 917 282 2750
spec 14444 127 14445
spec 14412 1 14446
mp 1359 14447 2750
mp 14215 14385 14448
mp 2964 14449 2750
mp 14174 14191 14450
intro 14451
mp 1368 2750 2750
intro 14453
intro 14454
mp 1370 2750 14455
intro 14456
dne 14457
mp 1368 14452 14458
intro 14459
mp 1363 2750 2750
intro 14461
intro 14462
mp 1370 2750 14463
intro 14464
dne 14465
mp 1363 14460 14466
intro 14467
mp 1371 2750 2750
intro 14469
intro 14470
mp 1373 2750 14471
intro 14472
dne 14473
mp 1371 14468 14474
intro 14475
mp 1373 2750 14058
intro 14477
dne 14478
mp 1359 14476 14479
intro 14480
mp 1374 14481 2750
mp 3915 2750 14482
intro 14483
gen 14484
mp 1376 14170 14485
intro 14486
dne 14487
intro 14488
intro 14489
intro 14490
intro 14491
intro 14492
gen 14493
gen 14494
gen 14495
gen 14496
gen 14497
mp 1403 14122 14498
intro 14499
= 1307 142
imp 14501 89
all 14502
imp 14503 89
= 1364 3041
imp 14505 89
all 14506
imp 14507 89
+ 3046 282
= 17 14509
imp 14510 89
all 14511
imp 14512 89
imp 14513 89
imp 14508 14514
imp 14515 89
imp 14516 89
imp 3145 14517
imp 14518 89
imp 14519 89
imp 262 14520
imp 14521 89
imp 14522 89
all 14523
imp 14524 89
imp 14525 89
all 14526
imp 14527 89
imp 1359 1647
imp 14528 14529
imp 14504 14530
= 3856 282
imp 14532 89
all 14533
imp 14534 89
imp 7566 8159
imp 14536 89
imp 14537 89
imp 262 14538
imp 14539 89
imp 14540 89
all 14541
imp 14542 89
imp 14543 89
all 14544
imp 14545 89
imp 4336 1000
imp 14546 14547
imp 14535 14548
all 14549
imp 7622 13971
imp 14551 89
imp 14552 89
imp 262 14553
imp 14554 89
imp 14555 89
all 14556
imp 14557 89
imp 14558 89
all 14559
imp 14560 89
imp 14561 7959
imp 7037 14562
all 14563
all 14564
spec 7994 127 7995
spec 14565 17 14566
spec 14550 5 14567
spec 14531 1 14568
mp 147 14569 2750
mp 1262 14570 2750
mp 1276 14571 2750
mp 1000 12760 14572
imp 1359 332
mp 1293 14093 2750
spec 14092 17 14575
spec 14574 1 14576
mp 1276 14577 2750
mp 332 10820 14578
mp 3201 14579 4748
intro 14580
mp 207 14573 14581
intro 14582
intro 14583
intro 14584
intro 14585
gen 14586
gen 14587
gen 14588
gen 14589
gen 14590
mp 1302 14500 14591
intro 14592
imp 1075 332
all 14594
imp 1286 14595
all 14596
imp 1047 332
all 14598
ind 1286
subst 1573 1 51 8403 4545
spec 107 51 2750
subst 332 51 1 14601 14602
intro 14603
gen 14604
mp 14599 14600 14605
subst 1756 5 1110 7261 3218
spec 339 1 2750
spec 338 127 14608
imp 5515 332
spec 14610 1 2750
mp 1109 14611 7269
mp 332 14609 14612
mp 447 14613 2750
subst 332 1110 5 14607 14614
mp 328 2750 14615
intro 14616
gen 14617
mp 1116 6712 14618
intro 14619
dne 14620
intro 14621
gen 14622
intro 14623
gen 14624
mp 14597 14606 14625
intro 14626
gen 14627
mp 1289 14593 14628
intro 14629
imp 3875 89
all 14631
imp 4157 89
all 14633
imp 14634 89
spec 922 282 2750
spec 14635 1 14636
imp 4325 14517
imp 14638 89
imp 14639 89
imp 262 14640
imp 14641 89
imp 14642 89
all 14643
imp 14644 89
imp 14645 89
all 14646
imp 14647 89
s 12330
+ 14649 1
= 14650 3041
imp 14651 89
all 14652
imp 14653 89
+ 3046 12330
= 17 14655
imp 14656 89
all 14657
imp 14658 89
imp 14659 89
imp 14654 14660
imp 14661 89
imp 14662 89
imp 4325 14663
imp 14664 89
imp 14665 89
imp 262 14666
imp 14667 89
imp 14668 89
all 14669
imp 14670 89
imp 14671 89
all 14672
imp 14673 89
* 606 142
s 14675
+ 14676 1
= 14677 4365
imp 14678 89
all 14679
imp 14680 89
+ 4370 14675
= 17 14682
imp 14683 89
all 14684
imp 14685 89
imp 14686 89
imp 14681 14687
imp 14688 89
imp 14689 89
imp 4363 14690
imp 14691 89
imp 14692 89
imp 262 14693
imp 14694 89
imp 14695 89
all 14696
imp 14697 89
imp 14698 89
all 14699
imp 14700 89
imp 4390 12086
imp 14701 14702
imp 13958 13995
imp 14704 89
imp 14705 89
imp 262 14706
imp 14707 89
imp 14708 89
all 14709
imp 14710 89
imp 14711 89
all 14712
imp 14713 89
imp 14714 119
imp 13982 14715
all 14716
imp 14357 1134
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
imp 14368 119
imp 14728 14729
all 14730
all 14731
spec 1150 599 2750
spec 14732 142 14733
spec 14717 341 14734
spec 14703 17 14735
imp 598 4035
all 14737
all 14738
= 14677 2252
imp 14740 89
all 14741
imp 14742 89
+ 2257 14675
= 17 14744
imp 14745 89
all 14746
imp 14747 89
imp 14748 89
imp 14743 14749
imp 14750 89
imp 14751 89
imp 14739 14752
imp 14753 89
imp 14754 89
imp 262 14755
imp 14756 89
imp 14757 89
all 14758
imp 14759 89
imp 14760 89
all 14761
imp 14762 89
+ 3160 606
= 184 14764
imp 14765 89
all 14766
imp 14767 89
imp 14768 4035
all 14769
all 14770
s 11290
+ 14772 1
+ 810 282
s 14774
* 14775 5
s 14776
= 14773 14777
imp 14778 89
all 14779
imp 14780 89
* 1 14777
+ 14782 11290
= 17 14783
imp 14784 89
all 14785
imp 14786 89
imp 14787 89
imp 14781 14788
imp 14789 89
imp 14790 89
imp 14771 14791
imp 14792 89
imp 14793 89
imp 262 14794
imp 14795 89
imp 14796 89
all 14797
imp 14798 89
imp 14799 89
all 14800
imp 14801 89
imp 5384 14802
+ 4019 599
= 184 14804
imp 14805 89
all 14806
imp 14807 89
imp 14808 4108
all 14809
all 14810
s 10373
+ 14812 1
+ 1316 142
s 14814
* 14815 5
s 14816
= 14813 14817
imp 14818 89
all 14819
imp 14820 89
* 1 14817
+ 14822 10373
= 17 14823
imp 14824 89
all 14825
imp 14826 89
imp 14827 89
imp 14821 14828
imp 14829 89
imp 14830 89
imp 14811 14831
imp 14832 89
imp 14833 89
imp 262 14834
imp 14835 89
imp 14836 89
all 14837
imp 14838 89
imp 14839 89
all 14840
imp 14841 89
imp 4244 14842
all 14843
= 2813 4365
imp 14845 89
all 14846
imp 14847 89
+ 4370 599
= 17 14849
imp 14850 89
all 14851
imp 14852 89
imp 14853 89
imp 14848 14854
imp 14855 89
imp 14856 89
imp 7566 14857
imp 14858 89
imp 14859 89
imp 262 14860
imp 14861 89
imp 14862 89
all 14863
imp 14864 89
imp 14865 89
all 14866
imp 14867 89
imp 770 4195
all 14869
all 14870
imp 14871 864
imp 14872 89
imp 14873 89
imp 262 14874
imp 14875 89
imp 14876 89
all 14877
imp 14878 89
imp 14879 89
all 14880
imp 14881 89
+ 4092 599
= 184 14883
imp 14884 89
all 14885
imp 14886 89
imp 14887 4195
all 14888
all 14889
+ 3160 142
s 14891
* 14892 5
s 14893
= 1192 14894
imp 14895 89
all 14896
imp 14897 89
* 1 14894
+ 14899 1190
= 17 14900
imp 14901 89
all 14902
imp 14903 89
imp 14904 89
imp 14898 14905
imp 14906 89
imp 14907 89
imp 14890 14908
imp 14909 89
imp 14910 89
imp 262 14911
imp 14912 89
imp 14913 89
all 14914
imp 14915 89
imp 14916 89
all 14917
imp 14918 89
imp 14882 14919
all 14920
all 14921
imp 14006 14922
v n15
* 5 14924
s 14925
+ 14926 1
= 14927 288
imp 14928 89
all 14929
imp 14930 89
+ 293 14925
= 142 14932
imp 14933 89
all 14934
imp 14935 89
imp 14936 89
imp 14931 14937
imp 14938 89
imp 281 14939
imp 770 14940
all 14941
all 14942
imp 14943 864
imp 14944 89
imp 14945 89
imp 262 14946
imp 14947 89
imp 14948 89
all 14949
imp 14950 89
imp 14951 89
all 14952
imp 14953 89
imp 1186 14940
all 14955
all 14956
imp 14957 1210
imp 14958 89
imp 14959 89
imp 262 14960
imp 14961 89
imp 14962 89
all 14963
imp 14964 89
imp 14965 89
all 14966
imp 14967 89
imp 14954 14968
all 14969
all 14970
imp 4244 14971
all 14972
spec 1227 599 2750
spec 14973 282 14974
spec 14923 127 14975
mp 14868 14976 2750
spec 14844 5 14977
spec 14803 1 14978
mp 3875 14979 2750
subst 14763 562 142 2750 14980
mp 14674 14736 14981
mp 14648 14982 2750
= 341 341
= 1858 1856
imp 14985 89
spec 14986 1 2750
mp 14984 14987 9276
intro 14988
subst 8050 341 17 14983 14989
mp 1883 2750 14990
intro 14991
gen 14992
mp 14632 14637 14993
intro 14994
dne 14995
mp 345 2750 14996
intro 14997
gen 14998
mp 146 2750 14999
intro 15000
dne 15001
intro 15002
intro 15003
intro 15004
gen 15005
gen 15006
gen 15007
gen 15008
gen 15009
mp 1284 14630 15010
intro 15011
+ 777 876
= 184 15013
imp 15014 89
all 15015
imp 15016 89
imp 15017 1167
all 15018
all 15019
+ 599 648
s 15021
* 15022 5
s 15023
= 1192 15024
imp 15025 89
all 15026
imp 15027 89
* 1 15024
+ 15029 1190
= 17 15030
imp 15031 89
all 15032
imp 15033 89
imp 15034 89
imp 15028 15035
imp 15036 89
imp 15037 89
imp 15020 15038
imp 15039 89
imp 15040 89
imp 262 15041
imp 15042 89
imp 15043 89
all 15044
imp 15045 89
imp 15046 89
all 15047
imp 15048 89
imp 6698 15049
all 15050
imp 1223 15051
all 15052
+ 606 0
= 184 15054
imp 15055 89
all 15056
imp 15057 89
imp 15058 954
all 15059
all 15060
s 1951
+ 15062 1
+ 282 0
s 15064
* 15065 5
s 15066
= 15063 15067
imp 15068 89
all 15069
imp 15070 89
* 1 15067
+ 15072 1951
= 17 15073
imp 15074 89
all 15075
imp 15076 89
imp 15077 89
imp 15071 15078
imp 15079 89
imp 15080 89
imp 15061 15081
imp 15082 89
imp 15083 89
imp 262 15084
imp 15085 89
imp 15086 89
all 15087
imp 15088 89
imp 15089 89
all 15090
imp 15091 89
imp 4734 15092
all 15093
ind 1223
+ 777 0
= 184 15096
imp 15097 89
all 15098
imp 15099 89
imp 15100 1167
all 15101
all 15102
+ 599 0
s 15104
* 15105 5
s 15106
= 752 15107
imp 15108 89
all 15109
imp 15110 89
* 1 15107
+ 15112 127
= 17 15113
imp 15114 89
all 15115
imp 15116 89
imp 15117 89
imp 15111 15118
imp 15119 89
imp 15120 89
imp 15103 15121
imp 15122 89
imp 15123 89
imp 262 15124
imp 15125 89
imp 15126 89
all 15127
imp 15128 89
imp 15129 89
all 15130
imp 15131 89
spec 13763 1 13764
mp 4734 15133 2750
subst 1573 1 51 15134 4545
spec 53 5 2750
subst 7746 51 1 15135 15136
subst 8809 59 5 15137 8813
imp 598 1167
all 15139
all 15140
imp 15141 2383
imp 15142 89
imp 15143 89
imp 262 15144
imp 15145 89
imp 15146 89
all 15147
imp 15148 89
imp 15149 89
all 15150
imp 15151 89
= 1 6050
refl 6821
law 15154
subst 15153 6821 17 6825 15155
subst 15152 17 6821 15156 2750
subst 15132 5 59 15138 15157
intro 15158
gen 15159
mp 15094 15095 15160
imp 2175 1332
all 15162
all 15163
imp 15164 2195
imp 15165 89
imp 15166 89
imp 262 15167
imp 15168 89
imp 15169 89
all 15170
imp 15171 89
imp 15172 89
all 15173
imp 15174 89
imp 3977 13788
imp 15176 89
imp 15177 89
all 15178
imp 15179 89
imp 15175 15180
spec 13817 5 13818
spec 15181 1 15182
mp 6698 15183 2750
+ 810 2171
= 184 15185
imp 15186 89
all 15187
imp 15188 89
imp 15189 1332
all 15190
all 15191
+ 606 650
s 15193
* 15194 5
s 15195
= 5811 15196
imp 15197 89
all 15198
imp 15199 89
* 1 15196
+ 15201 5809
= 17 15202
imp 15203 89
all 15204
imp 15205 89
imp 15206 89
imp 15200 15207
imp 15208 89
imp 15209 89
imp 15192 15210
imp 15211 89
imp 15212 89
imp 262 15213
imp 15214 89
imp 15215 89
all 15216
imp 15217 89
imp 15218 89
all 15219
imp 15220 89
+ 1316 2994
= 184 15222
imp 15223 89
all 15224
imp 15225 89
imp 15226 3176
all 15227
all 15228
s 15013
* 15230 5
s 15231
= 752 15232
imp 15233 89
all 15234
imp 15235 89
* 1 15232
+ 15237 127
= 17 15238
imp 15239 89
all 15240
imp 15241 89
imp 15242 89
imp 15236 15243
imp 15244 89
imp 15245 89
imp 15229 15246
imp 15247 89
imp 15248 89
imp 262 15249
imp 15250 89
imp 15251 89
all 15252
imp 15253 89
imp 15254 89
all 15255
imp 15256 89
* 341 282
* 1856 599
= 15259 1
* 127 6699
* 142 1005
= 15262 1858
subst 1756 5 6699 2750 3218
refl 15261
law 15265
subst 15263 6699 5 15264 15266
* 1 884
= 1 15262
= 15262 1
* 1110 282
spec 9488 282 9490
= 15259 11325
refl 15258
law 15274
subst 15273 341 1110 9495 15275
= 1 15259
spec 9501 282 9502
subst 15277 15258 15261 15278 15275
subst 15270 15258 15271 15276 15279
subst 15270 15271 15268 15272 15280
subst 15269 15261 15268 15281 15266
subst 15260 15271 15268 15272 15276
subst 15260 15268 15261 15282 15283
subst 15260 15261 163 15267 15284
imp 598 3176
all 15286
all 15287
* 14675 810
s 15289
+ 15290 1
= 15291 2252
imp 15292 89
all 15293
imp 15294 89
+ 2257 15289
= 17 15296
imp 15297 89
all 15298
imp 15299 89
imp 15300 89
imp 15295 15301
imp 15302 89
imp 15303 89
imp 15288 15304
imp 15305 89
imp 15306 89
imp 262 15307
imp 15308 89
imp 15309 89
all 15310
imp 15311 89
imp 15312 89
all 15313
imp 15314 89
s 148
+ 142 183
+ 282 127
s 15318
= 15319 1
+ 51 11979
+ 282 386
= 1 15322
= 15322 1
+ 142 6778
+ 282 6007
= 15326 1
+ 51 148
+ 51 15318
= 15329 319
spec 11429 17 11430
refl 15328
law 15332
subst 15330 148 11979 15331 15333
+ 282 319
+ 51 1307
= 15335 15336
spec 11674 51 11675
spec 15337 17 15338
subst 15327 15328 15321 15334 15339
= 15322 1307
refl 15317
law 15342
subst 15341 183 6778 6835 15343
subst 15324 15325 15321 15340 15344
subst 15323 15317 15321 15345 15343
+ 11979 51
+ 127 282
+ 15348 51
= 15349 1
+ 17 6009
+ 127 319
+ 51 128
= 15352 15353
+ 142 8
+ 5 143
= 15355 15356
all 15357
spec 34 17 2750
spec 15358 51 15359
spec 15354 142 15360
+ 17 6047
+ 282 51
+ 127 15363
= 15364 128
spec 11429 51 11430
refl 15362
law 15367
subst 15365 6047 6009 15366 15368
+ 15348 1
+ 127 1307
= 15370 15371
= 12177 15355
all 15373
spec 23 17 2750
spec 15374 142 15375
spec 15372 51 15376
subst 15350 15362 15351 15369 15377
subst 15350 15351 15321 15361 15378
s 11979
= 1 15349
+ 11979 0
s 15382
+ 15348 0
s 15384
= 15385 208
add0 11979
law 15387
refl 15383
law 15389
subst 15386 15382 11979 15388 15390
addS 11979 0
law 15392
subst 15350 15383 15380 15391 15393
refl 15347
law 15395
subst 15381 15347 15380 15394 15396
= 15319 208
refl 15316
law 15399
subst 15398 148 11979 15331 15400
subst 15320 15380 15347 15397 15401
subst 15320 15347 15321 15379 15402
subst 15320 15321 15317 15346 15403
+ 810 606
= 184 15405
imp 15406 89
all 15407
imp 15408 89
imp 15409 1332
all 15410
all 15411
+ 606 282
s 15413
* 15414 5
s 15415
= 14650 15416
imp 15417 89
all 15418
imp 15419 89
* 1 15416
+ 15421 12330
= 17 15422
imp 15423 89
all 15424
imp 15425 89
imp 15426 89
imp 15420 15427
imp 15428 89
imp 15429 89
imp 15412 15430
imp 15431 89
imp 15432 89
imp 262 15433
imp 15434 89
imp 15435 89
all 15436
imp 15437 89
imp 15438 89
all 15439
imp 15440 89
+ 1316 777
= 184 15442
imp 15443 89
all 15444
imp 15445 89
imp 15446 3176
all 15447
all 15448
s 1182
* 15450 5
s 15451
= 752 15452
imp 15453 89
all 15454
imp 15455 89
* 1 15452
+ 15457 127
= 17 15458
imp 15459 89
all 15460
imp 15461 89
imp 15462 89
imp 15456 15463
imp 15464 89
imp 15465 89
imp 15449 15466
imp 15467 89
imp 15468 89
imp 262 15469
imp 15470 89
imp 15471 89
all 15472
imp 15473 89
imp 15474 89
all 15475
imp 15476 89
s 15442
= 184 15478
imp 15479 89
all 15480
imp 15481 89
imp 15482 3176
all 15483
all 15484
s 15450
* 15486 5
s 15487
= 14387 15488
imp 15489 89
all 15490
imp 15491 89
* 1 15488
+ 15493 11795
= 17 15494
imp 15495 89
all 15496
imp 15497 89
imp 15498 89
imp 15492 15499
imp 15500 89
imp 15501 89
imp 15485 15502
imp 15503 89
imp 15504 89
imp 262 15505
imp 15506 89
imp 15507 89
all 15508
imp 15509 89
imp 15510 89
all 15511
imp 15512 89
imp 15477 15513
spec 14444 148 14445
spec 15514 341 15515
= 14773 15452
imp 15517 89
all 15518
imp 15519 89
+ 15457 11290
= 17 15521
imp 15522 89
all 15523
imp 15524 89
imp 15525 89
imp 15520 15526
imp 15527 89
imp 15528 89
imp 15449 15529
imp 15530 89
imp 15531 89
imp 262 15532
imp 15533 89
imp 15534 89
all 15535
imp 15536 89
imp 15537 89
all 15538
imp 15539 89
imp 3977 15540
spec 15541 1 2750
mp 3948 15542 2750
mp 15441 15516 15543
subst 15315 15316 15317 15404 15544
subst 15257 15258 163 15285 15545
intro 15546
mp 6700 2750 2750
intro 15548
intro 15549
mp 6702 2750 15550
intro 15551
dne 15552
mp 6700 15547 15553
intro 15554
mp 3948 2750 2750
intro 15556
intro 15557
mp 6702 2750 15558
intro 15559
dne 15560
mp 3948 15555 15561
intro 15562
mp 6703 15563 2750
mp 15221 2750 15564
intro 15565
gen 15566
mp 6705 15184 15567
intro 15568
dne 15569
intro 15570
gen 15571
intro 15572
gen 15573
mp 15053 15161 15574
intro 15575
gen 15576
gen 15577
gen 15578
mp 1228 15012 15579
intro 15580
imp 2206 119
imp 8513 15582
all 15583
all 15584
imp 1149 15585
all 15586
imp 2428 13731
imp 15588 89
imp 15589 89
imp 262 15590
imp 15591 89
imp 15592 89
all 15593
imp 15594 89
imp 15595 89
all 15596
imp 15597 89
imp 2439 119
imp 15598 15599
all 15600
all 15601
ind 1149
spec 13768 5 13769
mp 15598 15604 2750
subst 1967 51 1 13772 15605
intro 15606
intro 15607
gen 15608
gen 15609
mp 15602 15603 15610
= 17 5867
imp 15612 89
imp 5515 15613
imp 15614 89
imp 15615 89
all 15616
imp 7912 6701
imp 15618 89
imp 15619 89
all 15620
imp 15621 89
imp 8527 15622
imp 5257 1064
imp 15624 89
imp 15625 89
imp 262 15626
imp 15627 89
imp 15628 89
all 15629
imp 15630 89
imp 15631 89
all 15632
imp 15633 89
imp 5198 13788
imp 15635 89
imp 15636 89
all 15637
imp 15638 89
imp 15634 15639
all 15640
spec 1120 127 2750
spec 15641 17 15642
spec 15623 5 15643
mp 8513 15644 2750
= 127 17
= 11301 1
subst 1737 17 6699 14032 3208
= 11301 11325
imp 7566 13942
imp 15650 89
imp 15651 89
imp 262 15652
imp 15653 89
imp 15654 89
all 15655
imp 15656 89
imp 15657 89
all 15658
imp 15659 89
imp 7940 1967
imp 15660 15661
imp 14006 119
imp 14561 15663
all 15664
spec 15665 5 2750
spec 15662 1 15666
= 127 283
imp 15668 89
imp 3156 15669
mp 3156 2750 2750
intro 15671
intro 15672
mp 15670 2750 15673
intro 15674
dne 15675
mp 3156 15667 15676
mp 7912 15677 14040
refl 283
law 15679
subst 15649 5 1 15678 15680
subst 15647 6699 17 15648 15681
mp 15668 2750 2750
intro 15683
intro 15684
mp 15670 2750 15685
intro 15686
dne 15687
subst 2793 283 17 15682 15688
mp 15646 2750 15689
intro 15690
gen 15691
mp 13825 13834 15692
intro 15693
dne 15694
mp 37 2750 15695
intro 15696
gen 15697
mp 15617 15645 15698
intro 15699
dne 15700
intro 15701
intro 15702
gen 15703
gen 15704
intro 15705
gen 15706
mp 15587 15611 15707
gen 15708
mp 1151 15581 15709
intro 15710
imp 15617 89
= 127 6699
imp 15713 89
imp 7912 15714
imp 15715 89
imp 15716 89
all 15717
imp 15718 89
* 650 17
s 15720
= 7 15721
imp 15722 89
all 15723
imp 15724 89
* 1 15721
+ 15726 5
= 127 15727
imp 15728 89
all 15729
imp 15730 89
imp 15731 89
imp 15725 15732
imp 15733 89
imp 15734 89
all 15735
= 282 274
imp 15737 89
all 15738
imp 15739 89
imp 15740 89
imp 272 15741
imp 15742 89
imp 15743 89
all 15744
imp 15745 89
all 15746
spec 423 5 2750
spec 15747 1 15748
spec 421 127 15749
= 142 11325
imp 15751 89
imp 7940 15752
imp 15753 89
imp 15754 89
all 15755
imp 15756 89
spec 15755 1 2750
= 142 255
imp 15759 89
all 15760
imp 15761 89
imp 15762 89
imp 253 15763
imp 15764 89
= 599 274
imp 15766 89
all 15767
imp 15768 89
imp 15769 89
imp 272 15770
imp 15771 89
= 599 1159
imp 15773 89
all 15774
imp 15775 89
imp 15776 89
imp 1158 15777
imp 15778 89
imp 15772 15779
imp 1232 15780
all 15781
all 15782
= 184 1237
imp 15784 89
all 15785
imp 15786 89
+ 1242 17
= 142 15788
imp 15789 89
all 15790
imp 15791 89
imp 15792 89
imp 15787 15793
imp 15794 89
imp 15795 89
imp 15783 15796
imp 15797 89
imp 15798 89
imp 15765 15799
imp 15800 89
imp 15801 89
all 15802
imp 15803 89
spec 7910 17 2750
= 247 5635
imp 15806 89
all 15807
imp 15808 89
* 1 5635
+ 15810 51
= 127 15811
imp 15812 89
all 15813
imp 15814 89
imp 15815 89
imp 15809 15816
imp 15817 89
* 286 142
s 15819
= 941 15820
imp 15821 89
all 15822
imp 15823 89
* 1 15820
+ 15825 939
= 282 15826
imp 15827 89
all 15828
imp 15829 89
imp 15830 89
imp 15824 15831
imp 15832 89
imp 834 15833
imp 1079 15834
all 15835
all 15836
imp 15837 15735
imp 15838 89
imp 15839 89
imp 15818 15840
imp 15841 89
spec 15802 5 2750
mp 15818 2750 2750
= 752 2994
imp 15845 89
all 15846
imp 15847 89
= 7 471
imp 15849 89
all 15850
imp 15851 89
* 1 471
+ 15853 5
= 599 15854
imp 15855 89
all 15856
imp 15857 89
imp 15858 89
imp 15852 15859
imp 15860 89
* 2554 282
s 15862
= 1154 15863
imp 15864 89
all 15865
imp 15866 89
* 1 15863
+ 15868 1152
= 599 15869
imp 15870 89
all 15871
imp 15872 89
imp 15873 89
imp 15867 15874
imp 15875 89
imp 15861 15876
imp 15848 15877
* 286 599
s 15879
= 1319 15880
imp 15881 89
all 15882
imp 15883 89
* 1 15880
+ 15885 1317
= 606 15886
imp 15887 89
all 15888
imp 15889 89
imp 15890 89
imp 15884 15891
imp 15892 89
imp 615 15893
imp 8534 15894
all 15895
spec 15896 5 2750
spec 15878 1 15897
= 4012 2171
imp 15899 89
all 15900
imp 15901 89
imp 13900 4312
imp 10348 15903
imp 123 1393
imp 4074 15905
all 15906
spec 140 6 2750
spec 15907 599 15908
spec 15904 876 15909
mp 1079 15910 2750
spec 117 599 2750
mp 15902 15911 15912
mp 2175 15898 15913
mp 834 15914 2750
intro 15915
intro 15916
gen 15917
gen 15918
mp 15837 2750 15919
mp 15734 15920 2750
intro 15921
mp 15839 15844 15922
intro 15923
mp 15842 15843 15924
intro 15925
mp 15804 15805 15926
intro 15927
mp 7912 2750 15928
* 2179 17
s 15930
= 1007 15931
imp 15932 89
all 15933
imp 15934 89
* 1 15931
+ 15936 1005
= 127 15937
imp 15938 89
all 15939
imp 15940 89
imp 15941 89
imp 15935 15942
imp 15943 89
= 649 15931
imp 15945 89
all 15946
imp 15947 89
+ 15936 142
= 127 15949
imp 15950 89
all 15951
imp 15952 89
imp 15953 89
imp 15948 15954
imp 15955 89
* 5084 127
s 15957
= 1364 15958
imp 15959 89
all 15960
imp 15961 89
* 1 15958
+ 15963 282
= 142 15964
imp 15965 89
all 15966
imp 15967 89
imp 15968 89
imp 15962 15969
imp 15970 89
= 7 15958
imp 15972 89
all 15973
imp 15974 89
+ 15963 5
= 142 15976
imp 15977 89
all 15978
imp 15979 89
imp 15980 89
imp 15975 15981
imp 15982 89
imp 15983 2793
imp 15971 15984
* 8538 142
s 15986
= 184 15987
imp 15988 89
all 15989
imp 15990 89
* 1 15987
+ 15992 17
= 282 15993
imp 15994 89
all 15995
imp 15996 89
imp 15997 89
imp 15991 15998
imp 15999 89
= 7 15987
imp 16001 89
all 16002
imp 16003 89
+ 15992 5
= 282 16005
imp 16006 89
all 16007
imp 16008 89
imp 16009 89
imp 16004 16010
imp 16011 89
imp 16012 119
imp 16000 16013
all 16014
= 184 471
imp 16016 89
all 16017
imp 16018 89
+ 15853 17
= 599 16020
imp 16021 89
all 16022
imp 16023 89
imp 16024 89
imp 16019 16025
imp 16026 89
imp 15861 119
imp 16027 16028
all 16029
all 16030
= 606 549
imp 16032 89
all 16033
imp 16034 89
imp 16035 89
imp 547 16036
imp 16037 89
= 606 704
imp 16039 89
all 16040
imp 16041 89
imp 16042 89
imp 703 16043
imp 16044 89
imp 16045 119
imp 16038 16046
all 16047
all 16048
all 16049
spec 717 17 2750
spec 16050 5 16051
spec 16031 648 16052
spec 16015 127 16053
spec 15985 6699 16054
mp 15956 16055 2750
= 1364 650
imp 16057 89
all 16058
imp 16059 89
= 2813 876
imp 16061 89
all 16062
imp 16063 89
* 876 127
s 16065
= 7 16066
imp 16067 89
all 16068
imp 16069 89
* 1 16066
+ 16071 5
= 142 16072
imp 16073 89
all 16074
imp 16075 89
imp 16076 89
imp 16070 16077
imp 16078 89
= 847 15958
imp 16080 89
all 16081
imp 16082 89
+ 15963 845
= 142 16084
imp 16085 89
all 16086
imp 16087 89
imp 16088 89
imp 16083 16089
imp 16090 89
imp 16079 16091
imp 16064 16092
imp 2175 15834
all 16094
spec 16095 142 2750
spec 16093 1 16096
spec 107 648 2750
mp 16060 16097 16098
mp 15734 16099 2750
mp 15944 16056 16100
mp 15713 15929 16101
intro 16102
mp 15716 15758 16103
intro 16104
mp 15757 2750 16105
intro 16106
gen 16107
mp 15736 15750 16108
intro 16109
dne 16110
intro 16111
mp 1063 2750 2750
intro 16113
intro 16114
mp 1065 2750 16115
intro 16116
dne 16117
mp 1063 16112 16118
intro 16119
mp 883 2750 2750
intro 16121
intro 16122
mp 1065 2750 16123
intro 16124
dne 16125
mp 883 16120 16126
intro 16127
mp 1066 2750 2750
intro 16129
intro 16130
mp 1068 2750 16131
intro 16132
dne 16133
mp 1066 16128 16134
intro 16135
mp 262 2750 2750
intro 16137
intro 16138
mp 1068 2750 16139
intro 16140
dne 16141
mp 262 16136 16142
intro 16143
mp 1069 16144 2750
mp 15719 2750 16145
intro 16146
gen 16147
mp 1071 2750 16148
intro 16149
dne 16150
mp 15712 2750 16151
intro 16152
gen 16153
mp 1074 2750 16154
intro 16155
dne 16156
intro 16157
gen 16158
gen 16159
gen 16160
mp 1121 15711 16161
intro 16162
= 649 5635
imp 16164 89
all 16165
imp 16166 89
+ 15810 142
= 127 16168
imp 16169 89
all 16170
imp 16171 89
imp 16172 89
imp 16167 16173
imp 16174 89
= 7 5635
imp 16176 89
all 16177
imp 16178 89
+ 15810 5
= 127 16180
imp 16181 89
all 16182
imp 16183 89
imp 16184 89
imp 16179 16185
imp 16186 89
imp 16187 2734
imp 16175 16188
= 184 5716
imp 16190 89
all 16191
imp 16192 89
* 1 5716
+ 16194 17
= 142 16195
imp 16196 89
all 16197
imp 16198 89
imp 16199 89
imp 16193 16200
imp 16201 89
= 7 5716
imp 16203 89
all 16204
imp 16205 89
+ 16194 5
= 142 16207
imp 16208 89
all 16209
imp 16210 89
imp 16211 89
imp 16206 16212
imp 16213 89
imp 16214 119
imp 16202 16215
all 16216
= 599 549
imp 16218 89
all 16219
imp 16220 89
imp 16221 89
imp 547 16222
imp 16223 89
= 599 704
imp 16225 89
all 16226
imp 16227 89
imp 16228 89
imp 703 16229
imp 16230 89
imp 16231 119
imp 16224 16232
all 16233
all 16234
all 16235
spec 717 5 2750
spec 16236 1 16237
spec 715 0 16238
spec 16217 17 16239
spec 16189 51 16240
mp 1035 16241 2750
mp 262 16242 2750
intro 16243
mp 1035 2750 2750
intro 16245
intro 16246
mp 1037 2750 16247
intro 16248
dne 16249
mp 1035 16244 16250
intro 16251
mp 1023 2750 2750
intro 16253
intro 16254
mp 1037 2750 16255
intro 16256
dne 16257
mp 1023 16252 16258
intro 16259
mp 1038 2750 2750
intro 16261
intro 16262
mp 1040 2750 16263
intro 16264
dne 16265
mp 1038 16260 16266
intro 16267
mp 1040 2750 16139
intro 16269
dne 16270
mp 262 16268 16271
intro 16272
mp 1041 16273 2750
mp 1560 2750 16274
intro 16275
gen 16276
mp 1043 2750 16277
intro 16278
dne 16279
mp 1549 2750 16280
intro 16281
gen 16282
mp 1046 2750 16283
intro 16284
dne 16285
intro 16286
gen 16287
gen 16288
mp 1051 16163 16289
intro 16290
= 5696 17
imp 16292 89
all 16293
imp 16294 89
= 128 163
imp 16296 89
all 16297
imp 16298 89
= 143 161
imp 16300 89
all 16301
imp 16302 89
imp 5712 722
imp 16303 16304
spec 6301 70 6302
spec 16305 5 16306
= 143 1856
imp 16308 89
all 16309
imp 16310 89
imp 332 16311
spec 362 17 2750
spec 16312 1 16313
mp 332 16314 10766
mp 16299 16307 16315
spec 5766 5 5767
mp 997 16317 2750
mp 16295 16316 16318
intro 16319
= 163 341
subst 16321 1 0 2750 9007
subst 5765 6605 0 10052 16322
subst 1967 70 0 16323 11226
mp 937 2750 16324
intro 16325
mp 207 16320 16326
mp 132 2750 16327
intro 16328
gen 16329
mp 999 2750 16330
intro 16331
dne 16332
intro 16333
intro 16334
gen 16335
gen 16336
mp 1004 16291 16337
intro 16338
mp 987 2750 2750
intro 16340
intro 16341
mp 989 2750 16342
intro 16343
dne 16344
mp 984 2750 2750
intro 16346
intro 16347
mp 986 16345 16348
intro 16349
dne 16350
mp 931 16351 2750
mp 328 16352 2750
intro 16353
intro 16354
intro 16355
gen 16356
gen 16357
gen 16358
mp 996 16339 16359
intro 16360
imp 219 89
spec 646 1 2750
spec 645 5 16363
mp 16362 16364 2750
mp 201 2750 16365
intro 16366
dne 16367
intro 16368
gen 16369
gen 16370
mp 927 16361 16371
intro 16372
imp 1075 89
all 16374
imp 16375 89
imp 921 16376
all 16377
imp 1047 89
all 16379
imp 16380 89
ind 921
spec 16379 51 2750
mp 317 16383 12850
intro 16384
mp 16381 16382 16385
imp 2206 89
all 16387
imp 16388 89
spec 16387 5647 2750
= 5160 2181
imp 16391 89
all 16392
imp 16393 89
+ 2186 5158
= 17 16395
imp 16396 89
all 16397
imp 16398 89
imp 16399 89
imp 16394 16400
imp 16401 89
imp 16402 89
imp 2178 16403
imp 16404 89
imp 16405 89
imp 262 16406
imp 16407 89
imp 16408 89
all 16409
imp 16410 89
imp 16411 89
all 16412
imp 16413 89
imp 1109 16414
= 5229 889
imp 16416 89
all 16417
imp 16418 89
+ 894 5227
= 17 16420
imp 16421 89
all 16422
imp 16423 89
imp 16424 89
imp 16419 16425
imp 16426 89
imp 16427 89
imp 6687 16428
imp 16429 89
imp 16430 89
imp 262 16431
imp 16432 89
imp 16433 89
all 16434
imp 16435 89
imp 16436 89
all 16437
imp 16438 89
imp 1181 16439
all 16440
spec 917 17 2750
spec 16441 5 16442
spec 16415 1 16443
mp 875 16444 2750
mp 914 16390 16445
intro 16446
mp 16389 2750 16447
intro 16448
gen 16449
mp 920 2750 16450
intro 16451
dne 16452
intro 16453
gen 16454
mp 16378 16386 16455
gen 16456
mp 923 16373 16457
intro 16458
s 9171
+ 16460 1
= 16461 5086
imp 16462 89
all 16463
imp 16464 89
+ 5091 9171
= 17 16466
imp 16467 89
all 16468
imp 16469 89
imp 16470 89
imp 16465 16471
imp 16472 89
imp 16473 89
imp 8516 16474
imp 16475 89
imp 16476 89
imp 262 16477
imp 16478 89
imp 16479 89
all 16480
imp 16481 89
imp 16482 89
all 16483
imp 16484 89
= 7 468
imp 16486 89
all 16487
imp 16488 89
* 1 468
+ 16490 5
= 599 16491
imp 16492 89
all 16493
imp 16494 89
imp 16495 89
imp 16489 16496
imp 16497 89
imp 16498 281
imp 5080 16499
all 16500
all 16501
imp 16502 89
imp 16473 16503
imp 16504 89
imp 16505 89
all 16506
imp 16507 89
imp 16508 89
all 16509
imp 615 281
imp 8534 16511
all 16512
all 16513
imp 16514 89
imp 8553 16515
imp 16516 89
imp 16517 89
all 16518
imp 16519 89
imp 16520 89
all 16521
imp 16522 89
= 810 779
imp 16524 89
all 16525
imp 16526 89
imp 16527 89
imp 776 16528
imp 16529 89
imp 16530 281
imp 770 16531
all 16532
all 16533
imp 16534 89
imp 766 16535
imp 16536 89
imp 16537 89
all 16538
imp 16539 89
imp 16540 89
all 16541
imp 16542 89
all 16543
all 16544
spec 802 5 2750
spec 16545 1 16546
spec 800 386 16547
spec 16523 2086 16548
* 599 777
s 16550
+ 16551 1
= 16552 8540
imp 16553 89
all 16554
imp 16555 89
+ 8545 16550
= 17 16557
imp 16558 89
all 16559
imp 16560 89
imp 16561 89
imp 16556 16562
imp 16563 89
imp 16564 89
imp 8537 16565
imp 16566 89
imp 16567 89
imp 262 16568
imp 16569 89
imp 16570 89
all 16571
imp 16572 89
imp 16573 89
all 16574
imp 16575 89
imp 14257 3176
all 16577
all 16578
* 606 810
s 16580
+ 16581 1
= 16582 14263
imp 16583 89
all 16584
imp 16585 89
+ 14268 16580
= 17 16587
imp 16588 89
all 16589
imp 16590 89
imp 16591 89
imp 16586 16592
imp 16593 89
imp 16594 89
imp 16579 16595
imp 16596 89
imp 16597 89
imp 262 16598
imp 16599 89
imp 16600 89
all 16601
imp 16602 89
imp 16603 89
all 16604
imp 16605 89
= 127 255
imp 16607 89
all 16608
imp 16609 89
imp 16610 89
imp 253 16611
imp 16612 89
= 282 1324
imp 16614 89
all 16615
imp 16616 89
imp 16617 89
imp 1323 16618
imp 16619 89
imp 15743 16620
imp 8534 16621
all 16622
all 16623
= 127 16557
imp 16625 89
all 16626
imp 16627 89
imp 16628 89
imp 16556 16629
imp 16630 89
imp 16631 89
imp 16624 16632
imp 16633 89
imp 16634 89
imp 16613 16635
imp 16636 89
imp 16637 89
all 16638
imp 16639 89
spec 16604 5 2750
spec 16638 1 2750
= 247 5716
imp 16643 89
all 16644
imp 16645 89
+ 16194 51
= 142 16647
imp 16648 89
all 16649
imp 16650 89
imp 16651 89
imp 16646 16652
imp 16653 89
= 319 876
imp 16655 89
all 16656
imp 16657 89
= 319 2171
imp 16659 89
all 16660
imp 16661 89
s 6518
= 7 16663
imp 16664 89
all 16665
imp 16666 89
* 1 16663
+ 16668 5
= 282 16669
imp 16670 89
all 16671
imp 16672 89
imp 16673 89
imp 16667 16674
imp 16675 89
imp 16676 16187
imp 16662 16677
spec 16501 0 2750
spec 16678 51 16679
spec 323 282 2750
mp 16658 16680 16681
mp 16654 16682 2750
mp 262 2750 16683
= 5 606
imp 16685 89
* 286 282
s 16687
= 1154 16688
imp 16689 89
all 16690
imp 16691 89
* 1 16688
+ 16693 1152
= 599 16694
imp 16695 89
all 16696
imp 16697 89
imp 16698 89
imp 16692 16699
imp 16700 89
+ 286 1
= 16702 2994
imp 16703 89
all 16704
imp 16705 89
= 2555 7623
imp 16707 89
all 16708
imp 16709 89
* 2554 599
s 16711
= 7 16712
imp 16713 89
all 16714
imp 16715 89
* 1 16712
+ 16717 5
= 606 16718
imp 16719 89
all 16720
imp 16721 89
imp 16722 89
imp 16716 16723
imp 16724 89
* 2554 142
s 16726
= 7 16727
imp 16728 89
all 16729
imp 16730 89
* 1 16727
+ 16732 5
= 282 16733
imp 16734 89
all 16735
imp 16736 89
imp 16737 89
imp 16731 16738
imp 16739 89
imp 16725 16740
imp 16710 16741
imp 786 16498
imp 14257 16743
all 16744
spec 16745 6 2750
spec 16742 11691 16746
= 2555 6
imp 16748 89
all 16749
imp 16750 89
imp 4312 16751
spec 190 6 2750
spec 16752 606 16753
mp 1232 16754 2750
mp 16706 16747 16755
* 386 599
s 16757
= 7 16758
imp 16759 89
all 16760
imp 16761 89
* 1 16758
+ 16763 5
= 606 16764
imp 16765 89
all 16766
imp 16767 89
imp 16768 89
imp 16762 16769
imp 16770 89
= 1319 16712
imp 16772 89
all 16773
imp 16774 89
+ 16717 1317
= 606 16776
imp 16777 89
all 16778
imp 16779 89
imp 16780 89
imp 16775 16781
imp 16782 89
imp 16771 16783
imp 10372 16784
* 286 606
s 16786
= 3163 16787
imp 16788 89
all 16789
imp 16790 89
* 1 16787
+ 16792 3161
= 777 16793
imp 16794 89
all 16795
imp 16796 89
imp 16797 89
imp 16791 16798
imp 16799 89
imp 786 16800
imp 4360 16801
all 16802
spec 16803 5 2750
spec 16785 1 16804
mp 1232 16805 2750
all 16745
imp 14302 820
all 16808
all 16809
= 752 7623
imp 16811 89
all 16812
imp 16813 89
imp 711 16771
imp 16814 16815
imp 16810 16816
s 4019
= 184 16818
imp 16819 89
all 16820
imp 16821 89
* 183 810
s 16823
= 7 16824
imp 16825 89
all 16826
imp 16827 89
* 1 16824
+ 16829 5
= 1316 16830
imp 16831 89
all 16832
imp 16833 89
imp 16834 89
imp 16828 16835
imp 16836 89
imp 16837 786
imp 16822 16838
all 16839
all 16840
imp 16498 786
imp 14257 16842
imp 16841 16843
all 16844
* 183 1316
s 16846
= 7 16847
imp 16848 89
all 16849
imp 16850 89
* 1 16847
+ 16852 5
= 3160 16853
imp 16854 89
all 16855
imp 16856 89
imp 16857 89
imp 16851 16858
imp 16859 89
imp 16860 819
imp 598 16861
all 16862
all 16863
imp 615 819
imp 827 16865
imp 16864 16866
all 16867
all 16868
* 183 3160
s 16870
= 7 16871
imp 16872 89
all 16873
imp 16874 89
* 1 16871
+ 16876 5
= 4019 16877
imp 16878 89
all 16879
imp 16880 89
imp 16881 89
imp 16875 16882
imp 16883 89
= 1316 608
imp 16885 89
all 16886
imp 16887 89
imp 16888 89
imp 605 16889
imp 16890 89
imp 16884 16891
imp 598 16892
all 16893
all 16894
= 777 730
imp 16896 89
all 16897
imp 16898 89
imp 16899 89
imp 728 16900
imp 16901 89
imp 16902 16837
imp 827 16903
imp 16895 16904
all 16905
all 16906
all 16907
* 183 4019
s 16909
= 7 16910
imp 16911 89
all 16912
imp 16913 89
* 1 16910
+ 16915 5
= 4092 16916
imp 16917 89
all 16918
imp 16919 89
imp 16920 89
imp 16914 16921
imp 16922 89
imp 16923 615
imp 598 16924
all 16925
all 16926
imp 834 16860
imp 827 16928
imp 16927 16929
all 16930
all 16931
all 16932
all 16933
= 4179 812
imp 16935 89
all 16936
imp 16937 89
imp 16938 89
imp 809 16939
imp 16940 89
imp 16941 615
imp 598 16942
all 16943
all 16944
= 4019 608
imp 16946 89
all 16947
imp 16948 89
imp 16949 89
imp 605 16950
imp 16951 89
imp 834 16952
imp 827 16953
imp 16945 16954
all 16955
all 16956
all 16957
all 16958
all 16959
spec 843 282 2750
spec 16960 142 16961
spec 16934 127 16962
spec 16908 17 16963
spec 16869 2171 16964
spec 16845 5 16965
spec 16817 1 16966
mp 16807 16967 2750
mp 5080 16968 2750
mp 281 16969 2750
mp 16498 16806 16970
mp 16701 16756 16971
intro 16972
= 25 777
imp 16974 89
all 16975
imp 16976 89
imp 1968 4312
imp 136 16978
spec 225 5 2750
spec 16979 606 16980
= 752 6
imp 16982 89
all 16983
imp 16984 89
imp 16985 136
spec 355 5 2750
spec 16986 606 16987
mp 5080 16988 2750
mp 16977 16981 16989
mp 16686 16990 2750
mp 1232 16973 16991
mp 1166 2750 16992
intro 16993
* 17 1316
s 16995
+ 16996 1
* 4828 142
s 16998
= 16997 16999
imp 17000 89
all 17001
imp 17002 89
* 1 16999
+ 17004 16995
= 282 17005
imp 17006 89
all 17007
imp 17008 89
imp 17009 89
imp 17003 17010
imp 17011 89
subst 1756 5 606 2750 3218
* 14306 142
s 17014
= 1319 17015
imp 17016 89
all 17017
imp 17018 89
* 1 17015
+ 17020 1317
= 282 17021
imp 17022 89
all 17023
imp 17024 89
imp 17025 89
imp 17019 17026
imp 17027 89
* 2994 127
s 17029
= 7 17030
imp 17031 89
all 17032
imp 17033 89
* 1 17030
+ 17035 5
= 142 17036
imp 17037 89
all 17038
imp 17039 89
imp 17040 89
imp 17034 17041
imp 17042 89
= 2901 17030
imp 17044 89
all 17045
imp 17046 89
+ 17035 606
= 142 17048
imp 17049 89
all 17050
imp 17051 89
imp 17052 89
imp 17047 17053
imp 17054 89
* 7623 142
s 17056
= 2995 17057
imp 17058 89
all 17059
imp 17060 89
* 1 17057
+ 17062 777
= 282 17063
imp 17064 89
all 17065
imp 17066 89
imp 17067 89
imp 17061 17068
imp 17069 89
= 7 17057
imp 17071 89
all 17072
imp 17073 89
+ 17062 5
= 282 17075
imp 17076 89
all 17077
imp 17078 89
imp 17079 89
imp 17074 17080
imp 17081 89
imp 17082 10671
imp 17070 17083
* 14253 282
s 17085
= 184 17086
imp 17087 89
all 17088
imp 17089 89
* 1 17086
+ 17091 17
= 599 17092
imp 17093 89
all 17094
imp 17095 89
imp 17096 89
imp 17090 17097
imp 17098 89
= 7 17086
imp 17100 89
all 17101
imp 17102 89
+ 17091 5
= 599 17104
imp 17105 89
all 17106
imp 17107 89
imp 17108 89
imp 17103 17109
imp 17110 89
imp 17111 119
imp 17099 17112
all 17113
= 184 16758
imp 17115 89
all 17116
imp 17117 89
+ 16763 17
= 606 17119
imp 17120 89
all 17121
imp 17122 89
imp 17123 89
imp 17118 17124
imp 17125 89
imp 16771 119
imp 17126 17127
all 17128
all 17129
= 777 549
imp 17131 89
all 17132
imp 17133 89
imp 17134 89
imp 547 17135
imp 17136 89
= 777 704
imp 17138 89
all 17139
imp 17140 89
imp 17141 89
imp 703 17142
imp 17143 89
imp 17144 119
imp 17137 17145
all 17146
all 17147
all 17148
spec 717 127 2750
spec 17149 17 17150
spec 17130 606 17151
spec 17114 599 17152
spec 17084 1 17153
* 2994 282
s 17155
= 2901 17156
imp 17157 89
all 17158
imp 17159 89
* 1 17156
+ 17161 606
= 599 17162
imp 17163 89
all 17164
imp 17165 89
imp 17166 89
imp 17160 17167
imp 17168 89
= 2995 2994
imp 17170 89
all 17171
imp 17172 89
+ 7623 1
= 17174 7623
imp 17175 89
all 17176
imp 17177 89
* 7623 599
s 17179
= 7 17180
imp 17181 89
all 17182
imp 17183 89
* 1 17180
+ 17185 5
= 606 17186
imp 17187 89
all 17188
imp 17189 89
imp 17190 89
imp 17184 17191
imp 17192 89
imp 17193 17082
imp 17178 17194
spec 16745 606 2750
spec 17195 599 17196
spec 107 2171 2750
mp 17173 17197 17198
mp 17169 17199 2750
mp 17055 17154 17200
= 184 512
imp 17202 89
all 17203
imp 17204 89
* 1 512
+ 17206 17
= 282 17207
imp 17208 89
all 17209
imp 17210 89
imp 17211 89
imp 17205 17212
imp 17213 89
subst 17214 5 606 2750 2750
mp 17043 17201 17215
subst 17028 599 1 17216 2750
subst 17012 606 5 17013 17217
mp 1166 2750 17218
intro 17219
mp 16686 16994 17220
intro 17221
dne 17222
intro 17223
intro 17224
gen 17225
gen 17226
mp 8516 2750 17227
mp 16473 17228 2750
intro 17229
mp 16476 16684 17230
intro 17231
mp 16479 16642 17232
intro 17233
mp 16640 16641 17234
intro 17235
intro 17236
mp 16502 2750 2750
intro 17238
intro 17239
mp 16504 2750 17240
intro 17241
dne 17242
mp 16502 17237 17243
intro 17244
mp 16473 2750 2750
intro 17246
intro 17247
mp 16504 2750 17248
intro 17249
dne 17250
mp 16473 17245 17251
intro 17252
mp 16505 17253 2750
mp 16606 2750 17254
intro 17255
gen 17256
mp 16507 2750 17257
intro 17258
dne 17259
mp 16576 2750 17260
intro 17261
gen 17262
mp 16510 16549 17263
intro 17264
dne 17265
intro 17266
mp 766 2750 2750
intro 17268
intro 17269
mp 865 2750 17270
intro 17271
dne 17272
mp 766 17267 17273
intro 17274
mp 863 2750 2750
intro 17276
intro 17277
mp 865 2750 17278
intro 17279
dne 17280
mp 863 17275 17281
intro 17282
mp 866 2750 2750
intro 17284
intro 17285
mp 868 2750 17286
intro 17287
dne 17288
mp 866 17283 17289
intro 17290
mp 868 2750 16139
intro 17292
dne 17293
mp 262 17291 17294
intro 17295
mp 869 17296 2750
mp 16485 2750 17297
intro 17298
gen 17299
mp 871 2750 17300
intro 17301
dne 17302
mp 8659 2750 17303
intro 17304
gen 17305
mp 874 2750 17306
intro 17307
dne 17308
intro 17309
gen 17310
gen 17311
gen 17312
mp 918 16459 17313
intro 17314
* 386 606
s 17316
= 7 17317
imp 17318 89
all 17319
imp 17320 89
* 1 17317
+ 17322 5
= 777 17323
imp 17324 89
all 17325
imp 17326 89
imp 17327 89
imp 17321 17328
imp 17329 89
imp 17330 89
all 17331
imp 819 89
all 17333
imp 17334 89
= 1316 274
imp 17336 89
all 17337
imp 17338 89
imp 17339 89
imp 272 17340
imp 17341 89
imp 17342 89
all 17343
imp 17344 89
all 17345
spec 423 599 2750
spec 17346 282 17347
spec 17335 5 17348
= 184 17317
imp 17350 89
all 17351
imp 17352 89
+ 17322 17
= 777 17354
imp 17355 89
all 17356
imp 17357 89
imp 17358 89
imp 17353 17359
imp 17360 89
* 648 777
s 17362
= 7 17363
imp 17364 89
all 17365
imp 17366 89
* 1 17363
+ 17368 5
= 810 17369
imp 17370 89
all 17371
imp 17372 89
imp 17373 89
imp 17367 17374
imp 17375 89
* 648 599
s 17377
= 184 17378
imp 17379 89
all 17380
imp 17381 89
* 1 17378
+ 17383 17
= 606 17384
imp 17385 89
all 17386
imp 17387 89
imp 17388 89
imp 17382 17389
imp 17390 89
= 7 17378
imp 17392 89
all 17393
imp 17394 89
+ 17383 5
= 606 17396
imp 17397 89
all 17398
imp 17399 89
imp 17400 89
imp 17395 17401
imp 17402 89
imp 17403 119
imp 17391 17404
* 650 606
s 17406
= 184 17407
imp 17408 89
all 17409
imp 17410 89
* 1 17407
+ 17412 17
= 777 17413
imp 17414 89
all 17415
imp 17416 89
imp 17417 89
imp 17411 17418
imp 17419 89
= 7 17407
imp 17421 89
all 17422
imp 17423 89
+ 17412 5
= 777 17425
imp 17426 89
all 17427
imp 17428 89
imp 17429 89
imp 17424 17430
imp 17431 89
imp 17432 119
imp 17420 17433
all 17434
* 386 777
s 17436
= 184 17437
imp 17438 89
all 17439
imp 17440 89
* 1 17437
+ 17442 17
= 810 17443
imp 17444 89
all 17445
imp 17446 89
imp 17447 89
imp 17441 17448
imp 17449 89
= 7 17437
imp 17451 89
all 17452
imp 17453 89
+ 17442 5
= 810 17455
imp 17456 89
all 17457
imp 17458 89
imp 17459 89
imp 17454 17460
imp 17461 89
imp 17462 119
imp 17450 17463
all 17464
all 17465
= 1316 549
imp 17467 89
all 17468
imp 17469 89
imp 17470 89
imp 547 17471
imp 17472 89
= 1316 704
imp 17474 89
all 17475
imp 17476 89
imp 17477 89
imp 703 17478
imp 17479 89
imp 17480 119
imp 17473 17481
all 17482
all 17483
all 17484
spec 717 282 2750
spec 17485 142 17486
spec 17466 17 17487
spec 17435 1 17488
spec 17405 5 17489
= 649 282
imp 17491 89
all 17492
imp 17493 89
imp 17376 17403
imp 17494 17495
imp 770 16838
all 17497
spec 17498 17 2750
spec 17496 1 17499
mp 4002 17500 2750
mp 17330 17501 2750
mp 15861 17490 17502
mp 16027 17503 2750
subst 17376 1 5 17504 2750
mp 17361 2750 17505
intro 17506
gen 17507
mp 17332 17349 17508
intro 17509
dne 17510
intro 17511
intro 17512
intro 17513
gen 17514
gen 17515
gen 17516
gen 17517
gen 17518
gen 17519
gen 17520
mp 844 17315 17521
intro 17522
imp 451 371
imp 332 17524
all 17525
+ 282 17
+ 17527 1
= 17528 5
imp 17529 89
all 17530
imp 17531 89
imp 17532 89
imp 17526 17533
imp 17534 89
imp 17535 89
imp 332 17536
imp 17537 89
imp 17538 89
all 17539
+ 599 127
+ 17541 1
= 17542 5
imp 17543 89
all 17544
imp 17545 89
imp 17546 89
imp 374 17547
imp 17548 89
imp 17549 89
imp 332 17550
imp 17551 89
imp 17552 89
all 17553
imp 17554 89
spec 384 128 2750
spec 17555 5 17556
imp 819 281
imp 1079 17558
all 17559
all 17560
imp 17561 89
imp 1133 17562
imp 17563 89
imp 17564 89
all 17565
imp 17566 89
imp 17567 89
all 17568
imp 17569 89
imp 786 737
imp 770 17571
all 17572
all 17573
imp 17574 89
all 17575
imp 1363 371
imp 332 17577
all 17578
imp 819 737
imp 1079 17580
all 17581
all 17582
imp 17583 89
all 17584
imp 17585 89
imp 6965 17586
imp 17579 17587
imp 332 17588
= 4012 5
imp 17590 89
all 17591
imp 17592 89
imp 16837 737
imp 598 17594
all 17595
all 17596
imp 17597 89
all 17598
imp 17599 89
imp 17593 17600
imp 374 17601
imp 332 17602
all 17603
= 3160 608
imp 17605 89
all 17606
imp 17607 89
imp 17608 89
imp 605 17609
imp 17610 89
imp 17611 737
imp 598 17612
all 17613
all 17614
imp 17615 89
all 17616
imp 17617 89
imp 13900 17618
imp 374 17619
imp 332 17620
all 17621
all 17622
spec 750 142 2750
spec 17623 127 17624
spec 17604 17 17625
spec 17589 1 17626
mp 332 17627 2750
mp 17526 17628 2750
= 1307 17527
imp 17630 89
all 17631
imp 17632 89
= 3856 17541
imp 17634 89
all 17635
imp 17636 89
imp 17546 6965
imp 17637 17638
= 4012 17
imp 17640 89
all 17641
imp 17642 89
imp 123 17593
imp 17643 17644
all 17645
spec 140 142 2750
spec 17646 12060 17647
spec 17639 1 17648
= 12060 12060
spec 17631 5 2750
refl 12060
law 17652
mp 17650 17651 17653
intro 17654
mp 17633 17649 17655
mp 17532 17656 2750
mp 3498 17629 17657
imp 16837 281
imp 1232 17659
all 17660
all 17661
imp 17662 89
imp 2290 17663
imp 17664 89
imp 17665 89
all 17666
imp 17667 89
imp 17668 89
all 17669
imp 17670 89
s 5793
= 649 17672
imp 17673 89
all 17674
imp 17675 89
* 1 17672
+ 17677 142
= 5 17678
imp 17679 89
all 17680
imp 17681 89
imp 17682 89
imp 17676 17683
imp 17684 89
= 142 16491
imp 17686 89
all 17687
imp 17688 89
imp 17689 89
imp 16489 17690
imp 17691 89
= 127 16491
imp 17693 89
all 17694
imp 17695 89
imp 17696 89
imp 16489 17697
imp 17698 89
imp 17692 17699
imp 1079 17700
all 17701
all 17702
imp 17703 89
imp 17685 17704
imp 17705 89
imp 17706 89
all 17707
imp 1363 503
imp 332 17709
all 17710
imp 2812 584
imp 332 17712
all 17713
* 876 142
s 17715
= 184 17716
imp 17717 89
all 17718
imp 17719 89
* 1 17716
+ 17721 17
= 5 17722
imp 17723 89
all 17724
imp 17725 89
imp 17726 89
imp 17720 17727
imp 17728 89
= 282 608
imp 17730 89
all 17731
imp 17732 89
imp 17733 89
imp 605 17734
imp 17735 89
imp 17736 622
imp 1232 17737
all 17738
all 17739
imp 17740 89
imp 17729 17741
imp 17742 89
imp 17743 89
all 17744
imp 17745 89
imp 367 17746
imp 17714 17747
imp 580 17748
imp 367 455
imp 332 17750
all 17751
= 5 16020
imp 17753 89
all 17754
imp 17755 89
imp 17756 89
imp 16019 17757
imp 17758 89
= 599 779
imp 17760 89
all 17761
imp 17762 89
imp 17763 89
imp 776 17764
imp 17765 89
= 127 779
imp 17767 89
all 17768
imp 17769 89
imp 17770 89
imp 776 17771
imp 17772 89
imp 17766 17773
imp 598 17774
all 17775
all 17776
imp 17777 89
imp 17759 17778
imp 17779 89
imp 17780 89
all 17781
imp 17782 89
imp 451 17783
imp 17752 17784
imp 447 17785
all 17786
spec 638 1 2750
spec 637 5 17788
spec 17787 127 17789
spec 17749 17 17790
mp 328 17791 2750
mp 17711 17792 2750
= 17542 17
imp 17794 89
all 17795
imp 17796 89
= 128 17541
imp 17798 89
all 17799
imp 17800 89
+ 606 142
= 143 17802
imp 17803 89
all 17804
imp 17805 89
+ 17802 1
= 17807 5
imp 17808 89
all 17809
imp 17810 89
imp 17811 722
imp 17806 17812
spec 6301 17527 6302
spec 17813 5 17814
+ 17 282
= 17816 17527
spec 17799 282 2750
spec 6816 282 6817
mp 17817 17818 17819
intro 17820
mp 17801 17815 17821
mp 17797 17822 2750
mp 132 17793 17823
imp 16860 281
imp 3036 17825
all 17826
all 17827
imp 17828 89
imp 7534 17829
imp 17830 89
imp 17831 89
all 17832
imp 17833 89
imp 17834 89
all 17835
imp 17836 89
spec 17835 1 2750
imp 819 17699
imp 1079 17839
all 17840
all 17841
imp 17842 89
imp 17685 17843
imp 17844 89
spec 17666 17 2750
mp 17685 2750 2750
= 282 16764
imp 17848 89
all 17849
imp 17850 89
imp 17851 89
imp 16762 17852
imp 17853 89
= 142 16764
imp 17855 89
all 17856
imp 17857 89
imp 17858 89
imp 16762 17859
imp 17860 89
imp 17854 17861
imp 10348 17862
= 282 779
imp 17864 89
all 17865
imp 17866 89
imp 17867 89
imp 776 17868
imp 17869 89
imp 17766 17870
imp 3036 17871
all 17872
spec 17873 5 2750
spec 17863 1 17874
mp 1079 17875 2750
* 386 810
s 17877
= 7 17878
imp 17879 89
all 17880
imp 17881 89
* 1 17878
+ 17883 5
= 1316 17884
imp 17885 89
all 17886
imp 17887 89
imp 17888 89
imp 17882 17889
imp 17890 89
imp 17891 17854
imp 10348 17892
imp 16860 17766
imp 3036 17894
all 17895
spec 17896 5 2750
spec 17893 1 17897
mp 1079 17898 2750
mp 819 17899 2750
mp 17692 17876 17900
intro 17901
intro 17902
gen 17903
gen 17904
mp 17842 17847 17905
intro 17906
mp 17845 17846 17907
intro 17908
mp 17668 17838 17909
intro 17910
intro 17911
mp 17703 2750 2750
intro 17913
intro 17914
mp 17705 2750 17915
intro 17916
dne 17917
mp 17703 17912 17918
intro 17919
intro 17847
intro 17921
mp 17705 2750 17922
intro 17923
dne 17924
mp 17685 17920 17925
intro 17926
mp 17706 17927 2750
mp 17837 2750 17928
intro 17929
gen 17930
mp 17708 17824 17931
intro 17932
dne 17933
mp 17671 2750 17934
intro 17935
gen 17936
mp 17576 17658 17937
intro 17938
dne 17939
intro 17940
mp 17532 2750 2750
intro 17942
intro 17943
mp 17534 2750 17944
intro 17945
dne 17946
mp 17532 17941 17947
intro 17948
mp 17526 2750 2750
intro 17950
intro 17951
mp 17534 2750 17952
intro 17953
dne 17954
mp 17526 17949 17955
intro 17956
mp 17535 2750 2750
intro 17958
intro 17959
mp 17537 2750 17960
intro 17961
dne 17962
mp 17535 17957 17963
intro 17964
mp 17537 2750 3243
intro 17966
dne 17967
mp 332 17965 17968
intro 17969
mp 17538 17970 2750
mp 17570 2750 17971
intro 17972
gen 17973
mp 17540 17557 17974
intro 17975
dne 17976
gen 17977
gen 17978
gen 17979
gen 17980
mp 803 17523 17981
intro 17982
imp 786 17699
imp 2009 17984
all 17985
all 17986
imp 17987 89
all 17988
imp 17989 89
imp 367 17990
all 17991
spec 17991 5 2750
mp 6537 17993 6565
intro 17994
= 184 648
imp 17996 89
all 17997
imp 17998 89
imp 17999 17984
all 18000
all 18001
imp 18002 89
all 18003
imp 18004 89
imp 510 18005
imp 17991 18006
all 18007
imp 266 738
all 18009
all 18010
imp 18011 89
all 18012
imp 18013 89
imp 6659 18014
ind 17991
= 0 274
imp 18017 89
all 18018
imp 18019 89
imp 18020 89
imp 272 18021
imp 18022 89
imp 16498 18023
imp 266 18024
all 18025
all 18026
spec 18012 0 2750
= 184 17
imp 18029 89
all 18030
imp 18031 89
spec 196 5 2750
= 752 0
imp 18034 89
all 18035
imp 18036 89
imp 112 4312
imp 18037 18038
spec 15907 0 15908
spec 18039 5 18040
mp 266 18041 2750
spec 112 5 2750
mp 6659 18042 18043
mp 18032 18033 18044
intro 18045
dne 18046
intro 18047
intro 18048
gen 18049
gen 18050
mp 18027 18028 18051
intro 18052
intro 18053
mp 18015 18016 18054
imp 819 622
imp 8266 18056
all 18057
all 18058
imp 18059 89
all 18060
imp 18061 89
imp 16771 89
all 18063
imp 786 89
all 18065
imp 18066 89
= 810 274
imp 18068 89
all 18069
imp 18070 89
imp 18071 89
imp 272 18072
imp 18073 89
imp 18074 89
all 18075
imp 18076 89
all 18077
spec 423 282 2750
spec 18078 142 18079
spec 18067 5 18080
imp 16837 17773
imp 880 18082
all 18083
all 18084
imp 18085 89
all 18086
imp 18087 89
* 648 282
s 18089
= 184 18090
imp 18091 89
all 18092
imp 18093 89
* 1 18090
+ 18095 17
= 5 18096
imp 18097 89
all 18098
imp 18099 89
imp 18100 89
imp 18094 18101
imp 18102 89
imp 17870 17773
imp 770 18104
all 18105
all 18106
imp 18107 89
imp 18103 18108
imp 18109 89
imp 18110 89
all 18111
imp 1363 2071
imp 332 18113
all 18114
* 650 599
s 18116
= 184 18117
imp 18118 89
all 18119
imp 18120 89
* 1 18117
+ 18122 17
= 5 18123
imp 18124 89
all 18125
imp 18126 89
imp 18127 89
imp 18121 18128
imp 18129 89
= 599 812
imp 18131 89
all 18132
imp 18133 89
imp 18134 89
imp 809 18135
imp 18136 89
= 127 812
imp 18138 89
all 18139
imp 18140 89
imp 18141 89
imp 809 18142
imp 18143 89
imp 18137 18144
imp 1079 18145
all 18146
all 18147
imp 18148 89
imp 18130 18149
imp 18150 89
imp 18151 89
all 18152
imp 18153 89
imp 1363 18154
imp 18115 18155
imp 1293 18156
imp 367 2847
imp 332 18158
all 18159
= 5 17354
imp 18161 89
all 18162
imp 18163 89
imp 18164 89
imp 17353 18165
imp 18166 89
= 606 16830
imp 18168 89
all 18169
imp 18170 89
imp 18171 89
imp 16828 18172
imp 18173 89
= 127 16830
imp 18175 89
all 18176
imp 18177 89
imp 18178 89
imp 16828 18179
imp 18180 89
imp 18174 18181
imp 598 18182
all 18183
all 18184
imp 18185 89
imp 18167 18186
imp 18187 89
imp 18188 89
all 18189
imp 18190 89
imp 2812 18191
imp 18160 18192
imp 3543 18193
all 18194
= 777 608
imp 18196 89
all 18197
imp 18198 89
imp 18199 89
imp 605 18200
imp 18201 89
imp 18202 622
imp 598 18203
all 18204
all 18205
imp 18206 89
imp 594 18207
imp 18208 89
imp 18209 89
all 18210
imp 18211 89
imp 367 18212
imp 587 18213
imp 580 18214
all 18215
all 18216
spec 638 5 2750
spec 18217 127 18218
spec 18195 17 18219
spec 18157 1 18220
mp 447 18221 2750
imp 3561 2071
imp 332 18223
spec 18224 1 2750
mp 332 18225 2750
= 143 599
imp 18227 89
all 18228
imp 18229 89
imp 3498 123
imp 9663 18231
spec 139 127 5431
spec 18232 282 18233
mp 451 18234 2750
mp 18230 18235 2750
mp 2812 18226 18236
intro 18237
intro 18238
gen 18239
mp 458 18222 18240
= 4012 142
imp 18242 89
all 18243
imp 18244 89
imp 13900 123
imp 16977 18246
spec 139 599 5431
spec 18247 127 18248
* 648 606
s 18250
= 7 18251
imp 18252 89
all 18253
imp 18254 89
* 1 18251
+ 18256 5
= 777 18257
imp 18258 89
all 18259
imp 18260 89
imp 18261 89
imp 18255 18262
imp 18263 89
imp 18264 3608
= 8 810
imp 18266 89
all 18267
imp 18268 89
imp 819 18269
all 18270
= 8 1316
imp 18272 89
all 18273
imp 18274 89
imp 17342 18275
all 18276
all 18277
spec 643 599 2750
spec 18278 282 18279
spec 18271 17 18280
spec 18265 1 18281
mp 16771 18282 2750
mp 3561 18249 18283
mp 18245 18284 2750
mp 451 18241 18285
imp 16860 18144
imp 2175 18287
all 18288
all 18289
imp 18290 89
all 18291
imp 18292 89
spec 18291 1 2750
= 5 282
imp 18295 89
= 752 606
imp 18297 89
all 18298
imp 18299 89
= 599 17455
imp 18301 89
all 18302
imp 18303 89
imp 18304 89
imp 17454 18305
imp 18306 89
= 142 17455
imp 18308 89
all 18309
imp 18310 89
imp 18311 89
imp 17454 18312
imp 18313 89
imp 18307 18314
imp 18300 18315
= 282 16830
imp 18317 89
all 18318
imp 18319 89
imp 18320 89
imp 16828 18321
imp 18322 89
imp 18174 18323
imp 1232 18324
all 18325
spec 18326 5 2750
spec 18316 1 18327
mp 770 18328 2750
* 386 1316
s 18330
= 7 18331
imp 18332 89
all 18333
imp 18334 89
* 1 18331
+ 18336 5
= 3160 18337
imp 18338 89
all 18339
imp 18340 89
imp 18341 89
imp 18335 18342
imp 18343 89
imp 18344 18307
imp 18300 18345
imp 16884 18174
imp 1232 18347
all 18348
spec 18349 5 2750
spec 18346 1 18350
mp 770 18351 2750
mp 16837 18352 2750
mp 17870 18329 18353
intro 18354
spec 16979 282 16980
spec 16986 282 16987
mp 880 18357 2750
mp 9668 18356 18358
mp 18296 18359 2750
mp 770 18355 18360
mp 17773 2750 18361
intro 18362
* 6 777
s 18364
= 184 18365
imp 18366 89
all 18367
imp 18368 89
* 1 18365
+ 18370 17
= 142 18371
imp 18372 89
all 18373
imp 18374 89
imp 18375 89
imp 18369 18376
imp 18377 89
subst 1756 5 282 2750 3218
* 876 810
s 18380
= 7 18381
imp 18382 89
all 18383
imp 18384 89
* 1 18381
+ 18386 5
= 1316 18387
imp 18388 89
all 18389
imp 18390 89
imp 18391 89
imp 18385 18392
imp 18393 89
* 2171 777
s 18395
= 7 18396
imp 18397 89
all 18398
imp 18399 89
* 1 18396
+ 18401 5
= 142 18402
imp 18403 89
all 18404
imp 18405 89
imp 18406 89
imp 18400 18407
imp 18408 89
= 649 18381
imp 18410 89
all 18411
imp 18412 89
+ 18386 142
= 1316 18414
imp 18415 89
all 18416
imp 18417 89
imp 18418 89
imp 18413 18419
imp 18420 89
* 2171 1316
s 18422
= 1364 18423
imp 18424 89
all 18425
imp 18426 89
* 1 18423
+ 18428 282
= 3160 18429
imp 18430 89
all 18431
imp 18432 89
imp 18433 89
imp 18427 18434
imp 18435 89
= 7 18423
imp 18437 89
all 18438
imp 18439 89
+ 18428 5
= 3160 18441
imp 18442 89
all 18443
imp 18444 89
imp 18445 89
imp 18440 18446
imp 18447 89
imp 18448 2793
imp 18436 18449
* 2994 3160
s 18451
= 184 18452
imp 18453 89
all 18454
imp 18455 89
* 1 18452
+ 18457 17
= 4019 18458
imp 18459 89
all 18460
imp 18461 89
imp 18462 89
imp 18456 18463
imp 18464 89
= 7 18452
imp 18466 89
all 18467
imp 18468 89
+ 18457 5
= 4019 18470
imp 18471 89
all 18472
imp 18473 89
imp 18474 89
imp 18469 18475
imp 18476 89
imp 18477 119
imp 18465 18478
all 18479
* 386 4019
s 18481
= 184 18482
imp 18483 89
all 18484
imp 18485 89
* 1 18482
+ 18487 17
= 4092 18488
imp 18489 89
all 18490
imp 18491 89
imp 18492 89
imp 18486 18493
imp 18494 89
= 7 18482
imp 18496 89
all 18497
imp 18498 89
+ 18487 5
= 4092 18500
imp 18501 89
all 18502
imp 18503 89
imp 18504 89
imp 18499 18505
imp 18506 89
imp 18507 119
imp 18495 18508
all 18509
all 18510
= 4179 549
imp 18512 89
all 18513
imp 18514 89
imp 18515 89
imp 547 18516
imp 18517 89
= 4179 704
imp 18519 89
all 18520
imp 18521 89
imp 18522 89
imp 703 18523
imp 18524 89
imp 18525 119
imp 18518 18526
all 18527
all 18528
all 18529
spec 717 810 2750
spec 18530 777 18531
spec 18511 282 18532
spec 18480 127 18533
spec 18450 1 18534
mp 18421 18535 2750
mp 18394 18536 2750
subst 18409 127 1 18537 2750
intro 18538
* 6 1316
s 18540
= 184 18541
imp 18542 89
all 18543
imp 18544 89
* 1 18541
+ 18546 17
= 3160 18547
imp 18548 89
all 18549
imp 18550 89
imp 18551 89
imp 18545 18552
imp 18553 89
refl 282
law 18555
subst 2944 282 5 18379 18556
subst 18554 5 282 18557 2750
mp 18394 18539 18558
subst 18378 282 5 18379 18559
mp 17773 2750 18560
intro 18561
mp 18296 18363 18562
intro 18563
dne 18564
intro 18565
intro 18566
gen 18567
gen 18568
mp 18085 18294 18569
intro 18570
intro 18571
mp 18107 2750 2750
intro 18573
intro 18574
mp 18109 2750 18575
intro 18576
dne 18577
mp 18107 18572 18578
intro 18579
mp 18103 2750 2750
intro 18581
intro 18582
mp 18109 2750 18583
intro 18584
dne 18585
mp 18103 18580 18586
intro 18587
mp 18110 18588 2750
mp 18293 2750 18589
intro 18590
gen 18591
mp 18112 18286 18592
intro 18593
dne 18594
mp 18088 2750 18595
intro 18596
gen 18597
mp 18064 18081 18598
intro 18599
dne 18600
mp 18062 2750 18601
intro 18602
gen 18603
mp 17989 3273 18604
intro 18605
dne 18606
intro 18607
= 25 183
imp 18609 89
all 18610
imp 18611 89
imp 201 123
imp 18612 18613
spec 139 208 5431
spec 18614 17 18615
spec 117 1 2750
mp 117 18616 18617
mp 510 18618 2750
mp 367 18608 18619
intro 18620
intro 18621
gen 18622
mp 18008 18055 18623
mp 17992 17995 18624
intro 18625
intro 18626
intro 18627
gen 18628
gen 18629
gen 18630
gen 18631
mp 751 17983 18632
intro 18633
+ 557 5
= 18635 282
imp 18636 89
all 18637
imp 18638 89
imp 18639 89
imp 703 18640
imp 18641 89
+ 557 17
= 18643 282
imp 18644 89
all 18645
imp 18646 89
imp 18647 89
imp 547 18648
imp 18649 89
= 752 18090
imp 18651 89
all 18652
imp 18653 89
* 18090 1
+ 18655 127
= 18656 599
imp 18657 89
all 18658
imp 18659 89
imp 18660 89
imp 18654 18661
imp 18662 89
= 7 18090
imp 18664 89
all 18665
imp 18666 89
+ 18655 5
= 18668 599
imp 18669 89
all 18670
imp 18671 89
imp 18672 89
imp 18667 18673
imp 18674 89
imp 18675 1967
imp 18663 18676
* 18117 1
+ 18678 17
= 18679 606
imp 18680 89
all 18681
imp 18682 89
imp 18683 89
imp 18121 18684
imp 18685 89
= 7 18117
imp 18687 89
all 18688
imp 18689 89
+ 18678 5
= 18691 606
imp 18692 89
all 18693
imp 18694 89
imp 18695 89
imp 18690 18696
imp 18697 89
imp 18698 119
imp 18686 18699
all 18700
= 674 777
imp 18702 89
all 18703
imp 18704 89
imp 18705 89
imp 673 18706
imp 18707 89
= 392 777
imp 18709 89
all 18710
imp 18711 89
imp 18712 89
imp 390 18713
imp 18714 89
imp 18715 119
imp 18708 18716
all 18717
all 18718
spec 693 142 2750
spec 18719 267 18720
spec 18701 5 18721
spec 18677 1 18722
+ 18095 5
= 599 18724
imp 18725 89
all 18726
imp 18727 89
imp 18728 89
imp 18667 18729
imp 18730 89
imp 18731 18675
* 601 1
+ 18733 5
= 18734 606
imp 18735 89
all 18736
imp 18737 89
imp 18738 89
imp 605 18739
imp 18740 89
imp 615 18741
all 18742
= 777 274
imp 18744 89
all 18745
imp 18746 89
imp 18747 89
imp 272 18748
imp 18749 89
= 406 777
imp 18751 89
all 18752
imp 18753 89
imp 18754 89
imp 272 18755
imp 18756 89
imp 18750 18757
all 18758
all 18759
spec 698 142 2750
spec 18760 127 18761
spec 18743 17 18762
spec 18732 5 18763
mp 556 18764 2750
mp 18650 18723 18765
spec 18732 1 18763
mp 711 18767 2750
mp 18642 18766 18768
intro 18769
intro 18770
gen 18771
gen 18772
gen 18773
gen 18774
gen 18775
mp 718 18634 18776
intro 18777
mp 272 2750 2750
intro 18779
intro 18780
mp 280 2750 18781
intro 18782
dne 18783
mp 272 2750 18784
mp 278 2750 2750
intro 18786
intro 18787
mp 280 2750 18788
intro 18789
dne 18790
spec 18645 1 2750
* 515 5
+ 18793 17
= 18794 1
subst 2929 142 274 2750 3691
= 18794 42
= 557 548
spec 66 268 2750
spec 18798 1 18799
refl 406
law 18801
subst 18797 405 273 18800 18802
subst 18795 274 142 18796 18803
mp 407 18792 18804
intro 18805
mp 18647 2750 18806
intro 18807
gen 18808
mp 277 18791 18809
intro 18810
dne 18811
mp 410 18785 18812
intro 18813
intro 18814
gen 18815
gen 18816
gen 18817
gen 18818
mp 699 18778 18819
intro 18820
imp 660 89
all 18822
+ 655 17
= 656 18824
= 6043 6815
= 142 127
imp 18826 18827
spec 10666 17 10667
spec 18828 655 18829
+ 15720 142
= 18831 1
= 599 1
* 650 1
+ 18834 127
+ 15720 127
= 18835 18836
= 752 650
imp 18838 89
all 18839
imp 18840 89
= 649 876
imp 18842 89
all 18843
imp 18844 89
+ 1083 127
= 18846 599
+ 18834 142
= 18848 599
imp 18849 219
imp 18847 18850
imp 18845 18851
= 1364 2171
imp 18853 89
all 18854
imp 18855 89
+ 1236 142
= 18857 606
* 876 1
+ 18859 282
= 18860 606
imp 18861 219
imp 18858 18862
imp 18856 18863
all 18864
= 2813 2994
imp 18866 89
all 18867
imp 18868 89
+ 3040 282
= 18870 777
* 2171 1
+ 18872 17
= 18873 777
imp 18874 219
imp 18871 18875
imp 18869 18876
all 18877
all 18878
= 649 7623
imp 18880 89
all 18881
imp 18882 89
+ 4364 127
= 18884 810
* 2994 1
+ 18886 17
= 18887 810
imp 18888 219
imp 18885 18889
imp 18883 18890
all 18891
all 18892
all 18893
all 10596
spec 668 282 2750
spec 18895 142 18896
spec 18894 17 18897
spec 18879 127 18898
spec 18865 1 18899
spec 18852 5 18900
mp 18841 18901 2750
mp 660 18902 2750
mp 657 18903 2750
mp 123 3822 18904
= 1364 876
imp 18906 89
all 18907
imp 18908 89
= 18831 599
= 18835 599
imp 18911 367
imp 18910 18912
imp 18909 18913
= 2813 2171
imp 18915 89
all 18916
imp 18917 89
+ 1236 282
= 18919 606
+ 18859 142
= 18921 606
imp 18922 219
imp 18920 18923
imp 18918 18924
all 18925
= 2901 2994
imp 18927 89
all 18928
imp 18929 89
+ 3040 599
= 18931 777
imp 18932 18875
imp 18930 18933
all 18934
all 18935
spec 18894 127 18897
spec 18936 17 18937
spec 18926 5 18938
spec 18914 1 18939
mp 654 18940 2750
mp 657 18941 2750
mp 660 18942 2750
mp 219 18905 18943
subst 1756 5 1 18944 3218
subst 1573 1 5 18945 4545
refl 18824
law 18947
subst 18837 5 1 18946 18948
= 1 18846
refl 659
law 18951
subst 18950 659 282 2750 18952
subst 18833 659 18824 18949 18953
subst 18832 282 18824 18954 2750
mp 18825 18830 18955
mp 15646 2750 18956
intro 18957
gen 18958
mp 18823 2750 18959
intro 18960
dne 18961
mp 37 2750 18962
intro 18963
gen 18964
mp 677 2750 18965
intro 18966
dne 18967
intro 18968
mp 685 2750 2750
intro 18970
intro 18971
mp 687 2750 18972
intro 18973
dne 18974
mp 685 18969 18975
intro 18976
mp 390 2750 2750
intro 18978
intro 18979
mp 687 2750 18980
intro 18981
dne 18982
mp 390 18977 18983
intro 18984
mp 688 18985 2750
intro 18986
mp 678 2750 2750
intro 18988
intro 18989
mp 680 2750 18990
intro 18991
dne 18992
mp 678 18987 18993
intro 18994
intro 12680
intro 18996
mp 680 2750 18997
intro 18998
dne 18999
mp 673 18995 19000
intro 19001
mp 681 19002 2750
intro 19003
intro 19004
gen 19005
gen 19006
gen 19007
gen 19008
mp 694 18821 19009
intro 19010
s 18831
+ 19012 1
= 19013 18831
imp 19014 89
all 19015
imp 19016 89
spec 196 656 2750
+ 18846 1
= 19019 18831
imp 19020 89
all 19021
imp 19022 89
= 19013 18846
imp 19024 89
all 19025
imp 19026 89
+ 16065 282
s 19028
+ 19029 1
+ 6098 142
= 19030 19031
imp 19032 89
all 19033
imp 19034 89
+ 19031 1
= 19036 5
imp 19037 89
all 19038
imp 19039 89
= 19030 5
imp 19041 89
all 19042
imp 19043 89
imp 19040 19044
imp 19035 19045
* 2171 142
+ 19047 599
s 19048
+ 19049 1
= 19050 17
imp 19051 89
all 19052
imp 19053 89
= 19050 5
imp 19055 89
all 19056
imp 19057 89
imp 123 19058
imp 19054 19059
all 19060
s 656
spec 140 19062 2750
spec 19061 659 19063
spec 19046 656 19064
+ 15720 650
+ 19066 1
= 19067 18846
imp 19068 89
all 19069
imp 19070 89
= 19013 19066
imp 19072 89
all 19073
imp 19074 89
+ 16065 876
= 19030 19076
imp 19077 89
all 19078
imp 19079 89
+ 19076 1
= 19081 5
imp 19082 89
all 19083
imp 19084 89
imp 19085 19044
imp 19080 19086
+ 655 648
spec 19061 19088 19063
spec 19087 659 19089
+ 15720 648
+ 19091 1
= 19092 19066
imp 19093 89
all 19094
imp 19095 89
= 19013 19091
imp 19097 89
all 19098
imp 19099 89
+ 16065 650
= 19030 19101
imp 19102 89
all 19103
imp 19104 89
+ 19101 1
= 19106 5
imp 19107 89
all 19108
imp 19109 89
imp 19110 19044
imp 19105 19111
+ 655 386
spec 19061 19113 19063
spec 19112 19088 19114
= 19062 19113
= 19012 1
imp 19117 19044
spec 125 19062 2750
spec 19118 19113 19119
= 1 19091
addS 655 127
law 19122
refl 19113
law 19124
subst 19121 19113 19062 19123 19125
mp 19116 19120 19126
mp 19100 19115 19127
+ 15720 1
= 19129 15720
imp 19130 89
all 19131
imp 19132 89
+ 16065 1
= 19134 16065
imp 19135 89
all 19136
imp 19137 89
+ 16065 5
= 19106 19139
imp 19140 89
all 19141
imp 19142 89
imp 3919 19143
imp 19138 19144
+ 19047 1
= 19146 19047
imp 19147 89
all 19148
imp 19149 89
+ 19047 17
+ 19151 1
+ 19047 5
= 19152 19153
imp 19154 89
all 19155
imp 19156 89
imp 123 19157
imp 19150 19158
all 19159
+ 17155 1
= 19161 127
imp 19162 89
all 19163
imp 19164 89
+ 17155 17
+ 19166 1
= 19167 150
imp 19168 89
all 19169
imp 19170 89
imp 123 19171
imp 19165 19172
all 19173
all 19174
spec 159 655 2750
spec 19175 655 19176
spec 19160 386 19177
spec 19145 648 19178
spec 107 655 2750
mp 19133 19179 19180
mp 654 19181 2750
mp 19096 19128 19182
mp 19075 19090 19183
+ 1083 1
= 19185 18846
imp 19186 89
all 19187
imp 19188 89
= 19067 1083
imp 19190 89
all 19191
imp 19192 89
= 19081 6098
imp 19194 89
all 19195
imp 19196 89
= 6099 5
imp 19198 89
all 19199
imp 19200 89
imp 19201 19085
imp 19197 19202
+ 19047 2171
+ 19204 1
= 19205 17
imp 19206 89
all 19207
imp 19208 89
= 19205 5
imp 19210 89
all 19211
imp 19212 89
imp 123 19213
imp 19209 19214
all 19215
spec 140 19088 2750
spec 19216 658 19217
spec 19203 659 19218
* 650 183
+ 19220 1
= 19221 1083
imp 19222 89
all 19223
imp 19224 89
= 19067 19220
imp 19226 89
all 19227
imp 19228 89
* 876 386
= 19081 19230
imp 19231 89
all 19232
imp 19233 89
+ 19230 1
= 19235 5
imp 19236 89
all 19237
imp 19238 89
imp 19239 19085
imp 19234 19240
* 648 6
spec 19216 19242 19217
spec 19241 658 19243
= 19088 19242
= 19066 1
imp 19246 19085
spec 125 19088 2750
spec 19247 19242 19248
= 1 19220
mulS 648 5
law 19251
refl 19242
law 19253
subst 19250 19242 19088 19252 19254
mp 19245 19249 19255
mp 19229 19244 19256
= 19235 1236
imp 19258 89
all 19259
imp 19260 89
imp 4312 19261
imp 16064 19262
= 2901 2171
imp 19264 89
all 19265
imp 19266 89
= 6112 3040
imp 19268 89
all 19269
imp 19270 89
imp 123 19271
imp 19267 19272
all 19273
= 2995 127
imp 19275 89
all 19276
imp 19277 89
* 2994 17
+ 19279 1
= 19280 163
imp 19281 89
all 19282
imp 19283 89
imp 123 19284
imp 19278 19285
all 19286
all 19287
spec 172 648 2750
spec 19288 648 19289
spec 19274 6 19290
spec 19263 1 19291
mp 16060 19292 16098
mp 201 19293 2750
mp 19225 19257 19294
mp 19193 19219 19295
= 659 659
spec 19187 17 2750
mp 19297 19298 18952
intro 19299
mp 19189 19296 19300
mp 19071 19184 19301
mp 19027 19065 19302
= 659 656
= 18846 1
imp 19305 19040
spec 125 659 2750
spec 19306 656 19307
= 1 18831
refl 656
law 19310
subst 19309 656 282 2750 19311
subst 19305 282 656 19312 2750
mp 19304 19308 19313
mp 19023 19303 19314
mp 19017 19018 19315
intro 19316
mp 201 19317 16365
intro 19318
dne 19319
intro 19320
intro 19321
intro 19322
gen 19323
gen 19324
gen 19325
gen 19326
gen 19327
gen 19328
mp 669 19011 19329
intro 19330
mp 219 13125 12390
subst 1573 1 5 2750 4545
mp 119 13748 19333
mp 123 2750 19334
intro 19335
mp 1595 19332 19336
intro 19337
gen 19338
gen 19339
mp 647 19331 19340
intro 19341
+ 5 273
= 19343 142
spec 9661 273 2750
* 5 515
+ 17 19346
= 19347 1
spec 7474 273 7475
subst 19348 274 142 18796 19349
mp 19344 19345 19350
intro 19351
mp 9663 2750 19352
intro 19353
gen 19354
mp 277 18791 19355
intro 19356
dne 19357
intro 19358
gen 19359
gen 19360
gen 19361
gen 19362
mp 644 19342 19363
intro 19364
s 10620
* 19366 1
* 18090 17
s 19368
= 19367 19369
imp 19370 89
all 19371
imp 19372 89
imp 1920 19373
all 19374
imp 19375 89
all 19376
imp 219 455
imp 332 19378
all 19379
* 6 599
s 19381
* 19382 1
* 16758 17
s 19384
= 19383 19385
imp 19386 89
all 19387
imp 19388 89
imp 510 19389
all 19390
imp 19391 89
all 19392
imp 19393 89
imp 19380 19394
imp 447 19395
spec 529 17 2750
spec 19396 5 19397
mp 580 19398 2750
mp 587 19399 2750
+ 18095 127
= 5 19401
imp 19402 89
all 19403
imp 19404 89
imp 19405 89
imp 18654 19406
imp 19407 89
imp 786 17773
imp 770 19409
all 19410
all 19411
imp 19412 89
imp 19408 19413
imp 19414 89
imp 19415 89
all 19416
imp 19417 89
s 18793
* 514 282
+ 19420 17
* 19419 19421
+ 282 19422
= 19423 549
imp 19424 89
all 19425
imp 19426 89
imp 19427 89
imp 547 19428
imp 19429 89
* 18117 127
s 19431
* 18116 606
+ 19433 142
* 19432 19434
+ 606 19435
= 19436 608
imp 19437 89
all 19438
imp 19439 89
imp 19440 89
imp 605 19441
imp 19442 89
imp 615 19443
imp 598 19444
all 19445
all 19446
imp 19447 89
imp 19430 19448
imp 19449 89
s 405
* 267 142
+ 19452 5
* 19451 19453
+ 142 19454
spec 19416 19455 2750
= 25 514
imp 19457 89
all 19458
imp 19459 89
imp 136 16985
spec 190 5 2750
spec 19461 267 19462
= 143 514
imp 19464 89
all 19465
imp 19466 89
imp 3498 136
imp 10542 19468
spec 6480 127 6481
spec 19469 267 19470
mp 9582 19471 2750
= 6519 514
imp 19473 89
all 19474
imp 19475 89
= 143 6518
imp 19477 89
all 19478
imp 19479 89
* 51 282
= 1307 19481
imp 19482 89
all 19483
imp 19484 89
+ 19481 1
= 19486 5
imp 19487 89
all 19488
imp 19489 89
imp 19490 3498
imp 19485 19491
spec 6968 5715 6969
spec 19492 267 19493
= 127 5715
spec 6981 5715 6982
= 1 6518
spec 56 127 2750
refl 5715
law 19499
subst 19497 5715 127 19498 19500
mp 19495 19496 19501
mp 19480 19494 19502
= 19486 655
imp 19504 89
all 19505
imp 19506 89
imp 3498 19507
imp 10502 19508
= 319 650
imp 19510 89
all 19511
imp 19512 89
= 6484 1083
imp 19514 89
all 19515
imp 19516 89
imp 123 19517
imp 19513 19518
all 19519
spec 6558 183 6559
spec 19520 127 19521
spec 19509 127 19522
spec 323 17 2750
mp 4966 19523 19524
mp 6372 19525 7052
mp 19476 19503 19526
mp 19467 19472 19527
mp 19460 19463 19528
mp 547 2750 19529
* 1 19453
+ 19531 142
* 19532 268
+ 19533 5
= 19455 19534
spec 19425 19532 2750
s 557
* 19537 19421
+ 282 19538
* 1 19421
+ 19540 282
* 19541 515
+ 19542 17
= 19539 19543
s 18655
* 18089 599
+ 19546 5
* 19545 19547
+ 599 19548
* 1 19547
+ 19550 599
* 19551 18090
+ 19552 5
= 19549 19553
all 19554
s 18678
* 18116 17
+ 19557 5
* 19556 19558
+ 17 19559
* 1 19558
+ 19561 17
* 19562 18117
+ 19563 5
= 19560 19564
all 19565
all 19566
spec 542 267 2750
spec 19567 142 19568
spec 19555 5 19569
spec 19544 1 19570
mp 19535 19536 19571
intro 19572
mp 19427 19530 19573
intro 19574
mp 19430 2750 19575
= 18733 19435
imp 19577 89
all 19578
imp 19579 89
* 17317 1
= 19581 5
imp 19582 89
all 19583
imp 19584 89
+ 777 5
= 19586 17354
imp 19587 89
all 19588
imp 19589 89
imp 19590 89
imp 17353 19591
imp 19592 89
imp 19585 19593
imp 17361 19594
+ 19546 127
* 19369 19596
= 184 17363
imp 19598 89
all 19599
imp 19600 89
+ 17368 17
= 810 19602
imp 19603 89
all 19604
imp 19605 89
imp 19606 89
imp 19601 19607
imp 19608 89
* 17363 1
= 19610 5
imp 19611 89
all 19612
imp 19613 89
+ 810 5
= 19615 19602
imp 19616 89
all 19617
imp 19618 89
imp 19619 89
imp 19601 19620
imp 19621 89
imp 19614 19622
imp 19609 19623
all 19624
= 184 17878
imp 19626 89
all 19627
imp 19628 89
+ 17883 17
= 1316 19630
imp 19631 89
all 19632
imp 19633 89
imp 19634 89
imp 19629 19635
imp 19636 89
* 17878 1
= 19638 5
imp 19639 89
all 19640
imp 19641 89
+ 1316 5
= 19643 19630
imp 19644 89
all 19645
imp 19646 89
imp 19647 89
imp 19629 19648
imp 19649 89
imp 19642 19650
imp 19637 19651
all 19652
all 19653
= 3160 549
imp 19655 89
all 19656
imp 19657 89
imp 19658 89
imp 547 19659
imp 19660 89
+ 3160 5
= 19662 549
imp 19663 89
all 19664
imp 19665 89
imp 19666 89
imp 547 19667
imp 19668 89
imp 561 19669
imp 19661 19670
all 19671
all 19672
all 19673
spec 575 599 2750
spec 19674 282 19675
spec 19654 5 19676
spec 19625 1 19677
spec 19595 19597 19678
mp 615 19679 2750
= 18733 19432
imp 19681 89
all 19682
imp 19683 89
* 876 606
s 19685
* 19686 142
s 19687
= 19581 19688
imp 19689 89
all 19690
imp 19691 89
* 19688 5
= 19581 19693
imp 19694 89
all 19695
imp 19696 89
imp 19692 19697
= 19610 17
imp 19699 89
all 19700
imp 19701 89
= 19610 69
imp 19703 89
all 19704
imp 19705 89
imp 19702 19706
all 19707
spec 352 19366 2750
spec 19708 19369 19709
spec 19698 19596 19710
* 6 606
s 19712
* 19713 1
= 19714 19688
imp 19715 89
all 19716
imp 19717 89
imp 10102 19718
spec 19719 5 2750
mp 598 19720 2750
mp 19684 19711 19721
mp 19580 19680 19722
intro 19723
intro 19724
gen 19725
gen 19726
mp 19447 19576 19727
intro 19728
mp 19450 19456 19729
intro 19730
mp 19418 2750 19731
intro 19732
gen 19733
mp 19377 19400 19734
intro 19735
dne 19736
intro 19737
intro 19738
intro 19739
gen 19740
gen 19741
gen 19742
gen 19743
mp 639 19365 19744
intro 19745
mp 547 2750 2750
intro 19747
intro 19748
mp 555 2750 19749
intro 19750
dne 19751
mp 547 2750 19752
mp 553 2750 2750
intro 19754
intro 19755
mp 555 2750 19756
intro 19757
dne 19758
+ 599 17
= 19760 19401
imp 19761 89
all 19762
imp 19763 89
= 18655 17
imp 19765 89
all 19766
+ 606 127
+ 18122 142
= 19768 19769
imp 19770 89
all 19771
imp 19772 89
* 8 18090
+ 19774 127
= 19760 19775
spec 19771 8 2750
* 18 18117
+ 19778 142
= 6815 19779
* 5 18090
+ 19781 127
refl 599
law 19783
subst 8451 599 19782 2750 19784
* 17 18117
+ 19786 142
+ 19787 1
= 19788 19779
* 18117 5
= 1 19790
refl 18655
law 19792
subst 19791 18655 17 2750 19793
subst 1737 17 18655 19794 3208
+ 19787 19790
= 19796 1
* 1 9146
* 5 9146
+ 283 127
+ 19799 19800
+ 5 19801
+ 6699 19802
+ 19798 19803
+ 1 19804
= 1 19779
= 19779 1
+ 19799 283
+ 5 19808
+ 6699 19809
+ 19798 19810
+ 1 19811
+ 19812 127
* 5 9208
* 17 9208
+ 19815 11301
+ 17 19816
+ 1005 19817
+ 19814 19818
+ 5 19819
+ 19820 142
= 19821 1
+ 19811 127
+ 1 19823
+ 19819 142
+ 5 19825
= 19826 8
= 19825 1
+ 19810 127
+ 19798 19829
+ 19818 142
+ 19814 19831
+ 19814 1
= 19832 19833
= 19831 1
+ 19809 127
+ 6699 19836
+ 19817 142
+ 1005 19838
= 19839 13860
= 19838 1
+ 19808 127
+ 5 19842
+ 19816 142
+ 17 19844
= 19845 25
+ 19816 1
+ 11301 1
+ 19815 19848
= 19847 19849
* 599 606
* 127 19851
+ 19852 5
+ 19853 1
+ 19852 8
= 19854 19855
all 19856
spec 23 19799 2750
spec 19857 283 19858
spec 19850 127 19859
refl 19843
law 19861
subst 19846 19842 19801 19860 19862
+ 19817 1
+ 17 19847
= 19864 19865
+ 127 8
= 174 19867
all 19868
spec 23 5 2750
spec 19869 19808 19870
spec 19866 127 19871
subst 19841 19843 19802 19863 19872
refl 19837
law 19874
subst 19840 19836 19802 19873 19875
+ 19818 1
+ 1005 19864
= 19877 19878
+ 11438 5
+ 19880 1
+ 11438 8
= 19881 19882
all 19883
spec 23 6699 2750
spec 19884 19809 19885
spec 19879 127 19886
subst 19835 19837 19803 19876 19887
refl 19830
law 19889
subst 19834 19829 19803 19888 19890
+ 19819 1
+ 19814 19877
= 19892 19893
* 17 19851
+ 19895 5
+ 19896 1
+ 19895 8
= 19897 19898
all 19899
spec 23 19798 2750
spec 19900 19810 19901
spec 19894 127 19902
subst 19828 19830 19804 19891 19903
refl 19824
law 19905
subst 19827 19823 19804 19904 19906
+ 19820 1
+ 5 19892
= 19908 19909
spec 23 1 2750
spec 22 19811 19911
spec 19910 127 19912
subst 19822 19824 19805 19907 19913
= 19779 6043
= 19778 1
+ 9146 282
+ 51 19917
* 13 19918
+ 9208 599
+ 51 19920
* 12124 19921
= 19922 1
+ 19798 6699
+ 1 19924
+ 19925 19809
+ 19814 1005
+ 5 19927
+ 19928 19817
= 19929 1
+ 19924 19809
+ 1 19931
+ 19927 19817
+ 5 19933
= 19934 8
+ 19927 1
+ 19814 13860
= 19936 19937
spec 19900 6699 19901
spec 19938 19809 19939
refl 19932
law 19941
subst 19935 19931 19811 19940 19942
+ 19928 1
+ 5 19936
= 19944 19945
spec 22 19924 19911
spec 19946 19809 19947
subst 19930 19932 19812 19943 19948
* 1 19918
* 5 19918
+ 19950 19951
* 5 19921
* 17 19921
+ 19953 19954
= 19955 1
+ 19925 19951
+ 19928 19954
= 19958 19944
= 19954 1
* 5 19917
+ 2232 19961
* 17 19920
+ 6327 19963
= 19964 1
+ 5 19961
+ 17 19963
= 19967 25
+ 9208 1
* 17 19969
+ 19815 70
= 19970 19971
* 127 8
+ 163 341
= 19973 19974
all 19975
spec 74 5 2750
spec 19976 9146 19977
spec 19972 282 19978
refl 19966
law 19980
subst 19968 19961 19808 19979 19981
+ 1 19963
= 19964 19983
refl 19962
law 19985
subst 19984 2232 5 15136 19986
subst 19965 19966 19809 19982 19987
* 17 319
+ 6327 70
= 19989 19990
spec 19976 51 19977
spec 19991 19917 19992
subst 19960 19962 19809 19988 19993
refl 19957
law 19995
subst 19959 19951 19809 19994 19996
+ 1 19954
= 19955 19998
= 19953 1
* 1 19917
+ 52 20001
* 5 19920
+ 2232 20003
= 20004 1
+ 1 20001
+ 5 20003
= 20007 8
* 5 19969
+ 19814 59
= 20009 20010
spec 73 9146 7138
spec 20011 282 20012
refl 20006
law 20014
subst 20008 20001 19924 20013 20015
+ 1 20003
= 20004 20017
refl 20002
law 20019
subst 20018 52 1 7125 20020
subst 20005 20006 19925 20016 20021
spec 7137 19917 7139
subst 20000 20002 19925 20022 20023
refl 19952
law 20025
subst 19999 19950 19925 20024 20026
subst 19956 19957 19926 19997 20027
* 12124 1
+ 59 70
= 20029 20030
spec 80 1 2750
spec 79 5 20032
spec 20031 19918 20033
subst 19923 19952 19926 20028 20034
subst 19923 19926 19812 19949 20035
* 13 18090
* 12124 18117
= 20038 20029
= 18117 1
+ 19917 51
+ 19920 51
= 20042 1
+ 51 282
+ 9146 20044
+ 9208 319
+ 51 19969
= 20046 20047
+ 19851 8
+ 19851 1
+ 5 20050
= 20049 20051
all 20052
spec 34 9146 2750
spec 20053 51 20054
spec 20048 282 20055
+ 9146 15363
+ 599 51
+ 9208 20058
= 20059 19969
spec 11786 51 11787
refl 20057
law 20062
subst 20060 15363 20044 20061 20063
+ 19920 1
+ 9208 3856
= 20065 20066
+ 19851 5
+ 20068 1
= 20069 20049
all 20070
spec 23 9146 2750
spec 20071 282 20072
spec 20067 51 20073
subst 20043 20057 20045 20064 20074
subst 20043 20045 19918 20056 20075
s 19917
= 1 20042
+ 19917 0
s 20079
+ 19920 0
s 20081
= 20082 208
add0 19917
law 20084
refl 20080
law 20086
subst 20083 20079 19917 20085 20087
addS 19917 0
law 20089
subst 20043 20080 20077 20088 20090
refl 20041
law 20092
subst 20078 20041 20077 20091 20093
= 18117 208
= 18116 1
* 6009 282
* 20044 599
= 20098 1
+ 282 9146
spec 11786 9146 11787
+ 19481 9146
* 51 599
+ 20103 9208
+ 1 9208
= 20104 20105
spec 56 282 2750
refl 20102
law 20108
subst 20106 19481 282 20107 20109
* 20044 1
+ 55 1825
= 20111 20112
spec 6035 142 6036
spec 20113 282 20114
subst 20099 20102 20100 20110 20115
subst 20099 20100 19917 20101 20116
= 18116 11325
= 650 1
= 1 15363
= 15363 1
= 15065 208
add0 142
law 20123
refl 6053
law 20125
subst 20122 6052 142 20124 20126
addS 142 0
law 20128
subst 20121 6053 648 20127 20129
refl 6047
law 20131
subst 20120 6047 648 20130 20132
subst 20119 6047 6009 15366 20133
refl 18089
law 20135
subst 20118 648 6009 20134 20136
subst 20096 20097 19917 20117 20137
refl 18090
law 20139
subst 20095 18089 19917 20138 20140
subst 20040 20077 20041 20094 20141
subst 20040 20041 19918 20076 20142
refl 20037
law 20144
subst 20039 18090 19918 20143 20145
= 19778 18122
refl 19774
law 20148
subst 20147 8 13 12146 20149
subst 19916 20037 19919 20146 20150
subst 19916 19919 19812 20036 20151
refl 19775
law 20153
subst 19915 19774 19812 20152 20154
subst 19807 19813 19805 19914 20155
subst 19806 19775 19805 20156 20154
+ 19802 19925
+ 11301 142
+ 19815 20159
+ 17 20160
+ 20161 19928
= 20162 1
+ 6699 19801
+ 19798 20164
+ 1 20165
+ 5 20166
+ 1005 20160
+ 19814 20168
+ 5 20169
+ 17 20170
= 20171 1
+ 5 20165
+ 1 20173
+ 17 20169
+ 5 20175
= 20176 8
= 20175 1
+ 5 20164
+ 19798 20179
+ 17 20168
+ 19814 20181
= 20182 19833
+ 17 13860
+ 1005 25
= 20184 20185
+ 5 128
= 19867 20187
all 20188
spec 34 5 2750
spec 20189 6699 20190
spec 20186 19801 20191
refl 20180
law 20193
subst 20183 20179 19803 20192 20194
+ 17 19833
+ 19814 25
= 20196 20197
spec 20189 19798 20190
spec 20198 20164 20199
subst 20178 20180 19804 20195 20200
refl 20174
law 20202
subst 20177 20173 19804 20201 20203
spec 20189 1 20190
spec 32 20165 20205
subst 20172 20174 19805 20204 20206
+ 19801 19925
+ 5 20208
+ 20160 19928
+ 17 20210
= 20211 25
= 20210 1
+ 6699 19800
+ 19798 20214
+ 1 20215
+ 19799 20216
+ 1005 20159
+ 19814 20218
+ 5 20219
+ 19815 20220
= 20221 1
+ 19799 20215
+ 1 20223
+ 19815 20219
+ 5 20225
= 20226 8
= 20225 1
+ 19799 20214
+ 19798 20229
+ 19815 20218
+ 19814 20231
= 20232 19833
+ 19815 13860
+ 19815 1
+ 1005 20235
= 20234 20236
+ 19852 1
+ 5 20238
= 19855 20239
all 20240
spec 34 19799 2750
spec 20241 6699 20242
spec 20237 19800 20243
refl 20230
law 20245
subst 20233 20229 20164 20244 20246
+ 19815 19833
+ 19814 20235
= 20248 20249
spec 20241 19798 20242
spec 20250 20214 20251
subst 20228 20230 20165 20247 20252
refl 20224
law 20254
subst 20227 20223 20165 20253 20255
+ 19815 8
+ 5 20235
= 20257 20258
spec 20241 1 20242
spec 20259 20215 20260
subst 20222 20224 20166 20256 20261
+ 19800 19925
+ 19799 20263
+ 20159 19928
+ 19815 20265
= 20266 20235
= 20265 1
+ 6699 127
+ 19798 20269
+ 1 20270
+ 283 20271
+ 1005 142
+ 19814 20273
+ 5 20274
+ 11301 20275
= 20276 1
+ 283 20270
+ 1 20278
+ 11301 20274
+ 5 20280
= 20281 8
= 20280 1
+ 283 20269
+ 19798 20284
+ 11301 20273
+ 19814 20286
= 20287 19833
+ 11301 13860
+ 1005 19848
= 20289 20290
+ 5227 8
+ 5227 1
+ 5 20293
= 20292 20294
all 20295
spec 34 283 2750
spec 20296 6699 20297
spec 20291 127 20298
refl 20285
law 20300
subst 20288 20284 20214 20299 20301
+ 11301 19833
+ 19814 19848
= 20303 20304
spec 20296 19798 20297
spec 20305 20269 20306
subst 20283 20285 20215 20302 20307
refl 20279
law 20309
subst 20282 20278 20215 20308 20310
+ 11301 8
+ 5 19848
= 20312 20313
spec 20296 1 20297
spec 20314 20270 20315
subst 20277 20279 20216 20311 20316
+ 127 19925
+ 283 20318
+ 142 19928
+ 11301 20320
= 20321 19848
= 20320 1
+ 127 19924
+ 1 20324
+ 142 19927
+ 5 20326
= 20327 8
= 20326 1
+ 127 6699
+ 19798 20330
+ 142 1005
+ 19814 20332
= 20333 19833
spec 6044 6699 6045
refl 20331
law 20336
subst 20334 20330 20269 20335 20337
+ 142 19833
+ 19814 143
= 20339 20340
+ 282 8
+ 5 1307
= 20342 20343
all 20344
spec 34 127 2750
spec 20345 19798 20346
spec 20341 6699 20347
subst 20329 20331 20270 20338 20348
refl 20325
law 20350
subst 20328 20324 20270 20349 20351
spec 20345 1 20346
spec 15357 19924 20353
subst 20323 20325 20271 20352 20354
refl 20319
law 20356
subst 20322 20318 20271 20355 20357
+ 20159 1
+ 11301 143
= 20359 20360
+ 5227 5
+ 20362 1
= 20363 20292
all 20364
spec 23 283 2750
spec 20365 127 20366
spec 20361 19925 20367
subst 20268 20319 20272 20358 20368
subst 20268 20272 20216 20317 20369
refl 20264
law 20371
subst 20267 20263 20216 20370 20372
+ 20160 1
+ 19815 20359
= 20374 20375
spec 19857 19800 19858
spec 20376 19925 20377
subst 20213 20264 20217 20373 20378
subst 20213 20217 20166 20262 20379
refl 20209
law 20381
subst 20212 20208 20166 20380 20382
+ 20161 1
+ 17 20374
= 20384 20385
spec 19869 19801 19870
spec 20386 19925 20387
subst 20163 20209 20167 20383 20388
subst 20163 20167 19805 20207 20389
+ 19802 18655
+ 20161 19790
= 20392 20384
= 19790 1
* 19918 1
* 19921 5
= 20396 1
* 19917 1
+ 55 20398
* 19920 5
+ 248 20400
= 20401 1
+ 1 20398
+ 5 20400
= 20404 8
= 20400 1
+ 9420 1825
* 9208 5
+ 20408 7026
= 20409 1
+ 19798 1825
+ 19814 7026
= 20412 19833
= 7836 11325
spec 66 282 2750
spec 20414 1 20415
refl 20411
law 20417
subst 20413 1825 6699 20416 20418
= 20409 12410
= 20408 1
* 142 6699
* 282 1005
= 20423 1
* 5867 282
* 283 1
* 5 1825
= 20426 20427
spec 85 142 9489
spec 20428 282 20429
* 1858 282
* 1823 599
= 20432 11325
spec 9372 1 9373
refl 20431
law 20435
subst 20433 1858 5867 20434 20436
= 1 20432
spec 12980 1 12981
spec 9405 282 20439
subst 20438 20431 20422 20440 20436
subst 20424 20431 20425 20437 20441
subst 20424 20425 19798 20430 20442
* 282 7026
= 20444 1825
refl 9421
law 20446
subst 20445 1825 6699 20416 20447
* 9208 1
* 282 7836
= 20449 20450
spec 12980 282 12981
spec 20451 1 20452
subst 20421 9421 20422 20448 20453
subst 20421 20422 19798 20443 20454
refl 20407
law 20456
subst 20420 9420 19798 20455 20457
subst 20410 20411 19924 20419 20458
* 19920 1
+ 20449 7836
= 20460 20461
* 20068 1
* 19851 1
+ 20464 59
= 20463 20465
all 20466
spec 80 9146 2750
spec 20467 282 20468
spec 20462 1 20469
subst 20406 20407 19924 20459 20470
refl 20403
law 20472
subst 20405 20398 19924 20471 20473
+ 1 20400
= 20401 20475
refl 20399
law 20477
subst 20476 55 1 5685 20478
subst 20402 20403 19925 20474 20479
* 19921 1
+ 55 20460
= 20481 20482
spec 6035 19917 6036
spec 20483 1 20484
subst 20397 20399 19925 20480 20485
= 19790 64
subst 20487 18090 19918 20143 19793
subst 20394 20395 19925 20486 20488
refl 20391
law 20490
subst 20393 18655 19925 20489 20491
+ 1 19790
= 19796 20493
= 19787 1
= 19787 6043
= 19786 1
= 19786 70
refl 19781
law 20499
subst 20498 18090 19918 20143 20500
subst 20497 19951 19809 19994 20501
refl 19782
law 20503
subst 20496 19781 19809 20502 20504
subst 20495 19836 19802 19873 20505
+ 19782 18655
refl 20507
law 20508
subst 20494 19782 19802 20506 20509
subst 19797 20391 20158 20492 20510
subst 19797 20158 19805 20390 20511
subst 19797 19805 19775 20157 20512
subst 19789 18655 17 19795 20513
subst 19780 19782 599 19785 20514
mp 19776 19777 20515
intro 20516
mp 19773 2750 20517
intro 20518
gen 20519
mp 19767 2750 20520
intro 20521
dne 20522
mp 19764 2750 20523
intro 20524
gen 20525
mp 552 19759 20526
intro 20527
dne 20528
mp 566 19753 20529
intro 20530
intro 20531
intro 20532
gen 20533
gen 20534
gen 20535
gen 20536
gen 20537
mp 576 19746 20538
intro 20539
* 753 1952
+ 127 20541
= 20542 1
* 1 2207
* 127 127
* 17 20545
* 1 20546
+ 17 2091
+ 5 20548
+ 20547 20549
+ 9473 20550
+ 20544 20551
+ 64 20552
* 5 1952
+ 20554 127
* 20555 648
+ 20556 17
= 1 20557
= 20557 1
+ 20547 20548
+ 9473 20560
+ 20544 20561
+ 64 20562
+ 20563 5
* 5 2086
* 142 142
* 127 20566
* 5 20567
+ 127 8868
+ 20568 20569
+ 9376 20570
+ 20565 20571
+ 2593 20572
+ 20573 17
= 20574 1
+ 20562 5
+ 64 20576
+ 20572 17
+ 2593 20578
+ 2593 1
= 20579 20580
= 20578 1
+ 20561 5
+ 20544 20583
+ 20571 17
+ 20565 20585
+ 20565 1
= 20586 20587
= 20585 1
+ 20560 5
+ 9473 20590
+ 20570 17
+ 9376 20592
+ 9376 1
= 20593 20594
= 20592 1
+ 20548 5
+ 20547 20597
+ 20569 17
+ 20568 20599
+ 20568 1
= 20600 20601
= 20599 1
+ 5 2091
+ 17 20604
+ 127 25
+ 17 128
= 20606 20607
spec 15358 5 15359
spec 20608 2091 20609
+ 2091 5
+ 17 20611
+ 8868 17
+ 127 20613
= 20614 128
+ 8868 1
+ 1 8868
= 20616 20617
spec 15 2091 2750
spec 20618 5 20619
refl 20612
law 20621
subst 20615 20611 20604 20620 20622
+ 20569 1
+ 127 20616
= 20624 20625
spec 15374 2091 15375
spec 20626 5 20627
subst 20603 20612 20605 20623 20628
subst 20603 20605 20549 20610 20629
refl 20598
law 20631
subst 20602 20597 20549 20630 20632
+ 20570 1
+ 20568 20624
= 20634 20635
* 282 282
* 142 20637
* 17 20638
+ 20639 5
+ 20640 1
+ 20639 8
= 20641 20642
all 20643
spec 23 20547 2750
spec 20644 20548 20645
spec 20636 5 20646
subst 20596 20598 20550 20633 20647
refl 20591
law 20649
subst 20595 20590 20550 20648 20650
+ 20571 1
+ 9376 20634
= 20652 20653
* 17 9146
+ 20655 5
+ 20656 1
+ 20655 8
= 20657 20658
all 20659
spec 23 9473 2750
spec 20660 20560 20661
spec 20654 5 20662
subst 20589 20591 20551 20651 20663
refl 20584
law 20665
subst 20588 20583 20551 20664 20666
+ 20572 1
+ 20565 20652
= 20668 20669
* 17 884
+ 20671 5
+ 20672 1
+ 20671 8
= 20673 20674
all 20675
spec 23 20544 2750
spec 20676 20561 20677
spec 20670 5 20678
subst 20582 20584 20552 20667 20679
refl 20577
law 20681
subst 20581 20576 20552 20680 20682
+ 20573 1
+ 2593 20668
= 20684 20685
+ 20611 1
+ 2091 8
= 20687 20688
all 20689
spec 23 64 2750
spec 20690 20562 20691
spec 20686 5 20692
subst 20575 20577 20553 20683 20693
= 20557 42
= 20556 1
+ 9473 17
+ 64 20697
* 20698 6007
+ 9376 127
+ 2593 20700
* 20701 6009
= 20702 1
+ 64 20544
+ 20704 20561
+ 2593 20565
+ 20706 1
+ 2593 20587
= 20707 20708
spec 20690 20544 20691
spec 20709 20561 20710
* 64 6007
* 20697 6007
+ 20712 20713
* 2593 6009
* 20700 6009
+ 20715 20716
= 20717 1
+ 20704 20713
+ 20706 20716
= 20720 20707
= 20716 1
+ 9473 20547
+ 20723 20548
+ 9376 20568
+ 20725 1
+ 9376 20601
= 20726 20727
spec 20660 20547 20661
spec 20728 20548 20729
* 9473 6007
* 17 6007
+ 20731 20732
* 9376 6009
* 127 6009
+ 20734 20735
= 20736 1
+ 20723 20732
+ 20725 20735
= 20739 20726
= 20735 1
+ 6327 2091
+ 6305 8868
= 20743 20617
refl 20742
law 20745
subst 20744 6327 17 6333 20746
* 127 319
+ 6305 341
= 20748 20749
* 142 8
+ 1856 1858
= 20751 20752
all 20753
spec 74 17 2750
spec 20754 51 20755
spec 20750 127 20756
subst 20741 20742 20548 20747 20757
refl 20738
law 20759
subst 20740 20732 20548 20758 20760
+ 1 20735
= 20736 20762
= 20734 1
* 9473 51
* 9473 127
+ 20765 20766
* 9376 51
* 9376 142
+ 20768 20769
= 20770 1
+ 9473 20766
+ 9376 20769
= 20773 20594
= 20769 1
* 2091 127
* 1 20776
* 8868 142
* 5 20778
= 20779 59
spec 9541 127 9542
refl 20777
law 20782
subst 20780 20776 20546 20781 20783
* 9376 1
* 5 9539
= 20785 20786
spec 85 2091 9489
spec 20787 127 20788
subst 20775 20777 20547 20784 20789
refl 20772
law 20791
subst 20774 20766 20547 20790 20792
+ 1 20769
= 20770 20794
spec 53 9473 2750
refl 20767
law 20797
subst 20795 20765 9473 20796 20798
subst 20771 20772 20723 20793 20799
* 9376 319
+ 20768 20785
= 20801 20802
* 20655 8
* 20655 5
* 20655 1
+ 20805 20806
= 20804 20807
all 20808
spec 74 9473 2750
spec 20809 51 20810
spec 20803 127 20811
subst 20764 20767 20723 20800 20812
refl 20733
law 20814
subst 20763 20731 20723 20813 20815
subst 20737 20738 20724 20761 20816
* 20700 1
+ 20785 341
= 20818 20819
* 20656 1
+ 20806 59
= 20821 20822
all 20823
spec 80 9473 2750
spec 20824 17 20825
spec 20820 6007 20826
subst 20722 20733 20724 20817 20827
subst 20722 20724 20561 20730 20828
refl 20719
law 20830
subst 20721 20713 20561 20829 20831
+ 1 20716
= 20717 20833
= 20715 1
* 64 51
* 64 127
+ 20836 20837
* 2593 51
* 2593 142
+ 20839 20840
= 20841 1
+ 64 20837
+ 2593 20840
= 20844 20580
* 2593 1
* 5 70
= 20846 20847
spec 85 5 9489
spec 20848 127 20849
refl 20843
law 20851
subst 20845 20837 20544 20850 20852
+ 1 20840
= 20841 20854
spec 53 64 2750
refl 20838
law 20857
subst 20855 20836 64 20856 20858
subst 20842 20843 20704 20853 20859
* 2593 319
+ 20839 20846
= 20861 20862
* 2091 8
* 2091 5
+ 20865 9511
= 20864 20866
all 20867
spec 74 64 2750
spec 20868 51 20869
spec 20863 127 20870
subst 20835 20838 20704 20860 20871
refl 20714
law 20873
subst 20834 20712 20704 20872 20874
subst 20718 20719 20705 20832 20875
* 20701 1
+ 20846 20818
= 20877 20878
* 20611 1
+ 9511 59
= 20880 20881
all 20882
spec 80 64 2750
spec 20883 20697 20884
spec 20879 6007 20885
subst 20703 20714 20705 20876 20886
subst 20703 20705 20563 20711 20887
* 20698 386
* 20701 648
= 20890 20877
refl 20889
law 20892
subst 20891 386 6007 6066 20893
* 1 648
= 20556 20895
= 20555 1
+ 64 9473
+ 20898 17
+ 2593 9376
+ 20900 1
+ 2593 20594
= 20901 20902
spec 20690 9473 20691
spec 20903 17 20904
= 20555 6815
= 20554 1
* 1 20604
* 5 25
+ 2593 59
= 20909 20910
spec 73 5 7138
spec 20911 2091 20912
= 20554 59
= 1952 1
= 1952 42
refl 532
law 20917
subst 20916 436 2091 6773 20918
subst 20915 20611 20604 20620 20919
refl 535
law 20921
subst 20914 532 20604 20920 20922
subst 20907 20908 20898 20913 20923
refl 536
law 20925
subst 20906 535 20898 20924 20926
subst 20897 20899 20698 20905 20927
refl 537
law 20929
subst 20896 536 20698 20928 20930
subst 20696 20889 20699 20894 20931
subst 20696 20699 20563 20888 20932
refl 538
law 20934
subst 20695 537 20563 20933 20935
subst 20559 20564 20553 20694 20936
subst 20558 538 20553 20937 20935
+ 20547 20604
+ 9473 20939
+ 20544 20940
+ 64 20941
+ 17 20942
+ 17 8868
+ 20568 20944
+ 9376 20945
+ 20565 20946
+ 2593 20947
+ 127 20948
= 20949 1
+ 17 20941
+ 64 20951
+ 127 20947
+ 2593 20953
= 20954 20580
= 20953 1
+ 17 20940
+ 20544 20957
+ 127 20946
+ 20565 20959
= 20960 20587
= 20959 1
+ 17 20939
+ 9473 20963
+ 127 20945
+ 9376 20965
= 20966 20594
= 20965 1
+ 20547 20605
+ 127 20944
+ 20568 20970
= 20971 20601
refl 20969
law 20973
subst 20972 20605 20549 20610 20974
+ 127 20601
+ 20568 128
= 20976 20977
spec 15358 20547 15359
spec 20978 20604 20979
subst 20968 20969 20550 20975 20980
refl 20964
law 20982
subst 20967 20963 20550 20981 20983
+ 127 20594
+ 9376 128
= 20985 20986
spec 15358 9473 15359
spec 20987 20939 20988
subst 20962 20964 20551 20984 20989
refl 20958
law 20991
subst 20961 20957 20551 20990 20992
+ 127 20587
+ 20565 128
= 20994 20995
spec 15358 20544 15359
spec 20996 20940 20997
subst 20956 20958 20552 20993 20998
refl 20952
law 21000
subst 20955 20951 20552 20999 21001
+ 127 20580
+ 2593 128
= 21003 21004
spec 15358 64 15359
spec 21005 20941 21006
subst 20950 20952 20553 21002 21007
= 20542 128
= 20541 1
+ 1 1110
+ 51 21011
* 21012 20604
+ 5 969
+ 51 21014
* 21015 20944
= 21016 1
+ 20544 20723
+ 64 21018
+ 20604 21019
+ 20565 20725
+ 2593 21021
+ 20944 21022
= 21023 1
+ 20547 2091
+ 9473 21025
+ 20544 21026
+ 64 21027
+ 5 21028
+ 20568 8868
+ 9376 21030
+ 20565 21031
+ 2593 21032
+ 17 21033
= 21034 1
+ 5 21027
+ 64 21036
+ 17 21032
+ 2593 21038
= 21039 20580
= 21038 1
+ 5 21026
+ 20544 21042
+ 17 21031
+ 20565 21044
= 21045 20587
= 21044 1
+ 5 21025
+ 9473 21048
+ 17 21030
+ 9376 21050
= 21051 20594
+ 17 20601
+ 20568 25
= 21053 21054
spec 20189 20547 20190
spec 21055 2091 21056
refl 21049
law 21058
subst 21052 21048 20939 21057 21059
+ 17 20594
+ 9376 25
= 21061 21062
spec 20189 9473 20190
spec 21063 21025 21064
subst 21047 21049 20940 21060 21065
refl 21043
law 21067
subst 21046 21042 20940 21066 21068
+ 17 20587
+ 20565 25
= 21070 21071
spec 20189 20544 20190
spec 21072 21026 21073
subst 21041 21043 20941 21069 21074
refl 21037
law 21076
subst 21040 21036 20941 21075 21077
+ 17 20580
+ 2593 25
= 21079 21080
spec 20189 64 20190
spec 21081 21027 21082
subst 21035 21037 20942 21078 21083
+ 2091 21019
+ 5 21085
+ 8868 21022
+ 17 21087
= 21088 25
= 21087 1
+ 2091 21018
+ 64 21091
+ 8868 21021
+ 2593 21093
= 21094 20580
= 21093 1
+ 2091 20723
+ 20544 21097
+ 8868 20725
+ 20565 21099
= 21100 20587
= 21099 1
+ 2091 20547
+ 9473 21103
+ 8868 20568
+ 9376 21105
= 21106 20594
spec 20618 20547 20619
refl 21104
law 21109
subst 21107 21103 21025 21108 21110
+ 8868 20594
+ 9376 20616
= 21112 21113
+ 9146 8
+ 9146 1
+ 5 21116
= 21115 21117
all 21118
spec 34 2091 2750
spec 21119 9473 21120
spec 21114 20547 21121
subst 21102 21104 21026 21111 21122
refl 21098
law 21124
subst 21101 21097 21026 21123 21125
+ 8868 20587
+ 20565 20616
= 21127 21128
spec 21119 20544 21120
spec 21129 20723 21130
subst 21096 21098 21027 21126 21131
refl 21092
law 21133
subst 21095 21091 21027 21132 21134
+ 8868 20580
+ 2593 20616
= 21136 21137
spec 21119 64 21120
spec 21138 21018 21139
subst 21090 21092 21028 21135 21140
refl 21086
law 21142
subst 21089 21085 21028 21141 21143
+ 20944 1
+ 17 20616
= 21145 21146
spec 19869 2091 19870
spec 21147 21019 21148
subst 21024 21086 21029 21144 21149
subst 21024 21029 20942 21084 21150
* 51 20604
* 21011 20604
+ 21152 21153
* 51 20944
* 21014 20944
+ 21155 21156
= 21157 1
+ 20604 21153
+ 20944 21156
= 21160 21145
= 21156 1
+ 20544 20547
+ 20898 21163
+ 20565 20568
+ 20900 21165
= 21166 1
+ 9473 21163
+ 64 21168
+ 9376 21165
+ 2593 21170
= 21171 20580
+ 9376 20587
+ 20565 20594
= 21173 21174
+ 20655 1
+ 5 21176
= 20658 21177
all 21178
spec 34 9473 2750
spec 21179 20544 21180
spec 21175 20547 21181
refl 21169
law 21183
subst 21172 21168 21018 21182 21184
spec 20903 21163 20904
subst 21167 21169 21019 21185 21186
* 1110 20604
+ 20908 21188
* 5 20944
* 969 20944
+ 21190 21191
= 21192 1
+ 20898 21188
+ 20900 21191
= 21195 20901
= 21191 1
* 1110 5
* 1110 2091
+ 21198 21199
* 969 17
* 969 8868
+ 21201 21202
= 21203 1
+ 20544 21199
+ 20565 21202
= 21206 20587
= 21202 1
* 127 2091
* 1 21209
* 142 8868
* 5 21211
= 21212 59
= 21211 1
* 436 127
* 1951 142
= 21216 5867
refl 21215
law 21218
subst 21217 436 2091 6773 21219
= 1 21216
* 142 341
= 9460 21222
spec 9406 17 9407
spec 21223 127 21224
subst 21221 21215 21209 21225 21219
subst 21214 21215 20776 21220 21226
subst 21214 20776 20546 20781 21227
refl 21210
law 21229
subst 21213 21209 20546 21228 21230
spec 9488 2091 9490
subst 21208 21210 20547 21231 21232
refl 21205
law 21234
subst 21207 21199 20547 21233 21235
+ 1 21202
= 21203 21237
= 21201 1
* 1 163
* 5 161
= 21241 59
refl 21240
law 21243
subst 21242 163 2207 5870 21244
spec 9488 5 9490
subst 21239 21240 20544 21245 21246
refl 21200
law 21248
subst 21238 21198 20544 21247 21249
subst 21204 21205 21163 21236 21250
* 969 25
+ 21201 9486
= 21252 21253
* 2081 8
* 2081 5
* 2081 1
+ 21256 21257
= 21255 21258
all 21259
spec 74 1110 2750
spec 21260 5 21261
spec 21254 2091 21262
subst 21197 21200 21163 21251 21263
refl 21194
law 21265
subst 21196 21188 21163 21264 21266
+ 1 21191
= 21192 21268
refl 21189
law 21270
subst 21269 20908 20898 20913 21271
subst 21193 21194 21164 21267 21272
* 21014 1
+ 59 9486
= 21274 21275
spec 79 1110 20032
spec 21276 20604 21277
subst 21162 21189 21164 21273 21278
subst 21162 21164 21019 21187 21279
refl 21159
law 21281
subst 21161 21153 21019 21280 21282
+ 1 21156
= 21157 21284
= 21155 1
* 51 2091
+ 248 21287
* 51 8868
+ 5634 21289
= 21290 1
+ 5 21287
+ 17 21289
= 21293 25
spec 56 2091 2750
refl 21292
law 21296
subst 21294 21287 2091 21295 21297
+ 1 21289
= 21290 21299
refl 21288
law 21301
subst 21300 248 5 6023 21302
subst 21291 21292 20604 21298 21303
* 51 25
+ 5634 55
= 21305 21306
* 51 8
+ 248 55
= 21308 21309
all 21310
spec 74 51 2750
spec 21311 5 21312
spec 21307 2091 21313
subst 21286 21288 20604 21304 21314
refl 21154
law 21316
subst 21285 21152 20604 21315 21317
subst 21158 21159 21020 21283 21318
* 21015 1
+ 55 21274
= 21320 21321
spec 6035 21011 6036
spec 21322 20604 21323
subst 21017 21154 21020 21319 21324
subst 21017 21020 20942 21151 21325
* 21012 532
* 21015 1952
= 21328 21320
refl 21327
law 21330
subst 21329 532 20604 20920 21331
* 1 1952
= 20541 21333
= 753 1
+ 21011 51
+ 21014 51
= 21337 1
+ 51 1110
+ 1 21339
+ 5 319
+ 51 8
= 21341 21342
spec 34 1 2750
spec 33 51 21344
spec 21343 1110 21345
+ 1110 51
+ 1 21347
+ 969 51
+ 5 21349
= 21350 8
+ 1 969
= 5125 21352
spec 15 1110 2750
spec 21353 51 21354
refl 21348
law 21356
subst 21351 21347 21339 21355 21357
+ 21014 1
+ 5 5125
= 21359 21360
spec 22 1110 19911
spec 21361 51 21362
subst 21338 21348 21340 21358 21363
subst 21338 21340 21012 21346 21364
s 21011
= 1 21337
+ 21011 0
s 21368
+ 21014 0
s 21370
= 21371 208
add0 21011
law 21373
refl 21369
law 21375
subst 21372 21368 21011 21374 21376
addS 21011 0
law 21378
subst 21338 21369 21366 21377 21379
refl 21336
law 21381
subst 21367 21336 21366 21380 21382
= 753 208
= 655 1
* 6007 1
* 6009 5
= 21387 1
+ 55 341
+ 248 1856
= 21390 1
+ 1 341
+ 5 1856
= 21393 8
refl 21392
law 21395
subst 21394 341 1110 9495 21396
+ 1 1856
= 21390 21398
refl 21389
law 21400
subst 21399 55 1 5685 21401
subst 21391 21392 21011 21397 21402
spec 6030 1 6037
subst 21388 21389 21011 21403 21404
= 655 64
refl 391
law 21407
subst 21406 386 6007 6066 21408
subst 21385 21386 21011 21405 21409
refl 531
law 21411
subst 21384 391 21011 21410 21412
subst 21335 21366 21336 21383 21413
subst 21335 21336 21012 21365 21414
refl 533
law 21416
subst 21334 531 21012 21415 21417
subst 21010 21327 21013 21332 21418
subst 21010 21013 20942 21326 21419
refl 534
law 21421
subst 21009 533 20942 21420 21422
subst 20543 20943 20553 21008 21423
subst 20543 20553 538 20938 21424
gen 21425
gen 21426
gen 21427
gen 21428
mp 543 20540 21429
intro 21430
imp 510 19373
all 21432
imp 21433 89
all 21434
imp 21435 89
imp 219 21436
all 21437
spec 21437 1 2750
mp 107 21439 5623
intro 21440
imp 390 19373
all 21442
imp 21443 89
all 21444
imp 21445 89
imp 466 21446
imp 21437 21447
all 21448
imp 13456 521
all 21450
imp 21451 89
all 21452
imp 21453 89
imp 112 21454
ind 21437
s 10555
* 21457 1
* 268 0
s 21459
= 21458 21460
imp 21461 89
all 21462
imp 21463 89
imp 13456 21464
all 21465
spec 21452 0 2750
dne 13469
intro 21468
gen 21469
mp 21466 21467 21470
intro 21471
intro 21472
mp 21455 21456 21473
spec 18614 5 18615
mp 117 21475 18617
mp 466 21476 2750
mp 219 2750 21477
* 18117 17
s 21479
= 19383 21480
imp 21481 89
all 21482
imp 21483 89
imp 9676 21484
all 21485
imp 21486 89
all 21487
imp 21488 89
* 471 5
= 21490 19545
imp 21491 89
all 21492
imp 21493 89
imp 21494 89
all 21495
* 601 5
= 21497 19556
imp 21498 89
all 21499
imp 21500 89
imp 21501 89
all 21502
imp 21503 89
imp 1920 21504
imp 6372 21505
imp 18115 21506
imp 1293 21507
imp 2812 2847
imp 332 21509
all 21510
* 772 5
s 19581
= 21512 21513
imp 21514 89
all 21515
imp 21516 89
imp 21517 89
all 21518
imp 21519 89
imp 466 21520
imp 9663 21521
imp 21511 21522
imp 3543 21523
all 21524
imp 451 7597
imp 332 21526
all 21527
* 805 5
* 17437 1
s 21530
= 21529 21531
imp 21532 89
all 21533
imp 21534 89
imp 21535 89
all 21536
imp 21537 89
imp 466 21538
imp 462 21539
imp 21528 21540
imp 3604 21541
all 21542
all 21543
spec 487 127 2750
spec 21544 17 21545
spec 21525 17 21546
spec 21508 5 21547
mp 447 21548 2750
mp 458 21549 2750
mp 6368 21550 6410
mp 827 21551 2750
* 19686 17
s 21553
= 19714 21554
imp 21555 89
all 21556
imp 21557 89
imp 12664 21558
all 21559
imp 21560 89
all 21561
imp 21562 89
= 7 876
imp 21564 89
all 21565
imp 21566 89
* 18365 1
* 18396 17
s 21569
= 21568 21570
imp 21571 89
all 21572
imp 21573 89
imp 21567 21574
all 21575
imp 21576 89
all 21577
imp 21578 89
* 142 21554
+ 21580 17
* 19686 21581
s 21582
= 19714 21583
imp 21584 89
all 21585
imp 21586 89
imp 12664 21587
all 21588
* 17 19545
+ 21590 1
spec 21577 21591 2750
* 805 1
= 21593 5
imp 21594 89
all 21595
imp 21596 89
s 19790
* 19432 21598
* 127 21598
+ 21600 5
* 18117 21601
s 21602
= 1 21583
* 19686 1
s 21605
* 142 21606
+ 21607 1
* 19686 21608
s 21609
* 19688 21606
= 21610 21611
* 18396 1
s 21613
* 5 21614
+ 21615 1
* 18396 21616
s 21617
* 18396 5
s 21619
* 21620 21614
= 21618 21621
all 21622
spec 498 18117 2750
spec 21623 127 21624
spec 21612 5 21625
refl 21603
law 21627
subst 21604 21603 21599 21626 21628
imp 1437 89
* 19688 21554
= 19714 21631
imp 21632 89
all 21633
imp 21634 89
* 18396 282
s 21636
= 21593 21637
imp 21638 89
all 21639
imp 21640 89
* 21637 5
= 21593 21642
imp 21643 89
all 21644
imp 21645 89
imp 21641 21646
= 19638 17
imp 21648 89
all 21649
imp 21650 89
= 19638 69
imp 21652 89
all 21653
imp 21654 89
imp 21651 21655
all 21656
* 208 599
s 21658
spec 352 21659 2750
spec 21657 19432 21660
spec 21647 21598 21661
= 21568 21637
imp 21663 89
all 21664
imp 21665 89
imp 10102 21666
spec 21667 1 2750
spec 224 142 13124
spec 354 142 9677
mp 12664 21670 2750
mp 1363 21669 21671
mp 21630 21672 2750
mp 1960 21668 21673
mp 19718 21662 21674
mp 21635 2750 21675
intro 21676
* 18396 127
s 21678
* 21637 21679
= 21568 21680
imp 21681 89
all 21682
imp 21683 89
subst 1573 1 142 2750 4545
* 876 777
s 21686
* 21687 1
= 21688 5
imp 21689 89
all 21690
imp 21691 89
* 21598 19432
= 1 21631
* 19688 1
* 1 19688
= 21695 21696
spec 66 19432 2750
spec 21697 21598 21698
refl 21599
law 21700
subst 21694 21599 21693 21699 21701
* 17407 1
= 21703 21554
imp 21704 89
all 21705
imp 21706 89
= 21688 21679
imp 21708 89
all 21709
imp 21710 89
* 21679 5
= 21688 21712
imp 21713 89
all 21714
imp 21715 89
imp 21711 21716
* 2171 810
s 21718
* 21719 1
= 21720 17
imp 21721 89
all 21722
imp 21723 89
= 21720 69
imp 21725 89
all 21726
imp 21727 89
imp 21724 21728
all 21729
spec 352 17378 2750
spec 21730 21598 21731
spec 21717 19432 21732
* 17378 17
= 21734 21598
spec 21705 17 2750
mp 21735 21736 2750
intro 21737
mp 21707 21733 21738
subst 21692 21693 21599 21702 21739
subst 21684 142 1 21685 21740
mp 21635 2750 21741
intro 21742
mp 21630 21677 21743
intro 21744
dne 21745
subst 21597 21599 21603 21629 21746
intro 21747
gen 21748
mp 21589 21592 21749
intro 21750
mp 21579 2750 21751
intro 21752
gen 21753
mp 21493 2750 21754
intro 21755
dne 21756
mp 21563 2750 21757
intro 21758
gen 21759
mp 21496 21552 21760
intro 21761
dne 21762
mp 21489 2750 21763
intro 21764
gen 21765
mp 21435 21478 21766
intro 21767
dne 21768
intro 21769
intro 21770
gen 21771
mp 21449 21474 21772
mp 21438 21441 21773
intro 21774
intro 21775
gen 21776
gen 21777
mp 530 21431 21778
intro 21779
* 17 5823
+ 21781 5
* 127 21782
s 21783
= 21784 1
* 17 17
* 5 21786
* 1 21787
+ 5647 2593
+ 21788 21789
+ 51 21790
s 436
* 21792 5823
= 1 21793
= 21793 1
+ 51 2593
+ 51 5647
* 21796 21797
+ 51 2091
* 21799 5857
= 21800 1
+ 21788 2593
+ 21797 21802
* 5 20546
+ 21804 2091
+ 5857 21805
= 21806 1
+ 5647 21802
+ 51 21808
+ 2207 21805
+ 51 21810
= 21811 319
+ 21804 1
+ 2207 21813
+ 2207 1
+ 21804 21815
= 21814 21816
+ 2086 8
+ 5 5861
= 21818 21819
all 21820
spec 34 5647 2750
spec 21821 21788 21822
spec 21817 2593 21823
refl 21809
law 21825
subst 21812 21808 21790 21824 21826
+ 5857 1
+ 51 21815
= 21828 21829
+ 6031 1
= 21831 21342
all 21832
spec 23 51 2750
spec 21833 5647 21834
spec 21830 21802 21835
subst 21807 21809 21791 21827 21836
* 51 21797
* 2593 21797
+ 21838 21839
* 51 5857
* 2091 5857
+ 21841 21842
= 21843 1
+ 21797 21839
+ 5857 21842
= 21846 21828
= 21842 1
+ 2593 21788
+ 2091 1
+ 1 2091
= 21850 21851
spec 15 2593 2750
spec 21852 21788 21853
* 2593 5647
+ 20839 21855
* 2091 51
* 2091 2207
+ 21857 21858
= 21859 1
+ 2593 21855
+ 2091 21858
= 21862 21850
= 21858 1
* 1 21786
* 5 21865
* 5 20545
* 17 21867
= 21868 1
* 64 21786
spec 20848 21786 20849
* 59 21786
* 69 20545
* 1 20545
= 21873 21874
refl 21872
law 21876
subst 21875 59 64 8811 21877
= 1 21873
spec 9391 1 9392
spec 84 21786 21880
subst 21879 21872 21866 21881 21877
subst 21869 21872 21870 21878 21882
subst 21869 21870 21788 21871 21883
* 17 5647
* 5 21885
* 127 2207
* 17 21887
= 21888 70
= 21887 1
* 5647 17
spec 9518 17 9519
* 70 17
* 163 127
= 21894 1110
refl 21893
law 21896
subst 21895 70 5647 5771 21897
= 1 21894
spec 9390 17 9529
subst 21899 21893 21885 21900 21897
subst 21890 21893 21891 21898 21901
subst 21890 21891 21865 21892 21902
refl 21886
law 21904
subst 21889 21885 21865 21903 21905
spec 11442 5647 11443
subst 21864 21886 21866 21906 21907
subst 21864 21866 21788 21884 21908
refl 21861
law 21910
subst 21863 21855 21788 21909 21911
+ 1 21858
= 21859 21913
spec 53 2593 2750
refl 21856
law 21916
subst 21914 20839 2593 21915 21917
subst 21860 21861 21849 21912 21918
* 2091 319
+ 21857 9511
= 21920 21921
* 8868 8
+ 9378 9539
= 21923 21924
all 21925
spec 74 2593 2750
spec 21926 51 21927
spec 21922 5647 21928
subst 21848 21856 21849 21919 21929
subst 21848 21849 21802 21854 21930
refl 21845
law 21932
subst 21847 21839 21802 21931 21933
+ 1 21842
= 21843 21935
= 21841 1
* 51 5647
+ 8330 21938
* 51 2207
+ 8330 21940
= 21941 1
+ 51 21938
+ 51 21940
= 21944 319
spec 56 5647 2750
refl 21943
law 21947
subst 21945 21938 5647 21946 21948
+ 1 21940
= 21941 21950
refl 21939
law 21952
subst 21951 8330 51 8331 21953
subst 21942 21943 21797 21949 21954
* 51 319
+ 8330 55
= 21956 21957
spec 21311 51 21312
spec 21958 5647 21959
subst 21937 21939 21797 21955 21960
refl 21840
law 21962
subst 21936 21838 21797 21961 21963
subst 21844 21845 21803 21934 21964
* 21799 1
+ 55 9511
= 21966 21967
spec 6035 2593 6036
spec 21968 21797 21969
subst 21801 21840 21803 21965 21970
subst 21801 21803 21791 21837 21971
* 21796 489
* 21799 5823
= 21974 21966
= 5823 1
+ 5647 51
+ 1 2207
= 21815 21978
spec 15 5647 2750
spec 21979 51 21980
s 5647
= 1 5860
= 5860 1
+ 5647 0
s 21985
= 5881 208
add0 5647
law 21988
refl 21986
law 21990
subst 21987 21985 5647 21989 21991
addS 5647 0
law 21993
subst 21984 21986 21982 21992 21994
refl 21977
law 21996
subst 21983 21977 21982 21995 21997
= 5823 208
refl 489
law 22000
subst 21999 70 5647 5771 22001
subst 21976 21982 21977 21998 22002
subst 21976 21977 21797 21981 22003
refl 21973
law 22005
subst 21975 489 21797 22004 22006
* 1 5823
= 21793 22008
= 21792 1
+ 2593 51
spec 21852 51 21853
s 2593
+ 2091 51
= 1 22014
= 22014 1
+ 2593 0
s 22017
+ 2091 0
s 22019
= 22020 208
add0 2593
law 22022
refl 22018
law 22024
subst 22021 22017 2593 22023 22025
addS 2593 0
law 22027
subst 22016 22018 22013 22026 22028
refl 22011
law 22030
subst 22015 22011 22013 22029 22031
= 21792 208
refl 494
law 22034
subst 22033 69 2593 8896 22035
subst 22010 22013 22011 22032 22036
subst 22010 22011 21796 22012 22037
refl 495
law 22039
subst 22009 494 21796 22038 22040
subst 21795 21973 21798 22007 22041
subst 21795 21798 21791 21972 22042
subst 21794 495 21791 22043 22040
+ 21790 51
+ 2207 2091
+ 21804 22046
+ 22047 51
= 22048 1
+ 51 21789
+ 21788 22050
+ 21804 319
+ 51 21813
= 22052 22053
* 17 20567
+ 22055 8
+ 22055 1
+ 5 22057
= 22056 22058
all 22059
spec 34 21788 2750
spec 22060 51 22061
spec 22054 21789 22062
+ 21789 51
+ 21788 22064
+ 22046 51
+ 21804 22066
= 22067 21813
= 22066 1
+ 5647 21796
+ 2207 319
= 22071 21829
spec 21821 51 21822
spec 22072 2593 22073
+ 5647 22011
+ 2207 22014
= 22076 21815
refl 22075
law 22078
subst 22077 22011 21796 22012 22079
+ 22046 1
+ 2207 21850
= 22081 22082
+ 2086 5
+ 22084 1
= 22085 21818
all 22086
spec 23 5647 2750
spec 22087 2593 22088
spec 22083 51 22089
subst 22069 22075 22070 22080 22090
subst 22069 22070 22050 22074 22091
refl 22065
law 22093
subst 22068 22064 22050 22092 22094
+ 22047 1
+ 21804 22081
= 22096 22097
+ 22055 5
+ 22099 1
= 22100 22056
all 22101
spec 23 21788 2750
spec 22102 21789 22103
spec 22098 51 22104
subst 22049 22065 22051 22095 22105
subst 22049 22051 21791 22063 22106
s 21790
= 1 22048
+ 21790 0
s 22110
+ 22047 0
s 22112
= 22113 208
add0 21790
law 22115
refl 22111
law 22117
subst 22114 22110 21790 22116 22118
addS 21790 0
law 22120
subst 22049 22111 22108 22119 22121
refl 22045
law 22123
subst 22109 22045 22108 22122 22124
= 21784 208
= 21783 1
* 1 2593
+ 22128 5
+ 1 22129
* 17 22130
* 5 2091
+ 22132 17
+ 5 22133
* 127 22134
= 22135 1
* 17 22129
+ 70 22137
* 127 22133
+ 163 22139
= 22140 1
+ 5647 22137
+ 2207 22139
= 22143 21815
= 22139 1
* 17 22128
+ 22146 69
* 127 22132
+ 22148 436
= 22149 1
+ 21788 69
+ 21804 436
= 22152 21813
refl 22151
law 22154
subst 22153 69 2593 8896 22155
+ 1 436
= 22149 22157
= 22148 1
* 17 2593
* 1 22160
* 5 21209
= 22162 59
= 21209 1
* 2593 17
spec 11442 17 11443
* 69 17
= 21215 1110
refl 22167
law 22169
subst 22168 69 2593 8896 22170
= 1 21215
spec 11452 17 11453
subst 22172 22167 22160 22173 22170
subst 22164 22167 22165 22171 22174
subst 22164 22165 21787 22166 22175
refl 22161
law 22177
subst 22163 22160 21787 22176 22178
* 5647 2593
spec 9518 2593 9519
* 70 2593
* 163 2091
= 22183 9473
refl 22182
law 22185
subst 22184 70 5647 5771 22186
= 1 22183
spec 9390 2593 9529
subst 22188 22182 22146 22189 22186
subst 22159 22182 22180 22187 22190
subst 22159 22180 22161 22181 22191
subst 22159 22161 21788 22179 22192
refl 22147
law 22194
subst 22158 22146 21788 22193 22195
subst 22150 22151 21802 22156 22196
+ 22132 1
* 127 22198
+ 22148 341
= 22199 22200
spec 20754 22128 20755
spec 22201 5 22202
subst 22145 22147 21802 22197 22203
refl 22142
law 22205
subst 22144 22137 21802 22204 22206
+ 1 22139
= 22140 22208
refl 22138
law 22210
subst 22209 70 5647 5771 22211
subst 22141 22142 21808 22207 22212
spec 20754 1 20755
spec 19975 22129 22214
subst 22136 22138 21808 22213 22215
subst 22136 21808 21790 21824 22216
= 21783 341
= 21782 1
+ 22129 1
+ 22133 5
= 22221 1
+ 22128 13
+ 22132 8
+ 5 22198
= 22224 22225
* 17 8868
+ 22227 8
+ 22227 1
+ 5 22229
= 22228 22230
all 22231
spec 34 22128 2750
spec 22232 1 22233
spec 22226 5 22234
+ 22128 8
+ 22132 18
= 22237 22198
refl 22236
law 22239
subst 22238 8 13 12146 22240
+ 22133 1
+ 22132 25
= 22242 22243
+ 22227 5
+ 22245 1
= 22246 22228
all 22247
spec 23 22128 2750
spec 22248 5 22249
spec 22244 1 22250
subst 22222 22236 22223 22241 22251
subst 22222 22223 22130 22235 22252
= 21782 13
= 21781 1
* 5 21797
* 17 5857
= 22257 1
+ 5 22128
spec 7474 22128 7475
* 5 5647
+ 2232 22261
* 17 2207
+ 6327 22263
= 22264 1
+ 5 22261
+ 17 22263
= 22267 25
= 22263 1
* 64 17
spec 20848 17 20849
* 59 17
* 69 127
= 22273 1110
refl 22272
law 22275
subst 22274 59 64 8811 22276
= 1 22273
spec 84 17 21880
subst 22278 22272 22261 22279 22276
subst 22269 22272 22270 22277 22280
subst 22269 22270 22128 22271 22281
refl 22266
law 22283
subst 22268 22261 22128 22282 22284
+ 1 22263
= 22264 22286
refl 22262
law 22288
subst 22287 2232 5 15136 22289
subst 22265 22266 22259 22285 22290
spec 19991 5647 19992
subst 22258 22262 22259 22291 22292
subst 22258 22259 22129 22260 22293
= 21781 70
refl 490
law 22296
subst 22295 489 21797 22004 22297
subst 22255 22256 22129 22294 22298
refl 491
law 22300
subst 22254 490 22129 22299 22301
subst 22219 22220 22130 22253 22302
refl 492
law 22304
subst 22218 491 22130 22303 22305
subst 22127 22131 21790 22217 22306
refl 493
law 22308
subst 22126 492 21790 22307 22309
subst 21785 22108 22045 22125 22310
subst 21785 22045 21791 22107 22311
subst 21785 21791 495 22044 22312
gen 22313
gen 22314
gen 22315
mp 499 21780 22316
intro 22317
* 16758 5
* 17378 1
s 22320
= 22319 22321
imp 22322 89
all 22323
imp 22324 89
imp 22325 89
all 22326
imp 22327 89
= 58 282
imp 22329 89
all 22330
spec 18114 208 2750
spec 323 1 2750
mp 323 22332 22333
= 128 142
imp 22335 89
all 22336
imp 22337 89
spec 9684 127 9685
+ 208 5
= 22340 17
spec 508 5 2750
+ 6 17
= 22343 1
+ 51 13
+ 183 5
= 1 22346
= 22346 1
+ 6778 5
= 22349 1
+ 51 18
= 22351 319
refl 21342
law 22353
subst 22352 8 13 12146 22354
+ 6778 1
+ 51 25
= 22356 22357
spec 21833 5 21834
spec 22358 1 22359
subst 22350 21342 22345 22355 22360
= 22346 13
refl 7
law 22363
subst 22362 6 6031 7491 22364
subst 22348 21831 22345 22361 22365
subst 22347 7 22345 22366 22364
+ 319 5
spec 21833 1 21834
spec 21832 5 22369
= 22343 42
refl 22340
law 22372
subst 22371 208 319 5692 22373
subst 22344 22368 22345 22370 22374
subst 22344 22345 7 22367 22375
subst 22344 7 17 2750 22376
mp 22341 22342 22377
intro 22378
mp 510 22339 22379
mp 22338 22380 2750
mp 1920 22334 22381
* 18251 5
s 21703
= 22383 22384
imp 22385 89
all 22386
imp 22387 89
imp 22388 89
all 22389
imp 22390 89
* 16758 1
* 16757 16757
* 16757 22393
s 22394
= 22392 22395
imp 22396 89
all 22397
= 319 16757
imp 22399 89
all 22400
imp 22401 89
spec 434 467 2750
= 319 655
imp 22404 89
all 22405
imp 22406 89
imp 332 22407
imp 10502 22408
spec 339 183 2750
spec 22409 282 22410
mp 4966 22411 19524
mp 3543 22412 2750
mp 22402 22403 22413
* 650 777
s 22415
* 22416 5
s 21688
= 22417 22418
imp 22419 89
all 22420
imp 22421 89
imp 22422 89
all 22423
imp 22424 89
* 648 18250
* 5783 22426
+ 22427 5
* 18251 22428
= 22429 22384
imp 22430 89
all 22431
imp 22432 89
* 386 16757
* 2251 22434
+ 22435 1
spec 22423 22436 2750
* 16758 22436
* 17378 22435
s 22439
= 22438 22440
spec 22431 22435 2750
= 22429 1
* 16758 22435
+ 22444 22392
* 18251 22427
+ 22446 22383
= 22447 1
+ 22444 22395
* 18250 18250
* 18250 22450
s 22451
+ 22446 22452
= 22453 1
* 600 22435
s 22455
+ 22444 22456
* 17316 22427
s 22458
+ 22446 22459
= 22460 1
+ 16758 600
* 22462 22435
s 22463
+ 18251 17316
* 22465 22427
s 22466
* 1 22427
s 22468
= 22467 22469
= 1 17407
= 17407 1
+ 386 183
* 22473 599
s 22474
+ 648 386
* 22476 606
s 22477
= 22478 1
+ 16757 600
s 22480
= 1 22465
+ 18251 1
+ 18250 1
s 22484
= 22483 22485
spec 11 16757 2750
spec 22486 600 22487
refl 22462
law 22489
subst 22482 22462 22481 22488 22490
= 22478 208
* 22476 1
+ 658 391
= 22493 22494
+ 650 5
* 22496 1
+ 18834 59
= 22497 22498
all 22499
spec 80 386 2750
spec 22500 183 22501
spec 22495 599 22502
refl 22475
law 22504
subst 22492 22474 22480 22503 22505
subst 22479 22481 22462 22491 22506
s 11318
= 17407 22508
+ 386 17
s 22510
= 1 22476
addS 386 17
law 22513
refl 22473
law 22515
subst 22512 22473 22511 22514 22516
= 650 208
+ 648 127
= 1 22519
refl 22510
law 22521
subst 22520 22510 142 2750 22522
refl 648
law 22524
subst 22518 142 22510 22523 22525
subst 20119 22511 22473 22517 22526
refl 17378
law 22528
subst 22509 648 22473 22527 22529
subst 22472 22475 22462 22507 22530
subst 22471 17378 22462 22531 22529
refl 22464
law 22533
subst 22470 22462 17378 22532 22534
+ 22444 22455
s 22536
+ 22446 22458
s 22538
= 22539 208
= 1 22466
* 22465 1
* 18251 1
* 17316 1
+ 22543 22544
= 22542 22545
+ 22416 5
* 22547 1
* 22416 1
+ 22549 59
= 22548 22550
all 22551
spec 80 16758 2750
spec 22552 600 22553
spec 22546 22435 22554
refl 22463
law 22556
subst 22541 22463 22536 22555 22557
refl 22537
law 22559
subst 22540 22536 22463 22558 22560
addS 22444 22455
law 22562
subst 22461 22537 22464 22561 22563
subst 22461 22464 22440 22535 22564
+ 22446 208
= 22453 22566
= 1 22458
= 22458 1
* 183 2251
* 599 22434
* 22570 22571
* 606 22426
* 1 22573
= 22574 22451
* 386 5783
= 1 22576
= 22576 1
* 386 10567
* 386 17
* 648 22580
= 22581 658
refl 22579
law 22583
subst 22582 10567 599 2750 22584
+ 22132 2207
+ 2593 22586
+ 5 22587
= 1 22581
= 22581 1
+ 5 2593
* 6007 22591
* 6009 20548
= 22593 1
+ 22591 22586
+ 20548 1
+ 17 21850
= 22596 22597
spec 19869 2593 19870
spec 22598 22586 22599
* 51 22591
* 127 22591
+ 22601 22602
* 51 20548
* 142 20548
+ 22604 22605
= 22606 1
+ 22591 22602
+ 20548 22605
= 22609 22596
= 22605 1
+ 2207 22132
spec 5863 22132 5864
* 127 2593
+ 163 22614
* 142 2091
+ 161 22616
= 22617 1
+ 2207 22614
+ 2086 22616
= 22620 5861
= 22616 1
* 5 436
* 17 1951
= 22624 70
refl 22623
law 22626
subst 22625 436 2091 6773 22627
* 2207 17
spec 9387 17 9393
* 163 17
* 161 127
= 22632 1110
refl 22631
law 22634
subst 22633 163 2207 5870 22635
= 1 22632
spec 9402 17 9408
subst 22637 22631 22614 22638 22635
subst 22622 22631 22629 22636 22639
subst 22622 22629 22623 22630 22640
subst 22622 22623 22132 22628 22641
refl 22619
law 22643
subst 22621 22614 22132 22642 22644
+ 1 22616
= 22617 22646
refl 22615
law 22648
subst 22647 163 2207 5870 22649
subst 22618 22619 22612 22645 22650
* 142 25
+ 161 1858
= 22652 22653
spec 6806 5 6807
spec 22654 2593 22655
subst 22611 22615 22612 22651 22656
subst 22611 22612 22586 22613 22657
refl 22608
law 22659
subst 22610 22602 22586 22658 22660
+ 1 22605
= 22606 22662
= 22604 1
* 51 2593
+ 248 22665
+ 5634 21287
= 22667 1
+ 5 22665
+ 17 21287
= 22670 25
spec 56 2593 2750
refl 22669
law 22673
subst 22671 22665 2593 22672 22674
+ 1 21287
= 22667 22676
refl 22666
law 22678
subst 22677 248 5 6023 22679
subst 22668 22669 22591 22675 22680
spec 21307 2593 21313
subst 22664 22666 22591 22681 22682
refl 22603
law 22684
subst 22663 22601 22591 22683 22685
subst 22607 22608 22595 22661 22686
spec 6030 22591 6037
subst 22594 22603 22595 22687 22688
subst 22594 22595 22588 22600 22689
* 6007 10567
* 6009 22580
= 22692 6028
= 22580 1
* 6778 5
* 6007 17
= 22696 1
+ 248 69
+ 5634 436
= 22699 1
+ 5 69
+ 17 436
= 22702 25
refl 22701
law 22704
subst 22703 69 2593 8896 22705
= 22699 22157
refl 22698
law 22708
subst 22707 248 5 6023 22709
subst 22700 22701 22591 22706 22710
= 21386 21389
spec 6035 17 6036
spec 22712 5 22713
subst 22697 22698 22591 22711 22714
= 22580 5647
refl 10567
law 22717
subst 22716 183 6778 6835 22718
subst 22694 22695 22591 22715 22719
refl 22691
law 22721
subst 22693 10567 22591 22720 22722
* 1 22580
= 22581 22724
subst 22725 386 6007 6066 22584
subst 22590 22691 22592 22723 22726
subst 22590 22592 22588 22690 22727
subst 22589 22579 22588 22728 22584
* 6778 6004
+ 17 2086
* 6007 22731
= 22732 1
+ 2593 22132
+ 6004 22734
+ 2091 22227
+ 22731 22736
= 22737 1
+ 2207 22734
+ 5 22739
+ 2086 22736
+ 17 22741
= 22742 25
= 22741 1
+ 2593 22612
+ 2086 22227
+ 2091 22746
= 22747 21850
refl 22745
law 22749
subst 22748 22612 22586 22613 22750
+ 2086 21850
+ 2091 5861
= 22752 22753
+ 884 8
+ 884 1
+ 5 22756
= 22755 22757
all 22758
spec 34 2207 2750
spec 22759 2593 22760
spec 22754 22132 22761
subst 22744 22745 22587 22751 22762
refl 22740
law 22764
subst 22743 22739 22587 22763 22765
+ 22731 1
+ 17 5861
= 22767 22768
spec 19869 2207 19870
spec 22769 22734 22770
subst 22738 22740 22588 22766 22771
* 51 6004
* 17 6004
+ 22773 22774
* 51 22731
* 127 22731
+ 22776 22777
= 22778 1
+ 6004 22774
+ 22731 22777
= 22781 22767
= 22777 1
+ 69 22263
* 127 2086
+ 436 22785
= 22786 1
+ 2593 22263
+ 2091 22785
= 22789 21850
= 22785 1
* 2593 127
spec 11442 127 11443
* 436 142
= 22794 5867
refl 22273
law 22796
subst 22795 69 2593 8896 22797
= 1 22794
spec 11452 127 11453
subst 22799 22273 22263 22800 22797
subst 22791 22273 22792 22798 22801
subst 22791 22792 22132 22793 22802
refl 22788
law 22804
subst 22790 22263 22132 22803 22805
+ 1 22785
= 22786 22807
refl 22784
law 22809
subst 22808 69 2593 8896 22810
subst 22787 22788 22734 22806 22811
* 127 25
+ 436 341
= 22813 22814
spec 20754 5 20755
spec 22815 2207 22816
subst 22783 22784 22734 22812 22817
refl 22780
law 22819
subst 22782 22774 22734 22818 22820
+ 1 22777
= 22778 22822
= 22776 1
+ 248 21940
* 51 2086
+ 5634 22826
= 22827 1
+ 5 21940
+ 17 22826
= 22830 25
spec 56 2207 2750
refl 22829
law 22833
subst 22831 21940 2207 22832 22834
+ 1 22826
= 22827 22836
refl 22825
law 22838
subst 22837 248 5 6023 22839
subst 22828 22829 6004 22835 22840
spec 21307 2207 21313
subst 22824 22825 6004 22841 22842
refl 22775
law 22844
subst 22823 22773 6004 22843 22845
subst 22779 22780 22735 22821 22846
spec 22712 6004 22713
subst 22733 22775 22735 22847 22848
subst 22733 22735 22588 22772 22849
* 6778 2251
* 6007 5783
= 22852 21386
refl 22851
law 22854
subst 22853 2251 6004 6070 22855
* 1 5783
= 22576 22857
refl 22570
law 22859
subst 22858 183 6778 6835 22860
subst 22578 22851 22730 22856 22861
subst 22578 22730 22588 22850 22862
subst 22578 22588 22579 22729 22863
subst 22578 22579 16757 22585 22864
subst 22577 22570 16757 22865 22860
* 18250 1
= 22867 22451
= 1 22573
= 22573 1
* 599 386
* 22871 16757
* 606 648
* 22873 18250
* 1 18250
= 22874 22875
spec 11319 386 11320
refl 22872
law 22878
subst 22876 22871 16757 22877 22879
= 1 22874
* 22873 1
* 606 658
= 22882 22883
spec 11346 386 11347
spec 22884 16757 22885
subst 22881 22872 22571 22886 22879
subst 22870 22872 22393 22880 22887
refl 22571
law 22889
subst 22869 22571 22393 22888 22890
refl 22394
law 22892
subst 22868 22393 22571 22891 22893
subst 22575 16757 22570 22866 22894
* 5783 1
* 17316 22896
* 22576 8458
= 22897 22898
* 17362 59
* 655 9918
= 22900 22901
all 22902
* 15720 59
* 1083 70
= 22904 22905
all 22906
all 22907
spec 442 183 2750
spec 22908 599 22909
spec 22903 2251 22910
spec 22899 22434 22911
subst 22569 22572 22394 22895 22912
refl 22455
law 22914
subst 22568 22455 22394 22913 22915
refl 22449
law 22917
subst 22567 22394 22455 22916 22918
subst 22454 22457 22440 22565 22919
+ 22446 1
= 22447 22921
refl 22445
law 22923
subst 22922 22392 22395 2750 22924
subst 22448 22449 22440 22920 22925
+ 22427 1
* 18251 22927
+ 22446 22543
= 22928 22929
* 22416 8
+ 22417 22549
= 22931 22932
all 22933
spec 74 16758 2750
spec 22934 22435 22935
spec 22930 1 22936
subst 22443 22445 22440 22926 22937
mp 22441 22442 22938
intro 22939
mp 22433 22437 22940
intro 22941
mp 22425 2750 22942
intro 22943
gen 22944
mp 22398 22414 22945
intro 22946
dne 22947
mp 22391 2750 22948
intro 22949
gen 22950
mp 22331 22382 22951
intro 22952
dne 22953
mp 22328 2750 22954
intro 22955
gen 22956
mp 465 2750 22957
intro 22958
dne 22959
intro 22960
intro 22961
intro 22962
intro 22963
gen 22964
gen 22965
gen 22966
gen 22967
mp 488 22318 22968
intro 22969
* 1951 69
= 22971 1
* 127 83
* 127 69
* 142 22974
= 22975 1
* 127 20847
* 161 163
= 1 22978
spec 9402 70 9408
refl 438
law 22981
subst 22979 438 22977 22980 22982
= 22975 1858
= 22974 1
* 17 163
= 1 22986
= 22986 1
= 22986 70
refl 20847
law 22990
subst 22989 70 5647 5771 22991
subst 22988 22261 22128 22282 22992
subst 22987 20847 22128 22993 22991
* 17 64
= 22614 1
* 1 69
= 22623 59
refl 22997
law 22999
subst 22998 69 2593 8896 23000
* 5647 5
spec 9518 5 9519
* 70 5
= 22631 5647
refl 23004
law 23006
subst 23005 70 5647 5771 23007
= 1 22631
spec 9390 5 9529
subst 23009 23004 22995 23010 23007
subst 22996 23004 23002 23008 23011
subst 22996 23002 22997 23003 23012
subst 22996 22997 22128 23001 23013
= 22974 341
refl 83
law 23016
subst 23015 59 64 8811 23017
subst 22985 22995 22128 23014 23018
subst 22985 22128 20847 22994 23019
refl 22973
law 23021
subst 22984 83 20847 23020 23022
subst 22976 22977 438 22983 23023
spec 21223 59 21224
subst 22972 22973 438 23024 23025
gen 23026
gen 23027
gen 23028
gen 23029
mp 443 22970 23030
intro 23031
* 17 21786
s 23033
= 10570 23034
imp 23035 89
all 23036
imp 23037 89
s 59
* 6 23039
= 23040 429
spec 23036 23039 2750
s 64
* 208 23043
* 1 1
* 1 23045
s 23046
= 23044 23047
* 6 5
s 23049
* 4828 23050
= 23051 1
+ 23045 23046
+ 23045 23053
+ 23045 23054
+ 1 23055
+ 1 23056
+ 1 23057
+ 51 23058
+ 51 23059
* 208 208
* 208 23061
s 23062
* 6 6
* 6 23064
s 23065
= 1 23066
= 23066 1
+ 23059 51
+ 427 428
+ 427 23070
+ 427 23071
+ 5 23072
+ 5 23073
+ 5 23074
+ 51 23075
+ 23076 51
= 23077 1
+ 23058 51
+ 51 23079
+ 23075 51
+ 51 23081
= 23082 319
= 23081 1
+ 51 23057
+ 1 23085
spec 21343 23057 21345
+ 23057 51
+ 1 23088
+ 23074 51
+ 5 23090
= 23091 8
= 23090 1
+ 51 23056
+ 1 23094
spec 21343 23056 21345
+ 23056 51
+ 1 23097
+ 23073 51
+ 5 23099
= 23100 8
= 23099 1
+ 51 23055
+ 1 23103
spec 21343 23055 21345
+ 23055 51
+ 1 23106
+ 23072 51
+ 5 23108
= 23109 8
= 23108 1
+ 51 23054
+ 23045 23112
+ 427 319
+ 427 1
+ 51 23115
= 23114 23116
+ 21786 8
+ 21786 1
+ 5 23119
= 23118 23120
all 23121
spec 34 23045 2750
spec 23122 51 23123
spec 23117 23054 23124
+ 23054 51
+ 23045 23126
+ 23071 51
+ 427 23128
= 23129 23115
= 23128 1
+ 51 23053
+ 23045 23132
spec 23117 23053 23124
+ 23053 51
+ 23045 23135
+ 23070 51
+ 427 23137
= 23138 23115
= 23137 1
+ 51 23046
+ 23045 23141
spec 23117 23046 23124
+ 23046 51
+ 23045 23144
+ 428 51
+ 427 23146
= 23147 23115
+ 428 1
+ 1 428
= 23149 23150
spec 15 23046 2750
spec 23151 51 23152
refl 23145
law 23154
subst 23148 23144 23141 23153 23155
+ 23070 1
+ 427 23149
= 23157 23158
+ 21786 5
+ 23160 1
= 23161 23118
all 23162
spec 23 23045 2750
spec 23163 23046 23164
spec 23159 51 23165
subst 23140 23145 23142 23156 23166
subst 23140 23142 23132 23143 23167
refl 23136
law 23169
subst 23139 23135 23132 23168 23170
+ 23071 1
+ 427 23157
= 23172 23173
spec 23163 23053 23164
spec 23174 51 23175
subst 23131 23136 23133 23171 23176
subst 23131 23133 23112 23134 23177
refl 23127
law 23179
subst 23130 23126 23112 23178 23180
+ 23072 1
+ 427 23172
= 23182 23183
spec 23163 23054 23164
spec 23184 51 23185
subst 23111 23127 23113 23181 23186
subst 23111 23113 23103 23125 23187
refl 23107
law 23189
subst 23110 23106 23103 23188 23190
+ 23073 1
+ 5 23182
= 23192 23193
spec 22 23055 19911
spec 23194 51 23195
subst 23102 23107 23104 23191 23196
subst 23102 23104 23094 23105 23197
refl 23098
law 23199
subst 23101 23097 23094 23198 23200
+ 23074 1
+ 5 23192
= 23202 23203
spec 22 23056 19911
spec 23204 51 23205
subst 23093 23098 23095 23201 23206
subst 23093 23095 23085 23096 23207
refl 23089
law 23209
subst 23092 23088 23085 23208 23210
+ 23075 1
+ 5 23202
= 23212 23213
spec 22 23057 19911
spec 23214 51 23215
subst 23084 23089 23086 23211 23216
subst 23084 23086 23059 23087 23217
refl 23080
law 23219
subst 23083 23079 23059 23218 23220
+ 23076 1
+ 51 23212
= 23222 23223
spec 21833 23058 21834
spec 23224 51 23225
subst 23078 23080 23060 23221 23226
s 23059
= 1 23077
+ 23059 0
s 23230
+ 23076 0
s 23232
= 23233 208
add0 23059
law 23235
refl 23231
law 23237
subst 23234 23230 23059 23236 23238
addS 23059 0
law 23240
subst 23078 23231 23228 23239 23241
refl 23069
law 23243
subst 23229 23069 23228 23242 23244
= 23066 208
= 23065 1
+ 1 23045
+ 1 23248
+ 51 23249
* 319 23250
+ 5 427
+ 5 23252
+ 51 23253
* 6031 23254
= 23255 1
+ 1 23054
+ 23250 23257
+ 5 23071
+ 23254 23259
= 23260 1
+ 23249 23257
+ 51 23262
+ 23253 23259
+ 51 23264
= 23265 319
= 23264 1
+ 23248 23257
+ 1 23268
+ 23252 23259
+ 5 23270
= 23271 8
= 23270 1
+ 23045 23257
+ 1 23274
+ 427 23259
+ 5 23276
= 23277 8
+ 427 8
+ 5 23115
= 23279 23280
spec 23122 1 23123
spec 23281 23054 23282
refl 23275
law 23284
subst 23278 23274 23056 23283 23285
+ 23252 1
= 23287 23280
spec 22 23045 19911
spec 23288 23257 23289
subst 23273 23275 23057 23286 23290
refl 23269
law 23292
subst 23272 23268 23057 23291 23293
+ 23253 1
+ 5 23287
= 23295 23296
spec 22 23248 19911
spec 23297 23257 23298
subst 23267 23269 23058 23294 23299
refl 23263
law 23301
subst 23266 23262 23058 23300 23302
+ 23254 1
+ 51 23295
= 23304 23305
spec 21833 23249 21834
spec 23306 23257 23307
subst 23261 23263 23059 23303 23308
* 51 23250
* 1 23250
+ 23310 23311
* 51 23254
* 5 23254
+ 23313 23314
= 23315 1
+ 23250 23311
+ 23254 23314
= 23318 23304
= 23314 1
* 1 23249
+ 52 23321
* 5 23253
+ 2232 23323
= 23324 1
+ 1 23321
+ 5 23323
= 23327 8
= 23323 1
* 1 23248
+ 23045 23330
* 5 23252
+ 427 23332
= 23333 23115
* 5 8
+ 427 59
= 23335 23336
spec 73 1 7138
spec 23337 23045 23338
refl 23331
law 23340
subst 23334 23330 23053 23339 23341
spec 23337 23248 23338
subst 23329 23331 23054 23342 23343
refl 23326
law 23345
subst 23328 23321 23054 23344 23346
+ 1 23323
= 23324 23348
refl 23322
law 23350
subst 23349 52 1 7125 23351
subst 23325 23326 23257 23347 23352
spec 7137 23249 7139
subst 23320 23322 23257 23353 23354
refl 23317
law 23356
subst 23319 23311 23257 23355 23357
+ 1 23314
= 23315 23359
= 23313 1
* 51 23249
+ 8330 23362
* 51 23253
+ 8330 23364
= 23365 1
+ 51 23362
+ 51 23364
= 23368 319
= 23364 1
* 51 23248
+ 55 23371
* 51 23252
+ 248 23373
= 23374 1
+ 1 23371
+ 5 23373
= 23377 8
= 23373 1
* 51 23045
+ 55 23380
* 51 427
+ 248 23382
= 23383 1
+ 1 23380
+ 5 23382
= 23386 8
spec 56 23045 2750
refl 23385
law 23389
subst 23387 23380 23045 23388 23390
+ 1 23382
= 23383 23392
refl 23381
law 23394
subst 23393 55 1 5685 23395
subst 23384 23385 23248 23391 23396
spec 21311 1 21312
spec 21310 23045 23398
subst 23379 23381 23248 23397 23399
refl 23376
law 23401
subst 23378 23371 23248 23400 23402
+ 1 23373
= 23374 23404
refl 23372
law 23406
subst 23405 55 1 5685 23407
subst 23375 23376 23249 23403 23408
spec 21310 23248 23398
subst 23370 23372 23249 23409 23410
refl 23367
law 23412
subst 23369 23362 23249 23411 23413
+ 1 23364
= 23365 23415
refl 23363
law 23417
subst 23416 8330 51 8331 23418
subst 23366 23367 23250 23414 23419
spec 21958 23249 21959
subst 23361 23363 23250 23420 23421
refl 23312
law 23423
subst 23360 23310 23250 23422 23424
subst 23316 23317 23258 23358 23425
spec 6035 1 6036
spec 6034 23250 23427
subst 23256 23312 23258 23426 23428
subst 23256 23258 23059 23309 23429
* 319 23061
* 6031 23064
= 23432 6032
= 23064 1
* 319 319
* 6031 6031
= 23436 1
+ 319 23248
spec 21832 23248 22369
* 1 319
+ 21956 23440
* 51 6031
* 5 6031
+ 23442 23443
= 23444 1
+ 319 23440
+ 6031 23443
= 23447 21831
= 23443 1
+ 52 23045
+ 2232 427
+ 1 427
= 23451 23452
refl 23450
law 23454
subst 23453 52 1 7125 23455
spec 7137 1 7139
subst 23449 23450 23248 23456 23457
refl 23446
law 23459
subst 23448 23440 23248 23458 23460
+ 1 23443
= 23444 23462
= 23442 1
+ 8330 248
= 23465 1
+ 51 55
+ 51 248
= 23468 319
refl 23467
law 23470
subst 23469 55 1 5685 23471
+ 1 248
= 23465 23473
refl 21957
law 23475
subst 23474 8330 51 8331 23476
subst 23466 23467 319 23472 23477
spec 21958 1 21959
subst 23464 21957 319 23478 23479
refl 23441
law 23481
subst 23463 21956 319 23480 23482
subst 23445 23446 23438 23461 23483
spec 6034 319 23427
subst 23437 23441 23438 23484 23485
subst 23437 23438 23250 23439 23486
* 319 208
* 6031 6
= 23489 6032
refl 23488
law 23491
subst 23490 208 319 5692 23492
* 1 6
= 23064 23494
refl 23061
law 23496
subst 23495 208 319 5692 23497
subst 23434 23488 23435 23493 23498
subst 23434 23435 23250 23487 23499
refl 23431
law 23501
subst 23433 23061 23250 23500 23502
* 1 23064
= 23065 23504
refl 23062
law 23506
subst 23505 208 319 5692 23507
subst 23247 23431 23251 23503 23508
subst 23247 23251 23059 23430 23509
refl 23063
law 23511
subst 23246 23062 23059 23510 23512
subst 23068 23228 23069 23245 23513
subst 23068 23069 23060 23227 23514
subst 23067 23063 23060 23515 23512
+ 51 319
+ 51 23248
* 23517 23518
+ 51 6031
+ 51 23252
* 23520 23521
= 23522 1
+ 1 23257
+ 51 23524
+ 23518 23525
+ 5 23259
+ 51 23527
+ 23521 23528
= 23529 1
+ 23248 23525
+ 51 23531
+ 23252 23528
+ 51 23533
= 23534 319
= 23533 1
+ 23045 23525
+ 1 23537
+ 427 23528
+ 5 23539
= 23540 8
= 23539 1
+ 23045 23524
+ 51 23543
+ 427 23527
+ 51 23545
= 23546 319
= 23545 1
spec 23281 23257 23282
subst 23548 23275 23057 23286 23549
refl 23544
law 23551
subst 23547 23543 23057 23550 23552
spec 23117 23524 23124
subst 23542 23544 23085 23553 23554
refl 23538
law 23556
subst 23541 23537 23085 23555 23557
spec 23288 23525 23289
subst 23536 23538 23086 23558 23559
subst 23536 23086 23059 23087 23560
refl 23532
law 23562
subst 23535 23531 23059 23561 23563
+ 23521 1
+ 51 23287
= 23565 23566
spec 21833 23248 21834
spec 23567 23525 23568
subst 23530 23532 23060 23564 23569
* 51 23518
* 319 23518
+ 23571 23572
* 51 23521
* 6031 23521
+ 23574 23575
= 23576 1
+ 23518 23572
+ 23521 23575
= 23579 23565
= 23575 1
+ 1 23053
+ 23518 23582
+ 5 23070
+ 23521 23584
= 23585 1
+ 23248 23582
+ 51 23587
+ 23252 23584
+ 51 23589
= 23590 319
= 23589 1
+ 23045 23582
+ 1 23593
+ 427 23584
+ 5 23595
= 23596 8
spec 23281 23053 23282
refl 23594
law 23599
subst 23597 23593 23257 23598 23600
spec 23288 23582 23289
subst 23592 23594 23524 23601 23602
refl 23588
law 23604
subst 23591 23587 23524 23603 23605
spec 23567 23582 23568
subst 23586 23588 23525 23606 23607
* 1 23518
+ 23571 23609
* 5 23521
+ 23574 23611
= 23612 1
+ 23518 23609
+ 23521 23611
= 23615 23565
= 23611 1
+ 52 23330
+ 2232 23332
= 23619 1
+ 1 23330
+ 5 23332
= 23622 8
refl 23621
law 23624
subst 23623 23330 23053 23339 23625
+ 1 23332
= 23619 23627
refl 23618
law 23629
subst 23628 52 1 7125 23630
subst 23620 23621 23582 23626 23631
spec 7137 23248 7139
subst 23617 23618 23582 23632 23633
refl 23614
law 23635
subst 23616 23609 23582 23634 23636
+ 1 23611
= 23612 23638
= 23574 1
+ 8330 23371
+ 8330 23373
= 23642 1
+ 51 23371
+ 51 23373
= 23645 319
refl 23644
law 23647
subst 23646 23371 23248 23400 23648
= 23642 23404
refl 23641
law 23651
subst 23650 8330 51 8331 23652
subst 23643 23644 23518 23649 23653
spec 21958 23248 21959
subst 23640 23641 23518 23654 23655
refl 23610
law 23657
subst 23639 23571 23518 23656 23658
subst 23613 23614 23583 23637 23659
spec 6034 23518 23427
subst 23581 23610 23583 23660 23661
subst 23581 23583 23525 23608 23662
refl 23578
law 23664
subst 23580 23572 23525 23663 23665
+ 1 23575
= 23576 23667
refl 23573
law 23669
subst 23668 23571 23518 23656 23670
subst 23577 23578 23526 23666 23671
* 23520 1
+ 55 6032
= 23673 23674
spec 6035 319 6036
spec 23675 23518 23676
subst 23523 23573 23526 23672 23677
subst 23523 23526 23060 23570 23678
* 208 1
s 23680
* 23517 23681
* 23520 23050
= 23683 23673
= 23050 1
+ 23248 51
+ 23252 51
= 23687 1
+ 51 23045
+ 1 23689
spec 21343 23045 21345
+ 23045 51
+ 1 23692
+ 427 51
+ 5 23694
= 23695 8
= 23115 23452
spec 15 23045 2750
spec 23697 51 23698
refl 23693
law 23700
subst 23696 23692 23689 23699 23701
spec 23288 51 23289
subst 23688 23693 23690 23702 23703
subst 23688 23690 23518 23691 23704
s 23248
= 1 23687
+ 23248 0
s 23708
+ 23252 0
s 23710
= 23711 208
add0 23248
law 23713
refl 23709
law 23715
subst 23712 23708 23248 23714 23716
addS 23248 0
law 23718
subst 23688 23709 23706 23717 23719
refl 23686
law 23721
subst 23707 23686 23706 23720 23722
= 23050 208
= 23049 1
* 319 1
* 6031 5
= 23727 1
+ 55 23045
+ 248 427
= 23730 23452
refl 23729
law 23732
subst 23731 55 1 5685 23733
spec 6034 1 23427
subst 23728 23729 23248 23734 23735
= 23049 64
refl 23680
law 23738
subst 23737 208 319 5692 23739
subst 23725 23726 23248 23736 23740
refl 23681
law 23742
subst 23724 23680 23248 23741 23743
subst 23685 23706 23686 23723 23744
subst 23685 23686 23518 23705 23745
refl 23682
law 23747
subst 23684 23681 23518 23746 23748
* 1 23050
= 23051 23750
s 208
= 4828 1
+ 319 51
+ 6031 51
= 23755 1
+ 51 5662
+ 51 5665
= 23758 319
refl 23757
law 23760
subst 23759 5662 319 5664 23761
spec 21832 51 22369
subst 23756 23757 23517 23762 23763
s 319
= 1 23755
+ 319 0
s 23767
+ 6031 0
s 23769
= 23770 208
add0 319
law 23772
refl 23768
law 23774
subst 23771 23767 319 23773 23775
addS 319 0
law 23777
subst 23756 23768 23765 23776 23778
refl 23754
law 23780
subst 23766 23754 23765 23779 23781
= 4828 208
refl 23752
law 23784
subst 23783 208 319 5692 23785
subst 23753 23765 23754 23782 23786
subst 23753 23754 23517 23764 23787
* 23752 23681
refl 23789
law 23790
subst 23751 23752 23517 23788 23791
subst 23052 23682 23519 23749 23792
subst 23052 23519 23060 23679 23793
subst 23052 23060 23063 23516 23794
subst 23048 208 5 4676 23795
mp 23041 23042 23796
intro 23797
mp 23038 2750 23798
intro 23799
gen 23800
mp 211 12627 23801
intro 23802
dne 23803
intro 23804
gen 23805
mp 435 23032 23806
intro 23807
mp 207 4647 10823
intro 23809
gen 23810
mp 426 23808 23811
intro 23812
imp 413 89
all 23814
= 18635 17
imp 23816 89
all 23817
imp 23818 89
imp 23819 89
imp 703 23820
imp 23821 89
imp 23822 89
all 23823
imp 23824 89
* 208 5
spec 403 23826 2750
spec 23825 17 23827
imp 711 89
all 23829
imp 23830 89
spec 23829 1 2750
imp 18642 711
* 468 1
+ 23834 5
= 23835 599
imp 23836 89
all 23837
imp 23838 89
imp 23839 89
imp 16489 23840
imp 23841 89
imp 23842 16498
all 23843
= 406 606
imp 23845 89
all 23846
imp 23847 89
imp 23848 89
imp 272 23849
imp 23850 89
= 606 274
imp 23852 89
all 23853
imp 23854 89
imp 23855 89
imp 272 23856
imp 23857 89
imp 23851 23858
all 23859
all 23860
spec 417 127 2750
spec 23861 17 23862
spec 23844 5 23863
spec 23833 1 23864
mp 413 23865 2750
mp 281 23832 23866
intro 23867
mp 23831 2750 23868
intro 23869
gen 23870
mp 23815 23828 23871
intro 23872
dne 23873
gen 23874
gen 23875
gen 23876
mp 424 23813 23877
intro 23878
mp 412 2750 18781
intro 23880
dne 23881
mp 272 2750 23882
mp 410 2750 2750
intro 23884
intro 23885
mp 412 2750 23886
intro 23887
dne 23888
spec 551 1 2750
= 1 18794
subst 23891 406 142 2750 18802
subst 2862 406 274 18803 23892
mp 275 23890 23893
intro 23894
mp 553 2750 23895
intro 23896
gen 23897
mp 409 23889 23898
intro 23899
dne 23900
mp 278 23883 23901
intro 23902
intro 23903
gen 23904
gen 23905
gen 23906
gen 23907
mp 418 23879 23908
intro 23909
= 392 183
imp 23911 89
all 23912
imp 23913 89
imp 23914 89
imp 390 23915
imp 23916 89
imp 23917 89
all 23918
imp 23919 89
imp 402 23920
all 23921
= 12638 0
imp 23923 89
all 23924
imp 23925 89
imp 23926 89
imp 12637 23927
imp 23928 89
imp 23929 89
all 23930
imp 23931 89
ind 402
+ 58 0
= 23934 0
imp 23935 89
all 23936
imp 23937 89
imp 23938 89
imp 323 23939
imp 23940 89
spec 23930 0 2750
mp 323 2750 22333
* 208 0
+ 23944 0
= 23945 0
spec 23936 0 2750
* 6 0
+ 23948 0
= 23949 1
mul0 208
law 23951
add0 23944
law 23953
subst 23950 23944 0 23952 23954
mp 23946 23947 23955
intro 23956
mp 23938 23943 23957
intro 23958
mp 23941 23942 23959
intro 23960
mp 23932 23933 23961
+ 658 5
= 23963 386
imp 23964 89
all 23965
imp 23966 89
imp 23967 89
imp 9676 23968
imp 23969 89
imp 23970 89
all 23971
imp 23972 89
mp 396 2750 2750
intro 23974
intro 23975
mp 398 2750 23976
intro 23977
dne 23978
+ 18834 5
= 23980 648
imp 23981 89
all 23982
imp 23983 89
imp 23984 89
imp 12664 23985
imp 23986 89
imp 23987 89
all 23988
imp 23989 89
= 6 386
imp 23991 89
= 16702 648
imp 23993 89
all 23994
imp 23995 89
+ 658 183
= 23997 386
imp 23998 89
all 23999
imp 24000 89
imp 24001 89
imp 23996 24002
imp 24003 89
spec 23988 6 2750
imp 7473 89
= 2555 5
imp 24007 89
all 24008
imp 24009 89
imp 24006 24010
imp 4312 24011
spec 225 6 2750
spec 24012 386 24013
mp 17999 24014 2750
mp 23992 24015 2750
mp 23996 2750 24016
+ 391 6
= 24018 183
spec 23999 1 2750
+ 655 183
= 24021 1
s 392
s 18824
= 24024 208
refl 24023
law 24026
subst 24025 392 17 2750 24027
addS 391 5
law 24029
subst 24022 24023 183 24028 24030
mp 24019 24020 24031
intro 24032
mp 24001 24017 24033
intro 24034
mp 24004 24005 24035
intro 24036
mp 23990 2750 24037
intro 24038
+ 658 0
= 24040 386
imp 24041 89
all 24042
imp 24043 89
imp 24044 89
imp 10502 24045
imp 24046 89
spec 23988 0 2750
spec 323 127 2750
mp 10502 2750 24049
* 386 208
+ 24051 0
= 24052 183
spec 24042 208 2750
+ 19242 0
= 24055 1
+ 391 386
= 19088 1
+ 64 1
+ 64 183
= 24059 24060
= 1 648
= 1 183
refl 6
law 24064
subst 24063 6 386 2750 24065
refl 386
law 24067
subst 24062 386 6 24066 24068
+ 58 6
refl 24070
law 24071
subst 24061 6 386 24069 24072
subst 24058 24018 183 24031 24073
mulS 386 1
law 24075
add0 24051
law 24077
subst 24056 24051 24057 24076 24078
subst 24056 24057 183 24074 24079
mp 24053 24054 24080
intro 24081
mp 24044 24050 24082
intro 24083
mp 24047 24048 24084
intro 24085
mp 23990 2750 24086
intro 24087
mp 23992 24039 24088
intro 24089
dne 24090
mp 23990 2750 24091
intro 24092
gen 24093
mp 395 23979 24094
intro 24095
dne 24096
intro 24097
mp 398 2750 18980
intro 24099
dne 24100
mp 390 24098 24101
mp 23973 2750 24102
intro 24103
gen 24104
mp 401 2750 24105
intro 24106
dne 24107
intro 24108
gen 24109
mp 23922 23962 24110
gen 24111
mp 404 23910 24112
intro 24113
imp 2553 371
imp 332 24115
all 24116
imp 24117 375
imp 24118 89
imp 24119 89
imp 332 24120
imp 24121 89
imp 24122 89
all 24123
imp 24124 89
imp 383 24125
all 24126
imp 1710 371
imp 332 24128
all 24129
imp 24130 215
imp 24131 89
imp 24132 89
imp 332 24133
imp 24134 89
imp 24135 89
all 24136
imp 24137 89
ind 383
= 59 183
imp 24140 89
all 24141
imp 24142 89
imp 1710 24143
imp 332 24144
all 24145
imp 117 89
imp 24146 24147
imp 24148 89
imp 24149 89
imp 323 24150
imp 24151 89
spec 24136 208 2750
spec 3502 0 14088
mp 332 24154 2750
mp 1710 24155 2750
mp 2592 3490 24156
intro 24157
dne 24158
intro 24159
intro 24160
gen 24161
mp 24146 2750 24162
mp 117 24163 18617
intro 24164
mp 24149 23943 24165
intro 24166
mp 24152 24153 24167
intro 24168
mp 24138 24139 24169
imp 4972 371
imp 332 24171
all 24172
imp 24173 4703
imp 24174 89
imp 24175 89
imp 332 24176
imp 24177 89
imp 24178 89
all 24179
imp 24180 89
* 5 183
= 319 24182
imp 24183 89
all 24184
imp 24185 89
* 17 386
= 59 24187
imp 24188 89
all 24189
imp 24190 89
imp 2553 24191
imp 332 24192
all 24193
= 128 24182
imp 24195 89
all 24196
imp 24197 89
imp 24198 89
imp 24194 24199
imp 24200 89
imp 24201 89
imp 24186 24202
imp 24203 89
spec 24179 23494 2750
spec 338 6 14608
mp 332 24206 2750
mp 2549 24207 5006
mp 24186 2750 24208
imp 24063 89
spec 8907 183 8909
imp 451 503
imp 332 24212
spec 24213 1 2750
mp 332 24214 2750
spec 354 17 9677
spec 224 183 13124
mp 2553 24217 2750
mp 24210 24218 2750
mp 390 24216 24219
mp 367 24215 24220
mp 371 24211 24221
mp 24191 2750 24222
intro 24223
= 64 24182
spec 24189 5 2750
= 5647 24187
subst 1573 1 183 2750 4545
* 1 386
= 391 24229
spec 66 183 2750
spec 24230 5 24231
subst 24227 183 1 24228 24232
mp 24225 24226 24233
intro 24234
mp 24191 2750 24235
intro 24236
mp 24210 24224 24237
intro 24238
dne 24239
intro 24240
intro 24241
gen 24242
mp 24194 2750 24243
= 8 24182
imp 24245 89
all 24246
imp 24247 89
spec 6301 1 6302
spec 6479 23494 24249
mp 136 24250 2750
spec 362 1 2750
spec 361 6 24252
mp 2549 24253 5006
mp 24248 24251 24254
mp 24198 24244 24255
intro 24256
mp 24201 24209 24257
intro 24258
mp 24204 24205 24259
intro 24260
intro 24261
mp 136 2750 2750
intro 24263
intro 24264
mp 376 2750 24265
intro 24266
dne 24267
mp 136 24262 24268
intro 24269
mp 374 2750 2750
intro 24271
intro 24272
mp 376 2750 24273
intro 24274
dne 24275
mp 374 24270 24276
intro 24277
mp 377 2750 2750
intro 24279
intro 24280
mp 379 2750 24281
intro 24282
dne 24283
mp 377 24278 24284
intro 24285
mp 379 2750 3243
intro 24287
dne 24288
mp 332 24286 24289
intro 24290
mp 380 24291 2750
mp 24181 2750 24292
intro 24293
gen 24294
mp 382 2750 24295
intro 24296
dne 24297
intro 24298
gen 24299
mp 24127 24170 24300
gen 24301
mp 385 24114 24302
intro 24303
+ 6327 1
= 24305 69
imp 24306 89
all 24307
imp 24308 89
= 25 6327
imp 24310 89
all 24311
imp 24312 89
= 6306 5
imp 24314 89
all 24315
imp 24316 89
imp 24317 136
imp 6314 24318
spec 6480 2232 6481
spec 24319 59 24320
= 5 2232
spec 6507 2232 6508
= 1 6327
refl 2232
law 24325
subst 24324 2232 5 15136 24326
mp 24322 24323 24327
mp 24313 24321 24328
= 6306 163
imp 24330 89
all 24331
imp 24332 89
imp 332 24333
imp 6368 24334
= 162 1856
imp 24336 89
all 24337
imp 24338 89
imp 123 24339
imp 6372 24340
all 24341
spec 13914 5 13915
spec 24342 51 24343
spec 24335 1 24344
mp 6537 24345 6565
mp 332 24346 2750
mp 24309 24329 24347
intro 24348
gen 24349
gen 24350
mp 363 24304 24351
intro 24352
+ 6814 1
= 24354 5665
imp 24355 89
all 24356
imp 24357 89
= 12177 18
imp 24359 89
all 24360
imp 24361 89
imp 24362 6477
all 24363
spec 181 5 2750
spec 24364 1 24365
spec 179 51 24366
= 184 5665
imp 24368 89
all 24369
imp 24370 89
= 24354 183
imp 24372 89
all 24373
imp 24374 89
+ 6042 1
= 24376 386
imp 24377 89
all 24378
imp 24379 89
= 24376 5
imp 24381 89
all 24382
imp 24383 89
imp 4312 24384
imp 24380 24385
+ 6047 1
= 24387 17
imp 24388 89
all 24389
imp 24390 89
= 24387 5
imp 24392 89
all 24393
imp 24394 89
imp 123 24395
imp 24391 24396
all 24397
spec 140 5665 2750
spec 24398 6 24399
spec 24386 5662 24400
= 5665 6
imp 7478 24384
spec 125 5665 2750
spec 24403 6 24404
subst 24063 6 6031 7491 24065
subst 7478 6031 6 24406 7476
mp 24402 24405 24407
mp 24375 24401 24408
= 7 5665
imp 24410 89
all 24411
imp 24412 89
imp 201 4312
imp 10554 24414
spec 15907 208 15908
spec 24415 5662 24416
mp 188 24417 2750
= 208 5662
spec 5657 5662 5658
subst 5666 5662 319 5664 5682
subst 5656 319 5662 24421 5692
mp 24419 24420 24422
mp 24413 24418 24423
mp 24371 24409 24424
mp 24358 24367 24425
intro 24426
gen 24427
gen 24428
mp 356 24353 24429
intro 24430
= 1858 436
imp 24432 89
all 24433
imp 24434 89
* 127 64
= 24436 69
spec 24433 64 2750
* 142 2593
= 24439 1
* 341 5
* 1856 17
= 24442 5647
refl 24441
law 24444
subst 24443 341 17 2750 24445
= 1 24442
spec 9501 5 9502
subst 24447 24441 24436 24448 24445
subst 24440 24441 69 24446 24449
mp 24437 24438 24450
intro 24451
mp 24435 2750 24452
intro 24453
gen 24454
mp 344 2750 24455
intro 24456
dne 24457
intro 24458
gen 24459
gen 24460
gen 24461
mp 353 24431 24462
intro 24463
+ 8330 1
= 24465 69
imp 24466 89
all 24467
imp 24468 89
= 319 8330
imp 24470 89
all 24471
imp 24472 89
= 24465 5
imp 24474 89
all 24475
imp 24476 89
imp 24477 332
imp 24473 24478
spec 3503 8330 3504
spec 24479 59 24480
= 51 8330
imp 6434 332
spec 125 51 2750
spec 24483 8330 24484
= 1 8330
refl 8330
law 24487
subst 24486 8330 51 8331 24488
mp 24482 24485 24489
mp 24473 24481 24490
= 24465 163
imp 24492 89
all 24493
imp 24494 89
imp 332 24495
imp 580 24496
= 6484 1856
imp 24498 89
all 24499
imp 24500 89
imp 123 24501
imp 447 24502
all 24503
spec 6558 5 6559
spec 24504 51 24505
spec 24497 1 24506
mp 328 24507 2750
mp 332 24508 2750
mp 24469 24491 24509
intro 24510
intro 24511
gen 24512
gen 24513
mp 340 24464 24514
intro 24515
gen 10844
mp 324 24516 24517
intro 24518
= 51 255
imp 24520 89
all 24521
imp 24522 89
imp 24523 89
imp 253 24524
imp 24525 89
= 51 274
imp 24527 89
all 24528
imp 24529 89
imp 24530 89
imp 272 24531
imp 24532 89
s 969
+ 24534 1
= 24535 288
imp 24536 89
all 24537
imp 24538 89
+ 293 969
= 51 24540
imp 24541 89
all 24542
imp 24543 89
imp 24544 89
imp 24539 24545
imp 24546 89
imp 24533 24547
imp 266 24548
all 24549
all 24550
imp 24526 89
imp 24551 24552
imp 24553 89
imp 24554 89
imp 24526 24555
imp 24556 89
imp 24557 89
all 24558
imp 24559 89
spec 315 51 2750
s 8330
= 247 24562
imp 24563 89
all 24564
imp 24565 89
* 1 24562
+ 24567 51
= 51 24568
imp 24569 89
all 24570
imp 24571 89
imp 24572 89
imp 24566 24573
imp 24574 89
* 183 51
s 24576
= 7 24577
imp 24578 89
all 24579
imp 24580 89
* 1 24577
+ 24582 5
= 51 24583
imp 24584 89
all 24585
imp 24586 89
imp 24587 89
imp 24581 24588
imp 24589 89
+ 5876 1
* 286 51
s 24592
= 24591 24593
imp 24594 89
all 24595
imp 24596 89
* 1 24593
+ 24598 2207
= 51 24599
imp 24600 89
all 24601
imp 24602 89
imp 24603 89
imp 24597 24604
imp 24605 89
imp 24590 24606
imp 266 24607
all 24608
all 24609
imp 24575 89
imp 24610 24611
imp 24612 89
imp 24613 89
imp 24575 24614
imp 24615 89
spec 24558 51 2750
+ 246 0
= 24618 24562
spec 24564 0 2750
= 24618 1
= 1 24562
= 24562 1
= 24562 208
refl 24562
law 24625
subst 24624 8330 51 8331 24626
subst 24623 246 7115 7158 24627
subst 24622 24562 7115 24628 24626
+ 7115 0
add0 7115
law 24631
= 24618 5668
refl 24618
law 24634
subst 24633 246 7115 7158 24635
subst 24621 24630 7115 24632 24636
subst 24621 7115 24562 24629 24637
mp 24619 24620 24638
intro 24639
mp 24566 2750 24640
* 0 24562
+ 24642 51
= 51 24643
spec 24570 0 2750
= 1 24643
= 24643 1
+ 0 51
spec 3 51 2750
= 24643 5662
= 24642 1
* 0 7115
spec 49 7115 2750
= 24642 48
refl 24642
law 24655
subst 24654 24562 7115 24628 24656
subst 24651 24652 0 24653 24657
refl 24643
law 24659
subst 24650 24642 0 24658 24660
subst 24647 24648 51 24649 24661
subst 24646 24643 51 24662 24660
mp 24644 24645 24663
intro 24664
mp 24572 24641 24665
intro 24666
mp 24575 2750 24667
mp 24610 2750 18051
mp 24575 24669 24667
intro 24670
mp 24613 24668 24671
intro 24672
mp 24616 24617 24673
intro 24674
mp 24560 24561 24675
intro 24676
gen 24677
mp 318 24519 24678
intro 24679
imp 132 89
= 236 235
= 235 9353
imp 24683 9716
imp 22338 24684
= 9353 236
imp 24686 1966
imp 6477 24687
all 24688
spec 241 5 2750
spec 24689 17 24690
spec 24685 1 24691
imp 4703 451
spec 221 17 2750
spec 24693 5 24694
mp 24681 24695 2750
mp 462 24692 24696
* 127 6
= 1 24698
refl 235
law 24700
subst 24699 235 236 2750 24701
mp 24682 24697 24702
subst 1756 5 17 24703 3218
mp 37 2750 24704
intro 24705
= 9353 235
imp 24707 15646
imp 147 24708
* 142 208
= 24710 236
imp 24711 10315
imp 6298 24712
all 24713
spec 241 17 2750
spec 24714 5 24715
spec 24709 1 24716
mp 132 24717 2750
mp 237 24718 2750
mp 37 2750 24719
intro 24720
mp 24681 24706 24721
intro 24722
dne 24723
intro 24724
gen 24725
gen 24726
gen 24727
mp 245 24680 24728
intro 24729
= 23494 0
= 142 143
= 1 6052
refl 6050
law 24734
subst 24733 6050 127 6056 24735
subst 24732 0 1 4748 24736
subst 2793 128 17 2750 24737
intro 24738
= 24059 0
= 20580 0
imp 24741 206
spec 233 64 2750
spec 24742 1 24743
+ 2593 5
= 24745 1
= 1 24182
mulS 1 5
law 24748
refl 23494
law 24750
subst 24747 23494 24059 24749 24751
subst 24746 23494 0 2750 24752
mp 24740 24744 24753
mp 206 24739 24754
intro 24755
+ 24698 23494
+ 24698 0
= 24757 24758
+ 1 24182
= 24760 5668
= 24182 0
imp 24761 24762
+ 1 24187
= 24764 13
= 24187 5
imp 24765 24766
all 24767
spec 46 23494 2750
spec 24768 0 24769
spec 24763 24698 24770
* 142 183
+ 24772 24182
= 24773 1
* 128 6
* 12060 183
= 24776 1
* 17 6
= 6595 1
+ 24772 0
= 1 24780
add0 24698
law 24782
refl 24758
law 24784
subst 24781 24758 24698 24783 24785
= 1 24772
refl 24698
law 24788
subst 24787 24698 24778 2750 24789
subst 24779 24698 24758 24786 24790
* 1 183
= 24776 24792
refl 24775
law 24794
subst 24793 128 17 2750 24795
subst 24777 24778 24758 24791 24796
+ 2207 127
+ 64 24798
+ 1 24799
= 1 24776
* 6815 6031
+ 5 142
* 24803 6778
= 24804 1
+ 1 64
+ 24806 24798
+ 22591 1
+ 5 20580
= 24808 24809
spec 22 64 19911
spec 24810 24798 24811
* 1 6031
* 127 6031
+ 24813 24814
* 5 6778
* 142 6778
+ 24816 24817
= 24818 1
+ 24806 24814
+ 22591 24817
= 24821 24808
= 24817 1
+ 127 2207
spec 6044 2207 6045
+ 6305 163
+ 6315 161
= 24827 1
+ 127 163
+ 142 161
= 24830 143
refl 24829
law 24832
subst 24831 163 2207 5870 24833
= 24827 6021
refl 24826
law 24836
subst 24835 6305 127 6795 24837
subst 24828 24829 24824 24834 24838
spec 6802 5 6808
subst 24823 24826 24824 24839 24840
subst 24823 24824 24798 24825 24841
refl 24820
law 24843
subst 24822 24814 24798 24842 24844
+ 1 24817
= 24818 24846
= 24816 1
+ 52 64
+ 2232 2593
+ 1 2593
= 24850 24851
refl 24849
law 24853
subst 24852 52 1 7125 24854
spec 7137 5 7139
subst 24848 24849 24806 24855 24856
refl 24815
law 24858
subst 24847 24813 24806 24857 24859
subst 24819 24820 24807 24845 24860
* 24803 1
+ 59 1858
= 24862 24863
spec 79 127 20032
spec 24864 6031 24865
subst 24805 24815 24807 24861 24866
subst 24805 24807 24800 24812 24867
* 6815 6
* 24803 183
= 24870 24862
refl 24869
law 24872
subst 24871 6 6031 7491 24873
spec 6044 1 6045
subst 24793 128 6815 24875 24795
subst 24777 24869 24802 24874 24876
subst 24777 24802 24800 24868 24877
subst 24801 24775 24800 24878 24795
+ 24798 24806
+ 2086 142
+ 24881 22591
= 24882 1
+ 64 127
+ 1 24884
+ 2207 24885
+ 2593 142
+ 5 24887
+ 2086 24888
= 24889 1
+ 2207 24884
+ 1 24891
+ 2086 24887
+ 5 24893
= 24894 8
+ 2086 20580
+ 2593 5861
= 24896 24897
spec 22759 64 22760
spec 24898 127 24899
refl 24892
law 24901
subst 24895 24891 24799 24900 24902
spec 22759 1 22760
spec 21820 24884 24904
subst 24890 24892 24800 24903 24905
+ 127 24806
+ 2207 24907
+ 142 22591
+ 2086 24909
= 24910 5861
= 24909 1
+ 127 64
+ 1 24913
+ 142 2593
+ 5 24915
= 24916 8
spec 6044 64 6045
refl 24914
law 24919
subst 24917 24913 24884 24918 24920
spec 15357 64 20353
subst 24912 24914 24885 24921 24922
refl 24908
law 24924
subst 24911 24907 24885 24923 24925
+ 24881 1
+ 2086 143
= 24927 24928
+ 884 5
+ 24930 1
= 24931 22755
all 24932
spec 23 2207 2750
spec 24933 127 24934
spec 24929 24806 24935
subst 24883 24908 24886 24926 24936
subst 24883 24886 24800 24906 24937
+ 24798 23494
+ 24881 24182
= 24940 24927
= 24182 1
= 24182 59
subst 24943 6 6031 7491 24751
subst 24942 24813 24806 24857 24944
refl 24939
law 24946
subst 24941 23494 24806 24945 24947
= 24773 24760
= 24772 1
= 24772 1858
subst 24951 6 6031 7491 24789
subst 24950 24814 24798 24842 24952
refl 24757
law 24954
subst 24949 24698 24798 24953 24955
subst 24774 24939 24880 24948 24956
subst 24774 24880 24800 24938 24957
subst 24774 24800 24775 24879 24958
subst 24774 24775 24758 24797 24959
mp 24759 24771 24960
mp 24731 24756 24961
mp 15646 2750 24962
intro 24963
gen 24964
mp 131 2750 24965
intro 24966
dne 24967
intro 24968
intro 24969
gen 24970
gen 24971
gen 24972
mp 242 24730 24973
intro 24974
+ 5 208
= 24976 0
= 208 0
imp 24977 24978
imp 232 24979
all 24980
= 5668 0
imp 24982 2423
ind 232
mp 24983 24984 4775
= 9 0
nz 8
law 24987
s 18
= 24989 1
+ 17 6
= 1 24991
addS 5 1
law 24993
refl 24976
law 24995
subst 24992 24976 9 24994 24996
subst 24990 24976 0 2750 24997
mp 24986 24988 24998
intro 24999
dne 25000
intro 25001
intro 25002
gen 25003
mp 24981 24985 25004
gen 25005
mp 234 24975 25006
intro 25007
spec 15907 1 15908
spec 5649 5 25009
spec 16979 1 16980
mp 123 25011 2750
mp 202 25012 2750
mp 201 25010 25013
mp 219 25014 2750
mp 18032 18033 25015
intro 25016
dne 25017
intro 25018
intro 25019
gen 25020
gen 25021
mp 230 25008 25022
intro 25023
spec 2500 1 2750
+ 648 5
= 25026 1
= 1 148
refl 150
law 25029
subst 25028 150 17 2750 25030
subst 1737 17 150 25031 3208
= 25026 143
+ 51 6815
+ 127 208
+ 142 6
= 1 25036
= 25036 1
+ 142 6031
= 25039 1
+ 51 12060
= 25041 319
refl 15353
law 25043
subst 25042 128 6815 24875 25044
+ 142 319
+ 51 143
= 25046 25047
spec 20345 51 20346
spec 25048 1 25049
subst 25040 15353 25034 25045 25050
= 25036 143
refl 25035
law 25053
subst 25052 208 319 5692 25054
subst 25038 15352 25034 25051 25055
subst 25037 25035 25034 25056 25054
+ 6007 1
+ 6009 5
= 25059 1
+ 6009 1
= 25061 25047
spec 21833 127 21834
spec 25062 1 25063
subst 25060 15353 25034 25045 25064
= 25026 13
refl 752
law 25067
subst 25066 386 6007 6066 25068
subst 25027 25058 25034 25065 25069
subst 25027 25034 25035 25057 25070
subst 25033 208 5 4676 25071
subst 25027 150 17 25032 25072
mp 1386 25025 25073
intro 25074
mp 2502 2750 25075
intro 25076
gen 25077
mp 211 4648 25078
intro 25079
dne 25080
mp 1389 2750 25081
intro 25082
= 127 128
subst 25084 0 1 4748 15156
subst 2734 25 5 2750 25085
mp 37 2750 25086
intro 25087
dne 25088
mp 1389 2750 25089
intro 25090
mp 207 25083 25091
intro 25092
dne 25093
mp 1389 2750 25094
intro 25095
gen 25096
mp 122 2750 25097
intro 25098
dne 25099
intro 25100
intro 25101
gen 25102
gen 25103
mp 226 25024 25104
intro 25105
= 8 183
imp 25107 89
all 25108
imp 25109 89
imp 924 25110
all 25111
imp 221 25112
all 25113
imp 112 89
imp 25115 1710
all 25116
ind 221
mp 112 2750 6666
intro 25119
dne 25120
intro 25121
gen 25122
mp 25117 25118 25123
spec 190 1 2750
spec 189 17 25125
spec 24693 1 2750
imp 722 10526
spec 190 17 2750
spec 25128 1 25129
mp 136 25130 2750
subst 1393 208 5 4676 25131
mp 1389 2750 25132
intro 25133
mp 375 25127 25134
mp 367 25126 25135
subst 4972 208 5 4676 25136
mp 9596 2750 25137
intro 25138
gen 25139
mp 211 4648 25140
intro 25141
dne 25142
mp 25110 2750 25143
intro 25144
spec 112 6 2750
subst 2553 0 1 4748 25146
mp 25110 2750 25147
intro 25148
mp 207 25145 25149
intro 25150
dne 25151
intro 25152
gen 25153
intro 25154
gen 25155
mp 25114 25124 25156
mp 222 25106 25157
intro 25158
imp 24978 89
= 6 208
imp 25161 89
all 25162
imp 25163 89
imp 25160 25164
imp 213 25165
all 25166
imp 2423 89
= 0 208
imp 25169 89
all 25170
imp 25171 89
imp 25168 25172
ind 213
mp 2423 2750 4461
intro 25175
dne 25176
intro 25177
mp 25173 25174 25178
= 208 208
spec 25162 1 2750
refl 208
law 25182
mp 25180 25181 25183
intro 25184
intro 25185
intro 25186
gen 25187
mp 25167 25179 25188
mp 214 25159 25189
intro 25190
mp 201 25010 2750
spec 124 5 6669
subst 1756 5 1 2750 3218
mp 1573 25193 25194
mp 219 25192 25195
mp 18032 18033 25196
intro 25197
intro 25198
gen 25199
gen 25200
mp 205 25191 25201
intro 25202
nz 1
law 25204
= 24976 5670
+ 1 6
= 25207 5668
imp 25208 2544
+ 1 183
= 25210 13
= 183 5
imp 25211 25212
all 25213
spec 46 208 2750
spec 25214 0 25215
spec 25209 5 25216
= 24991 1
= 1 6821
refl 5670
law 25220
subst 25219 5670 5 7481 25221
subst 22348 5 5670 25222 2750
+ 17 6031
= 25224 1
+ 17 319
= 25226 22357
spec 20189 51 20190
spec 25227 1 25228
subst 25225 21342 22345 22355 25229
= 24991 25
subst 25231 208 319 5692 24996
subst 25218 21341 22345 25230 25232
subst 25218 22345 7 22367 25233
subst 25218 7 5670 25223 25234
mp 25206 25217 25235
mp 24978 25205 25236
mp 89 2750 25237
intro 25238
gen 25239
mp 194 2750 25240
intro 25241
dne 25242
intro 25243
gen 25244
mp 197 25203 25245
intro 25246
spec 10552 1 2750
+ 386 5
= 25249 208
= 1 150
refl 25
law 25252
subst 25251 25 5 2750 25253
subst 1756 5 25 25254 3218
= 25249 1
+ 51 42
s 25
s 150
= 1 25259
= 25259 1
+ 42 51
+ 11682 51
= 25263 1
+ 1 6778
spec 21343 17 21345
+ 1 6814
+ 5 6042
= 25268 8
refl 25267
law 25270
subst 25269 6814 6778 6818 25271
+ 11682 1
= 25273 20187
spec 22 17 19911
spec 25274 51 25275
subst 25264 25267 25265 25272 25276
subst 25264 25265 25257 25266 25277
s 42
= 1 25263
+ 42 0
s 25281
+ 11682 0
s 25283
= 25284 208
add0 42
law 25286
refl 25282
law 25288
subst 25285 25281 42 25287 25289
addS 42 0
law 25291
subst 25264 25282 25279 25290 25292
refl 25262
law 25294
subst 25280 25262 25279 25293 25295
= 25259 208
refl 25258
law 25298
subst 25297 25 42 11717 25299
subst 25261 25279 25262 25296 25300
subst 25261 25262 25257 25278 25301
subst 25260 25258 25257 25302 25299
+ 6007 5
= 25304 1
+ 51 150
= 25306 319
refl 22357
law 25308
subst 25307 25 42 11717 25309
= 25058 15353
spec 21833 17 21834
spec 25311 1 25312
subst 25305 22357 25257 25310 25313
= 25249 13
refl 184
law 25316
subst 25315 183 6778 6835 25317
subst 25256 22356 25257 25314 25318
subst 25256 25257 25258 25303 25319
subst 25250 25 5 25255 25320
mp 185 25248 25321
intro 25322
mp 10554 2750 25323
intro 25324
gen 25325
mp 122 2750 25326
intro 25327
dne 25328
intro 25329
gen 25330
gen 25331
mp 191 25247 25332
intro 25333
spec 145 1 2750
+ 128 5
= 25336 18
= 12177 128
= 12060 127
imp 25338 25339
= 17528 8
= 17527 5
imp 25341 25342
all 25343
spec 40 128 2750
spec 25344 17 25345
spec 25340 5 25346
+ 12060 17
= 25348 1
+ 1 11682
+ 148 5
= 1 25351
= 25351 1
+ 11979 5
= 25354 1
+ 5 6815
spec 32 127 20205
+ 17 12060
= 25358 25
refl 20187
law 25360
subst 25359 128 6815 24875 25361
+ 11979 1
+ 17 143
= 25363 25364
spec 19869 127 19870
spec 25365 1 25366
subst 25355 20187 25356 25362 25367
subst 25355 25356 25350 25357 25368
= 25351 13
refl 174
law 25371
subst 25370 150 11682 12004 25372
subst 25353 25273 25350 25369 25373
subst 25352 174 25350 25374 25372
+ 6815 5
+ 24803 17
= 25377 1
+ 1 150
+ 5 148
= 25380 8
refl 25379
law 25382
subst 25381 150 11682 12004 25383
+ 24803 1
= 25385 15356
spec 22 127 19911
spec 25386 5 25387
subst 25378 25379 25350 25384 25388
= 25348 42
refl 25336
law 25391
subst 25390 128 6815 24875 25392
subst 25349 25376 25350 25389 25393
subst 25349 25350 174 25375 25394
subst 25349 174 18 2750 25395
mp 25337 25347 25396
mp 129 25335 25397
intro 25398
mp 147 2750 25399
intro 25400
gen 25401
mp 177 2750 25402
intro 25403
dne 25404
intro 25405
gen 25406
gen 25407
gen 25408
mp 182 25334 25409
intro 25410
= 5948 161
imp 25412 89
all 25413
imp 25414 89
= 5960 1190
imp 25416 89
all 25417
imp 25418 89
+ 2207 1858
+ 1190 25420
= 25421 161
spec 25417 25420 2750
+ 2086 64
+ 5809 25424
= 25425 1110
= 1 19760
refl 562
law 25428
subst 25427 562 142 2750 25429
subst 2929 142 562 25430 3691
* 19760 5
+ 2086 25432
+ 5809 25433
* 19760 1
= 25434 25435
= 1 12060
refl 128
law 25438
subst 25437 128 17 2750 25439
subst 1737 17 128 25440 3208
= 25434 1
+ 2207 884
+ 6699 25443
+ 64 25444
* 562 128
* 19760 12060
= 1 25447
= 25447 1
+ 5 282
* 25450 6815
+ 17 599
* 25452 24803
= 25453 1
+ 64 2207
+ 6699 884
+ 25455 25456
+ 2593 2086
+ 1005 8633
+ 25458 25459
= 25460 1
+ 2207 25456
+ 64 25462
+ 2086 25459
+ 2593 25464
= 25465 20580
+ 2086 13860
+ 1005 5861
= 25467 25468
spec 22759 6699 22760
spec 25469 884 25470
refl 25463
law 25472
subst 25466 25462 25444 25471 25473
+ 25458 1
= 25475 24897
spec 20690 2207 20691
spec 25476 25456 25477
subst 25461 25463 25445 25474 25478
* 5 6815
* 282 6815
+ 25480 25481
* 17 24803
* 599 24803
+ 25483 25484
= 25485 1
+ 25455 25481
+ 25458 25484
= 25488 25475
= 25484 1
+ 1825 1190
+ 7026 5809
= 25492 1
+ 6699 1190
+ 1005 5809
= 25495 13860
spec 20414 127 20415
refl 25494
law 25498
subst 25496 1190 884 25497 25499
+ 1 5809
= 25492 25501
refl 25491
law 25503
subst 25502 1825 6699 20416 25504
subst 25493 25494 25456 25500 25505
* 599 8
+ 7026 7836
= 25507 25508
spec 12441 1 12442
spec 25509 127 25510
subst 25490 25491 25456 25506 25511
refl 25487
law 25513
subst 25489 25481 25456 25512 25514
+ 1 25484
= 25485 25516
= 25483 1
+ 59 2207
+ 69 2086
= 25520 5862
refl 25519
law 25522
subst 25521 59 64 8811 25523
spec 19976 1 19977
spec 72 127 25525
subst 25518 25519 25455 25524 25526
refl 25482
law 25528
subst 25517 25480 25455 25527 25529
subst 25486 25487 25457 25515 25530
* 25452 1
+ 70 7836
= 25532 25533
* 150 1
+ 341 59
= 25535 25536
all 25537
spec 80 5 2750
spec 25538 282 25539
spec 25534 6815 25540
subst 25454 25482 25457 25531 25541
subst 25454 25457 25445 25479 25542
* 25450 128
* 25452 12060
= 25545 25532
refl 25544
law 25547
subst 25546 128 6815 24875 25548
* 1 12060
= 25447 25550
spec 11786 5 11787
refl 25446
law 25553
subst 25551 562 25450 25552 25554
subst 25449 25544 25451 25549 25555
subst 25449 25451 25445 25543 25556
subst 25448 25446 25445 25557 25554
+ 6699 2207
+ 64 25559
+ 884 25560
+ 1005 2086
+ 2593 25562
+ 8633 25563
= 25564 1
+ 884 25559
+ 64 25566
+ 8633 25562
+ 2593 25568
= 25569 20580
= 25568 1
+ 884 2207
+ 6699 25572
+ 8633 2086
+ 1005 25574
= 25575 13860
+ 8633 1
+ 1 8633
= 25577 25578
spec 15 884 2750
spec 25579 2207 25580
refl 25573
law 25582
subst 25576 25572 25443 25581 25583
+ 8633 13860
+ 1005 25577
= 25585 25586
+ 9171 8
+ 9171 1
+ 5 25589
= 25588 25590
all 25591
spec 34 884 2750
spec 25592 6699 25593
spec 25587 2207 25594
subst 25571 25573 25444 25584 25595
refl 25567
law 25597
subst 25570 25566 25444 25596 25598
+ 8633 20580
+ 2593 25577
= 25600 25601
spec 25592 64 25593
spec 25602 25559 25603
subst 25565 25567 25445 25599 25604
* 562 1
+ 2207 25606
+ 884 25607
+ 8633 25433
= 25609 25577
= 25433 1
+ 64 6699
+ 2207 25612
+ 2593 1005
+ 2086 25614
= 25615 1
+ 2207 6699
+ 64 25617
+ 2086 1005
+ 2593 25619
= 25620 20580
spec 5863 6699 5864
refl 25618
law 25623
subst 25621 25617 25559 25622 25624
spec 24898 6699 24899
subst 25616 25618 25560 25625 25626
= 25433 5861
= 25432 1
* 25450 1
* 25452 5
= 25631 1
+ 59 1825
+ 69 7026
= 25634 1
+ 64 1825
+ 2593 7026
= 25637 20580
refl 25636
law 25639
subst 25638 1825 6699 20416 25640
= 25634 12410
refl 25633
law 25643
subst 25642 59 64 8811 25644
subst 25635 25636 25612 25641 25645
spec 25534 1 25540
subst 25632 25633 25612 25646 25647
= 25432 64
refl 25606
law 25650
subst 25649 562 25450 25552 25651
subst 25629 25630 25612 25648 25652
refl 25607
law 25654
subst 25628 25606 25612 25653 25655
subst 25611 25613 25560 25627 25656
refl 25608
law 25658
subst 25610 25607 25560 25657 25659
+ 1 25433
= 25434 25661
+ 1190 25607
refl 25663
law 25664
subst 25662 1190 884 25497 25665
subst 25442 25608 25561 25660 25666
subst 25442 25561 25445 25605 25667
subst 25442 25445 25446 25558 25668
subst 25436 128 17 25441 25669
subst 25426 562 142 25431 25670
mp 25422 25423 25671
intro 25672
mp 25419 2750 25673
intro 25674
gen 25675
mp 131 2750 25676
intro 25677
dne 25678
mp 25415 2750 25679
intro 25680
gen 25681
mp 146 2750 25682
intro 25683
dne 25684
intro 25685
intro 25686
gen 25687
gen 25688
gen 25689
gen 25690
mp 173 25411 25691
intro 25692
+ 15318 1
= 25694 148
imp 25695 89
all 25696
imp 25697 89
+ 1193 1
= 25699 15318
imp 25700 89
all 25701
imp 25702 89
+ 15318 8
= 25704 148
spec 25701 8 2750
+ 1193 18
= 25707 6815
+ 19760 1
= 25707 25709
= 25707 1
+ 5 15348
+ 1 25712
+ 562 128
+ 19760 12060
= 1 25715
= 25715 1
+ 25450 6815
+ 25452 24803
= 25719 1
+ 1 15348
+ 5 25721
spec 32 15348 20205
+ 282 6815
+ 5 25724
+ 599 24803
+ 17 25726
= 25727 25
= 25726 1
+ 1 15318
+ 5 1193
= 25731 8
spec 11786 127 11787
refl 25730
law 25734
subst 25732 15318 15348 25733 25735
+ 606 8
+ 5 4012
= 25737 25738
all 25739
spec 34 282 2750
spec 25740 1 25741
spec 11673 127 25742
subst 25729 25730 25721 25736 25743
refl 25725
law 25745
subst 25728 25724 25721 25744 25746
+ 25452 1
+ 17 3856
= 25748 25749
spec 19869 282 19870
spec 25750 6815 25751
subst 25720 25725 25722 25747 25752
subst 25720 25722 25713 25723 25753
+ 25450 128
+ 25452 12060
= 25756 25748
refl 25755
law 25758
subst 25757 128 6815 24875 25759
+ 1 12060
= 25715 25761
refl 25714
law 25763
subst 25762 562 25450 25552 25764
subst 25717 25755 25718 25760 25765
subst 25717 25718 25713 25754 25766
subst 25716 25714 25713 25767 25764
+ 15348 13
+ 142 599
+ 25770 12124
= 25771 1
+ 1 25450
+ 127 25773
+ 5 25452
+ 142 25775
= 25776 1
+ 127 25450
+ 1 25778
+ 142 25452
+ 5 25780
= 25781 8
+ 142 25
= 25783 25364
spec 20345 5 20346
spec 25784 282 25785
refl 25779
law 25787
subst 25782 25778 25712 25786 25788
spec 15357 25450 20353
subst 25777 25779 25713 25789 25790
+ 282 13
+ 127 25792
+ 599 12124
+ 142 25794
= 25795 143
= 25794 1
+ 1 562
+ 5 19760
= 25799 8
refl 25798
law 25801
subst 25800 562 25450 25552 25802
spec 11673 5 25742
subst 25797 25798 25773 25803 25804
refl 25793
law 25806
subst 25796 25792 25773 25805 25807
+ 25770 1
+ 142 3856
= 25809 25810
= 12184 20342
all 25812
spec 23 127 2750
spec 25813 282 25814
spec 25811 13 25815
subst 25772 25793 25774 25808 25816
subst 25772 25774 25713 25791 25817
+ 15348 8
+ 25770 18
= 25820 25809
refl 25819
law 25822
subst 25821 8 13 12146 25823
+ 1 18
= 25707 25825
refl 25704
law 25827
subst 25826 15318 15348 25733 25828
subst 25711 25819 25769 25824 25829
subst 25711 25769 25713 25818 25830
subst 25711 25713 25714 25768 25831
subst 25710 128 17 25441 25832
subst 25708 562 142 25431 25833
mp 25705 25706 25834
intro 25835
mp 25703 2750 25836
intro 25837
gen 25838
mp 131 2750 25839
intro 25840
dne 25841
mp 25698 2750 25842
intro 25843
gen 25844
mp 146 2750 25845
intro 25846
dne 25847
intro 25848
intro 25849
gen 25850
gen 25851
gen 25852
gen 25853
mp 160 25693 25854
intro 25855
= 15355 17
spec 10544 8 2750
+ 282 18
= 25859 1
= 25859 13
= 1 17527
subst 25862 12060 127 2750 17653
subst 1437 127 12060 25863 3760
+ 1 24803
+ 17527 5
= 1 25866
= 25866 1
+ 17816 5
= 25869 1
+ 5 6043
spec 32 142 20205
+ 17 562
= 25873 25
spec 11429 1 11430
refl 15356
law 25876
subst 25874 143 6043 25875 25877
+ 17816 1
+ 17 1307
= 25879 25880
spec 19869 142 19870
spec 25881 1 25882
subst 25870 15356 25871 25878 25883
subst 25870 25871 25865 25872 25884
= 25866 13
spec 11429 5 11430
refl 12177
law 25888
subst 25886 12060 24803 25887 25889
subst 25868 25385 25865 25885 25890
subst 25867 12177 25865 25891 25889
+ 142 13
+ 282 12124
= 25894 1
+ 5 17527
= 25896 8
refl 25761
law 25898
subst 25897 12060 24803 25887 25899
spec 11674 1 11675
spec 20344 5 25901
subst 25895 25761 25865 25900 25902
= 25859 1307
refl 15355
law 25905
subst 25904 8 13 12146 25906
subst 25860 25893 25865 25903 25907
subst 25860 25865 12177 25892 25908
subst 25861 12060 127 25864 25909
subst 25860 128 17 25441 25910
mp 25857 25858 25911
intro 25912
mp 10546 2750 25913
intro 25914
gen 25915
mp 131 2750 25916
intro 25917
dne 25918
mp 6477 2750 25919
intro 25920
gen 25921
mp 131 2750 25922
intro 25923
dne 25924
intro 25925
intro 25926
gen 25927
gen 25928
gen 25929
mp 141 25856 25930
intro 25931
= 5670 1
spec 121 0 2750
= 6821 1
subst 25935 5 1 2750 7481
mp 25933 25934 25936
intro 25937
intro 25938
gen 25939
gen 25940
mp 126 25932 25941
intro 25942
= 5662 208
spec 115 51 2750
= 1 6
subst 25946 208 319 5692 25183
subst 5667 319 208 25947 5664
mp 25944 25945 25948
intro 25949
gen 25950
mp 118 25943 25951
intro 25952
spec 110 1 2750
mp 3 25954 10245
intro 25955
gen 25956
mp 113 25953 25957
intro 25958
= 5668 1
spec 105 0 2750
mp 25960 25961 5674
intro 25962
gen 25963
mp 108 25959 25964
intro 25965
= 13369 0
spec 100 0 2750
mul0 1
law 25969
mp 25967 25968 25970
intro 25971
gen 25972
mp 103 25966 25973
intro 25974
spec 95 1 2750
mp 56 25976 5685
intro 25977
gen 25978
mp 98 25975 25979
intro 25980
spec 90 51 2750
mp 53 25982 7125
intro 25983
gen 25984
mp 93 25981 25985
intro 25986
* 69 208
* 17 236
= 25988 25989
imp 84 25990
all 25991
* 59 0
* 5 13369
= 25993 25994
ind 84
* 69 0
= 25997 1
= 6605 70
= 1 6643
refl 13369
law 26001
subst 26000 13369 0 25970 26002
refl 6643
law 26004
subst 25999 0 13369 26003 26005
= 1 6605
subst 26007 6643 0 6653 26005
subst 3201 6643 25994 26006 26008
mul0 59
law 26010
subst 25998 0 25994 26009 26011
mp 25995 25996 26012
* 436 6
= 26014 1
+ 82 69
* 436 5
+ 26017 436
= 26018 1
+ 83 69
+ 22974 436
= 26021 1
+ 59 5
* 17 26023
+ 69 17
* 127 26025
= 26026 341
= 1 24778
mulS 5 1
law 26029
refl 236
law 26031
subst 26028 236 26023 26030 26032
refl 26024
law 26034
subst 26027 26023 236 26033 26035
= 1 26026
* 127 1723
+ 22974 341
= 26038 26039
spec 20754 59 20755
spec 26040 5 26041
subst 26037 26024 26020 26042 26035
subst 26022 26024 25989 26036 26043
= 26018 22157
refl 26016
law 26046
subst 26045 82 83 2750 26047
subst 26019 26020 25989 26044 26048
mulS 69 1
law 26050
subst 26015 26016 25989 26049 26051
intro 26052
gen 26053
mp 25992 26013 26054
gen 26055
gen 26056
mp 87 25987 26057
intro 26058
* 12156 5
= 26060 1
* 1 18
* 5 12156
= 26063 1
+ 5647 64
+ 2207 2593
= 26066 1
+ 70 64
+ 163 2593
= 26069 5696
spec 66 1 2750
spec 65 5 26071
refl 26068
law 26073
subst 26070 64 59 26072 26074
= 26066 24851
spec 65 17 26071
refl 26065
law 26078
subst 26076 5647 70 26077 26079
subst 26067 26068 77 26075 26080
* 5 128
+ 2207 59
= 26082 26083
spec 73 17 7138
spec 26084 5 26085
subst 26064 26065 77 26081 26086
* 12156 1
* 1 12156
= 26088 26089
spec 66 18 2750
spec 26090 1 26091
subst 26061 26062 77 26087 26092
gen 26093
gen 26094
gen 26095
mp 81 26059 26096
intro 26097
* 17 24976
+ 69 235
= 26099 26100
imp 72 26101
all 26102
* 5 5668
+ 59 6643
= 26104 26105
ind 72
* 17 5670
= 26108 1
= 69 1
+ 59 0
+ 69 0
= 26112 1723
refl 26111
law 26114
subst 26113 0 6643 26008 26115
= 1 26112
add0 59
law 26118
subst 26117 26111 59 26119 26115
subst 26110 26111 26105 26116 26120
= 26108 70
refl 26104
law 26123
subst 26122 5668 1 5674 26124
subst 26109 59 26105 26121 26125
mp 26106 26107 26126
* 127 24991
= 26128 1
* 17 9
* 127 24989
= 26131 1
+ 68 17
* 127 18
+ 26134 127
= 26135 1
+ 71 17
+ 436 163
+ 26138 127
= 26139 1
+ 70 17
+ 69 26141
+ 163 127
+ 436 26143
= 26144 1921
mulS 17 1
law 26146
subst 24699 235 26141 26147 24701
refl 26142
law 26149
subst 26145 26141 235 26148 26150
+ 26138 1
+ 436 5696
= 26152 26153
+ 10296 1
+ 1951 8
= 26155 26156
all 26157
spec 23 69 2750
spec 26158 70 26159
spec 26154 17 26160
subst 26140 26142 26100 26151 26161
= 26135 6815
refl 26133
law 26164
subst 26163 68 71 2750 26165
subst 26136 26137 26100 26162 26166
mulS 17 8
law 26168
subst 26132 26133 26100 26167 26169
= 26128 341
refl 26099
law 26172
subst 26171 24976 9 24994 26173
subst 26129 26130 26100 26170 26174
intro 26175
gen 26176
mp 26103 26127 26177
gen 26178
gen 26179
mp 75 26098 26180
intro 26181
= 236 23826
imp 65 26183
all 26184
= 13369 48
ind 65
= 6643 1
subst 13186 48 0 13185 13188
subst 26188 0 48 26189 25970
mp 26186 26187 26190
= 24778 1
= 26025 1
+ 64 5
* 6 17
= 1 26195
spec 62 1 2750
spec 61 5 26197
refl 23826
law 26199
subst 26196 23826 26194 26198 26200
= 26025 42
refl 26023
law 26203
subst 26202 59 64 2750 26204
subst 26193 26194 23826 26201 26205
subst 26192 26023 23826 26206 26030
intro 26207
gen 26208
mp 26185 26191 26209
gen 26210
mp 67 26182 26211
intro 26212
* 6 208
+ 236 208
= 26214 26215
imp 61 26216
all 26217
+ 13369 0
= 23944 26219
ind 61
= 23948 1
+ 6643 0
= 1 26223
add0 13369
law 26225
refl 26219
law 26227
subst 26224 26219 13369 26226 26228
subst 3201 13369 26219 26229 26003
subst 26222 0 26219 26230 23952
mp 26220 26221 26231
* 183 6
= 26233 1
+ 10567 183
= 26235 1
+ 60 6
+ 69 5
+ 26238 183
= 26239 1
+ 60 5
s 26241
+ 26238 17
s 26243
= 26244 1
+ 26023 1
s 26246
+ 26025 5
s 26248
= 26249 1
+ 26023 208
+ 26025 6
= 26252 25207
refl 26251
law 26254
subst 26253 26023 236 26033 26255
= 1 26252
addS 26023 1
law 26258
subst 26257 26251 26247 26259 26255
subst 26250 26251 26215 26256 26260
= 26244 208
+ 26238 1
+ 1723 5
= 26263 26264
+ 532 1
+ 1921 5
= 26266 26267
all 26268
spec 29 59 2750
spec 26269 1 26270
spec 26265 5 26271
refl 26242
law 26273
subst 26262 26241 26246 26272 26274
subst 26245 26247 26215 26261 26275
addS 60 5
law 26277
subst 26240 26242 26215 26276 26278
= 26235 25210
subst 26280 58 60 2750 24072
subst 26236 26237 26215 26279 26281
mulS 6 1
law 26283
subst 26234 24070 26215 26282 26284
intro 26285
gen 26286
mp 26218 26232 26287
gen 26288
mp 63 26213 26289
intro 26290
* 51 208
= 26292 208
imp 56 26293
all 26294
* 51 0
= 26296 0
ind 56
mul0 51
law 26299
mp 26297 26298 26300
* 51 6
= 26302 1
+ 55 51
+ 248 51
= 26305 1
+ 55 0
s 26307
+ 248 0
s 26309
= 26310 1
subst 5684 55 1 2750 5687
= 26310 208
add0 55
law 26314
refl 26308
law 26316
subst 26313 26307 55 26315 26317
subst 26311 5651 208 26312 26318
addS 55 0
law 26320
subst 26306 26308 208 26319 26321
mulS 51 1
law 26323
subst 26303 26304 208 26322 26324
intro 26325
gen 26326
mp 26295 26301 26327
mp 57 26291 26328
intro 26329
= 2232 1
+ 13369 1
+ 6643 5
= 26333 1
= 26333 13
refl 26332
law 26336
subst 26335 13369 0 25970 26337
subst 26334 2 1 10245 26338
mulS 1 0
law 26340
subst 26331 26332 1 26339 26341
gen 26342
mp 54 26330 26343
intro 26344
* 0 208
= 26346 0
imp 49 26347
all 26348
* 0 0
= 26350 0
ind 49
mul0 0
law 26353
mp 26351 26352 26354
= 7461 1
+ 48 0
+ 10247 0
= 26358 1
add0 48
law 26360
subst 26359 48 0 2750 26361
mulS 0 1
law 26363
subst 26356 26357 0 26362 26364
intro 26365
gen 26366
mp 26349 26355 26367
mp 50 26345 26368
intro 26369
= 128 25
imp 26371 15646
= 143 8
imp 26373 10315
all 26374
spec 40 17 2750
spec 26375 5 26376
spec 26372 1 26377
= 150 1
= 11682 1
spec 14 5 5663
subst 26380 13 8 26381 2750
subst 26379 42 8 26382 11717
mp 36 26378 26383
intro 26384
gen 26385
gen 26386
gen 26387
mp 47 26370 26388
intro 26389
+ 17 208
= 26391 24976
imp 26392 37
imp 38 26393
all 26394
= 5670 5668
imp 26396 119
ind 38
subst 25935 5668 1 5674 2750
subst 1967 5670 1 26399 25222
intro 26400
mp 26397 26398 26401
= 25258 9
inj 25 8
law 26404
+ 127 6
= 26406 1
subst 26407 24976 9 24994 2750
= 1 26406
addS 17 1
law 26410
refl 26391
law 26412
subst 26409 26391 25258 26411 26413
subst 25261 26391 9 26408 26414
mp 26403 26405 26415
mp 36 2750 26416
intro 26417
intro 26418
gen 26419
mp 26395 26402 26420
gen 26421
gen 26422
mp 41 26390 26423
intro 26424
+ 127 18
= 26426 1
+ 12156 5
= 26428 1
+ 12124 1
+ 12234 1
= 26431 20607
spec 19869 17 19870
spec 26432 1 26433
= 26428 13
spec 6816 5 6817
refl 19
law 26437
subst 26435 18 12124 26436 26438
subst 26429 26430 31 26434 26439
= 1 26428
+ 12156 1
= 26442 20606
spec 15374 5 15375
spec 26443 1 26444
subst 26441 19 20 26445 26438
subst 26427 19 31 26440 26446
gen 26447
gen 26448
gen 26449
mp 35 26425 26450
intro 26451
+ 17 13
+ 150 17
= 1 26454
spec 15374 1 15375
spec 19868 5 26456
refl 26
law 26458
subst 26455 26 26453 26457 26459
= 26426 128
refl 20
law 26462
subst 26461 8 13 12146 26463
subst 26427 26453 26 26460 26464
subst 26429 20 26 26465 26445
gen 26466
gen 26467
gen 26468
mp 30 26452 26469
intro 26470
+ 18 208
+ 17 24976
= 26472 26473
imp 21 26474
all 26475
+ 8 0
+ 5 5668
= 26477 26478
ind 21
+ 18 0
= 26481 1
= 18 25
= 1 5670
refl 5668
law 26485
subst 26484 5668 1 5674 26486
refl 8
law 26488
subst 26483 1 5668 26487 26489
add0 8
law 26491
subst 26482 8 26478 26490 26492
mp 26479 26480 26493
+ 12156 6
= 26495 1
s 19
s 26428
= 26498 1
s 20
s 26426
= 26501 1
+ 17 9
+ 127 24989
= 26504 128
refl 26503
law 26506
subst 26505 9 24976 24997 26507
= 1 26504
addS 17 8
law 26510
subst 26509 26503 26500 26511 26507
subst 26502 26503 26473 26508 26512
= 26498 208
refl 26497
law 26515
subst 26514 19 20 2750 26516
subst 26499 26500 26473 26513 26517
addS 18 1
law 26519
subst 26496 26497 26473 26518 26520
intro 26521
gen 26522
mp 26476 26494 26523
gen 26524
gen 26525
mp 24 26471 26526
intro 26527
= 24976 22340
imp 14 26529
all 26530
= 5668 2
ind 14
= 1 12178
refl 2
law 26535
subst 26534 2 1 10245 26536
subst 25933 1 2 26537 5674
mp 26532 26533 26538
s 13
= 1 22343
spec 11 1 2750
spec 10 5 26542
subst 26541 22340 26540 26543 22373
= 24989 208
refl 9
law 26546
subst 26545 8 13 2750 26547
subst 24990 26540 22340 26544 26548
subst 25218 9 22340 26549 24994
intro 26550
gen 26551
mp 26531 26539 26552
gen 26553
mp 16 26528 26554
intro 26555
+ 6 208
s 24976
= 26557 26558
imp 10 26559
all 26560
+ 208 0
= 26562 5669
ind 10
+ 6 0
= 26565 1
subst 25161 1 5668 26487 25183
add0 208
law 26568
subst 26566 208 5669 26567 26569
mp 26563 26564 26570
+ 183 6
= 26572 1
s 7
s 22346
= 26575 1
s 9
s 24989
= 26578 208
refl 26577
law 26580
subst 26579 9 24976 24997 26581
= 26575 208
refl 26574
law 26584
subst 26583 7 9 2750 26585
subst 26576 26577 26558 26582 26586
addS 6 1
law 26588
subst 26573 26574 26558 26587 26589
intro 26590
gen 26591
mp 26561 26571 26592
gen 26593
mp 12 26556 26594
intro 26595
+ 0 208
= 26597 208
imp 3 26598
all 26599
+ 0 0
= 26601 0
ind 3
add0 0
law 26604
mp 26602 26603 26605
+ 0 6
= 26607 1
s 2
s 12178
= 26610 208
refl 26609
law 26612
subst 26611 2 1 2750 26613
addS 0 1
law 26615
subst 26608 26609 208 26614 26616
intro 26617
gen 26618
mp 26600 26606 26619
mp 4 26596 26620"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 13
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 13
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 6
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 9
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 10
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 4
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 9
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 3
theorem result18 : part18.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part18.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part9.rest 9 result10
    (link Peanis.Theory.pa target part10.rest 13 result11
    (link Peanis.Theory.pa target part11.rest 13 result12
    (link Peanis.Theory.pa target part12.rest 6 result13
    (link Peanis.Theory.pa target part13.rest 9 result14
    (link Peanis.Theory.pa target part14.rest 10 result15
    (link Peanis.Theory.pa target part15.rest 4 result16
    (link Peanis.Theory.pa target part16.rest 9 result17
    (link Peanis.Theory.pa target part17.rest 3 result18 bodyOk)))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n1 : Nat, ((((∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = (n3 * (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False))) → (((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (∀ n3 : Nat, (((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n2) → False)) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n0 = n3))))) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n1 : Nat, ((((∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = (n3 * (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False))) → (((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (∀ n3 : Nat, (((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n2) → False)) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n0 = n3))))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)))))))))))))) → (∃ n1 : Nat, ((∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, ((n3 + n4) = n0)) ∧ (∃ n4 : Nat, (((Nat.succ n0) + n4) = (n3 * (Nat.succ (Nat.succ 0)))))))))))) → (∃ n3 : Nat, ((n1 + n3) = n2)))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n2)) ∧ ((∃ n4 : Nat, ((n2 * n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) → ((∃ n5 : Nat, ((n4 * n5) = n0)) → False)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (n0 = n3))))))))) ∧ ((∃ n1 : Nat, ((∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, ((n3 + n4) = n0)) ∧ (∃ n4 : Nat, (((Nat.succ n0) + n4) = (n3 * (Nat.succ (Nat.succ 0)))))))))))) → (∃ n3 : Nat, ((n1 + n3) = n2)))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n2)) ∧ ((∃ n4 : Nat, ((n2 * n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) → ((∃ n5 : Nat, ((n4 * n5) = n0)) → False)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (n0 = n3)))))))) → (∃ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0))))))))))))))))) :=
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
