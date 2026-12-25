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
  peanis_table% "v n0
z
= 0 1
bot
imp 2 3
s 1
s 5
+ 6 0
v n1
* 5 8
s 9
= 7 10
imp 11 3
all 12
imp 13 3
v n2
* 0 10
+ 16 5
= 15 17
imp 18 3
all 19
imp 20 3
imp 21 3
imp 14 22
imp 23 3
s 15
+ 25 0
v n6
= 26 27
imp 28 3
all 29
imp 30 3
s 8
+ 32 0
v n3
* 25 34
s 35
= 33 36
imp 37 3
all 38
imp 39 3
v n4
* 0 36
+ 42 8
= 41 43
imp 44 3
all 45
imp 46 3
imp 47 3
imp 40 48
imp 49 3
v n7
* 8 51
s 52
+ 53 0
s 25
* 55 34
s 56
= 54 57
imp 58 3
all 59
imp 60 3
* 0 57
+ 62 52
= 41 63
imp 64 3
all 65
imp 66 3
imp 67 3
imp 61 68
imp 69 3
imp 50 70
imp 31 71
all 72
all 73
s 34
+ 75 0
s 41
* 77 8
s 78
= 76 79
imp 80 3
all 81
imp 82 3
* 0 79
+ 84 34
= 15 85
imp 86 3
all 87
imp 88 3
imp 89 3
imp 83 90
imp 91 3
imp 92 3
imp 74 93
imp 94 3
imp 95 3
imp 24 96
imp 97 3
imp 98 3
all 99
imp 100 3
imp 101 3
all 102
imp 103 3
+ 8 0
= 105 15
imp 106 3
all 107
imp 108 3
= 105 34
imp 110 3
all 111
imp 112 3
= 7 15
imp 114 3
all 115
imp 116 3
* 8 0
= 118 34
imp 119 3
all 120
imp 121 3
= 0 5
imp 123 3
= 0 15
imp 124 125
imp 122 126
all 127
imp 128 3
imp 117 129
imp 130 3
+ 5 0
= 132 8
imp 133 3
all 134
imp 135 3
v n5
= 26 137
imp 138 3
all 139
imp 140 3
* 8 27
s 142
+ 143 0
= 144 57
imp 145 3
all 146
imp 147 3
+ 62 142
= 41 149
imp 150 3
all 151
imp 152 3
imp 153 3
imp 148 154
imp 155 3
imp 50 156
imp 141 157
all 158
all 159
s 137
+ 161 0
* 75 8
s 163
= 162 164
imp 165 3
all 166
imp 167 3
* 0 164
+ 169 137
= 15 170
imp 171 3
all 172
imp 173 3
imp 174 3
imp 168 175
imp 176 3
imp 177 3
imp 160 178
imp 179 3
imp 180 3
imp 24 181
imp 182 3
imp 183 3
all 184
imp 185 3
imp 186 3
all 187
imp 188 3
imp 189 3
imp 136 190
imp 191 3
imp 192 3
imp 131 193
imp 194 3
imp 195 3
imp 113 196
imp 197 3
imp 198 3
all 199
imp 200 3
imp 201 3
imp 109 202
imp 203 3
imp 204 3
all 205
imp 206 3
imp 104 207
all 208
= 105 41
imp 210 3
all 211
imp 212 3
s 27
+ 214 0
= 215 164
imp 216 3
all 217
imp 218 3
+ 169 27
= 15 220
imp 221 3
all 222
imp 223 3
imp 224 3
imp 219 225
imp 226 3
imp 227 3
imp 160 228
imp 229 3
imp 230 3
imp 24 231
imp 232 3
imp 233 3
all 234
imp 235 3
imp 236 3
all 237
imp 238 3
imp 239 3
imp 136 240
imp 241 3
imp 242 3
imp 131 243
imp 244 3
imp 245 3
imp 213 246
imp 247 3
imp 248 3
all 249
imp 250 3
imp 251 3
imp 113 252
imp 253 3
imp 254 3
all 255
imp 256 3
imp 209 257
imp 257 209
imp 259 3
imp 258 260
imp 261 3
imp 4 262
all 263
all 264"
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
= 70 5
imp 924 89
all 925
imp 926 89
imp 207 123
imp 927 928
all 929
all 930
= 48 5
imp 932 89
all 933
imp 934 89
imp 935 206
all 936
imp 371 119
imp 927 938
all 939
all 940
= 59 51
imp 942 89
all 943
imp 944 89
= 1 51
imp 945 946
all 947
* 5 599
s 949
+ 950 1
= 951 288
imp 952 89
all 953
imp 954 89
+ 293 949
= 142 956
imp 957 89
all 958
imp 959 89
imp 960 89
imp 955 961
imp 962 89
imp 281 963
imp 266 964
all 965
all 966
= 752 249
imp 968 89
all 969
imp 970 89
+ 254 127
= 17 972
imp 973 89
all 974
imp 975 89
imp 976 89
imp 971 977
imp 978 89
imp 979 89
imp 967 980
imp 981 89
imp 982 89
imp 262 983
imp 984 89
imp 985 89
all 986
imp 987 89
imp 988 89
all 989
imp 990 89
imp 991 946
all 992
all 993
= 247 5
imp 995 89
all 996
imp 997 89
imp 946 89
= 1 5
imp 999 1000
imp 371 1001
all 1002
imp 1003 89
imp 998 1004
imp 1005 89
imp 1006 89
imp 1000 89
imp 1008 89
imp 999 1009
imp 1010 89
imp 1011 89
imp 371 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
imp 1007 1017
imp 998 1018
all 1019
= 5 0
imp 1021 89
imp 207 1022
imp 927 1023
all 1024
all 1025
imp 466 89
imp 998 1027
imp 1028 89
imp 1029 89
imp 371 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
imp 1007 1035
imp 998 1036
all 1037
= 341 5
imp 1039 89
all 1040
imp 1041 89
imp 927 1042
imp 345 1043
all 1044
all 1045
all 1046
* 0 0
+ 1048 1
= 1049 0
imp 1050 89
all 1051
imp 1052 89
* 51 51
= 319 1054
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
imp 1053 1059
imp 1060 89
imp 201 89
imp 1062 219
all 1063
all 1064
s 427
+ 1066 1
* 6 6
= 1067 1068
imp 1069 89
all 1070
imp 1071 89
all 1072
+ 427 1
= 1074 427
imp 1075 89
all 1076
imp 1077 89
imp 1072 89
imp 1078 1079
imp 1080 89
all 1081
= 1074 17
imp 1083 89
all 1084
imp 1085 89
= 184 1068
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
imp 1086 1091
imp 1092 89
= 1074 386
imp 1094 89
all 1095
imp 1096 89
s 386
+ 1098 1
= 1099 1068
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
imp 1097 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1093 1109
all 1110
all 1111
imp 1093 89
all 1113
imp 1114 89
all 1115
= 5 51
imp 1117 89
imp 202 1007
imp 1118 1119
imp 927 1120
all 1121
all 1122
= 247 17
imp 1124 89
all 1125
imp 1126 89
imp 201 1007
imp 1127 1128
imp 927 1129
all 1130
all 1131
= 649 127
imp 1133 89
all 1134
imp 1135 89
s 161
+ 1137 1
= 1138 163
imp 1139 89
all 1140
imp 1141 89
imp 123 1142
imp 328 1143
imp 1136 1144
all 1145
all 1146
all 1147
all 1148
= 7 427
imp 1150 89
all 1151
imp 1152 89
imp 998 1153
all 1154
imp 1093 466
imp 1127 1156
all 1157
all 1158
all 1156
imp 998 1160
all 1161
* 17 17
+ 1163 1
= 1164 127
imp 1165 89
all 1166
imp 1167 89
= 1074 127
imp 1169 89
all 1170
imp 1171 89
= 752 1068
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
imp 1172 1177
imp 1178 89
imp 1179 123
imp 1168 1180
all 1181
all 1182
all 1183
all 1180
imp 371 89
imp 1185 1186
imp 998 1187
all 1188
imp 1189 89
imp 998 1190
imp 1191 89
imp 1006 1192
imp 1192 1006
imp 1194 89
imp 1193 1195
imp 1196 89
all 1197
imp 503 89
imp 219 1199
imp 998 1200
all 1201
= 1 17
imp 999 1203
imp 503 1204
all 1205
imp 1206 89
imp 1127 1207
imp 1208 89
imp 1202 1209
imp 1090 1210
imp 1127 1211
all 1212
all 1213
= 247 246
imp 1215 89
all 1216
imp 1217 89
= 59 246
imp 1219 89
all 1220
imp 1221 89
= 1 246
imp 999 1223
imp 1222 1224
all 1225
imp 1226 89
imp 1218 1227
imp 1228 89
imp 1006 1186
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
imp 999 1234
all 1235
imp 927 119
imp 119 927
imp 1238 89
imp 1237 1239
imp 1240 89
imp 1006 1241
imp 1209 1242
all 1243
all 1244
imp 231 89
all 1246
imp 1247 89
imp 1248 206
all 1249
imp 371 371
imp 102 1251
all 1252
imp 1253 89
imp 92 1254
imp 1255 89
imp 1256 89
imp 102 1257
imp 1258 89
all 1259
+ 69 1
= 1261 127
imp 1262 89
imp 510 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
imp 1268 89
all 1269
imp 1270 89
imp 332 1271
all 1272
all 1273
= 17 0
= 1 127
imp 1275 1276
+ 341 5
= 1278 142
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
imp 510 1283
imp 1284 89
imp 580 1285
imp 1286 89
imp 1277 1287
imp 1288 89
imp 1265 1289
all 1290
all 1291
all 1292
all 1293
imp 1021 1203
+ 70 5
= 1296 127
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
imp 466 1301
imp 1302 89
imp 328 1303
imp 1304 89
imp 1295 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
all 1310
all 1311
imp 503 371
imp 584 1313
all 1314
imp 1315 89
imp 371 1316
imp 1317 89
imp 1318 89
imp 503 1319
imp 1320 89
imp 584 371
imp 503 1322
all 1323
imp 1324 89
imp 503 1325
imp 1326 89
imp 1327 89
imp 371 1328
imp 1329 89
imp 1321 1330
all 1331
all 1332
all 1333
= 341 18
imp 1335 89
all 1336
imp 1337 89
imp 1338 1042
imp 345 1339
all 1340
all 1341
all 1342
imp 1338 345
imp 1042 1344
all 1345
all 1346
all 1347
+ 17 163
+ 0 341
= 1349 1350
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1357 927
all 1358
all 1359
* 282 5
+ 142 1361
* 282 1
+ 127 1363
= 1362 1364
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
+ 127 1361
+ 17 1363
= 1372 1373
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
= 1362 1373
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
imp 1380 1387
imp 1371 1388
all 1389
all 1390
all 1391
all 1392
* 142 5
+ 127 1394
* 142 1
+ 17 1396
= 1395 1397
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
+ 17 1394
+ 127 1396
= 1405 1406
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
imp 1404 1413
all 1414
all 1415
all 1416
= 1396 127
imp 1418 89
all 1419
imp 1420 89
imp 1404 1380
imp 1421 1422
all 1423
all 1424
all 1425
all 1426
imp 927 1357
all 1428
all 1429
imp 455 371
imp 584 1431
all 1432
imp 1433 89
imp 584 1434
imp 1435 89
imp 1436 89
imp 503 1437
imp 1438 89
imp 503 1431
all 1440
imp 1441 89
imp 584 1442
imp 1443 89
imp 1444 89
imp 371 1445
imp 1446 89
imp 1439 1447
imp 1371 1448
all 1449
all 1450
all 1451
all 1452
imp 1275 1021
= 7 142
imp 1455 89
all 1456
imp 1457 89
+ 436 1
= 1459 142
imp 1460 89
imp 1458 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
imp 580 1466
imp 1467 89
imp 1454 1468
imp 1469 89
imp 1265 1470
all 1471
all 1472
all 1473
all 1474
imp 1021 206
imp 328 1268
imp 1477 89
imp 1476 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
all 1483
all 1484
= 752 282
imp 1486 89
all 1487
imp 1488 89
* 142 127
+ 1490 17
= 1491 282
imp 1492 89
imp 1489 1493
imp 1494 89
= 7 282
imp 1496 89
all 1497
imp 1498 89
+ 1394 1
= 1500 282
imp 1501 89
imp 1499 1502
imp 1503 89
= 127 5
= 17 1
imp 1506 89
imp 1505 1507
imp 1508 89
imp 1504 1509
imp 1495 1510
all 1511
all 1512
all 1513
all 1514
all 1515
all 1516
imp 1289 1265
imp 1470 1518
imp 580 1519
all 1520
all 1521
all 1522
all 1523
imp 1289 1262
imp 1470 1525
all 1526
all 1527
all 1528
all 1529
+ 142 341
= 1349 1531
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1307 1538
all 1539
all 1540
all 1541
= 127 0
= 5 17
imp 1543 1544
= 184 142
imp 1546 89
all 1547
imp 1548 89
+ 1396 17
= 1550 127
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
imp 1549 1555
imp 1556 89
imp 447 1557
imp 1558 89
imp 1545 1559
imp 1560 89
imp 455 1322
all 1562
imp 1563 89
imp 503 1564
imp 1565 89
imp 1566 89
imp 584 1567
imp 1568 89
imp 1447 1569
imp 1561 1570
all 1571
all 1572
all 1573
all 1574
imp 1321 89
all 1576
imp 1577 89
imp 462 1578
all 1579
all 1580
all 1581
all 1578
all 1583
* 436 1
= 1585 163
imp 1586 89
all 1587
imp 1588 89
imp 927 1589
all 1590
all 1591
all 1592
imp 1275 89
imp 1589 927
imp 1594 1595
all 1596
all 1597
all 1598
= 341 282
imp 1600 89
all 1601
imp 1602 89
= 341 142
imp 1604 89
all 1605
imp 1606 89
= 59 599
imp 1608 89
all 1609
imp 1610 89
imp 455 584
imp 1611 1612
all 1613
imp 1614 89
imp 1607 1615
imp 1616 89
imp 1617 89
imp 1603 1618
imp 1619 89
* 17 282
= 59 1621
imp 1622 89
all 1623
imp 1624 89
* 17 142
= 59 1626
imp 1627 89
all 1628
imp 1629 89
* 17 127
= 59 1631
imp 1632 89
all 1633
imp 1634 89
imp 1630 1635
imp 1625 1636
imp 1620 1637
all 1638
all 1639
all 1640
all 1641
all 1642
all 1238
all 1644
imp 371 946
imp 503 1646
all 1647
= 55 17
imp 1649 89
all 1650
imp 1651 89
imp 371 945
imp 503 1653
all 1654
imp 1655 89
imp 97 1656
imp 1657 89
imp 1658 89
imp 1652 1659
imp 1660 89
imp 1648 1661
all 1662
all 1663
imp 503 946
imp 371 1665
all 1666
= 59 436
imp 1668 89
all 1669
imp 1670 89
imp 1671 503
imp 503 1671
imp 1673 89
imp 1672 1674
imp 1675 89
imp 1667 1676
all 1677
all 1678
all 1679
imp 584 946
imp 371 1681
all 1682
imp 1671 371
imp 371 1671
imp 1685 89
imp 1684 1686
imp 1687 89
imp 1683 1688
all 1689
all 1690
all 1691
= 247 127
imp 1693 89
all 1694
imp 1695 89
imp 999 1276
imp 584 1697
all 1698
imp 1699 89
imp 1696 1700
imp 1701 89
imp 345 89
imp 1703 1042
imp 349 1704
imp 1704 349
imp 1706 89
imp 1705 1707
imp 1708 89
imp 1702 1709
all 1710
all 1711
all 1712
= 752 889
imp 1714 89
all 1715
imp 1716 89
+ 894 127
= 17 1718
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
imp 1717 1723
imp 1724 89
imp 1725 89
imp 883 1726
imp 1727 89
imp 1728 89
imp 262 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
= 184 606
imp 1738 89
all 1739
imp 1740 89
* 5 777
s 1742
+ 1743 1
= 1744 288
imp 1745 89
all 1746
imp 1747 89
+ 293 1742
= 142 1749
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
imp 1748 1754
imp 1755 89
imp 281 1756
imp 1741 1757
all 1758
all 1759
* 650 5
s 1761
= 752 1762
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
imp 262 1779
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
= 649 1762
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
imp 262 1815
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
s 606
= 184 1830
imp 1831 89
all 1832
imp 1833 89
imp 1834 1757
all 1835
all 1836
s 650
* 1838 5
s 1839
= 752 1840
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
imp 262 1857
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
= 1396 5
imp 1874 89
all 1875
imp 1876 89
imp 1877 1421
imp 875 1878
all 1879
all 1880
imp 1209 1881
all 1882
all 1883
v n10
* 5 1885
s 1886
+ 1887 1
= 1888 288
imp 1889 89
all 1890
imp 1891 89
+ 293 1886
= 142 1893
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
imp 1892 1898
imp 1899 89
imp 281 1900
imp 770 1901
all 1902
all 1903
imp 1904 864
imp 1905 89
imp 1906 89
imp 262 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
= 127 1
imp 1915 1916
all 1917
imp 1918 89
imp 451 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 927 1924
imp 1787 1925
all 1926
all 1927
all 1928
imp 1006 1929
all 1930
* 5 810
s 1932
+ 1933 1
= 1934 288
imp 1935 89
all 1936
imp 1937 89
+ 293 1932
= 142 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1938 1944
imp 1945 89
imp 281 1946
imp 770 1947
all 1948
all 1949
imp 1950 864
imp 1951 89
imp 1952 89
imp 262 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
+ 777 599
= 184 1962
imp 1963 89
all 1964
imp 1965 89
imp 1966 1947
all 1967
all 1968
* 282 127
s 1970
+ 1971 1
+ 599 142
s 1973
* 1974 5
s 1975
= 1972 1976
imp 1977 89
all 1978
imp 1979 89
* 1 1976
+ 1981 1970
= 17 1982
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
imp 1980 1987
imp 1988 89
imp 1989 89
imp 1969 1990
imp 1991 89
imp 1992 89
imp 262 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 1961 2001
all 2002
all 2003
imp 875 2004
all 2005
all 2006
all 2007
= 184 777
imp 2009 89
all 2010
imp 2011 89
imp 2012 1947
all 2013
all 2014
* 876 5
s 2016
= 649 2017
imp 2018 89
all 2019
imp 2020 89
* 1 2017
+ 2022 142
= 17 2023
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
imp 2021 2028
imp 2029 89
imp 2030 89
imp 2015 2031
imp 2032 89
imp 2033 89
imp 262 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 1741 1947
all 2043
all 2044
imp 2045 1776
imp 2046 89
imp 2047 89
imp 262 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
imp 2056 927
imp 2042 2057
imp 147 2058
all 2059
all 2060
all 2061
all 2062
all 2063
imp 1787 927
all 2065
imp 1961 1506
all 2067
imp 2068 89
imp 367 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2066 2074
imp 2074 2066
imp 2076 89
imp 2075 2077
imp 2078 89
imp 1702 2079
all 2080
all 2081
all 2082
= 184 51
imp 2084 89
all 2085
imp 2086 89
imp 2087 302
all 2088
all 2089
* 246 5
s 2091
= 752 2092
imp 2093 89
all 2094
imp 2095 89
* 1 2092
+ 2097 127
= 17 2098
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
imp 2096 2103
imp 2104 89
imp 2105 89
imp 2090 2106
imp 2107 89
imp 2108 89
imp 262 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
all 2117
= 1459 5
imp 2119 89
all 2120
imp 2121 89
imp 875 2122
all 2123
all 2124
imp 999 2125
all 2126
imp 598 964
all 2128
all 2129
+ 650 1
* 386 5
s 2132
= 2131 2133
imp 2134 89
all 2135
imp 2136 89
* 1 2133
+ 2138 282
= 17 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
imp 2137 2144
imp 2145 89
imp 2146 89
imp 2130 2147
imp 2148 89
imp 2149 89
imp 262 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
imp 332 2159
imp 2160 89
imp 2161 89
imp 1209 2162
imp 2163 89
imp 2164 89
imp 367 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
imp 219 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 875 2176
imp 328 2177
imp 1702 2178
all 2179
all 2180
all 2181
+ 876 1
= 2183 2133
imp 2184 89
all 2185
imp 2186 89
+ 2138 599
= 17 2188
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
imp 2187 2193
imp 2194 89
imp 2195 89
imp 2130 2196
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
imp 2207 89
imp 332 2208
imp 2209 89
imp 2210 89
imp 1209 2211
imp 2212 89
imp 2213 89
imp 451 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
imp 367 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
imp 999 2176
imp 371 2226
imp 2225 2227
all 2228
all 2229
imp 2176 998
all 2231
* 5 51
s 2233
+ 2234 1
= 2235 288
imp 2236 89
all 2237
imp 2238 89
+ 293 2233
= 142 2240
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
imp 2239 2245
imp 2246 89
imp 281 2247
imp 598 2248
all 2249
all 2250
= 247 2133
imp 2252 89
all 2253
imp 2254 89
+ 2138 51
= 17 2256
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
imp 2255 2261
imp 2262 89
imp 2263 89
imp 2251 2264
imp 2265 89
imp 2266 89
imp 262 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
all 2275
* 777 599
= 184 2277
imp 2278 89
all 2279
imp 2280 89
imp 2281 1947
all 2282
all 2283
* 599 142
s 2285
* 2286 5
s 2287
= 752 2288
imp 2289 89
all 2290
imp 2291 89
* 1 2288
+ 2293 127
= 17 2294
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
imp 2292 2299
imp 2300 89
imp 2301 89
imp 2284 2302
imp 2303 89
imp 2304 89
imp 262 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 875 2313
all 2314
all 2315
imp 875 2316
all 2317
all 2318
all 2319
all 2177
imp 2225 2321
imp 2321 2225
hyp
imp 770 1757
all 2325
all 2326
imp 2327 864
imp 2328 89
imp 2329 89
imp 262 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
spec 922 5 2324
spec 2341 1 2342
= 8 282
imp 2344 89
all 2345
imp 2346 89
+ 1830 1
= 2348 2133
imp 2349 89
all 2350
imp 2351 89
+ 2138 606
= 17 2353
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
imp 2352 2358
imp 2359 89
imp 2360 89
imp 2130 2361
imp 2362 89
imp 2363 89
imp 262 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
imp 332 2373
imp 2374 89
imp 2375 89
imp 1209 2376
imp 2377 89
imp 2378 89
imp 2347 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
imp 451 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
= 17 51
imp 2391 89
spec 2229 1 2324
spec 2228 17 2393
mp 2176 2394 2324
imp 2087 860
all 2396
all 2397
= 2131 2092
imp 2399 89
all 2400
imp 2401 89
+ 2097 282
= 17 2403
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
imp 2402 2408
imp 2409 89
imp 2410 89
imp 2398 2411
imp 2412 89
imp 2413 89
imp 262 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2087 1757
all 2423
all 2424
= 2183 2092
imp 2426 89
all 2427
imp 2428 89
+ 2097 599
= 17 2430
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
imp 2429 2435
imp 2436 89
imp 2437 89
imp 2425 2438
imp 2439 89
imp 2440 89
imp 262 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 1787 1877
imp 2449 2450
imp 580 2451
imp 2087 1947
all 2453
all 2454
= 649 2092
imp 2456 89
all 2457
imp 2458 89
+ 2097 142
= 17 2460
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
imp 2459 2465
imp 2466 89
imp 2467 89
imp 2455 2468
imp 2469 89
imp 2470 89
imp 262 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
= 752 2017
imp 2480 89
all 2481
imp 2482 89
+ 2022 127
= 17 2484
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
imp 2483 2489
imp 2490 89
imp 2491 89
imp 2015 2492
imp 2493 89
imp 2494 89
imp 262 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 927
imp 2479 2504
imp 447 2505
all 2506
imp 2087 1901
all 2508
all 2509
imp 2510 2468
imp 2511 89
imp 2512 89
imp 262 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 1741 1901
all 2522
all 2523
imp 2524 1776
imp 2525 89
imp 2526 89
imp 262 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2535 927
imp 2521 2536
imp 580 2537
all 2538
all 2539
v n11
* 5 2541
s 2542
+ 2543 1
= 2544 288
imp 2545 89
all 2546
imp 2547 89
+ 293 2542
= 142 2549
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
imp 2548 2554
imp 2555 89
imp 281 2556
imp 2012 2557
all 2558
all 2559
imp 2560 2031
imp 2561 89
imp 2562 89
imp 262 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 1741 2557
all 2572
all 2573
imp 2574 1776
imp 2575 89
imp 2576 89
imp 262 2577
imp 2578 89
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 2585 927
imp 2571 2586
imp 147 2587
all 2588
all 2589
all 2590
spec 2063 17 2324
spec 2591 51 2592
spec 2540 5 2593
spec 2507 17 2594
spec 2452 1 2595
= 0 5
imp 2597 89
= 2 17
imp 2599 89
all 2600
imp 2601 89
= 0 1
imp 2603 89
imp 2604 332
imp 112 2605
spec 225 0 2324
spec 2606 5 2607
spec 112 5 2324
mp 2602 2608 2609
refl 0
law 2611
subst 206 0 5 2324 2612
mp 1021 2324 2613
intro 2614
mp 2598 2610 2615
mp 328 2596 2616
spec 2117 17 2324
mp 2422 2617 2618
mp 875 2619 2324
mp 1042 2395 2620
= 247 51
imp 2622 89
all 2623
imp 2624 89
spec 196 51 2324
= 8 51
imp 2627 89
all 2628
imp 2629 89
imp 123 998
imp 1127 2631
all 2632
spec 140 246 2324
spec 2633 1 2634
spec 2632 51 2635
spec 2231 1 2324
mp 2176 2637 2324
mp 998 2636 2638
spec 125 1 2324
spec 124 51 2640
imp 770 2248
all 2642
all 2643
= 247 753
imp 2645 89
all 2646
imp 2647 89
+ 758 51
= 17 2649
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
imp 2648 2654
imp 2655 89
imp 2656 89
imp 2644 2657
imp 2658 89
imp 2659 89
imp 262 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2644 864
imp 2669 89
imp 2670 89
imp 262 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
imp 1741 2248
all 2680
all 2681
imp 2682 1812
imp 2683 89
imp 2684 89
imp 262 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2682 1776
imp 2694 89
imp 2695 89
imp 262 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
imp 2704 119
imp 2693 2705
imp 2012 2248
all 2707
all 2708
imp 2709 2031
imp 2710 89
imp 2711 89
imp 262 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2709 2492
imp 2721 89
imp 2722 89
imp 262 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2731 119
imp 2720 2732
all 2733
all 2706
all 2735
spec 1828 51 2324
spec 2736 5 2737
spec 2734 1 2738
spec 2706 51 2739
imp 1741 302
all 2741
all 2742
imp 2743 1812
imp 2744 89
imp 2745 89
imp 262 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
subst 2754 17 51 2324 2324
mp 2679 2740 2755
spec 2275 5 2324
mp 2668 2756 2757
mp 946 2641 2758
mp 2630 2639 2759
mp 2625 2626 2760
intro 2761
mp 2392 2621 2762
intro 2763
imp 1787 2176
spec 2765 1 2324
mp 875 2766 2324
mp 2176 2764 2767
mp 2390 2324 2768
intro 2769
gen 2770
mp 920 2343 2771
intro 2772
dne 2773
intro 2774
mp 2323 2324 2775
* 282 777
= 184 2777
imp 2778 89
all 2779
imp 2780 89
imp 2781 964
all 2782
all 2783
* 127 599
s 2785
* 2786 5
s 2787
= 2131 2788
imp 2789 89
all 2790
imp 2791 89
* 1 2788
+ 2793 282
= 17 2794
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
imp 2792 2799
imp 2800 89
imp 2801 89
imp 2784 2802
imp 2803 89
imp 2804 89
imp 262 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
* 5 142
= 319 2814
imp 2815 89
all 2816
imp 2817 89
= 319 1621
imp 2819 89
all 2820
imp 2821 89
* 599 810
= 184 2823
imp 2824 89
all 2825
imp 2826 89
imp 2827 860
all 2828
all 2829
* 142 606
s 2831
* 2832 5
s 2833
= 752 2834
imp 2835 89
all 2836
imp 2837 89
* 1 2834
+ 2839 127
= 17 2840
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
imp 2838 2845
imp 2846 89
imp 2847 89
imp 2830 2848
imp 2849 89
imp 2850 89
imp 262 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 2176
imp 2822 2860
imp 1702 2861
= 247 142
imp 2863 89
all 2864
imp 2865 89
= 1 142
imp 999 2867
imp 455 2868
all 2869
imp 2870 89
imp 2866 2871
imp 2872 89
imp 2338 2176
imp 328 2874
imp 2873 2875
all 2876
spec 2181 5 2324
spec 2877 1788 2878
spec 2862 17 2879
mp 1209 2880 2324
spec 339 1 2324
spec 338 127 2882
mp 332 2883 2324
= 0 127
imp 2885 89
= 2 142
imp 2887 89
all 2888
imp 2889 89
spec 2606 127 2607
spec 112 127 2324
mp 2890 2891 2892
subst 206 0 127 2324 2612
mp 1543 2324 2894
intro 2895
mp 2886 2893 2896
mp 447 2884 2897
mp 2818 2881 2898
= 2131 2017
imp 2900 89
all 2901
imp 2902 89
+ 2022 282
= 17 2904
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
imp 2903 2909
imp 2910 89
imp 2911 89
imp 2015 2912
imp 2913 89
imp 2914 89
imp 262 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
= 184 810
imp 2924 89
all 2925
imp 2926 89
imp 2927 1901
all 2928
all 2929
* 1830 5
s 2931
= 752 2932
imp 2933 89
all 2934
imp 2935 89
* 1 2932
+ 2937 127
= 17 2938
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
imp 2936 2943
imp 2944 89
imp 2945 89
imp 2930 2946
imp 2947 89
imp 2948 89
imp 262 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 2957 2859
imp 770 2557
all 2959
all 2960
imp 2961 864
imp 2962 89
imp 2963 89
imp 262 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
* 606 599
= 184 2973
imp 2974 89
all 2975
imp 2976 89
imp 2977 1757
all 2978
all 2979
* 282 142
s 2981
* 2982 5
s 2983
= 752 2984
imp 2985 89
all 2986
imp 2987 89
* 1 2984
+ 2989 127
= 17 2990
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
imp 2988 2995
imp 2996 89
imp 2997 89
imp 2980 2998
imp 2999 89
imp 3000 89
imp 262 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 2972 3009
all 3010
imp 2281 1901
all 3012
all 3013
imp 3014 2302
imp 3015 89
imp 3016 89
imp 262 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 875 3025
all 3026
all 3027
imp 2338 3028
all 3029
spec 2319 5 2324
spec 3030 1 3031
spec 2317 142 3032
mp 2372 3033 2324
spec 3011 127 3034
spec 2958 17 3035
mp 2923 3036 2324
mp 2813 2899 3037
intro 3038
mp 2372 2324 2324
intro 3040
intro 3041
mp 2374 2324 3042
intro 3043
dne 3044
mp 2372 3039 3045
intro 3046
mp 332 2324 2324
intro 3048
intro 3049
mp 2374 2324 3050
intro 3051
dne 3052
mp 332 3047 3053
intro 3054
mp 2375 2324 2324
intro 3056
intro 3057
mp 2377 2324 3058
intro 3059
dne 3060
mp 2375 3055 3061
intro 3062
mp 1209 2324 2324
intro 3064
intro 3065
mp 2377 2324 3066
intro 3067
dne 3068
mp 1209 3063 3069
intro 3070
mp 2378 2324 2324
intro 3072
intro 3073
mp 2380 2324 3074
intro 3075
dne 3076
mp 2378 3071 3077
intro 3078
mp 2347 2324 2324
intro 3080
intro 3081
mp 2380 2324 3082
intro 3083
dne 3084
mp 2347 3079 3085
intro 3086
mp 2381 3087 2324
mp 2390 2324 3088
intro 3089
gen 3090
mp 2383 2324 3091
intro 3092
dne 3093
intro 3094
mp 2384 2324 2324
intro 3096
intro 3097
mp 2386 2324 3098
intro 3099
dne 3100
mp 2384 3095 3101
intro 3102
mp 451 2324 2324
intro 3104
intro 3105
mp 2386 2324 3106
intro 3107
dne 3108
mp 451 3103 3109
intro 3110
mp 2387 3111 2324
mp 2225 2324 3112
intro 3113
gen 3114
mp 2389 2324 3115
intro 3116
dne 3117
intro 3118
gen 3119
intro 3120
mp 2322 2776 3121
intro 3122
intro 3123
gen 3124
gen 3125
intro 3126
* 777 876
= 184 3128
imp 3129 89
all 3130
imp 3131 89
imp 3132 1947
all 3133
all 3134
* 599 648
s 3136
* 3137 5
s 3138
= 752 3139
imp 3140 89
all 3141
imp 3142 89
* 1 3139
+ 3144 127
= 17 3145
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
imp 3143 3150
imp 3151 89
imp 3152 89
imp 3135 3153
imp 3154 89
imp 3155 89
imp 262 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 1737 3164
all 3165
imp 2315 3166
all 3167
* 606 0
= 184 3169
imp 3170 89
all 3171
imp 3172 89
imp 3173 1757
all 3174
all 3175
* 282 0
s 3177
* 3178 5
s 3179
= 752 3180
imp 3181 89
all 3182
imp 3183 89
* 1 3180
+ 3185 127
= 17 3186
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
imp 3184 3191
imp 3192 89
imp 3193 89
imp 3176 3194
imp 3195 89
imp 3196 89
imp 262 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 991 3205
all 3206
ind 2315
* 777 0
= 184 3209
imp 3210 89
all 3211
imp 3212 89
imp 3213 1947
all 3214
all 3215
* 599 0
s 3217
* 3218 5
s 3219
= 752 3220
imp 3221 89
all 3222
imp 3223 89
* 1 3220
+ 3225 127
= 17 3226
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
imp 3224 3231
imp 3232 89
imp 3233 89
imp 3216 3234
imp 3235 89
imp 3236 89
imp 262 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 266 860
all 3246
all 3247
imp 3248 980
imp 3249 89
imp 3250 89
imp 262 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
imp 3259 946
spec 993 5 2324
spec 3260 1 3261
mp 991 3262 2324
refl 1
law 3264
subst 1000 1 51 3263 3265
imp 598 1947
all 3267
all 3268
imp 3269 2264
imp 3270 89
imp 3271 89
imp 262 3272
imp 3273 89
imp 3274 89
all 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
* 17 0
* 127 0
= 1 3282
mul0 17
law 3284
refl 3281
law 3286
subst 3283 3281 0 3285 3287
spec 317 127 2324
subst 3280 0 3281 3288 3289
subst 3245 51 1 3266 3290
intro 3291
gen 3292
mp 3207 3208 3293
* 1 142
= 5 3295
imp 3296 89
imp 2503 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
imp 1865 3302
imp 880 1947
all 3304
all 3305
imp 3306 1726
imp 3307 89
imp 3308 89
imp 262 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
* 1 282
= 5 3318
imp 3319 89
imp 2535 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 3317 3325
all 3326
spec 1798 17 2324
spec 3327 5 3328
spec 3303 1 3329
mp 1737 3330 2324
* 810 1830
= 184 3332
imp 3333 89
all 3334
imp 3335 89
imp 3336 1901
all 3337
all 3338
* 606 650
s 3340
* 3341 5
s 3342
= 649 3343
imp 3344 89
all 3345
imp 3346 89
* 1 3343
+ 3348 142
= 17 3349
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
imp 3347 3354
imp 3355 89
imp 3356 89
imp 3339 3357
imp 3358 89
imp 3359 89
imp 262 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
s 777
* 1885 3369
= 184 3370
imp 3371 89
all 3372
imp 3373 89
imp 3374 2557
all 3375
all 3376
s 3128
* 3378 5
s 3379
= 752 3380
imp 3381 89
all 3382
imp 3383 89
* 1 3380
+ 3385 127
= 17 3386
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
imp 3384 3391
imp 3392 89
imp 3393 89
imp 3377 3394
imp 3395 89
imp 3396 89
imp 262 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
refl 5
law 3406
subst 1203 5 1788 2324 3407
imp 598 2557
all 3409
all 3410
+ 2832 1
= 3412 2133
imp 3413 89
all 3414
imp 3415 89
+ 2138 2831
= 17 3417
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
imp 3416 3422
imp 3423 89
imp 3424 89
imp 3411 3425
imp 3426 89
imp 3427 89
imp 262 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
+ 161 142
* 142 183
+ 1970 282
= 3439 1
+ 1626 142
* 282 386
= 1 3442
= 3442 1
+ 51 17
* 142 3445
+ 51 127
* 282 3447
= 3448 1
+ 142 1626
+ 282 1
+ 1 282
= 3451 3452
spec 15 142 2324
spec 3453 1626 3454
* 142 51
+ 3456 161
* 282 51
+ 3458 1970
= 3459 1
+ 142 161
+ 282 1970
= 3462 3451
= 1363 3318
spec 66 142 2324
spec 3464 17 3465
refl 3461
law 3467
subst 3463 161 1626 3466 3468
+ 1 1970
= 3459 3470
spec 53 142 2324
refl 3457
law 3473
subst 3471 3456 142 3472 3474
subst 3460 3461 3450 3469 3475
* 282 319
+ 3458 1363
= 3477 3478
* 599 8
* 599 5
* 599 1
+ 3481 3482
= 3480 3483
all 3484
spec 74 142 2324
spec 3485 51 3486
spec 3479 17 3487
subst 3449 3457 3450 3476 3488
subst 3449 3450 3441 3455 3489
= 3442 1363
= 386 1
+ 17 51
+ 1 127
= 128 3494
spec 15 17 2324
spec 3495 51 3496
+ 127 51
= 1 3498
= 3498 1
+ 17 0
s 3501
+ 127 0
s 3503
= 3504 208
add0 17
law 3506
refl 3502
law 3508
subst 3505 3501 17 3507 3509
addS 17 0
law 3511
subst 3500 3502 183 3510 3512
refl 3493
law 3514
subst 3499 3493 183 3513 3515
subst 3492 3493 3445 3497 3516
refl 3438
law 3518
subst 3491 183 3445 3517 3519
subst 3444 3446 3441 3490 3520
subst 3443 3438 3441 3521 3519
= 3439 3452
refl 3437
law 3524
subst 3523 161 1626 3466 3525
subst 3440 3441 3438 3522 3526
= 2183 2932
imp 3528 89
all 3529
imp 3530 89
+ 2937 599
= 17 3532
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
imp 3531 3537
imp 3538 89
imp 3539 89
imp 2930 3540
imp 3541 89
imp 3542 89
imp 262 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
= 184 1885
imp 3552 89
all 3553
imp 3554 89
imp 3555 2557
all 3556
all 3557
* 3369 5
s 3559
= 752 3560
imp 3561 89
all 3562
imp 3563 89
* 1 3560
+ 3565 127
= 17 3566
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
imp 3564 3571
imp 3572 89
imp 3573 89
imp 3558 3574
imp 3575 89
imp 3576 89
imp 262 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
* 1885 777
+ 3586 1885
= 184 3587
imp 3588 89
all 3589
imp 3590 89
imp 3591 2557
all 3592
all 3593
s 1490
+ 3595 1
+ 2277 777
s 3597
* 3598 5
s 3599
= 3596 3600
imp 3601 89
all 3602
imp 3603 89
* 1 3600
+ 3605 1490
= 17 3606
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
imp 3604 3611
imp 3612 89
imp 3613 89
imp 3594 3614
imp 3615 89
imp 3616 89
imp 262 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3585 3625
v n12
* 5 3627
s 3628
+ 3629 1
= 3630 288
imp 3631 89
all 3632
imp 3633 89
+ 293 3628
= 142 3635
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
imp 3634 3640
imp 3641 89
imp 281 3642
imp 770 3643
all 3644
all 3645
imp 3646 864
imp 3647 89
imp 3648 89
imp 262 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
* 2541 810
+ 3658 599
= 184 3659
imp 3660 89
all 3661
imp 3662 89
imp 3663 3643
all 3664
all 3665
* 810 606
+ 3667 142
s 3668
* 3669 5
s 3670
= 1972 3671
imp 3672 89
all 3673
imp 3674 89
* 1 3671
+ 3676 1970
= 17 3677
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
imp 3675 3682
imp 3683 89
imp 3684 89
imp 3666 3685
imp 3686 89
imp 3687 89
imp 262 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3657 3696
all 3697
= 184 3667
imp 3699 89
all 3700
imp 3701 89
imp 3702 1901
all 3703
all 3704
* 606 282
s 3706
* 3707 5
s 3708
= 752 3709
imp 3710 89
all 3711
imp 3712 89
* 1 3709
+ 3714 127
= 17 3715
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
imp 3713 3720
imp 3721 89
imp 3722 89
imp 3705 3723
imp 3724 89
imp 3725 89
imp 262 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
= 184 3586
imp 3735 89
all 3736
imp 3737 89
imp 3738 2557
all 3739
all 3740
s 2277
* 3742 5
s 3743
= 752 3744
imp 3745 89
all 3746
imp 3747 89
* 1 3744
+ 3749 127
= 17 3750
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
imp 3748 3755
imp 3756 89
imp 3757 89
imp 3741 3758
imp 3759 89
imp 3760 89
imp 262 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
v n13
* 5 3770
s 3771
+ 3772 1
= 3773 288
imp 3774 89
all 3775
imp 3776 89
+ 293 3771
= 142 3778
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
imp 3777 3783
imp 3784 89
imp 281 3785
imp 770 3786
all 3787
all 3788
imp 3789 864
imp 3790 89
imp 3791 89
imp 262 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
* 3627 1885
+ 3801 599
= 184 3802
imp 3803 89
all 3804
imp 3805 89
imp 3806 3786
all 3807
all 3808
+ 3586 142
s 3810
* 3811 5
s 3812
= 1972 3813
imp 3814 89
all 3815
imp 3816 89
* 1 3813
+ 3818 1970
= 17 3819
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
imp 3817 3824
imp 3825 89
imp 3826 89
imp 3809 3827
imp 3828 89
imp 3829 89
imp 262 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 3800 3838
all 3839
all 3840
imp 3769 3841
v n14
* 5 3843
s 3844
+ 3845 1
= 3846 288
imp 3847 89
all 3848
imp 3849 89
+ 293 3844
= 142 3851
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
imp 3850 3856
imp 3857 89
imp 281 3858
imp 770 3859
all 3860
all 3861
imp 3862 864
imp 3863 89
imp 3864 89
imp 262 3865
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 1966 3859
all 3874
all 3875
imp 3876 1990
imp 3877 89
imp 3878 89
imp 262 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
imp 3873 3887
all 3888
all 3889
imp 3657 3890
all 3891
spec 2007 282 2324
spec 3892 161 3893
spec 3842 1 3894
imp 2503 3769
spec 3896 1 2324
mp 1787 3897 2324
mp 3734 3895 3898
spec 3698 142 3899
spec 3626 127 3900
mp 3551 3901 2324
subst 3436 3437 3438 3527 3902
subst 3405 1788 5 3408 3903
intro 3904
mp 1789 2324 2324
intro 3906
intro 3907
mp 1791 2324 3908
intro 3909
dne 3910
mp 1789 3905 3911
intro 3912
mp 1787 2324 2324
intro 3914
intro 3915
mp 1791 2324 3916
intro 3917
dne 3918
mp 1787 3913 3919
intro 3920
mp 1792 3921 2324
mp 3368 2324 3922
intro 3923
gen 3924
mp 1794 3331 3925
intro 3926
dne 3927
intro 3928
gen 3929
intro 3930
gen 3931
mp 3168 3294 3932
intro 3933
gen 3934
gen 3935
gen 3936
mp 2320 3127 3937
intro 3938
= 184 650
imp 3940 89
all 3941
imp 3942 89
imp 3943 2248
all 3944
all 3945
* 1098 5
s 3947
= 247 3948
imp 3949 89
all 3950
imp 3951 89
* 1 3948
+ 3953 51
= 17 3954
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
imp 3952 3959
imp 3960 89
imp 3961 89
imp 3946 3962
imp 3963 89
imp 3964 89
imp 262 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 2275 3973
all 3974
imp 266 2248
all 3976
all 3977
imp 3978 306
imp 3979 89
imp 3980 89
imp 262 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
ind 2275
spec 317 51 2324
mp 3989 3990 3991
imp 880 2248
all 3993
all 3994
imp 3995 1726
imp 3996 89
imp 3997 89
imp 262 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
spec 56 51 2324
* 127 51
s 4008
+ 4009 1
= 4010 889
imp 4011 89
all 4012
imp 4013 89
+ 894 4008
= 17 4015
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
imp 4014 4020
imp 4021 89
imp 4022 89
imp 3995 4023
imp 4024 89
imp 4025 89
imp 262 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 2679 4034
all 4035
spec 917 51 2324
spec 4036 1 4037
spec 4035 51 4038
mp 2275 4039 2324
subst 4006 1054 51 4007 4040
intro 4041
gen 4042
mp 3975 3992 4043
mp 2276 3939 4044
intro 4045
intro 2638
gen 4047
mp 2232 4046 4048
intro 4049
imp 136 998
imp 1696 4051
spec 2633 5 2634
spec 4052 17 4053
mp 1127 2324 2324
intro 4055
intro 4056
mp 1208 2324 4057
intro 4058
dne 4059
mp 1127 4054 4060
mp 462 4061 2324
intro 4062
mp 2158 2324 2324
intro 4064
intro 4065
mp 2160 2324 4066
intro 4067
dne 4068
mp 2158 4063 4069
intro 4070
mp 2160 2324 3050
intro 4072
dne 4073
mp 332 4071 4074
intro 4075
mp 2161 2324 2324
intro 4077
intro 4078
mp 2163 2324 4079
intro 4080
dne 4081
mp 2161 4076 4082
intro 4083
mp 2163 2324 3066
intro 4085
dne 4086
mp 1209 4084 4087
intro 4088
mp 2164 2324 2324
intro 4090
intro 4091
mp 2166 2324 4092
intro 4093
dne 4094
mp 2164 4089 4095
intro 4096
mp 367 2324 2324
intro 4098
intro 4099
mp 2166 2324 4100
intro 4101
dne 4102
mp 367 4097 4103
intro 4104
mp 2167 4105 2324
mp 1696 2324 4106
intro 4107
gen 4108
mp 2169 2324 4109
intro 4110
dne 4111
intro 4112
mp 2170 2324 2324
intro 4114
intro 4115
mp 2172 2324 4116
intro 4117
dne 4118
mp 2170 4113 4119
intro 4120
mp 219 2324 2324
intro 4122
intro 4123
mp 2172 2324 4124
intro 4125
dne 4126
mp 219 4121 4127
intro 4128
mp 2173 4129 2324
mp 1127 2324 4130
intro 4131
gen 4132
mp 2175 2324 4133
intro 4134
dne 4135
intro 4136
gen 4137
mp 2232 4050 4138
intro 4139
= 142 1
imp 2338 4141
all 4142
imp 4143 89
imp 219 4144
imp 4145 89
imp 4146 89
all 4147
imp 875 1877
all 4149
imp 4148 89
imp 4150 4151
imp 4151 4150
imp 4153 89
imp 4152 4154
all 2057
imp 1915 1506
all 4157
imp 4158 89
imp 367 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 4156 4164
imp 4164 4156
imp 4166 89
imp 4165 4167
imp 4168 89
imp 2873 4169
all 4170
spec 2082 5 2324
spec 4171 1 4172
spec 2080 17 4173
mp 1209 4174 2324
mp 4152 2324 2324
intro 4176
intro 4177
mp 4155 4175 4178
intro 4179
dne 4180
= 1363 5
imp 4182 89
all 4183
imp 4184 89
= 2348 753
imp 4186 89
all 4187
imp 4188 89
+ 758 606
= 17 4190
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
imp 4189 4195
imp 4196 89
imp 4197 89
imp 863 4198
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
+ 3369 1
= 4210 1762
imp 4211 89
all 4212
imp 4213 89
+ 1767 777
= 17 4215
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
imp 4214 4220
imp 4221 89
imp 4222 89
imp 1760 4223
imp 4224 89
imp 4225 89
imp 262 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
= 282 1
imp 1787 4235
imp 4234 4236
imp 2503 119
imp 2042 4238
all 4239
imp 2524 1812
imp 4241 89
imp 4242 89
imp 262 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 2535 119
imp 4251 4252
all 4253
all 4254
spec 1828 17 2324
spec 4255 5 4256
spec 4240 142 4257
spec 4237 1 4258
mp 4209 4259 2324
mp 875 4260 2324
subst 4185 142 1 4261 2324
intro 4262
gen 4263
mp 4150 4181 4264
= 8 599
imp 4266 89
all 4267
imp 4268 89
= 4210 2133
imp 4270 89
all 4271
imp 4272 89
+ 2138 777
= 17 4274
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
imp 4273 4279
imp 4280 89
imp 4281 89
imp 2130 4282
imp 4283 89
imp 4284 89
imp 262 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
all 4291
imp 4292 89
imp 4293 89
imp 332 4294
imp 4295 89
imp 4296 89
imp 1209 4297
imp 4298 89
imp 4299 89
imp 4269 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
imp 2347 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 1961 89
all 4312
imp 4313 89
spec 922 17 2324
spec 4314 1 4315
= 8 606
imp 4317 89
all 4318
imp 4319 89
s 810
+ 4321 1
= 4322 2133
imp 4323 89
all 4324
imp 4325 89
+ 2138 810
= 17 4327
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
imp 4326 4332
imp 4333 89
imp 4334 89
imp 2130 4335
imp 4336 89
imp 4337 89
imp 262 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
imp 332 4347
imp 4348 89
imp 4349 89
imp 1209 4350
imp 4351 89
imp 4352 89
imp 4320 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
imp 4269 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 2327 4198
imp 4365 89
imp 4366 89
imp 262 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
= 247 282
imp 4376 89
all 4377
imp 4378 89
= 1 282
imp 999 4380
imp 1611 4381
all 4382
imp 4383 89
imp 4379 4384
imp 4385 89
imp 2056 2176
imp 580 4387
imp 4386 4388
= 247 599
imp 4390 89
all 4391
imp 4392 89
= 59 606
imp 4394 89
all 4395
imp 4396 89
= 1 599
imp 999 4398
imp 4397 4399
all 4400
imp 4401 89
imp 4393 4402
imp 4403 89
imp 1915 2176
imp 328 4405
imp 4404 4406
all 4407
spec 2181 127 2324
spec 4408 5 4409
spec 4389 142 4410
mp 2873 4411 2324
= 142 51
imp 266 1757
all 4414
all 4415
= 2348 249
imp 4417 89
all 4418
imp 4419 89
+ 254 606
= 17 4421
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
imp 4420 4426
imp 4427 89
imp 4428 89
imp 4416 4429
imp 4430 89
imp 4431 89
imp 262 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 266 1947
all 4441
all 4442
imp 4443 980
imp 4444 89
imp 4445 89
imp 262 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 4454 946
spec 993 127 2324
spec 4455 142 4456
imp 3269 4282
imp 4458 89
imp 4459 89
imp 262 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 2056 4235
spec 4469 1 2324
mp 2338 4470 2324
refl 142
law 4472
subst 4380 142 1 4471 4473
subst 2056 1 142 4474 2324
subst 4468 5 0 2324 4475
mp 4440 4457 4476
mp 4413 2324 4477
intro 4478
mp 1021 4479 2613
intro 4480
mp 2598 2610 4481
mp 328 4412 4482
mp 4375 4483 4475
mp 4364 2324 4484
intro 4485
gen 4486
mp 2340 4316 4487
intro 4488
dne 4489
intro 4490
mp 4143 2324 2324
intro 4492
intro 4493
mp 4145 2324 4494
intro 4495
dne 4496
mp 4143 4491 4497
intro 4498
mp 4145 2324 4124
intro 4500
dne 4501
mp 219 4499 4502
intro 4503
mp 4146 4504 2324
mp 4311 2324 4505
intro 4506
gen 4507
mp 4148 4265 4508
intro 4509
dne 4510
intro 4511
mp 2207 2324 2324
intro 4513
intro 4514
mp 2209 2324 4515
intro 4516
dne 4517
mp 2207 4512 4518
intro 4519
mp 2209 2324 3050
intro 4521
dne 4522
mp 332 4520 4523
intro 4524
mp 2210 2324 2324
intro 4526
intro 4527
mp 2212 2324 4528
intro 4529
dne 4530
mp 2210 4525 4531
intro 4532
mp 2212 2324 3066
intro 4534
dne 4535
mp 1209 4533 4536
intro 4537
mp 2213 2324 2324
intro 4539
intro 4540
mp 2215 2324 4541
intro 4542
dne 4543
mp 2213 4538 4544
intro 4545
mp 2215 2324 3106
intro 4547
dne 4548
mp 451 4546 4549
intro 4550
mp 2216 4551 2324
mp 2390 2324 4552
intro 4553
gen 4554
mp 2218 2324 4555
intro 4556
dne 4557
intro 4558
mp 2219 2324 2324
intro 4560
intro 4561
mp 2221 2324 4562
intro 4563
dne 4564
mp 2219 4559 4565
intro 4566
mp 2221 2324 4100
intro 4568
dne 4569
mp 367 4567 4570
intro 4571
mp 2222 4572 2324
mp 2225 2324 4573
intro 4574
gen 4575
mp 2224 2324 4576
intro 4577
dne 4578
intro 4579
intro 4580
intro 4581
gen 4582
gen 4583
mp 2230 4140 4584
intro 4585
imp 598 1757
all 4587
all 4588
= 649 2133
imp 4590 89
all 4591
imp 4592 89
+ 2138 142
= 17 4594
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
imp 4593 4599
imp 4600 89
imp 4601 89
imp 4589 4602
imp 4603 89
imp 4604 89
imp 262 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
imp 332 4614
imp 4615 89
imp 4616 89
imp 2873 4617
imp 4618 89
imp 4619 89
imp 219 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
imp 136 4626
imp 4627 89
spec 2174 17 2324
= 128 436
imp 4630 89
all 4631
imp 4632 89
= 143 1490
imp 4634 89
all 4635
imp 4636 89
+ 1490 1
= 4638 5
imp 4639 89
all 4640
imp 4641 89
imp 4642 722
imp 4637 4643
= 3451 17
imp 4645 89
all 4646
imp 4647 89
= 3451 5
imp 4649 89
all 4650
imp 4651 89
imp 123 4652
imp 4648 4653
all 4654
spec 140 17 2324
spec 4655 69 4656
spec 4644 1 4657
+ 4008 1
= 4659 436
imp 4660 89
all 4661
imp 4662 89
= 128 4008
imp 4664 89
all 4665
imp 4666 89
= 143 3456
imp 4668 89
all 4669
imp 4670 89
+ 3456 1
= 4672 5
imp 4673 89
all 4674
imp 4675 89
imp 4676 722
imp 4671 4677
* 17 51
spec 4655 4679 4656
spec 4678 69 4680
= 17 4679
imp 1916 722
spec 125 17 2324
spec 4683 4679 4684
= 1 4008
spec 53 17 2324
refl 4679
law 4688
subst 4686 4679 17 4687 4689
mp 4682 4685 4690
mp 4667 4681 4691
= 1459 436
imp 4693 89
all 4694
imp 4695 89
= 4672 1490
imp 4697 89
all 4698
imp 4699 89
imp 4642 4676
imp 4700 4701
+ 3458 1
= 4703 17
imp 4704 89
all 4705
imp 4706 89
= 4703 5
imp 4708 89
all 4709
imp 4710 89
imp 123 4711
imp 4707 4712
all 4713
spec 140 4679 2324
spec 4714 69 4715
spec 4702 69 4716
= 128 127
imp 4718 89
all 4719
imp 4720 89
= 143 142
imp 4722 89
all 4723
imp 4724 89
= 4672 1394
imp 4726 89
all 4727
imp 4728 89
imp 332 4729
imp 4725 4730
= 3451 282
imp 4732 89
all 4733
imp 4734 89
* 282 17
+ 4736 1
= 4737 1361
imp 4738 89
all 4739
imp 4740 89
imp 123 4741
imp 4735 4742
all 4743
+ 599 1
= 4745 127
imp 4746 89
all 4747
imp 4748 89
* 599 17
+ 4750 1
= 4751 163
imp 4752 89
all 4753
imp 4754 89
imp 123 4755
imp 4749 4756
all 4757
all 4758
spec 172 17 2324
spec 4759 17 4760
spec 4744 51 4761
spec 4731 5 4762
spec 107 17 2324
mp 4721 4763 4764
mp 328 4765 2324
mp 4663 4717 4766
= 69 69
= 436 1
imp 4769 4642
spec 125 69 2324
spec 4770 69 4771
refl 69
law 4773
mp 4768 4772 4774
mp 4696 4767 4775
mp 4663 4692 4776
mp 4633 4658 4777
imp 1787 4642
= 4737 5
imp 4780 89
all 4781
imp 4782 89
imp 1961 4783
all 4784
spec 2126 17 2324
= 51 17
= 51 1
imp 4788 89
imp 998 4789
spec 204 51 2324
spec 4790 17 4791
mp 1696 2324 2324
intro 4793
intro 4794
mp 1701 2324 4795
intro 4796
dne 4797
mp 1696 4792 4798
refl 17
law 4800
subst 1276 17 51 2324 4801
mp 4787 4799 4802
intro 4803
mp 2392 4786 4804
spec 4785 5 4805
spec 4779 1 4806
mp 875 4807 2324
mp 2122 4778 4808
mp 136 2324 4809
imp 328 919
imp 4811 89
imp 4812 89
imp 1702 4813
imp 4814 89
imp 4815 89
imp 123 4816
imp 4817 89
spec 4623 5 2324
= 25 436
imp 4820 89
all 4821
imp 4822 89
= 128 1490
imp 4824 89
all 4825
imp 4826 89
imp 4642 136
imp 4827 4828
= 143 17
imp 4830 89
all 4831
imp 4832 89
imp 123 722
imp 4833 4834
all 4835
spec 140 5 2324
spec 4836 69 4837
spec 4829 1 4838
* 51 17
+ 4840 1
= 4841 436
imp 4842 89
all 4843
imp 4844 89
= 25 4840
imp 4846 89
all 4847
imp 4848 89
* 51 127
= 128 4850
imp 4851 89
all 4852
imp 4853 89
+ 4850 1
= 4855 5
imp 4856 89
all 4857
imp 4858 89
imp 4859 136
imp 4854 4860
spec 4836 248 4837
spec 4861 69 4862
= 5 248
imp 1506 136
spec 125 5 2324
spec 4865 248 4866
= 1 4840
spec 56 5 2324
refl 248
law 4870
subst 4868 248 5 4869 4871
mp 4864 4867 4872
mp 4849 4863 4873
= 4855 1490
imp 4875 89
all 4876
imp 4877 89
imp 4642 4859
imp 4878 4879
* 51 142
+ 4881 1
= 4882 17
imp 4883 89
all 4884
imp 4885 89
= 4882 5
imp 4887 89
all 4888
imp 4889 89
imp 123 4890
imp 4886 4891
all 4892
spec 140 248 2324
spec 4893 69 4894
spec 4880 69 4895
= 25 17
imp 4897 89
all 4898
imp 4899 89
= 4855 1394
imp 4901 89
all 4902
imp 4903 89
imp 136 4904
imp 447 4905
= 319 282
imp 4907 89
all 4908
imp 4909 89
= 4841 1361
imp 4911 89
all 4912
imp 4913 89
imp 123 4914
imp 4910 4915
all 4916
= 4841 163
imp 4918 89
all 4919
imp 4920 89
imp 123 4921
imp 580 4922
all 4923
all 4924
spec 172 51 2324
spec 4925 17 4926
spec 4917 5 4927
spec 4906 5 4928
= 319 246
imp 4930 89
all 4931
imp 4932 89
imp 998 332
imp 4933 4934
imp 123 332
imp 328 4936
all 4937
spec 140 51 2324
spec 4938 246 4939
spec 4935 17 4940
spec 117 51 2324
mp 4933 4941 4942
mp 1696 4943 4798
mp 580 4929 4944
spec 107 5 2324
mp 4900 4945 4946
mp 4845 4896 4947
mp 4696 4948 4775
mp 4845 4874 4949
mp 4823 4839 4950
mp 2122 4951 4808
mp 123 2324 4952
mp 1702 2324 2324
mp 328 2324 2324
mp 875 4955 2324
intro 4956
mp 4812 4954 4957
intro 4958
mp 4815 4953 4959
intro 4960
mp 4818 4819 4961
intro 4962
mp 4625 4810 4963
intro 4964
mp 4628 4629 4965
intro 4966
intro 4967
intro 4968
intro 4969
gen 4970
gen 4971
gen 4972
mp 2182 4586 4973
intro 4974
* 127 183
+ 4976 1
= 4977 5
imp 4978 89
all 4979
imp 4980 89
imp 1737 4981
all 4982
imp 2124 4983
all 4984
+ 3281 1
= 4986 5
imp 4987 89
all 4988
imp 4989 89
imp 991 4990
all 4991
ind 2124
= 4986 0
imp 4994 89
all 4995
imp 4996 89
+ 3282 1
= 4998 0
imp 4999 89
all 5000
imp 5001 89
= 4998 5
imp 5003 89
all 5004
imp 5005 89
imp 112 5006
imp 5002 5007
* 142 0
+ 5009 1
= 5010 17
imp 5011 89
all 5012
imp 5013 89
= 5010 5
imp 5015 89
all 5016
imp 5017 89
imp 123 5018
imp 5014 5019
all 5020
* 5 0
spec 140 5022 2324
spec 5021 0 5023
spec 5008 1 5024
= 5022 0
= 3281 1
imp 5027 5006
spec 125 5022 2324
spec 5028 0 5029
mul0 5
law 5031
mp 5026 5030 5032
mp 4997 5025 5033
imp 123 112
imp 2602 5035
all 5036
spec 140 0 2324
spec 5037 1 5038
spec 5036 1 5039
spec 112 1 2324
mp 112 5040 5041
= 1 1
spec 124 1 2640
mp 5043 5044 3265
mp 107 5042 5045
mp 112 5034 5046
intro 5047
gen 5048
mp 4992 4993 5049
* 142 386
+ 5051 1
= 5052 17
imp 5053 89
all 5054
imp 5055 89
+ 1490 142
+ 5057 1
= 5058 17
imp 5059 89
all 5060
imp 5061 89
= 5052 5057
imp 5063 89
all 5064
imp 5065 89
* 282 648
+ 5067 1
+ 2981 282
= 5068 5069
imp 5070 89
all 5071
imp 5072 89
+ 5069 1
= 5074 5
imp 5075 89
all 5076
imp 5077 89
= 5068 5
imp 5079 89
all 5080
imp 5081 89
imp 5078 5082
imp 5073 5083
* 599 650
+ 5085 1
= 5086 17
imp 5087 89
all 5088
imp 5089 89
= 5086 5
imp 5091 89
all 5092
imp 5093 89
imp 123 5094
imp 5090 5095
all 5096
+ 436 127
spec 140 4976 2324
spec 5097 5098 5099
spec 5084 5 5100
= 4976 5098
= 5051 1
imp 5103 5082
spec 125 4976 2324
spec 5104 5098 5105
+ 1631 127
= 1 5057
+ 1 142
= 5057 5109
= 1396 3295
spec 66 127 2324
spec 5111 17 5112
refl 5098
law 5114
subst 5110 436 1631 5113 5115
subst 5108 5098 5107 5116 5115
* 127 3445
* 142 3447
= 5119 1
+ 127 1631
= 143 5109
spec 15 127 2324
spec 5122 1631 5123
+ 4008 436
+ 3456 1490
= 5126 1
+ 127 436
+ 142 1490
= 5129 143
refl 5128
law 5131
subst 5130 436 1631 5113 5132
+ 1 1490
= 5126 5134
spec 53 127 2324
refl 5125
law 5137
subst 5135 4008 127 5136 5138
subst 5127 5128 5121 5133 5139
* 142 319
+ 3456 1396
= 5141 5142
* 282 8
+ 1361 1363
= 5144 5145
all 5146
spec 74 127 2324
spec 5147 51 5148
spec 5143 17 5149
subst 5120 5125 5121 5140 5150
subst 5120 5121 5107 5124 5151
= 5051 1396
refl 4976
law 5154
subst 5153 183 3445 3517 5155
subst 5103 5118 5107 5152 5156
subst 5103 5107 5098 5117 5157
mp 5102 5106 5158
mp 5066 5101 5159
+ 2814 1
= 5161 17
imp 5162 89
all 5163
imp 5164 89
= 5058 2814
imp 5166 89
all 5167
imp 5168 89
= 5074 1621
imp 5170 89
all 5171
imp 5172 89
+ 1621 1
= 5174 5
imp 5175 89
all 5176
imp 5177 89
imp 5178 5078
imp 5173 5179
* 599 282
+ 5181 599
+ 5182 1
= 5183 17
imp 5184 89
all 5185
imp 5186 89
= 5183 5
imp 5188 89
all 5189
imp 5190 89
imp 123 5191
imp 5187 5192
all 5193
spec 140 5098 2324
spec 5194 1788 5195
spec 5180 5 5196
+ 5 5
+ 5198 1
= 5199 2814
imp 5200 89
all 5201
imp 5202 89
= 5058 5198
imp 5204 89
all 5205
imp 5206 89
+ 17 17
= 5074 5208
imp 5209 89
all 5210
imp 5211 89
+ 5208 1
= 5213 5
imp 5214 89
all 5215
imp 5216 89
imp 5217 5078
imp 5212 5218
+ 1 1
spec 5194 5220 5195
spec 5219 1788 5221
+ 2981 1
= 5223 17
imp 5224 89
all 5225
imp 5226 89
= 5074 18
imp 5228 89
all 5229
imp 5230 89
imp 4652 5231
imp 5227 5232
+ 5181 1
= 5234 127
imp 5235 89
all 5236
imp 5237 89
+ 5181 17
+ 5239 1
= 5240 150
imp 5241 89
all 5242
imp 5243 89
imp 123 5244
imp 5238 5245
all 5246
+ 2973 1
= 5248 127
imp 5249 89
all 5250
imp 5251 89
+ 2973 17
+ 5253 1
= 5254 150
imp 5255 89
all 5256
imp 5257 89
imp 123 5258
imp 5252 5259
all 5260
all 5261
spec 159 436 2324
spec 5262 1 5263
spec 5247 127 5264
spec 5233 1 5265
= 5223 5
imp 5267 89
all 5268
imp 5269 89
imp 2503 5270
spec 5271 1 2324
mp 1787 5272 2324
mp 4642 5266 5273
= 3451 2981
imp 5275 89
all 5276
imp 5277 89
imp 5270 4652
imp 5278 5279
= 4745 17
imp 5281 89
all 5282
imp 5283 89
= 4745 5
imp 5285 89
all 5286
imp 5287 89
imp 123 5288
imp 5284 5289
all 5290
spec 140 127 2324
spec 5291 436 5292
spec 5280 1 5293
= 3451 3458
imp 5295 89
all 5296
imp 5297 89
imp 4711 4652
imp 5298 5299
spec 5291 4008 5292
spec 5300 436 5301
= 127 4008
imp 4141 4652
spec 125 127 2324
spec 5304 4008 5305
= 1 3456
refl 4008
law 5308
subst 5307 4008 127 5136 5309
mp 5303 5306 5310
mp 4671 5302 5311
= 4638 1490
imp 5313 89
all 5314
imp 5315 89
= 4703 2981
imp 5317 89
all 5318
imp 5319 89
imp 5270 4711
imp 5320 5321
* 599 51
+ 5323 1
= 5324 17
imp 5325 89
all 5326
imp 5327 89
= 5324 5
imp 5329 89
all 5330
imp 5331 89
imp 123 5332
imp 5328 5333
all 5334
spec 140 4008 2324
spec 5335 436 5336
spec 5322 436 5337
= 4703 1361
imp 5339 89
all 5340
imp 5341 89
imp 332 5342
imp 4735 5343
= 4745 599
imp 5345 89
all 5346
imp 5347 89
= 4751 3481
imp 5349 89
all 5350
imp 5351 89
imp 123 5352
imp 5348 5353
all 5354
+ 606 1
= 5356 127
imp 5357 89
all 5358
imp 5359 89
* 606 17
+ 5361 1
= 5362 163
imp 5363 89
all 5364
imp 5365 89
imp 123 5366
imp 5360 5367
all 5368
all 5369
spec 172 127 2324
spec 5370 127 5371
spec 5355 51 5372
spec 5344 17 5373
spec 107 127 2324
mp 4725 5374 5375
= 0 17
imp 5377 89
= 2 127
imp 5379 89
all 5380
imp 5381 89
spec 2606 17 2607
spec 112 17 2324
mp 5382 5383 5384
subst 206 0 17 2324 2612
mp 1275 2324 5386
intro 5387
mp 5378 5385 5388
mp 580 5376 5389
mp 4700 5338 5390
= 436 436
= 1490 1
imp 5393 5270
spec 125 436 2324
spec 5394 436 5395
refl 436
law 5397
mp 5392 5396 5398
mp 5316 5391 5399
mp 4700 5312 5400
mp 4637 5294 5401
mp 4642 5402 5273
mp 722 5274 5403
mp 5207 5222 5404
* 5 246
+ 5406 1
= 5407 2814
imp 5408 89
all 5409
imp 5410 89
= 5199 5406
imp 5412 89
all 5413
imp 5414 89
* 17 246
= 5213 5416
imp 5417 89
all 5418
imp 5419 89
+ 5416 1
= 5421 5
imp 5422 89
all 5423
imp 5424 89
imp 5425 5217
imp 5420 5426
+ 127 127
+ 5428 1
= 5429 17
imp 5430 89
all 5431
imp 5432 89
= 5429 5
imp 5434 89
all 5435
imp 5436 89
imp 123 5437
imp 5433 5438
all 5439
* 1 246
spec 140 5220 2324
spec 5440 5441 5442
spec 5427 1788 5443
= 5220 5441
= 5198 1
imp 5446 5217
spec 125 5220 2324
spec 5447 5441 5448
= 1 5406
= 5406 1
+ 51 51
* 1 5452
* 5 5452
= 5454 1
+ 52 52
+ 2233 2233
= 5457 1
+ 1 52
+ 5 2233
= 5460 8
spec 53 1 2324
refl 5459
law 5463
subst 5461 52 1 5462 5464
+ 1 2233
= 5457 5466
refl 5456
law 5468
subst 5467 52 1 5462 5469
subst 5458 5459 5220 5465 5470
* 5 319
+ 2233 59
= 5472 5473
spec 74 1 2324
spec 73 51 5475
spec 5474 51 5476
subst 5455 5456 5220 5471 5477
= 5406 59
= 1 5452
= 5452 1
+ 51 0
s 5482
= 5483 208
add0 51
law 5485
refl 5483
law 5487
subst 5484 5482 51 5486 5488
addS 51 0
law 5490
subst 5481 5483 246 5489 5491
refl 5452
law 5493
subst 5480 5452 246 5492 5494
refl 5441
law 5496
subst 5479 246 5452 5495 5497
subst 5451 5453 5220 5478 5498
subst 5450 5441 5220 5499 5497
mp 5445 5449 5500
mp 5415 5444 5501
= 5161 2814
imp 5503 89
all 5504
imp 5505 89
= 5421 1621
imp 5507 89
all 5508
imp 5509 89
imp 5178 5425
imp 5510 5511
* 127 246
+ 5513 1
= 5514 17
imp 5515 89
all 5516
imp 5517 89
= 5514 5
imp 5519 89
all 5520
imp 5521 89
imp 123 5522
imp 5518 5523
all 5524
spec 140 5441 2324
spec 5525 1788 5526
spec 5512 1788 5527
= 5421 69
imp 5529 89
all 5530
imp 5531 89
imp 998 5532
imp 4900 5533
= 1459 163
imp 5535 89
all 5536
imp 5537 89
imp 123 5538
imp 4721 5539
all 5540
spec 172 1 2324
spec 171 1 5542
spec 5541 246 5543
spec 5534 127 5544
spec 107 1 2324
mp 107 5545 5546
= 51 127
imp 5548 89
imp 4789 998
imp 332 5550
spec 225 51 2324
spec 5551 127 5552
mp 447 5553 2897
= 127 51
refl 51
law 5556
subst 946 51 127 2324 5557
mp 5555 2324 5558
intro 5559
mp 5549 5554 5560
mp 2866 5547 5561
mp 5411 5528 5562
= 1788 1788
= 2814 1
imp 5565 5178
spec 125 1788 2324
spec 5566 1788 5567
refl 1788
law 5569
mp 5564 5568 5570
mp 5506 5563 5571
mp 5411 5502 5572
mp 5203 5405 5573
mp 5169 5197 5574
= 1788 5
spec 5566 5 5567
mp 5576 5577 3408
mp 5165 5575 5578
mp 5062 5160 5579
intro 5580
mp 1789 5581 3911
intro 5582
mp 1787 5583 3919
intro 5584
mp 1792 5585 2324
mp 5056 2324 5586
intro 5587
gen 5588
mp 1794 3331 5589
intro 5590
dne 5591
mp 4981 2324 5592
intro 5593
* 142 6
+ 5595 1
= 5596 17
imp 5597 89
all 5598
imp 5599 89
subst 1203 5 0 2324 3407
= 4679 1
= 4008 1
imp 5603 4676
spec 125 4679 2324
spec 5604 1 5605
imp 2398 2106
imp 5607 89
imp 5608 89
imp 262 5609
imp 5610 89
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 2425 2468
imp 5618 89
imp 5619 89
imp 262 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 2425 2106
imp 5629 89
imp 5630 89
imp 262 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 5639 119
imp 5628 5640
imp 2455 2106
imp 5642 89
imp 5643 89
imp 262 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
imp 5652 119
imp 2479 5653
all 5654
spec 4255 51 4256
spec 5655 1 5656
spec 5641 17 5657
= 208 51
subst 5659 0 5 5601 5557
subst 4613 6 51 5660 2324
mp 5617 5658 5661
mp 2422 5662 2618
subst 1000 1 17 5663 3265
subst 5603 17 1 5664 4687
mp 5602 5606 5665
subst 5600 0 5 5601 5666
mp 4981 2324 5667
intro 5668
mp 1022 5594 5669
intro 5670
dne 5671
mp 4981 2324 5672
intro 5673
* 5 386
+ 5675 1
= 5676 17
imp 5677 89
all 5678
imp 5679 89
subst 1276 17 0 2324 4801
* 0 183
+ 5682 1
= 5683 0
imp 5684 89
all 5685
imp 5686 89
* 0 386
+ 5688 1
= 5689 0
imp 5690 89
all 5691
imp 5692 89
= 5689 5
imp 5694 89
all 5695
imp 5696 89
imp 112 5697
imp 5693 5698
* 0 648
+ 5700 1
= 5701 17
imp 5702 89
all 5703
imp 5704 89
= 5701 5
imp 5706 89
all 5707
imp 5708 89
imp 123 5709
imp 5705 5710
all 5711
* 0 6
spec 140 5713 2324
spec 5712 0 5714
spec 5699 1 5715
= 5713 0
= 5682 1
imp 5718 5697
spec 125 5713 2324
spec 5719 0 5720
+ 51 5
* 0 5722
spec 49 5722 2324
= 5682 48
= 183 1
+ 5 51
= 25 42
spec 15 5 2324
spec 5728 51 5729
= 1 3493
= 3493 1
+ 5 0
s 5733
= 3502 208
add0 5
law 5736
refl 5734
law 5738
subst 5735 5733 5 5737 5739
addS 5 0
law 5741
subst 5732 5734 6 5740 5742
refl 5727
law 5744
subst 5731 5727 6 5743 5745
subst 5726 5727 5722 5730 5746
refl 5713
law 5748
subst 5725 6 5722 5747 5749
subst 5718 5723 0 5724 5750
mp 5717 5721 5751
mp 5687 5716 5752
mp 112 5753 5046
subst 5680 0 17 5681 5754
mp 4981 2324 5755
intro 5756
mp 1594 5674 5757
intro 5758
dne 5759
intro 5760
gen 5761
intro 5762
gen 5763
mp 4985 5050 5764
intro 5765
gen 5766
mp 2127 4975 5767
intro 5768
imp 2087 964
all 5770
all 5771
imp 5772 2106
imp 5773 89
imp 5774 89
imp 262 5775
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
spec 56 1 2324
* 127 142
s 5785
+ 5786 1
= 5787 2092
imp 5788 89
all 5789
imp 5790 89
+ 2097 5785
= 17 5792
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
imp 5791 5797
imp 5798 89
imp 5799 89
imp 5772 5800
imp 5801 89
imp 5802 89
imp 262 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
all 5809
imp 5810 89
imp 991 5811
spec 917 1 2324
spec 916 0 5813
spec 5812 51 5814
spec 317 1 2324
mp 317 5815 5816
subst 5783 55 1 5784 5817
gen 5818
mp 2118 5769 5819
intro 5820
imp 1787 89
all 5822
spec 4314 5 4315
imp 2972 4141
all 5825
imp 5826 89
imp 2347 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 1042 5832
imp 2503 5833
imp 3657 1916
all 5835
imp 5836 89
imp 4269 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
imp 927 5842
imp 2957 5843
all 5844
imp 3800 1916
all 5846
imp 5847 89
imp 451 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 927 5853
imp 2585 5854
all 5855
all 5856
spec 1930 127 2324
mp 2873 5858 2324
spec 5857 17 5859
spec 5845 5 5860
spec 5834 1 5861
mp 1787 5862 2324
imp 2503 1042
spec 5864 1 2324
mp 1787 5865 2324
mp 927 5863 5866
mp 1924 2324 5867
intro 5868
gen 5869
mp 5823 5824 5870
intro 5871
dne 5872
intro 5873
mp 2075 2324 5874
imp 1915 89
all 5876
imp 2972 89
all 5878
imp 5879 89
spec 922 142 2324
spec 5880 1 5881
imp 2585 4141
spec 5883 1 2324
mp 1915 5884 2324
refl 127
law 5886
subst 2867 127 1 5885 5887
= 2131 2932
imp 5889 89
all 5890
imp 5891 89
+ 2937 282
= 17 5893
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
imp 5892 5898
imp 5899 89
imp 5900 89
imp 2930 5901
imp 5902 89
imp 5903 89
imp 262 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
= 25 282
imp 5913 89
all 5914
imp 5915 89
= 128 599
imp 5917 89
all 5918
imp 5919 89
imp 2574 1812
imp 5921 89
imp 5922 89
imp 262 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
imp 3585 927
imp 5931 5932
imp 5920 5933
= 143 606
imp 5935 89
all 5936
imp 5937 89
imp 2012 3643
all 5939
all 5940
imp 5941 2031
imp 5942 89
imp 5943 89
imp 262 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
= 184 2541
imp 5953 89
all 5954
imp 5955 89
imp 5956 3643
all 5957
all 5958
* 4321 5
s 5960
= 752 5961
imp 5962 89
all 5963
imp 5964 89
* 1 5961
+ 5966 127
= 17 5967
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
imp 5965 5972
imp 5973 89
imp 5974 89
imp 5959 5975
imp 5976 89
imp 5977 89
imp 262 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5986 927
imp 5952 5987
imp 5938 5988
all 5989
= 3451 127
imp 5991 89
all 5992
imp 5993 89
imp 2927 3786
all 5995
all 5996
= 649 2932
imp 5998 89
all 5999
imp 6000 89
+ 2937 142
= 17 6002
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
imp 6001 6007
imp 6008 89
imp 6009 89
imp 5997 6010
imp 6011 89
imp 6012 89
imp 262 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 1741 3786
all 6022
all 6023
imp 6024 1776
imp 6025 89
imp 6026 89
imp 262 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
imp 6035 927
imp 6021 6036
imp 5994 6037
all 6038
all 6039
imp 2012 3859
all 6041
all 6042
imp 6043 2031
imp 6044 89
imp 6045 89
imp 262 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
imp 1741 3859
all 6055
all 6056
imp 6057 1776
imp 6058 89
imp 6059 89
imp 262 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
all 6066
imp 6067 89
imp 6068 927
imp 6054 6069
imp 147 6070
all 6071
all 6072
all 6073
spec 2063 282 2324
spec 6074 5 6075
spec 6040 142 6076
spec 5990 1 6077
spec 5934 17 6078
mp 5916 6079 2324
mp 1915 6080 2324
mp 5912 6081 2324
subst 584 1 127 5888 6082
mp 1421 2324 6083
intro 6084
gen 6085
mp 5877 5882 6086
intro 6087
dne 6088
intro 6089
mp 1918 2324 2324
intro 6091
intro 6092
mp 1920 2324 6093
intro 6094
dne 6095
mp 1918 6090 6096
intro 6097
mp 1920 2324 3106
intro 6099
dne 6100
mp 451 6098 6101
intro 6102
mp 1921 6103 2324
mp 345 2324 6104
intro 6105
gen 6106
mp 1923 2324 6107
intro 6108
dne 6109
intro 6110
gen 6111
intro 6112
mp 2076 5875 6113
intro 6114
intro 6115
gen 6116
gen 6117
gen 6118
mp 2083 5821 6119
intro 6120
imp 3657 89
all 6122
imp 6123 89
spec 922 282 2324
spec 6124 1 6125
imp 2927 2557
all 6127
all 6128
imp 6129 5901
imp 6130 89
imp 6131 89
imp 262 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
* 599 127
s 6141
+ 6142 1
= 6143 2932
imp 6144 89
all 6145
imp 6146 89
+ 2937 6141
= 17 6148
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
imp 6147 6153
imp 6154 89
imp 6155 89
imp 6129 6156
imp 6157 89
imp 6158 89
imp 262 6159
imp 6160 89
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
all 6165
imp 6166 89
imp 3555 3643
all 6168
all 6169
* 606 142
s 6171
+ 6172 1
= 6173 3560
imp 6174 89
all 6175
imp 6176 89
+ 3565 6171
= 17 6178
imp 6179 89
all 6180
imp 6181 89
imp 6182 89
imp 6177 6183
imp 6184 89
imp 6185 89
imp 6170 6186
imp 6187 89
imp 6188 89
imp 262 6189
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
imp 6194 89
all 6195
imp 6196 89
imp 6170 3574
imp 6198 89
imp 6199 89
imp 262 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
= 1394 1
imp 6208 6209
imp 6197 6210
imp 5956 3786
all 6212
all 6213
= 649 5961
imp 6215 89
all 6216
imp 6217 89
+ 5966 142
= 17 6219
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
imp 6218 6224
imp 6225 89
imp 6226 89
imp 6214 6227
imp 6228 89
imp 6229 89
imp 262 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 6214 5975
imp 6239 89
imp 6240 89
imp 262 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
imp 6249 119
imp 6238 6250
all 6251
imp 6057 1812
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
imp 6068 119
imp 6263 6264
all 6265
all 6266
spec 1828 599 2324
spec 6267 142 6268
spec 6252 341 6269
spec 6211 17 6270
imp 598 3643
all 6272
all 6273
= 6173 2133
imp 6275 89
all 6276
imp 6277 89
+ 2138 6171
= 17 6279
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
imp 6278 6284
imp 6285 89
imp 6286 89
imp 6274 6287
imp 6288 89
imp 6289 89
imp 262 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
imp 1741 3643
all 6299
all 6300
imp 6301 1776
imp 6302 89
imp 6303 89
imp 262 6304
imp 6305 89
imp 6306 89
all 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
+ 2541 606
= 184 6313
imp 6314 89
all 6315
imp 6316 89
imp 6317 3643
all 6318
all 6319
* 606 127
s 6321
+ 6322 1
+ 810 282
s 6324
* 6325 5
s 6326
= 6323 6327
imp 6328 89
all 6329
imp 6330 89
* 1 6327
+ 6332 6321
= 17 6333
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
imp 6331 6338
imp 6339 89
imp 6340 89
imp 6320 6341
imp 6342 89
imp 6343 89
imp 262 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
imp 6312 6352
+ 3627 599
= 184 6354
imp 6355 89
all 6356
imp 6357 89
imp 6358 3786
all 6359
all 6360
* 777 127
s 6362
+ 6363 1
+ 1885 142
s 6365
* 6366 5
s 6367
= 6364 6368
imp 6369 89
all 6370
imp 6371 89
* 1 6368
+ 6373 6362
= 17 6374
imp 6375 89
all 6376
imp 6377 89
imp 6378 89
imp 6372 6379
imp 6380 89
imp 6381 89
imp 6361 6382
imp 6383 89
imp 6384 89
imp 262 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
imp 3800 6393
all 6394
= 2183 3560
imp 6396 89
all 6397
imp 6398 89
+ 3565 599
= 17 6400
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
imp 6399 6405
imp 6406 89
imp 6407 89
imp 3558 6408
imp 6409 89
imp 6410 89
imp 262 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
+ 3770 599
= 184 6420
imp 6421 89
all 6422
imp 6423 89
imp 6424 3859
all 6425
all 6426
+ 2541 142
s 6428
* 6429 5
s 6430
= 1972 6431
imp 6432 89
all 6433
imp 6434 89
* 1 6431
+ 6436 1970
= 17 6437
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
imp 6435 6442
imp 6443 89
imp 6444 89
imp 6427 6445
imp 6446 89
imp 6447 89
imp 262 6448
imp 6449 89
imp 6450 89
all 6451
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
imp 3873 6456
all 6457
all 6458
imp 5986 6459
v n15
* 5 6461
s 6462
+ 6463 1
= 6464 288
imp 6465 89
all 6466
imp 6467 89
+ 293 6462
= 142 6469
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
imp 6468 6474
imp 6475 89
imp 281 6476
imp 770 6477
all 6478
all 6479
imp 6480 864
imp 6481 89
imp 6482 89
imp 262 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
imp 1966 6477
all 6492
all 6493
imp 6494 1990
imp 6495 89
imp 6496 89
imp 262 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 6491 6505
all 6506
all 6507
imp 3800 6508
all 6509
spec 2007 599 2324
spec 6510 282 6511
spec 6460 127 6512
mp 6419 6513 2324
spec 6395 5 6514
spec 6353 1 6515
mp 2972 6516 2324
subst 6298 562 142 2324 6517
mp 6167 6271 6518
mp 6140 6519 2324
= 341 341
= 1396 1394
imp 6522 89
spec 6523 1 2324
refl 341
law 6525
mp 6521 6524 6526
intro 6527
subst 4185 341 17 6520 6528
mp 1421 2324 6529
intro 6530
gen 6531
mp 5879 6126 6532
intro 6533
dne 6534
mp 345 2324 6535
intro 6536
gen 6537
mp 146 2324 6538
intro 6539
dne 6540
intro 6541
intro 6542
intro 6543
gen 6544
gen 6545
gen 6546
gen 6547
gen 6548
mp 2064 6121 6549
intro 6550
+ 777 876
= 184 6552
imp 6553 89
all 6554
imp 6555 89
imp 6556 1947
all 6557
all 6558
+ 599 648
s 6560
* 6561 5
s 6562
= 1972 6563
imp 6564 89
all 6565
imp 6566 89
* 1 6563
+ 6568 1970
= 17 6569
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
imp 6567 6574
imp 6575 89
imp 6576 89
imp 6559 6577
imp 6578 89
imp 6579 89
imp 262 6580
imp 6581 89
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
all 6586
imp 6587 89
imp 3317 6588
all 6589
imp 2003 6590
all 6591
imp 4416 980
imp 6593 89
imp 6594 89
imp 262 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
all 6601
imp 6602 89
+ 606 0
= 184 6604
imp 6605 89
all 6606
imp 6607 89
imp 6608 1757
all 6609
all 6610
+ 282 0
s 6612
* 6613 5
s 6614
= 3596 6615
imp 6616 89
all 6617
imp 6618 89
* 1 6615
+ 6620 1490
= 17 6621
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
imp 6619 6626
imp 6627 89
imp 6628 89
imp 6611 6629
imp 6630 89
imp 6631 89
imp 262 6632
imp 6633 89
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
all 6638
imp 6639 89
imp 6603 6640
all 6641
ind 2003
+ 777 0
= 184 6644
imp 6645 89
all 6646
imp 6647 89
imp 6648 1947
all 6649
all 6650
+ 599 0
s 6652
* 6653 5
s 6654
= 752 6655
imp 6656 89
all 6657
imp 6658 89
* 1 6655
+ 6660 127
= 17 6661
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
imp 6659 6666
imp 6667 89
imp 6668 89
imp 6651 6669
imp 6670 89
imp 6671 89
imp 262 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
= 1 69
= 70 17
spec 4455 1 4456
mp 6603 6683 2324
subst 1000 1 51 6684 3265
spec 53 5 2324
subst 6682 51 1 6685 6686
refl 59
law 6688
subst 6681 59 5 6687 6689
imp 3269 2147
imp 6691 89
imp 6692 89
imp 262 6693
imp 6694 89
imp 6695 89
all 6696
imp 6697 89
imp 6698 89
all 6699
imp 6700 89
= 1 3503
refl 3501
law 6703
subst 6702 3501 17 3507 6704
subst 6701 17 3501 6705 2324
subst 6680 5 59 6690 6706
intro 6707
gen 6708
mp 6642 6643 6709
imp 1834 1901
all 6711
all 6712
imp 6713 1854
imp 6714 89
imp 6715 89
imp 262 6716
imp 6717 89
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
imp 2560 2492
imp 6725 89
imp 6726 89
imp 262 6727
imp 6728 89
imp 6729 89
all 6730
imp 6731 89
imp 6732 89
all 6733
imp 6734 89
* 1 599
= 5 6736
imp 6737 89
imp 6735 6738
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
imp 6724 6743
imp 880 2557
all 6745
all 6746
imp 6747 1726
imp 6748 89
imp 6749 89
imp 262 6750
imp 6751 89
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
* 1 606
= 5 6759
imp 6760 89
imp 6312 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
imp 6758 6766
all 6767
spec 1798 142 2324
spec 6768 5 6769
spec 6744 1 6770
mp 3317 6771 2324
+ 810 1830
= 184 6773
imp 6774 89
all 6775
imp 6776 89
imp 6777 1901
all 6778
all 6779
+ 2286 1
+ 606 650
s 6782
* 6783 5
s 6784
= 6781 6785
imp 6786 89
all 6787
imp 6788 89
* 1 6785
+ 6790 2285
= 17 6791
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
imp 6789 6796
imp 6797 89
imp 6798 89
imp 6780 6799
imp 6800 89
imp 6801 89
imp 262 6802
imp 6803 89
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
+ 1885 3369
= 184 6811
imp 6812 89
all 6813
imp 6814 89
imp 6815 2557
all 6816
all 6817
s 6552
* 6819 5
s 6820
= 752 6821
imp 6822 89
all 6823
imp 6824 89
* 1 6821
+ 6826 127
= 17 6827
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
imp 6825 6832
imp 6833 89
imp 6834 89
imp 6818 6835
imp 6836 89
imp 6837 89
imp 262 6838
imp 6839 89
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
all 6844
imp 6845 89
* 341 282
* 1394 599
= 6848 1
* 127 3318
* 142 949
= 6851 1396
subst 1203 5 3318 2324 3407
refl 6850
law 6854
subst 6852 3318 5 6853 6855
* 1 884
= 1 6851
= 6851 1
* 1788 282
* 2814 1
* 5 1396
= 6861 6862
spec 86 1 2324
spec 85 127 6864
spec 6863 282 6865
= 6848 6736
spec 5111 1 5112
refl 6847
law 6869
subst 6867 341 1788 6868 6870
= 1 6848
* 1394 1
* 142 59
= 6873 6874
* 1361 1
* 282 59
= 6876 6877
all 6878
spec 86 127 2324
spec 6879 1 6880
spec 6875 282 6881
subst 6872 6847 6850 6882 6870
subst 6859 6847 6860 6871 6883
subst 6859 6860 6857 6866 6884
subst 6858 6850 6857 6885 6855
subst 6849 6860 6857 6866 6871
subst 6849 6857 6850 6886 6887
subst 6849 6850 163 6856 6888
* 6171 810
s 6890
+ 6891 1
= 6892 2133
imp 6893 89
all 6894
imp 6895 89
+ 2138 6890
= 17 6897
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
imp 6896 6902
imp 6903 89
imp 6904 89
imp 3411 6905
imp 6906 89
imp 6907 89
imp 262 6908
imp 6909 89
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
all 6914
imp 6915 89
s 148
+ 142 183
+ 282 127
s 6919
= 6920 1
+ 17 142
+ 51 6922
+ 282 386
= 1 6924
= 6924 1
+ 142 3445
+ 282 3447
= 6928 1
+ 51 148
+ 51 6919
= 6931 319
spec 3453 17 3454
refl 6930
law 6934
subst 6932 148 6922 6933 6935
+ 282 319
+ 51 3451
= 6937 6938
+ 599 8
+ 5 4745
= 6940 6941
all 6942
spec 34 142 2324
spec 6943 51 6944
spec 6939 17 6945
subst 6929 6930 6923 6936 6946
= 6924 3451
refl 6918
law 6949
subst 6948 183 3445 3517 6950
subst 6926 6927 6923 6947 6951
subst 6925 6918 6923 6952 6950
+ 6922 51
+ 127 282
+ 6955 51
= 6956 1
+ 51 142
+ 17 6958
+ 127 319
+ 51 128
= 6960 6961
+ 142 8
+ 5 143
= 6963 6964
all 6965
spec 34 17 2324
spec 6966 51 6967
spec 6962 142 6968
+ 142 51
+ 17 6970
+ 282 51
+ 127 6972
= 6973 128
spec 3453 51 3454
refl 6971
law 6976
subst 6974 6970 6958 6975 6977
+ 6955 1
+ 127 3451
= 6979 6980
+ 142 5
+ 6982 1
= 6983 6963
all 6984
spec 23 17 2324
spec 6985 142 6986
spec 6981 51 6987
subst 6957 6971 6959 6978 6988
subst 6957 6959 6923 6969 6989
s 6922
= 1 6956
+ 6922 0
s 6993
+ 6955 0
s 6995
= 6996 208
add0 6922
law 6998
refl 6994
law 7000
subst 6997 6993 6922 6999 7001
addS 6922 0
law 7003
subst 6957 6994 6991 7002 7004
refl 6954
law 7006
subst 6992 6954 6991 7005 7007
= 6920 208
refl 6917
law 7010
subst 7009 148 6922 6933 7011
subst 6921 6991 6954 7008 7012
subst 6921 6954 6923 6990 7013
subst 6921 6923 6918 6953 7014
+ 810 606
= 184 7016
imp 7017 89
all 7018
imp 7019 89
imp 7020 1901
all 7021
all 7022
+ 606 282
s 7024
* 7025 5
s 7026
= 6143 7027
imp 7028 89
all 7029
imp 7030 89
* 1 7027
+ 7032 6141
= 17 7033
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
imp 7031 7038
imp 7039 89
imp 7040 89
imp 7023 7041
imp 7042 89
imp 7043 89
imp 262 7044
imp 7045 89
imp 7046 89
all 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
+ 1885 777
= 184 7053
imp 7054 89
all 7055
imp 7056 89
imp 7057 2557
all 7058
all 7059
s 1962
* 7061 5
s 7062
= 752 7063
imp 7064 89
all 7065
imp 7066 89
* 1 7063
+ 7068 127
= 17 7069
imp 7070 89
all 7071
imp 7072 89
imp 7073 89
imp 7067 7074
imp 7075 89
imp 7076 89
imp 7060 7077
imp 7078 89
imp 7079 89
imp 262 7080
imp 7081 89
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
all 7086
imp 7087 89
s 7053
= 184 7089
imp 7090 89
all 7091
imp 7092 89
imp 7093 2557
all 7094
all 7095
* 127 810
s 7097
+ 7098 1
s 7061
* 7100 5
s 7101
= 7099 7102
imp 7103 89
all 7104
imp 7105 89
* 1 7102
+ 7107 7097
= 17 7108
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
imp 7106 7113
imp 7114 89
imp 7115 89
imp 7096 7116
imp 7117 89
imp 7118 89
imp 262 7119
imp 7120 89
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
all 7125
imp 7126 89
imp 7088 7127
imp 880 3643
all 7129
all 7130
* 127 1885
s 7132
+ 7133 1
= 7134 889
imp 7135 89
all 7136
imp 7137 89
+ 894 7132
= 17 7139
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
imp 7138 7144
imp 7145 89
imp 7146 89
imp 7131 7147
imp 7148 89
imp 7149 89
imp 262 7150
imp 7151 89
imp 7152 89
all 7153
imp 7154 89
imp 7155 89
all 7156
imp 7157 89
imp 3657 7158
all 7159
spec 917 282 2324
spec 7160 148 7161
spec 7128 341 7162
= 6323 7063
imp 7164 89
all 7165
imp 7166 89
+ 7068 6321
= 17 7168
imp 7169 89
all 7170
imp 7171 89
imp 7172 89
imp 7167 7173
imp 7174 89
imp 7175 89
imp 7060 7176
imp 7177 89
imp 7178 89
imp 262 7179
imp 7180 89
imp 7181 89
all 7182
imp 7183 89
imp 7184 89
all 7185
imp 7186 89
imp 6735 7187
spec 7188 1 2324
mp 2535 7189 2324
mp 7052 7163 7190
subst 6916 6917 6918 7015 7191
subst 6846 6847 163 6889 7192
intro 7193
mp 3319 2324 2324
intro 7195
intro 7196
mp 3321 2324 7197
intro 7198
dne 7199
mp 3319 7194 7200
intro 7201
mp 2535 2324 2324
intro 7203
intro 7204
mp 3321 2324 7205
intro 7206
dne 7207
mp 2535 7202 7208
intro 7209
mp 3322 7210 2324
mp 6810 2324 7211
intro 7212
gen 7213
mp 3324 6772 7214
intro 7215
dne 7216
intro 7217
gen 7218
intro 7219
gen 7220
mp 6592 6710 7221
intro 7222
gen 7223
gen 7224
gen 7225
mp 2008 6551 7226
intro 7227
= 8 648
imp 7229 89
all 7230
imp 7231 89
imp 7232 1919
imp 7233 89
imp 7234 89
all 7235
imp 7236 89
imp 927 7237
imp 1865 7238
all 7239
all 7240
imp 1928 7241
all 7242
imp 1961 1916
all 7244
imp 7245 89
imp 1248 7246
imp 7247 89
imp 7248 89
all 7249
imp 7250 89
imp 927 7251
imp 3259 7252
all 7253
all 7254
ind 1928
= 2 0
imp 7257 89
all 7258
imp 7259 89
imp 6603 1506
all 7261
imp 7262 89
imp 7260 7263
imp 7264 89
spec 7249 0 2324
spec 112 0 2324
mp 7260 2324 7267
subst 1916 51 1 6685 2324
intro 7269
gen 7270
mp 7262 7268 7271
intro 7272
mp 7265 7266 7273
intro 7274
intro 7275
= 70 51
imp 7277 89
all 7278
imp 7279 89
spec 947 5 2324
imp 6603 946
spec 993 17 2324
spec 7282 1 7283
mp 3259 7284 2324
subst 1042 1 51 7285 2324
mp 7280 7281 7286
mp 1117 7276 7287
intro 7288
intro 7289
gen 7290
gen 7291
mp 7255 7256 7292
imp 1006 1199
imp 7294 89
imp 7295 89
all 7296
spec 1235 5 2324
mp 1118 7298 2324
= 8 650
imp 7300 89
all 7301
imp 7302 89
imp 7303 5827
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
= 1363 127
imp 7309 89
all 7310
imp 455 2867
imp 2867 455
imp 7313 89
imp 7312 7314
spec 1244 1 2324
spec 1243 142 7316
mp 1006 7317 2324
mp 4386 7318 2324
mp 7312 2324 2324
intro 7320
intro 7321
mp 7315 7319 7322
intro 7323
dne 7324
= 184 3369
imp 7326 89
all 7327
imp 7328 89
imp 7329 1947
all 7330
all 7331
s 876
* 7333 5
s 7334
= 649 7335
imp 7336 89
all 7337
imp 7338 89
* 1 7335
+ 7340 142
= 17 7341
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
imp 7339 7346
imp 7347 89
imp 7348 89
imp 7332 7349
imp 7350 89
imp 7351 89
imp 262 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
all 7358
imp 7359 89
= 184 4321
imp 7361 89
all 7362
imp 7363 89
imp 7364 1901
all 7365
all 7366
s 1830
* 7368 5
s 7369
= 752 7370
imp 7371 89
all 7372
imp 7373 89
* 1 7370
+ 7375 127
= 17 7376
imp 7377 89
all 7378
imp 7379 89
imp 7380 89
imp 7374 7381
imp 7382 89
imp 7383 89
imp 7367 7384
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
= 70 599
imp 7396 89
all 7397
imp 7398 89
imp 927 7399
imp 7395 7400
= 341 606
imp 7402 89
all 7403
imp 7404 89
imp 1042 7405
imp 2972 7406
all 7407
spec 1883 1 2324
spec 1882 142 7409
mp 1006 7410 2324
spec 7408 386 7411
spec 7401 5 7412
mp 7360 7413 2324
= 70 142
imp 7415 89
all 7416
imp 7417 89
imp 1877 927
imp 7418 7419
spec 1046 1 2324
spec 1045 17 7421
spec 7420 5 7422
mp 503 7423 2324
mp 345 7424 2324
mp 371 7414 7425
mp 455 7325 7426
subst 584 1 142 7427 2324
= 8 876
imp 7429 89
all 7430
imp 7431 89
imp 3657 4235
all 7433
imp 7434 89
imp 7432 7435
imp 7436 89
imp 7437 89
all 7438
imp 7439 89
imp 3585 89
all 7441
spec 6124 142 6125
= 8 1830
imp 7444 89
all 7445
imp 7446 89
= 599 1
imp 3800 7448
all 7449
imp 7450 89
imp 7447 7451
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
imp 4320 5848
imp 7457 89
imp 7458 89
all 7459
= 8 777
imp 7461 89
all 7462
imp 7463 89
imp 3873 4141
all 7465
imp 7466 89
imp 7464 7467
imp 7468 89
imp 7469 89
all 7470
imp 7471 89
imp 1042 7472
imp 5986 7473
= 184 3627
imp 7475 89
all 7476
imp 7477 89
imp 7478 3786
all 7479
all 7480
s 1885
* 7482 5
s 7483
= 752 7484
imp 7485 89
all 7486
imp 7487 89
* 1 7484
+ 7489 127
= 17 7490
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
imp 7488 7495
imp 7496 89
imp 7497 89
imp 7481 7498
imp 7499 89
imp 7500 89
imp 262 7501
imp 7502 89
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
all 7507
imp 7508 89
= 8 810
imp 7510 89
all 7511
imp 7512 89
imp 6491 1916
all 7514
imp 7515 89
imp 7513 7516
imp 7517 89
imp 7518 89
all 7519
imp 7520 89
imp 927 7521
imp 7509 7522
all 7523
spec 7524 5 2324
spec 7474 1 7525
mp 3585 7526 2324
= 1363 142
imp 7528 89
all 7529
spec 343 1 2324
= 777 208
imp 7532 89
all 7533
= 606 0
imp 7535 89
spec 213 606 2324
= 0 606
= 319 777
imp 7539 89
all 7540
imp 7541 89
imp 332 2604
spec 204 0 2324
spec 7543 606 7544
= 247 777
imp 7546 89
all 7547
imp 7548 89
spec 4935 606 4940
mp 4933 7550 4942
= 59 810
imp 7552 89
all 7553
imp 7554 89
= 1 777
imp 999 7556
imp 7555 7557
all 7558
imp 7559 89
imp 7549 7560
mp 7549 2324 2324
intro 7562
intro 7563
mp 7561 2324 7564
intro 7565
dne 7566
mp 7549 7551 7567
mp 7542 7545 7568
refl 606
law 7570
subst 7556 606 0 2324 7571
mp 7538 7569 7572
intro 7573
mp 7536 7537 7574
= 163 17
* 163 208
= 7577 235
* 161 208
* 127 208
= 7579 7580
= 161 127
imp 7581 7582
* 1970 208
= 7584 236
= 1970 5
imp 7585 7586
all 7587
spec 244 163 2324
spec 7588 17 7589
spec 7583 1 7590
* 161 1
= 7592 341
* 161 810
= 7594 1
* 6362 5
* 17 777
* 810 142
* 7598 17
= 7599 1
= 5361 1
s 3627
= 184 7602
imp 7603 89
all 7604
imp 7605 89
imp 7606 3786
all 7607
all 7608
s 7482
* 7610 5
s 7611
= 4210 7612
imp 7613 89
all 7614
imp 7615 89
* 1 7612
+ 7617 777
= 17 7618
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
imp 7616 7623
imp 7624 89
imp 7625 89
imp 7609 7626
imp 7627 89
imp 7628 89
imp 262 7629
imp 7630 89
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
all 7635
imp 7636 89
= 2131 7484
imp 7638 89
all 7639
imp 7640 89
+ 7489 282
= 17 7642
imp 7643 89
all 7644
imp 7645 89
imp 7646 89
imp 7641 7647
imp 7648 89
imp 7649 89
imp 7481 7650
imp 7651 89
imp 7652 89
imp 262 7653
imp 7654 89
imp 7655 89
all 7656
imp 7657 89
imp 7658 89
all 7659
imp 7660 89
= 184 3770
imp 7662 89
all 7663
imp 7664 89
imp 7665 3859
all 7666
all 7667
s 2541
* 7669 5
s 7670
= 2183 7671
imp 7672 89
all 7673
imp 7674 89
* 1 7671
+ 7676 599
= 17 7677
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
imp 7675 7682
imp 7683 89
imp 7684 89
imp 7668 7685
imp 7686 89
imp 7687 89
imp 262 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
s 3770
= 184 7697
imp 7698 89
all 7699
imp 7700 89
imp 7701 3859
all 7702
all 7703
s 7669
* 7705 5
s 7706
= 752 7707
imp 7708 89
all 7709
imp 7710 89
* 1 7707
+ 7712 127
= 17 7713
imp 7714 89
all 7715
imp 7716 89
imp 7717 89
imp 7711 7718
imp 7719 89
imp 7720 89
imp 7704 7721
imp 7722 89
imp 7723 89
imp 262 7724
imp 7725 89
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
= 1 7097
imp 7732 7733
imp 7696 7734
= 184 3843
imp 7736 89
all 7737
imp 7738 89
imp 7739 6477
all 7740
all 7741
* 7602 5
s 7743
= 649 7744
imp 7745 89
all 7746
imp 7747 89
* 1 7744
+ 7749 142
= 17 7750
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
imp 7748 7755
imp 7756 89
imp 7757 89
imp 7742 7758
imp 7759 89
imp 7760 89
imp 262 7761
imp 7762 89
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
all 7767
imp 7768 89
s 3843
= 184 7770
imp 7771 89
all 7772
imp 7773 89
imp 7774 6477
all 7775
all 7776
s 7602
* 7778 5
s 7779
= 752 7780
imp 7781 89
all 7782
imp 7783 89
* 1 7780
+ 7785 127
= 17 7786
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
imp 7784 7791
imp 7792 89
imp 7793 89
imp 7777 7794
imp 7795 89
imp 7796 89
imp 262 7797
imp 7798 89
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
= 1 1886
imp 7805 7806
imp 7769 7807
all 7808
v n16
* 5 7810
s 7811
+ 7812 1
= 7813 288
imp 7814 89
all 7815
imp 7816 89
+ 293 7811
= 142 7818
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
imp 7817 7823
imp 7824 89
imp 281 7825
imp 1741 7826
all 7827
all 7828
imp 7829 1812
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
imp 1834 7826
all 7841
all 7842
imp 7843 1854
imp 7844 89
imp 7845 89
imp 262 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
imp 7851 89
all 7852
imp 7853 89
= 1 2542
imp 7854 7855
imp 7840 7856
all 7857
all 7858
spec 1872 777 2324
spec 7859 606 7860
spec 7809 17 7861
spec 7735 282 7862
mp 7661 7863 2324
mp 7637 7864 2324
subst 7601 282 7597 7865 2324
* 1 17
= 7599 7867
refl 7596
law 7869
subst 7868 6362 599 2324 7870
subst 7600 3481 7597 7866 7871
* 127 777
* 5 7873
= 1 7599
* 7873 5
* 142 810
* 7877 17
= 7878 1
* 127 1742
* 17 810
* 142 7881
= 7882 1
* 1866 777
* 1626 1
* 17 1396
= 7885 7886
* 163 1
* 127 59
= 7888 7889
all 7890
spec 86 5 2324
spec 7891 127 7892
spec 7887 777 7893
* 163 777
* 1 810
= 7594 7896
spec 5111 5 5112
refl 7895
law 7899
subst 7897 163 1866 7898 7900
= 1 7594
* 142 70
= 7592 7903
spec 6879 5 6880
spec 7904 777 7905
subst 7902 7895 7880 7906 7900
subst 7883 7895 7884 7901 7907
subst 7883 7884 7874 7894 7908
* 777 5
* 127 7910
* 810 17
* 142 7912
= 7913 1396
* 810 1
= 7915 7896
spec 66 777 2324
spec 7916 5 7917
refl 7911
law 7919
subst 7914 7910 1742 7918 7920
* 7877 1
* 142 7915
= 7922 7923
spec 6879 777 6880
spec 7924 5 7925
subst 7879 7911 7880 7921 7926
subst 7879 7880 7874 7909 7927
spec 7916 127 7917
subst 7868 6362 7873 7929 7870
subst 7600 7876 7874 7928 7930
subst 7875 7596 7874 7931 7870
subst 7595 7884 7874 7894 7901
subst 7595 7874 7596 7932 7933
subst 7595 7596 7597 7872 7934
subst 7593 777 208 2324 7935
mp 7578 7591 7936
mp 7576 2324 7937
intro 7938
gen 7939
mp 7534 7575 7940
intro 7941
dne 7942
mp 924 7531 7943
intro 7944
mp 345 2324 7945
intro 7946
gen 7947
mp 7530 2324 7948
intro 7949
dne 7950
mp 927 7527 7951
= 8 3369
imp 7953 89
all 7954
imp 7955 89
= 606 1
imp 3873 7957
all 7958
imp 7959 89
imp 7956 7960
imp 7961 89
imp 7962 89
all 7963
imp 7964 89
= 7 1830
imp 7966 89
all 7967
imp 7968 89
imp 880 3786
all 7970
all 7971
imp 7972 1726
imp 7973 89
imp 7974 89
imp 262 7975
imp 7976 89
imp 7977 89
all 7978
imp 7979 89
imp 7980 89
all 7981
imp 7982 89
imp 7983 7448
all 7984
imp 7985 89
imp 7969 7986
imp 7987 89
spec 7963 208 2324
spec 190 1 2324
spec 189 599 7990
mp 4320 7991 2324
mp 7969 2324 7992
imp 6068 89
all 7994
imp 6491 89
all 7996
imp 7997 89
spec 922 777 2324
spec 7998 5 7999
= 606 5
= 777 1
* 1885 282
= 8003 1
* 1885 5
= 8005 1
imp 1834 3859
all 8007
all 8008
= 649 1840
imp 8010 89
all 8011
imp 8012 89
+ 1845 142
= 17 8014
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
imp 8013 8019
imp 8020 89
imp 8021 89
imp 8009 8022
imp 8023 89
imp 8024 89
imp 262 8025
imp 8026 89
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
all 8031
imp 8032 89
imp 2012 6477
all 8034
all 8035
imp 8036 2031
imp 8037 89
imp 8038 89
imp 262 8039
imp 8040 89
imp 8041 89
all 8042
imp 8043 89
imp 8044 89
all 8045
imp 8046 89
imp 7329 6477
all 8048
all 8049
= 752 7335
imp 8051 89
all 8052
imp 8053 89
+ 7340 127
= 17 8055
imp 8056 89
all 8057
imp 8058 89
imp 8059 89
imp 8054 8060
imp 8061 89
imp 8062 89
imp 8050 8063
imp 8064 89
imp 8065 89
imp 262 8066
imp 8067 89
imp 8068 89
all 8069
imp 8070 89
imp 8071 89
all 8072
imp 8073 89
imp 8074 7806
imp 8047 8075
imp 2927 7826
all 8077
all 8078
imp 8079 6010
imp 8080 89
imp 8081 89
imp 262 8082
imp 8083 89
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
imp 7364 7826
all 8091
all 8092
imp 8093 7384
imp 8094 89
imp 8095 89
imp 262 8096
imp 8097 89
imp 8098 89
all 8099
imp 8100 89
imp 8101 89
all 8102
imp 8103 89
imp 8104 7855
imp 8090 8105
all 8106
v n17
* 5 8108
s 8109
+ 8110 1
= 8111 288
imp 8112 89
all 8113
imp 8114 89
+ 293 8109
= 142 8116
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
imp 8115 8121
imp 8122 89
imp 281 8123
imp 1741 8124
all 8125
all 8126
imp 8127 1812
imp 8128 89
imp 8129 89
imp 262 8130
imp 8131 89
imp 8132 89
all 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
imp 1834 8124
all 8139
all 8140
imp 8141 1854
imp 8142 89
imp 8143 89
imp 262 8144
imp 8145 89
imp 8146 89
all 8147
imp 8148 89
imp 8149 89
all 8150
imp 8151 89
= 1 3628
imp 8152 8153
imp 8138 8154
all 8155
all 8156
spec 1872 810 2324
spec 8157 17 8158
spec 8107 1 8159
spec 8076 5 8160
mp 6068 8161 2324
mp 8033 8162 2324
subst 1203 5 7896 8163 3407
* 1885 1
* 1 1885
= 8165 8166
spec 66 810 2324
spec 8167 1 8168
subst 8006 7896 5 8164 8169
= 8003 8165
imp 8036 2492
imp 8172 89
imp 8173 89
imp 262 8174
imp 8175 89
imp 8176 89
all 8177
imp 8178 89
imp 8179 89
all 8180
imp 8181 89
imp 8182 4235
spec 8183 1 2324
mp 6068 8184 2324
refl 7598
law 8186
subst 8171 142 1 8185 8187
subst 8004 7915 5 8170 8188
= 1 8003
subst 8190 7598 606 2324 8187
subst 8002 7598 5 8189 8191
mp 8001 2324 8192
intro 8193
gen 8194
mp 7995 8000 8195
intro 8196
dne 8197
intro 8198
gen 8199
mp 7985 7993 8200
intro 8201
mp 7988 7989 8202
intro 8203
intro 8204
mp 5847 2324 2324
intro 8206
intro 8207
mp 7457 2324 8208
intro 8209
dne 8210
mp 5847 8205 8211
intro 8212
mp 4320 2324 2324
intro 8214
intro 8215
mp 7457 2324 8216
intro 8217
dne 8218
mp 4320 8213 8219
intro 8220
mp 7458 8221 2324
mp 7965 2324 8222
intro 8223
gen 8224
mp 7460 7952 8225
intro 8226
dne 8227
mp 7456 2324 8228
intro 8229
gen 8230
mp 7442 7443 8231
intro 8232
dne 8233
mp 7440 2324 8234
intro 8235
gen 8236
mp 7311 7428 8237
intro 8238
dne 8239
intro 8240
mp 503 2324 2324
intro 8242
intro 8243
mp 7294 2324 8244
intro 8245
dne 8246
mp 503 8241 8247
intro 8248
mp 1006 2324 2324
intro 8250
intro 8251
mp 7294 2324 8252
intro 8253
dne 8254
mp 1006 8249 8255
intro 8256
mp 7295 8257 2324
mp 7308 2324 8258
intro 8259
gen 8260
mp 7297 7299 8261
intro 8262
dne 8263
mp 7237 2324 8264
intro 8265
= 2 386
imp 8267 89
all 8268
imp 8269 89
imp 4454 1506
all 8271
imp 8272 89
imp 8270 8273
imp 8274 89
spec 7235 0 2324
spec 112 183 2324
mp 8270 2324 8277
imp 266 1901
all 8279
all 8280
imp 8281 980
imp 8282 89
imp 8283 89
imp 262 8284
imp 8285 89
imp 8286 89
all 8287
imp 8288 89
imp 8289 89
all 8290
imp 8291 89
imp 8292 946
spec 993 142 2324
spec 8293 1 8294
mp 4454 8295 2324
subst 1000 1 51 8296 3265
subst 1916 51 1 8297 2324
intro 8298
gen 8299
mp 8272 8278 8300
intro 8301
mp 8275 8276 8302
intro 8303
mp 7237 2324 8304
intro 8305
mp 1118 8266 8306
intro 8307
dne 8308
intro 8309
intro 8310
gen 8311
gen 8312
intro 8313
gen 8314
mp 7243 7293 8315
intro 8316
gen 8317
mp 1931 7228 8318
intro 8319
imp 1737 1878
all 8321
imp 1880 8322
all 8323
imp 1042 345
imp 991 8325
all 8326
ind 1880
subst 998 17 51 2324 4798
mp 2625 2626 8329
intro 8330
= 341 51
imp 8332 89
all 8333
imp 8334 89
spec 947 17 2324
subst 1877 1 51 3263 2324
mp 8335 8336 8337
mp 2391 8331 8338
intro 8339
dne 8340
intro 8341
intro 8342
gen 8343
mp 8327 8328 8344
imp 7530 89
imp 8346 89
imp 4185 89
= 1363 2814
imp 8349 89
all 8350
imp 8351 89
imp 8348 8346
imp 8352 8353
imp 8353 8352
imp 8355 89
imp 8354 8356
= 3482 69
imp 8358 89
all 8359
imp 8360 89
= 3482 17
imp 8362 89
all 8363
imp 8364 89
imp 8365 89
= 3482 5
imp 8367 89
all 8368
imp 8369 89
imp 8366 8370
imp 8361 8371
imp 8371 8361
imp 8373 89
imp 8372 8374
imp 8375 89
imp 4404 8376
= 247 606
imp 8378 89
all 8379
imp 8380 89
= 59 777
imp 8382 89
all 8383
imp 8384 89
= 1 606
imp 999 8386
imp 8385 8387
all 8388
imp 8389 89
imp 8381 8390
imp 8391 89
* 606 1
= 8393 69
imp 8394 89
all 8395
imp 8396 89
= 8393 17
imp 8398 89
all 8399
imp 8400 89
imp 8401 89
= 8393 5
imp 8403 89
all 8404
imp 8405 89
imp 8402 8406
imp 8397 8407
imp 8407 8397
imp 8409 89
imp 8408 8410
imp 8411 89
imp 8392 8412
all 8413
spec 1712 142 2324
spec 8414 1 8415
spec 8377 127 8416
mp 4386 8417 2324
mp 8354 2324 2324
intro 8419
intro 8420
mp 8357 8418 8421
intro 8422
dne 8423
imp 1837 8022
imp 8425 89
imp 8426 89
imp 262 8427
imp 8428 89
imp 8429 89
all 8430
imp 8431 89
imp 8432 89
all 8433
imp 8434 89
imp 7332 8063
imp 8436 89
imp 8437 89
imp 262 8438
imp 8439 89
imp 8440 89
all 8441
imp 8442 89
imp 8443 89
all 8444
imp 8445 89
= 1 2814
imp 8446 8447
imp 2042 8448
imp 2930 6010
imp 8450 89
imp 8451 89
imp 262 8452
imp 8453 89
imp 8454 89
all 8455
imp 8456 89
imp 8457 89
all 8458
imp 8459 89
= 1 283
imp 7395 8461
imp 8460 8462
all 8463
imp 1834 2557
all 8465
all 8466
imp 8467 1854
imp 8468 89
imp 8469 89
imp 262 8470
imp 8471 89
imp 8472 89
all 8473
imp 8474 89
imp 8475 89
all 8476
imp 8477 89
= 1 949
imp 8478 8479
imp 5931 8480
all 8481
all 8482
spec 1872 127 2324
spec 8483 17 8484
spec 8464 1 8485
spec 8449 5 8486
mp 1787 8487 2324
mp 8435 8488 2324
subst 8370 5 1788 8489 2324
mp 8352 8424 8490
= 3482 282
imp 8492 89
all 8493
imp 8494 89
imp 8370 8495
imp 2503 8496
spec 8497 1 2324
mp 1787 8498 2324
mp 4185 8499 2324
mp 8346 2324 8500
intro 8501
mp 8348 8491 8502
mp 8346 2324 8503
intro 8504
mp 8346 2324 2324
intro 8506
mp 8347 8505 8507
intro 8508
dne 8509
mp 8346 2324 8510
intro 8511
gen 8512
mp 5823 5824 8513
intro 8514
dne 8515
intro 8516
intro 8517
gen 8518
intro 8519
gen 8520
mp 8324 8345 8521
intro 8522
gen 8523
gen 8524
mp 1884 8320 8525
intro 8526
* 142 599
s 8528
+ 8529 1
= 8530 1840
imp 8531 89
all 8532
imp 8533 89
+ 1845 8528
= 17 8535
imp 8536 89
all 8537
imp 8538 89
imp 8539 89
imp 8534 8540
imp 8541 89
imp 8542 89
imp 1837 8543
imp 8544 89
imp 8545 89
imp 262 8546
imp 8547 89
imp 8548 89
all 8549
imp 8550 89
imp 8551 89
all 8552
imp 8553 89
imp 8446 119
imp 7360 8555
= 649 7370
imp 8557 89
all 8558
imp 8559 89
+ 7375 142
= 17 8561
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
imp 8560 8566
imp 8567 89
imp 8568 89
imp 7367 8569
imp 8570 89
imp 8571 89
imp 262 8572
imp 8573 89
imp 8574 89
all 8575
imp 8576 89
imp 8577 89
all 8578
imp 8579 89
imp 7395 119
imp 8580 8581
all 8582
imp 2585 119
imp 5931 8584
all 8585
all 8586
spec 1828 127 2324
spec 8587 183 8588
spec 8583 1 8589
spec 8556 1866 8590
mp 1865 8591 2324
* 127 606
s 8593
+ 8594 1
= 8595 7335
imp 8596 89
all 8597
imp 8598 89
+ 7340 8593
= 17 8600
imp 8601 89
all 8602
imp 8603 89
imp 8604 89
imp 8599 8605
imp 8606 89
imp 8607 89
imp 7332 8608
imp 8609 89
imp 8610 89
imp 262 8611
imp 8612 89
imp 8613 89
all 8614
imp 8615 89
imp 8616 89
all 8617
imp 8618 89
imp 2503 8619
imp 880 1901
all 8621
all 8622
s 7873
+ 8624 1
= 8625 889
imp 8626 89
all 8627
imp 8628 89
+ 894 7873
= 17 8630
imp 8631 89
all 8632
imp 8633 89
imp 8634 89
imp 8629 8635
imp 8636 89
imp 8637 89
imp 8623 8638
imp 8639 89
imp 8640 89
imp 262 8641
imp 8642 89
imp 8643 89
all 8644
imp 8645 89
imp 8646 89
all 8647
imp 8648 89
imp 1915 8649
all 8650
spec 917 127 2324
spec 8651 17 8652
spec 8620 5 8653
mp 1823 8654 2324
mp 8554 8592 8655
intro 8656
intro 8657
gen 8658
gen 8659
gen 8660
gen 8661
mp 1873 8527 8662
intro 8663
imp 1865 119
imp 8435 8665
all 8666
all 8667
imp 1827 8668
all 8669
= 649 249
imp 8671 89
all 8672
imp 8673 89
+ 254 142
= 17 8675
imp 8676 89
all 8677
imp 8678 89
imp 8679 89
imp 8674 8680
imp 8681 89
imp 8682 89
imp 3248 8683
imp 8684 89
imp 8685 89
imp 262 8686
imp 8687 89
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
all 8692
imp 8693 89
imp 3259 119
imp 8694 8695
all 8696
all 8697
ind 1827
subst 1000 1 51 7285 3265
spec 7282 5 7283
mp 8694 8701 2324
subst 1506 51 1 8700 8702
intro 8703
intro 8704
gen 8705
gen 8706
mp 8698 8699 8707
= 17 3295
imp 8709 89
imp 2503 8710
imp 8711 89
imp 8712 89
all 8713
imp 2957 3320
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
imp 8446 8719
imp 8623 1726
imp 8721 89
imp 8722 89
imp 262 8723
imp 8724 89
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
all 8729
imp 8730 89
imp 2585 6738
imp 8732 89
imp 8733 89
all 8734
imp 8735 89
imp 8731 8736
all 8737
spec 1798 127 2324
spec 8738 17 8739
spec 8720 5 8740
mp 8435 8741 2324
= 17 3318
imp 8743 89
imp 2957 8744
imp 8745 89
imp 8746 89
all 8747
imp 3585 6738
imp 8749 89
imp 8750 89
all 8751
imp 8752 89
imp 7395 8753
spec 6768 127 6769
spec 8754 5 8755
mp 7360 8756 2324
= 127 17
* 17 599
= 8759 1
mp 8743 2324 2324
intro 8761
intro 8762
mp 8745 2324 8763
intro 8764
dne 8765
subst 1276 17 3318 8766 4801
= 8759 6736
= 2131 3560
imp 8769 89
all 8770
imp 8771 89
+ 3565 282
= 17 8773
imp 8774 89
all 8775
imp 8776 89
imp 8777 89
imp 8772 8778
imp 8779 89
imp 8780 89
imp 3558 8781
imp 8782 89
imp 8783 89
imp 262 8784
imp 8785 89
imp 8786 89
all 8787
imp 8788 89
imp 8789 89
all 8790
imp 8791 89
imp 3585 1506
imp 8792 8793
imp 5959 6227
imp 8795 89
imp 8796 89
imp 262 8797
imp 8798 89
imp 8799 89
all 8800
imp 8801 89
imp 8802 89
all 8803
imp 8804 89
imp 5986 119
imp 8805 8806
all 8807
spec 8808 5 2324
spec 8794 1 8809
= 127 283
imp 8811 89
imp 8460 8812
mp 8460 2324 2324
intro 8814
intro 8815
mp 8813 2324 8816
intro 8817
dne 8818
mp 8460 8810 8819
mp 2957 2324 2324
intro 8821
intro 8822
mp 8745 2324 8823
intro 8824
dne 8825
mp 2957 8820 8826
refl 283
law 8828
subst 8768 5 1 8827 8829
subst 8760 3318 17 8767 8830
mp 8811 2324 2324
intro 8832
intro 8833
mp 8813 2324 8834
intro 8835
dne 8836
subst 4141 283 17 8831 8837
mp 8758 2324 8838
intro 8839
gen 8840
mp 8748 8757 8841
intro 8842
dne 8843
mp 37 2324 8844
intro 8845
gen 8846
mp 8714 8742 8847
intro 8848
dne 8849
intro 8850
intro 8851
gen 8852
gen 8853
intro 8854
gen 8855
mp 8670 8708 8856
gen 8857
mp 1829 8664 8858
intro 8859
imp 8714 89
= 127 3318
imp 8862 89
imp 2957 8863
imp 8864 89
imp 8865 89
all 8866
imp 8867 89
* 650 17
s 8869
= 7 8870
imp 8871 89
all 8872
imp 8873 89
* 1 8870
+ 8875 5
= 127 8876
imp 8877 89
all 8878
imp 8879 89
imp 8880 89
imp 8874 8881
imp 8882 89
imp 8883 89
all 8884
= 282 274
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
imp 272 8890
imp 8891 89
imp 8892 89
all 8893
imp 8894 89
all 8895
spec 423 5 2324
spec 8896 1 8897
spec 421 127 8898
= 142 6736
imp 8900 89
imp 3585 8901
imp 8902 89
imp 8903 89
all 8904
imp 8905 89
spec 8904 1 2324
= 142 255
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
imp 253 8912
imp 8913 89
= 599 274
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
imp 272 8919
imp 8920 89
= 599 1939
imp 8922 89
all 8923
imp 8924 89
imp 8925 89
imp 1938 8926
imp 8927 89
imp 8921 8928
imp 2012 8929
all 8930
all 8931
= 184 2017
imp 8933 89
all 8934
imp 8935 89
+ 2022 17
= 142 8937
imp 8938 89
all 8939
imp 8940 89
imp 8941 89
imp 8936 8942
imp 8943 89
imp 8944 89
imp 8932 8945
imp 8946 89
imp 8947 89
imp 8914 8948
imp 8949 89
imp 8950 89
all 8951
imp 8952 89
spec 2955 17 2324
s 4840
= 247 8955
imp 8956 89
all 8957
imp 8958 89
* 1 8955
+ 8960 51
= 127 8961
imp 8962 89
all 8963
imp 8964 89
imp 8965 89
imp 8959 8966
imp 8967 89
* 286 142
s 8969
= 1744 8970
imp 8971 89
all 8972
imp 8973 89
* 1 8970
+ 8975 1742
= 282 8976
imp 8977 89
all 8978
imp 8979 89
imp 8980 89
imp 8974 8981
imp 8982 89
imp 834 8983
imp 1741 8984
all 8985
all 8986
imp 8987 8884
imp 8988 89
imp 8989 89
imp 8968 8990
imp 8991 89
spec 8951 5 2324
mp 8968 2324 2324
= 752 3369
imp 8995 89
all 8996
imp 8997 89
= 7 471
imp 8999 89
all 9000
imp 9001 89
* 1 471
+ 9003 5
= 599 9004
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
imp 9002 9009
imp 9010 89
* 1098 282
s 9012
= 1934 9013
imp 9014 89
all 9015
imp 9016 89
* 1 9013
+ 9018 1932
= 599 9019
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
imp 9017 9024
imp 9025 89
imp 9011 9026
imp 8998 9027
* 286 599
s 9029
= 1888 9030
imp 9031 89
all 9032
imp 9033 89
* 1 9030
+ 9035 1886
= 606 9036
imp 9037 89
all 9038
imp 9039 89
imp 9040 89
imp 9034 9041
imp 9042 89
imp 615 9043
imp 7364 9044
all 9045
spec 9046 5 2324
spec 9028 1 9047
= 5356 1830
imp 9049 89
all 9050
imp 9051 89
= 752 777
imp 9053 89
all 9054
imp 9055 89
+ 777 1
= 9057 5
imp 9058 89
all 9059
imp 9060 89
= 752 5
imp 9062 89
all 9063
imp 9064 89
imp 9061 9065
imp 9056 9066
= 649 17
imp 9068 89
all 9069
imp 9070 89
= 649 5
imp 9072 89
all 9073
imp 9074 89
imp 123 9075
imp 9071 9076
all 9077
spec 140 6 2324
spec 9078 599 9079
spec 9067 876 9080
mp 1741 9081 2324
spec 117 599 2324
mp 9052 9082 9083
mp 1834 9048 9084
mp 834 9085 2324
intro 9086
intro 9087
gen 9088
gen 9089
mp 8987 2324 9090
mp 8883 9091 2324
intro 9092
mp 8989 8994 9093
intro 9094
mp 8992 8993 9095
intro 9096
mp 8953 8954 9097
intro 9098
mp 2957 2324 9099
* 1838 17
s 9101
= 951 9102
imp 9103 89
all 9104
imp 9105 89
* 1 9102
+ 9107 949
= 127 9108
imp 9109 89
all 9110
imp 9111 89
imp 9112 89
imp 9106 9113
imp 9114 89
= 649 9102
imp 9116 89
all 9117
imp 9118 89
+ 9107 142
= 127 9120
imp 9121 89
all 9122
imp 9123 89
imp 9124 89
imp 9119 9125
imp 9126 89
* 7333 127
s 9128
= 2131 9129
imp 9130 89
all 9131
imp 9132 89
* 1 9129
+ 9134 282
= 142 9135
imp 9136 89
all 9137
imp 9138 89
imp 9139 89
imp 9133 9140
imp 9141 89
= 7 9129
imp 9143 89
all 9144
imp 9145 89
+ 9134 5
= 142 9147
imp 9148 89
all 9149
imp 9150 89
imp 9151 89
imp 9146 9152
imp 9153 89
imp 9154 4141
imp 9142 9155
* 7368 142
s 9157
= 184 9158
imp 9159 89
all 9160
imp 9161 89
* 1 9158
+ 9163 17
= 282 9164
imp 9165 89
all 9166
imp 9167 89
imp 9168 89
imp 9162 9169
imp 9170 89
= 7 9158
imp 9172 89
all 9173
imp 9174 89
+ 9163 5
= 282 9176
imp 9177 89
all 9178
imp 9179 89
imp 9180 89
imp 9175 9181
imp 9182 89
imp 9183 119
imp 9171 9184
all 9185
= 184 471
imp 9187 89
all 9188
imp 9189 89
+ 9003 17
= 599 9191
imp 9192 89
all 9193
imp 9194 89
imp 9195 89
imp 9190 9196
imp 9197 89
imp 9011 119
imp 9198 9199
all 9200
all 9201
= 606 549
imp 9203 89
all 9204
imp 9205 89
imp 9206 89
imp 547 9207
imp 9208 89
= 606 704
imp 9210 89
all 9211
imp 9212 89
imp 9213 89
imp 703 9214
imp 9215 89
imp 9216 119
imp 9209 9217
all 9218
all 9219
all 9220
spec 717 17 2324
spec 9221 5 9222
spec 9202 648 9223
spec 9186 127 9224
spec 9156 3318 9225
mp 9127 9226 2324
= 2131 650
imp 9228 89
all 9229
imp 9230 89
= 2183 876
imp 9232 89
all 9233
imp 9234 89
* 876 127
s 9236
= 7 9237
imp 9238 89
all 9239
imp 9240 89
* 1 9237
+ 9242 5
= 142 9243
imp 9244 89
all 9245
imp 9246 89
imp 9247 89
imp 9241 9248
imp 9249 89
= 847 9129
imp 9251 89
all 9252
imp 9253 89
+ 9134 845
= 142 9255
imp 9256 89
all 9257
imp 9258 89
imp 9259 89
imp 9254 9260
imp 9261 89
imp 9250 9262
imp 9235 9263
imp 1834 8984
all 9265
spec 9266 142 2324
spec 9264 1 9267
spec 107 648 2324
mp 9231 9268 9269
mp 8883 9270 2324
mp 9115 9227 9271
mp 8862 9100 9272
intro 9273
mp 8865 8907 9274
intro 9275
mp 8906 2324 9276
intro 9277
gen 9278
mp 8885 8899 9279
intro 9280
dne 9281
intro 9282
mp 1725 2324 2324
intro 9284
intro 9285
mp 1727 2324 9286
intro 9287
dne 9288
mp 1725 9283 9289
intro 9290
mp 883 2324 2324
intro 9292
intro 9293
mp 1727 2324 9294
intro 9295
dne 9296
mp 883 9291 9297
intro 9298
mp 1728 2324 2324
intro 9300
intro 9301
mp 1730 2324 9302
intro 9303
dne 9304
mp 1728 9299 9305
intro 9306
mp 262 2324 2324
intro 9308
intro 9309
mp 1730 2324 9310
intro 9311
dne 9312
mp 262 9307 9313
intro 9314
mp 1731 9315 2324
mp 8868 2324 9316
intro 9317
gen 9318
mp 1733 2324 9319
intro 9320
dne 9321
mp 8861 2324 9322
intro 9323
gen 9324
mp 1736 2324 9325
intro 9326
dne 9327
intro 9328
gen 9329
gen 9330
gen 9331
mp 1799 8860 9332
intro 9333
imp 349 1042
imp 1042 349
imp 9336 89
imp 9335 9337
imp 584 1665
all 9339
imp 455 946
imp 371 9341
all 9342
= 59 161
imp 9344 89
all 9345
imp 9346 89
imp 9347 371
imp 371 9347
imp 9349 89
imp 9348 9350
imp 9351 89
imp 9343 9352
all 9353
spec 1691 5 2324
spec 9354 1 9355
spec 1689 17 9356
mp 2870 2324 2324
intro 9358
intro 9359
mp 2872 2324 9360
intro 9361
dne 9362
spec 2869 1 9363
mp 584 9364 2324
mp 999 9365 2324
subst 584 1 127 9366 2324
mp 1421 2324 9367
intro 9368
dne 9369
intro 9370
intro 9371
gen 9372
mp 9340 9357 9373
mp 9335 2324 2324
intro 9375
intro 9376
mp 9338 9374 9377
intro 9378
dne 9379
mp 349 9380 2324
intro 9381
intro 9382
mp 1705 2324 9383
= 70 7867
spec 66 5 2324
spec 9385 1 9386
subst 6681 59 64 9387 6689
= 1396 17
imp 9389 89
all 9390
imp 9391 89
= 1396 69
imp 9393 89
all 9394
imp 9395 89
imp 9392 9396
= 1363 17
imp 9398 89
all 9399
imp 9400 89
= 1363 69
imp 9402 89
all 9403
imp 9404 89
imp 9401 9405
all 9406
spec 352 17 2324
spec 9407 1 9408
spec 9397 5 9409
mp 1703 2324 2324
mp 1042 9410 9411
subst 1877 64 59 9388 9412
mp 349 2324 9413
intro 9414
= 1396 163
imp 9416 89
all 9417
imp 9418 89
imp 1421 9419
spec 9407 5 9408
spec 9420 1 9421
mp 345 9422 2324
mp 349 2324 9423
intro 9424
mp 1703 9415 9425
intro 9426
dne 9427
intro 9428
mp 1706 9384 9429
intro 9430
intro 9431
gen 9432
gen 9433
gen 9434
mp 1713 9334 9435
intro 9436
imp 1635 371
imp 371 1635
imp 9439 89
imp 9438 9440
= 59 5785
imp 9442 89
all 9443
imp 9444 89
imp 9445 503
imp 503 9445
imp 9447 89
imp 9446 9448
imp 9449 89
imp 9343 9450
imp 9347 584
imp 584 9347
imp 9453 89
imp 9452 9454
imp 9455 89
imp 1667 9456
all 9457
spec 1679 5 2324
spec 9458 17 9459
spec 9451 1 9460
mp 1683 9461 2324
mp 9438 2324 2324
intro 9463
intro 9464
mp 9441 9462 9465
intro 9466
dne 9467
* 5 17
= 341 1788
spec 66 17 2324
spec 9470 5 9471
subst 927 69 9469 9472 2324
mp 1635 9468 9473
intro 9474
mp 1684 2324 9475
= 1 436
subst 9477 69 9469 9472 4774
= 70 127
imp 9479 89
all 9480
imp 9481 89
= 70 163
imp 9483 89
all 9484
imp 9485 89
imp 9482 9486
spec 352 1 2324
spec 351 5 9488
spec 9487 17 9489
mp 371 9490 2324
subst 927 9469 69 9478 9491
intro 9492
mp 1685 9476 9493
intro 9494
intro 9495
gen 9496
gen 9497
gen 9498
mp 1692 9437 9499
intro 9500
= 59 163
imp 9502 89
all 9503
imp 9504 89
imp 503 945
imp 371 9506
all 9507
imp 9508 89
imp 1652 9509
imp 9510 89
imp 9511 89
imp 97 9512
imp 9513 89
= 55 127
imp 9515 89
all 9516
imp 9517 89
imp 584 945
imp 503 9519
all 9520
imp 9521 89
imp 9518 9522
imp 9523 89
imp 9524 89
imp 1652 9525
imp 9526 89
= 59 1490
imp 9528 89
all 9529
imp 9530 89
= 59 3456
imp 9532 89
all 9533
imp 9534 89
imp 9531 9535
imp 9347 9536
imp 9527 9537
= 55 142
imp 9539 89
all 9540
imp 9541 89
imp 455 945
imp 584 9543
all 9544
imp 9545 89
imp 9542 9546
imp 9547 89
imp 9548 89
imp 9518 9549
imp 9550 89
= 59 4679
imp 9552 89
all 9553
imp 9554 89
imp 1630 9555
imp 1635 9556
imp 9551 9557
all 9558
imp 1611 584
imp 455 9560
all 9561
imp 9562 89
imp 1603 9563
imp 9564 89
imp 9565 89
imp 1607 9566
imp 9567 89
imp 1625 1635
imp 1630 9569
imp 9568 9570
all 9571
all 9572
spec 1642 1 2324
spec 1641 5 9574
spec 9573 51 9575
spec 9559 17 9576
spec 9538 1 9577
spec 1663 1 2324
spec 1662 5 9579
mp 1667 9580 2324
mp 9514 9578 9581
= 7867 70
spec 9503 17 2324
= 1 163
spec 9470 1 9471
refl 70
law 9587
subst 9585 70 7867 9586 9588
mp 9583 9584 9589
intro 9590
mp 9505 9582 9591
mp 1671 9592 2324
subst 927 4679 17 4687 9593
intro 9594
mp 1672 2324 9595
= 70 1394
imp 9597 89
all 9598
imp 9599 89
imp 7418 9600
spec 351 17 9488
spec 9601 5 9602
mp 503 9603 2324
intro 9604
mp 1673 9596 9605
intro 9606
intro 9607
gen 9608
gen 9609
gen 9610
mp 1680 9501 9611
intro 9612
spec 97 5 2324
mp 1652 2324 9614
spec 97 1 2324
mp 97 2324 9616
spec 1644 1 2324
spec 1238 51 9618
spec 9339 1 2324
mp 503 9620 2324
mp 371 9621 2324
mp 946 9619 9622
intro 9623
intro 9624
gen 9625
mp 1655 9617 9626
intro 9627
mp 1658 9615 9628
intro 9629
intro 9630
gen 9631
gen 9632
mp 1664 9613 9633
intro 9634
spec 92 5 2324
subst 1042 5 1 2324 9636
intro 9637
gen 9638
gen 9639
mp 1645 9635 9640
intro 9641
= 59 2785
imp 9643 89
all 9644
imp 9645 89
= 59 884
imp 9647 89
all 9648
imp 9649 89
= 59 2831
imp 9651 89
all 9652
imp 9653 89
= 59 8528
imp 9655 89
all 9656
imp 9657 89
imp 9658 371
imp 9654 9659
all 9660
imp 9661 89
imp 9650 9662
imp 9663 89
imp 9664 89
imp 9646 9665
imp 9666 89
imp 9667 89
all 9668
= 59 2777
imp 9670 89
all 9671
imp 9672 89
imp 9673 1313
all 9674
imp 9675 89
imp 371 9676
imp 9677 89
imp 9678 89
imp 9654 9679
imp 9680 89
imp 9681 89
all 9682
imp 9683 89
spec 1583 2814 2324
spec 9684 1866 9685
= 70 5785
imp 9687 89
all 9688
imp 9689 89
= 341 884
imp 9691 89
all 9692
imp 9693 89
= 341 2785
imp 9695 89
all 9696
imp 9697 89
mp 9664 2324 2324
intro 9699
intro 9700
mp 9666 2324 9701
intro 9702
dne 9703
mp 9661 2324 2324
intro 9705
intro 9706
mp 9663 9704 9707
intro 9708
dne 9709
spec 9660 17 9710
= 1621 1621
spec 9696 282 2324
refl 1621
law 9714
mp 9712 9713 9715
intro 9716
mp 9698 9711 9717
= 1626 1626
spec 9692 142 2324
refl 1626
law 9721
mp 9719 9720 9722
intro 9723
mp 9694 9718 9724
* 142 282
= 341 9726
imp 9727 89
all 9728
imp 9729 89
= 70 9726
imp 9731 89
all 9732
imp 9733 89
imp 1042 1877
imp 1421 9735
imp 927 4185
imp 9401 9737
all 9738
spec 1046 17 2324
spec 9739 5 9740
spec 9736 5785 9741
= 341 8528
imp 9743 89
all 9744
imp 9745 89
= 341 2831
imp 9747 89
all 9748
imp 9749 89
* 282 606
= 59 9751
imp 9752 89
all 9753
imp 9754 89
imp 9755 503
imp 9673 9756
= 70 8528
imp 9758 89
all 9759
imp 9760 89
all 9757
imp 9762 89
imp 9761 9763
= 70 2831
imp 9765 89
all 9766
imp 9767 89
imp 9764 89
imp 9769 89
imp 9768 9770
mp 9769 2324 2324
intro 9772
intro 9773
mp 9771 2324 9774
intro 9775
dne 9776
mp 9762 2324 2324
intro 9778
intro 9779
mp 9764 9777 9780
intro 9781
dne 9782
spec 9757 17 9783
mp 9750 9784 2324
mp 9746 9785 2324
mp 345 9742 9786
* 282 599
= 59 9788
imp 9789 89
all 9790
imp 9791 89
* 4736 1
= 9793 1361
imp 9794 89
all 9795
imp 9796 89
imp 927 9797
* 4750 1
= 9799 3481
imp 9800 89
all 9801
imp 9802 89
imp 927 9803
all 9804
spec 1592 127 2324
spec 9805 1 9806
spec 9798 142 9807
imp 4397 1611
imp 8385 9809
= 1363 599
imp 9811 89
all 9812
imp 9813 89
all 9810
imp 9815 89
imp 9814 9816
= 1363 606
imp 9818 89
all 9819
imp 9820 89
imp 9817 89
imp 9822 89
imp 9821 9823
mp 9822 2324 2324
intro 9825
intro 9826
mp 9824 2324 9827
intro 9828
dne 9829
mp 9815 2324 2324
intro 9831
intro 9832
mp 9817 9830 9833
intro 9834
dne 9835
spec 9810 1 9836
= 6873 2831
imp 9838 89
all 9839
imp 9840 89
imp 1543 89
= 142 0
imp 9843 89
imp 9797 927
imp 9844 9845
= 282 0
imp 9847 89
imp 9803 927
imp 9848 9849
all 9850
spec 1598 127 2324
spec 9851 1 9852
spec 9846 599 9853
mp 9842 9854 2324
= 1 1394
subst 9856 341 5 2324 6526
mp 9768 2324 2324
intro 9858
intro 9859
mp 9771 2324 9860
intro 9861
dne 9862
subst 9673 5 341 9857 9863
mp 9841 9855 9864
mp 4397 9837 9865
= 6873 8528
imp 9867 89
all 9868
imp 9869 89
spec 9846 282 9853
mp 9842 9871 2324
mp 9761 2324 2324
intro 9873
intro 9874
mp 9764 9777 9875
intro 9876
dne 9877
subst 9755 5 341 9857 9878
mp 9870 9872 9879
mp 1611 9866 9880
mp 455 9808 9881
subst 9792 341 5 2324 9882
mp 9734 9787 9883
mp 9730 2324 9884
intro 9885
gen 9886
mp 1041 9725 9887
intro 9888
dne 9889
mp 9690 2324 9890
intro 9891
gen 9892
mp 9669 9686 9893
intro 9894
dne 9895
mp 1635 2324 9896
intro 9897
= 1 1631
= 1788 0
spec 49 17 2324
subst 9900 0 5 5601 9901
refl 9469
law 9903
subst 9899 9469 0 9902 9904
spec 102 1 2324
subst 927 0 9469 9905 9906
mp 1635 2324 9907
intro 9908
mp 1022 9898 9909
intro 9910
dne 9911
intro 9912
intro 9913
intro 9914
gen 9915
gen 9916
gen 9917
gen 9918
gen 9919
mp 1643 9642 9920
intro 9921
= 142 208
imp 9923 89
all 9924
spec 213 127 2324
mp 9842 9926 2324
* 161 282
= 9928 1
* 1490 5
* 2981 17
= 9931 1
subst 9932 161 1626 3466 2324
* 5 5785
= 1 9931
* 5785 5
* 9726 17
= 9937 1
* 127 2814
* 142 1621
= 9940 1
* 1866 142
spec 7887 142 7893
* 163 142
= 9928 3318
refl 9944
law 9946
subst 9945 163 1866 7898 9947
= 1 9928
spec 7904 142 7905
subst 9949 9944 9939 9950 9947
subst 9941 9944 9942 9948 9951
subst 9941 9942 9934 9943 9952
* 127 1394
* 142 4736
= 9955 1396
spec 3464 5 3465
refl 9954
law 9958
subst 9956 1394 2814 9957 9959
* 9726 1
* 142 1363
= 9961 9962
spec 6879 142 6880
spec 9963 5 9964
subst 9938 9954 9939 9960 9965
subst 9938 9939 9934 9953 9966
= 9931 7867
spec 3464 127 3465
refl 9930
law 9970
subst 9968 1490 5785 9969 9971
subst 9932 9936 9934 9967 9972
subst 9935 9930 9934 9973 9971
subst 9929 9942 9934 9943 9948
subst 9929 9934 9930 9974 9975
subst 9929 9930 1626 9933 9976
subst 7593 142 208 2324 9977
mp 7578 7591 9978
mp 7576 2324 9979
intro 9980
gen 9981
mp 9925 9927 9982
intro 9983
dne 9984
mp 924 7531 9985
intro 9986
mp 345 2324 9987
intro 9988
gen 9989
mp 1588 2324 9990
intro 9991
dne 9992
intro 9993
intro 9994
gen 9995
gen 9996
gen 9997
mp 1599 9922 9998
intro 9999
* 1490 1
= 10001 161
imp 10002 89
all 10003
imp 10004 89
spec 10003 1 2324
= 9930 1
* 127 70
* 142 163
= 10009 1396
refl 10008
law 10011
subst 10010 70 5 2324 10012
* 1 1631
= 1 10009
= 10009 1
* 127 7867
* 142 1866
= 10018 1
* 1 436
* 5 1490
= 10021 59
refl 10020
law 10023
subst 10022 436 1631 5113 10024
* 1788 17
spec 6863 17 6865
* 341 17
* 1394 127
= 10029 1788
refl 10028
law 10031
subst 10030 341 1788 6868 10032
= 1 10029
spec 6875 17 6881
subst 10034 10028 10017 10035 10032
subst 10019 10028 10026 10033 10036
subst 10019 10026 10020 10027 10037
subst 10019 10020 10014 10025 10038
subst 10010 70 7867 9586 10012
subst 10016 10017 10014 10039 10040
subst 10015 10008 10014 10041 10012
* 1631 1
= 9936 1
* 17 1788
= 9939 1
* 7867 127
* 1866 1
* 5 341
= 10048 10049
spec 85 17 6864
spec 10050 127 10051
* 70 127
= 9944 3295
refl 10053
law 10055
subst 10054 70 7867 9586 10056
= 1 9944
all 6875
spec 86 17 2324
spec 10059 1 10060
spec 7890 127 10061
subst 10058 10053 10045 10062 10056
subst 10046 10053 10047 10057 10063
subst 10046 10047 10014 10052 10064
* 17 341
= 9954 341
refl 10066
law 10068
subst 10067 341 1788 6868 10069
* 5785 1
* 127 1396
= 10071 10072
spec 10059 127 10060
spec 10073 1 10074
subst 10044 10066 10045 10070 10075
subst 10044 10045 10014 10065 10076
= 9930 64
refl 1585
law 10079
subst 10078 436 1631 5113 10080
subst 10007 10043 10014 10077 10081
subst 10007 10014 10008 10042 10082
subst 10007 10008 163 10013 10083
mp 1586 10006 10084
intro 10085
mp 10005 2324 10086
intro 10087
gen 10088
mp 926 2324 10089
intro 10090
dne 10091
intro 10092
gen 10093
gen 10094
gen 10095
mp 1593 10000 10096
intro 10097
imp 455 1313
all 10099
imp 10100 89
imp 371 10101
imp 10102 89
imp 10103 89
imp 584 10104
imp 10105 89
imp 10106 89
all 10107
imp 10108 89
imp 4721 10109
= 25 142
imp 10111 89
all 10112
imp 10113 89
imp 10114 1578
all 10115
spec 1581 5 2324
spec 10116 5 10117
spec 10110 1 10118
mp 4900 10119 4946
gen 10120
gen 10121
mp 1584 10098 10122
intro 10123
= 25 386
imp 10125 89
all 10126
imp 10127 89
imp 10128 1578
all 10129
all 10130
imp 1581 10131
all 10132
= 25 0
imp 10134 89
all 10135
imp 10136 89
imp 10137 1578
all 10138
all 10139
ind 1581
imp 503 1251
all 10142
imp 10143 89
imp 92 10144
imp 10145 89
imp 10146 89
imp 371 10147
imp 10148 89
spec 1576 1 2324
imp 6682 89
all 10151
imp 10152 89
imp 503 503
imp 371 10154
all 10155
imp 10156 89
imp 10153 10157
imp 10158 89
imp 10159 89
imp 927 10160
imp 10161 89
spec 1249 5 2324
mp 10137 10163 2324
subst 1203 5 0 10164 3407
spec 1259 1 2324
subst 10162 0 5 10165 10166
mp 10149 10150 10167
intro 10168
intro 10169
gen 10170
gen 10171
mp 10140 10141 10172
imp 1275 1000
= 1278 17
imp 10175 89
all 10176
imp 10177 89
imp 10178 89
imp 510 10179
imp 10180 89
imp 580 10181
imp 10182 89
imp 10174 10183
imp 10184 89
imp 10185 89
all 10186
spec 1311 1 2324
spec 1310 5 10188
imp 1569 89
all 10190
imp 10191 89
imp 1447 89
all 10193
imp 5916 1578
= 25 599
imp 10196 89
all 10197
imp 10198 89
imp 10199 1578
all 10200
spec 10201 1 2324
spec 10195 17 10202
= 7 648
imp 10204 89
all 10205
imp 10206 89
spec 355 1 2324
spec 354 127 10208
= 128 648
imp 10210 89
all 10211
imp 10212 89
imp 722 201
imp 1549 10214
= 752 17
imp 10216 89
all 10217
imp 10218 89
imp 123 9065
imp 10219 10220
all 10221
spec 140 208 2324
spec 10222 17 10223
spec 10215 386 10224
mp 10182 2324 2324
intro 10226
intro 10227
mp 10184 2324 10228
intro 10229
dne 10230
mp 580 10231 5389
mp 510 2324 2324
intro 10233
intro 10234
mp 10180 10232 10235
intro 10236
dne 10237
mp 510 10225 10238
mp 10213 10239 2324
mp 10207 10209 10240
mp 451 10203 10241
imp 1611 1431
all 10243
imp 10244 89
imp 584 10245
imp 10246 89
imp 10247 89
imp 455 10248
imp 10249 89
imp 10250 89
all 10251
imp 10252 89
spec 10251 1 2324
= 17 127
imp 9843 10255
+ 1363 127
= 10257 142
imp 10258 89
all 10259
imp 10260 89
imp 10261 89
imp 1489 10262
imp 10263 89
imp 4910 10264
imp 10265 89
imp 10256 10266
imp 10267 89
imp 1611 371
imp 584 10269
all 10270
imp 10271 89
imp 455 10272
imp 10273 89
imp 10274 89
imp 503 10275
imp 10276 89
imp 10277 10250
imp 10268 10278
= 5 142
imp 9847 10280
= 319 599
imp 10282 89
all 10283
imp 10284 89
+ 3482 17
= 10286 282
imp 10287 89
all 10288
imp 10289 89
imp 10290 89
imp 770 10291
imp 10292 89
imp 10285 10293
imp 10294 89
imp 10281 10295
imp 10296 89
imp 4397 371
imp 503 10298
all 10299
imp 10300 89
imp 1611 10301
imp 10302 89
imp 10303 89
imp 371 10304
imp 10305 89
imp 4397 10269
all 10307
imp 10308 89
imp 455 10309
imp 10310 89
imp 10311 89
imp 1611 10312
imp 10313 89
imp 10306 10314
imp 10297 10315
all 10316
= 599 0
imp 10318 1544
= 319 606
imp 10320 89
all 10321
imp 10322 89
+ 8393 17
= 10324 127
imp 10325 89
all 10326
imp 10327 89
imp 10328 89
imp 1741 10329
imp 10330 89
imp 10323 10331
imp 10332 89
imp 10319 10333
imp 10334 89
imp 8385 371
imp 503 10336
all 10337
imp 10338 89
imp 4397 10339
imp 10340 89
imp 10341 89
imp 371 10342
imp 10343 89
imp 8385 1322
all 10345
imp 10346 89
imp 503 10347
imp 10348 89
imp 10349 89
imp 4397 10350
imp 10351 89
imp 10344 10352
imp 10335 10353
all 10354
all 10355
spec 1574 127 2324
spec 10356 17 10357
spec 10317 5 10358
spec 10279 1 10359
mp 1561 10360 2324
mp 1447 10361 2324
mp 1569 10254 10362
intro 10363
mp 10253 2324 10364
intro 10365
gen 10366
mp 10194 10242 10367
intro 10368
dne 10369
mp 10192 2324 10370
intro 10371
gen 10372
mp 10187 10189 10373
intro 10374
dne 10375
mp 1578 2324 10376
intro 10377
subst 10162 0 5 5601 10166
mp 10149 10150 10379
intro 10380
mp 1578 2324 10381
intro 10382
mp 1022 10378 10383
intro 10384
dne 10385
intro 10386
gen 10387
gen 10388
intro 10389
gen 10390
mp 10133 10173 10391
mp 1582 10124 10392
intro 10393
imp 455 10269
all 10395
imp 10396 89
imp 455 10397
imp 10398 89
imp 10399 89
imp 584 10400
imp 10401 89
imp 10402 10250
imp 1611 1313
all 10404
imp 10405 89
imp 371 10406
imp 10407 89
imp 10408 89
imp 455 10409
imp 10410 89
imp 503 10269
all 10412
imp 10413 89
imp 455 10414
imp 10415 89
imp 10416 89
imp 371 10417
imp 10418 89
imp 10411 10419
all 10420
spec 1333 17 2324
spec 10421 127 10422
spec 10403 1 10423
+ 142 1363
= 1372 10425
imp 10426 89
all 10427
imp 10428 89
imp 10429 89
all 10430
imp 10431 89
+ 142 3481
+ 282 3482
= 10433 10434
imp 10435 89
all 10436
imp 10437 89
imp 10438 89
all 10439
imp 10440 89
imp 10277 10402
imp 10441 10442
* 606 5
+ 282 10444
+ 127 8393
= 10445 10446
imp 10447 89
all 10448
imp 10449 89
imp 10450 89
all 10451
imp 10452 89
imp 455 10298
all 10454
imp 10455 89
imp 1611 10456
imp 10457 89
imp 10458 89
imp 584 10459
imp 10460 89
imp 10461 10306
imp 10453 10462
all 10463
+ 142 7910
* 777 1
+ 127 10466
= 10465 10467
imp 10468 89
all 10469
imp 10470 89
imp 10471 89
all 10472
imp 10473 89
imp 584 10336
all 10475
imp 10476 89
imp 4397 10477
imp 10478 89
imp 10479 89
imp 503 10480
imp 10481 89
imp 10482 10344
imp 10474 10483
all 10484
all 10485
spec 1452 127 2324
spec 10486 5 10487
spec 10464 17 10488
spec 10443 1 10489
imp 9843 1276
+ 1363 5
= 10492 142
imp 10493 89
all 10494
imp 10495 89
imp 10496 89
imp 1499 10497
imp 10498 89
imp 4910 10499
imp 10500 89
imp 10491 10501
imp 10502 89
+ 17 3481
= 10504 10434
imp 10505 89
all 10506
imp 10507 89
imp 10508 89
all 10509
imp 10510 89
imp 10503 10511
imp 1021 2867
= 1296 282
imp 10514 89
all 10515
imp 10516 89
imp 10517 89
imp 466 10518
imp 10519 89
imp 328 10520
imp 10521 89
imp 10513 10522
imp 10523 89
+ 599 341
= 1349 10525
imp 10526 89
all 10527
imp 10528 89
imp 10529 89
all 10530
imp 10531 89
imp 10524 10532
all 10533
spec 1541 17 2324
spec 10534 127 10535
spec 10512 5 10536
mp 1561 10537 2324
mp 10432 10490 10538
mp 1447 10539 2324
mp 1439 10424 10540
intro 10541
intro 10542
gen 10543
gen 10544
gen 10545
gen 10546
mp 1575 10394 10547
intro 10548
imp 1275 206
+ 163 1
= 10551 142
imp 10552 89
imp 1458 10553
imp 10554 89
imp 10555 89
all 10556
imp 10557 89
imp 580 10558
imp 10559 89
imp 10550 10560
imp 10561 89
imp 10562 89
all 10563
= 1261 282
imp 10565 89
imp 510 10566
imp 10567 89
imp 10568 89
all 10569
imp 10570 89
imp 328 10571
imp 10572 89
imp 1476 10573
imp 10574 89
imp 10575 89
all 10576
imp 10577 89
spec 1484 17 2324
spec 10578 5 10579
+ 282 1396
= 1395 10581
imp 10582 89
all 10583
imp 10584 89
imp 10585 89
all 10586
imp 10587 89
spec 10586 1 2324
+ 5 70
+ 127 3281
= 10590 10591
spec 1533 0 2324
= 1349 1
+ 163 17
= 10595 1
+ 142 3282
= 1 10597
= 10597 1
add0 127
law 10600
= 10597 143
refl 10591
law 10603
subst 10602 3281 0 3285 10604
subst 10599 3503 127 10601 10605
subst 10598 10591 127 10606 10604
= 5 127
imp 1275 10608
+ 341 17
= 10610 142
imp 10611 89
all 10612
imp 10613 89
imp 10614 89
imp 827 10615
imp 10616 89
imp 580 10617
imp 10618 89
imp 10609 10619
imp 10620 89
imp 1543 1021
= 162 282
imp 10623 89
imp 1499 10624
imp 10625 89
imp 10626 89
all 10627
imp 10628 89
imp 447 10629
imp 10630 89
imp 10622 10631
imp 10632 89
imp 1543 2867
+ 1396 5
= 10635 282
imp 10636 89
all 10637
imp 10638 89
imp 10639 89
imp 1458 10640
imp 10641 89
imp 447 10642
imp 10643 89
imp 10634 10644
imp 10645 89
imp 10646 10552
imp 10633 10647
imp 9843 1021
= 7 599
imp 10650 89
all 10651
imp 10652 89
= 4737 599
imp 10654 89
imp 10653 10655
imp 10656 89
imp 10657 89
all 10658
imp 10659 89
imp 4910 10660
imp 10661 89
imp 10649 10662
imp 10663 89
imp 9843 4380
= 10492 599
imp 10666 89
all 10667
imp 10668 89
imp 10669 89
imp 1499 10670
imp 10671 89
imp 4910 10672
imp 10673 89
imp 10665 10674
imp 10675 89
imp 10676 1501
imp 10664 10677
all 10678
= 1459 606
imp 10680 89
imp 1458 10681
imp 10682 89
imp 10683 89
all 10684
imp 10685 89
imp 580 10686
imp 10687 89
imp 1454 10688
imp 10689 89
imp 1275 4398
= 1278 606
imp 10692 89
all 10693
imp 10694 89
imp 10695 89
imp 510 10696
imp 10697 89
imp 580 10698
imp 10699 89
imp 10691 10700
imp 10701 89
= 1261 599
imp 10702 10703
imp 10690 10704
all 10705
all 10706
spec 1529 127 2324
spec 10707 17 10708
spec 10679 1 10709
spec 10648 5 10710
mp 10562 10711 2324
mp 10621 10712 2324
subst 10596 127 10591 10607 10713
+ 7867 5
= 1 10595
= 10595 42
refl 1296
law 10718
subst 10717 70 7867 9586 10719
subst 10716 1296 10715 10720 10719
+ 5 7867
spec 5728 7867 5729
= 1349 25
refl 10590
law 10725
subst 10724 70 7867 9586 10726
subst 10594 10722 10715 10723 10727
subst 10594 10715 1296 10721 10728
subst 10594 1296 10591 10714 10729
mp 10592 10593 10730
intro 10731
mp 1535 10589 10732
intro 10733
mp 10588 2324 10734
intro 10735
gen 10736
mp 10564 10580 10737
intro 10738
dne 10739
intro 10740
gen 10741
gen 10742
gen 10743
mp 1542 10549 10744
intro 10745
imp 1543 1275
= 4638 282
imp 10748 89
imp 1499 10749
imp 10750 89
imp 10751 89
all 10752
imp 10753 89
imp 447 10754
imp 10755 89
imp 10747 10756
imp 10757 89
imp 10646 1463
imp 10758 10759
imp 447 10760
imp 10676 1504
imp 10664 10762
imp 4910 10763
all 10764
imp 10703 89
imp 510 10766
imp 10767 89
imp 10702 10768
imp 10690 10769
imp 580 10770
all 10771
all 10772
spec 1523 127 2324
spec 10773 17 10774
spec 10765 5 10775
spec 10761 1 10776
mp 580 10777 5389
mp 1470 10778 2324
mp 1289 10779 2324
mp 1262 2324 2324
intro 10781
intro 10782
mp 1264 10780 10783
intro 10784
dne 10785
mp 1262 2324 10786
intro 10787
= 532 1
mp 1277 2324 2324
intro 10790
intro 10791
mp 1288 2324 10792
intro 10793
dne 10794
mp 1275 10795 2324
spec 3 1 2324
= 532 13
* 0 5
spec 49 5 2324
= 436 7867
subst 10801 17 0 2324 4774
subst 4769 10799 0 10800 10802
refl 1261
law 10804
subst 10798 69 0 10803 10805
subst 10789 2 1 10797 10806
subst 10789 1 127 10796 10807
mp 1262 2324 10808
intro 10809
mp 1594 10788 10810
intro 10811
dne 10812
intro 10813
intro 10814
gen 10815
gen 10816
gen 10817
gen 10818
mp 1530 10746 10819
intro 10820
mp 1467 2324 2324
intro 10822
intro 10823
mp 1469 2324 10824
intro 10825
dne 10826
mp 580 10827 2324
= 532 142
imp 10829 89
imp 1549 10830
imp 10831 89
= 1550 282
imp 10833 89
all 10834
imp 10835 89
imp 10836 89
imp 1549 10837
imp 10838 89
imp 1489 10834
imp 10840 89
= 5223 599
imp 10842 89
imp 10653 10843
imp 10844 89
imp 1544 89
imp 1916 10846
+ 1490 5
= 10848 282
imp 10849 89
imp 598 10850
imp 10851 89
= 752 599
imp 10853 89
all 10854
imp 10855 89
+ 2981 17
= 10857 599
imp 10858 89
imp 10856 10859
imp 10860 89
+ 1361 1
= 10862 599
imp 10863 89
imp 10653 10864
imp 10865 89
= 142 5
imp 10867 1507
imp 10868 89
imp 10866 10869
imp 10861 10870
= 649 606
imp 10872 89
all 10873
imp 10874 89
+ 5181 127
= 10876 606
imp 10877 89
imp 10875 10878
imp 10879 89
= 7 606
imp 10881 89
all 10882
imp 10883 89
+ 3481 1
= 10885 606
imp 10886 89
imp 10884 10887
imp 10888 89
= 282 5
imp 1916 89
imp 10890 10891
imp 10892 89
imp 10889 10893
imp 10880 10894
all 10895
= 5253 777
imp 10897 89
imp 9056 10898
imp 10899 89
= 7 777
imp 10901 89
all 10902
imp 10903 89
+ 10444 1
= 10905 777
imp 10906 89
imp 10904 10907
imp 10908 89
= 599 5
imp 10910 1507
imp 10911 89
imp 10909 10912
imp 10900 10913
all 10914
all 10915
= 752 810
imp 10917 89
all 10918
imp 10919 89
+ 6362 17
= 10921 810
imp 10922 89
imp 10920 10923
imp 10924 89
= 7 810
imp 10926 89
all 10927
imp 10928 89
+ 7910 1
= 10930 810
imp 10931 89
imp 10929 10932
imp 10933 89
imp 10934 1509
imp 10925 10935
all 10936
all 10937
all 10938
= 1491 1885
imp 10940 89
imp 1489 10941
imp 10942 89
= 1500 1885
imp 10944 89
imp 1499 10945
imp 10946 89
imp 10947 1509
imp 10943 10948
all 10949
all 10950
all 10951
all 10952
spec 1516 282 2324
spec 10953 142 10954
spec 10939 127 10955
spec 10916 5 10956
spec 10896 1 10957
spec 10871 17 10958
mp 10852 10959 2324
mp 10841 10960 2324
mp 1544 2324 2324
intro 10962
intro 10963
mp 10847 10961 10964
intro 10965
dne 10966
subst 10845 5 17 10967 2324
intro 10968
mp 1489 2324 2324
mp 10833 10970 2324
intro 10971
mp 10841 10969 10972
mp 1495 2324 10973
intro 10974
gen 10975
mp 10835 2324 10976
intro 10977
dne 10978
intro 10979
mp 10836 2324 2324
intro 10981
intro 10982
mp 10838 2324 10983
intro 10984
dne 10985
mp 10836 10980 10986
intro 10987
mp 1549 2324 2324
intro 10989
intro 10990
mp 10838 2324 10991
intro 10992
dne 10993
mp 1549 10988 10994
intro 10995
imp 1543 10280
imp 447 10839
imp 10998 89
imp 10997 10999
mp 10998 2324 2324
intro 11001
intro 11002
mp 11000 2324 11003
intro 11004
dne 11005
mp 447 11006 2324
mp 10839 10996 11007
intro 11008
mp 1460 2324 2324
intro 11010
intro 11011
mp 1462 2324 11012
intro 11013
dne 11014
mp 1460 11009 11015
intro 11016
mp 1458 2324 2324
intro 11018
intro 11019
mp 1462 2324 11020
intro 11021
dne 11022
mp 1458 11017 11023
intro 11024
mp 1463 11025 2324
mp 10832 2324 11026
intro 11027
gen 11028
mp 1465 10828 11029
intro 11030
dne 11031
intro 11032
intro 11033
intro 11034
gen 11035
gen 11036
gen 11037
gen 11038
mp 1524 10821 11039
intro 11040
= 282 208
imp 11042 89
all 11043
spec 425 142 2324
= 319 386
imp 11046 89
all 11047
imp 11048 89
= 319 648
imp 11050 89
all 11051
imp 11052 89
imp 9075 332
imp 11053 11054
spec 4938 183 4939
spec 11055 142 11056
imp 112 323
spec 190 0 2324
spec 11058 17 11059
mp 5382 11060 5384
mp 11049 11057 11061
intro 10970
intro 11063
mp 1494 2324 11064
intro 11065
dne 11066
mp 1489 11062 11067
mp 4910 11045 11068
= 142 17
imp 1505 89
imp 11070 11071
imp 11072 89
= 649 6
imp 11074 89
all 11075
imp 11076 89
* 208 142
+ 11078 127
= 11079 599
imp 11080 89
imp 11077 11081
imp 11082 89
* 208 17
+ 11084 5
= 11085 599
imp 11086 89
imp 188 11087
imp 11088 89
= 128 282
imp 11090 89
all 11091
imp 11092 89
imp 4269 4235
imp 5288 11094
spec 229 142 2324
spec 11095 17 11096
= 752 183
imp 11098 89
all 11099
imp 11100 89
* 6 127
+ 11102 17
= 11103 606
+ 58 142
= 11105 606
imp 11106 451
imp 11104 11107
imp 11101 11108
= 649 386
imp 11110 89
all 11111
imp 11112 89
* 183 5
+ 11114 127
= 11115 777
* 183 1
+ 11117 282
= 11118 777
imp 11119 219
imp 11116 11120
imp 11113 11121
all 11122
= 2131 648
imp 11124 89
all 11125
imp 11126 89
+ 2132 142
= 11128 810
= 674 810
imp 11130 219
imp 11129 11131
imp 11127 11132
all 11133
all 11134
= 656 1885
= 659 1885
imp 11137 219
imp 11136 11138
imp 654 11139
all 11140
all 11141
all 11142
= 656 2541
= 659 2541
imp 11145 219
imp 11144 11146
imp 654 11147
all 11148
all 11149
all 11150
all 11151
spec 668 599 2324
spec 11152 1 11153
spec 11143 5 11154
spec 11135 127 11155
spec 11123 17 11156
spec 11109 142 11157
mp 188 11158 2324
mp 11086 11159 2324
mp 11080 11160 2324
mp 5994 11097 11161
= 2131 183
imp 11163 89
all 11164
imp 11165 89
* 6 282
+ 11167 142
= 11168 606
+ 58 17
= 11170 606
imp 11171 4269
imp 11169 11172
imp 11166 11173
= 2183 386
imp 11175 89
all 11176
imp 11177 89
+ 11114 282
= 11179 777
+ 11117 127
= 11181 777
imp 11182 219
imp 11180 11183
imp 11178 11184
all 11185
= 2348 648
imp 11187 89
all 11188
imp 11189 89
+ 2132 599
= 11191 810
imp 11192 11131
imp 11190 11193
all 11194
all 11195
spec 11143 127 11154
spec 11196 5 11197
spec 11186 142 11198
spec 11174 17 11199
mp 11077 11200 2324
mp 11080 11201 2324
mp 11086 11202 2324
mp 11093 11162 11203
mp 11070 2324 11204
+ 11078 5
= 11079 11206
= 5109 42
imp 11208 11070
= 3452 13
imp 11210 10890
all 11211
spec 46 127 2324
spec 11212 5 11213
spec 11209 11078 11214
= 11168 1
= 11103 11170
subst 4380 142 17 11204 4473
refl 11085
law 11219
subst 11217 17 142 11218 11220
= 1 11103
subst 11222 11085 599 2324 11220
subst 7957 11085 11206 11221 11223
subst 11216 599 11206 11224 2324
mp 11207 11215 11225
mp 1505 11205 11226
intro 11227
intro 11228
mp 11086 2324 2324
intro 11230
intro 11231
mp 11088 2324 11232
intro 11233
dne 11234
mp 11086 11229 11235
intro 11236
mp 188 2324 2324
intro 11238
intro 11239
mp 11088 2324 11240
intro 11241
dne 11242
mp 188 11237 11243
intro 11244
+ 1788 17
= 11246 606
imp 11247 89
imp 9065 11248
imp 11249 89
subst 11250 282 208 2324 2324
mp 11089 11245 11251
intro 11252
mp 11080 2324 2324
intro 11254
intro 11255
mp 11082 2324 11256
intro 11257
dne 11258
mp 11080 11253 11259
intro 11260
mp 11077 2324 2324
intro 11262
intro 11263
mp 11082 2324 11264
intro 11265
dne 11266
mp 11077 11261 11267
intro 11268
= 2131 5
imp 11270 89
all 11271
imp 11272 89
+ 3318 142
= 11274 606
imp 11275 89
imp 11273 11276
imp 11277 89
subst 11278 282 208 2324 2324
mp 11083 11269 11279
mp 11073 2324 11280
intro 11281
gen 11282
mp 11044 11069 11283
intro 11284
dne 11285
intro 11286
intro 11287
gen 11288
gen 11289
gen 11290
gen 11291
gen 11292
gen 11293
mp 1517 11041 11294
intro 11295
= 1261 142
imp 11297 89
imp 510 11298
imp 11299 89
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
all 11304
imp 11305 89
imp 332 11306
spec 1273 5 2324
spec 11307 1 11308
spec 2606 1 2607
mp 112 11310 5041
subst 206 0 1 2324 2612
mp 206 2324 11312
intro 11313
mp 2604 11311 11314
mp 332 11309 11315
imp 10564 89
imp 1543 206
imp 1504 89
all 11319
imp 11320 89
imp 447 11321
imp 11322 89
imp 11318 11323
imp 11324 89
imp 11325 89
all 11326
imp 11327 89
spec 11326 5 2324
imp 1463 10758
imp 1504 10664
all 11331
imp 10768 10690
all 11333
all 11334
spec 1474 127 2324
spec 11335 17 11336
spec 11332 5 11337
spec 11330 1 11338
mp 1265 11339 2324
mp 1470 11329 11340
intro 11341
mp 11328 2324 11342
intro 11343
gen 11344
mp 1267 2324 11345
intro 11346
dne 11347
mp 11317 2324 11348
intro 11349
gen 11350
mp 1270 11316 11351
intro 11352
dne 11353
mp 1483 2324 11354
intro 11355
= 0 0
imp 206 11357
+ 5022 1
= 11359 17
imp 11360 89
imp 466 11361
imp 11362 89
imp 11363 89
all 11364
imp 11365 89
imp 332 11366
imp 11367 89
imp 11358 11368
imp 11369 89
spec 1481 0 2324
intro 2612
mp 11358 2324 11372
spec 7543 1 7544
mp 332 11374 2324
subst 1000 1 0 2324 3265
mp 2603 11375 11376
intro 11377
dne 11378
intro 11379
mp 11367 11373 11380
intro 11381
mp 11370 11371 11382
intro 11383
mp 1483 2324 11384
intro 11385
mp 207 11356 11386
intro 11387
dne 11388
gen 11389
gen 11390
mp 1485 11296 11391
intro 11392
spec 7543 17 7544
= 319 183
imp 11395 89
all 11396
imp 11397 89
imp 201 332
imp 11398 11399
spec 4938 208 4939
spec 11400 17 11401
spec 11058 1 11059
mp 112 11403 5041
mp 323 11402 11404
mp 1264 2324 10235
intro 11406
dne 11407
mp 510 11405 11408
mp 580 11394 11409
mp 5377 11410 5681
intro 11411
dne 11412
intro 11413
mp 1454 2324 11414
spec 1464 1 2324
mp 1265 11416 2324
intro 11417
intro 11418
mp 1467 11415 11419
intro 11420
intro 11421
gen 11422
gen 11423
gen 11424
gen 11425
mp 1475 11393 11426
intro 11427
+ 127 69
+ 0 70
= 11429 11430
imp 11431 89
all 11432
imp 11433 89
imp 11434 89
all 11435
imp 11436 89
spec 1359 1 2324
spec 1358 5 11438
+ 142 69
= 11440 11430
imp 11441 89
all 11442
imp 11443 89
imp 11444 89
all 11445
imp 11446 89
+ 142 70
= 11429 11448
imp 11449 89
all 11450
imp 11451 89
imp 11452 89
all 11453
imp 11454 89
+ 142 163
+ 282 341
= 11456 11457
imp 11458 89
all 11459
imp 11460 89
imp 11461 89
all 11462
imp 11463 89
+ 282 163
+ 17 341
= 11465 11466
imp 11467 89
all 11468
imp 11469 89
imp 11470 89
all 11471
imp 11472 89
= 11456 11466
imp 11474 89
all 11475
imp 11476 89
imp 11477 89
all 11478
imp 11479 89
imp 11473 11480
imp 11464 11481
+ 282 1394
= 11483 1406
imp 11484 89
all 11485
imp 11486 89
imp 11487 89
all 11488
imp 11489 89
= 11483 1397
imp 11491 89
all 11492
imp 11493 89
imp 11494 89
all 11495
imp 11496 89
imp 1404 11497
imp 11490 11498
all 11499
spec 1392 1 2324
spec 1391 5 11501
spec 11500 17 11502
spec 11482 0 11503
+ 127 70
= 11440 11505
imp 11506 89
all 11507
imp 11508 89
imp 11509 89
all 11510
imp 11511 89
= 1349 11457
imp 11513 89
all 11514
imp 11515 89
imp 11516 89
all 11517
imp 11518 89
imp 11473 11519
spec 1416 1 2324
spec 1415 17 11521
spec 11520 5 11522
= 70 282
imp 11524 89
all 11525
imp 11526 89
+ 282 3481
+ 17 3482
= 11528 11529
imp 11530 89
all 11531
imp 11532 89
imp 11533 89
all 11534
imp 11535 89
imp 11536 11473
imp 11527 11537
= 341 599
imp 11539 89
all 11540
imp 11541 89
+ 127 10444
+ 17 8393
= 11543 11544
imp 11545 89
all 11546
imp 11547 89
imp 11548 89
all 11549
imp 11550 89
imp 11551 1404
imp 11542 11552
all 11553
spec 1426 1 2324
spec 1425 127 11555
spec 11554 17 11556
spec 11538 5 11557
mp 1436 2324 2324
intro 11559
intro 11560
mp 1438 2324 11561
intro 11562
dne 11563
mp 584 2324 2324
intro 11565
intro 11566
mp 1435 11564 11567
intro 11568
dne 11569
mp 584 11558 11570
mp 1371 11571 2324
mp 11512 11523 11572
mp 11455 11504 11573
spec 1429 1 2324
spec 1428 17 11575
mp 1438 2324 8244
intro 11577
dne 11578
mp 503 11576 11579
mp 11447 11574 11580
mp 11437 11439 11581
mp 371 2324 11582
mp 584 2324 11570
imp 1611 503
imp 455 11585
all 11586
imp 11587 89
imp 11527 11588
imp 11589 89
imp 11590 89
imp 7418 11591
mp 11590 2324 2324
intro 11593
intro 11594
mp 11592 2324 11595
intro 11596
dne 11597
mp 11587 2324 2324
intro 11599
intro 11600
mp 11589 11598 11601
intro 11602
dne 11603
spec 11586 1 11604
+ 282 69
= 11606 11430
imp 11607 89
all 11608
imp 11609 89
imp 11610 89
all 11611
imp 11612 89
spec 1358 127 11438
= 11606 11448
imp 11615 89
all 11616
imp 11617 89
imp 11618 89
all 11619
imp 11620 89
+ 599 163
= 11622 11457
imp 11623 89
all 11624
imp 11625 89
imp 11626 89
all 11627
imp 11628 89
= 11622 11466
imp 11630 89
all 11631
imp 11632 89
imp 11633 89
all 11634
imp 11635 89
imp 11473 11636
imp 11629 11637
+ 606 1394
= 11639 1406
imp 11640 89
all 11641
imp 11642 89
imp 11643 89
all 11644
imp 11645 89
= 11639 1397
imp 11647 89
all 11648
imp 11649 89
imp 11650 89
all 11651
imp 11652 89
imp 1404 11653
imp 11646 11654
all 11655
spec 1391 127 11501
spec 11656 17 11657
spec 11638 0 11658
+ 282 70
= 11440 11660
imp 11661 89
all 11662
imp 11663 89
imp 11664 89
all 11665
imp 11666 89
spec 11520 127 11522
= 10445 11544
imp 11669 89
all 11670
imp 11671 89
imp 11672 89
all 11673
imp 11674 89
imp 11675 11473
imp 7399 11676
+ 127 7910
+ 17 10466
= 11678 11679
imp 11680 89
all 11681
imp 11682 89
imp 11683 89
all 11684
imp 11685 89
imp 11686 1404
imp 7405 11687
all 11688
spec 1425 142 11555
spec 11689 17 11690
spec 11677 127 11691
mp 455 11692 2324
+ 142 3482
= 11528 11694
imp 11695 89
all 11696
imp 11697 89
imp 11698 89
all 11699
imp 11700 89
+ 599 10444
= 11702 11544
imp 11703 89
all 11704
imp 11705 89
imp 11706 89
all 11707
imp 11708 89
+ 17 10444
+ 599 8393
= 11710 11711
imp 11712 89
all 11713
imp 11714 89
imp 11715 89
all 11716
imp 11717 89
imp 11709 11718
+ 17 7910
= 11720 10467
imp 11721 89
all 11722
imp 11723 89
imp 11724 89
all 11725
imp 11726 89
imp 11686 11727
all 11728
spec 1416 142 2324
spec 11729 127 11730
spec 11719 17 11731
mp 11701 11732 2324
mp 10441 11693 11733
mp 11667 11668 11734
mp 11621 11659 11735
mp 503 11576 2324
mp 11447 11736 11737
mp 11613 11614 11738
mp 584 11605 11739
mp 455 11740 2324
intro 11741
intro 11742
gen 11743
mp 1441 11584 11744
intro 11745
mp 1444 11583 11746
intro 11747
intro 11748
intro 11749
gen 11750
gen 11751
gen 11752
gen 11753
mp 1453 11428 11754
intro 11755
+ 0 1396
= 1395 11757
imp 11758 89
all 11759
imp 11760 89
imp 11761 89
all 11762
imp 11763 89
+ 17 3282
= 11765 1350
imp 11766 89
all 11767
imp 11768 89
spec 11762 0 2324
+ 5 3281
= 11771 11430
spec 11767 1 2324
= 11765 1
= 163 1
+ 0 163
= 1 11776
= 11776 1
+ 0 7867
spec 3 7867 2324
= 11776 2
refl 11430
law 11782
subst 11781 70 7867 9586 11783
subst 11778 11779 7867 11780 11784
subst 11777 11430 7867 11785 11783
subst 11775 7867 11430 11786 9586
subst 9585 70 5 2324 9588
subst 1506 70 11430 11787 11788
= 11765 25
refl 11771
law 11791
subst 11790 3281 0 3285 11792
subst 11774 5733 5 5737 11793
subst 11774 5 11430 11789 11794
mp 11772 11773 11795
intro 11796
mp 11769 11770 11797
intro 11798
mp 11764 2324 11799
intro 11800
gen 11801
mp 926 2324 11802
intro 11803
dne 11804
intro 11805
gen 11806
gen 11807
mp 1430 11756 11808
intro 11809
+ 127 3482
= 10433 11811
imp 11812 89
all 11813
imp 11814 89
imp 11815 89
all 11816
imp 11817 89
+ 142 8393
= 10445 11819
imp 11820 89
all 11821
imp 11822 89
imp 11823 89
all 11824
imp 11825 89
+ 599 7910
+ 282 10466
= 11827 11828
imp 11829 89
all 11830
imp 11831 89
imp 11832 89
all 11833
imp 11834 89
* 606 436
+ 282 11836
= 11837 11819
imp 11838 89
all 11839
imp 11840 89
spec 11833 69 2324
* 599 69
+ 142 11843
* 599 70
+ 127 11845
= 11844 11846
spec 11839 70 2324
= 11837 1
* 4750 5
+ 142 11850
* 6321 17
+ 282 11852
= 11853 1
+ 282 4750
= 11855 1
= 10433 1
+ 127 9799
* 6321 5
+ 142 11859
= 11860 1
* 1 8759
+ 11862 127
* 606 163
+ 142 11864
= 1 11865
= 11865 1
+ 127 11862
spec 5122 11862 5123
= 11865 143
= 11864 1
* 599 7867
* 606 1866
= 11873 1
* 1 4750
* 5 6321
= 11876 59
= 8393 6759
spec 66 599 2324
spec 11878 17 11879
refl 11875
law 11881
subst 11877 4750 8759 11880 11882
* 6736 17
* 845 1
* 5 8393
= 11885 11886
spec 85 599 6864
spec 11887 17 11888
* 3482 17
* 10444 127
= 11891 1788
spec 11878 1 11879
refl 11890
law 11894
subst 11892 3482 6736 11893 11895
= 1 11891
* 10444 1
* 606 59
= 11898 11899
* 7910 1
* 777 59
= 11901 11902
all 11903
spec 86 599 2324
spec 11904 1 11905
spec 11900 17 11906
subst 11897 11890 11872 11907 11895
subst 11874 11890 11884 11896 11908
subst 11874 11884 11875 11889 11909
subst 11874 11875 11862 11883 11910
= 11864 8393
refl 11845
law 11913
subst 11912 70 7867 9586 11914
subst 11871 11872 11862 11911 11915
refl 11846
law 11917
subst 11870 11845 11862 11916 11918
subst 11867 11868 11863 11869 11919
subst 11866 11846 11863 11920 11918
= 11860 143
= 11859 1
* 8759 1
* 8593 5
= 11925 1
* 17 6736
* 127 845
= 11928 1
* 7867 599
spec 10050 599 10051
* 70 599
* 163 606
= 11933 6759
refl 11932
law 11935
subst 11934 70 7867 9586 11936
= 1 11933
spec 7890 599 10061
subst 11938 11932 11927 11939 11936
subst 11929 11932 11930 11937 11940
subst 11929 11930 11862 11931 11941
* 17 3482
* 127 10444
= 11944 341
refl 11943
law 11946
subst 11945 3482 6736 11893 11947
* 8593 1
* 127 8393
= 11949 11950
spec 10059 599 10060
spec 11951 1 11952
subst 11926 11943 11927 11948 11953
subst 11926 11927 11862 11942 11954
= 11859 64
refl 9799
law 11957
subst 11956 4750 8759 11880 11958
subst 11923 11924 11862 11955 11959
refl 11858
law 11961
subst 11922 9799 11862 11960 11962
subst 11861 11868 11863 11869 11963
subst 11861 11863 11846 11921 11964
+ 142 64
= 10433 11966
= 1 6321
refl 4750
law 11969
subst 11968 4750 282 2324 11970
refl 1364
law 11972
subst 11967 282 4750 11971 11973
subst 11857 11858 11846 11965 11974
subst 11856 1364 11846 11975 2324
+ 282 7867
= 11853 11977
refl 11851
law 11979
subst 11978 4750 282 2324 11980
subst 11854 1362 11846 11976 11981
* 5 8759
+ 11983 142
= 1 11853
+ 142 11983
spec 3453 11983 3454
= 11853 3451
= 11852 1
* 8759 5
* 8593 17
= 11991 1
* 17 949
* 17 606
* 127 11994
= 11995 1
* 9469 599
= 10043 10066
spec 7891 17 7892
spec 11998 599 11999
* 69 599
* 436 606
= 12002 6759
refl 12001
law 12004
subst 12003 69 9469 9472 12005
= 1 12002
= 1585 10008
spec 10059 5 10060
spec 12008 599 12009
subst 12007 12001 11993 12010 12005
subst 11996 12001 11997 12006 12011
subst 11996 11997 11983 12000 12012
* 17 3481
* 127 5361
= 12015 341
spec 11878 5 11879
refl 12014
law 12018
subst 12016 3481 949 12017 12019
spec 11951 5 11952
subst 11992 12014 11993 12020 12021
subst 11992 11993 11983 12013 12022
= 11852 7867
refl 11850
law 12025
subst 12024 4750 8759 11880 12026
subst 11989 11990 11983 12023 12027
subst 11988 11850 11983 12028 11980
subst 11854 11986 11984 11987 12029
subst 11985 11851 11984 12030 11980
= 11837 3451
= 11836 1
* 599 9469
* 606 1631
= 12035 1
* 5 4750
* 17 6321
= 12038 70
refl 12037
law 12040
subst 12039 4750 8759 11880 12041
* 949 17
* 11994 1
* 17 8393
= 12044 12045
spec 7891 599 7892
spec 12046 17 12047
* 3481 17
* 5361 127
= 12050 1788
refl 12049
law 12052
subst 12051 3481 949 12017 12053
= 1 12050
* 5361 1
* 606 70
= 12056 12057
spec 11904 5 11905
spec 12058 17 12059
subst 12055 12049 12034 12060 12053
subst 12036 12049 12043 12054 12061
subst 12036 12043 12037 12048 12062
subst 12036 12037 11983 12042 12063
= 11836 8393
refl 11843
law 12066
subst 12065 69 9469 9472 12067
subst 12033 12034 11983 12064 12068
refl 11844
law 12070
subst 12032 11843 11983 12069 12071
subst 11849 11986 11984 11987 12072
subst 11849 11984 11851 12031 12073
subst 11849 11851 11846 11982 12074
mp 11847 11848 12075
intro 12076
mp 11841 11842 12077
intro 12078
mp 11835 2324 12079
intro 12080
gen 12081
mp 1367 2324 12082
intro 12083
dne 12084
mp 11826 2324 12085
intro 12086
gen 12087
mp 1370 2324 12088
intro 12089
dne 12090
mp 11818 2324 12091
intro 12092
gen 12093
mp 1420 2324 12094
intro 12095
dne 12096
intro 12097
intro 12098
gen 12099
gen 12100
gen 12101
gen 12102
mp 1427 11810 12103
intro 12104
spec 10439 1 2324
= 1397 1395
spec 10427 5 2324
+ 142 4736
= 1 12109
refl 1395
law 12111
subst 12110 1395 1397 2324 12112
mp 12107 12108 12113
intro 12114
mp 10429 12106 12115
intro 12116
mp 10441 2324 12117
intro 12118
gen 12119
mp 1400 2324 12120
intro 12121
dne 12122
mp 10432 2324 12123
intro 12124
gen 12125
mp 1403 2324 12126
intro 12127
dne 12128
intro 12129
gen 12130
gen 12131
gen 12132
mp 1417 12105 12133
intro 12134
= 11528 11811
imp 12136 89
all 12137
imp 12138 89
imp 12139 89
all 12140
imp 12141 89
= 11702 11819
imp 12143 89
all 12144
imp 12145 89
imp 12146 89
all 12147
imp 12148 89
+ 606 7910
= 12150 11828
imp 12151 89
all 12152
imp 12153 89
imp 12154 89
all 12155
imp 12156 89
* 810 5
+ 777 12158
+ 599 7915
= 12159 12160
imp 12161 89
all 12162
imp 12163 89
imp 12164 89
all 12165
imp 12166 89
* 777 148
+ 606 12168
= 12169 11828
imp 12170 89
all 12171
imp 12172 89
spec 12165 150 2324
* 606 150
+ 599 12175
* 606 25
+ 142 12177
= 12176 12178
spec 12171 25 2324
= 12169 1
+ 599 6321
+ 12182 10444
* 777 142
+ 606 12184
* 777 17
+ 12185 12186
= 12187 1
+ 282 5361
+ 12189 10444
+ 599 6362
+ 12191 12186
= 12192 1
+ 10445 5361
+ 599 12186
+ 12195 6362
= 12196 1
+ 11819 5361
+ 282 7910
+ 12199 6362
= 12200 1
+ 11994 142
+ 6759 12202
* 777 150
+ 282 12204
= 1 12205
= 12205 1
+ 6759 11994
+ 142 12208
+ 1742 7873
+ 282 12210
= 12211 1
+ 142 11994
+ 6759 12213
+ 282 7873
+ 1742 12215
+ 1742 1
= 12216 12217
spec 3453 11994 3454
refl 12214
law 12220
subst 12218 12213 12202 12219 12221
+ 282 12217
+ 1742 3451
= 12223 12224
spec 6943 6759 6944
spec 12225 11994 12226
subst 12212 12214 12203 12222 12227
= 12205 3451
= 12204 1
* 606 42
+ 5 127
* 777 12232
= 12233 1
+ 8393 5361
+ 7910 6362
= 12236 1
+ 6759 5361
+ 1742 6362
= 12239 12217
* 1 777
= 10466 12241
spec 66 606 2324
spec 12242 17 12243
refl 12238
law 12245
subst 12240 5361 11994 12244 12246
+ 1 6362
= 12236 12248
spec 12242 1 12243
refl 12235
law 12251
subst 12249 8393 6759 12250 12252
subst 12237 12238 12208 12247 12253
* 777 8
+ 7910 10466
= 12255 12256
* 810 8
+ 12158 7915
= 12258 12259
all 12260
spec 74 606 2324
spec 12261 1 12262
spec 12257 17 12263
subst 12234 12235 12208 12254 12264
= 12204 10466
spec 3495 1 3496
refl 12177
law 12268
subst 12266 25 42 12267 12269
subst 12230 12231 12208 12265 12270
refl 12178
law 12272
subst 12229 12177 12208 12271 12273
subst 12207 12209 12203 12228 12274
subst 12206 12178 12203 12275 12273
+ 6759 142
+ 12277 11994
+ 1742 282
+ 12279 7873
= 12280 1
+ 12279 1
= 12282 12224
+ 7881 5
+ 12284 1
+ 7881 8
= 12285 12286
all 12287
spec 23 6759 2324
spec 12288 142 12289
spec 12283 11994 12290
subst 12281 12214 12203 12222 12291
+ 12277 5361
+ 12279 6362
= 12294 12282
refl 12293
law 12296
subst 12295 5361 11994 12244 12297
= 12200 12248
= 12199 1
+ 142 6759
spec 3453 6759 3454
= 12199 3451
refl 11819
law 12304
subst 12303 8393 6759 12250 12305
subst 12300 12301 12277 12302 12306
refl 12198
law 12308
subst 12299 11819 12277 12307 12309
subst 12201 12293 12278 12298 12310
subst 12201 12278 12203 12292 12311
subst 12201 12203 12178 12276 12312
= 12196 12248
refl 12194
law 12315
subst 12314 10445 11819 2324 12316
subst 12197 12198 12178 12313 12317
+ 11994 282
+ 845 12319
= 1 12196
+ 845 282
+ 12322 11994
+ 7597 599
+ 12324 7873
= 12325 1
+ 282 11994
+ 845 12327
+ 599 7873
+ 7597 12329
+ 7597 1
= 12330 12331
+ 1 599
= 4745 12333
spec 15 282 2324
spec 12334 11994 12335
refl 12328
law 12337
subst 12332 12327 12319 12336 12338
+ 12324 1
+ 7597 4745
= 12340 12341
+ 7097 5
+ 12343 1
+ 7097 8
= 12344 12345
all 12346
spec 23 845 2324
spec 12347 282 12348
spec 12342 11994 12349
subst 12326 12328 12320 12339 12350
+ 12322 5361
+ 12324 6362
= 12353 12340
refl 12352
law 12355
subst 12354 5361 11994 12244 12356
= 12195 1
+ 282 845
spec 12334 845 12335
= 12195 4745
spec 12242 5 12243
refl 10445
law 12363
subst 12361 10444 845 12362 12364
subst 12358 12359 12322 12360 12365
subst 12314 10445 12322 12366 12316
subst 12197 12352 12323 12357 12367
subst 12197 12323 12320 12351 12368
subst 12321 12194 12320 12369 12316
+ 12319 845
+ 7873 599
+ 12372 7597
= 12373 1
+ 11994 12322
+ 7873 12331
+ 7873 1
+ 7597 12377
= 12376 12378
+ 7877 8
+ 7877 1
+ 5 12381
= 12380 12382
all 12383
spec 34 11994 2324
spec 12384 845 12385
spec 12379 282 12386
+ 11994 12359
+ 599 7597
+ 7873 12389
= 12390 12377
refl 12388
law 12392
subst 12391 12359 12322 12360 12393
+ 12372 1
+ 7873 4745
= 12395 12396
+ 7877 5
+ 12398 1
= 12399 12380
all 12400
spec 23 11994 2324
spec 12401 282 12402
spec 12397 845 12403
subst 12374 12388 12375 12394 12404
subst 12374 12375 12320 12387 12405
+ 12319 10444
+ 12372 12186
= 12408 12395
refl 12407
law 12410
subst 12409 10444 845 12362 12411
+ 1 12186
= 12192 12413
= 12191 1
= 12191 4745
refl 12189
law 12417
subst 12416 5361 11994 12244 12418
subst 12415 12327 12319 12336 12419
refl 12190
law 12421
subst 12414 12189 12319 12420 12422
subst 12193 12407 12371 12412 12423
subst 12193 12371 12320 12406 12424
subst 12193 12320 12194 12370 12425
subst 12193 12194 12178 12318 12426
= 12187 12413
refl 12183
law 12429
subst 12428 12182 12189 2324 12430
subst 12188 12190 12178 12427 12431
+ 8593 599
+ 845 12433
= 1 12187
+ 12433 845
* 142 777
+ 12437 606
+ 12438 7597
= 12439 1
+ 845 599
+ 8593 12441
+ 12437 12331
+ 12437 1
+ 7597 12444
= 12443 12445
* 282 810
+ 12447 8
+ 12447 1
+ 5 12449
= 12448 12450
all 12451
spec 34 8593 2324
spec 12452 845 12453
spec 12446 599 12454
+ 599 845
+ 8593 12456
+ 606 7597
+ 12437 12458
= 12459 12444
+ 1 606
= 5356 12461
spec 15 599 2324
spec 12462 845 12463
refl 12457
law 12465
subst 12460 12456 12441 12464 12466
+ 12438 1
+ 12437 5356
= 12468 12469
+ 12447 5
+ 12471 1
= 12472 12448
all 12473
spec 23 8593 2324
spec 12474 599 12475
spec 12470 845 12476
subst 12440 12457 12442 12467 12477
subst 12440 12442 12434 12455 12478
+ 12433 10444
+ 12438 12186
= 12481 12468
refl 12480
law 12483
subst 12482 10444 845 12362 12484
= 12185 1
+ 599 8593
spec 12462 8593 12463
= 12185 5356
spec 12242 127 12243
refl 12182
law 12491
subst 12489 6321 8593 12490 12492
subst 12486 12487 12433 12488 12493
subst 12428 12182 12433 12494 12430
subst 12188 12480 12436 12485 12495
subst 12188 12436 12434 12479 12496
subst 12435 12183 12434 12497 12430
+ 845 8593
+ 599 12499
+ 7597 12437
+ 606 12501
= 12502 1
+ 845 12487
+ 606 12437
+ 7597 12505
= 12506 12331
refl 12504
law 12508
subst 12507 12487 12433 12488 12509
+ 606 12331
+ 7597 5356
= 12511 12512
+ 777 8
+ 5 9057
= 12514 12515
all 12516
spec 34 599 2324
spec 12517 845 12518
spec 12513 8593 12519
subst 12503 12504 12434 12510 12520
= 12169 5356
= 12168 1
* 606 12232
* 777 6922
= 12525 1
+ 10444 6321
+ 12186 12184
= 12528 1
+ 845 6321
+ 7597 12184
= 12531 12331
refl 12530
law 12533
subst 12532 6321 8593 12490 12534
+ 1 12184
= 12528 12536
refl 12527
law 12538
subst 12537 10444 845 12362 12539
subst 12529 12530 12499 12535 12540
* 777 25
+ 12186 10466
= 12542 12543
spec 12261 5 12262
spec 12544 127 12545
subst 12526 12527 12499 12541 12546
= 12168 10466
spec 5122 5 5123
refl 12175
law 12550
subst 12548 150 12232 12549 12551
subst 12523 12524 12499 12547 12552
refl 12176
law 12554
subst 12522 12175 12499 12553 12555
subst 12181 12500 12434 12521 12556
subst 12181 12434 12183 12498 12557
subst 12181 12183 12178 12432 12558
mp 12179 12180 12559
intro 12560
mp 12173 12174 12561
intro 12562
mp 12167 2324 12563
intro 12564
gen 12565
mp 11822 2324 12566
intro 12567
dne 12568
mp 12157 2324 12569
intro 12570
gen 12571
mp 11825 2324 12572
intro 12573
dne 12574
mp 12149 2324 12575
intro 12576
gen 12577
mp 1367 2324 12578
intro 12579
dne 12580
mp 12142 2324 12581
intro 12582
gen 12583
mp 1370 2324 12584
intro 12585
dne 12586
intro 12587
intro 12588
gen 12589
gen 12590
gen 12591
gen 12592
mp 1393 12135 12593
intro 12594
+ 127 161
= 1396 12596
imp 12597 89
all 12598
imp 12599 89
= 1396 161
imp 12601 89
all 12602
imp 12603 89
= 1363 6982
imp 12605 89
all 12606
imp 12607 89
imp 12608 8346
imp 4185 12609
= 3482 18
imp 12611 89
all 12612
imp 12613 89
imp 12614 8365
imp 8370 12615
all 12616
spec 1347 127 2324
spec 12617 17 12618
spec 12610 163 12619
= 163 163
spec 12602 5 2324
refl 163
law 12623
mp 12621 12622 12624
intro 12625
mp 12604 12620 12626
= 341 1349
spec 12598 1 2324
= 1 12596
refl 1349
law 12631
subst 12630 1349 1350 2324 12632
+ 0 1394
= 1 12634
= 12634 1
+ 0 1788
spec 3 1788 2324
= 12634 2
refl 1350
law 12640
subst 12639 341 1788 6868 12641
subst 12636 12637 1788 12638 12642
subst 12635 1350 1788 12643 12641
subst 6209 1788 1350 12644 6868
subst 6209 1350 1349 12633 12645
mp 12628 12629 12646
intro 12647
mp 12600 12627 12648
mp 1421 2324 12649
intro 12650
gen 12651
mp 1353 2324 12652
intro 12653
dne 12654
mp 345 2324 12655
intro 12656
gen 12657
mp 1356 2324 12658
intro 12659
dne 12660
intro 12661
gen 12662
gen 12663
mp 1360 12595 12664
intro 12665
+ 5 17
= 341 12667
imp 12668 89
all 12669
imp 12670 89
= 1396 18
imp 12672 89
all 12673
imp 12674 89
imp 12675 1877
imp 9392 12676
= 1363 18
imp 12678 89
all 12679
imp 12680 89
imp 12681 4185
imp 9401 12682
all 12683
spec 1342 17 2324
spec 12684 1 12685
spec 12677 5 12686
mp 1042 12687 2324
spec 5728 1 5729
subst 1877 8 13 12689 2324
mp 12671 12688 12690
intro 12691
intro 12692
gen 12693
gen 12694
gen 12695
mp 1348 12666 12696
intro 12697
+ 127 17
= 1396 12699
imp 12700 89
all 12701
imp 7311 89
+ 142 127
+ 12704 1
= 12705 142
imp 12706 89
all 12707
imp 12708 89
spec 102 142 2324
subst 8370 0 17 5681 12710
intro 12711
= 128 0
imp 12713 89
all 12714
imp 12715 89
spec 1249 17 2324
+ 127 142
+ 12718 1
+ 0 142
= 12719 12720
imp 12721 89
all 12722
imp 12723 89
+ 0 5
= 6983 12725
imp 12726 89
all 12727
imp 12728 89
= 143 0
imp 12730 89
all 12731
imp 12732 89
imp 12729 12733
+ 562 1
= 12735 18
imp 12736 89
all 12737
imp 12738 89
imp 12739 4648
all 12740
spec 181 17 2324
spec 12741 0 12742
spec 12734 127 12743
= 12705 12720
imp 12745 89
all 12746
imp 12747 89
= 12719 12704
imp 12749 89
all 12750
imp 12751 89
+ 142 282
+ 12753 1
+ 282 142
= 12754 12755
imp 12756 89
all 12757
imp 12758 89
+ 12755 1
= 12760 5
imp 12761 89
all 12762
imp 12763 89
= 12754 5
imp 12765 89
all 12766
imp 12767 89
imp 12764 12768
imp 12759 12769
+ 0 127
+ 282 599
+ 12772 1
= 12773 17
imp 12774 89
all 12775
imp 12776 89
= 12773 5
imp 12778 89
all 12779
imp 12780 89
imp 123 12781
imp 12777 12782
all 12783
+ 17 127
spec 140 12785 2324
spec 12784 12699 12786
spec 12770 12771 12787
= 12785 12699
= 12718 1
imp 12790 12768
spec 125 12785 2324
spec 12791 12699 12792
= 1 12704
spec 5122 17 5123
refl 12699
law 12796
subst 12794 12699 12785 12795 12797
mp 12789 12793 12798
mp 12752 12788 12799
= 143 12720
imp 12801 89
all 12802
imp 12803 89
= 12760 282
imp 12805 89
all 12806
imp 12807 89
imp 4652 12764
imp 12808 12809
+ 599 282
+ 12811 1
= 12812 17
imp 12813 89
all 12814
imp 12815 89
= 12812 5
imp 12817 89
all 12818
imp 12819 89
imp 123 12820
imp 12816 12821
all 12822
spec 140 12699 2324
spec 12823 127 12824
spec 12810 12771 12825
mp 12709 12826 2324
= 127 12771
spec 5304 12771 5305
= 1 12720
spec 3 127 2324
refl 12771
law 12832
subst 12830 12771 127 12831 12833
mp 12828 12829 12834
mp 12804 12827 12835
mp 12748 12800 12836
mp 12724 12744 12837
mp 12716 12717 12838
mp 1275 12712 12839
intro 12840
= 10862 142
imp 12842 89
all 12843
imp 12844 89
= 12705 1361
imp 12846 89
all 12847
imp 12848 89
= 12760 4750
imp 12850 89
all 12851
imp 12852 89
= 4751 5
imp 12854 89
all 12855
imp 12856 89
imp 12857 12764
imp 12853 12858
spec 12823 1396 12824
spec 12859 127 12860
= 12699 1396
= 12704 1
imp 12863 12764
spec 125 12699 2324
spec 12864 1396 12865
= 1 1361
refl 1396
law 12868
subst 12867 1396 12699 2324 12869
mp 12862 12866 12870
mp 12849 12861 12871
= 4737 142
imp 12873 89
all 12874
imp 12875 89
= 10862 4736
imp 12877 89
all 12878
imp 12879 89
= 4751 6141
imp 12881 89
all 12882
imp 12883 89
+ 6141 1
= 12885 5
imp 12886 89
all 12887
imp 12888 89
imp 12889 12857
imp 12884 12890
+ 6321 1
= 12892 17
imp 12893 89
all 12894
imp 12895 89
= 12892 5
imp 12897 89
all 12898
imp 12899 89
imp 123 12900
imp 12896 12901
all 12902
spec 140 1396 2324
spec 12903 1394 12904
spec 12891 127 12905
= 5356 606
imp 12907 89
all 12908
imp 12909 89
= 5362 10444
imp 12911 89
all 12912
imp 12913 89
imp 123 12914
imp 12910 12915
all 12916
= 9057 127
imp 12918 89
all 12919
imp 12920 89
+ 12186 1
= 12922 163
imp 12923 89
all 12924
imp 12925 89
imp 123 12926
imp 12921 12927
all 12928
all 12929
spec 172 142 2324
spec 12930 142 12931
spec 12917 1 12932
spec 5354 5 12933
spec 107 142 2324
mp 4735 12934 12935
imp 375 367
spec 221 5 2324
spec 12937 1 12938
mp 215 12939 2324
mp 219 12936 12940
mp 12880 12906 12941
= 1394 127
= 4736 1
imp 12944 12889
spec 125 1394 2324
spec 12945 127 12946
mp 12943 12947 2324
mp 12876 12942 12948
mp 12845 12872 12949
mp 12709 12841 12950
mp 12703 2324 12951
intro 12952
= 3482 142
imp 12954 89
all 12955
imp 12956 89
spec 12955 1 2324
= 10425 12704
+ 1 3481
= 12960 5109
= 3481 142
imp 12961 12962
+ 1 5361
= 12964 13
= 5361 5
imp 12965 12966
all 12967
spec 46 1363 2324
spec 12968 127 12969
spec 12963 142 12970
= 11528 1
+ 4736 1363
+ 6141 3481
= 12974 1
* 282 25
* 599 150
= 12977 1
= 12977 3482
refl 12976
law 12980
subst 12979 25 5 2324 12981
subst 12978 1361 12704 2324 12982
= 1 12977
* 599 128
+ 6141 3482
= 12985 12986
* 606 8
+ 10444 8393
= 12988 12989
all 12990
spec 74 282 2324
spec 12991 17 12992
spec 12987 1 12993
subst 12984 12976 12973 12994 12981
subst 12975 12976 12704 12983 12995
= 11528 12960
= 1 6141
refl 4736
law 12999
subst 12998 4736 142 2324 13000
refl 10425
law 13002
subst 12997 142 4736 13001 13003
subst 12972 12973 12704 12996 13004
mp 12959 12971 13005
mp 7309 12958 13006
intro 13007
mp 12957 2324 13008
intro 13009
gen 13010
mp 122 2324 13011
intro 13012
dne 13013
mp 12703 2324 13014
intro 13015
mp 215 12953 13016
intro 13017
dne 13018
mp 12703 2324 13019
intro 13020
gen 13021
mp 12702 2324 13022
intro 13023
dne 13024
mp 9392 2324 13025
intro 13026
gen 13027
mp 344 2324 13028
intro 13029
dne 13030
intro 13031
intro 13032
gen 13033
gen 13034
gen 13035
mp 1343 12698 13036
intro 13037
mp 1318 2324 2324
intro 13039
intro 13040
mp 1320 2324 13041
intro 13042
dne 13043
mp 371 2324 2324
intro 13045
intro 13046
mp 1317 13044 13047
intro 13048
dne 13049
mp 371 2324 13050
mp 1320 2324 8244
intro 13052
dne 13053
mp 503 2324 13054
imp 584 503
imp 455 13056
all 13057
imp 13058 89
imp 9482 13059
imp 13060 89
imp 13061 89
imp 7418 13062
mp 13061 2324 2324
intro 13064
intro 13065
mp 13063 2324 13066
intro 13067
dne 13068
mp 13058 2324 2324
intro 13070
intro 13071
mp 13060 13069 13072
intro 13073
dne 13074
spec 13057 1 13075
mp 584 13076 2324
mp 503 13077 2324
intro 13078
intro 13079
gen 13080
mp 1324 13055 13081
intro 13082
mp 1327 13051 13083
intro 13084
intro 13085
gen 13086
gen 13087
gen 13088
mp 1334 13038 13089
intro 13090
imp 1289 89
all 13092
imp 13093 89
imp 10646 89
all 13095
imp 13096 89
spec 13095 1 2324
imp 1463 10646
imp 1504 10676
all 13100
imp 10768 10702
all 13102
all 13103
spec 1293 127 2324
spec 13104 17 13105
spec 13101 5 13106
spec 13099 1 13107
mp 1265 13108 2324
mp 1289 13098 13109
intro 13110
mp 13097 2324 13111
intro 13112
gen 13113
mp 1267 2324 13114
intro 13115
dne 13116
mp 13094 2324 13117
intro 13118
gen 13119
mp 1270 11316 13120
intro 13121
dne 13122
mp 1310 2324 13123
intro 13124
= 5 5
imp 206 13126
+ 59 17
= 13128 17
imp 13129 89
all 13130
imp 13131 89
imp 13132 89
imp 201 13133
imp 13134 89
imp 332 13135
imp 13136 89
imp 13127 13137
imp 13138 89
spec 1308 5 2324
intro 3407
mp 13127 2324 13141
mp 13136 13142 11380
intro 13143
mp 13139 13140 13144
intro 13145
mp 1310 2324 13146
intro 13147
mp 207 13125 13148
intro 13149
dne 13150
gen 13151
gen 13152
mp 1312 13091 13153
intro 13154
mp 1277 2324 11414
mp 510 2324 11408
spec 1280 5 2324
mp 1264 2324 10783
intro 13159
dne 13160
mp 1262 13158 13161
intro 13162
mp 1282 13157 13163
intro 13164
intro 13165
mp 1286 13156 13166
intro 13167
intro 13168
gen 13169
gen 13170
gen 13171
gen 13172
mp 1294 13155 13173
intro 13174
spec 425 1 2324
mp 332 13176 2324
imp 10558 89
all 13178
imp 13179 89
imp 10571 89
all 13181
imp 13182 89
subst 1203 5 208 2324 3407
= 7 183
imp 13185 89
all 13186
imp 13187 89
+ 11117 5
= 13189 142
imp 13190 89
all 13191
imp 13192 89
imp 13193 89
imp 13188 13194
imp 13195 89
imp 13196 89
all 13197
spec 403 1 2324
spec 402 17 13199
+ 2132 1
= 13201 282
imp 13202 89
imp 10207 13203
imp 13204 89
imp 13205 89
all 13206
imp 13207 89
imp 13208 89
all 13209
imp 13210 89
= 7 650
imp 13212 89
all 13213
imp 13214 89
+ 655 1
= 13216 599
imp 13217 89
imp 13215 13218
imp 13219 89
imp 13220 89
all 13221
imp 13222 89
imp 13223 89
all 13224
imp 13225 89
spec 13224 1 2324
imp 673 13191
imp 13228 89
spec 13206 5 2324
mp 673 2324 2324
mp 13190 13231 2324
intro 13232
mp 13229 13230 13233
intro 13234
mp 13208 13227 13235
intro 13236
mp 13226 2324 13237
intro 13238
gen 13239
mp 13192 2324 13240
intro 13241
dne 13242
intro 13243
mp 13193 2324 2324
intro 13245
intro 13246
mp 13195 2324 13247
intro 13248
dne 13249
mp 13193 13244 13250
intro 13251
mp 13188 2324 2324
intro 13253
intro 13254
mp 13195 2324 13255
intro 13256
dne 13257
mp 13188 13252 13258
intro 13259
mp 13196 13260 2324
mp 13211 2324 13261
intro 13262
gen 13263
mp 13198 13200 13264
intro 13265
dne 13266
subst 13183 208 5 13184 13267
mp 13180 2324 13268
intro 13269
gen 13270
mp 211 13177 13271
intro 13272
dne 13273
intro 13274
gen 13275
gen 13276
mp 1274 13175 13277
intro 13278
mp 102 2324 9906
spec 92 1 2324
mp 92 2324 13281
intro 2324
intro 13283
gen 13284
mp 1253 13282 13285
intro 13286
mp 1256 13280 13287
intro 13288
gen 13289
mp 1260 13279 13290
intro 13291
spec 229 1 2324
spec 228 0 13293
mp 1248 13294 2324
mp 112 13295 5041
intro 13296
gen 13297
mp 1250 13292 13298
intro 13299
mp 1003 2324 2324
intro 13301
intro 13302
mp 1005 2324 13303
intro 13304
dne 13305
spec 1002 5 13306
mp 927 13307 2324
= 51 5
spec 4790 5 4791
mp 1127 13310 4060
subst 1203 5 51 2324 3407
mp 13309 13311 13312
intro 13313
mp 1118 13308 13314
intro 13315
mp 1237 2324 13316
mp 1238 13317 9638
intro 13318
intro 13319
intro 13320
gen 13321
gen 13322
mp 1245 13300 13323
intro 13324
imp 466 1235
all 13326
all 13327
= 7 6
imp 13329 89
all 13330
imp 13331 89
imp 13188 1235
spec 13327 208 2324
spec 13333 1 13334
spec 107 208 2324
mp 13332 13335 13336
gen 13337
intro 13338
all 13333
imp 13327 13340
all 13341
= 7 0
imp 13343 89
all 13344
imp 13345 89
imp 13346 1235
all 13347
ind 13327
spec 196 1 2324
imp 112 201
imp 266 13351
spec 10222 0 10223
spec 13352 1 13353
mp 13346 13354 2324
mp 112 13355 5041
mp 195 13350 13356
intro 13357
dne 13358
intro 13359
gen 13360
mp 13348 13349 13361
spec 1037 1 2324
spec 5551 1 5552
mp 332 13364 11315
subst 946 51 1 2324 5557
mp 946 2324 13366
intro 13367
mp 4789 13365 13368
mp 998 13363 13369
mp 1007 13370 2324
imp 7297 89
imp 510 1235
spec 13373 1 2324
mp 466 13374 2324
spec 4790 1 4791
mp 998 13376 2324
subst 1000 1 51 2324 3265
mp 4788 13377 13378
intro 13379
mp 999 13375 13380
imp 584 89
imp 1006 13382
imp 13383 89
imp 13384 89
all 13385
imp 13386 89
spec 13385 1 2324
imp 1042 927
imp 9482 13389
spec 1045 5 7421
spec 13390 17 13391
mp 371 13392 2324
mp 9482 13393 2324
mp 503 8250 13394
intro 13395
mp 7295 13388 13396
intro 13397
intro 13398
mp 1230 2324 13047
intro 13400
dne 13401
mp 371 13399 13402
intro 13403
mp 1230 2324 8252
intro 13405
dne 13406
mp 1006 13404 13407
intro 13408
mp 1231 13409 2324
mp 13387 2324 13410
intro 13411
gen 13412
mp 1233 13381 13413
intro 13414
dne 13415
intro 13416
mp 466 2324 2324
intro 13418
intro 13419
mp 1028 2324 13420
intro 13421
dne 13422
mp 466 13417 13423
intro 13424
mp 998 2324 2324
intro 13426
intro 13427
mp 1028 2324 13428
intro 13429
dne 13430
mp 998 13425 13431
intro 13432
mp 1029 2324 2324
intro 13434
intro 13435
mp 1031 2324 13436
intro 13437
dne 13438
mp 1029 13433 13439
intro 13440
mp 1031 2324 13047
intro 13442
dne 13443
mp 371 13441 13444
intro 13445
mp 1032 13446 2324
mp 13372 2324 13447
intro 13448
gen 13449
mp 1034 13371 13450
intro 13451
dne 13452
mp 1234 2324 13453
intro 13454
imp 92 89
imp 1006 13456
imp 13457 89
spec 1232 1 2324
mp 92 8250 13281
intro 13460
mp 13458 13459 13461
intro 13462
mp 1234 2324 13463
intro 13464
mp 1007 13455 13465
intro 13466
dne 13467
mp 1234 2324 13468
intro 13469
* 246 1
= 13471 5
imp 13472 89
all 13473
imp 13474 89
imp 13475 89
imp 1229 13476
imp 13477 89
spec 1232 246 2324
mp 1229 2324 2324
spec 102 246 2324
subst 13475 0 1 11376 13481
mp 13475 13480 13482
intro 13483
mp 13478 13479 13484
intro 13485
mp 1234 2324 13486
intro 13487
mp 207 13470 13488
intro 13489
dne 13490
intro 13491
intro 13492
imp 1458 1235
spec 13494 1 2324
imp 136 201
imp 827 13496
spec 10222 5 10223
spec 13497 17 13498
mp 466 13499 2324
= 752 6
imp 13501 89
all 13502
imp 13503 89
imp 13504 136
spec 355 5 2324
spec 13505 17 13506
mp 673 13507 2324
mp 462 13500 13508
mp 510 13495 13509
intro 13510
gen 13511
mp 13327 13493 13512
intro 13513
gen 13514
intro 13515
gen 13516
mp 13342 13362 13517
mp 13328 13339 13518
mp 1236 13325 13519
intro 13520
imp 1222 89
imp 2630 13522
imp 998 13523
all 13524
s 246
+ 13526 1
* 246 246
= 13527 13528
imp 13529 89
all 13530
imp 13531 89
= 13527 1068
imp 13533 89
all 13534
imp 13535 89
imp 219 13522
imp 998 13537
all 13538
imp 13539 1229
imp 13536 13540
imp 1218 13541
spec 1213 246 2324
spec 13542 51 13543
+ 246 0
= 13545 246
spec 1216 0 2324
= 13545 1
refl 246
law 13549
subst 1223 246 5452 5495 13550
+ 5452 0
add0 5452
law 13553
+ 1 0
= 13545 13555
refl 13545
law 13557
subst 13556 246 5452 5495 13558
subst 13548 13552 5452 13554 13559
subst 13548 5452 246 13551 13560
mp 13546 13547 13561
intro 13562
mp 1218 13544 13563
+ 13526 51
= 13565 13528
spec 13530 51 2324
= 13565 1
+ 51 5452
+ 51 13569
= 1 13528
= 13528 1
* 5452 5452
= 13573 1
+ 5452 5452
+ 5452 1
+ 51 319
= 13576 13577
+ 5722 1
+ 51 8
= 13579 13580
all 13581
spec 23 51 2324
spec 13582 51 13583
spec 13578 5452 13584
* 51 5452
+ 13586 13586
= 13587 1
+ 5452 13586
= 13589 13576
= 13586 1
+ 1054 1054
= 13592 1
+ 51 1054
= 13594 319
refl 13594
law 13596
subst 13595 1054 51 4007 13597
+ 1 1054
= 13592 13599
refl 13592
law 13601
subst 13600 1054 51 4007 13602
subst 13593 13594 5452 13598 13603
* 51 319
+ 1054 55
= 13605 13606
* 51 8
+ 248 55
= 13608 13609
all 13610
spec 74 51 2324
spec 13611 51 13612
spec 13607 51 13613
subst 13591 13592 5452 13604 13614
refl 13589
law 13616
subst 13590 13586 5452 13615 13617
+ 1 13586
= 13587 13619
refl 13587
law 13621
subst 13620 13586 5452 13615 13622
subst 13588 13589 13575 13618 13623
* 5452 1
+ 55 55
= 13625 13626
* 5722 1
+ 55 59
= 13628 13629
all 13630
spec 80 51 2324
spec 13631 51 13632
spec 13627 5452 13633
subst 13574 13587 13575 13624 13634
subst 13574 13575 13570 13585 13635
* 5452 246
= 13637 13625
refl 13637
law 13639
subst 13638 246 5452 5495 13640
= 13528 5441
refl 13528
law 13643
subst 13642 246 5452 5495 13644
subst 13572 13637 13573 13641 13645
subst 13572 13573 13570 13636 13646
subst 13571 13528 13570 13647 13644
+ 13569 51
= 13649 1
+ 5452 51
+ 51 13651
= 13652 319
spec 13578 51 13584
refl 13652
law 13655
subst 13653 13651 13569 13654 13656
+ 13569 1
+ 51 13576
= 13658 13659
spec 13582 5452 13583
spec 13660 51 13661
subst 13650 13652 13570 13657 13662
+ 1 51
= 13565 13664
= 13526 1
s 5452
= 1 13651
= 13651 1
s 13552
= 13670 208
refl 13670
law 13672
subst 13671 13552 5452 13554 13673
addS 5452 0
law 13675
subst 13669 13670 13667 13674 13676
refl 13651
law 13678
subst 13668 13651 13667 13677 13679
= 13526 208
refl 13526
law 13682
subst 13681 246 5452 5495 13683
subst 13666 13667 13651 13680 13684
subst 13666 13651 13569 13654 13685
refl 13565
law 13687
subst 13665 13526 13569 13686 13688
subst 13568 13649 13570 13663 13689
subst 13568 13570 13528 13648 13690
mp 13566 13567 13691
intro 13692
mp 13532 13564 13693
mp 998 2636 2324
mp 2630 13695 2324
mp 2625 2626 13696
intro 13697
intro 13698
intro 13699
gen 13700
mp 13525 13694 13701
mp 1229 13521 13702
intro 13703
= 1074 142
imp 13705 89
all 13706
imp 13707 89
= 649 1068
imp 13709 89
all 13710
imp 13711 89
imp 13712 89
imp 13708 13713
imp 13714 89
imp 13715 123
all 13716
imp 13717 1199
imp 998 13718
all 13719
imp 13720 89
imp 1127 13721
imp 13722 89
imp 1209 13723
imp 13723 1209
imp 13725 89
imp 13724 13726
spec 1197 5 2324
mp 13725 2324 2324
intro 13729
intro 13730
mp 13727 13728 13731
intro 13732
dne 13733
imp 367 13382
imp 998 13735
spec 13736 1 2324
mp 998 13737 2324
imp 9065 89
imp 13739 367
spec 1064 5 2324
spec 13740 1 13741
imp 13715 89
all 13743
spec 1115 17 2324
= 649 142
imp 13746 89
all 13747
imp 13748 89
spec 196 127 2324
* 386 386
+ 13751 1
= 13752 142
imp 13753 89
all 13754
imp 13755 89
= 649 13751
imp 13757 89
all 13758
imp 13759 89
* 648 648
= 2131 13761
imp 13762 89
all 13763
imp 13764 89
+ 13761 1
= 13766 5
imp 13767 89
all 13768
imp 13769 89
imp 13770 11273
imp 13765 13771
= 2183 17
imp 13773 89
all 13774
imp 13775 89
= 2183 5
imp 13777 89
all 13778
imp 13779 89
imp 123 13780
imp 13776 13781
all 13782
* 183 183
spec 140 386 2324
spec 13783 13784 13785
spec 13772 127 13786
mp 13760 13787 2324
= 13752 427
imp 13789 89
all 13790
imp 13791 89
= 13766 1163
imp 13793 89
all 13794
imp 13795 89
= 1164 5
imp 13797 89
all 13798
imp 13799 89
imp 13800 13770
imp 13796 13801
* 650 650
+ 13803 1
= 13804 17
imp 13805 89
all 13806
imp 13807 89
= 13804 5
imp 13809 89
all 13810
imp 13811 89
imp 123 13812
imp 13808 13813
all 13814
* 1 1
spec 140 13784 2324
spec 13815 13816 13817
spec 13802 127 13818
= 13766 69
imp 13820 89
all 13821
imp 13822 89
imp 9075 13823
imp 9071 13824
= 2131 127
imp 13826 89
all 13827
imp 13828 89
+ 8869 1
= 13830 163
imp 13831 89
all 13832
imp 13833 89
imp 123 13834
imp 13829 13835
all 13836
= 2183 127
imp 13838 89
all 13839
imp 13840 89
* 876 17
+ 13842 1
= 13843 163
imp 13844 89
all 13845
imp 13846 89
imp 123 13847
imp 13841 13848
all 13849
all 13850
spec 172 183 2324
spec 13851 1 13852
spec 13837 183 13853
spec 13825 1 13854
imp 136 9075
imp 1136 13856
= 2131 17
imp 13858 89
all 13859
imp 13860 89
imp 123 11273
imp 13861 13862
all 13863
spec 140 183 2324
spec 13864 5 13865
spec 13857 1 13866
mp 10219 13867 2324
= 1074 282
imp 13869 89
all 13870
imp 13871 89
= 2131 1068
imp 13873 89
all 13874
imp 13875 89
imp 13876 89
imp 13872 13877
imp 13878 89
imp 13879 136
spec 13880 1 2324
mp 13715 13881 2324
mp 123 13868 13882
mp 9065 13855 13883
mp 9065 13884 13883
mp 13792 13819 13885
mp 13708 2324 2324
intro 13887
intro 13888
mp 13714 2324 13889
intro 13890
dne 13891
mp 13708 13886 13892
mp 13756 13788 13893
mp 13749 13750 13894
mp 89 2324 13895
intro 13896
gen 13897
mp 13744 13745 13898
intro 13899
dne 13900
intro 13901
mp 1062 13742 13902
mp 219 13738 13903
mp 503 13904 2324
intro 13905
intro 13906
intro 13907
gen 13908
mp 13720 4055 13909
intro 13910
mp 13723 13734 13911
intro 13912
intro 13913
intro 13914
gen 13915
gen 13916
mp 1214 13704 13917
intro 13918
mp 1005 2324 13428
intro 13920
dne 13921
mp 998 2324 13922
imp 1179 89
all 13924
spec 1115 5 2324
imp 9065 1007
imp 1696 13927
imp 1042 13928
spec 1131 5 2324
spec 13929 17 13930
mp 9482 13931 2324
mp 1127 13932 2324
imp 201 9065
imp 11101 13934
spec 9078 208 9079
spec 13935 17 13936
imp 136 13504
spec 190 5 2324
spec 13938 1 13939
imp 13715 136
spec 13941 1 2324
mp 1179 13942 2324
mp 123 13940 13943
mp 188 13937 13944
imp 13715 1458
spec 1161 17 2324
mp 1696 13947 4798
spec 13946 1 13948
mp 1179 13949 2324
mp 510 13945 13950
mp 827 13933 13951
mp 1702 13952 2324
mp 89 2324 13953
intro 13954
gen 13955
mp 13925 13926 13956
intro 13957
dne 13958
intro 13959
intro 13960
intro 13961
gen 13962
mp 1189 13923 13963
intro 13964
intro 13965
mp 1193 2324 13966
mp 998 13363 2324
mp 1007 13968 2324
imp 13879 123
all 13970
imp 13971 13382
imp 998 13972
spec 13973 1 2324
spec 1025 1 2324
spec 1024 17 13975
= 64 17
spec 501 5 2324
= 9469 1
subst 13979 59 17 2324 9388
mp 13977 13978 13980
intro 13981
mp 503 13976 13982
mp 1696 4943 2324
mp 580 11394 13984
mp 5377 13985 5681
intro 13986
mp 1594 13983 13987
mp 206 13988 11312
intro 13989
mp 2604 11311 13990
mp 332 13364 13991
imp 9065 1507
spec 204 5 2324
spec 13993 17 13994
mp 827 13995 2324
subst 6682 51 1 13378 6686
subst 6681 59 5 13997 6689
subst 1506 59 17 2324 13998
mp 1544 13996 13999
intro 14000
mp 946 14001 13366
intro 14002
mp 4789 13992 14003
mp 998 13974 14004
= 1164 142
imp 14006 89
all 14007
imp 14008 89
* 127 127
+ 14010 1
= 14011 282
imp 14012 89
all 14013
imp 14014 89
imp 14015 13880
= 1164 599
imp 14017 89
all 14018
imp 14019 89
= 1074 599
imp 14021 89
all 14022
imp 14023 89
= 2183 1068
imp 14025 89
all 14026
imp 14027 89
imp 14028 89
imp 14024 14029
imp 14030 89
imp 14031 123
imp 14020 14032
all 14033
spec 1183 127 2324
spec 14034 5 14035
spec 14016 1 14036
all 1461
imp 14038 89
= 1164 436
imp 14040 89
all 14041
imp 14042 89
= 14011 1490
imp 14044 89
all 14045
imp 14046 89
= 14011 5
imp 14048 89
all 14049
imp 14050 89
imp 4642 14051
imp 14047 14052
* 142 142
+ 14054 1
= 14055 17
imp 14056 89
all 14057
imp 14058 89
= 14055 5
imp 14060 89
all 14061
imp 14062 89
imp 123 14063
imp 14059 14064
all 14065
spec 140 427 2324
spec 14066 69 14067
spec 14053 127 14068
= 128 142
imp 14070 89
all 14071
imp 14072 89
= 14011 1394
imp 14074 89
all 14075
imp 14076 89
imp 136 14077
imp 14073 14078
= 143 282
imp 14080 89
all 14081
imp 14082 89
= 162 1361
imp 14084 89
all 14085
imp 14086 89
imp 123 14087
imp 14083 14088
all 14089
= 4737 163
imp 14091 89
all 14092
imp 14093 89
imp 123 14094
imp 5994 14095
all 14096
all 14097
spec 172 5 2324
spec 14098 17 14099
spec 14090 5 14100
spec 14079 5 14101
imp 132 89
imp 722 89
imp 14104 451
spec 221 17 2324
spec 14105 5 14106
mp 14103 14107 2324
mp 462 14102 14108
mp 4900 14109 4946
mp 14043 14069 14110
= 69 127
spec 4770 127 4771
mp 14112 14113 2324
mp 14039 14111 14114
mp 14009 14037 14115
mp 13715 14116 2324
intro 14117
gen 14118
mp 13717 14005 14119
mp 503 14120 13982
mp 89 2324 14121
intro 14122
all 13941
spec 13973 5 2324
mp 1127 14125 2324
= 14011 142
imp 14127 89
all 14128
imp 14129 89
= 14055 282
imp 14131 89
all 14132
imp 14133 89
imp 13879 722
imp 14134 14135
spec 14034 17 14035
spec 14136 1 14137
= 14011 436
imp 14139 89
all 14140
imp 14141 89
= 14055 1490
imp 14143 89
all 14144
imp 14145 89
imp 4642 14063
imp 14146 14147
* 282 282
+ 14149 1
= 14150 17
imp 14151 89
all 14152
imp 14153 89
= 14150 5
imp 14155 89
all 14156
imp 14157 89
imp 123 14158
imp 14154 14159
all 14160
spec 140 1163 2324
spec 14161 69 14162
spec 14148 127 14163
= 14055 1394
imp 14165 89
all 14166
imp 14167 89
imp 722 14168
imp 4725 14169
spec 4744 17 4761
spec 14170 5 14171
mp 4721 14172 4764
mp 132 14173 2324
mp 14142 14164 14174
mp 14039 14175 14114
mp 14130 14138 14176
mp 13715 14177 2324
intro 14178
gen 14179
mp 14124 14126 14180
mp 9482 14181 2324
mp 89 2324 14182
intro 14183
mp 215 14123 14184
intro 14185
dne 14186
mp 89 2324 14187
intro 14188
gen 14189
mp 370 2324 14190
intro 14191
dne 14192
intro 14193
mp 466 14194 13423
intro 14195
mp 998 14196 13431
intro 14197
mp 1029 14198 13439
intro 14199
mp 371 14200 13444
intro 14201
mp 1032 14202 2324
mp 89 2324 14203
intro 14204
gen 14205
mp 1034 13969 14206
intro 14207
dne 14208
intro 14209
dne 14210
intro 14211
mp 1189 2324 2324
intro 14213
intro 14214
mp 1191 2324 14215
intro 14216
dne 14217
mp 1189 14212 14218
intro 14219
mp 1191 2324 13428
intro 14221
dne 14222
mp 998 14220 14223
intro 14224
mp 1192 14225 2324
intro 14226
mp 1194 13967 14227
intro 14228
gen 14229
mp 1198 13919 14230
intro 14231
spec 1064 1 2324
spec 1063 5 14233
= 752 127
imp 14235 89
all 14236
imp 14237 89
spec 196 17 2324
+ 1068 1
= 14240 127
imp 14241 89
all 14242
imp 14243 89
= 649 13784
imp 14245 89
all 14246
imp 14247 89
+ 13784 1
= 14249 5
imp 14250 89
all 14251
imp 14252 89
imp 14253 9075
imp 14248 14254
* 208 208
spec 13864 14256 13865
spec 14255 17 14257
mp 1176 2324 2324
intro 14259
intro 14260
mp 1178 2324 14261
intro 14262
dne 14263
mp 1176 14258 14264
= 14240 1163
imp 14266 89
all 14267
imp 14268 89
= 14249 14010
imp 14270 89
all 14271
imp 14272 89
imp 14051 14253
imp 14273 14274
= 13752 17
imp 14276 89
all 14277
imp 14278 89
= 13752 5
imp 14280 89
all 14281
imp 14282 89
imp 123 14283
imp 14279 14284
all 14285
spec 140 14256 2324
spec 14286 427 14287
spec 14275 17 14288
= 14249 163
imp 14290 89
all 14291
imp 14292 89
imp 201 14293
imp 827 14294
= 752 142
imp 14296 89
all 14297
imp 14298 89
* 386 17
+ 14300 1
= 14301 1394
imp 14302 89
all 14303
imp 14304 89
imp 123 14305
imp 14299 14306
all 14307
* 648 17
+ 14309 1
= 14310 163
imp 14311 89
all 14312
imp 14313 89
imp 123 14314
imp 1136 14315
all 14316
all 14317
spec 172 208 2324
spec 14318 5 14319
spec 14308 208 14320
spec 14295 5 14321
mp 466 14322 2324
mp 466 14323 2324
mp 14269 14289 14324
mp 1168 14325 2324
mp 14244 14265 14326
mp 14238 14239 14327
intro 14328
mp 1027 14234 14329
intro 14330
intro 14331
gen 14332
gen 14333
gen 14334
mp 1184 14232 14335
intro 14336
imp 1179 510
imp 1696 14338
spec 1158 5 2324
spec 14339 1 14340
mp 1127 14341 2324
mp 1093 14342 2324
intro 14343
gen 14344
intro 14345
gen 14346
mp 1162 14337 14347
intro 14348
imp 375 510
spec 646 5 2324
spec 14350 1 14351
= 184 17
imp 14353 89
all 14354
imp 14355 89
spec 196 5 2324
= 1164 17
imp 14358 89
all 14359
imp 14360 89
= 184 1163
imp 14362 89
all 14363
imp 14364 89
= 752 14010
imp 14366 89
all 14367
imp 14368 89
imp 14051 9065
imp 14369 14370
spec 9078 427 9079
spec 14371 5 14372
spec 1154 5 2324
mp 1127 14374 2324
mp 14365 14373 14375
= 1164 427
imp 14377 89
all 14378
imp 14379 89
= 14011 1163
imp 14381 89
all 14382
imp 14383 89
imp 13800 14051
imp 14384 14385
spec 14066 13816 14067
spec 14386 5 14387
= 14011 69
imp 14389 89
all 14390
imp 14391 89
imp 136 14392
imp 132 14393
spec 14098 1 14099
spec 170 5 14395
spec 14394 1 14396
mp 123 14397 2324
mp 123 14398 2324
mp 14380 14388 14399
mp 1086 2324 2324
intro 14401
intro 14402
mp 1092 2324 14403
intro 14404
dne 14405
mp 1086 14400 14406
mp 14361 14376 14407
mp 14356 14357 14408
intro 14409
mp 215 14352 14410
intro 14411
intro 14412
gen 14413
gen 14414
mp 1159 14349 14415
intro 14416
+ 249 1
= 14418 427
imp 14419 89
all 14420
imp 14421 89
= 7 249
imp 14423 89
all 14424
imp 14425 89
= 184 8955
imp 14427 89
all 14428
imp 14429 89
+ 8955 1
= 14431 5
imp 14432 89
all 14433
imp 14434 89
imp 14435 201
imp 14430 14436
s 55
spec 10222 14438 10223
spec 14437 13816 14439
= 208 14438
= 6 1
imp 14442 201
spec 125 208 2324
spec 14443 14438 14444
= 1 249
= 249 1
spec 15 1 2324
spec 14 51 14448
= 1 5727
= 5727 1
s 13555
= 5734 208
add0 1
law 14454
refl 14452
law 14456
subst 14453 13555 1 14455 14457
addS 1 0
law 14459
subst 14451 14452 208 14458 14460
refl 13664
law 14462
subst 14450 13664 208 14461 14463
= 249 208
refl 14438
law 14466
subst 14465 55 1 5784 14467
subst 14447 208 13664 14464 14468
subst 14447 13664 319 14449 14469
subst 14446 14438 319 14470 14467
subst 14442 13664 319 14449 14464
subst 14442 319 14438 14471 14472
mp 14441 14445 14473
mp 14426 14440 14474
= 14431 1163
imp 14476 89
all 14477
imp 14478 89
imp 13800 14435
imp 14479 14480
s 4850
+ 14482 1
= 14483 17
imp 14484 89
all 14485
imp 14486 89
= 14483 5
imp 14488 89
all 14489
imp 14490 89
imp 123 14491
imp 14487 14492
all 14493
spec 140 14438 2324
spec 14494 13816 14495
spec 14481 13816 14496
= 14431 69
imp 14498 89
all 14499
imp 14500 89
imp 123 14501
imp 328 14502
imp 1127 14503
= 14431 163
imp 14505 89
all 14506
imp 14507 89
imp 123 14508
imp 328 14509
imp 1696 14510
all 14511
all 14512
spec 1148 51 2324
spec 14513 1 14514
spec 14512 1 14515
spec 14504 1 14516
mp 998 14517 2324
spec 4935 1 4940
mp 4933 14519 4942
mp 998 14520 2324
mp 332 14518 14521
mp 107 14522 5546
mp 14422 14497 14523
= 13816 13816
= 427 1
imp 14526 13800
spec 125 13816 2324
spec 14527 13816 14528
refl 13816
law 14530
mp 14525 14529 14531
mp 1078 14524 14532
mp 14422 14475 14533
intro 14534
gen 14535
mp 1155 14417 14536
intro 14537
= 1138 14309
imp 14539 89
all 14540
imp 14541 89
* 650 127
= 1972 14543
imp 14544 89
all 14545
imp 14546 89
+ 14543 1
= 14548 5
imp 14549 89
all 14550
imp 14551 89
= 1972 5
imp 14553 89
all 14554
imp 14555 89
imp 14552 14556
imp 14547 14557
= 6781 17
imp 14559 89
all 14560
imp 14561 89
= 6781 5
imp 14563 89
all 14564
imp 14565 89
imp 123 14566
imp 14562 14567
all 14568
s 163
spec 140 14570 2324
spec 14569 2132 14571
spec 14558 70 14572
+ 161 51
+ 14574 1
= 14575 14309
imp 14576 89
all 14577
imp 14578 89
= 1138 14574
imp 14580 89
all 14581
imp 14582 89
+ 1970 51
= 1972 14584
imp 14585 89
all 14586
imp 14587 89
+ 14584 1
= 14589 5
imp 14590 89
all 14591
imp 14592 89
imp 14593 14556
imp 14588 14594
+ 163 51
spec 14569 14596 14571
spec 14595 2132 14597
= 14570 14596
= 1137 1
imp 14600 14556
spec 125 14570 2324
spec 14601 14596 14602
+ 51 1866
= 1 14574
= 14574 1
+ 1866 51
+ 1626 1
+ 1 1626
= 14608 14609
spec 15 1866 2324
spec 14610 51 14611
= 14574 13664
refl 14596
law 14614
subst 14613 163 1866 7898 14615
subst 14606 14607 14604 14612 14616
subst 14605 14596 14604 14617 14615
s 1866
+ 1626 51
= 1 14620
= 14620 1
+ 1866 0
s 14623
+ 1626 0
s 14625
= 14626 208
add0 1866
law 14628
refl 14624
law 14630
subst 14627 14623 1866 14629 14631
addS 1866 0
law 14633
subst 14622 14624 14619 14632 14634
refl 14607
law 14636
subst 14621 14607 14619 14635 14637
= 1137 208
refl 14570
law 14640
subst 14639 163 1866 7898 14641
subst 14600 14619 14607 14638 14642
subst 14600 14607 14604 14612 14643
subst 14600 14604 14596 14618 14644
mp 14599 14603 14645
mp 14583 14598 14646
+ 161 17
+ 14648 1
= 14649 14309
imp 14650 89
all 14651
imp 14652 89
= 14575 14648
imp 14654 89
all 14655
imp 14656 89
+ 1970 127
= 14589 14658
imp 14659 89
all 14660
imp 14661 89
+ 14658 1
= 14663 5
imp 14664 89
all 14665
imp 14666 89
imp 14667 14593
imp 14662 14668
+ 2285 51
+ 14670 1
= 14671 17
imp 14672 89
all 14673
imp 14674 89
= 14671 5
imp 14676 89
all 14677
imp 14678 89
imp 123 14679
imp 14675 14680
all 14681
+ 163 5
spec 140 14596 2324
spec 14682 14683 14684
spec 14669 2132 14685
= 162 161
imp 14687 89
all 14688
imp 14689 89
+ 1970 1
= 14691 1970
imp 14692 89
all 14693
imp 14694 89
+ 1970 5
= 14589 14696
imp 14697 89
all 14698
imp 14699 89
imp 332 14700
imp 14695 14701
+ 2285 1
= 14703 2285
imp 14704 89
all 14705
imp 14706 89
+ 2285 17
+ 14708 1
+ 2285 5
= 14709 14710
imp 14711 89
all 14712
imp 14713 89
imp 123 14714
imp 14707 14715
all 14716
+ 3706 1
= 14718 127
imp 14719 89
all 14720
imp 14721 89
+ 3706 17
+ 14723 1
= 14724 150
imp 14725 89
all 14726
imp 14727 89
imp 123 14728
imp 14722 14729
all 14730
all 14731
spec 159 163 2324
spec 14732 163 14733
spec 14717 51 14734
spec 14702 5 14735
spec 107 163 2324
mp 14690 14736 14737
mp 328 14738 2324
mp 14657 14686 14739
= 14683 2132
= 14648 1
imp 14742 14667
spec 125 14683 2324
spec 14743 2132 14744
+ 5 1866
= 1 14309
= 14309 1
* 3447 5
* 6958 17
= 14750 1
+ 248 163
+ 4840 161
= 14753 1
+ 5 163
+ 17 161
= 14756 25
refl 14755
law 14758
subst 14757 163 1866 7898 14759
+ 1 161
= 14753 14761
refl 14752
law 14763
subst 14762 248 5 4869 14764
subst 14754 14755 14746 14760 14765
* 6958 1
+ 55 1396
= 14767 14768
spec 13631 127 13632
spec 14769 5 14770
subst 14751 14752 14746 14766 14771
= 14309 7867
= 648 1
spec 5122 51 5123
= 1 6970
= 6970 1
+ 142 0
s 14778
= 14779 208
refl 3504
law 14781
subst 14780 3503 127 10601 14782
addS 127 0
law 14784
subst 14777 3504 386 14783 14785
refl 3498
law 14787
subst 14776 3498 386 14786 14788
subst 14774 3498 3447 14775 14789
refl 2132
law 14791
subst 14773 386 3447 14790 14792
subst 14748 14749 14746 14772 14793
subst 14747 2132 14746 14794 14792
+ 1866 5
spec 14610 5 14611
= 14648 42
refl 14683
law 14799
subst 14798 163 1866 7898 14800
subst 14742 14796 14746 14797 14801
subst 14742 14746 2132 14795 14802
mp 14741 14745 14803
mp 14653 14740 14804
mp 14579 14647 14805
mp 14542 14573 14806
= 2131 142
imp 14808 89
all 14809
imp 14810 89
= 14548 1394
imp 14812 89
all 14813
imp 14814 89
imp 136 14815
imp 14811 14816
= 2183 282
imp 14818 89
all 14819
imp 14820 89
= 13843 1361
imp 14822 89
all 14823
imp 14824 89
imp 123 14825
imp 14821 14826
all 14827
= 2348 127
imp 14829 89
all 14830
imp 14831 89
* 1830 17
+ 14833 1
= 14834 163
imp 14835 89
all 14836
imp 14837 89
imp 123 14838
imp 14832 14839
all 14840
all 14841
spec 172 386 2324
spec 14842 17 14843
spec 14828 5 14844
spec 14817 1 14845
mp 1136 14846 2324
mp 123 14847 2324
mp 14314 14807 14848
intro 14849
intro 14850
intro 14851
gen 14852
gen 14853
gen 14854
gen 14855
mp 1149 14538 14856
intro 14857
imp 1507 1007
imp 2392 14859
imp 1042 14860
spec 1122 5 2324
spec 14861 1 14862
mp 927 14863 2324
mp 1127 13310 2324
mp 13309 14865 13312
intro 14866
mp 1118 14864 14867
spec 13993 1 13994
mp 201 14869 2324
mp 202 14868 14870
intro 14871
intro 14872
intro 14873
gen 14874
gen 14875
mp 1132 14858 14876
intro 14877
mp 1118 13308 2324
mp 119 2324 14879
intro 14880
intro 14881
intro 14882
intro 14883
gen 14884
gen 14885
mp 1123 14878 14886
intro 14887
= 1074 183
imp 14889 89
all 14890
imp 14891 89
+ 286 1
= 14893 1068
imp 14894 89
all 14895
imp 14896 89
imp 14897 89
imp 14892 14898
imp 14899 89
imp 14900 89
all 14901
imp 14902 89
imp 1115 14903
all 14904
= 1074 0
imp 14906 89
all 14907
imp 14908 89
= 319 1068
imp 14910 89
all 14911
imp 14912 89
imp 14913 89
imp 14909 14914
imp 14915 89
imp 14916 89
all 14917
imp 14918 89
ind 1115
spec 14917 0 2324
mp 1061 14921 2324
intro 14922
mp 14919 14920 14923
= 1074 648
imp 14925 89
all 14926
imp 14927 89
+ 887 1
= 14929 1068
imp 14930 89
all 14931
imp 14932 89
imp 14933 89
imp 14928 14934
imp 14935 89
imp 14936 89
all 14937
imp 14938 89
imp 1179 14939
spec 1111 5 2324
spec 14940 1 14941
mp 1093 14942 2324
mp 1109 2324 14943
intro 14944
gen 14945
mp 1114 2324 14946
intro 14947
dne 14948
intro 14949
gen 14950
mp 14905 14924 14951
mp 1116 14888 14952
intro 14953
= 14240 183
imp 14955 89
all 14956
imp 14957 89
s 6
* 14959 14959
= 14893 14960
imp 14961 89
all 14962
imp 14963 89
imp 14964 89
imp 14958 14965
imp 14966 89
spec 1107 208 2324
* 286 286
= 7 14969
imp 14970 89
all 14971
imp 14972 89
imp 14973 89
imp 14253 14974
imp 14975 89
= 8 13784
imp 14977 89
all 14978
imp 14979 89
= 1068 1
imp 14980 14981
imp 14253 14982
spec 229 14256 2324
spec 14983 6 14984
= 1099 5
imp 14986 89
all 14987
imp 14988 89
imp 14989 89
= 8 386
imp 14991 89
all 14992
imp 14993 89
imp 14990 14994
spec 1064 6 2324
spec 14995 14256 14996
mp 14898 14997 2324
mp 14958 14985 14998
mp 1090 2324 2324
intro 15000
intro 15001
mp 1092 2324 15002
intro 15003
dne 15004
mp 1090 14999 15005
spec 1081 208 2324
subst 14976 14256 6 15006 15007
mp 14967 14968 15008
intro 15009
mp 1109 2324 15010
intro 15011
spec 1107 1 2324
= 25 183
imp 15014 89
all 15015
imp 15016 89
imp 136 13800
imp 1168 15018
= 14011 17
imp 15020 89
all 15021
imp 15022 89
imp 123 14051
imp 15023 15024
all 15025
spec 140 13816 2324
spec 15026 5 15027
spec 15019 6 15028
mp 1086 15029 14406
spec 117 5 2324
mp 15017 15030 15031
mp 14892 2324 15032
mp 14897 15033 2324
intro 15034
mp 14900 15013 15035
intro 15036
mp 1109 2324 15037
intro 15038
mp 14898 15012 15039
intro 15040
dne 15041
intro 15042
gen 15043
gen 15044
mp 1112 14954 15045
intro 15046
spec 107 13816 2324
mp 1078 2324 15048
spec 1072 1 2324
mp 1072 15049 15050
intro 15051
gen 15052
mp 1082 15047 15053
intro 15054
s 13816
+ 15056 5220
= 15057 14256
spec 1070 5220 2324
+ 1066 5198
= 15060 1
+ 1 13816
+ 1 15062
+ 51 15063
= 1 1068
* 319 319
* 5722 5722
= 15067 1
+ 319 15062
spec 13582 1 13583
spec 13581 15062 15070
* 1 319
+ 13605 15072
* 51 5722
* 5 5722
+ 15074 15075
= 15076 1
+ 319 15072
+ 5722 15075
= 15079 13579
= 15075 1
+ 52 13816
+ 2233 427
+ 1 427
= 15083 15084
refl 15082
law 15086
subst 15085 52 1 5462 15087
spec 5474 1 5476
subst 15081 15082 15062 15088 15089
refl 15078
law 15091
subst 15080 15072 15062 15090 15092
+ 1 15075
= 15076 15094
= 15074 1
+ 1054 248
= 15097 1
+ 51 55
+ 51 248
= 15100 319
refl 15099
law 15102
subst 15101 55 1 5784 15103
+ 1 248
= 15097 15105
refl 13606
law 15107
subst 15106 1054 51 4007 15108
subst 15098 15099 319 15104 15109
spec 13607 1 13613
subst 15096 13606 319 15110 15111
refl 15073
law 15113
subst 15095 13605 319 15112 15114
subst 15077 15078 15069 15093 15115
spec 13631 1 13632
spec 13630 319 15117
subst 15068 15073 15069 15116 15118
subst 15068 15069 15064 15071 15119
* 319 208
* 5722 6
= 15122 13628
refl 15121
law 15124
subst 15123 208 319 14472 15125
* 1 6
= 1068 15127
refl 14256
law 15129
subst 15128 208 319 14472 15130
subst 14981 15121 15066 15126 15131
subst 14981 15066 15064 15120 15132
subst 15065 14256 15064 15133 15130
+ 51 13816
+ 15135 5220
+ 51 427
+ 15137 5198
= 15138 1
+ 13816 5220
+ 51 15140
+ 427 5198
+ 51 15142
= 15143 319
= 15142 1
+ 13816 1
+ 1 15146
+ 427 5
+ 5 15148
= 15149 8
= 1074 15084
spec 15 13816 2324
spec 15151 1 15152
refl 15147
law 15154
subst 15150 15146 15062 15153 15155
+ 427 8
+ 5 1074
= 15157 15158
+ 1163 8
+ 5 1164
= 15160 15161
all 15162
spec 34 13816 2324
spec 15163 1 15164
spec 15159 1 15165
subst 15145 15147 15063 15156 15166
refl 15141
law 15168
subst 15144 15140 15063 15167 15169
+ 15137 1
+ 51 1074
= 15171 15172
spec 13582 13816 13583
spec 15173 5220 15174
subst 15139 15141 15064 15170 15175
+ 1 5198
= 15060 15177
= 1066 1
+ 13816 51
spec 15151 51 15152
+ 427 51
= 1 15182
= 15182 1
+ 13816 0
s 15185
+ 427 0
s 15187
= 15188 208
add0 13816
law 15190
refl 15186
law 15192
subst 15189 15185 13816 15191 15193
addS 13816 0
law 15195
subst 15184 15186 15056 15194 15196
refl 15180
law 15198
subst 15183 15180 15056 15197 15199
subst 15179 15180 15135 15181 15200
refl 15057
law 15202
subst 15178 15056 15135 15201 15203
subst 15061 15136 15064 15176 15204
subst 15061 15064 14256 15134 15205
mp 15058 15059 15206
intro 15207
gen 15208
mp 1073 15055 15209
intro 15210
imp 219 89
spec 646 1 2324
spec 645 5 15213
mp 15212 15214 2324
mp 201 2324 15215
intro 15216
dne 15217
intro 15218
gen 15219
gen 15220
mp 1065 15211 15221
intro 15222
+ 1048 0
= 15224 0
spec 1051 0 2324
= 15224 1
+ 0 0
add0 0
law 15229
= 15224 13555
mul0 0
law 15232
refl 15224
law 15234
subst 15231 1048 0 15233 15235
subst 15227 15228 0 15230 15236
mp 15225 15226 15237
intro 15238
mp 1053 2324 15239
= 5482 1054
spec 1056 0 2324
= 5482 1
= 1 1054
refl 1054
law 15245
subst 15244 1054 51 4007 15246
subst 15243 51 1054 15247 5486
mp 15241 15242 15248
intro 15249
mp 1058 15240 15250
intro 15251
mp 1061 15223 15252
intro 15253
= 6874 17
spec 7310 59 2324
* 282 69
= 15257 1
* 4736 5
= 15259 1
= 15259 64
refl 6873
law 15262
subst 15261 1394 127 2324 15263
subst 15260 341 17 2324 15264
= 1 15259
* 282 70
= 9793 15267
* 3481 1
* 599 59
= 15269 15270
all 15271
spec 86 142 2324
spec 15272 5 15273
spec 15268 1 15274
subst 15266 6873 6874 15275 15263
subst 15258 6873 17 15265 15276
mp 15255 15256 15277
intro 15278
mp 12703 2324 15279
intro 15280
gen 15281
mp 344 2324 15282
intro 15283
dne 15284
mp 9392 2324 15285
intro 15286
gen 15287
mp 344 2324 15288
intro 15289
dne 15290
intro 15291
intro 15292
gen 15293
gen 15294
gen 15295
mp 1047 15254 15296
intro 15297
spec 1019 1 2324
mp 998 15299 2324
mp 1007 15300 2324
imp 510 89
imp 998 15302
imp 15303 89
imp 15304 89
imp 503 15305
imp 15306 89
imp 15307 89
all 15308
imp 15309 89
spec 15308 1 2324
spec 1024 5 13975
mp 371 15312 2324
spec 7543 5 7544
spec 4935 5 4940
mp 4933 15315 4942
mp 1127 15316 2324
mp 328 15314 15317
mp 2597 15318 5601
intro 15319
mp 1022 15313 15320
mp 206 15321 11312
intro 15322
mp 2604 11311 15323
mp 332 13364 15324
mp 4789 15325 13368
mp 998 2324 15326
spec 225 1 2324
spec 224 5 15328
spec 930 1 2324
spec 929 5 15330
mp 371 15331 2324
mp 1022 15332 15320
mp 219 15329 15333
mp 1008 15334 2324
mp 466 15327 15335
intro 15336
mp 1029 13045 15337
intro 15338
mp 1032 15311 15339
intro 15340
intro 15341
mp 1008 2324 2324
intro 15343
intro 15344
mp 1010 2324 15345
intro 15346
dne 15347
mp 1008 15342 15348
intro 15349
mp 999 2324 2324
intro 15351
intro 15352
mp 1010 2324 15353
intro 15354
dne 15355
mp 999 15350 15356
intro 15357
mp 1011 2324 2324
intro 15359
intro 15360
mp 1013 2324 15361
intro 15362
dne 15363
mp 1011 15358 15364
intro 15365
mp 1013 2324 13047
intro 15367
dne 15368
mp 371 15366 15369
intro 15370
mp 1014 15371 2324
mp 15310 2324 15372
intro 15373
gen 15374
mp 1016 15301 15375
intro 15376
dne 15377
intro 15378
intro 15379
gen 15380
mp 1038 15298 15381
intro 15382
spec 936 1 2324
subst 371 5 0 2324 2324
mp 935 15384 15385
mp 206 2324 15386
intro 15387
intro 15388
intro 15389
gen 15390
gen 15391
mp 1026 15383 15392
intro 15393
imp 1203 89
imp 15395 89
imp 999 15396
imp 15397 89
imp 15398 89
imp 503 15399
imp 15400 89
imp 15401 89
all 15402
imp 15403 89
spec 15402 1 2324
mp 1008 15351 2324
intro 15406
mp 1011 13045 15407
intro 15408
mp 1014 15405 15409
intro 15410
mp 15404 2324 15411
intro 15412
dne 15413
intro 15414
intro 15415
gen 15416
mp 1003 13426 15417
intro 15418
mp 1006 2324 15419
intro 15420
dne 15421
intro 15422
intro 15423
gen 15424
mp 1020 15394 15425
intro 15426
= 649 8955
imp 15428 89
all 15429
imp 15430 89
+ 8960 142
= 127 15432
imp 15433 89
all 15434
imp 15435 89
imp 15436 89
imp 15431 15437
imp 15438 89
= 7 8955
imp 15440 89
all 15441
imp 15442 89
+ 8960 5
= 127 15444
imp 15445 89
all 15446
imp 15447 89
imp 15448 89
imp 15443 15449
imp 15450 89
imp 15451 1916
imp 15439 15452
= 184 14482
imp 15454 89
all 15455
imp 15456 89
* 1 14482
+ 15458 17
= 142 15459
imp 15460 89
all 15461
imp 15462 89
imp 15463 89
imp 15457 15464
imp 15465 89
= 7 14482
imp 15467 89
all 15468
imp 15469 89
+ 15458 5
= 142 15471
imp 15472 89
all 15473
imp 15474 89
imp 15475 89
imp 15470 15476
imp 15477 89
imp 15478 119
imp 15466 15479
all 15480
= 599 549
imp 15482 89
all 15483
imp 15484 89
imp 15485 89
imp 547 15486
imp 15487 89
= 599 704
imp 15489 89
all 15490
imp 15491 89
imp 15492 89
imp 703 15493
imp 15494 89
imp 15495 119
imp 15488 15496
all 15497
all 15498
all 15499
spec 717 5 2324
spec 15500 1 15501
spec 715 0 15502
spec 15481 17 15503
spec 15453 51 15504
mp 979 15505 2324
mp 262 15506 2324
intro 15507
mp 979 2324 2324
intro 15509
intro 15510
mp 981 2324 15511
intro 15512
dne 15513
mp 979 15508 15514
intro 15515
mp 967 2324 2324
intro 15517
intro 15518
mp 981 2324 15519
intro 15520
dne 15521
mp 967 15516 15522
intro 15523
mp 982 2324 2324
intro 15525
intro 15526
mp 984 2324 15527
intro 15528
dne 15529
mp 982 15524 15530
intro 15531
mp 984 2324 9310
intro 15533
dne 15534
mp 262 15532 15535
intro 15536
mp 985 15537 2324
mp 2391 2324 15538
intro 15539
gen 15540
mp 987 2324 15541
intro 15542
dne 15543
mp 1117 2324 15544
intro 15545
gen 15546
mp 990 2324 15547
intro 15548
dne 15549
intro 15550
gen 15551
gen 15552
mp 994 15427 15553
intro 15554
spec 940 1 2324
spec 939 51 15556
mp 945 15557 2324
mp 97 15558 9616
intro 15559
gen 15560
mp 948 15555 15561
intro 15562
imp 367 1506
imp 136 15564
spec 229 5 2324
spec 15565 1 15566
imp 207 136
imp 1042 15568
spec 930 5 2324
spec 15569 1 15570
mp 927 15571 2324
mp 207 15572 2324
mp 123 15567 15573
mp 1022 15332 2324
mp 219 15574 15575
mp 119 2324 15576
intro 15577
subst 119 0 5 5601 2324
intro 15579
= 48 17
imp 15581 89
all 15582
imp 15583 89
spec 936 5 2324
subst 503 1 0 2324 2324
mp 15584 15585 15586
mp 1021 15580 15587
subst 1000 1 5 15588 3265
mp 119 2324 15589
intro 15590
mp 207 15578 15591
intro 15592
dne 15593
mp 119 2324 15594
intro 15595
subst 1506 0 1 11376 2324
intro 15597
mp 206 15598 15386
mp 119 2324 15599
intro 15600
mp 1022 15596 15601
intro 15602
dne 15603
intro 15604
intro 15605
gen 15606
gen 15607
mp 941 15563 15608
intro 15609
spec 49 1 2324
= 1 10799
refl 48
law 15613
subst 15612 48 5 2324 15614
subst 1506 48 0 15611 15615
mp 1021 2324 15616
intro 15617
gen 15618
mp 934 2324 15619
intro 15620
dne 15621
intro 15622
gen 15623
mp 937 15610 15624
intro 15625
= 10551 17
imp 15627 89
all 15628
imp 15629 89
= 128 163
imp 15631 89
all 15632
imp 15633 89
= 143 161
imp 15635 89
all 15636
imp 15637 89
= 162 5
imp 15639 89
all 15640
imp 15641 89
imp 15642 722
imp 15638 15643
spec 4655 70 4656
spec 15644 5 15645
= 143 1394
imp 15647 89
all 15648
imp 15649 89
imp 332 15650
spec 362 17 2324
spec 15651 1 15652
mp 332 15653 11315
mp 15634 15646 15654
imp 11775 15642
spec 125 70 2324
spec 15656 5 15657
mp 924 15658 2324
mp 15630 15655 15659
intro 15660
= 163 341
subst 15662 1 0 2324 9588
subst 11775 3281 0 3285 15663
subst 1506 70 0 15664 11788
mp 1021 2324 15665
intro 15666
mp 207 15661 15667
mp 132 2324 15668
intro 15669
gen 15670
mp 926 2324 15671
intro 15672
dne 15673
intro 15674
intro 15675
gen 15676
gen 15677
mp 931 15626 15678
intro 15679
imp 1737 89
all 15681
imp 15682 89
imp 921 15683
all 15684
imp 991 89
all 15686
imp 15687 89
ind 921
spec 15686 51 2324
mp 317 15690 5816
intro 15691
mp 15688 15689 15692
imp 1865 89
all 15694
imp 15695 89
spec 15694 7867 2324
+ 2786 1
= 15698 1840
imp 15699 89
all 15700
imp 15701 89
+ 1845 2785
= 17 15703
imp 15704 89
all 15705
imp 15706 89
imp 15707 89
imp 15702 15708
imp 15709 89
imp 15710 89
imp 1837 15711
imp 15712 89
imp 15713 89
imp 262 15714
imp 15715 89
imp 15716 89
all 15717
imp 15718 89
imp 15719 89
all 15720
imp 15721 89
imp 1787 15722
= 8595 889
imp 15724 89
all 15725
imp 15726 89
+ 894 8593
= 17 15728
imp 15729 89
all 15730
imp 15731 89
imp 15732 89
imp 15727 15733
imp 15734 89
imp 15735 89
imp 3306 15736
imp 15737 89
imp 15738 89
imp 262 15739
imp 15740 89
imp 15741 89
all 15742
imp 15743 89
imp 15744 89
all 15745
imp 15746 89
imp 1961 15747
all 15748
spec 917 17 2324
spec 15749 5 15750
spec 15723 1 15751
mp 875 15752 2324
mp 914 15697 15753
intro 15754
mp 15696 2324 15755
intro 15756
gen 15757
mp 920 2324 15758
intro 15759
dne 15760
intro 15761
gen 15762
mp 15685 15693 15763
gen 15764
mp 923 15680 15765
intro 15766
s 9751
+ 15768 1
= 15769 7335
imp 15770 89
all 15771
imp 15772 89
+ 7340 9751
= 17 15774
imp 15775 89
all 15776
imp 15777 89
imp 15778 89
imp 15773 15779
imp 15780 89
imp 15781 89
imp 7332 15782
imp 15783 89
imp 15784 89
imp 262 15785
imp 15786 89
imp 15787 89
all 15788
imp 15789 89
imp 15790 89
all 15791
imp 15792 89
= 7 468
imp 15794 89
all 15795
imp 15796 89
* 1 468
+ 15798 5
= 599 15799
imp 15800 89
all 15801
imp 15802 89
imp 15803 89
imp 15797 15804
imp 15805 89
imp 15806 281
imp 7329 15807
all 15808
all 15809
imp 15810 89
imp 15781 15811
imp 15812 89
imp 15813 89
all 15814
imp 15815 89
imp 15816 89
all 15817
imp 615 281
imp 7364 15819
all 15820
all 15821
imp 15822 89
imp 7383 15823
imp 15824 89
imp 15825 89
all 15826
imp 15827 89
imp 15828 89
all 15829
imp 15830 89
= 810 779
imp 15832 89
all 15833
imp 15834 89
imp 15835 89
imp 776 15836
imp 15837 89
imp 15838 281
imp 770 15839
all 15840
all 15841
imp 15842 89
imp 766 15843
imp 15844 89
imp 15845 89
all 15846
imp 15847 89
imp 15848 89
all 15849
imp 15850 89
all 15851
all 15852
spec 802 5 2324
spec 15853 1 15854
spec 800 386 15855
spec 15831 1626 15856
* 599 777
s 15858
+ 15859 1
= 15860 7370
imp 15861 89
all 15862
imp 15863 89
+ 7375 15858
= 17 15865
imp 15866 89
all 15867
imp 15868 89
imp 15869 89
imp 15864 15870
imp 15871 89
imp 15872 89
imp 7367 15873
imp 15874 89
imp 15875 89
imp 262 15876
imp 15877 89
imp 15878 89
all 15879
imp 15880 89
imp 15881 89
all 15882
imp 15883 89
= 184 7482
imp 15885 89
all 15886
imp 15887 89
imp 15888 2557
all 15889
all 15890
* 606 810
s 15892
+ 15893 1
s 3369
* 15895 5
s 15896
= 15894 15897
imp 15898 89
all 15899
imp 15900 89
* 1 15897
+ 15902 15892
= 17 15903
imp 15904 89
all 15905
imp 15906 89
imp 15907 89
imp 15901 15908
imp 15909 89
imp 15910 89
imp 15891 15911
imp 15912 89
imp 15913 89
imp 262 15914
imp 15915 89
imp 15916 89
all 15917
imp 15918 89
imp 15919 89
all 15920
imp 15921 89
= 127 255
imp 15923 89
all 15924
imp 15925 89
imp 15926 89
imp 253 15927
imp 15928 89
= 282 1893
imp 15930 89
all 15931
imp 15932 89
imp 15933 89
imp 1892 15934
imp 15935 89
imp 8892 15936
imp 7364 15937
all 15938
all 15939
= 127 15865
imp 15941 89
all 15942
imp 15943 89
imp 15944 89
imp 15864 15945
imp 15946 89
imp 15947 89
imp 15940 15948
imp 15949 89
imp 15950 89
imp 15929 15951
imp 15952 89
imp 15953 89
all 15954
imp 15955 89
spec 15920 5 2324
spec 15954 1 2324
= 247 14482
imp 15959 89
all 15960
imp 15961 89
+ 15458 51
= 142 15963
imp 15964 89
all 15965
imp 15966 89
imp 15967 89
imp 15962 15968
imp 15969 89
= 319 876
imp 15971 89
all 15972
imp 15973 89
= 319 1830
imp 15975 89
all 15976
imp 15977 89
s 4881
= 7 15979
imp 15980 89
all 15981
imp 15982 89
* 1 15979
+ 15984 5
= 282 15985
imp 15986 89
all 15987
imp 15988 89
imp 15989 89
imp 15983 15990
imp 15991 89
imp 15992 15451
imp 15978 15993
spec 15809 0 2324
spec 15994 51 15995
spec 323 282 2324
mp 15974 15996 15997
mp 15970 15998 2324
mp 262 2324 15999
= 5 606
imp 16001 89
* 286 282
s 16003
= 1934 16004
imp 16005 89
all 16006
imp 16007 89
* 1 16004
+ 16009 1932
= 599 16010
imp 16011 89
all 16012
imp 16013 89
imp 16014 89
imp 16008 16015
imp 16016 89
= 14893 3369
imp 16018 89
all 16019
imp 16020 89
= 1099 4321
imp 16022 89
all 16023
imp 16024 89
* 1098 599
s 16026
= 7 16027
imp 16028 89
all 16029
imp 16030 89
* 1 16027
+ 16032 5
= 606 16033
imp 16034 89
all 16035
imp 16036 89
imp 16037 89
imp 16031 16038
imp 16039 89
* 1098 142
s 16041
= 7 16042
imp 16043 89
all 16044
imp 16045 89
* 1 16042
+ 16047 5
= 282 16048
imp 16049 89
all 16050
imp 16051 89
imp 16052 89
imp 16046 16053
imp 16054 89
imp 16040 16055
imp 16025 16056
imp 786 15806
imp 15888 16058
all 16059
spec 16060 6 2324
spec 16057 12241 16061
= 1099 6
imp 16063 89
all 16064
imp 16065 89
imp 9065 16066
spec 190 6 2324
spec 16067 606 16068
mp 2012 16069 2324
mp 16021 16062 16070
* 386 599
s 16072
= 7 16073
imp 16074 89
all 16075
imp 16076 89
* 1 16073
+ 16078 5
= 606 16079
imp 16080 89
all 16081
imp 16082 89
imp 16083 89
imp 16077 16084
imp 16085 89
= 1888 16027
imp 16087 89
all 16088
imp 16089 89
+ 16032 1886
= 606 16091
imp 16092 89
all 16093
imp 16094 89
imp 16095 89
imp 16090 16096
imp 16097 89
imp 16086 16098
imp 10920 16099
* 286 606
s 16101
= 2544 16102
imp 16103 89
all 16104
imp 16105 89
* 1 16102
+ 16107 2542
= 777 16108
imp 16109 89
all 16110
imp 16111 89
imp 16112 89
imp 16106 16113
imp 16114 89
imp 786 16115
imp 3555 16116
all 16117
spec 16118 5 2324
spec 16100 1 16119
mp 2012 16120 2324
all 16060
= 184 7669
imp 16123 89
all 16124
imp 16125 89
imp 16126 820
all 16127
all 16128
= 752 4321
imp 16130 89
all 16131
imp 16132 89
imp 711 16086
imp 16133 16134
imp 16129 16135
* 183 810
s 16137
= 7 16138
imp 16139 89
all 16140
imp 16141 89
* 1 16138
+ 16143 5
= 1885 16144
imp 16145 89
all 16146
imp 16147 89
imp 16148 89
imp 16142 16149
imp 16150 89
imp 16151 786
imp 7606 16152
all 16153
all 16154
imp 15806 786
imp 15888 16156
imp 16155 16157
all 16158
* 183 1885
s 16160
= 7 16161
imp 16162 89
all 16163
imp 16164 89
* 1 16161
+ 16166 5
= 2541 16167
imp 16168 89
all 16169
imp 16170 89
imp 16171 89
imp 16165 16172
imp 16173 89
imp 16174 819
imp 598 16175
all 16176
all 16177
imp 615 819
imp 827 16179
imp 16178 16180
all 16181
all 16182
* 183 2541
s 16184
= 7 16185
imp 16186 89
all 16187
imp 16188 89
* 1 16185
+ 16190 5
= 3627 16191
imp 16192 89
all 16193
imp 16194 89
imp 16195 89
imp 16189 16196
imp 16197 89
= 1885 608
imp 16199 89
all 16200
imp 16201 89
imp 16202 89
imp 605 16203
imp 16204 89
imp 16198 16205
imp 598 16206
all 16207
all 16208
= 777 730
imp 16210 89
all 16211
imp 16212 89
imp 16213 89
imp 728 16214
imp 16215 89
imp 16216 16151
imp 827 16217
imp 16209 16218
all 16219
all 16220
all 16221
* 183 3627
s 16223
= 7 16224
imp 16225 89
all 16226
imp 16227 89
* 1 16224
+ 16229 5
= 3770 16230
imp 16231 89
all 16232
imp 16233 89
imp 16234 89
imp 16228 16235
imp 16236 89
imp 16237 615
imp 598 16238
all 16239
all 16240
imp 834 16174
imp 827 16242
imp 16241 16243
all 16244
all 16245
all 16246
all 16247
= 3843 812
imp 16249 89
all 16250
imp 16251 89
imp 16252 89
imp 809 16253
imp 16254 89
imp 16255 615
imp 598 16256
all 16257
all 16258
= 3627 608
imp 16260 89
all 16261
imp 16262 89
imp 16263 89
imp 605 16264
imp 16265 89
imp 834 16266
imp 827 16267
imp 16259 16268
all 16269
all 16270
all 16271
all 16272
all 16273
spec 843 282 2324
spec 16274 142 16275
spec 16248 127 16276
spec 16222 17 16277
spec 16183 1830 16278
spec 16159 5 16279
spec 16136 1 16280
mp 16122 16281 2324
mp 7329 16282 2324
mp 281 16283 2324
mp 15806 16121 16284
mp 16017 16071 16285
intro 16286
= 25 777
imp 16288 89
all 16289
imp 16290 89
imp 1507 9065
imp 136 16292
spec 225 5 2324
spec 16293 606 16294
spec 13505 606 13506
mp 7329 16296 2324
mp 16291 16295 16297
mp 16002 16298 2324
mp 2012 16287 16299
mp 1946 2324 16300
intro 16301
* 17 1885
s 16303
+ 16304 1
* 14959 142
s 16306
= 16305 16307
imp 16308 89
all 16309
imp 16310 89
* 1 16307
+ 16312 16303
= 282 16313
imp 16314 89
all 16315
imp 16316 89
imp 16317 89
imp 16311 16318
imp 16319 89
subst 1203 5 606 2324 3407
s 4321
* 16322 142
s 16323
= 1888 16324
imp 16325 89
all 16326
imp 16327 89
* 1 16324
+ 16329 1886
= 282 16330
imp 16331 89
all 16332
imp 16333 89
imp 16334 89
imp 16328 16335
imp 16336 89
* 3369 127
s 16338
= 7 16339
imp 16340 89
all 16341
imp 16342 89
* 1 16339
+ 16344 5
= 142 16345
imp 16346 89
all 16347
imp 16348 89
imp 16349 89
imp 16343 16350
imp 16351 89
= 2348 16339
imp 16353 89
all 16354
imp 16355 89
+ 16344 606
= 142 16357
imp 16358 89
all 16359
imp 16360 89
imp 16361 89
imp 16356 16362
imp 16363 89
* 4321 142
s 16365
= 4210 16366
imp 16367 89
all 16368
imp 16369 89
* 1 16366
+ 16371 777
= 282 16372
imp 16373 89
all 16374
imp 16375 89
imp 16376 89
imp 16370 16377
imp 16378 89
= 7 16366
imp 16380 89
all 16381
imp 16382 89
+ 16371 5
= 282 16384
imp 16385 89
all 16386
imp 16387 89
imp 16388 89
imp 16383 16389
imp 16390 89
imp 16391 7957
imp 16379 16392
* 7482 282
s 16394
= 184 16395
imp 16396 89
all 16397
imp 16398 89
* 1 16395
+ 16400 17
= 599 16401
imp 16402 89
all 16403
imp 16404 89
imp 16405 89
imp 16399 16406
imp 16407 89
= 7 16395
imp 16409 89
all 16410
imp 16411 89
+ 16400 5
= 599 16413
imp 16414 89
all 16415
imp 16416 89
imp 16417 89
imp 16412 16418
imp 16419 89
imp 16420 119
imp 16408 16421
all 16422
= 184 16073
imp 16424 89
all 16425
imp 16426 89
+ 16078 17
= 606 16428
imp 16429 89
all 16430
imp 16431 89
imp 16432 89
imp 16427 16433
imp 16434 89
imp 16086 119
imp 16435 16436
all 16437
all 16438
= 777 549
imp 16440 89
all 16441
imp 16442 89
imp 16443 89
imp 547 16444
imp 16445 89
= 777 704
imp 16447 89
all 16448
imp 16449 89
imp 16450 89
imp 703 16451
imp 16452 89
imp 16453 119
imp 16446 16454
all 16455
all 16456
all 16457
spec 717 127 2324
spec 16458 17 16459
spec 16439 606 16460
spec 16423 599 16461
spec 16393 1 16462
* 3369 282
s 16464
= 2348 16465
imp 16466 89
all 16467
imp 16468 89
* 1 16465
+ 16470 606
= 599 16471
imp 16472 89
all 16473
imp 16474 89
imp 16475 89
imp 16469 16476
imp 16477 89
= 4210 3369
imp 16479 89
all 16480
imp 16481 89
= 4322 4321
imp 16483 89
all 16484
imp 16485 89
* 4321 599
s 16487
= 7 16488
imp 16489 89
all 16490
imp 16491 89
* 1 16488
+ 16493 5
= 606 16494
imp 16495 89
all 16496
imp 16497 89
imp 16498 89
imp 16492 16499
imp 16500 89
imp 16501 16391
imp 16486 16502
spec 16060 606 2324
spec 16503 599 16504
spec 107 1830 2324
mp 16482 16505 16506
mp 16478 16507 2324
mp 16364 16463 16508
= 184 512
imp 16510 89
all 16511
imp 16512 89
* 1 512
+ 16514 17
= 282 16515
imp 16516 89
all 16517
imp 16518 89
imp 16519 89
imp 16513 16520
imp 16521 89
subst 16522 5 606 2324 2324
mp 16352 16509 16523
subst 16337 599 1 16524 2324
subst 16320 606 5 16321 16525
mp 1946 2324 16526
intro 16527
mp 16002 16302 16528
intro 16529
dne 16530
intro 16531
intro 16532
gen 16533
gen 16534
mp 7332 2324 16535
mp 15781 16536 2324
intro 16537
mp 15784 16000 16538
intro 16539
mp 15787 15958 16540
intro 16541
mp 15956 15957 16542
intro 16543
intro 16544
mp 15810 2324 2324
intro 16546
intro 16547
mp 15812 2324 16548
intro 16549
dne 16550
mp 15810 16545 16551
intro 16552
mp 15781 2324 2324
intro 16554
intro 16555
mp 15812 2324 16556
intro 16557
dne 16558
mp 15781 16553 16559
intro 16560
mp 15813 16561 2324
mp 15922 2324 16562
intro 16563
gen 16564
mp 15815 2324 16565
intro 16566
dne 16567
mp 15884 2324 16568
intro 16569
gen 16570
mp 15818 15857 16571
intro 16572
dne 16573
intro 16574
mp 766 2324 2324
intro 16576
intro 16577
mp 865 2324 16578
intro 16579
dne 16580
mp 766 16575 16581
intro 16582
mp 863 2324 2324
intro 16584
intro 16585
mp 865 2324 16586
intro 16587
dne 16588
mp 863 16583 16589
intro 16590
mp 866 2324 2324
intro 16592
intro 16593
mp 868 2324 16594
intro 16595
dne 16596
mp 866 16591 16597
intro 16598
mp 868 2324 9310
intro 16600
dne 16601
mp 262 16599 16602
intro 16603
mp 869 16604 2324
mp 15793 2324 16605
intro 16606
gen 16607
mp 871 2324 16608
intro 16609
dne 16610
mp 8554 2324 16611
intro 16612
gen 16613
mp 874 2324 16614
intro 16615
dne 16616
intro 16617
gen 16618
gen 16619
gen 16620
mp 918 15767 16621
intro 16622
* 386 606
s 16624
= 7 16625
imp 16626 89
all 16627
imp 16628 89
* 1 16625
+ 16630 5
= 777 16631
imp 16632 89
all 16633
imp 16634 89
imp 16635 89
imp 16629 16636
imp 16637 89
imp 16638 89
all 16639
imp 819 89
all 16641
imp 16642 89
= 1885 274
imp 16644 89
all 16645
imp 16646 89
imp 16647 89
imp 272 16648
imp 16649 89
imp 16650 89
all 16651
imp 16652 89
all 16653
spec 423 599 2324
spec 16654 282 16655
spec 16643 5 16656
= 184 16625
imp 16658 89
all 16659
imp 16660 89
+ 16630 17
= 777 16662
imp 16663 89
all 16664
imp 16665 89
imp 16666 89
imp 16661 16667
imp 16668 89
* 648 777
s 16670
= 7 16671
imp 16672 89
all 16673
imp 16674 89
* 1 16671
+ 16676 5
= 810 16677
imp 16678 89
all 16679
imp 16680 89
imp 16681 89
imp 16675 16682
imp 16683 89
* 648 599
s 16685
= 184 16686
imp 16687 89
all 16688
imp 16689 89
* 1 16686
+ 16691 17
= 606 16692
imp 16693 89
all 16694
imp 16695 89
imp 16696 89
imp 16690 16697
imp 16698 89
= 7 16686
imp 16700 89
all 16701
imp 16702 89
+ 16691 5
= 606 16704
imp 16705 89
all 16706
imp 16707 89
imp 16708 89
imp 16703 16709
imp 16710 89
imp 16711 119
imp 16699 16712
* 650 606
s 16714
= 184 16715
imp 16716 89
all 16717
imp 16718 89
* 1 16715
+ 16720 17
= 777 16721
imp 16722 89
all 16723
imp 16724 89
imp 16725 89
imp 16719 16726
imp 16727 89
= 7 16715
imp 16729 89
all 16730
imp 16731 89
+ 16720 5
= 777 16733
imp 16734 89
all 16735
imp 16736 89
imp 16737 89
imp 16732 16738
imp 16739 89
imp 16740 119
imp 16728 16741
all 16742
* 386 777
s 16744
= 184 16745
imp 16746 89
all 16747
imp 16748 89
* 1 16745
+ 16750 17
= 810 16751
imp 16752 89
all 16753
imp 16754 89
imp 16755 89
imp 16749 16756
imp 16757 89
= 7 16745
imp 16759 89
all 16760
imp 16761 89
+ 16750 5
= 810 16763
imp 16764 89
all 16765
imp 16766 89
imp 16767 89
imp 16762 16768
imp 16769 89
imp 16770 119
imp 16758 16771
all 16772
all 16773
= 1885 549
imp 16775 89
all 16776
imp 16777 89
imp 16778 89
imp 547 16779
imp 16780 89
= 1885 704
imp 16782 89
all 16783
imp 16784 89
imp 16785 89
imp 703 16786
imp 16787 89
imp 16788 119
imp 16781 16789
all 16790
all 16791
all 16792
spec 717 282 2324
spec 16793 142 16794
spec 16774 17 16795
spec 16743 1 16796
spec 16713 5 16797
= 649 282
imp 16799 89
all 16800
imp 16801 89
imp 16684 16711
imp 16802 16803
imp 770 16152
all 16805
spec 16806 17 2324
spec 16804 1 16807
mp 14299 16808 2324
mp 16638 16809 2324
mp 9011 16798 16810
mp 9198 16811 2324
subst 16684 1 5 16812 2324
mp 16669 2324 16813
intro 16814
gen 16815
mp 16640 16657 16816
intro 16817
dne 16818
intro 16819
intro 16820
intro 16821
gen 16822
gen 16823
gen 16824
gen 16825
gen 16826
gen 16827
gen 16828
mp 844 16623 16829
intro 16830
imp 451 371
imp 332 16832
all 16833
+ 282 17
+ 16835 1
= 16836 5
imp 16837 89
all 16838
imp 16839 89
imp 16840 89
imp 16834 16841
imp 16842 89
imp 16843 89
imp 332 16844
imp 16845 89
imp 16846 89
all 16847
+ 599 127
+ 16849 1
= 16850 5
imp 16851 89
all 16852
imp 16853 89
imp 16854 89
imp 374 16855
imp 16856 89
imp 16857 89
imp 332 16858
imp 16859 89
imp 16860 89
all 16861
imp 16862 89
spec 384 128 2324
spec 16863 5 16864
imp 819 281
imp 1741 16866
all 16867
all 16868
imp 16869 89
imp 1811 16870
imp 16871 89
imp 16872 89
all 16873
imp 16874 89
imp 16875 89
all 16876
imp 16877 89
imp 786 737
imp 770 16879
all 16880
all 16881
imp 16882 89
all 16883
imp 2347 371
imp 332 16885
all 16886
imp 819 737
imp 1741 16888
all 16889
all 16890
imp 16891 89
all 16892
imp 16893 89
imp 5288 16894
imp 16887 16895
imp 332 16896
= 5356 5
imp 16898 89
all 16899
imp 16900 89
imp 16151 737
imp 598 16902
all 16903
all 16904
imp 16905 89
all 16906
imp 16907 89
imp 16901 16908
imp 374 16909
imp 332 16910
all 16911
= 2541 608
imp 16913 89
all 16914
imp 16915 89
imp 16916 89
imp 605 16917
imp 16918 89
imp 16919 737
imp 598 16920
all 16921
all 16922
imp 16923 89
all 16924
imp 16925 89
imp 9061 16926
imp 374 16927
imp 332 16928
all 16929
all 16930
spec 750 142 2324
spec 16931 127 16932
spec 16912 17 16933
spec 16897 1 16934
mp 332 16935 2324
mp 16834 16936 2324
= 3451 16835
imp 16938 89
all 16939
imp 16940 89
= 4745 16849
imp 16942 89
all 16943
imp 16944 89
imp 16854 5288
imp 16945 16946
= 5356 17
imp 16948 89
all 16949
imp 16950 89
imp 123 16901
imp 16951 16952
all 16953
spec 140 142 2324
spec 16954 6982 16955
spec 16947 1 16956
= 6982 6982
spec 16939 5 2324
refl 6982
law 16960
mp 16958 16959 16961
intro 16962
mp 16941 16957 16963
mp 16840 16964 2324
mp 4652 16937 16965
imp 16151 281
imp 2012 16967
all 16968
all 16969
imp 16970 89
imp 2911 16971
imp 16972 89
imp 16973 89
all 16974
imp 16975 89
imp 16976 89
all 16977
imp 16978 89
s 14543
= 649 16980
imp 16981 89
all 16982
imp 16983 89
* 1 16980
+ 16985 142
= 5 16986
imp 16987 89
all 16988
imp 16989 89
imp 16990 89
imp 16984 16991
imp 16992 89
= 142 15799
imp 16994 89
all 16995
imp 16996 89
imp 16997 89
imp 15797 16998
imp 16999 89
= 127 15799
imp 17001 89
all 17002
imp 17003 89
imp 17004 89
imp 15797 17005
imp 17006 89
imp 17000 17007
imp 1741 17008
all 17009
all 17010
imp 17011 89
imp 16993 17012
imp 17013 89
imp 17014 89
all 17015
imp 2347 503
imp 332 17017
all 17018
imp 4269 584
imp 332 17020
all 17021
* 876 142
s 17023
= 184 17024
imp 17025 89
all 17026
imp 17027 89
* 1 17024
+ 17029 17
= 5 17030
imp 17031 89
all 17032
imp 17033 89
imp 17034 89
imp 17028 17035
imp 17036 89
= 282 608
imp 17038 89
all 17039
imp 17040 89
imp 17041 89
imp 605 17042
imp 17043 89
imp 17044 622
imp 2012 17045
all 17046
all 17047
imp 17048 89
imp 17037 17049
imp 17050 89
imp 17051 89
all 17052
imp 17053 89
imp 367 17054
imp 17022 17055
imp 580 17056
imp 367 455
imp 332 17058
all 17059
= 5 9191
imp 17061 89
all 17062
imp 17063 89
imp 17064 89
imp 9190 17065
imp 17066 89
= 599 779
imp 17068 89
all 17069
imp 17070 89
imp 17071 89
imp 776 17072
imp 17073 89
= 127 779
imp 17075 89
all 17076
imp 17077 89
imp 17078 89
imp 776 17079
imp 17080 89
imp 17074 17081
imp 598 17082
all 17083
all 17084
imp 17085 89
imp 17067 17086
imp 17087 89
imp 17088 89
all 17089
imp 17090 89
imp 451 17091
imp 17060 17092
imp 447 17093
all 17094
spec 638 1 2324
spec 637 5 17096
spec 17095 127 17097
spec 17057 17 17098
mp 328 17099 2324
mp 17019 17100 2324
= 16850 17
imp 17102 89
all 17103
imp 17104 89
= 128 16849
imp 17106 89
all 17107
imp 17108 89
+ 606 142
= 143 17110
imp 17111 89
all 17112
imp 17113 89
+ 17110 1
= 17115 5
imp 17116 89
all 17117
imp 17118 89
imp 17119 722
imp 17114 17120
spec 4655 16835 4656
spec 17121 5 17122
+ 17 282
= 17124 16835
spec 17107 282 2324
spec 3495 282 3496
mp 17125 17126 17127
intro 17128
mp 17109 17123 17129
mp 17105 17130 2324
mp 132 17101 17131
imp 16174 281
imp 2927 17133
all 17134
all 17135
imp 17136 89
imp 3539 17137
imp 17138 89
imp 17139 89
all 17140
imp 17141 89
imp 17142 89
all 17143
imp 17144 89
spec 17143 1 2324
imp 819 17007
imp 1741 17147
all 17148
all 17149
imp 17150 89
imp 16993 17151
imp 17152 89
spec 16974 17 2324
mp 16993 2324 2324
= 282 16079
imp 17156 89
all 17157
imp 17158 89
imp 17159 89
imp 16077 17160
imp 17161 89
= 142 16079
imp 17163 89
all 17164
imp 17165 89
imp 17166 89
imp 16077 17167
imp 17168 89
imp 17162 17169
imp 9056 17170
= 282 779
imp 17172 89
all 17173
imp 17174 89
imp 17175 89
imp 776 17176
imp 17177 89
imp 17074 17178
imp 2927 17179
all 17180
spec 17181 5 2324
spec 17171 1 17182
mp 1741 17183 2324
* 386 810
s 17185
= 7 17186
imp 17187 89
all 17188
imp 17189 89
* 1 17186
+ 17191 5
= 1885 17192
imp 17193 89
all 17194
imp 17195 89
imp 17196 89
imp 17190 17197
imp 17198 89
imp 17199 17162
imp 9056 17200
imp 16174 17074
imp 2927 17202
all 17203
spec 17204 5 2324
spec 17201 1 17205
mp 1741 17206 2324
mp 819 17207 2324
mp 17000 17184 17208
intro 17209
intro 17210
gen 17211
gen 17212
mp 17150 17155 17213
intro 17214
mp 17153 17154 17215
intro 17216
mp 16976 17146 17217
intro 17218
intro 17219
mp 17011 2324 2324
intro 17221
intro 17222
mp 17013 2324 17223
intro 17224
dne 17225
mp 17011 17220 17226
intro 17227
intro 17155
intro 17229
mp 17013 2324 17230
intro 17231
dne 17232
mp 16993 17228 17233
intro 17234
mp 17014 17235 2324
mp 17145 2324 17236
intro 17237
gen 17238
mp 17016 17132 17239
intro 17240
dne 17241
mp 16979 2324 17242
intro 17243
gen 17244
mp 16884 16966 17245
intro 17246
dne 17247
intro 17248
mp 16840 2324 2324
intro 17250
intro 17251
mp 16842 2324 17252
intro 17253
dne 17254
mp 16840 17249 17255
intro 17256
mp 16834 2324 2324
intro 17258
intro 17259
mp 16842 2324 17260
intro 17261
dne 17262
mp 16834 17257 17263
intro 17264
mp 16843 2324 2324
intro 17266
intro 17267
mp 16845 2324 17268
intro 17269
dne 17270
mp 16843 17265 17271
intro 17272
mp 16845 2324 3050
intro 17274
dne 17275
mp 332 17273 17276
intro 17277
mp 16846 17278 2324
mp 16878 2324 17279
intro 17280
gen 17281
mp 16848 16865 17282
intro 17283
dne 17284
gen 17285
gen 17286
gen 17287
gen 17288
mp 803 16831 17289
intro 17290
imp 786 17007
imp 1549 17292
all 17293
all 17294
imp 17295 89
all 17296
imp 17297 89
imp 367 17298
all 17299
spec 17299 5 2324
mp 4900 17301 4946
intro 17302
= 184 648
imp 17304 89
all 17305
imp 17306 89
imp 17307 17292
all 17308
all 17309
imp 17310 89
all 17311
imp 17312 89
imp 510 17313
imp 17299 17314
all 17315
imp 266 738
all 17317
all 17318
imp 17319 89
all 17320
imp 17321 89
imp 2602 17322
ind 17299
= 0 274
imp 17325 89
all 17326
imp 17327 89
imp 17328 89
imp 272 17329
imp 17330 89
imp 15806 17331
imp 266 17332
all 17333
all 17334
spec 17320 0 2324
= 752 0
imp 17337 89
all 17338
imp 17339 89
imp 112 9065
imp 17340 17341
spec 9078 0 9079
spec 17342 5 17343
mp 266 17344 2324
mp 2602 17345 2609
mp 14356 14357 17346
intro 17347
dne 17348
intro 17349
intro 17350
gen 17351
gen 17352
mp 17335 17336 17353
intro 17354
intro 17355
mp 17323 17324 17356
imp 819 622
imp 3943 17358
all 17359
all 17360
imp 17361 89
all 17362
imp 17363 89
imp 16086 89
all 17365
imp 786 89
all 17367
imp 17368 89
= 810 274
imp 17370 89
all 17371
imp 17372 89
imp 17373 89
imp 272 17374
imp 17375 89
imp 17376 89
all 17377
imp 17378 89
all 17379
spec 423 282 2324
spec 17380 142 17381
spec 17369 5 17382
imp 16151 17081
imp 880 17384
all 17385
all 17386
imp 17387 89
all 17388
imp 17389 89
* 648 282
s 17391
= 184 17392
imp 17393 89
all 17394
imp 17395 89
* 1 17392
+ 17397 17
= 5 17398
imp 17399 89
all 17400
imp 17401 89
imp 17402 89
imp 17396 17403
imp 17404 89
imp 17178 17081
imp 770 17406
all 17407
all 17408
imp 17409 89
imp 17405 17410
imp 17411 89
imp 17412 89
all 17413
imp 2347 1611
imp 332 17415
all 17416
* 650 599
s 17418
= 184 17419
imp 17420 89
all 17421
imp 17422 89
* 1 17419
+ 17424 17
= 5 17425
imp 17426 89
all 17427
imp 17428 89
imp 17429 89
imp 17423 17430
imp 17431 89
= 599 812
imp 17433 89
all 17434
imp 17435 89
imp 17436 89
imp 809 17437
imp 17438 89
= 127 812
imp 17440 89
all 17441
imp 17442 89
imp 17443 89
imp 809 17444
imp 17445 89
imp 17439 17446
imp 1741 17447
all 17448
all 17449
imp 17450 89
imp 17432 17451
imp 17452 89
imp 17453 89
all 17454
imp 17455 89
imp 2347 17456
imp 17417 17457
imp 4910 17458
imp 367 4397
imp 332 17460
all 17461
= 5 16662
imp 17463 89
all 17464
imp 17465 89
imp 17466 89
imp 16661 17467
imp 17468 89
= 606 16144
imp 17470 89
all 17471
imp 17472 89
imp 17473 89
imp 16142 17474
imp 17475 89
= 127 16144
imp 17477 89
all 17478
imp 17479 89
imp 17480 89
imp 16142 17481
imp 17482 89
imp 17476 17483
imp 598 17484
all 17485
all 17486
imp 17487 89
imp 17469 17488
imp 17489 89
imp 17490 89
all 17491
imp 17492 89
imp 4269 17493
imp 17462 17494
imp 10285 17495
all 17496
= 777 608
imp 17498 89
all 17499
imp 17500 89
imp 17501 89
imp 605 17502
imp 17503 89
imp 17504 622
imp 598 17505
all 17506
all 17507
imp 17508 89
imp 594 17509
imp 17510 89
imp 17511 89
all 17512
imp 17513 89
imp 367 17514
imp 587 17515
imp 580 17516
all 17517
all 17518
spec 638 5 2324
spec 17519 127 17520
spec 17497 17 17521
spec 17459 1 17522
mp 447 17523 2324
imp 4320 1611
imp 332 17525
spec 17526 1 2324
mp 332 17527 2324
= 143 599
imp 17529 89
all 17530
imp 17531 89
imp 4652 123
imp 5916 17533
spec 140 1 2324
spec 139 127 17535
spec 17534 282 17536
mp 451 17537 2324
mp 17532 17538 2324
mp 4269 17528 17539
intro 17540
intro 17541
gen 17542
mp 458 17524 17543
= 5356 142
imp 17545 89
all 17546
imp 17547 89
imp 9061 123
imp 16291 17549
spec 139 599 17535
spec 17550 127 17551
* 648 606
s 17553
= 7 17554
imp 17555 89
all 17556
imp 17557 89
* 1 17554
+ 17559 5
= 777 17560
imp 17561 89
all 17562
imp 17563 89
imp 17564 89
imp 17558 17565
imp 17566 89
imp 17567 7464
imp 819 7513
all 17569
= 8 1885
imp 17571 89
all 17572
imp 17573 89
imp 16650 17574
all 17575
all 17576
spec 643 599 2324
spec 17577 282 17578
spec 17570 17 17579
spec 17568 1 17580
mp 16086 17581 2324
mp 4320 17552 17582
mp 17548 17583 2324
mp 451 17544 17584
imp 16174 17446
imp 1834 17586
all 17587
all 17588
imp 17589 89
all 17590
imp 17591 89
spec 17590 1 2324
= 5 282
imp 17594 89
= 752 606
imp 17596 89
all 17597
imp 17598 89
= 599 16763
imp 17600 89
all 17601
imp 17602 89
imp 17603 89
imp 16762 17604
imp 17605 89
= 142 16763
imp 17607 89
all 17608
imp 17609 89
imp 17610 89
imp 16762 17611
imp 17612 89
imp 17606 17613
imp 17599 17614
= 282 16144
imp 17616 89
all 17617
imp 17618 89
imp 17619 89
imp 16142 17620
imp 17621 89
imp 17476 17622
imp 2012 17623
all 17624
spec 17625 5 2324
spec 17615 1 17626
mp 770 17627 2324
* 386 1885
s 17629
= 7 17630
imp 17631 89
all 17632
imp 17633 89
* 1 17630
+ 17635 5
= 2541 17636
imp 17637 89
all 17638
imp 17639 89
imp 17640 89
imp 17634 17641
imp 17642 89
imp 17643 17606
imp 17599 17644
imp 16198 17476
imp 2012 17646
all 17647
spec 17648 5 2324
spec 17645 1 17649
mp 770 17650 2324
mp 16151 17651 2324
mp 17178 17628 17652
intro 17653
spec 16293 282 16294
spec 13505 282 13506
mp 880 17656 2324
mp 10199 17655 17657
mp 17595 17658 2324
mp 770 17654 17659
mp 17081 2324 17660
intro 17661
* 6 777
s 17663
= 184 17664
imp 17665 89
all 17666
imp 17667 89
* 1 17664
+ 17669 17
= 142 17670
imp 17671 89
all 17672
imp 17673 89
imp 17674 89
imp 17668 17675
imp 17676 89
subst 1203 5 282 2324 3407
* 876 810
s 17679
= 7 17680
imp 17681 89
all 17682
imp 17683 89
* 1 17680
+ 17685 5
= 1885 17686
imp 17687 89
all 17688
imp 17689 89
imp 17690 89
imp 17684 17691
imp 17692 89
* 1830 777
s 17694
= 7 17695
imp 17696 89
all 17697
imp 17698 89
* 1 17695
+ 17700 5
= 142 17701
imp 17702 89
all 17703
imp 17704 89
imp 17705 89
imp 17699 17706
imp 17707 89
= 649 17680
imp 17709 89
all 17710
imp 17711 89
+ 17685 142
= 1885 17713
imp 17714 89
all 17715
imp 17716 89
imp 17717 89
imp 17712 17718
imp 17719 89
* 1830 1885
s 17721
= 2131 17722
imp 17723 89
all 17724
imp 17725 89
* 1 17722
+ 17727 282
= 2541 17728
imp 17729 89
all 17730
imp 17731 89
imp 17732 89
imp 17726 17733
imp 17734 89
= 7 17722
imp 17736 89
all 17737
imp 17738 89
+ 17727 5
= 2541 17740
imp 17741 89
all 17742
imp 17743 89
imp 17744 89
imp 17739 17745
imp 17746 89
imp 17747 4141
imp 17735 17748
* 3369 2541
s 17750
= 184 17751
imp 17752 89
all 17753
imp 17754 89
* 1 17751
+ 17756 17
= 3627 17757
imp 17758 89
all 17759
imp 17760 89
imp 17761 89
imp 17755 17762
imp 17763 89
= 7 17751
imp 17765 89
all 17766
imp 17767 89
+ 17756 5
= 3627 17769
imp 17770 89
all 17771
imp 17772 89
imp 17773 89
imp 17768 17774
imp 17775 89
imp 17776 119
imp 17764 17777
all 17778
* 386 3627
s 17780
= 184 17781
imp 17782 89
all 17783
imp 17784 89
* 1 17781
+ 17786 17
= 3770 17787
imp 17788 89
all 17789
imp 17790 89
imp 17791 89
imp 17785 17792
imp 17793 89
= 7 17781
imp 17795 89
all 17796
imp 17797 89
+ 17786 5
= 3770 17799
imp 17800 89
all 17801
imp 17802 89
imp 17803 89
imp 17798 17804
imp 17805 89
imp 17806 119
imp 17794 17807
all 17808
all 17809
= 3843 549
imp 17811 89
all 17812
imp 17813 89
imp 17814 89
imp 547 17815
imp 17816 89
= 3843 704
imp 17818 89
all 17819
imp 17820 89
imp 17821 89
imp 703 17822
imp 17823 89
imp 17824 119
imp 17817 17825
all 17826
all 17827
all 17828
spec 717 810 2324
spec 17829 777 17830
spec 17810 282 17831
spec 17779 127 17832
spec 17749 1 17833
mp 17720 17834 2324
mp 17693 17835 2324
subst 17708 127 1 17836 2324
intro 17837
* 6 1885
s 17839
= 184 17840
imp 17841 89
all 17842
imp 17843 89
* 1 17840
+ 17845 17
= 2541 17846
imp 17847 89
all 17848
imp 17849 89
imp 17850 89
imp 17844 17851
imp 17852 89
refl 282
law 17854
subst 4398 282 5 17678 17855
subst 17853 5 282 17856 2324
mp 17693 17838 17857
subst 17677 282 5 17678 17858
mp 17081 2324 17859
intro 17860
mp 17595 17662 17861
intro 17862
dne 17863
intro 17864
intro 17865
gen 17866
gen 17867
mp 17387 17593 17868
intro 17869
intro 17870
mp 17409 2324 2324
intro 17872
intro 17873
mp 17411 2324 17874
intro 17875
dne 17876
mp 17409 17871 17877
intro 17878
mp 17405 2324 2324
intro 17880
intro 17881
mp 17411 2324 17882
intro 17883
dne 17884
mp 17405 17879 17885
intro 17886
mp 17412 17887 2324
mp 17592 2324 17888
intro 17889
gen 17890
mp 17414 17585 17891
intro 17892
dne 17893
mp 17390 2324 17894
intro 17895
gen 17896
mp 17366 17383 17897
intro 17898
dne 17899
mp 17364 2324 17900
intro 17901
gen 17902
mp 17297 4098 17903
intro 17904
dne 17905
intro 17906
imp 201 123
imp 15017 17908
spec 139 208 17535
spec 17909 17 17910
spec 117 1 2324
mp 117 17911 17912
mp 510 17913 2324
mp 367 17907 17914
intro 17915
intro 17916
gen 17917
mp 17316 17357 17918
mp 17300 17303 17919
intro 17920
intro 17921
intro 17922
gen 17923
gen 17924
gen 17925
gen 17926
mp 751 17291 17927
intro 17928
+ 557 5
= 17930 282
imp 17931 89
all 17932
imp 17933 89
imp 17934 89
imp 703 17935
imp 17936 89
+ 557 17
= 17938 282
imp 17939 89
all 17940
imp 17941 89
imp 17942 89
imp 547 17943
imp 17944 89
= 752 17392
imp 17946 89
all 17947
imp 17948 89
* 17392 1
+ 17950 127
= 17951 599
imp 17952 89
all 17953
imp 17954 89
imp 17955 89
imp 17949 17956
imp 17957 89
= 7 17392
imp 17959 89
all 17960
imp 17961 89
+ 17950 5
= 17963 599
imp 17964 89
all 17965
imp 17966 89
imp 17967 89
imp 17962 17968
imp 17969 89
imp 17970 1506
imp 17958 17971
* 17419 1
+ 17973 17
= 17974 606
imp 17975 89
all 17976
imp 17977 89
imp 17978 89
imp 17423 17979
imp 17980 89
= 7 17419
imp 17982 89
all 17983
imp 17984 89
+ 17973 5
= 17986 606
imp 17987 89
all 17988
imp 17989 89
imp 17990 89
imp 17985 17991
imp 17992 89
imp 17993 119
imp 17981 17994
all 17995
= 674 777
imp 17997 89
all 17998
imp 17999 89
imp 18000 89
imp 673 18001
imp 18002 89
= 392 777
imp 18004 89
all 18005
imp 18006 89
imp 18007 89
imp 390 18008
imp 18009 89
imp 18010 119
imp 18003 18011
all 18012
all 18013
spec 693 142 2324
spec 18014 267 18015
spec 17996 5 18016
spec 17972 1 18017
+ 17397 5
= 599 18019
imp 18020 89
all 18021
imp 18022 89
imp 18023 89
imp 17962 18024
imp 18025 89
imp 18026 17970
* 601 1
+ 18028 5
= 18029 606
imp 18030 89
all 18031
imp 18032 89
imp 18033 89
imp 605 18034
imp 18035 89
imp 615 18036
all 18037
= 777 274
imp 18039 89
all 18040
imp 18041 89
imp 18042 89
imp 272 18043
imp 18044 89
= 406 777
imp 18046 89
all 18047
imp 18048 89
imp 18049 89
imp 272 18050
imp 18051 89
imp 18045 18052
all 18053
all 18054
spec 698 142 2324
spec 18055 127 18056
spec 18038 17 18057
spec 18027 5 18058
mp 556 18059 2324
mp 17945 18018 18060
spec 18027 1 18058
mp 711 18062 2324
mp 17937 18061 18063
intro 18064
intro 18065
gen 18066
gen 18067
gen 18068
gen 18069
gen 18070
mp 718 17929 18071
intro 18072
mp 272 2324 2324
intro 18074
intro 18075
mp 280 2324 18076
intro 18077
dne 18078
mp 272 2324 18079
mp 278 2324 2324
intro 18081
intro 18082
mp 280 2324 18083
intro 18084
dne 18085
spec 17940 1 2324
* 515 5
+ 18088 17
= 18089 1
subst 4380 142 274 2324 4473
= 18089 42
= 557 548
spec 66 268 2324
spec 18093 1 18094
refl 406
law 18096
subst 18092 405 273 18095 18097
subst 18090 274 142 18091 18098
mp 407 18087 18099
intro 18100
mp 17942 2324 18101
intro 18102
gen 18103
mp 277 18086 18104
intro 18105
dne 18106
mp 410 18080 18107
intro 18108
intro 18109
gen 18110
gen 18111
gen 18112
gen 18113
mp 699 18073 18114
intro 18115
imp 660 89
all 18117
+ 655 17
= 656 18119
= 5109 3494
= 142 127
imp 18121 18122
spec 11212 17 11213
spec 18123 655 18124
+ 8869 142
= 18126 1
* 650 1
+ 18128 127
+ 8869 127
= 18129 18130
= 752 650
imp 18132 89
all 18133
imp 18134 89
= 649 876
imp 18136 89
all 18137
imp 18138 89
+ 1761 127
= 18140 599
+ 18128 142
= 18142 599
imp 18143 219
imp 18141 18144
imp 18139 18145
= 2131 1830
imp 18147 89
all 18148
imp 18149 89
+ 2016 142
= 18151 606
* 876 1
+ 18153 282
= 18154 606
imp 18155 219
imp 18152 18156
imp 18150 18157
all 18158
= 2183 3369
imp 18160 89
all 18161
imp 18162 89
+ 2931 282
= 18164 777
* 1830 1
+ 18166 17
= 18167 777
imp 18168 219
imp 18165 18169
imp 18163 18170
all 18171
all 18172
= 649 4321
imp 18174 89
all 18175
imp 18176 89
+ 3559 127
= 18178 810
* 3369 1
+ 18180 17
= 18181 810
imp 18182 219
imp 18179 18183
imp 18177 18184
all 18185
all 18186
all 18187
all 11143
spec 668 282 2324
spec 18189 142 18190
spec 18188 17 18191
spec 18173 127 18192
spec 18159 1 18193
spec 18146 5 18194
mp 18135 18195 2324
mp 660 18196 2324
mp 657 18197 2324
mp 123 15567 18198
= 2131 876
imp 18200 89
all 18201
imp 18202 89
= 18126 599
= 18129 599
imp 18205 367
imp 18204 18206
imp 18203 18207
= 2183 1830
imp 18209 89
all 18210
imp 18211 89
+ 2016 282
= 18213 606
+ 18153 142
= 18215 606
imp 18216 219
imp 18214 18217
imp 18212 18218
all 18219
= 2348 3369
imp 18221 89
all 18222
imp 18223 89
+ 2931 599
= 18225 777
imp 18226 18169
imp 18224 18227
all 18228
all 18229
spec 18188 127 18191
spec 18230 17 18231
spec 18220 5 18232
spec 18208 1 18233
mp 654 18234 2324
mp 657 18235 2324
mp 660 18236 2324
mp 219 18199 18237
subst 1203 5 1 18238 3407
subst 1000 1 5 18239 3265
refl 18119
law 18241
subst 18131 5 1 18240 18242
= 1 18140
refl 659
law 18245
subst 18244 659 282 2324 18246
subst 7448 659 18119 18243 18247
subst 18127 282 18119 18248 2324
mp 18120 18125 18249
mp 8758 2324 18250
intro 18251
gen 18252
mp 18118 2324 18253
intro 18254
dne 18255
mp 37 2324 18256
intro 18257
gen 18258
mp 677 2324 18259
intro 18260
dne 18261
intro 18262
mp 685 2324 2324
intro 18264
intro 18265
mp 687 2324 18266
intro 18267
dne 18268
mp 685 18263 18269
intro 18270
mp 390 2324 2324
intro 18272
intro 18273
mp 687 2324 18274
intro 18275
dne 18276
mp 390 18271 18277
intro 18278
mp 688 18279 2324
intro 18280
mp 678 2324 2324
intro 18282
intro 18283
mp 680 2324 18284
intro 18285
dne 18286
mp 678 18281 18287
intro 18288
intro 13231
intro 18290
mp 680 2324 18291
intro 18292
dne 18293
mp 673 18289 18294
intro 18295
mp 681 18296 2324
intro 18297
intro 18298
gen 18299
gen 18300
gen 18301
gen 18302
mp 694 18116 18303
intro 18304
s 18126
+ 18306 1
= 18307 18126
imp 18308 89
all 18309
imp 18310 89
spec 196 656 2324
+ 18140 1
= 18313 18126
imp 18314 89
all 18315
imp 18316 89
= 18307 18140
imp 18318 89
all 18319
imp 18320 89
+ 9236 282
s 18322
+ 18323 1
+ 13842 142
= 18324 18325
imp 18326 89
all 18327
imp 18328 89
+ 18325 1
= 18330 5
imp 18331 89
all 18332
imp 18333 89
= 18324 5
imp 18335 89
all 18336
imp 18337 89
imp 18334 18338
imp 18329 18339
* 1830 142
+ 18341 599
s 18342
+ 18343 1
= 18344 17
imp 18345 89
all 18346
imp 18347 89
= 18344 5
imp 18349 89
all 18350
imp 18351 89
imp 123 18352
imp 18348 18353
all 18354
s 656
spec 140 18356 2324
spec 18355 659 18357
spec 18340 656 18358
+ 8869 650
+ 18360 1
= 18361 18140
imp 18362 89
all 18363
imp 18364 89
= 18307 18360
imp 18366 89
all 18367
imp 18368 89
+ 9236 876
= 18324 18370
imp 18371 89
all 18372
imp 18373 89
+ 18370 1
= 18375 5
imp 18376 89
all 18377
imp 18378 89
imp 18379 18338
imp 18374 18380
+ 655 648
spec 18355 18382 18357
spec 18381 659 18383
+ 8869 648
+ 18385 1
= 18386 18360
imp 18387 89
all 18388
imp 18389 89
= 18307 18385
imp 18391 89
all 18392
imp 18393 89
+ 9236 650
= 18324 18395
imp 18396 89
all 18397
imp 18398 89
+ 18395 1
= 18400 5
imp 18401 89
all 18402
imp 18403 89
imp 18404 18338
imp 18399 18405
+ 655 386
spec 18355 18407 18357
spec 18406 18382 18408
= 18356 18407
= 18306 1
imp 18411 18338
spec 125 18356 2324
spec 18412 18407 18413
= 1 18385
addS 655 127
law 18416
refl 18407
law 18418
subst 18415 18407 18356 18417 18419
mp 18410 18414 18420
mp 18394 18409 18421
= 13830 8869
imp 18423 89
all 18424
imp 18425 89
+ 9236 1
= 18427 9236
imp 18428 89
all 18429
imp 18430 89
+ 9236 5
= 18400 18432
imp 18433 89
all 18434
imp 18435 89
imp 11273 18436
imp 18431 18437
+ 18341 1
= 18439 18341
imp 18440 89
all 18441
imp 18442 89
+ 18341 17
+ 18444 1
+ 18341 5
= 18445 18446
imp 18447 89
all 18448
imp 18449 89
imp 123 18450
imp 18443 18451
all 18452
+ 16464 1
= 18454 127
imp 18455 89
all 18456
imp 18457 89
+ 16464 17
+ 18459 1
= 18460 150
imp 18461 89
all 18462
imp 18463 89
imp 123 18464
imp 18458 18465
all 18466
all 18467
spec 159 655 2324
spec 18468 655 18469
spec 18453 386 18470
spec 18438 648 18471
spec 107 655 2324
mp 18426 18472 18473
mp 654 18474 2324
mp 18390 18422 18475
mp 18369 18384 18476
+ 1761 1
= 18478 18140
imp 18479 89
all 18480
imp 18481 89
= 18361 1761
imp 18483 89
all 18484
imp 18485 89
= 18375 13842
imp 18487 89
all 18488
imp 18489 89
= 13843 5
imp 18491 89
all 18492
imp 18493 89
imp 18494 18379
imp 18490 18495
+ 18341 1830
+ 18497 1
= 18498 17
imp 18499 89
all 18500
imp 18501 89
= 18498 5
imp 18503 89
all 18504
imp 18505 89
imp 123 18506
imp 18502 18507
all 18508
spec 140 18382 2324
spec 18509 658 18510
spec 18496 659 18511
* 650 183
+ 18513 1
= 18514 1761
imp 18515 89
all 18516
imp 18517 89
= 18361 18513
imp 18519 89
all 18520
imp 18521 89
* 876 386
= 18375 18523
imp 18524 89
all 18525
imp 18526 89
+ 18523 1
= 18528 5
imp 18529 89
all 18530
imp 18531 89
imp 18532 18379
imp 18527 18533
* 648 6
spec 18509 18535 18510
spec 18534 658 18536
= 18382 18535
= 18360 1
imp 18539 18379
spec 125 18382 2324
spec 18540 18535 18541
= 1 18513
mulS 648 5
law 18544
refl 18535
law 18546
subst 18543 18535 18382 18545 18547
mp 18538 18542 18548
mp 18522 18537 18549
= 18528 2016
imp 18551 89
all 18552
imp 18553 89
imp 9065 18554
imp 9235 18555
= 2348 1830
imp 18557 89
all 18558
imp 18559 89
= 14834 2931
imp 18561 89
all 18562
imp 18563 89
imp 123 18564
imp 18560 18565
all 18566
= 4210 127
imp 18568 89
all 18569
imp 18570 89
* 3369 17
+ 18572 1
= 18573 163
imp 18574 89
all 18575
imp 18576 89
imp 123 18577
imp 18571 18578
all 18579
all 18580
spec 172 648 2324
spec 18581 648 18582
spec 18567 6 18583
spec 18556 1 18584
mp 9231 18585 9269
mp 201 18586 2324
mp 18518 18550 18587
mp 18486 18512 18588
= 659 659
spec 18480 17 2324
mp 18590 18591 18246
intro 18592
mp 18482 18589 18593
mp 18365 18477 18594
mp 18321 18359 18595
= 659 656
= 18140 1
imp 18598 18334
spec 125 659 2324
spec 18599 656 18600
= 1 18126
refl 656
law 18603
subst 18602 656 282 2324 18604
subst 18598 282 656 18605 2324
mp 18597 18601 18606
mp 18317 18596 18607
mp 18311 18312 18608
intro 18609
mp 201 18610 15215
intro 18611
dne 18612
intro 18613
intro 18614
intro 18615
gen 18616
gen 18617
gen 18618
gen 18619
gen 18620
gen 18621
mp 669 18305 18622
intro 18623
mp 219 15329 12940
spec 4865 1 4866
subst 1000 1 5 2324 3265
mp 119 18626 18627
mp 123 2324 18628
intro 18629
mp 1008 18625 18630
intro 18631
gen 18632
gen 18633
mp 647 18624 18634
intro 18635
+ 5 273
= 18637 142
spec 5914 273 2324
* 5 515
+ 17 18640
= 18641 1
spec 5728 273 5729
subst 18642 274 142 18091 18643
mp 18638 18639 18644
intro 18645
mp 5916 2324 18646
intro 18647
gen 18648
mp 277 18086 18649
intro 18650
dne 18651
intro 18652
gen 18653
gen 18654
gen 18655
gen 18656
mp 644 18636 18657
intro 18658
s 11167
* 18660 1
* 17392 17
s 18662
= 18661 18663
imp 18664 89
all 18665
imp 18666 89
imp 1458 18667
all 18668
imp 18669 89
all 18670
imp 219 455
imp 332 18672
all 18673
* 6 599
s 18675
* 18676 1
* 16073 17
s 18678
= 18677 18679
imp 18680 89
all 18681
imp 18682 89
imp 510 18683
all 18684
imp 18685 89
all 18686
imp 18687 89
imp 18674 18688
imp 447 18689
spec 529 17 2324
spec 18690 5 18691
mp 580 18692 2324
mp 587 18693 2324
+ 17397 127
= 5 18695
imp 18696 89
all 18697
imp 18698 89
imp 18699 89
imp 17949 18700
imp 18701 89
imp 786 17081
imp 770 18703
all 18704
all 18705
imp 18706 89
imp 18702 18707
imp 18708 89
imp 18709 89
all 18710
imp 18711 89
s 18088
* 514 282
+ 18714 17
* 18713 18715
+ 282 18716
= 18717 549
imp 18718 89
all 18719
imp 18720 89
imp 18721 89
imp 547 18722
imp 18723 89
* 17419 127
s 18725
* 17418 606
+ 18727 142
* 18726 18728
+ 606 18729
= 18730 608
imp 18731 89
all 18732
imp 18733 89
imp 18734 89
imp 605 18735
imp 18736 89
imp 615 18737
imp 598 18738
all 18739
all 18740
imp 18741 89
imp 18724 18742
imp 18743 89
s 405
* 267 142
+ 18746 5
* 18745 18747
+ 142 18748
spec 18710 18749 2324
= 25 514
imp 18751 89
all 18752
imp 18753 89
spec 13938 267 13939
= 143 514
imp 18756 89
all 18757
imp 18758 89
imp 4652 136
imp 11093 18760
spec 4836 127 4837
spec 18761 267 18762
mp 10114 18763 2324
= 4882 514
imp 18765 89
all 18766
imp 18767 89
= 143 4881
imp 18769 89
all 18770
imp 18771 89
* 51 282
= 3451 18773
imp 18774 89
all 18775
imp 18776 89
+ 18773 1
= 18778 5
imp 18779 89
all 18780
imp 18781 89
imp 18782 4652
imp 18777 18783
spec 5291 4850 5292
spec 18784 267 18785
= 127 4850
spec 5304 4850 5305
= 1 4881
spec 56 127 2324
refl 4850
law 18791
subst 18789 4850 127 18790 18792
mp 18787 18788 18793
mp 18772 18786 18794
= 18778 655
imp 18796 89
all 18797
imp 18798 89
imp 4652 18799
imp 11053 18800
= 319 650
imp 18802 89
all 18803
imp 18804 89
= 4841 1761
imp 18806 89
all 18807
imp 18808 89
imp 123 18809
imp 18805 18810
all 18811
spec 4925 183 4926
spec 18812 127 18813
spec 18801 127 18814
spec 323 17 2324
mp 11049 18815 18816
mp 4725 18817 5375
mp 18768 18795 18818
mp 18759 18764 18819
mp 18754 18755 18820
mp 547 2324 18821
* 1 18747
+ 18823 142
* 18824 268
+ 18825 5
= 18749 18826
spec 18719 18824 2324
s 557
* 18829 18715
+ 282 18830
* 1 18715
+ 18832 282
* 18833 515
+ 18834 17
= 18831 18835
s 17950
* 17391 599
+ 18838 5
* 18837 18839
+ 599 18840
* 1 18839
+ 18842 599
* 18843 17392
+ 18844 5
= 18841 18845
all 18846
s 17973
* 17418 17
+ 18849 5
* 18848 18850
+ 17 18851
* 1 18850
+ 18853 17
* 18854 17419
+ 18855 5
= 18852 18856
all 18857
all 18858
spec 542 267 2324
spec 18859 142 18860
spec 18847 5 18861
spec 18836 1 18862
mp 18827 18828 18863
intro 18864
mp 18721 18822 18865
intro 18866
mp 18724 2324 18867
= 18028 18729
imp 18869 89
all 18870
imp 18871 89
* 16625 1
= 18873 5
imp 18874 89
all 18875
imp 18876 89
+ 777 5
= 18878 16662
imp 18879 89
all 18880
imp 18881 89
imp 18882 89
imp 16661 18883
imp 18884 89
imp 18877 18885
imp 16669 18886
+ 18838 127
* 18663 18888
= 184 16671
imp 18890 89
all 18891
imp 18892 89
+ 16676 17
= 810 18894
imp 18895 89
all 18896
imp 18897 89
imp 18898 89
imp 18893 18899
imp 18900 89
* 16671 1
= 18902 5
imp 18903 89
all 18904
imp 18905 89
+ 810 5
= 18907 18894
imp 18908 89
all 18909
imp 18910 89
imp 18911 89
imp 18893 18912
imp 18913 89
imp 18906 18914
imp 18901 18915
all 18916
= 184 17186
imp 18918 89
all 18919
imp 18920 89
+ 17191 17
= 1885 18922
imp 18923 89
all 18924
imp 18925 89
imp 18926 89
imp 18921 18927
imp 18928 89
* 17186 1
= 18930 5
imp 18931 89
all 18932
imp 18933 89
+ 1885 5
= 18935 18922
imp 18936 89
all 18937
imp 18938 89
imp 18939 89
imp 18921 18940
imp 18941 89
imp 18934 18942
imp 18929 18943
all 18944
all 18945
= 2541 549
imp 18947 89
all 18948
imp 18949 89
imp 18950 89
imp 547 18951
imp 18952 89
+ 2541 5
= 18954 549
imp 18955 89
all 18956
imp 18957 89
imp 18958 89
imp 547 18959
imp 18960 89
imp 561 18961
imp 18953 18962
all 18963
all 18964
all 18965
spec 575 599 2324
spec 18966 282 18967
spec 18946 5 18968
spec 18917 1 18969
spec 18887 18889 18970
mp 615 18971 2324
= 18028 18726
imp 18973 89
all 18974
imp 18975 89
* 876 606
s 18977
* 18978 142
s 18979
= 18873 18980
imp 18981 89
all 18982
imp 18983 89
* 18980 5
= 18873 18985
imp 18986 89
all 18987
imp 18988 89
imp 18984 18989
= 18902 17
imp 18991 89
all 18992
imp 18993 89
= 18902 69
imp 18995 89
all 18996
imp 18997 89
imp 18994 18998
all 18999
spec 352 18660 2324
spec 19000 18663 19001
spec 18990 18888 19002
* 6 606
s 19004
* 19005 1
= 19006 18980
imp 19007 89
all 19008
imp 19009 89
imp 10653 19010
spec 19011 5 2324
mp 598 19012 2324
mp 18976 19003 19013
mp 18872 18972 19014
intro 19015
intro 19016
gen 19017
gen 19018
mp 18741 18868 19019
intro 19020
mp 18744 18750 19021
intro 19022
mp 18712 2324 19023
intro 19024
gen 19025
mp 18671 18694 19026
intro 19027
dne 19028
intro 19029
intro 19030
intro 19031
gen 19032
gen 19033
gen 19034
gen 19035
mp 639 18659 19036
intro 19037
mp 547 2324 2324
intro 19039
intro 19040
mp 555 2324 19041
intro 19042
dne 19043
mp 547 2324 19044
mp 553 2324 2324
intro 19046
intro 19047
mp 555 2324 19048
intro 19049
dne 19050
+ 599 17
= 19052 18695
imp 19053 89
all 19054
imp 19055 89
= 17950 17
imp 19057 89
all 19058
+ 606 127
+ 17424 142
= 19060 19061
imp 19062 89
all 19063
imp 19064 89
* 8 17392
+ 19066 127
= 19052 19067
spec 19063 8 2324
* 18 17419
+ 19070 142
= 3494 19071
* 5 17392
+ 19073 127
refl 599
law 19075
subst 8386 599 19074 2324 19076
* 17 17419
+ 19078 142
+ 19079 1
= 19080 19071
* 17419 5
= 1 19082
refl 17950
law 19084
subst 19083 17950 17 2324 19085
subst 1276 17 17950 19086 4801
+ 19079 19082
= 19088 1
* 1 9726
* 5 9726
+ 283 127
+ 19091 19092
+ 5 19093
+ 3318 19094
+ 19090 19095
+ 1 19096
= 1 19071
= 19071 1
+ 19091 283
+ 5 19100
+ 3318 19101
+ 19090 19102
+ 1 19103
+ 19104 127
* 5 9788
* 17 9788
+ 19107 8759
+ 17 19108
+ 949 19109
+ 19106 19110
+ 5 19111
+ 19112 142
= 19113 1
+ 19103 127
+ 1 19115
+ 19111 142
+ 5 19117
= 19118 8
= 19117 1
+ 19102 127
+ 19090 19121
+ 19110 142
+ 19106 19123
+ 19106 1
= 19124 19125
= 19123 1
+ 19101 127
+ 3318 19128
+ 19109 142
+ 949 19130
+ 949 1
= 19131 19132
= 19130 1
+ 19100 127
+ 5 19135
+ 19108 142
+ 17 19137
= 19138 25
+ 19108 1
+ 8759 1
+ 19107 19141
= 19140 19142
* 599 606
* 127 19144
+ 19145 5
+ 19146 1
+ 19145 8
= 19147 19148
all 19149
spec 23 19091 2324
spec 19150 283 19151
spec 19143 127 19152
refl 19136
law 19154
subst 19139 19135 19093 19153 19155
+ 19109 1
+ 17 19140
= 19157 19158
+ 127 8
= 174 19160
all 19161
spec 23 5 2324
spec 19162 19100 19163
spec 19159 127 19164
subst 19134 19136 19094 19156 19165
refl 19129
law 19167
subst 19133 19128 19094 19166 19168
+ 19110 1
+ 949 19157
= 19170 19171
+ 11994 5
+ 19173 1
+ 11994 8
= 19174 19175
all 19176
spec 23 3318 2324
spec 19177 19101 19178
spec 19172 127 19179
subst 19127 19129 19095 19169 19180
refl 19122
law 19182
subst 19126 19121 19095 19181 19183
+ 19111 1
+ 19106 19170
= 19185 19186
* 17 19144
+ 19188 5
+ 19189 1
+ 19188 8
= 19190 19191
all 19192
spec 23 19090 2324
spec 19193 19102 19194
spec 19187 127 19195
subst 19120 19122 19096 19184 19196
refl 19116
law 19198
subst 19119 19115 19096 19197 19199
+ 19112 1
+ 5 19185
= 19201 19202
spec 23 1 2324
spec 22 19103 19204
spec 19203 127 19205
subst 19114 19116 19097 19200 19206
= 19071 5109
= 19070 1
+ 9726 282
+ 51 19210
* 13 19211
+ 9788 599
+ 51 19213
* 12667 19214
= 19215 1
+ 19090 3318
+ 1 19217
+ 19218 19101
+ 19106 949
+ 5 19220
+ 19221 19109
= 19222 1
+ 19217 19101
+ 1 19224
+ 19220 19109
+ 5 19226
= 19227 8
+ 19220 1
+ 19106 19132
= 19229 19230
spec 19193 3318 19194
spec 19231 19101 19232
refl 19225
law 19234
subst 19228 19224 19103 19233 19235
+ 19221 1
+ 5 19229
= 19237 19238
spec 22 19217 19204
spec 19239 19101 19240
subst 19223 19225 19104 19236 19241
* 1 19211
* 5 19211
+ 19243 19244
* 5 19214
* 17 19214
+ 19246 19247
= 19248 1
+ 19218 19244
+ 19221 19247
= 19251 19237
= 19247 1
* 5 19210
+ 2233 19254
* 17 19213
+ 4679 19256
= 19257 1
+ 5 19254
+ 17 19256
= 19260 25
+ 9788 1
* 17 19262
+ 19107 70
= 19263 19264
* 127 8
+ 163 341
= 19266 19267
all 19268
spec 74 5 2324
spec 19269 9726 19270
spec 19265 282 19271
refl 19259
law 19273
subst 19261 19254 19100 19272 19274
+ 1 19256
= 19257 19276
refl 19255
law 19278
subst 19277 2233 5 6686 19279
subst 19258 19259 19101 19275 19280
* 17 319
+ 4679 70
= 19282 19283
spec 19269 51 19270
spec 19284 19210 19285
subst 19253 19255 19101 19281 19286
refl 19250
law 19288
subst 19252 19244 19101 19287 19289
+ 1 19247
= 19248 19291
= 19246 1
* 1 19210
+ 52 19294
* 5 19213
+ 2233 19296
= 19297 1
+ 1 19294
+ 5 19296
= 19300 8
* 5 19262
+ 19106 59
= 19302 19303
spec 73 9726 5475
spec 19304 282 19305
refl 19299
law 19307
subst 19301 19294 19217 19306 19308
+ 1 19296
= 19297 19310
refl 19295
law 19312
subst 19311 52 1 5462 19313
subst 19298 19299 19218 19309 19314
spec 5474 19210 5476
subst 19293 19295 19218 19315 19316
refl 19245
law 19318
subst 19292 19243 19218 19317 19319
subst 19249 19250 19219 19290 19320
* 12667 1
+ 59 70
= 19322 19323
spec 80 1 2324
spec 79 5 19325
spec 19324 19211 19326
subst 19216 19245 19219 19321 19327
subst 19216 19219 19104 19242 19328
* 13 17392
* 12667 17419
= 19331 19322
= 17419 1
+ 19210 51
+ 19213 51
= 19335 1
+ 51 282
+ 9726 19337
+ 9788 319
+ 51 19262
= 19339 19340
+ 19144 8
+ 19144 1
+ 5 19343
= 19342 19344
all 19345
spec 34 9726 2324
spec 19346 51 19347
spec 19341 282 19348
+ 9726 6972
+ 599 51
+ 9788 19351
= 19352 19262
spec 12334 51 12335
refl 19350
law 19355
subst 19353 6972 19337 19354 19356
+ 19213 1
+ 9788 4745
= 19358 19359
+ 19144 5
+ 19361 1
= 19362 19342
all 19363
spec 23 9726 2324
spec 19364 282 19365
spec 19360 51 19366
subst 19336 19350 19338 19357 19367
subst 19336 19338 19211 19349 19368
s 19210
= 1 19335
+ 19210 0
s 19372
+ 19213 0
s 19374
= 19375 208
add0 19210
law 19377
refl 19373
law 19379
subst 19376 19372 19210 19378 19380
addS 19210 0
law 19382
subst 19336 19373 19370 19381 19383
refl 19334
law 19385
subst 19371 19334 19370 19384 19386
= 17419 208
= 17418 1
* 6958 282
* 19337 599
= 19391 1
+ 282 9726
spec 12334 9726 12335
+ 18773 9726
* 51 599
+ 19396 9788
+ 1 9788
= 19397 19398
spec 56 282 2324
refl 19395
law 19401
subst 19399 18773 282 19400 19402
* 19337 1
+ 55 1363
= 19404 19405
spec 13631 142 13632
spec 19406 282 19407
subst 19392 19395 19393 19403 19408
subst 19392 19393 19210 19394 19409
= 17418 6736
= 650 1
= 1 6972
= 6972 1
= 6613 208
add0 142
law 19416
refl 14779
law 19418
subst 19415 14778 142 19417 19419
addS 142 0
law 19421
subst 19414 14779 648 19420 19422
refl 6970
law 19424
subst 19413 6970 648 19423 19425
subst 19412 6970 6958 6975 19426
refl 17391
law 19428
subst 19411 648 6958 19427 19429
subst 19389 19390 19210 19410 19430
refl 17392
law 19432
subst 19388 17391 19210 19431 19433
subst 19333 19370 19334 19387 19434
subst 19333 19334 19211 19369 19435
refl 19330
law 19437
subst 19332 17392 19211 19436 19438
= 19070 17424
refl 19066
law 19441
subst 19440 8 13 12689 19442
subst 19209 19330 19212 19439 19443
subst 19209 19212 19104 19329 19444
refl 19067
law 19446
subst 19208 19066 19104 19445 19447
subst 19099 19105 19097 19207 19448
subst 19098 19067 19097 19449 19447
+ 19094 19218
+ 8759 142
+ 19107 19452
+ 17 19453
+ 19454 19221
= 19455 1
+ 3318 19093
+ 19090 19457
+ 1 19458
+ 5 19459
+ 949 19453
+ 19106 19461
+ 5 19462
+ 17 19463
= 19464 1
+ 5 19458
+ 1 19466
+ 17 19462
+ 5 19468
= 19469 8
= 19468 1
+ 5 19457
+ 19090 19472
+ 17 19461
+ 19106 19474
= 19475 19125
+ 17 19132
+ 949 25
= 19477 19478
+ 5 128
= 19160 19480
all 19481
spec 34 5 2324
spec 19482 3318 19483
spec 19479 19093 19484
refl 19473
law 19486
subst 19476 19472 19095 19485 19487
+ 17 19125
+ 19106 25
= 19489 19490
spec 19482 19090 19483
spec 19491 19457 19492
subst 19471 19473 19096 19488 19493
refl 19467
law 19495
subst 19470 19466 19096 19494 19496
spec 19482 1 19483
spec 32 19458 19498
subst 19465 19467 19097 19497 19499
+ 19093 19218
+ 5 19501
+ 19453 19221
+ 17 19503
= 19504 25
= 19503 1
+ 3318 19092
+ 19090 19507
+ 1 19508
+ 19091 19509
+ 949 19452
+ 19106 19511
+ 5 19512
+ 19107 19513
= 19514 1
+ 19091 19508
+ 1 19516
+ 19107 19512
+ 5 19518
= 19519 8
= 19518 1
+ 19091 19507
+ 19090 19522
+ 19107 19511
+ 19106 19524
= 19525 19125
+ 19107 19132
+ 19107 1
+ 949 19528
= 19527 19529
+ 19145 1
+ 5 19531
= 19148 19532
all 19533
spec 34 19091 2324
spec 19534 3318 19535
spec 19530 19092 19536
refl 19523
law 19538
subst 19526 19522 19457 19537 19539
+ 19107 19125
+ 19106 19528
= 19541 19542
spec 19534 19090 19535
spec 19543 19507 19544
subst 19521 19523 19458 19540 19545
refl 19517
law 19547
subst 19520 19516 19458 19546 19548
+ 19107 8
+ 5 19528
= 19550 19551
spec 19534 1 19535
spec 19552 19508 19553
subst 19515 19517 19459 19549 19554
+ 19092 19218
+ 19091 19556
+ 19452 19221
+ 19107 19558
= 19559 19528
= 19558 1
+ 3318 127
+ 19090 19562
+ 1 19563
+ 283 19564
+ 949 142
+ 19106 19566
+ 5 19567
+ 8759 19568
= 19569 1
+ 283 19563
+ 1 19571
+ 8759 19567
+ 5 19573
= 19574 8
= 19573 1
+ 283 19562
+ 19090 19577
+ 8759 19566
+ 19106 19579
= 19580 19125
+ 8759 19132
+ 949 19141
= 19582 19583
+ 8593 8
+ 8593 1
+ 5 19586
= 19585 19587
all 19588
spec 34 283 2324
spec 19589 3318 19590
spec 19584 127 19591
refl 19578
law 19593
subst 19581 19577 19507 19592 19594
+ 8759 19125
+ 19106 19141
= 19596 19597
spec 19589 19090 19590
spec 19598 19562 19599
subst 19576 19578 19508 19595 19600
refl 19572
law 19602
subst 19575 19571 19508 19601 19603
+ 8759 8
+ 5 19141
= 19605 19606
spec 19589 1 19590
spec 19607 19563 19608
subst 19570 19572 19509 19604 19609
+ 127 19218
+ 283 19611
+ 142 19221
+ 8759 19613
= 19614 19141
= 19613 1
+ 127 19217
+ 1 19617
+ 142 19220
+ 5 19619
= 19620 8
= 19619 1
+ 127 3318
+ 19090 19623
+ 142 949
+ 19106 19625
= 19626 19125
spec 5122 3318 5123
refl 19624
law 19629
subst 19627 19623 19562 19628 19630
+ 142 19125
+ 19106 143
= 19632 19633
+ 282 8
+ 5 3451
= 19635 19636
all 19637
spec 34 127 2324
spec 19638 19090 19639
spec 19634 3318 19640
subst 19622 19624 19563 19631 19641
refl 19618
law 19643
subst 19621 19617 19563 19642 19644
spec 19638 1 19639
spec 6965 19217 19646
subst 19616 19618 19564 19645 19647
refl 19612
law 19649
subst 19615 19611 19564 19648 19650
+ 19452 1
+ 8759 143
= 19652 19653
+ 8593 5
+ 19655 1
= 19656 19585
all 19657
spec 23 283 2324
spec 19658 127 19659
spec 19654 19218 19660
subst 19561 19612 19565 19651 19661
subst 19561 19565 19509 19610 19662
refl 19557
law 19664
subst 19560 19556 19509 19663 19665
+ 19453 1
+ 19107 19652
= 19667 19668
spec 19150 19092 19151
spec 19669 19218 19670
subst 19506 19557 19510 19666 19671
subst 19506 19510 19459 19555 19672
refl 19502
law 19674
subst 19505 19501 19459 19673 19675
+ 19454 1
+ 17 19667
= 19677 19678
spec 19162 19093 19163
spec 19679 19218 19680
subst 19456 19502 19460 19676 19681
subst 19456 19460 19097 19500 19682
+ 19094 17950
+ 19454 19082
= 19685 19677
= 19082 1
* 19211 1
* 19214 5
= 19689 1
* 19210 1
+ 55 19691
* 19213 5
+ 248 19693
= 19694 1
+ 1 19691
+ 5 19693
= 19697 8
= 19693 1
+ 9961 1363
* 9788 5
+ 19701 3481
= 19702 1
+ 19090 1363
+ 19106 3481
= 19705 19125
= 3482 6736
spec 66 282 2324
spec 19707 1 19708
refl 19704
law 19710
subst 19706 1363 3318 19709 19711
= 19702 12960
= 19701 1
* 142 3318
* 282 949
= 19716 1
* 3295 282
* 283 1
* 5 1363
= 19719 19720
spec 85 142 6864
spec 19721 282 19722
* 1396 282
* 1361 599
= 19725 6736
spec 3464 1 3465
refl 19724
law 19728
subst 19726 1396 3295 19727 19729
= 1 19725
spec 15272 1 15273
spec 6878 282 19732
subst 19731 19724 19715 19733 19729
subst 19717 19724 19718 19730 19734
subst 19717 19718 19090 19723 19735
* 282 3481
= 19737 1363
refl 9962
law 19739
subst 19738 1363 3318 19709 19740
* 9788 1
* 282 3482
= 19742 19743
spec 15272 282 15273
spec 19744 1 19745
subst 19714 9962 19715 19741 19746
subst 19714 19715 19090 19736 19747
refl 19700
law 19749
subst 19713 9961 19090 19748 19750
subst 19703 19704 19217 19712 19751
* 19213 1
+ 19742 3482
= 19753 19754
* 19361 1
* 19144 1
+ 19757 59
= 19756 19758
all 19759
spec 80 9726 2324
spec 19760 282 19761
spec 19755 1 19762
subst 19699 19700 19217 19752 19763
refl 19696
law 19765
subst 19698 19691 19217 19764 19766
+ 1 19693
= 19694 19768
refl 19692
law 19770
subst 19769 55 1 5784 19771
subst 19695 19696 19218 19767 19772
* 19214 1
+ 55 19753
= 19774 19775
spec 13631 19210 13632
spec 19776 1 19777
subst 19690 19692 19218 19773 19778
= 19082 64
subst 19780 17392 19211 19436 19085
subst 19687 19688 19218 19779 19781
refl 19684
law 19783
subst 19686 17950 19218 19782 19784
+ 1 19082
= 19088 19786
= 19079 1
= 19079 5109
= 19078 1
= 19078 70
refl 19073
law 19792
subst 19791 17392 19211 19436 19793
subst 19790 19244 19101 19287 19794
refl 19074
law 19796
subst 19789 19073 19101 19795 19797
subst 19788 19128 19094 19166 19798
+ 19074 17950
refl 19800
law 19801
subst 19787 19074 19094 19799 19802
subst 19089 19684 19451 19785 19803
subst 19089 19451 19097 19683 19804
subst 19089 19097 19067 19450 19805
subst 19081 17950 17 19087 19806
subst 19072 19074 599 19077 19807
mp 19068 19069 19808
intro 19809
mp 19065 2324 19810
intro 19811
gen 19812
mp 19059 2324 19813
intro 19814
dne 19815
mp 19056 2324 19816
intro 19817
gen 19818
mp 552 19051 19819
intro 19820
dne 19821
mp 566 19045 19822
intro 19823
intro 19824
intro 19825
gen 19826
gen 19827
gen 19828
gen 19829
gen 19830
mp 576 19038 19831
intro 19832
* 753 1491
+ 127 19834
= 19835 1
* 1 1866
* 17 14010
* 1 19838
+ 17 1631
+ 5 19840
+ 19839 19841
+ 10014 19842
+ 19837 19843
+ 64 19844
* 5 1491
+ 19846 127
* 19847 648
+ 19848 17
= 1 19849
= 19849 1
+ 19839 19840
+ 10014 19852
+ 19837 19853
+ 64 19854
+ 19855 5
* 5 1626
* 127 14054
* 5 19858
+ 127 5785
+ 19859 19860
+ 9934 19861
+ 19857 19862
+ 9469 19863
+ 19864 17
= 19865 1
+ 19854 5
+ 64 19867
+ 19863 17
+ 9469 19869
+ 9469 1
= 19870 19871
= 19869 1
+ 19853 5
+ 19837 19874
+ 19862 17
+ 19857 19876
+ 19857 1
= 19877 19878
= 19876 1
+ 19852 5
+ 10014 19881
+ 19861 17
+ 9934 19883
+ 9934 1
= 19884 19885
= 19883 1
+ 19840 5
+ 19839 19888
+ 19860 17
+ 19859 19890
+ 19859 1
= 19891 19892
= 19890 1
+ 5 1631
+ 17 19895
+ 127 25
+ 17 128
= 19897 19898
spec 6966 5 6967
spec 19899 1631 19900
+ 1631 5
+ 17 19902
+ 5785 17
+ 127 19904
= 19905 128
+ 5785 1
+ 1 5785
= 19907 19908
spec 15 1631 2324
spec 19909 5 19910
refl 19903
law 19912
subst 19906 19902 19895 19911 19913
+ 19860 1
+ 127 19907
= 19915 19916
spec 6985 1631 6986
spec 19917 5 19918
subst 19894 19903 19896 19914 19919
subst 19894 19896 19841 19901 19920
refl 19889
law 19922
subst 19893 19888 19841 19921 19923
+ 19861 1
+ 19859 19915
= 19925 19926
* 142 14149
* 17 19928
+ 19929 5
+ 19930 1
+ 19929 8
= 19931 19932
all 19933
spec 23 19839 2324
spec 19934 19840 19935
spec 19927 5 19936
subst 19887 19889 19842 19924 19937
refl 19882
law 19939
subst 19886 19881 19842 19938 19940
+ 19862 1
+ 9934 19925
= 19942 19943
* 17 9726
+ 19945 5
+ 19946 1
+ 19945 8
= 19947 19948
all 19949
spec 23 10014 2324
spec 19950 19852 19951
spec 19944 5 19952
subst 19880 19882 19843 19941 19953
refl 19875
law 19955
subst 19879 19874 19843 19954 19956
+ 19863 1
+ 19857 19942
= 19958 19959
* 17 884
+ 19961 5
+ 19962 1
+ 19961 8
= 19963 19964
all 19965
spec 23 19837 2324
spec 19966 19853 19967
spec 19960 5 19968
subst 19873 19875 19844 19957 19969
refl 19868
law 19971
subst 19872 19867 19844 19970 19972
+ 19864 1
+ 9469 19958
= 19974 19975
+ 19902 1
+ 1631 8
= 19977 19978
all 19979
spec 23 64 2324
spec 19980 19854 19981
spec 19976 5 19982
subst 19866 19868 19845 19973 19983
= 19849 42
= 19848 1
+ 10014 17
+ 64 19987
* 19988 3447
+ 9934 127
+ 9469 19990
* 19991 6958
= 19992 1
+ 64 19837
+ 19994 19853
+ 9469 19857
+ 19996 1
+ 9469 19878
= 19997 19998
spec 19980 19837 19981
spec 19999 19853 20000
* 64 3447
* 19987 3447
+ 20002 20003
* 9469 6958
* 19990 6958
+ 20005 20006
= 20007 1
+ 19994 20003
+ 19996 20006
= 20010 19997
= 20006 1
+ 10014 19839
+ 20013 19840
+ 9934 19859
+ 20015 1
+ 9934 19892
= 20016 20017
spec 19950 19839 19951
spec 20018 19840 20019
* 10014 3447
* 17 3447
+ 20021 20022
* 9934 6958
* 127 6958
+ 20024 20025
= 20026 1
+ 20013 20022
+ 20015 20025
= 20029 20016
= 20025 1
+ 4679 1631
+ 4008 5785
= 20033 19908
refl 20032
law 20035
subst 20034 4679 17 4687 20036
* 127 319
+ 4008 341
= 20038 20039
* 142 8
+ 1394 1396
= 20041 20042
all 20043
spec 74 17 2324
spec 20044 51 20045
spec 20040 127 20046
subst 20031 20032 19840 20037 20047
refl 20028
law 20049
subst 20030 20022 19840 20048 20050
+ 1 20025
= 20026 20052
= 20024 1
* 10014 51
* 10014 127
+ 20055 20056
* 9934 51
* 9934 142
+ 20058 20059
= 20060 1
+ 10014 20056
+ 9934 20059
= 20063 19885
= 20059 1
* 1631 127
* 1 20066
* 5785 142
* 5 20068
= 20069 59
spec 10073 127 10074
refl 20067
law 20072
subst 20070 20066 19838 20071 20073
* 9934 1
* 5 10071
= 20075 20076
spec 85 1631 6864
spec 20077 127 20078
subst 20065 20067 19839 20074 20079
refl 20062
law 20081
subst 20064 20056 19839 20080 20082
+ 1 20059
= 20060 20084
spec 53 10014 2324
refl 20057
law 20087
subst 20085 20055 10014 20086 20088
subst 20061 20062 20013 20083 20089
* 9934 319
+ 20058 20075
= 20091 20092
* 19945 8
* 19945 5
* 19945 1
+ 20095 20096
= 20094 20097
all 20098
spec 74 10014 2324
spec 20099 51 20100
spec 20093 127 20101
subst 20054 20057 20013 20090 20102
refl 20023
law 20104
subst 20053 20021 20013 20103 20105
subst 20027 20028 20014 20051 20106
* 19990 1
+ 20075 341
= 20108 20109
* 19946 1
+ 20096 59
= 20111 20112
all 20113
spec 80 10014 2324
spec 20114 17 20115
spec 20110 3447 20116
subst 20012 20023 20014 20107 20117
subst 20012 20014 19853 20020 20118
refl 20009
law 20120
subst 20011 20003 19853 20119 20121
+ 1 20006
= 20007 20123
= 20005 1
* 64 51
* 64 127
+ 20126 20127
* 9469 51
* 9469 142
+ 20129 20130
= 20131 1
+ 64 20127
+ 9469 20130
= 20134 19871
* 9469 1
* 5 70
= 20136 20137
spec 85 5 6864
spec 20138 127 20139
refl 20133
law 20141
subst 20135 20127 19837 20140 20142
+ 1 20130
= 20131 20144
spec 53 64 2324
refl 20128
law 20147
subst 20145 20126 64 20146 20148
subst 20132 20133 19994 20143 20149
* 9469 319
+ 20129 20136
= 20151 20152
* 1631 8
* 1631 5
+ 20155 10043
= 20154 20156
all 20157
spec 74 64 2324
spec 20158 51 20159
spec 20153 127 20160
subst 20125 20128 19994 20150 20161
refl 20004
law 20163
subst 20124 20002 19994 20162 20164
subst 20008 20009 19995 20122 20165
* 19991 1
+ 20136 20108
= 20167 20168
* 19902 1
+ 10043 59
= 20170 20171
all 20172
spec 80 64 2324
spec 20173 19987 20174
spec 20169 3447 20175
subst 19993 20004 19995 20166 20176
subst 19993 19995 19855 20001 20177
* 19988 386
* 19991 648
= 20180 20167
refl 20179
law 20182
subst 20181 386 3447 14790 20183
* 1 648
= 19848 20185
= 19847 1
+ 64 10014
+ 20188 17
+ 9469 9934
+ 20190 1
+ 9469 19885
= 20191 20192
spec 19980 10014 19981
spec 20193 17 20194
= 19847 3494
= 19846 1
* 1 19895
* 5 25
+ 9469 59
= 20199 20200
spec 73 5 5475
spec 20201 1631 20202
= 19846 59
= 1491 1
= 1491 42
refl 532
law 20207
subst 20206 436 1631 5113 20208
subst 20205 19902 19895 19911 20209
refl 535
law 20211
subst 20204 532 19895 20210 20212
subst 20197 20198 20188 20203 20213
refl 536
law 20215
subst 20196 535 20188 20214 20216
subst 20187 20189 19988 20195 20217
refl 537
law 20219
subst 20186 536 19988 20218 20220
subst 19986 20179 19989 20184 20221
subst 19986 19989 19855 20178 20222
refl 538
law 20224
subst 19985 537 19855 20223 20225
subst 19851 19856 19845 19984 20226
subst 19850 538 19845 20227 20225
+ 19839 19895
+ 10014 20229
+ 19837 20230
+ 64 20231
+ 17 20232
+ 17 5785
+ 19859 20234
+ 9934 20235
+ 19857 20236
+ 9469 20237
+ 127 20238
= 20239 1
+ 17 20231
+ 64 20241
+ 127 20237
+ 9469 20243
= 20244 19871
= 20243 1
+ 17 20230
+ 19837 20247
+ 127 20236
+ 19857 20249
= 20250 19878
= 20249 1
+ 17 20229
+ 10014 20253
+ 127 20235
+ 9934 20255
= 20256 19885
= 20255 1
+ 19839 19896
+ 127 20234
+ 19859 20260
= 20261 19892
refl 20259
law 20263
subst 20262 19896 19841 19901 20264
+ 127 19892
+ 19859 128
= 20266 20267
spec 6966 19839 6967
spec 20268 19895 20269
subst 20258 20259 19842 20265 20270
refl 20254
law 20272
subst 20257 20253 19842 20271 20273
+ 127 19885
+ 9934 128
= 20275 20276
spec 6966 10014 6967
spec 20277 20229 20278
subst 20252 20254 19843 20274 20279
refl 20248
law 20281
subst 20251 20247 19843 20280 20282
+ 127 19878
+ 19857 128
= 20284 20285
spec 6966 19837 6967
spec 20286 20230 20287
subst 20246 20248 19844 20283 20288
refl 20242
law 20290
subst 20245 20241 19844 20289 20291
+ 127 19871
+ 9469 128
= 20293 20294
spec 6966 64 6967
spec 20295 20231 20296
subst 20240 20242 19845 20292 20297
= 19835 128
= 19834 1
+ 1 1788
+ 51 20301
* 20302 19895
+ 5 2814
+ 51 20304
* 20305 20234
= 20306 1
+ 19837 20013
+ 64 20308
+ 19895 20309
+ 19857 20015
+ 9469 20311
+ 20234 20312
= 20313 1
+ 19839 1631
+ 10014 20315
+ 19837 20316
+ 64 20317
+ 5 20318
+ 19859 5785
+ 9934 20320
+ 19857 20321
+ 9469 20322
+ 17 20323
= 20324 1
+ 5 20317
+ 64 20326
+ 17 20322
+ 9469 20328
= 20329 19871
= 20328 1
+ 5 20316
+ 19837 20332
+ 17 20321
+ 19857 20334
= 20335 19878
= 20334 1
+ 5 20315
+ 10014 20338
+ 17 20320
+ 9934 20340
= 20341 19885
+ 17 19892
+ 19859 25
= 20343 20344
spec 19482 19839 19483
spec 20345 1631 20346
refl 20339
law 20348
subst 20342 20338 20229 20347 20349
+ 17 19885
+ 9934 25
= 20351 20352
spec 19482 10014 19483
spec 20353 20315 20354
subst 20337 20339 20230 20350 20355
refl 20333
law 20357
subst 20336 20332 20230 20356 20358
+ 17 19878
+ 19857 25
= 20360 20361
spec 19482 19837 19483
spec 20362 20316 20363
subst 20331 20333 20231 20359 20364
refl 20327
law 20366
subst 20330 20326 20231 20365 20367
+ 17 19871
+ 9469 25
= 20369 20370
spec 19482 64 19483
spec 20371 20317 20372
subst 20325 20327 20232 20368 20373
+ 1631 20309
+ 5 20375
+ 5785 20312
+ 17 20377
= 20378 25
= 20377 1
+ 1631 20308
+ 64 20381
+ 5785 20311
+ 9469 20383
= 20384 19871
= 20383 1
+ 1631 20013
+ 19837 20387
+ 5785 20015
+ 19857 20389
= 20390 19878
= 20389 1
+ 1631 19839
+ 10014 20393
+ 5785 19859
+ 9934 20395
= 20396 19885
spec 19909 19839 19910
refl 20394
law 20399
subst 20397 20393 20315 20398 20400
+ 5785 19885
+ 9934 19907
= 20402 20403
+ 9726 8
+ 9726 1
+ 5 20406
= 20405 20407
all 20408
spec 34 1631 2324
spec 20409 10014 20410
spec 20404 19839 20411
subst 20392 20394 20316 20401 20412
refl 20388
law 20414
subst 20391 20387 20316 20413 20415
+ 5785 19878
+ 19857 19907
= 20417 20418
spec 20409 19837 20410
spec 20419 20013 20420
subst 20386 20388 20317 20416 20421
refl 20382
law 20423
subst 20385 20381 20317 20422 20424
+ 5785 19871
+ 9469 19907
= 20426 20427
spec 20409 64 20410
spec 20428 20308 20429
subst 20380 20382 20318 20425 20430
refl 20376
law 20432
subst 20379 20375 20318 20431 20433
+ 20234 1
+ 17 19907
= 20435 20436
spec 19162 1631 19163
spec 20437 20309 20438
subst 20314 20376 20319 20434 20439
subst 20314 20319 20232 20374 20440
* 51 19895
* 20301 19895
+ 20442 20443
* 51 20234
* 20304 20234
+ 20445 20446
= 20447 1
+ 19895 20443
+ 20234 20446
= 20450 20435
= 20446 1
+ 19837 19839
+ 20188 20453
+ 19857 19859
+ 20190 20455
= 20456 1
+ 10014 20453
+ 64 20458
+ 9934 20455
+ 9469 20460
= 20461 19871
+ 9934 19878
+ 19857 19885
= 20463 20464
+ 19945 1
+ 5 20466
= 19948 20467
all 20468
spec 34 10014 2324
spec 20469 19837 20470
spec 20465 19839 20471
refl 20459
law 20473
subst 20462 20458 20308 20472 20474
spec 20193 20453 20194
subst 20457 20459 20309 20475 20476
* 1788 19895
+ 20198 20478
* 5 20234
* 2814 20234
+ 20480 20481
= 20482 1
+ 20188 20478
+ 20190 20481
= 20485 20191
= 20481 1
* 1788 5
* 1788 1631
+ 20488 20489
* 2814 17
* 2814 5785
+ 20491 20492
= 20493 1
+ 19837 20489
+ 19857 20492
= 20496 19878
= 20492 1
* 127 1631
* 1 20499
* 142 5785
* 5 20501
= 20502 59
= 20501 1
* 436 127
* 1490 142
= 20506 3295
refl 20505
law 20508
subst 20507 436 1631 5113 20509
= 1 20506
* 142 341
= 10001 20512
spec 6879 17 6880
spec 20513 127 20514
subst 20511 20505 20499 20515 20509
subst 20504 20505 20066 20510 20516
subst 20504 20066 19838 20071 20517
refl 20500
law 20519
subst 20503 20499 19838 20518 20520
spec 6863 1631 6865
subst 20498 20500 19839 20521 20522
refl 20495
law 20524
subst 20497 20489 19839 20523 20525
+ 1 20492
= 20493 20527
= 20491 1
* 1 163
* 5 161
= 20531 59
refl 20530
law 20533
subst 20532 163 1866 7898 20534
spec 6863 5 6865
subst 20529 20530 19837 20535 20536
refl 20490
law 20538
subst 20528 20488 19837 20537 20539
subst 20494 20495 20453 20526 20540
* 2814 25
+ 20491 6861
= 20542 20543
* 1621 8
* 1621 5
* 1621 1
+ 20546 20547
= 20545 20548
all 20549
spec 74 1788 2324
spec 20550 5 20551
spec 20544 1631 20552
subst 20487 20490 20453 20541 20553
refl 20484
law 20555
subst 20486 20478 20453 20554 20556
+ 1 20481
= 20482 20558
refl 20479
law 20560
subst 20559 20198 20188 20203 20561
subst 20483 20484 20454 20557 20562
* 20304 1
+ 59 6861
= 20564 20565
spec 79 1788 19325
spec 20566 19895 20567
subst 20452 20479 20454 20563 20568
subst 20452 20454 20309 20477 20569
refl 20449
law 20571
subst 20451 20443 20309 20570 20572
+ 1 20446
= 20447 20574
= 20445 1
* 51 1631
+ 248 20577
* 51 5785
+ 4840 20579
= 20580 1
+ 5 20577
+ 17 20579
= 20583 25
spec 56 1631 2324
refl 20582
law 20586
subst 20584 20577 1631 20585 20587
+ 1 20579
= 20580 20589
refl 20578
law 20591
subst 20590 248 5 4869 20592
subst 20581 20582 19895 20588 20593
* 51 25
+ 4840 55
= 20595 20596
spec 13611 5 13612
spec 20597 1631 20598
subst 20576 20578 19895 20594 20599
refl 20444
law 20601
subst 20575 20442 19895 20600 20602
subst 20448 20449 20310 20573 20603
* 20305 1
+ 55 20564
= 20605 20606
spec 13631 20301 13632
spec 20607 19895 20608
subst 20307 20444 20310 20604 20609
subst 20307 20310 20232 20441 20610
* 20302 532
* 20305 1491
= 20613 20605
refl 20612
law 20615
subst 20614 532 19895 20210 20616
* 1 1491
= 19834 20618
= 753 1
+ 20301 51
+ 20304 51
= 20622 1
+ 51 1788
+ 1 20624
+ 5 319
= 20626 13580
spec 34 1 2324
spec 33 51 20628
spec 20627 1788 20629
+ 1788 51
+ 1 20631
+ 2814 51
+ 5 20633
= 20634 8
+ 1 2814
= 5161 20636
spec 15 1788 2324
spec 20637 51 20638
refl 20632
law 20640
subst 20635 20631 20624 20639 20641
+ 20304 1
+ 5 5161
= 20643 20644
spec 22 1788 19204
spec 20645 51 20646
subst 20623 20632 20625 20642 20647
subst 20623 20625 20302 20630 20648
s 20301
= 1 20622
+ 20301 0
s 20652
+ 20304 0
s 20654
= 20655 208
add0 20301
law 20657
refl 20653
law 20659
subst 20656 20652 20301 20658 20660
addS 20301 0
law 20662
subst 20623 20653 20650 20661 20663
refl 20621
law 20665
subst 20651 20621 20650 20664 20666
= 753 208
= 655 1
* 3447 1
* 6958 5
= 20671 1
+ 55 341
+ 248 1394
= 20674 1
+ 1 341
+ 5 1394
= 20677 8
refl 20676
law 20679
subst 20678 341 1788 6868 20680
+ 1 1394
= 20674 20682
refl 20673
law 20684
subst 20683 55 1 5784 20685
subst 20675 20676 20301 20681 20686
spec 14769 1 14770
subst 20672 20673 20301 20687 20688
= 655 64
refl 391
law 20691
subst 20690 386 3447 14790 20692
subst 20669 20670 20301 20689 20693
refl 531
law 20695
subst 20668 391 20301 20694 20696
subst 20620 20650 20621 20667 20697
subst 20620 20621 20302 20649 20698
refl 533
law 20700
subst 20619 531 20302 20699 20701
subst 20300 20612 20303 20617 20702
subst 20300 20303 20232 20611 20703
refl 534
law 20705
subst 20299 533 20232 20704 20706
subst 19836 20233 19845 20298 20707
subst 19836 19845 538 20228 20708
gen 20709
gen 20710
gen 20711
gen 20712
mp 543 19833 20713
intro 20714
imp 510 18667
all 20716
imp 20717 89
all 20718
imp 20719 89
imp 219 20720
all 20721
spec 20721 1 2324
mp 107 20723 5546
intro 20724
imp 390 18667
all 20726
imp 20727 89
all 20728
imp 20729 89
imp 466 20730
imp 20721 20731
all 20732
imp 13346 521
all 20734
imp 20735 89
all 20736
imp 20737 89
imp 112 20738
ind 20721
s 11102
* 20741 1
* 268 0
s 20743
= 20742 20744
imp 20745 89
all 20746
imp 20747 89
imp 13346 20748
all 20749
spec 20736 0 2324
mp 20750 20751 13361
intro 20752
intro 20753
mp 20739 20740 20754
spec 17909 5 17910
mp 117 20756 17912
mp 466 20757 2324
mp 219 2324 20758
* 17419 17
s 20760
= 18677 20761
imp 20762 89
all 20763
imp 20764 89
imp 10207 20765
all 20766
imp 20767 89
all 20768
imp 20769 89
* 471 5
= 20771 18837
imp 20772 89
all 20773
imp 20774 89
imp 20775 89
all 20776
* 601 5
= 20778 18848
imp 20779 89
all 20780
imp 20781 89
imp 20782 89
all 20783
imp 20784 89
imp 1458 20785
imp 4725 20786
imp 17417 20787
imp 4910 20788
imp 4269 4397
imp 332 20790
all 20791
* 772 5
s 18873
= 20793 20794
imp 20795 89
all 20796
imp 20797 89
imp 20798 89
all 20799
imp 20800 89
imp 466 20801
imp 5916 20802
imp 20792 20803
imp 10285 20804
all 20805
imp 451 8385
imp 332 20807
all 20808
* 805 5
* 16745 1
s 20811
= 20810 20812
imp 20813 89
all 20814
imp 20815 89
imp 20816 89
all 20817
imp 20818 89
imp 466 20819
imp 462 20820
imp 20809 20821
imp 10323 20822
all 20823
all 20824
spec 487 127 2324
spec 20825 17 20826
spec 20806 17 20827
spec 20789 5 20828
mp 447 20829 2324
mp 458 20830 2324
mp 4721 20831 4764
mp 827 20832 2324
* 18978 17
s 20834
= 19006 20835
imp 20836 89
all 20837
imp 20838 89
imp 13215 20839
all 20840
imp 20841 89
all 20842
imp 20843 89
= 7 876
imp 20845 89
all 20846
imp 20847 89
* 17664 1
* 17695 17
s 20850
= 20849 20851
imp 20852 89
all 20853
imp 20854 89
imp 20848 20855
all 20856
imp 20857 89
all 20858
imp 20859 89
* 142 20835
+ 20861 17
* 18978 20862
s 20863
= 19006 20864
imp 20865 89
all 20866
imp 20867 89
imp 13215 20868
all 20869
* 17 18837
+ 20871 1
spec 20858 20872 2324
* 805 1
= 20874 5
imp 20875 89
all 20876
imp 20877 89
s 19082
* 18726 20879
* 127 20879
+ 20881 5
* 17419 20882
s 20883
= 1 20864
* 18978 1
s 20886
* 142 20887
+ 20888 1
* 18978 20889
s 20890
* 18980 20887
= 20891 20892
* 17695 1
s 20894
* 5 20895
+ 20896 1
* 17695 20897
s 20898
* 17695 5
s 20900
* 20901 20895
= 20899 20902
all 20903
spec 498 17419 2324
spec 20904 127 20905
spec 20893 5 20906
refl 20884
law 20908
subst 20885 20884 20880 20907 20909
imp 2867 89
* 18980 20835
= 19006 20912
imp 20913 89
all 20914
imp 20915 89
* 17695 282
s 20917
= 20874 20918
imp 20919 89
all 20920
imp 20921 89
* 20918 5
= 20874 20923
imp 20924 89
all 20925
imp 20926 89
imp 20922 20927
= 18930 17
imp 20929 89
all 20930
imp 20931 89
= 18930 69
imp 20933 89
all 20934
imp 20935 89
imp 20932 20936
all 20937
* 208 599
s 20939
spec 352 20940 2324
spec 20938 18726 20941
spec 20928 20879 20942
= 20849 20918
imp 20944 89
all 20945
imp 20946 89
imp 10653 20947
spec 20948 1 2324
spec 224 142 15328
spec 354 142 10208
mp 13215 20951 2324
mp 2347 20950 20952
mp 20911 20953 2324
mp 1499 20949 20954
mp 19010 20943 20955
mp 20916 2324 20956
intro 20957
* 17695 127
s 20959
* 20918 20960
= 20849 20961
imp 20962 89
all 20963
imp 20964 89
subst 1000 1 142 2324 3265
* 876 777
s 20967
* 20968 1
= 20969 5
imp 20970 89
all 20971
imp 20972 89
* 20879 18726
= 1 20912
* 18980 1
* 1 18980
= 20976 20977
spec 66 18726 2324
spec 20978 20879 20979
refl 20880
law 20981
subst 20975 20880 20974 20980 20982
* 16715 1
= 20984 20835
imp 20985 89
all 20986
imp 20987 89
= 20969 20960
imp 20989 89
all 20990
imp 20991 89
* 20960 5
= 20969 20993
imp 20994 89
all 20995
imp 20996 89
imp 20992 20997
* 1830 810
s 20999
* 21000 1
= 21001 17
imp 21002 89
all 21003
imp 21004 89
= 21001 69
imp 21006 89
all 21007
imp 21008 89
imp 21005 21009
all 21010
spec 352 16686 2324
spec 21011 20879 21012
spec 20998 18726 21013
* 16686 17
= 21015 20879
spec 20986 17 2324
mp 21016 21017 2324
intro 21018
mp 20988 21014 21019
subst 20973 20974 20880 20983 21020
subst 20965 142 1 20966 21021
mp 20916 2324 21022
intro 21023
mp 20911 20958 21024
intro 21025
dne 21026
subst 20878 20880 20884 20910 21027
intro 21028
gen 21029
mp 20870 20873 21030
intro 21031
mp 20860 2324 21032
intro 21033
gen 21034
mp 20774 2324 21035
intro 21036
dne 21037
mp 20844 2324 21038
intro 21039
gen 21040
mp 20777 20833 21041
intro 21042
dne 21043
mp 20770 2324 21044
intro 21045
gen 21046
mp 20719 20759 21047
intro 21048
dne 21049
intro 21050
intro 21051
gen 21052
mp 20733 20755 21053
mp 20722 20725 21054
intro 21055
intro 21056
gen 21057
gen 21058
mp 530 20715 21059
intro 21060
* 17 14570
+ 21062 5
* 127 21063
s 21064
= 21065 1
* 5 1163
* 1 21067
+ 7867 9469
+ 21068 21069
+ 51 21070
s 436
* 21072 14570
= 1 21073
= 21073 1
+ 51 9469
+ 51 7867
* 21076 21077
+ 51 1631
* 21079 14604
= 21080 1
+ 21068 9469
+ 21077 21082
* 5 19838
+ 21084 1631
+ 14604 21085
= 21086 1
+ 7867 21082
+ 51 21088
+ 1866 21085
+ 51 21090
= 21091 319
+ 21084 1
+ 1866 21093
+ 1866 1
+ 21084 21095
= 21094 21096
+ 1626 8
+ 5 14608
= 21098 21099
all 21100
spec 34 7867 2324
spec 21101 21068 21102
spec 21097 9469 21103
refl 21089
law 21105
subst 21092 21088 21070 21104 21106
+ 14604 1
+ 51 21095
= 21108 21109
spec 13582 7867 13583
spec 21110 21082 21111
subst 21087 21089 21071 21107 21112
* 51 21077
* 9469 21077
+ 21114 21115
* 51 14604
* 1631 14604
+ 21117 21118
= 21119 1
+ 21077 21115
+ 14604 21118
= 21122 21108
= 21118 1
+ 9469 21068
+ 1631 1
+ 1 1631
= 21126 21127
spec 15 9469 2324
spec 21128 21068 21129
* 9469 7867
+ 20129 21131
* 1631 51
* 1631 1866
+ 21133 21134
= 21135 1
+ 9469 21131
+ 1631 21134
= 21138 21126
= 21134 1
* 1 1163
* 5 21141
* 5 14010
* 17 21143
= 21144 1
* 64 1163
spec 20138 1163 20139
* 59 1163
* 69 14010
* 1 14010
= 21149 21150
refl 21148
law 21152
subst 21151 59 64 9387 21153
= 1 21149
spec 7891 1 7892
spec 84 1163 21156
subst 21155 21148 21142 21157 21153
subst 21145 21148 21146 21154 21158
subst 21145 21146 21068 21147 21159
* 17 7867
* 5 21161
* 127 1866
* 17 21163
= 21164 70
= 21163 1
* 7867 17
spec 10050 17 10051
* 70 17
* 163 127
= 21170 1788
refl 21169
law 21172
subst 21171 70 7867 9586 21173
= 1 21170
spec 7890 17 10061
subst 21175 21169 21161 21176 21173
subst 21166 21169 21167 21174 21177
subst 21166 21167 21141 21168 21178
refl 21162
law 21180
subst 21165 21161 21141 21179 21181
spec 11998 7867 11999
subst 21140 21162 21142 21182 21183
subst 21140 21142 21068 21160 21184
refl 21137
law 21186
subst 21139 21131 21068 21185 21187
+ 1 21134
= 21135 21189
spec 53 9469 2324
refl 21132
law 21192
subst 21190 20129 9469 21191 21193
subst 21136 21137 21125 21188 21194
* 1631 319
+ 21133 10043
= 21196 21197
* 5785 8
+ 9936 10071
= 21199 21200
all 21201
spec 74 9469 2324
spec 21202 51 21203
spec 21198 7867 21204
subst 21124 21132 21125 21195 21205
subst 21124 21125 21082 21130 21206
refl 21121
law 21208
subst 21123 21115 21082 21207 21209
+ 1 21118
= 21119 21211
= 21117 1
* 51 7867
+ 1054 21214
* 51 1866
+ 1054 21216
= 21217 1
+ 51 21214
+ 51 21216
= 21220 319
spec 56 7867 2324
refl 21219
law 21223
subst 21221 21214 7867 21222 21224
+ 1 21216
= 21217 21226
refl 21215
law 21228
subst 21227 1054 51 4007 21229
subst 21218 21219 21077 21225 21230
spec 13607 7867 13613
subst 21213 21215 21077 21231 21232
refl 21116
law 21234
subst 21212 21114 21077 21233 21235
subst 21120 21121 21083 21210 21236
* 21079 1
+ 55 10043
= 21238 21239
spec 13631 9469 13632
spec 21240 21077 21241
subst 21081 21116 21083 21237 21242
subst 21081 21083 21071 21113 21243
* 21076 489
* 21079 14570
= 21246 21238
= 14570 1
+ 7867 51
+ 1 1866
= 21095 21250
spec 15 7867 2324
spec 21251 51 21252
s 7867
= 1 14607
= 14607 1
+ 7867 0
s 21257
= 14624 208
add0 7867
law 21260
refl 21258
law 21262
subst 21259 21257 7867 21261 21263
addS 7867 0
law 21265
subst 21256 21258 21254 21264 21266
refl 21249
law 21268
subst 21255 21249 21254 21267 21269
= 14570 208
refl 489
law 21272
subst 21271 70 7867 9586 21273
subst 21248 21254 21249 21270 21274
subst 21248 21249 21077 21253 21275
refl 21245
law 21277
subst 21247 489 21077 21276 21278
* 1 14570
= 21073 21280
= 21072 1
+ 9469 51
spec 21128 51 21129
s 9469
+ 1631 51
= 1 21286
= 21286 1
+ 9469 0
s 21289
+ 1631 0
s 21291
= 21292 208
add0 9469
law 21294
refl 21290
law 21296
subst 21293 21289 9469 21295 21297
addS 9469 0
law 21299
subst 21288 21290 21285 21298 21300
refl 21283
law 21302
subst 21287 21283 21285 21301 21303
= 21072 208
refl 494
law 21306
subst 21305 69 9469 9472 21307
subst 21282 21285 21283 21304 21308
subst 21282 21283 21076 21284 21309
refl 495
law 21311
subst 21281 494 21076 21310 21312
subst 21075 21245 21078 21279 21313
subst 21075 21078 21071 21244 21314
subst 21074 495 21071 21315 21312
+ 21070 51
+ 1866 1631
+ 21084 21318
+ 21319 51
= 21320 1
+ 51 21069
+ 21068 21322
+ 21084 319
+ 51 21093
= 21324 21325
* 17 19858
+ 21327 8
+ 21327 1
+ 5 21329
= 21328 21330
all 21331
spec 34 21068 2324
spec 21332 51 21333
spec 21326 21069 21334
+ 21069 51
+ 21068 21336
+ 21318 51
+ 21084 21338
= 21339 21093
= 21338 1
+ 7867 21076
+ 1866 319
= 21343 21109
spec 21101 51 21102
spec 21344 9469 21345
+ 7867 21283
+ 1866 21286
= 21348 21095
refl 21347
law 21350
subst 21349 21283 21076 21284 21351
+ 21318 1
+ 1866 21126
= 21353 21354
+ 1626 5
+ 21356 1
= 21357 21098
all 21358
spec 23 7867 2324
spec 21359 9469 21360
spec 21355 51 21361
subst 21341 21347 21342 21352 21362
subst 21341 21342 21322 21346 21363
refl 21337
law 21365
subst 21340 21336 21322 21364 21366
+ 21319 1
+ 21084 21353
= 21368 21369
+ 21327 5
+ 21371 1
= 21372 21328
all 21373
spec 23 21068 2324
spec 21374 21069 21375
spec 21370 51 21376
subst 21321 21337 21323 21367 21377
subst 21321 21323 21071 21335 21378
s 21070
= 1 21320
+ 21070 0
s 21382
+ 21319 0
s 21384
= 21385 208
add0 21070
law 21387
refl 21383
law 21389
subst 21386 21382 21070 21388 21390
addS 21070 0
law 21392
subst 21321 21383 21380 21391 21393
refl 21317
law 21395
subst 21381 21317 21380 21394 21396
= 21065 208
= 21064 1
* 1 9469
+ 21400 5
+ 1 21401
* 17 21402
* 5 1631
+ 21404 17
+ 5 21405
* 127 21406
= 21407 1
* 17 21401
+ 70 21409
* 127 21405
+ 163 21411
= 21412 1
+ 7867 21409
+ 1866 21411
= 21415 21095
= 21411 1
* 17 21400
+ 21418 69
* 127 21404
+ 21420 436
= 21421 1
+ 21068 69
+ 21084 436
= 21424 21093
refl 21423
law 21426
subst 21425 69 9469 9472 21427
+ 1 436
= 21421 21429
= 21420 1
* 17 9469
* 1 21432
* 5 20499
= 21434 59
= 20499 1
* 9469 17
spec 11998 17 11999
* 69 17
= 20505 1788
refl 21439
law 21441
subst 21440 69 9469 9472 21442
= 1 20505
spec 12008 17 12009
subst 21444 21439 21432 21445 21442
subst 21436 21439 21437 21443 21446
subst 21436 21437 21067 21438 21447
refl 21433
law 21449
subst 21435 21432 21067 21448 21450
* 7867 9469
spec 10050 9469 10051
* 70 9469
* 163 1631
= 21455 10014
refl 21454
law 21457
subst 21456 70 7867 9586 21458
= 1 21455
spec 7890 9469 10061
subst 21460 21454 21418 21461 21458
subst 21431 21454 21452 21459 21462
subst 21431 21452 21433 21453 21463
subst 21431 21433 21068 21451 21464
refl 21419
law 21466
subst 21430 21418 21068 21465 21467
subst 21422 21423 21082 21428 21468
+ 21404 1
* 127 21470
+ 21420 341
= 21471 21472
spec 20044 21400 20045
spec 21473 5 21474
subst 21417 21419 21082 21469 21475
refl 21414
law 21477
subst 21416 21409 21082 21476 21478
+ 1 21411
= 21412 21480
refl 21410
law 21482
subst 21481 70 7867 9586 21483
subst 21413 21414 21088 21479 21484
spec 20044 1 20045
spec 19268 21401 21486
subst 21408 21410 21088 21485 21487
subst 21408 21088 21070 21104 21488
= 21064 341
= 21063 1
+ 21401 1
+ 21405 5
= 21493 1
+ 21400 13
+ 21404 8
+ 5 21470
= 21496 21497
* 17 5785
+ 21499 8
+ 21499 1
+ 5 21501
= 21500 21502
all 21503
spec 34 21400 2324
spec 21504 1 21505
spec 21498 5 21506
+ 21400 8
+ 21404 18
= 21509 21470
refl 21508
law 21511
subst 21510 8 13 12689 21512
+ 21405 1
+ 21404 25
= 21514 21515
+ 21499 5
+ 21517 1
= 21518 21500
all 21519
spec 23 21400 2324
spec 21520 5 21521
spec 21516 1 21522
subst 21494 21508 21495 21513 21523
subst 21494 21495 21402 21507 21524
= 21063 13
= 21062 1
* 5 21077
* 17 14604
= 21529 1
+ 5 21400
spec 5728 21400 5729
* 5 7867
+ 2233 21533
* 17 1866
+ 4679 21535
= 21536 1
+ 5 21533
+ 17 21535
= 21539 25
= 21535 1
* 64 17
spec 20138 17 20139
* 59 17
* 69 127
= 21545 1788
refl 21544
law 21547
subst 21546 59 64 9387 21548
= 1 21545
spec 84 17 21156
subst 21550 21544 21533 21551 21548
subst 21541 21544 21542 21549 21552
subst 21541 21542 21400 21543 21553
refl 21538
law 21555
subst 21540 21533 21400 21554 21556
+ 1 21535
= 21536 21558
refl 21534
law 21560
subst 21559 2233 5 6686 21561
subst 21537 21538 21531 21557 21562
spec 19284 7867 19285
subst 21530 21534 21531 21563 21564
subst 21530 21531 21401 21532 21565
= 21062 70
refl 490
law 21568
subst 21567 489 21077 21276 21569
subst 21527 21528 21401 21566 21570
refl 491
law 21572
subst 21526 490 21401 21571 21573
subst 21491 21492 21402 21525 21574
refl 492
law 21576
subst 21490 491 21402 21575 21577
subst 21399 21403 21070 21489 21578
refl 493
law 21580
subst 21398 492 21070 21579 21581
subst 21066 21380 21317 21397 21582
subst 21066 21317 21071 21379 21583
subst 21066 21071 495 21316 21584
gen 21585
gen 21586
gen 21587
mp 499 21061 21588
intro 21589
* 16073 5
* 16686 1
s 21592
= 21591 21593
imp 21594 89
all 21595
imp 21596 89
imp 21597 89
all 21598
imp 21599 89
= 58 282
imp 21601 89
all 21602
spec 17416 208 2324
spec 323 1 2324
mp 323 21604 21605
spec 10215 127 10224
+ 208 5
= 21608 17
spec 508 5 2324
+ 6 17
= 21611 1
+ 51 13
+ 183 5
= 1 21614
= 21614 1
+ 3445 5
= 21617 1
+ 51 18
= 21619 319
refl 13580
law 21621
subst 21620 8 13 12689 21622
+ 3445 1
+ 51 25
= 21624 21625
spec 13582 5 13583
spec 21626 1 21627
subst 21618 13580 21613 21623 21628
= 21614 13
refl 7
law 21631
subst 21630 6 5722 5747 21632
subst 21616 13579 21613 21629 21633
subst 21615 7 21613 21634 21632
+ 319 5
spec 13581 5 15070
= 21611 42
refl 21608
law 21639
subst 21638 208 319 14472 21640
subst 21612 21636 21613 21637 21641
subst 21612 21613 7 21635 21642
subst 21612 7 17 2324 21643
mp 21609 21610 21644
intro 21645
mp 510 21607 21646
mp 14073 21647 2324
mp 1458 21606 21648
* 17554 5
s 20984
= 21650 21651
imp 21652 89
all 21653
imp 21654 89
imp 21655 89
all 21656
imp 21657 89
* 16073 1
* 16072 16072
* 16072 21660
s 21661
= 21659 21662
imp 21663 89
all 21664
= 319 16072
imp 21666 89
all 21667
imp 21668 89
spec 434 467 2324
= 319 655
imp 21671 89
all 21672
imp 21673 89
imp 332 21674
imp 11053 21675
spec 339 183 2324
spec 21676 282 21677
mp 11049 21678 18816
mp 10285 21679 2324
mp 21669 21670 21680
* 650 777
s 21682
* 21683 5
s 20969
= 21684 21685
imp 21686 89
all 21687
imp 21688 89
imp 21689 89
all 21690
imp 21691 89
* 648 17553
* 14309 21693
+ 21694 5
* 17554 21695
= 21696 21651
imp 21697 89
all 21698
imp 21699 89
* 386 16072
* 2132 21701
+ 21702 1
spec 21690 21703 2324
* 16073 21703
* 16686 21702
s 21706
= 21705 21707
spec 21698 21702 2324
= 21696 1
* 16073 21702
+ 21711 21659
* 17554 21694
+ 21713 21650
= 21714 1
+ 21711 21662
* 17553 17553
* 17553 21717
s 21718
+ 21713 21719
= 21720 1
* 600 21702
s 21722
+ 21711 21723
* 16624 21694
s 21725
+ 21713 21726
= 21727 1
+ 16073 600
* 21729 21702
s 21730
+ 17554 16624
* 21732 21694
s 21733
* 1 21694
s 21735
= 21734 21736
= 1 16715
= 16715 1
+ 386 183
* 21740 599
s 21741
+ 648 386
* 21743 606
s 21744
= 21745 1
+ 16072 600
s 21747
= 1 21732
+ 17554 1
+ 17553 1
s 21751
= 21750 21752
spec 11 16072 2324
spec 21753 600 21754
refl 21729
law 21756
subst 21749 21729 21748 21755 21757
= 21745 208
* 21743 1
+ 658 391
= 21760 21761
+ 650 5
* 21763 1
+ 18128 59
= 21764 21765
all 21766
spec 80 386 2324
spec 21767 183 21768
spec 21762 599 21769
refl 21742
law 21771
subst 21759 21741 21747 21770 21772
subst 21746 21748 21729 21758 21773
s 6759
= 16715 21775
+ 386 17
s 21777
= 1 21743
addS 386 17
law 21780
refl 21740
law 21782
subst 21779 21740 21778 21781 21783
= 650 208
+ 648 127
= 1 21786
refl 21777
law 21788
subst 21787 21777 142 2324 21789
refl 648
law 21791
subst 21785 142 21777 21790 21792
subst 19412 21778 21740 21784 21793
refl 16686
law 21795
subst 21776 648 21740 21794 21796
subst 21739 21742 21729 21774 21797
subst 21738 16686 21729 21798 21796
refl 21731
law 21800
subst 21737 21729 16686 21799 21801
+ 21711 21722
s 21803
+ 21713 21725
s 21805
= 21806 208
= 1 21733
* 21732 1
* 17554 1
* 16624 1
+ 21810 21811
= 21809 21812
+ 21683 5
* 21814 1
* 21683 1
+ 21816 59
= 21815 21817
all 21818
spec 80 16073 2324
spec 21819 600 21820
spec 21813 21702 21821
refl 21730
law 21823
subst 21808 21730 21803 21822 21824
refl 21804
law 21826
subst 21807 21803 21730 21825 21827
addS 21711 21722
law 21829
subst 21728 21804 21731 21828 21830
subst 21728 21731 21707 21802 21831
+ 21713 208
= 21720 21833
= 1 21725
= 21725 1
* 183 2132
* 599 21701
* 21837 21838
* 606 21693
* 1 21840
= 21841 21718
* 386 14309
= 1 21843
= 21843 1
* 386 11114
* 648 14300
= 21847 658
refl 21846
law 21849
subst 21848 11114 599 2324 21850
+ 21404 1866
+ 9469 21852
+ 5 21853
= 1 21847
= 21847 1
+ 5 9469
* 3447 21857
* 6958 19840
= 21859 1
+ 21857 21852
+ 19840 1
+ 17 21126
= 21862 21863
spec 19162 9469 19163
spec 21864 21852 21865
* 51 21857
* 127 21857
+ 21867 21868
* 51 19840
* 142 19840
+ 21870 21871
= 21872 1
+ 21857 21868
+ 19840 21871
= 21875 21862
= 21871 1
+ 1866 21404
spec 14610 21404 14611
* 127 9469
+ 163 21880
* 142 1631
+ 161 21882
= 21883 1
+ 1866 21880
+ 1626 21882
= 21886 14608
= 21882 1
* 5 436
* 17 1490
= 21890 70
refl 21889
law 21892
subst 21891 436 1631 5113 21893
* 1866 17
spec 7887 17 7893
* 163 17
* 161 127
= 21898 1788
refl 21897
law 21900
subst 21899 163 1866 7898 21901
= 1 21898
spec 7904 17 7905
subst 21903 21897 21880 21904 21901
subst 21888 21897 21895 21902 21905
subst 21888 21895 21889 21896 21906
subst 21888 21889 21404 21894 21907
refl 21885
law 21909
subst 21887 21880 21404 21908 21910
+ 1 21882
= 21883 21912
refl 21881
law 21914
subst 21913 163 1866 7898 21915
subst 21884 21885 21878 21911 21916
* 142 25
+ 161 1396
= 21918 21919
spec 5147 5 5148
spec 21920 9469 21921
subst 21877 21881 21878 21917 21922
subst 21877 21878 21852 21879 21923
refl 21874
law 21925
subst 21876 21868 21852 21924 21926
+ 1 21871
= 21872 21928
= 21870 1
* 51 9469
+ 248 21931
+ 4840 20577
= 21933 1
+ 5 21931
+ 17 20577
= 21936 25
spec 56 9469 2324
refl 21935
law 21939
subst 21937 21931 9469 21938 21940
+ 1 20577
= 21933 21942
refl 21932
law 21944
subst 21943 248 5 4869 21945
subst 21934 21935 21857 21941 21946
spec 20597 9469 20598
subst 21930 21932 21857 21947 21948
refl 21869
law 21950
subst 21929 21867 21857 21949 21951
subst 21873 21874 21861 21927 21952
spec 14769 21857 14770
subst 21860 21869 21861 21953 21954
subst 21860 21861 21854 21866 21955
* 3447 11114
* 6958 14300
= 21958 14767
= 14300 1
* 3445 5
* 3447 17
= 21962 1
+ 248 69
+ 4840 436
= 21965 1
+ 5 69
+ 17 436
= 21968 25
refl 21967
law 21970
subst 21969 69 9469 9472 21971
= 21965 21429
refl 21964
law 21974
subst 21973 248 5 4869 21975
subst 21966 21967 21857 21972 21976
= 20670 20673
spec 13631 17 13632
spec 21978 5 21979
subst 21963 21964 21857 21977 21980
= 14300 7867
refl 11114
law 21983
subst 21982 183 3445 3517 21984
subst 21960 21961 21857 21981 21985
refl 21957
law 21987
subst 21959 11114 21857 21986 21988
* 1 14300
= 21847 21990
subst 21991 386 3447 14790 21850
subst 21856 21957 21858 21989 21992
subst 21856 21858 21854 21956 21993
subst 21855 21846 21854 21994 21850
* 3445 14746
+ 17 1626
* 3447 21997
= 21998 1
+ 9469 21404
+ 14746 22000
+ 1631 21499
+ 21997 22002
= 22003 1
+ 1866 22000
+ 5 22005
+ 1626 22002
+ 17 22007
= 22008 25
= 22007 1
+ 9469 21878
+ 1626 21499
+ 1631 22012
= 22013 21126
refl 22011
law 22015
subst 22014 21878 21852 21879 22016
+ 1626 21126
+ 1631 14608
= 22018 22019
+ 884 8
+ 884 1
+ 5 22022
= 22021 22023
all 22024
spec 34 1866 2324
spec 22025 9469 22026
spec 22020 21404 22027
subst 22010 22011 21853 22017 22028
refl 22006
law 22030
subst 22009 22005 21853 22029 22031
+ 21997 1
+ 17 14608
= 22033 22034
spec 19162 1866 19163
spec 22035 22000 22036
subst 22004 22006 21854 22032 22037
* 51 14746
* 17 14746
+ 22039 22040
* 51 21997
* 127 21997
+ 22042 22043
= 22044 1
+ 14746 22040
+ 21997 22043
= 22047 22033
= 22043 1
+ 69 21535
* 127 1626
+ 436 22051
= 22052 1
+ 9469 21535
+ 1631 22051
= 22055 21126
= 22051 1
* 9469 127
spec 11998 127 11999
* 436 142
= 22060 3295
refl 21545
law 22062
subst 22061 69 9469 9472 22063
= 1 22060
spec 12008 127 12009
subst 22065 21545 21535 22066 22063
subst 22057 21545 22058 22064 22067
subst 22057 22058 21404 22059 22068
refl 22054
law 22070
subst 22056 21535 21404 22069 22071
+ 1 22051
= 22052 22073
refl 22050
law 22075
subst 22074 69 9469 9472 22076
subst 22053 22054 22000 22072 22077
* 127 25
+ 436 341
= 22079 22080
spec 20044 5 20045
spec 22081 1866 22082
subst 22049 22050 22000 22078 22083
refl 22046
law 22085
subst 22048 22040 22000 22084 22086
+ 1 22043
= 22044 22088
= 22042 1
+ 248 21216
* 51 1626
+ 4840 22092
= 22093 1
+ 5 21216
+ 17 22092
= 22096 25
spec 56 1866 2324
refl 22095
law 22099
subst 22097 21216 1866 22098 22100
+ 1 22092
= 22093 22102
refl 22091
law 22104
subst 22103 248 5 4869 22105
subst 22094 22095 14746 22101 22106
spec 20597 1866 20598
subst 22090 22091 14746 22107 22108
refl 22041
law 22110
subst 22089 22039 14746 22109 22111
subst 22045 22046 22001 22087 22112
spec 21978 14746 21979
subst 21999 22041 22001 22113 22114
subst 21999 22001 21854 22038 22115
* 3445 2132
* 3447 14309
= 22118 20670
refl 22117
law 22120
subst 22119 2132 14746 14794 22121
* 1 14309
= 21843 22123
refl 21837
law 22125
subst 22124 183 3445 3517 22126
subst 21845 22117 21996 22122 22127
subst 21845 21996 21854 22116 22128
subst 21845 21854 21846 21995 22129
subst 21845 21846 16072 21851 22130
subst 21844 21837 16072 22131 22126
* 17553 1
= 22133 21718
= 1 21840
= 21840 1
* 599 386
* 22137 16072
* 606 648
* 22139 17553
* 1 17553
= 22140 22141
spec 11878 386 11879
refl 22138
law 22144
subst 22142 22137 16072 22143 22145
= 1 22140
* 22139 1
* 606 658
= 22148 22149
spec 11904 386 11905
spec 22150 16072 22151
subst 22147 22138 21838 22152 22145
subst 22136 22138 21660 22146 22153
refl 21838
law 22155
subst 22135 21838 21660 22154 22156
refl 21661
law 22158
subst 22134 21660 21838 22157 22159
subst 21842 16072 21837 22132 22160
* 14309 1
* 16624 22162
* 21843 8393
= 22163 22164
* 16670 59
* 655 10466
= 22166 22167
all 22168
* 8869 59
* 1761 70
= 22170 22171
all 22172
all 22173
spec 442 183 2324
spec 22174 599 22175
spec 22169 2132 22176
spec 22165 21701 22177
subst 21836 21839 21661 22161 22178
refl 21722
law 22180
subst 21835 21722 21661 22179 22181
refl 21716
law 22183
subst 21834 21661 21722 22182 22184
subst 21721 21724 21707 21832 22185
+ 21713 1
= 21714 22187
refl 21712
law 22189
subst 22188 21659 21662 2324 22190
subst 21715 21716 21707 22186 22191
+ 21694 1
* 17554 22193
+ 21713 21810
= 22194 22195
* 21683 8
+ 21684 21816
= 22197 22198
all 22199
spec 74 16073 2324
spec 22200 21702 22201
spec 22196 1 22202
subst 21710 21712 21707 22192 22203
mp 21708 21709 22204
intro 22205
mp 21700 21704 22206
intro 22207
mp 21692 2324 22208
intro 22209
gen 22210
mp 21665 21681 22211
intro 22212
dne 22213
mp 21658 2324 22214
intro 22215
gen 22216
mp 21603 21649 22217
intro 22218
dne 22219
mp 21600 2324 22220
intro 22221
gen 22222
mp 465 2324 22223
intro 22224
dne 22225
intro 22226
intro 22227
intro 22228
intro 22229
gen 22230
gen 22231
gen 22232
gen 22233
mp 488 21590 22234
intro 22235
* 1490 69
= 22237 1
* 127 83
* 127 69
* 142 22240
= 22241 1
* 127 20137
* 161 163
= 1 22244
spec 7904 70 7905
refl 438
law 22247
subst 22245 438 22243 22246 22248
= 22241 1396
= 22240 1
* 17 163
= 1 22252
= 22252 1
= 22252 70
refl 20137
law 22256
subst 22255 70 7867 9586 22257
subst 22254 21533 21400 21554 22258
subst 22253 20137 21400 22259 22257
* 17 64
= 21880 1
* 1 69
= 21889 59
refl 22263
law 22265
subst 22264 69 9469 9472 22266
* 7867 5
spec 10050 5 10051
* 70 5
= 21897 7867
refl 22270
law 22272
subst 22271 70 7867 9586 22273
= 1 21897
spec 7890 5 10061
subst 22275 22270 22261 22276 22273
subst 22262 22270 22268 22274 22277
subst 22262 22268 22263 22269 22278
subst 22262 22263 21400 22267 22279
= 22240 341
refl 83
law 22282
subst 22281 59 64 9387 22283
subst 22251 22261 21400 22280 22284
subst 22251 21400 20137 22260 22285
refl 22239
law 22287
subst 22250 83 20137 22286 22288
subst 22242 22243 438 22249 22289
spec 20513 59 20514
subst 22238 22239 438 22290 22291
gen 22292
gen 22293
gen 22294
gen 22295
mp 443 22236 22296
intro 22297
* 17 1163
s 22299
= 11117 22300
imp 22301 89
all 22302
imp 22303 89
s 59
* 6 22305
= 22306 429
spec 22302 22305 2324
s 64
* 208 22309
* 1 13816
s 22311
= 22310 22312
* 6 5
s 22314
* 14959 22315
= 22316 1
+ 13816 22311
+ 13816 22318
+ 13816 22319
+ 1 22320
+ 1 22321
+ 1 22322
+ 51 22323
+ 51 22324
* 208 14256
s 22326
* 6 1068
s 22328
= 1 22329
= 22329 1
+ 22324 51
+ 427 428
+ 427 22333
+ 427 22334
+ 5 22335
+ 5 22336
+ 5 22337
+ 51 22338
+ 22339 51
= 22340 1
+ 22323 51
+ 51 22342
+ 22338 51
+ 51 22344
= 22345 319
= 22344 1
+ 51 22322
+ 1 22348
spec 20627 22322 20629
+ 22322 51
+ 1 22351
+ 22337 51
+ 5 22353
= 22354 8
= 22353 1
+ 51 22321
+ 1 22357
spec 20627 22321 20629
+ 22321 51
+ 1 22360
+ 22336 51
+ 5 22362
= 22363 8
= 22362 1
+ 51 22320
+ 1 22366
spec 20627 22320 20629
+ 22320 51
+ 1 22369
+ 22335 51
+ 5 22371
= 22372 8
= 22371 1
+ 51 22319
+ 13816 22375
+ 427 319
= 22377 15172
spec 15163 51 15164
spec 22378 22319 22379
+ 22319 51
+ 13816 22381
+ 22334 51
+ 427 22383
= 22384 1074
= 22383 1
+ 51 22318
+ 13816 22387
spec 22378 22318 22379
+ 22318 51
+ 13816 22390
+ 22333 51
+ 427 22392
= 22393 1074
= 22392 1
+ 51 22311
+ 13816 22396
spec 22378 22311 22379
+ 22311 51
+ 13816 22399
+ 428 51
+ 427 22401
= 22402 1074
+ 428 1
+ 1 428
= 22404 22405
spec 15 22311 2324
spec 22406 51 22407
refl 22400
law 22409
subst 22403 22399 22396 22408 22410
+ 22333 1
+ 427 22404
= 22412 22413
+ 1163 5
+ 22415 1
= 22416 15160
all 22417
spec 23 13816 2324
spec 22418 22311 22419
spec 22414 51 22420
subst 22395 22400 22397 22411 22421
subst 22395 22397 22387 22398 22422
refl 22391
law 22424
subst 22394 22390 22387 22423 22425
+ 22334 1
+ 427 22412
= 22427 22428
spec 22418 22318 22419
spec 22429 51 22430
subst 22386 22391 22388 22426 22431
subst 22386 22388 22375 22389 22432
refl 22382
law 22434
subst 22385 22381 22375 22433 22435
+ 22335 1
+ 427 22427
= 22437 22438
spec 22418 22319 22419
spec 22439 51 22440
subst 22374 22382 22376 22436 22441
subst 22374 22376 22366 22380 22442
refl 22370
law 22444
subst 22373 22369 22366 22443 22445
+ 22336 1
+ 5 22437
= 22447 22448
spec 22 22320 19204
spec 22449 51 22450
subst 22365 22370 22367 22446 22451
subst 22365 22367 22357 22368 22452
refl 22361
law 22454
subst 22364 22360 22357 22453 22455
+ 22337 1
+ 5 22447
= 22457 22458
spec 22 22321 19204
spec 22459 51 22460
subst 22356 22361 22358 22456 22461
subst 22356 22358 22348 22359 22462
refl 22352
law 22464
subst 22355 22351 22348 22463 22465
+ 22338 1
+ 5 22457
= 22467 22468
spec 22 22322 19204
spec 22469 51 22470
subst 22347 22352 22349 22466 22471
subst 22347 22349 22324 22350 22472
refl 22343
law 22474
subst 22346 22342 22324 22473 22475
+ 22339 1
+ 51 22467
= 22477 22478
spec 13582 22323 13583
spec 22479 51 22480
subst 22341 22343 22325 22476 22481
s 22324
= 1 22340
+ 22324 0
s 22485
+ 22339 0
s 22487
= 22488 208
add0 22324
law 22490
refl 22486
law 22492
subst 22489 22485 22324 22491 22493
addS 22324 0
law 22495
subst 22341 22486 22483 22494 22496
refl 22332
law 22498
subst 22484 22332 22483 22497 22499
= 22329 208
= 22328 1
* 319 15064
+ 5 427
+ 5 22504
+ 51 22505
* 5722 22506
= 22507 1
+ 1 22319
+ 15064 22509
+ 5 22334
+ 22506 22511
= 22512 1
+ 15063 22509
+ 51 22514
+ 22505 22511
+ 51 22516
= 22517 319
= 22516 1
+ 15062 22509
+ 1 22520
+ 22504 22511
+ 5 22522
= 22523 8
= 22522 1
+ 13816 22509
+ 1 22526
+ 427 22511
+ 5 22528
= 22529 8
spec 15159 22319 15165
refl 22527
law 22532
subst 22530 22526 22321 22531 22533
+ 22504 1
= 22535 15158
spec 22 13816 19204
spec 22536 22509 22537
subst 22525 22527 22322 22534 22538
refl 22521
law 22540
subst 22524 22520 22322 22539 22541
+ 22505 1
+ 5 22535
= 22543 22544
spec 22 15062 19204
spec 22545 22509 22546
subst 22519 22521 22323 22542 22547
refl 22515
law 22549
subst 22518 22514 22323 22548 22550
+ 22506 1
+ 51 22543
= 22552 22553
spec 13582 15063 13583
spec 22554 22509 22555
subst 22513 22515 22324 22551 22556
* 51 15064
* 1 15064
+ 22558 22559
* 51 22506
* 5 22506
+ 22561 22562
= 22563 1
+ 15064 22559
+ 22506 22562
= 22566 22552
= 22562 1
* 1 15063
+ 52 22569
* 5 22505
+ 2233 22571
= 22572 1
+ 1 22569
+ 5 22571
= 22575 8
= 22571 1
* 1 15062
+ 13816 22578
* 5 22504
+ 427 22580
= 22581 1074
* 5 8
+ 427 59
= 22583 22584
spec 73 1 5475
spec 22585 13816 22586
refl 22579
law 22588
subst 22582 22578 22318 22587 22589
spec 22585 15062 22586
subst 22577 22579 22319 22590 22591
refl 22574
law 22593
subst 22576 22569 22319 22592 22594
+ 1 22571
= 22572 22596
refl 22570
law 22598
subst 22597 52 1 5462 22599
subst 22573 22574 22509 22595 22600
spec 5474 15063 5476
subst 22568 22570 22509 22601 22602
refl 22565
law 22604
subst 22567 22559 22509 22603 22605
+ 1 22562
= 22563 22607
= 22561 1
* 51 15063
+ 1054 22610
* 51 22505
+ 1054 22612
= 22613 1
+ 51 22610
+ 51 22612
= 22616 319
= 22612 1
* 51 15062
+ 55 22619
* 51 22504
+ 248 22621
= 22622 1
+ 1 22619
+ 5 22621
= 22625 8
= 22621 1
* 51 13816
+ 55 22628
* 51 427
+ 248 22630
= 22631 1
+ 1 22628
+ 5 22630
= 22634 8
spec 56 13816 2324
refl 22633
law 22637
subst 22635 22628 13816 22636 22638
+ 1 22630
= 22631 22640
refl 22629
law 22642
subst 22641 55 1 5784 22643
subst 22632 22633 15062 22639 22644
spec 13611 1 13612
spec 13610 13816 22646
subst 22627 22629 15062 22645 22647
refl 22624
law 22649
subst 22626 22619 15062 22648 22650
+ 1 22621
= 22622 22652
refl 22620
law 22654
subst 22653 55 1 5784 22655
subst 22623 22624 15063 22651 22656
spec 13610 15062 22646
subst 22618 22620 15063 22657 22658
refl 22615
law 22660
subst 22617 22610 15063 22659 22661
+ 1 22612
= 22613 22663
refl 22611
law 22665
subst 22664 1054 51 4007 22666
subst 22614 22615 15064 22662 22667
spec 13607 15063 13613
subst 22609 22611 15064 22668 22669
refl 22560
law 22671
subst 22608 22558 15064 22670 22672
subst 22564 22565 22510 22606 22673
spec 13630 15064 15117
subst 22508 22560 22510 22674 22675
subst 22508 22510 22324 22557 22676
* 319 14256
* 5722 1068
= 22679 13628
refl 22678
law 22681
subst 22680 14256 15064 15133 22682
* 1 1068
= 22328 22684
refl 22326
law 22686
subst 22685 208 319 14472 22687
subst 22502 22678 22503 22683 22688
subst 22502 22503 22324 22677 22689
refl 22327
law 22691
subst 22501 22326 22324 22690 22692
subst 22331 22483 22332 22500 22693
subst 22331 22332 22325 22482 22694
subst 22330 22327 22325 22695 22692
+ 51 15062
* 13577 22697
+ 51 5722
+ 51 22504
* 22699 22700
= 22701 1
+ 1 22509
+ 51 22703
+ 22697 22704
+ 5 22511
+ 51 22706
+ 22700 22707
= 22708 1
+ 15062 22704
+ 51 22710
+ 22504 22707
+ 51 22712
= 22713 319
= 22712 1
+ 13816 22704
+ 1 22716
+ 427 22707
+ 5 22718
= 22719 8
= 22718 1
+ 13816 22703
+ 51 22722
+ 427 22706
+ 51 22724
= 22725 319
= 22724 1
spec 15159 22509 15165
subst 22727 22527 22322 22534 22728
refl 22723
law 22730
subst 22726 22722 22322 22729 22731
spec 22378 22703 22379
subst 22721 22723 22348 22732 22733
refl 22717
law 22735
subst 22720 22716 22348 22734 22736
spec 22536 22704 22537
subst 22715 22717 22349 22737 22738
subst 22715 22349 22324 22350 22739
refl 22711
law 22741
subst 22714 22710 22324 22740 22742
+ 22700 1
+ 51 22535
= 22744 22745
spec 13582 15062 13583
spec 22746 22704 22747
subst 22709 22711 22325 22743 22748
* 51 22697
* 319 22697
+ 22750 22751
* 51 22700
* 5722 22700
+ 22753 22754
= 22755 1
+ 22697 22751
+ 22700 22754
= 22758 22744
= 22754 1
+ 1 22318
+ 22697 22761
+ 5 22333
+ 22700 22763
= 22764 1
+ 15062 22761
+ 51 22766
+ 22504 22763
+ 51 22768
= 22769 319
= 22768 1
+ 13816 22761
+ 1 22772
+ 427 22763
+ 5 22774
= 22775 8
spec 15159 22318 15165
refl 22773
law 22778
subst 22776 22772 22509 22777 22779
spec 22536 22761 22537
subst 22771 22773 22703 22780 22781
refl 22767
law 22783
subst 22770 22766 22703 22782 22784
spec 22746 22761 22747
subst 22765 22767 22704 22785 22786
* 1 22697
+ 22750 22788
* 5 22700
+ 22753 22790
= 22791 1
+ 22697 22788
+ 22700 22790
= 22794 22744
= 22790 1
+ 52 22578
+ 2233 22580
= 22798 1
+ 1 22578
+ 5 22580
= 22801 8
refl 22800
law 22803
subst 22802 22578 22318 22587 22804
+ 1 22580
= 22798 22806
refl 22797
law 22808
subst 22807 52 1 5462 22809
subst 22799 22800 22761 22805 22810
spec 5474 15062 5476
subst 22796 22797 22761 22811 22812
refl 22793
law 22814
subst 22795 22788 22761 22813 22815
+ 1 22790
= 22791 22817
= 22753 1
+ 1054 22619
+ 1054 22621
= 22821 1
+ 51 22619
+ 51 22621
= 22824 319
refl 22823
law 22826
subst 22825 22619 15062 22648 22827
= 22821 22652
refl 22820
law 22830
subst 22829 1054 51 4007 22831
subst 22822 22823 22697 22828 22832
spec 13607 15062 13613
subst 22819 22820 22697 22833 22834
refl 22789
law 22836
subst 22818 22750 22697 22835 22837
subst 22792 22793 22762 22816 22838
spec 13630 22697 15117
subst 22760 22789 22762 22839 22840
subst 22760 22762 22704 22787 22841
refl 22757
law 22843
subst 22759 22751 22704 22842 22844
+ 1 22754
= 22755 22846
refl 22752
law 22848
subst 22847 22750 22697 22835 22849
subst 22756 22757 22705 22845 22850
* 22699 1
+ 55 13628
= 22852 22853
spec 13631 319 13632
spec 22854 22697 22855
subst 22702 22752 22705 22851 22856
subst 22702 22705 22325 22749 22857
* 208 1
s 22859
* 13577 22860
* 22699 22315
= 22862 22852
= 22315 1
+ 15062 51
+ 22504 51
= 22866 1
+ 1 15135
spec 20627 13816 20629
+ 1 15180
+ 5 15182
= 22871 8
refl 22870
law 22873
subst 22872 15180 15135 15181 22874
spec 22536 51 22537
subst 22867 22870 22868 22875 22876
subst 22867 22868 22697 22869 22877
s 15062
= 1 22866
+ 15062 0
s 22881
+ 22504 0
s 22883
= 22884 208
add0 15062
law 22886
refl 22882
law 22888
subst 22885 22881 15062 22887 22889
addS 15062 0
law 22891
subst 22867 22882 22879 22890 22892
refl 22865
law 22894
subst 22880 22865 22879 22893 22895
= 22315 208
= 22314 1
* 319 1
* 5722 5
= 22900 1
+ 55 13816
+ 248 427
= 22903 15084
refl 22902
law 22905
subst 22904 55 1 5784 22906
spec 13630 1 15117
subst 22901 22902 15062 22907 22908
= 22314 64
refl 22859
law 22911
subst 22910 208 319 14472 22912
subst 22898 22899 15062 22909 22913
refl 22860
law 22915
subst 22897 22859 15062 22914 22916
subst 22864 22879 22865 22896 22917
subst 22864 22865 22697 22878 22918
refl 22861
law 22920
subst 22863 22860 22697 22919 22921
* 1 22315
= 22316 22923
s 208
= 14959 1
+ 319 51
+ 5722 51
= 22928 1
+ 51 13664
+ 51 5727
= 22931 319
refl 22930
law 22933
subst 22932 13664 319 14449 22934
spec 13581 51 15070
subst 22929 22930 13577 22935 22936
s 319
= 1 22928
+ 319 0
s 22940
+ 5722 0
s 22942
= 22943 208
add0 319
law 22945
refl 22941
law 22947
subst 22944 22940 319 22946 22948
addS 319 0
law 22950
subst 22929 22941 22938 22949 22951
refl 22927
law 22953
subst 22939 22927 22938 22952 22954
= 14959 208
refl 22925
law 22957
subst 22956 208 319 14472 22958
subst 22926 22938 22927 22955 22959
subst 22926 22927 13577 22937 22960
* 22925 22860
refl 22962
law 22963
subst 22924 22925 13577 22961 22964
subst 22317 22861 22698 22922 22965
subst 22317 22698 22325 22858 22966
subst 22317 22325 22327 22696 22967
subst 22313 208 5 13184 22968
mp 22307 22308 22969
intro 22970
mp 22304 2324 22971
intro 22972
gen 22973
mp 211 13177 22974
intro 22975
dne 22976
intro 22977
gen 22978
mp 435 22298 22979
intro 22980
spec 213 1 2324
mp 207 22982 11378
intro 22983
gen 22984
mp 426 22981 22985
intro 22986
imp 413 89
all 22988
= 17930 17
imp 22990 89
all 22991
imp 22992 89
imp 22993 89
imp 703 22994
imp 22995 89
imp 22996 89
all 22997
imp 22998 89
* 208 5
spec 403 23000 2324
spec 22999 17 23001
imp 711 89
all 23003
imp 23004 89
spec 23003 1 2324
imp 17937 711
* 468 1
+ 23008 5
= 23009 599
imp 23010 89
all 23011
imp 23012 89
imp 23013 89
imp 15797 23014
imp 23015 89
imp 23016 15806
all 23017
= 406 606
imp 23019 89
all 23020
imp 23021 89
imp 23022 89
imp 272 23023
imp 23024 89
= 606 274
imp 23026 89
all 23027
imp 23028 89
imp 23029 89
imp 272 23030
imp 23031 89
imp 23025 23032
all 23033
all 23034
spec 417 127 2324
spec 23035 17 23036
spec 23018 5 23037
spec 23007 1 23038
mp 413 23039 2324
mp 281 23006 23040
intro 23041
mp 23005 2324 23042
intro 23043
gen 23044
mp 22989 23002 23045
intro 23046
dne 23047
gen 23048
gen 23049
gen 23050
mp 424 22987 23051
intro 23052
mp 412 2324 18076
intro 23054
dne 23055
mp 272 2324 23056
mp 410 2324 2324
intro 23058
intro 23059
mp 412 2324 23060
intro 23061
dne 23062
spec 551 1 2324
= 1 18089
subst 23065 406 142 2324 18097
subst 4235 406 274 18098 23066
mp 275 23064 23067
intro 23068
mp 553 2324 23069
intro 23070
gen 23071
mp 409 23063 23072
intro 23073
dne 23074
mp 278 23057 23075
intro 23076
intro 23077
gen 23078
gen 23079
gen 23080
gen 23081
mp 418 23053 23082
intro 23083
= 392 183
imp 23085 89
all 23086
imp 23087 89
imp 23088 89
imp 390 23089
imp 23090 89
imp 23091 89
all 23092
imp 23093 89
imp 402 23094
all 23095
= 13189 0
imp 23097 89
all 23098
imp 23099 89
imp 23100 89
imp 13188 23101
imp 23102 89
imp 23103 89
all 23104
imp 23105 89
ind 402
+ 58 0
= 23108 0
imp 23109 89
all 23110
imp 23111 89
imp 23112 89
imp 323 23113
imp 23114 89
spec 23104 0 2324
mp 323 2324 21605
* 208 0
+ 23118 0
= 23119 0
spec 23110 0 2324
* 6 0
+ 23122 0
= 23123 1
mul0 208
law 23125
add0 23118
law 23127
subst 23124 23118 0 23126 23128
mp 23120 23121 23129
intro 23130
mp 23112 23117 23131
intro 23132
mp 23115 23116 23133
intro 23134
mp 23106 23107 23135
+ 658 5
= 23137 386
imp 23138 89
all 23139
imp 23140 89
imp 23141 89
imp 10207 23142
imp 23143 89
imp 23144 89
all 23145
imp 23146 89
mp 396 2324 2324
intro 23148
intro 23149
mp 398 2324 23150
intro 23151
dne 23152
+ 18128 5
= 23154 648
imp 23155 89
all 23156
imp 23157 89
imp 23158 89
imp 13215 23159
imp 23160 89
imp 23161 89
all 23162
imp 23163 89
= 6 386
imp 23165 89
= 14893 648
imp 23167 89
all 23168
imp 23169 89
+ 658 183
= 23171 386
imp 23172 89
all 23173
imp 23174 89
imp 23175 89
imp 23170 23176
imp 23177 89
spec 23162 6 2324
imp 5726 89
imp 23180 14989
imp 9065 23181
spec 225 6 2324
spec 23182 386 23183
mp 17307 23184 2324
mp 23166 23185 2324
mp 23170 2324 23186
+ 391 6
= 23188 183
spec 23173 1 2324
+ 655 183
= 23191 1
s 392
s 18119
= 23194 208
refl 23193
law 23196
subst 23195 392 17 2324 23197
addS 391 5
law 23199
subst 23192 23193 183 23198 23200
mp 23189 23190 23201
intro 23202
mp 23175 23187 23203
intro 23204
mp 23178 23179 23205
intro 23206
mp 23164 2324 23207
intro 23208
+ 658 0
= 23210 386
imp 23211 89
all 23212
imp 23213 89
imp 23214 89
imp 11053 23215
imp 23216 89
spec 23162 0 2324
spec 323 127 2324
mp 11053 2324 23219
* 386 208
+ 23221 0
= 23222 183
spec 23212 208 2324
+ 18535 0
= 23225 1
+ 391 386
= 18382 1
+ 64 1
+ 64 183
= 23229 23230
= 1 648
= 1 183
refl 6
law 23234
subst 23233 6 386 2324 23235
refl 386
law 23237
subst 23232 386 6 23236 23238
+ 58 6
refl 23240
law 23241
subst 23231 6 386 23239 23242
subst 23228 23188 183 23201 23243
mulS 386 1
law 23245
add0 23221
law 23247
subst 23226 23221 23227 23246 23248
subst 23226 23227 183 23244 23249
mp 23223 23224 23250
intro 23251
mp 23214 23220 23252
intro 23253
mp 23217 23218 23254
intro 23255
mp 23164 2324 23256
intro 23257
mp 23166 23209 23258
intro 23259
dne 23260
mp 23164 2324 23261
intro 23262
gen 23263
mp 395 23153 23264
intro 23265
dne 23266
intro 23267
mp 398 2324 18274
intro 23269
dne 23270
mp 390 23268 23271
mp 23147 2324 23272
intro 23273
gen 23274
mp 401 2324 23275
intro 23276
dne 23277
intro 23278
gen 23279
mp 23096 23136 23280
gen 23281
mp 404 23084 23282
intro 23283
imp 14994 371
imp 332 23285
all 23286
imp 23287 375
imp 23288 89
imp 23289 89
imp 332 23290
imp 23291 89
imp 23292 89
all 23293
imp 23294 89
imp 383 23295
all 23296
imp 1248 371
imp 332 23298
all 23299
imp 23300 215
imp 23301 89
imp 23302 89
imp 332 23303
imp 23304 89
imp 23305 89
all 23306
imp 23307 89
ind 383
= 59 183
imp 23310 89
all 23311
imp 23312 89
imp 1248 23313
imp 332 23314
all 23315
imp 117 89
imp 23316 23317
imp 23318 89
imp 23319 89
imp 323 23320
imp 23321 89
spec 23306 208 2324
= 319 0
imp 23324 89
all 23325
imp 23326 89
spec 196 0 2324
spec 4938 1 4939
spec 4937 0 23329
mp 332 23330 2324
mp 1248 23331 2324
mp 23327 23328 23332
intro 23333
dne 23334
intro 23335
intro 23336
gen 23337
mp 23316 2324 23338
mp 117 23339 17912
intro 23340
mp 23319 23117 23341
intro 23342
mp 23322 23323 23343
intro 23344
mp 23308 23309 23345
imp 7232 371
imp 332 23347
all 23348
imp 23349 14104
imp 23350 89
imp 23351 89
imp 332 23352
imp 23353 89
imp 23354 89
all 23355
imp 23356 89
* 5 183
= 319 23358
imp 23359 89
all 23360
imp 23361 89
* 17 386
= 59 23363
imp 23364 89
all 23365
imp 23366 89
imp 14994 23367
imp 332 23368
all 23369
= 128 23358
imp 23371 89
all 23372
imp 23373 89
imp 23374 89
imp 23370 23375
imp 23376 89
imp 23377 89
imp 23362 23378
imp 23379 89
spec 23355 15127 2324
spec 338 6 2882
mp 332 23382 2324
spec 323 5 2324
mp 11398 23383 23384
mp 23362 2324 23385
imp 23233 89
spec 9487 183 9489
imp 451 503
imp 332 23389
spec 23390 1 2324
mp 332 23391 2324
spec 354 17 10208
spec 224 183 15328
mp 14994 23394 2324
mp 23387 23395 2324
mp 390 23393 23396
mp 367 23392 23397
mp 371 23388 23398
mp 23367 2324 23399
intro 23400
= 64 23358
spec 23365 5 2324
= 7867 23363
subst 1000 1 183 2324 3265
* 1 386
= 391 23406
spec 66 183 2324
spec 23407 5 23408
subst 23404 183 1 23405 23409
mp 23402 23403 23410
intro 23411
mp 23367 2324 23412
intro 23413
mp 23387 23401 23414
intro 23415
dne 23416
intro 23417
intro 23418
gen 23419
mp 23370 2324 23420
= 8 23358
imp 23422 89
all 23423
imp 23424 89
spec 4655 1 4656
spec 4835 15127 23426
mp 136 23427 2324
spec 362 1 2324
spec 361 6 23429
mp 11398 23430 23384
mp 23425 23428 23431
mp 23374 23421 23432
intro 23433
mp 23377 23386 23434
intro 23435
mp 23380 23381 23436
intro 23437
intro 23438
mp 136 2324 2324
intro 23440
intro 23441
mp 376 2324 23442
intro 23443
dne 23444
mp 136 23439 23445
intro 23446
mp 374 2324 2324
intro 23448
intro 23449
mp 376 2324 23450
intro 23451
dne 23452
mp 374 23447 23453
intro 23454
mp 377 2324 2324
intro 23456
intro 23457
mp 379 2324 23458
intro 23459
dne 23460
mp 377 23455 23461
intro 23462
mp 379 2324 3050
intro 23464
dne 23465
mp 332 23463 23466
intro 23467
mp 380 23468 2324
mp 23357 2324 23469
intro 23470
gen 23471
mp 382 2324 23472
intro 23473
dne 23474
intro 23475
gen 23476
mp 23297 23346 23477
gen 23478
mp 385 23284 23479
intro 23480
+ 4679 1
= 23482 69
imp 23483 89
all 23484
imp 23485 89
= 25 4679
imp 23487 89
all 23488
imp 23489 89
= 4659 5
imp 23491 89
all 23492
imp 23493 89
imp 23494 136
imp 4667 23495
spec 4836 2233 4837
spec 23496 59 23497
= 5 2233
spec 4865 2233 4866
= 1 4679
refl 2233
law 23502
subst 23501 2233 5 6686 23503
mp 23499 23500 23504
mp 23490 23498 23505
= 4659 163
imp 23507 89
all 23508
imp 23509 89
imp 332 23510
imp 4721 23511
= 162 1394
imp 23513 89
all 23514
imp 23515 89
imp 123 23516
imp 4725 23517
all 23518
spec 14098 5 14099
spec 23519 51 23520
spec 23512 1 23521
mp 4900 23522 4946
mp 332 23523 2324
mp 23486 23506 23524
intro 23525
gen 23526
gen 23527
mp 363 23481 23528
intro 23529
+ 3493 1
= 23531 5727
imp 23532 89
all 23533
imp 23534 89
= 6983 18
imp 23536 89
all 23537
imp 23538 89
imp 23539 4833
all 23540
spec 181 5 2324
spec 23541 1 23542
spec 179 51 23543
= 184 5727
imp 23545 89
all 23546
imp 23547 89
= 23531 183
imp 23549 89
all 23550
imp 23551 89
+ 3498 1
= 23553 386
imp 23554 89
all 23555
imp 23556 89
= 23553 5
imp 23558 89
all 23559
imp 23560 89
imp 9065 23561
imp 23557 23562
+ 6970 1
= 23564 17
imp 23565 89
all 23566
imp 23567 89
= 23564 5
imp 23569 89
all 23570
imp 23571 89
imp 123 23572
imp 23568 23573
all 23574
spec 140 5727 2324
spec 23575 6 23576
spec 23563 13664 23577
= 5727 6
imp 5732 23561
spec 125 5727 2324
spec 23580 6 23581
subst 23233 6 5722 5747 23235
subst 5732 5722 6 23583 5730
mp 23579 23582 23584
mp 23552 23578 23585
= 7 5727
imp 23587 89
all 23588
imp 23589 89
spec 13935 13664 13936
mp 188 23591 2324
= 208 13664
spec 14443 13664 14444
subst 14450 13664 319 14449 14463
subst 14442 319 13664 23595 14472
mp 23593 23594 23596
mp 23590 23592 23597
mp 23548 23586 23598
mp 23535 23544 23599
intro 23600
gen 23601
gen 23602
mp 356 23530 23603
intro 23604
= 1396 436
imp 23606 89
all 23607
imp 23608 89
* 127 64
= 23610 69
spec 23607 64 2324
* 142 9469
= 23613 1
* 341 5
* 1394 17
= 23616 7867
refl 23615
law 23618
subst 23617 341 17 2324 23619
= 1 23616
spec 6875 5 6881
subst 23621 23615 23610 23622 23619
subst 23614 23615 69 23620 23623
mp 23611 23612 23624
intro 23625
mp 23609 2324 23626
intro 23627
gen 23628
mp 344 2324 23629
intro 23630
dne 23631
intro 23632
gen 23633
gen 23634
gen 23635
mp 353 23605 23636
intro 23637
+ 1054 1
= 23639 69
imp 23640 89
all 23641
imp 23642 89
= 23639 5
imp 23644 89
all 23645
imp 23646 89
imp 23647 332
imp 1058 23648
spec 4938 1054 4939
spec 23649 59 23650
= 51 1054
imp 4788 332
spec 125 51 2324
spec 23653 1054 23654
mp 23652 23655 15247
mp 1058 23651 23656
= 23639 163
imp 23658 89
all 23659
imp 23660 89
imp 332 23661
imp 580 23662
= 4841 1394
imp 23664 89
all 23665
imp 23666 89
imp 123 23667
imp 447 23668
all 23669
spec 4925 5 4926
spec 23670 51 23671
spec 23663 1 23672
mp 328 23673 2324
mp 332 23674 2324
mp 23643 23657 23675
intro 23676
intro 23677
gen 23678
gen 23679
mp 340 23638 23680
intro 23681
gen 11404
mp 324 23682 23683
intro 23684
= 51 255
imp 23686 89
all 23687
imp 23688 89
imp 23689 89
imp 253 23690
imp 23691 89
= 51 274
imp 23693 89
all 23694
imp 23695 89
imp 23696 89
imp 272 23697
imp 23698 89
s 2814
+ 23700 1
= 23701 288
imp 23702 89
all 23703
imp 23704 89
+ 293 2814
= 51 23706
imp 23707 89
all 23708
imp 23709 89
imp 23710 89
imp 23705 23711
imp 23712 89
imp 23699 23713
imp 266 23714
all 23715
all 23716
imp 23692 89
imp 23717 23718
imp 23719 89
imp 23720 89
imp 23692 23721
imp 23722 89
imp 23723 89
all 23724
imp 23725 89
spec 315 51 2324
s 1054
= 247 23728
imp 23729 89
all 23730
imp 23731 89
* 1 23728
+ 23733 51
= 51 23734
imp 23735 89
all 23736
imp 23737 89
imp 23738 89
imp 23732 23739
imp 23740 89
* 183 51
s 23742
= 7 23743
imp 23744 89
all 23745
imp 23746 89
* 1 23743
+ 23748 5
= 51 23749
imp 23750 89
all 23751
imp 23752 89
imp 23753 89
imp 23747 23754
imp 23755 89
+ 14619 1
* 286 51
s 23758
= 23757 23759
imp 23760 89
all 23761
imp 23762 89
* 1 23759
+ 23764 1866
= 51 23765
imp 23766 89
all 23767
imp 23768 89
imp 23769 89
imp 23763 23770
imp 23771 89
imp 23756 23772
imp 266 23773
all 23774
all 23775
imp 23741 89
imp 23776 23777
imp 23778 89
imp 23779 89
imp 23741 23780
imp 23781 89
spec 23724 51 2324
= 13545 23728
spec 23730 0 2324
= 1 23728
= 23728 1
= 23728 208
refl 23728
law 23789
subst 23788 1054 51 4007 23790
subst 23787 246 5452 5495 23791
subst 23786 23728 5452 23792 23790
subst 13548 5452 23728 23793 13560
mp 23784 23785 23794
intro 23795
mp 23732 2324 23796
* 0 23728
+ 23798 51
= 51 23799
spec 23736 0 2324
= 1 23799
= 23799 1
+ 0 51
spec 3 51 2324
= 23799 13664
= 23798 1
* 0 5452
spec 49 5452 2324
= 23798 48
refl 23798
law 23811
subst 23810 23728 5452 23792 23812
subst 23807 23808 0 23809 23813
refl 23799
law 23815
subst 23806 23798 0 23814 23816
subst 23803 23804 51 23805 23817
subst 23802 23799 51 23818 23816
mp 23800 23801 23819
intro 23820
mp 23738 23797 23821
intro 23822
mp 23741 2324 23823
mp 23776 2324 17353
mp 23741 23825 23823
intro 23826
mp 23779 23824 23827
intro 23828
mp 23782 23783 23829
intro 23830
mp 23726 23727 23831
intro 23832
gen 23833
mp 318 23685 23834
intro 23835
= 236 235
= 235 7580
imp 23838 10255
imp 14073 23839
= 7580 236
imp 23841 1505
imp 4833 23842
all 23843
spec 241 5 2324
spec 23844 17 23845
spec 23840 1 23846
mp 462 23847 14108
* 127 6
= 1 23849
refl 235
law 23851
subst 23850 235 236 2324 23852
mp 23837 23848 23853
subst 1203 5 17 23854 3407
mp 37 2324 23855
intro 23856
= 7580 235
imp 23858 8758
imp 147 23859
* 142 208
= 23861 236
imp 23862 10867
imp 4648 23863
all 23864
spec 241 17 2324
spec 23865 5 23866
spec 23860 1 23867
mp 132 23868 2324
mp 237 23869 2324
mp 37 2324 23870
intro 23871
mp 14103 23857 23872
intro 23873
dne 23874
intro 23875
gen 23876
gen 23877
gen 23878
mp 245 23836 23879
intro 23880
= 15127 0
= 142 143
= 1 14778
refl 3503
law 23885
subst 23884 3503 127 10601 23886
subst 23883 0 1 11376 23887
subst 4141 128 17 2324 23888
intro 23889
= 23229 0
= 19871 0
imp 23892 206
spec 233 64 2324
spec 23893 1 23894
+ 9469 5
= 23896 1
= 1 23358
mulS 1 5
law 23899
refl 15127
law 23901
subst 23898 15127 23229 23900 23902
subst 23897 15127 0 2324 23903
mp 23891 23895 23904
mp 206 23890 23905
intro 23906
+ 23849 15127
+ 23849 0
= 23908 23909
+ 1 23358
= 23911 13555
= 23358 0
imp 23912 23913
+ 1 23363
= 23915 13
= 23363 5
imp 23916 23917
all 23918
spec 46 15127 2324
spec 23919 0 23920
spec 23914 23849 23921
+ 3438 23358
= 23923 1
* 128 6
* 6982 183
= 23926 1
* 17 6
= 4976 1
+ 3438 0
= 1 23930
add0 23849
law 23932
refl 23909
law 23934
subst 23931 23909 23849 23933 23935
= 1 3438
refl 23849
law 23938
subst 23937 23849 23928 2324 23939
subst 23929 23849 23909 23936 23940
* 1 183
= 23926 23942
refl 23925
law 23944
subst 23943 128 17 2324 23945
subst 23927 23928 23909 23941 23946
+ 1866 127
+ 64 23948
+ 1 23949
= 1 23926
* 3494 5722
+ 5 142
* 23953 3445
= 23954 1
+ 1 64
+ 23956 23948
+ 21857 1
+ 5 19871
= 23958 23959
spec 22 64 19204
spec 23960 23948 23961
* 1 5722
* 127 5722
+ 23963 23964
* 5 3445
+ 23966 3446
= 23967 1
+ 23956 23964
+ 21857 3446
= 23970 23958
= 3446 1
+ 127 1866
spec 5122 1866 5123
+ 4008 163
= 3457 1
+ 127 163
= 3461 143
refl 23977
law 23979
subst 23978 163 1866 7898 23980
= 3457 14761
refl 23975
law 23983
subst 23982 4008 127 5136 23984
subst 23976 23977 23973 23981 23985
spec 5143 5 5149
subst 23972 23975 23973 23986 23987
subst 23972 23973 23948 23974 23988
refl 23969
law 23990
subst 23971 23964 23948 23989 23991
+ 1 3446
= 23967 23993
= 23966 1
+ 52 64
+ 2233 9469
+ 1 9469
= 23997 23998
refl 23996
law 24000
subst 23999 52 1 5462 24001
spec 5474 5 5476
subst 23995 23996 23956 24002 24003
refl 23965
law 24005
subst 23994 23963 23956 24004 24006
subst 23968 23969 23957 23992 24007
* 23953 1
+ 59 1396
= 24009 24010
spec 79 127 19325
spec 24011 5722 24012
subst 23955 23965 23957 24008 24013
subst 23955 23957 23950 23962 24014
* 3494 6
* 23953 183
= 24017 24009
refl 24016
law 24019
subst 24018 6 5722 5747 24020
spec 5122 1 5123
subst 23943 128 3494 24022 23945
subst 23927 24016 23952 24021 24023
subst 23927 23952 23950 24015 24024
subst 23951 23925 23950 24025 23945
+ 23948 23956
+ 3441 21857
= 24028 1
+ 64 127
+ 1 24030
+ 1866 24031
+ 9469 142
+ 5 24033
+ 1626 24034
= 24035 1
+ 1866 24030
+ 1 24037
+ 1626 24033
+ 5 24039
= 24040 8
+ 1626 19871
+ 9469 14608
= 24042 24043
spec 22025 64 22026
spec 24044 127 24045
refl 24038
law 24047
subst 24041 24037 23949 24046 24048
spec 22025 1 22026
spec 21100 24030 24050
subst 24036 24038 23950 24049 24051
+ 127 23956
+ 1866 24053
+ 142 21857
+ 1626 24055
= 24056 14608
= 24055 1
+ 127 64
+ 1 24059
+ 142 9469
+ 5 24061
= 24062 8
spec 5122 64 5123
refl 24060
law 24065
subst 24063 24059 24030 24064 24066
spec 6965 64 19646
subst 24058 24060 24031 24067 24068
refl 24054
law 24070
subst 24057 24053 24031 24069 24071
+ 3441 1
+ 1626 143
= 24073 24074
+ 884 5
+ 24076 1
= 24077 22021
all 24078
spec 23 1866 2324
spec 24079 127 24080
spec 24075 23956 24081
subst 24029 24054 24032 24072 24082
subst 24029 24032 23950 24052 24083
+ 23948 15127
+ 3441 23358
= 24086 24073
= 23358 1
= 23358 59
subst 24089 6 5722 5747 23902
subst 24088 23963 23956 24004 24090
refl 24085
law 24092
subst 24087 15127 23956 24091 24093
= 23923 23911
= 3438 1
= 3438 1396
subst 24097 6 5722 5747 23939
subst 24096 23964 23948 23989 24098
refl 23908
law 24100
subst 24095 23849 23948 24099 24101
subst 23924 24085 24027 24094 24102
subst 23924 24027 23950 24084 24103
subst 23924 23950 23925 24026 24104
subst 23924 23925 23909 23947 24105
mp 23910 23922 24106
mp 23882 23907 24107
mp 8758 2324 24108
intro 24109
gen 24110
mp 131 2324 24111
intro 24112
dne 24113
intro 24114
intro 24115
gen 24116
gen 24117
gen 24118
mp 242 23881 24119
intro 24120
+ 5 208
= 24122 0
= 208 0
imp 24123 24124
imp 232 24125
all 24126
= 13555 0
imp 24128 11357
ind 232
mp 24129 24130 11372
= 9 0
nz 8
law 24133
s 18
= 24135 1
+ 17 6
= 1 24137
addS 5 1
law 24139
refl 24122
law 24141
subst 24138 24122 9 24140 24142
subst 24136 24122 0 2324 24143
mp 24132 24134 24144
intro 24145
dne 24146
intro 24147
intro 24148
gen 24149
mp 24127 24131 24150
gen 24151
mp 234 24121 24152
intro 24153
spec 9078 1 9079
spec 10221 5 24155
spec 16293 1 16294
mp 123 24157 2324
mp 202 24158 2324
mp 201 24156 24159
mp 219 24160 2324
mp 14356 14357 24161
intro 24162
dne 24163
intro 24164
intro 24165
gen 24166
gen 24167
mp 230 24154 24168
intro 24169
mp 207 22982 2324
spec 1134 1 2324
+ 648 5
= 24173 1
= 1 148
refl 150
law 24176
subst 24175 150 17 2324 24177
subst 1276 17 150 24178 4801
= 24173 143
+ 51 3494
+ 127 208
+ 142 6
= 1 24183
= 24183 1
+ 142 5722
= 24186 1
+ 51 6982
= 24188 319
refl 6961
law 24190
subst 24189 128 3494 24022 24191
+ 142 319
+ 51 143
= 24193 24194
spec 19638 51 19639
spec 24195 1 24196
subst 24187 6961 24181 24192 24197
= 24183 143
refl 24182
law 24200
subst 24199 208 319 14472 24201
subst 24185 6960 24181 24198 24202
subst 24184 24182 24181 24203 24201
+ 3447 1
+ 6958 5
= 24206 1
+ 6958 1
= 24208 24194
spec 13582 127 13583
spec 24209 1 24210
subst 24207 6961 24181 24192 24211
= 24173 13
refl 752
law 24214
subst 24213 386 3447 14790 24215
subst 24174 24205 24181 24212 24216
subst 24174 24181 24182 24204 24217
subst 24180 208 5 13184 24218
subst 24174 150 17 24179 24219
mp 10216 24172 24220
intro 24221
mp 1136 2324 24222
intro 24223
gen 24224
mp 211 24171 24225
intro 24226
dne 24227
mp 10219 2324 24228
intro 24229
= 127 128
subst 24231 0 1 11376 6705
subst 1916 25 5 2324 24232
mp 37 2324 24233
intro 24234
dne 24235
mp 10219 2324 24236
intro 24237
mp 207 24230 24238
intro 24239
dne 24240
mp 10219 2324 24241
intro 24242
gen 24243
mp 122 2324 24244
intro 24245
dne 24246
intro 24247
intro 24248
gen 24249
gen 24250
mp 226 24170 24251
intro 24252
= 8 183
imp 24254 89
all 24255
imp 24256 89
imp 1062 24257
all 24258
imp 221 24259
all 24260
imp 112 89
imp 24262 1248
all 24263
ind 221
mp 112 2324 5041
intro 24266
dne 24267
intro 24268
gen 24269
mp 24264 24265 24270
spec 189 17 7990
spec 14105 1 2324
imp 722 11077
spec 190 17 2324
spec 24274 1 24275
mp 136 24276 2324
subst 9075 208 5 13184 24277
mp 10219 2324 24278
intro 24279
mp 375 24273 24280
mp 367 24272 24281
subst 7232 208 5 13184 24282
mp 10128 2324 24283
intro 24284
gen 24285
mp 211 24171 24286
intro 24287
dne 24288
mp 24257 2324 24289
intro 24290
spec 112 6 2324
subst 14994 0 1 11376 24292
mp 24257 2324 24293
intro 24294
mp 207 24291 24295
intro 24296
dne 24297
intro 24298
gen 24299
intro 24300
gen 24301
mp 24261 24271 24302
mp 222 24253 24303
intro 24304
imp 24124 89
= 6 208
imp 24307 89
all 24308
imp 24309 89
imp 24306 24310
imp 213 24311
all 24312
imp 11357 89
= 0 208
imp 24315 89
all 24316
imp 24317 89
imp 24314 24318
ind 213
mp 11357 2324 2612
intro 24321
dne 24322
intro 24323
mp 24319 24320 24324
= 208 208
spec 24308 1 2324
refl 208
law 24328
mp 24326 24327 24329
intro 24330
intro 24331
intro 24332
gen 24333
mp 24313 24325 24334
mp 214 24305 24335
intro 24336
mp 201 24156 2324
spec 124 5 2640
subst 1203 5 1 2324 3407
mp 1000 24339 24340
mp 219 24338 24341
mp 14356 14357 24342
intro 24343
intro 24344
gen 24345
gen 24346
mp 205 24337 24347
intro 24348
nz 1
law 24350
= 24122 5733
+ 1 6
= 24353 13555
= 6 0
imp 24354 24355
+ 1 183
= 24357 13
= 183 5
imp 24358 24359
all 24360
spec 46 208 2324
spec 24361 0 24362
spec 24356 5 24363
= 24137 1
= 1 3501
refl 5733
law 24367
subst 24366 5733 5 5737 24368
subst 21616 5 5733 24369 2324
+ 17 5722
= 24371 1
+ 17 319
= 24373 21625
spec 19482 51 19483
spec 24374 1 24375
subst 24372 13580 21613 21623 24376
= 24137 25
subst 24378 208 319 14472 24142
subst 24365 20626 21613 24377 24379
subst 24365 21613 7 21635 24380
subst 24365 7 5733 24370 24381
mp 24352 24364 24382
mp 24124 24351 24383
mp 89 2324 24384
intro 24385
gen 24386
mp 194 2324 24387
intro 24388
dne 24389
intro 24390
gen 24391
mp 197 24349 24392
intro 24393
spec 11099 1 2324
+ 386 5
= 24396 208
= 1 150
refl 25
law 24399
subst 24398 25 5 2324 24400
subst 1203 5 25 24401 3407
= 24396 1
+ 51 42
s 25
s 150
= 1 24406
= 24406 1
+ 42 51
+ 12232 51
= 24410 1
+ 1 3445
spec 20627 17 20629
+ 1 3493
+ 5 3498
= 24415 8
refl 24414
law 24417
subst 24416 3493 3445 3497 24418
+ 12232 1
= 24420 19480
spec 22 17 19204
spec 24421 51 24422
subst 24411 24414 24412 24419 24423
subst 24411 24412 24404 24413 24424
s 42
= 1 24410
+ 42 0
s 24428
+ 12232 0
s 24430
= 24431 208
add0 42
law 24433
refl 24429
law 24435
subst 24432 24428 42 24434 24436
addS 42 0
law 24438
subst 24411 24429 24426 24437 24439
refl 24409
law 24441
subst 24427 24409 24426 24440 24442
= 24406 208
refl 24405
law 24445
subst 24444 25 42 12267 24446
subst 24408 24426 24409 24443 24447
subst 24408 24409 24404 24425 24448
subst 24407 24405 24404 24449 24446
+ 3447 5
= 24451 1
+ 51 150
= 24453 319
refl 21625
law 24455
subst 24454 25 42 12267 24456
= 24205 6961
spec 13582 17 13583
spec 24458 1 24459
subst 24452 21625 24404 24457 24460
= 24396 13
refl 184
law 24463
subst 24462 183 3445 3517 24464
subst 24403 21624 24404 24461 24465
subst 24403 24404 24405 24450 24466
subst 24397 25 5 24402 24467
mp 185 24395 24468
intro 24469
mp 11101 2324 24470
intro 24471
gen 24472
mp 122 2324 24473
intro 24474
dne 24475
intro 24476
gen 24477
gen 24478
mp 191 24394 24479
intro 24480
spec 145 1 2324
+ 128 5
= 24483 18
= 6983 128
= 6982 127
imp 24485 24486
= 16836 8
= 16835 5
imp 24488 24489
all 24490
spec 40 128 2324
spec 24491 17 24492
spec 24487 5 24493
+ 6982 17
= 24495 1
+ 1 12232
+ 148 5
= 1 24498
= 24498 1
+ 6922 5
= 24501 1
+ 5 3494
spec 32 127 19498
+ 17 6982
= 24505 25
refl 19480
law 24507
subst 24506 128 3494 24022 24508
+ 6922 1
+ 17 143
= 24510 24511
spec 19162 127 19163
spec 24512 1 24513
subst 24502 19480 24503 24509 24514
subst 24502 24503 24497 24504 24515
= 24498 13
refl 174
law 24518
subst 24517 150 12232 12549 24519
subst 24500 24420 24497 24516 24520
subst 24499 174 24497 24521 24519
+ 3494 5
+ 23953 17
= 24524 1
+ 1 150
+ 5 148
= 24527 8
refl 24526
law 24529
subst 24528 150 12232 12549 24530
+ 23953 1
= 24532 6964
spec 22 127 19204
spec 24533 5 24534
subst 24525 24526 24497 24531 24535
= 24495 42
refl 24483
law 24538
subst 24537 128 3494 24022 24539
subst 24496 24523 24497 24536 24540
subst 24496 24497 174 24522 24541
subst 24496 174 18 2324 24542
mp 24484 24494 24543
mp 129 24482 24544
intro 24545
mp 147 2324 24546
intro 24547
gen 24548
mp 177 2324 24549
intro 24550
dne 24551
intro 24552
gen 24553
gen 24554
gen 24555
mp 182 24481 24556
intro 24557
= 14691 161
imp 24559 89
all 24560
imp 24561 89
= 14703 1970
imp 24563 89
all 24564
imp 24565 89
+ 1866 1396
+ 1970 24567
= 24568 161
spec 24564 24567 2324
+ 1626 64
+ 2285 24571
= 24572 1788
= 1 19052
refl 562
law 24575
subst 24574 562 142 2324 24576
subst 4380 142 562 24577 4473
* 19052 5
+ 1626 24579
+ 2285 24580
* 19052 1
= 24581 24582
= 1 6982
refl 128
law 24585
subst 24584 128 17 2324 24586
subst 1276 17 128 24587 4801
= 24581 1
+ 1866 884
+ 3318 24590
+ 64 24591
* 562 128
* 19052 6982
= 1 24594
= 24594 1
+ 5 282
* 24597 3494
+ 17 599
* 24599 23953
= 24600 1
+ 64 1866
+ 3318 884
+ 24602 24603
+ 9469 1626
+ 949 8528
+ 24605 24606
= 24607 1
+ 1866 24603
+ 64 24609
+ 1626 24606
+ 9469 24611
= 24612 19871
+ 1626 19132
+ 949 14608
= 24614 24615
spec 22025 3318 22026
spec 24616 884 24617
refl 24610
law 24619
subst 24613 24609 24591 24618 24620
+ 24605 1
= 24622 24043
spec 19980 1866 19981
spec 24623 24603 24624
subst 24608 24610 24592 24621 24625
* 5 3494
* 282 3494
+ 24627 24628
* 17 23953
* 599 23953
+ 24630 24631
= 24632 1
+ 24602 24628
+ 24605 24631
= 24635 24622
= 24631 1
+ 1363 1970
+ 3481 2285
= 24639 1
+ 3318 1970
+ 949 2285
= 24642 19132
spec 19707 127 19708
refl 24641
law 24645
subst 24643 1970 884 24644 24646
+ 1 2285
= 24639 24648
refl 24638
law 24650
subst 24649 1363 3318 19709 24651
subst 24640 24641 24603 24647 24652
spec 12991 1 12992
spec 3484 127 24654
subst 24637 24638 24603 24653 24655
refl 24634
law 24657
subst 24636 24628 24603 24656 24658
+ 1 24631
= 24632 24660
= 24630 1
+ 59 1866
+ 69 1626
= 24664 14609
refl 24663
law 24666
subst 24665 59 64 9387 24667
spec 19269 1 19270
spec 72 127 24669
subst 24662 24663 24602 24668 24670
refl 24629
law 24672
subst 24661 24627 24602 24671 24673
subst 24633 24634 24604 24659 24674
* 24599 1
+ 70 3482
= 24676 24677
* 150 1
+ 341 59
= 24679 24680
all 24681
spec 80 5 2324
spec 24682 282 24683
spec 24678 3494 24684
subst 24601 24629 24604 24675 24685
subst 24601 24604 24592 24626 24686
* 24597 128
* 24599 6982
= 24689 24676
refl 24688
law 24691
subst 24690 128 3494 24022 24692
* 1 6982
= 24594 24694
spec 12334 5 12335
refl 24593
law 24697
subst 24695 562 24597 24696 24698
subst 24596 24688 24598 24693 24699
subst 24596 24598 24592 24687 24700
subst 24595 24593 24592 24701 24698
+ 3318 1866
+ 64 24703
+ 884 24704
+ 949 1626
+ 9469 24706
+ 8528 24707
= 24708 1
+ 884 24703
+ 64 24710
+ 8528 24706
+ 9469 24712
= 24713 19871
= 24712 1
+ 884 1866
+ 3318 24716
+ 8528 1626
+ 949 24718
= 24719 19132
+ 8528 1
+ 1 8528
= 24721 24722
spec 15 884 2324
spec 24723 1866 24724
refl 24717
law 24726
subst 24720 24716 24590 24725 24727
+ 8528 19132
+ 949 24721
= 24729 24730
+ 9751 8
+ 9751 1
+ 5 24733
= 24732 24734
all 24735
spec 34 884 2324
spec 24736 3318 24737
spec 24731 1866 24738
subst 24715 24717 24591 24728 24739
refl 24711
law 24741
subst 24714 24710 24591 24740 24742
+ 8528 19871
+ 9469 24721
= 24744 24745
spec 24736 64 24737
spec 24746 24703 24747
subst 24709 24711 24592 24743 24748
* 562 1
+ 1866 24750
+ 884 24751
+ 8528 24580
= 24753 24721
= 24580 1
+ 64 3318
+ 1866 24756
+ 9469 949
+ 1626 24758
= 24759 1
+ 1866 3318
+ 64 24761
+ 1626 949
+ 9469 24763
= 24764 19871
spec 14610 3318 14611
refl 24762
law 24767
subst 24765 24761 24703 24766 24768
spec 24044 3318 24045
subst 24760 24762 24704 24769 24770
= 24580 14608
= 24579 1
* 24597 1
* 24599 5
= 24775 1
+ 59 1363
+ 69 3481
= 24778 1
+ 64 1363
+ 9469 3481
= 24781 19871
refl 24780
law 24783
subst 24782 1363 3318 19709 24784
= 24778 12960
refl 24777
law 24787
subst 24786 59 64 9387 24788
subst 24779 24780 24756 24785 24789
spec 24678 1 24684
subst 24776 24777 24756 24790 24791
= 24579 64
refl 24750
law 24794
subst 24793 562 24597 24696 24795
subst 24773 24774 24756 24792 24796
refl 24751
law 24798
subst 24772 24750 24756 24797 24799
subst 24755 24757 24704 24771 24800
refl 24752
law 24802
subst 24754 24751 24704 24801 24803
+ 1 24580
= 24581 24805
+ 1970 24751
refl 24807
law 24808
subst 24806 1970 884 24644 24809
subst 24589 24752 24705 24804 24810
subst 24589 24705 24592 24749 24811
subst 24589 24592 24593 24702 24812
subst 24583 128 17 24588 24813
subst 24573 562 142 24578 24814
mp 24569 24570 24815
intro 24816
mp 24566 2324 24817
intro 24818
gen 24819
mp 131 2324 24820
intro 24821
dne 24822
mp 24562 2324 24823
intro 24824
gen 24825
mp 146 2324 24826
intro 24827
dne 24828
intro 24829
intro 24830
gen 24831
gen 24832
gen 24833
gen 24834
mp 173 24558 24835
intro 24836
+ 6919 1
= 24838 148
imp 24839 89
all 24840
imp 24841 89
+ 1973 1
= 24843 6919
imp 24844 89
all 24845
imp 24846 89
+ 6919 8
= 24848 148
spec 24845 8 2324
+ 1973 18
= 24851 3494
+ 19052 1
= 24851 24853
= 24851 1
+ 5 6955
+ 1 24856
+ 562 128
+ 19052 6982
= 1 24859
= 24859 1
+ 24597 3494
+ 24599 23953
= 24863 1
+ 1 6955
+ 5 24865
spec 32 6955 19498
+ 282 3494
+ 5 24868
+ 599 23953
+ 17 24870
= 24871 25
= 24870 1
+ 1 6919
+ 5 1973
= 24875 8
spec 12334 127 12335
refl 24874
law 24878
subst 24876 6919 6955 24877 24879
+ 606 8
+ 5 5356
= 24881 24882
all 24883
spec 34 282 2324
spec 24884 1 24885
spec 6942 127 24886
subst 24873 24874 24865 24880 24887
refl 24869
law 24889
subst 24872 24868 24865 24888 24890
+ 24599 1
+ 17 4745
= 24892 24893
spec 19162 282 19163
spec 24894 3494 24895
subst 24864 24869 24866 24891 24896
subst 24864 24866 24857 24867 24897
+ 24597 128
+ 24599 6982
= 24900 24892
refl 24899
law 24902
subst 24901 128 3494 24022 24903
+ 1 6982
= 24859 24905
refl 24858
law 24907
subst 24906 562 24597 24696 24908
subst 24861 24899 24862 24904 24909
subst 24861 24862 24857 24898 24910
subst 24860 24858 24857 24911 24908
+ 6955 13
+ 142 599
+ 24914 12667
= 24915 1
+ 1 24597
+ 127 24917
+ 5 24599
+ 142 24919
= 24920 1
+ 127 24597
+ 1 24922
+ 142 24599
+ 5 24924
= 24925 8
+ 142 25
= 24927 24511
spec 19638 5 19639
spec 24928 282 24929
refl 24923
law 24931
subst 24926 24922 24856 24930 24932
spec 6965 24597 19646
subst 24921 24923 24857 24933 24934
+ 282 13
+ 127 24936
+ 599 12667
+ 142 24938
= 24939 143
= 24938 1
+ 1 562
+ 5 19052
= 24943 8
refl 24942
law 24945
subst 24944 562 24597 24696 24946
spec 6942 5 24886
subst 24941 24942 24917 24947 24948
refl 24937
law 24950
subst 24940 24936 24917 24949 24951
+ 24914 1
+ 142 4745
= 24953 24954
= 12735 19635
all 24956
spec 23 127 2324
spec 24957 282 24958
spec 24955 13 24959
subst 24916 24937 24918 24952 24960
subst 24916 24918 24857 24935 24961
+ 6955 8
+ 24914 18
= 24964 24953
refl 24963
law 24966
subst 24965 8 13 12689 24967
+ 1 18
= 24851 24969
refl 24848
law 24971
subst 24970 6919 6955 24877 24972
subst 24855 24963 24913 24968 24973
subst 24855 24913 24857 24962 24974
subst 24855 24857 24858 24912 24975
subst 24854 128 17 24588 24976
subst 24852 562 142 24578 24977
mp 24849 24850 24978
intro 24979
mp 24847 2324 24980
intro 24981
gen 24982
mp 131 2324 24983
intro 24984
dne 24985
mp 24842 2324 24986
intro 24987
gen 24988
mp 146 2324 24989
intro 24990
dne 24991
intro 24992
intro 24993
gen 24994
gen 24995
gen 24996
gen 24997
mp 160 24837 24998
intro 24999
= 6963 17
spec 5992 8 2324
+ 282 18
= 25003 1
= 25003 13
= 1 16835
subst 25006 6982 127 2324 16961
subst 2867 127 6982 25007 5887
+ 1 23953
+ 16835 5
= 1 25010
= 25010 1
+ 17124 5
= 25013 1
+ 5 5109
spec 32 142 19498
+ 17 562
= 25017 25
spec 3453 1 3454
refl 6964
law 25020
subst 25018 143 5109 25019 25021
+ 17124 1
+ 17 3451
= 25023 25024
spec 19162 142 19163
spec 25025 1 25026
subst 25014 6964 25015 25022 25027
subst 25014 25015 25009 25016 25028
= 25010 13
spec 3453 5 3454
refl 6983
law 25032
subst 25030 6982 23953 25031 25033
subst 25012 24532 25009 25029 25034
subst 25011 6983 25009 25035 25033
+ 142 13
+ 282 12667
= 25038 1
+ 5 16835
= 25040 8
refl 24905
law 25042
subst 25041 6982 23953 25031 25043
spec 6943 1 6944
spec 19637 5 25045
subst 25039 24905 25009 25044 25046
= 25003 3451
refl 6963
law 25049
subst 25048 8 13 12689 25050
subst 25004 25037 25009 25047 25051
subst 25004 25009 6983 25036 25052
subst 25005 6982 127 25008 25053
subst 25004 128 17 24588 25054
mp 25001 25002 25055
intro 25056
mp 5994 2324 25057
intro 25058
gen 25059
mp 131 2324 25060
intro 25061
dne 25062
mp 4833 2324 25063
intro 25064
gen 25065
mp 131 2324 25066
intro 25067
dne 25068
intro 25069
intro 25070
gen 25071
gen 25072
gen 25073
mp 141 25000 25074
intro 25075
= 5733 1
spec 121 0 2324
= 3501 1
subst 25079 5 1 2324 5737
mp 25077 25078 25080
intro 25081
intro 25082
gen 25083
gen 25084
mp 126 25076 25085
intro 25086
= 13664 208
spec 115 51 2324
= 1 6
subst 25090 208 319 14472 24329
subst 14451 319 208 25091 14449
mp 25088 25089 25092
intro 25093
gen 25094
mp 118 25087 25095
intro 25096
spec 110 1 2324
mp 3 25098 10797
intro 25099
gen 25100
mp 113 25097 25101
intro 25102
= 13555 1
spec 105 0 2324
mp 25104 25105 14455
intro 25106
gen 25107
mp 108 25103 25108
intro 25109
* 1 0
= 25111 0
spec 100 0 2324
mul0 1
law 25114
mp 25112 25113 25115
intro 25116
gen 25117
mp 103 25110 25118
intro 25119
spec 95 1 2324
mp 56 25121 5784
intro 25122
gen 25123
mp 98 25120 25124
intro 25125
spec 90 51 2324
mp 53 25127 5462
intro 25128
gen 25129
mp 93 25126 25130
intro 25131
* 69 208
* 17 236
= 25133 25134
imp 84 25135
all 25136
* 59 0
* 5 25111
= 25138 25139
ind 84
* 69 0
= 25142 1
= 3281 70
= 1 5022
refl 25111
law 25146
subst 25145 25111 0 25115 25147
refl 5022
law 25149
subst 25144 0 25111 25148 25150
= 1 3281
subst 25152 5022 0 5032 25150
subst 2603 5022 25139 25151 25153
mul0 59
law 25155
subst 25143 0 25139 25154 25156
mp 25140 25141 25157
* 436 6
= 25159 1
+ 82 69
* 436 5
+ 25162 436
= 25163 1
+ 83 69
+ 22240 436
= 25166 1
+ 59 5
* 17 25168
+ 69 17
* 127 25170
= 25171 341
= 1 23928
mulS 5 1
law 25174
refl 236
law 25176
subst 25173 236 25168 25175 25177
refl 25169
law 25179
subst 25172 25168 236 25178 25180
= 1 25171
* 127 1261
+ 22240 341
= 25183 25184
spec 20044 59 20045
spec 25185 5 25186
subst 25182 25169 25165 25187 25180
subst 25167 25169 25134 25181 25188
= 25163 21429
refl 25161
law 25191
subst 25190 82 83 2324 25192
subst 25164 25165 25134 25189 25193
mulS 69 1
law 25195
subst 25160 25161 25134 25194 25196
intro 25197
gen 25198
mp 25137 25158 25199
gen 25200
gen 25201
mp 87 25132 25202
intro 25203
* 12699 5
= 25205 1
* 1 18
* 5 12699
= 25208 1
+ 7867 64
+ 1866 9469
= 25211 1
+ 70 64
+ 163 9469
= 25214 10551
spec 66 1 2324
spec 65 5 25216
refl 25213
law 25218
subst 25215 64 59 25217 25219
= 25211 23998
spec 65 17 25216
refl 25210
law 25223
subst 25221 7867 70 25222 25224
subst 25212 25213 77 25220 25225
* 5 128
+ 1866 59
= 25227 25228
spec 73 17 5475
spec 25229 5 25230
subst 25209 25210 77 25226 25231
* 12699 1
* 1 12699
= 25233 25234
spec 66 18 2324
spec 25235 1 25236
subst 25206 25207 77 25232 25237
gen 25238
gen 25239
gen 25240
mp 81 25204 25241
intro 25242
* 17 24122
+ 69 235
= 25244 25245
imp 72 25246
all 25247
* 5 13555
+ 59 5022
= 25249 25250
ind 72
* 17 5733
= 25253 1
= 69 1
+ 59 0
+ 69 0
= 25257 1261
refl 25256
law 25259
subst 25258 0 5022 25153 25260
= 1 25257
add0 59
law 25263
subst 25262 25256 59 25264 25260
subst 25255 25256 25250 25261 25265
= 25253 70
refl 25249
law 25268
subst 25267 13555 1 14455 25269
subst 25254 59 25250 25266 25270
mp 25251 25252 25271
* 127 24137
= 25273 1
* 17 9
* 127 24135
= 25276 1
+ 68 17
* 127 18
+ 25279 127
= 25280 1
+ 71 17
+ 436 163
+ 25283 127
= 25284 1
+ 70 17
+ 69 25286
+ 163 127
+ 436 25288
= 25289 1459
mulS 17 1
law 25291
subst 23850 235 25286 25292 23852
refl 25287
law 25294
subst 25290 25286 235 25293 25295
+ 25283 1
+ 436 10551
= 25297 25298
+ 10848 1
+ 1490 8
= 25300 25301
all 25302
spec 23 69 2324
spec 25303 70 25304
spec 25299 17 25305
subst 25285 25287 25245 25296 25306
= 25280 3494
refl 25278
law 25309
subst 25308 68 71 2324 25310
subst 25281 25282 25245 25307 25311
mulS 17 8
law 25313
subst 25277 25278 25245 25312 25314
= 25273 341
refl 25244
law 25317
subst 25316 24122 9 24140 25318
subst 25274 25275 25245 25315 25319
intro 25320
gen 25321
mp 25248 25272 25322
gen 25323
gen 25324
mp 75 25243 25325
intro 25326
= 236 23000
imp 65 25328
all 25329
= 25111 48
ind 65
= 5022 1
subst 15612 48 0 15611 15614
subst 25333 0 48 25334 25115
mp 25331 25332 25335
= 23928 1
= 25170 1
+ 64 5
* 6 17
= 1 25340
spec 62 1 2324
spec 61 5 25342
refl 23000
law 25344
subst 25341 23000 25339 25343 25345
= 25170 42
refl 25168
law 25348
subst 25347 59 64 2324 25349
subst 25338 25339 23000 25346 25350
subst 25337 25168 23000 25351 25175
intro 25352
gen 25353
mp 25330 25336 25354
gen 25355
mp 67 25327 25356
intro 25357
* 6 208
+ 236 208
= 25359 25360
imp 61 25361
all 25362
+ 25111 0
= 23118 25364
ind 61
= 23122 1
+ 5022 0
= 1 25368
add0 25111
law 25370
refl 25364
law 25372
subst 25369 25364 25111 25371 25373
subst 2603 25111 25364 25374 25148
subst 25367 0 25364 25375 23126
mp 25365 25366 25376
* 183 6
= 25378 1
+ 11114 183
= 25380 1
+ 60 6
+ 69 5
+ 25383 183
= 25384 1
+ 60 5
s 25386
+ 25383 17
s 25388
= 25389 1
+ 25168 1
s 25391
+ 25170 5
s 25393
= 25394 1
+ 25168 208
+ 25170 6
= 25397 24353
refl 25396
law 25399
subst 25398 25168 236 25178 25400
= 1 25397
addS 25168 1
law 25403
subst 25402 25396 25392 25404 25400
subst 25395 25396 25360 25401 25405
= 25389 208
+ 25383 1
+ 1261 5
= 25408 25409
+ 532 1
+ 1459 5
= 25411 25412
all 25413
spec 29 59 2324
spec 25414 1 25415
spec 25410 5 25416
refl 25387
law 25418
subst 25407 25386 25391 25417 25419
subst 25390 25392 25360 25406 25420
addS 60 5
law 25422
subst 25385 25387 25360 25421 25423
= 25380 24357
subst 25425 58 60 2324 23242
subst 25381 25382 25360 25424 25426
mulS 6 1
law 25428
subst 25379 23240 25360 25427 25429
intro 25430
gen 25431
mp 25363 25377 25432
gen 25433
mp 63 25358 25434
intro 25435
* 51 208
= 25437 208
imp 56 25438
all 25439
* 51 0
= 25441 0
ind 56
mul0 51
law 25444
mp 25442 25443 25445
* 51 6
= 25447 1
+ 55 51
+ 248 51
= 25450 1
+ 55 0
s 25452
+ 248 0
s 25454
= 25455 1
subst 14465 55 1 2324 14467
= 25455 208
add0 55
law 25459
refl 25453
law 25461
subst 25458 25452 55 25460 25462
subst 25456 14438 208 25457 25463
addS 55 0
law 25465
subst 25451 25453 208 25464 25466
mulS 51 1
law 25468
subst 25448 25449 208 25467 25469
intro 25470
gen 25471
mp 25440 25446 25472
mp 57 25436 25473
intro 25474
= 2233 1
+ 25111 1
+ 5022 5
= 25478 1
= 25478 13
refl 25477
law 25481
subst 25480 25111 0 25115 25482
subst 25479 2 1 10797 25483
mulS 1 0
law 25485
subst 25476 25477 1 25484 25486
gen 25487
mp 54 25475 25488
intro 25489
* 0 208
= 25491 0
imp 49 25492
all 25493
= 1048 0
ind 49
mp 25495 25496 15233
= 5713 1
+ 48 0
+ 10799 0
= 25500 1
add0 48
law 25502
subst 25501 48 0 2324 25503
mulS 0 1
law 25505
subst 25498 25499 0 25504 25506
intro 25507
gen 25508
mp 25494 25497 25509
mp 50 25490 25510
intro 25511
= 128 25
imp 25513 8758
= 143 8
imp 25515 10867
all 25516
spec 40 17 2324
spec 25517 5 25518
spec 25514 1 25519
= 150 1
= 12232 1
spec 14 5 14448
subst 25522 13 8 25523 2324
subst 25521 42 8 25524 12267
mp 36 25520 25525
intro 25526
gen 25527
gen 25528
gen 25529
mp 47 25512 25530
intro 25531
+ 17 208
= 25533 24122
imp 25534 37
imp 38 25535
all 25536
= 5733 13555
imp 25538 119
ind 38
subst 25079 13555 1 14455 2324
subst 1506 5733 1 25541 24369
intro 25542
mp 25539 25540 25543
= 24405 9
inj 25 8
law 25546
+ 127 6
= 25548 1
subst 25549 24122 9 24140 2324
= 1 25548
addS 17 1
law 25552
refl 25533
law 25554
subst 25551 25533 24405 25553 25555
subst 24408 25533 9 25550 25556
mp 25545 25547 25557
mp 36 2324 25558
intro 25559
intro 25560
gen 25561
mp 25537 25544 25562
gen 25563
gen 25564
mp 41 25532 25565
intro 25566
+ 127 18
= 25568 1
+ 12699 5
= 25570 1
+ 12667 1
+ 12785 1
= 25573 19898
spec 19162 17 19163
spec 25574 1 25575
= 25570 13
spec 3495 5 3496
refl 19
law 25579
subst 25577 18 12667 25578 25580
subst 25571 25572 31 25576 25581
= 1 25570
+ 12699 1
= 25584 19897
spec 6985 5 6986
spec 25585 1 25586
subst 25583 19 20 25587 25580
subst 25569 19 31 25582 25588
gen 25589
gen 25590
gen 25591
mp 35 25567 25592
intro 25593
+ 17 13
+ 150 17
= 1 25596
spec 6985 1 6986
spec 19161 5 25598
refl 26
law 25600
subst 25597 26 25595 25599 25601
= 25568 128
refl 20
law 25604
subst 25603 8 13 12689 25605
subst 25569 25595 26 25602 25606
subst 25571 20 26 25607 25587
gen 25608
gen 25609
gen 25610
mp 30 25594 25611
intro 25612
+ 18 208
+ 17 24122
= 25614 25615
imp 21 25616
all 25617
+ 8 0
+ 5 13555
= 25619 25620
ind 21
+ 18 0
= 25623 1
= 18 25
= 1 5733
refl 13555
law 25627
subst 25626 13555 1 14455 25628
refl 8
law 25630
subst 25625 1 13555 25629 25631
add0 8
law 25633
subst 25624 8 25620 25632 25634
mp 25621 25622 25635
+ 12699 6
= 25637 1
s 19
s 25570
= 25640 1
s 20
s 25568
= 25643 1
+ 17 9
+ 127 24135
= 25646 128
refl 25645
law 25648
subst 25647 9 24122 24143 25649
= 1 25646
addS 17 8
law 25652
subst 25651 25645 25642 25653 25649
subst 25644 25645 25615 25650 25654
= 25640 208
refl 25639
law 25657
subst 25656 19 20 2324 25658
subst 25641 25642 25615 25655 25659
addS 18 1
law 25661
subst 25638 25639 25615 25660 25662
intro 25663
gen 25664
mp 25618 25636 25665
gen 25666
gen 25667
mp 24 25613 25668
intro 25669
= 24122 21608
imp 14 25671
all 25672
= 13555 2
ind 14
= 1 12725
refl 2
law 25677
subst 25676 2 1 10797 25678
subst 25077 1 2 25679 14455
mp 25674 25675 25680
s 13
= 1 21611
spec 11 1 2324
spec 10 5 25684
subst 25683 21608 25682 25685 21640
= 24135 208
refl 9
law 25688
subst 25687 8 13 2324 25689
subst 24136 25682 21608 25686 25690
subst 24365 9 21608 25691 24140
intro 25692
gen 25693
mp 25673 25681 25694
gen 25695
mp 16 25670 25696
intro 25697
+ 6 208
s 24122
= 25699 25700
imp 10 25701
all 25702
+ 208 0
= 25704 14452
ind 10
+ 6 0
= 25707 1
subst 24307 1 13555 25629 24329
add0 208
law 25710
subst 25708 208 14452 25709 25711
mp 25705 25706 25712
+ 183 6
= 25714 1
s 7
s 21614
= 25717 1
s 9
s 24135
= 25720 208
refl 25719
law 25722
subst 25721 9 24122 24143 25723
= 25717 208
refl 25716
law 25726
subst 25725 7 9 2324 25727
subst 25718 25719 25700 25724 25728
addS 6 1
law 25730
subst 25715 25716 25700 25729 25731
intro 25732
gen 25733
mp 25703 25713 25734
gen 25735
mp 12 25698 25736
intro 25737
+ 0 208
= 25739 208
imp 3 25740
all 25741
= 15228 0
ind 3
mp 25743 25744 15230
+ 0 6
= 25746 1
s 2
s 12725
= 25749 208
refl 25748
law 25751
subst 25750 2 1 2324 25752
addS 0 1
law 25754
subst 25747 25748 208 25753 25755
intro 25756
gen 25757
mp 25742 25745 25758
mp 4 25738 25759"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 13
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 11
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 3
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 10
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 7
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 9
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 10
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 5
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 3
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 5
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
    (link Peanis.Theory.pa target part8.rest 13 result9
    (link Peanis.Theory.pa target part9.rest 11 result10
    (link Peanis.Theory.pa target part10.rest 3 result11
    (link Peanis.Theory.pa target part11.rest 10 result12
    (link Peanis.Theory.pa target part12.rest 7 result13
    (link Peanis.Theory.pa target part13.rest 9 result14
    (link Peanis.Theory.pa target part14.rest 10 result15
    (link Peanis.Theory.pa target part15.rest 5 result16
    (link Peanis.Theory.pa target part16.rest 3 result17
    (link Peanis.Theory.pa target part17.rest 5 result18 bodyOk)))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 = 0) → False) → ((((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((n3 + n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((((∀ n5 : Nat, (((n4 + n5) = n2) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n3)))) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n4) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n4) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n2)))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n3) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n2)))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n3) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((n3 + n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((((∀ n5 : Nat, (((n4 + n5) = n2) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n3)))) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n4) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n4) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 = 0) → False) → (((∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∃ n3 : Nat, ((∃ n4 : Nat, ((n3 + n4) = n2)) ∧ (∃ n4 : Nat, ((∃ n5 : Nat, ((n4 + n5) = n2)) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n3)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n3))))) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n4)) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n4) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n4) * n6))) + n2)))))))))))))))) → (∃ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (∃ n3 : Nat, ((∃ n4 : Nat, ((n3 + n4) = n0)) ∧ (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n2)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n2)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n2))))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n3)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n0) + n6) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + n0))))))))))))))) ∧ ((∃ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (∃ n3 : Nat, ((∃ n4 : Nat, ((n3 + n4) = n0)) ∧ (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n2)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n2)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n2))))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n3)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n0) + n6) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + n0)))))))))))))) → (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∃ n3 : Nat, ((∃ n4 : Nat, ((n3 + n4) = n2)) ∧ (∃ n4 : Nat, ((∃ n5 : Nat, ((n4 + n5) = n2)) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n3)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n3))))) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n4)) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n4) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n4) * n6))) + n2))))))))))))))))))))) :=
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
