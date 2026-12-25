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


namespace Replay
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
imp 152 156
all 157"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
v n3
+ 76 1
= 77 17
bot
imp 78 79
all 80
imp 81 79
= 25 5
imp 83 79
all 84
imp 85 79
= 77 5
imp 87 79
all 88
imp 89 79
imp 86 90
imp 82 91
all 92
all 93
all 94
= 8 17
imp 96 79
all 97
imp 98 79
= 8 76
imp 100 79
all 101
imp 102 79
s 39
+ 104 1
= 105 17
imp 106 79
all 107
imp 108 79
= 47 76
imp 110 79
all 111
imp 112 79
= 1 39
imp 114 79
= 1 17
imp 115 116
imp 113 117
all 118
imp 119 79
imp 109 120
imp 121 79
+ 39 1
= 123 5
imp 124 79
all 125
imp 126 79
* 39 5
s 128
= 105 129
imp 130 79
all 131
imp 132 79
* 1 129
+ 134 39
= 17 135
imp 136 79
all 137
imp 138 79
imp 139 79
imp 133 140
imp 141 79
s 17
+ 143 1
v n5
= 144 145
imp 146 79
all 147
imp 148 79
* 143 76
s 150
= 7 151
imp 152 79
all 153
imp 154 79
v n4
* 1 151
+ 157 5
= 156 158
imp 159 79
all 160
imp 161 79
imp 162 79
imp 155 163
imp 164 79
v n6
* 5 166
s 167
+ 168 1
s 143
* 170 76
s 171
= 169 172
imp 173 79
all 174
imp 175 79
* 1 172
+ 177 167
= 156 178
imp 179 79
all 180
imp 181 79
imp 182 79
imp 176 183
imp 184 79
imp 165 185
imp 149 186
all 187
all 188
s 145
+ 190 1
s 76
* 192 5
s 193
= 191 194
imp 195 79
all 196
imp 197 79
* 1 194
+ 199 145
= 17 200
imp 201 79
all 202
imp 203 79
imp 204 79
imp 198 205
imp 206 79
imp 207 79
imp 189 208
imp 209 79
imp 210 79
imp 142 211
imp 212 79
imp 213 79
all 214
imp 215 79
imp 216 79
all 217
imp 218 79
imp 219 79
imp 127 220
imp 221 79
imp 222 79
imp 122 223
imp 224 79
imp 225 79
imp 103 226
imp 227 79
imp 228 79
all 229
imp 230 79
imp 231 79
imp 99 232
imp 233 79
imp 234 79
all 235
imp 236 79
= 105 5
imp 238 79
all 239
imp 240 79
imp 237 241
all 242
hyp
spec 242 1 244
mp 237 245 244
intro 246
gen 247
intro 248
= 105 76
imp 250 79
all 251
imp 252 79
= 25 76
imp 254 79
all 255
imp 256 79
imp 90 241
imp 253 258
imp 86 241
imp 109 260
all 261
spec 94 104 244
spec 262 5 263
spec 259 17 264
mp 109 244 244
intro 266
intro 267
mp 121 244 268
intro 269
dne 270
mp 109 265 271
mp 257 272 244
intro 273
mp 219 244 244
intro 275
intro 276
mp 221 244 277
intro 278
dne 279
mp 219 274 280
intro 281
mp 127 244 244
intro 283
intro 284
mp 221 244 285
intro 286
dne 287
mp 127 282 288
intro 289
mp 222 244 244
intro 291
intro 292
mp 224 244 293
intro 294
dne 295
mp 222 290 296
intro 297
mp 122 244 244
intro 299
intro 300
mp 224 244 301
intro 302
dne 303
mp 122 298 304
intro 305
mp 225 244 244
intro 307
intro 308
mp 227 244 309
intro 310
dne 311
mp 225 306 312
intro 313
mp 103 244 244
intro 315
intro 316
mp 227 244 317
intro 318
dne 319
mp 103 314 320
intro 321
mp 228 322 244
mp 253 244 323
intro 324
gen 325
mp 230 244 326
intro 327
dne 328
intro 329
mp 231 244 244
intro 331
intro 332
mp 233 244 333
intro 334
dne 335
mp 231 330 336
intro 337
mp 99 244 244
intro 339
intro 340
mp 233 244 341
intro 342
dne 343
mp 99 338 344
intro 345
mp 234 346 244
mp 109 244 347
intro 348
gen 349
mp 236 244 350
intro 351
dne 352
intro 353
gen 354
mp 243 249 355
intro 356
+ 156 1
= 358 17
imp 359 79
all 360
imp 361 79
+ 145 1
= 363 76
imp 364 79
all 365
imp 366 79
+ 156 8
= 368 17
spec 365 8 244
+ 145 18
= 371 1
= 1 76
+ 156 5
= 1 374
refl 77
law 376
subst 375 77 17 244 377
refl 17
law 379
subst 373 17 77 378 380
= 371 13
= 1 156
+ 145 17
= 1 384
refl 374
law 386
subst 385 374 76 244 387
refl 76
law 389
subst 383 76 374 388 390
+ 5 156
+ 1 392
+ 374 1
+ 384 5
= 1 395
= 395 1
+ 392 1
+ 17 145
+ 399 5
= 400 1
+ 1 156
+ 5 402
+ 76 8
+ 5 77
= 404 405
all 406
spec 34 5 244
spec 407 1 408
spec 32 156 409
+ 5 358
+ 145 5
+ 17 412
= 413 25
+ 1 145
= 363 415
spec 15 156 244
spec 416 1 417
refl 411
law 419
subst 414 358 402 418 420
+ 399 1
+ 17 363
= 422 423
+ 76 5
+ 425 1
= 426 404
all 427
spec 23 5 244
spec 428 156 429
spec 424 1 430
subst 401 411 403 421 431
subst 401 403 393 410 432
= 395 13
spec 416 5 417
refl 394
law 436
subst 434 374 392 435 437
subst 397 398 393 433 438
subst 396 394 393 439 437
+ 156 13
+ 5 17
+ 145 442
= 443 1
+ 1 374
+ 5 384
= 446 8
refl 445
law 448
subst 447 374 392 435 449
+ 145 8
+ 5 363
= 451 452
+ 166 8
+ 166 1
+ 5 455
= 454 456
all 457
spec 34 156 244
spec 458 1 459
spec 453 5 460
subst 444 445 393 450 461
= 371 363
+ 1 17
= 25 464
spec 15 5 244
spec 465 1 466
refl 368
law 468
subst 463 8 13 467 469
subst 372 441 393 462 470
subst 372 393 394 440 471
subst 382 374 76 391 472
subst 372 77 17 381 473
mp 369 370 474
intro 475
mp 367 244 476
intro 477
gen 478
mp 81 244 479
intro 480
dne 481
mp 362 244 482
intro 483
gen 484
mp 81 244 485
intro 486
dne 487
intro 488
intro 489
gen 490
gen 491
gen 492
mp 95 357 493
intro 494
s 1
* 57 496
* 5 496
* 17 498
= 497 499
imp 72 500
all 501
* 47 0
* 1 0
* 5 504
= 503 505
ind 72
* 57 0
= 508 1
= 0 1
* 5 0
* 17 0
= 512 58
= 1 511
mul0 1
law 515
refl 504
law 517
subst 514 504 0 516 518
refl 511
law 520
subst 513 0 504 519 521
= 1 512
mul0 5
law 524
subst 523 511 0 525 521
subst 510 511 505 522 526
mul0 47
law 528
subst 509 0 505 527 529
mp 506 507 530
* 76 17
* 532 6
= 533 1
+ 70 57
* 532 5
+ 536 532
= 537 1
+ 71 57
* 76 57
+ 540 532
= 541 1
+ 47 5
* 17 543
+ 57 17
* 76 545
* 76 1
= 546 547
* 17 6
= 1 549
mulS 5 1
law 551
refl 498
law 553
subst 550 498 543 552 554
refl 544
law 556
subst 548 543 498 555 557
= 1 546
+ 57 1
* 76 560
+ 540 547
= 561 562
* 156 8
* 156 5
* 156 1
+ 565 566
= 564 567
all 568
spec 62 17 244
spec 569 47 570
spec 563 5 571
subst 559 544 539 572 557
subst 542 544 499 558 573
+ 1 532
= 537 575
refl 535
law 577
subst 576 70 71 244 578
subst 538 539 499 574 579
mulS 57 1
law 581
subst 534 535 499 580 582
intro 583
gen 584
mp 502 531 585
gen 586
gen 587
mp 75 495 588
intro 589
+ 76 17
* 591 5
= 592 1
* 1 18
* 5 591
= 595 1
* 1 17
+ 597 52
* 5 76
* 5 17
+ 599 600
= 601 1
+ 58 52
* 76 5
+ 604 600
+ 604 1
= 605 606
spec 54 1 244
spec 53 5 608
refl 603
law 610
subst 607 52 47 609 611
+ 1 600
= 601 613
spec 53 17 608
refl 598
law 616
subst 614 597 58 615 617
subst 602 603 65 612 618
* 5 77
+ 599 47
= 620 621
spec 62 1 244
spec 61 17 623
spec 622 5 624
subst 596 598 65 619 625
* 591 1
* 1 591
= 627 628
spec 54 18 244
spec 629 1 630
subst 593 594 65 626 631
gen 632
gen 633
gen 634
mp 69 590 635
intro 636
+ 5 496
* 17 638
* 17 496
+ 57 640
= 639 641
imp 60 642
all 643
+ 1 0
* 5 645
+ 47 511
= 646 647
ind 60
+ 5 0
* 17 650
= 651 1
= 57 1
+ 47 0
+ 57 0
= 655 560
refl 654
law 657
subst 656 0 511 526 658
= 1 655
add0 47
law 661
subst 660 654 47 662 658
subst 653 654 647 659 663
= 651 58
add0 1
law 666
refl 646
law 668
subst 665 645 1 667 669
subst 652 47 647 664 670
mp 648 649 671
+ 17 6
* 76 673
= 674 1
* 17 9
s 18
* 76 677
= 678 1
+ 56 17
* 76 18
+ 681 76
= 682 1
+ 59 17
+ 532 604
+ 685 76
= 686 1
+ 58 17
+ 57 688
+ 604 76
+ 532 690
+ 532 1
= 691 692
* 76 6
= 1 694
mulS 17 1
law 696
refl 640
law 698
subst 695 640 688 697 699
refl 689
law 701
subst 693 688 640 700 702
+ 685 1
+ 532 606
= 704 705
* 156 76
+ 707 5
+ 708 1
+ 707 8
= 709 710
all 711
spec 23 57 244
spec 712 58 713
spec 706 17 714
subst 687 689 641 703 715
+ 1 76
= 682 717
refl 680
law 719
subst 718 56 59 244 720
subst 683 684 641 716 721
mulS 17 8
law 723
subst 679 680 641 722 724
= 674 547
addS 5 1
law 727
refl 639
law 729
subst 726 638 9 728 730
subst 675 676 641 725 731
intro 732
gen 733
mp 644 672 734
gen 735
gen 736
mp 63 637 737
intro 738
* 496 5
= 498 740
imp 53 741
all 742
= 504 36
ind 53
= 511 1
* 0 5
= 1 747
spec 37 1 244
refl 36
law 750
subst 748 36 0 749 751
subst 746 0 36 752 516
mp 744 745 753
= 549 1
= 545 1
+ 52 5
* 6 17
= 1 758
spec 50 1 244
spec 49 5 760
refl 740
law 762
subst 759 740 757 761 763
= 545 464
refl 543
law 766
subst 765 47 52 244 767
subst 756 757 740 764 768
subst 755 543 740 769 552
intro 770
gen 771
mp 743 754 772
gen 773
mp 55 739 774
intro 775
* 6 496
+ 498 496
= 777 778
imp 49 779
all 780
* 496 0
+ 504 0
= 782 783
ind 49
* 6 0
= 786 1
+ 511 0
= 1 788
add0 504
law 790
refl 783
law 792
subst 789 783 504 791 793
subst 510 504 783 794 519
mul0 496
law 796
subst 787 0 783 795 797
mp 784 785 798
* 143 6
= 800 1
+ 46 6
* 143 5
+ 803 143
= 804 1
+ 48 6
+ 57 5
+ 807 143
= 808 1
+ 48 5
s 810
+ 807 17
s 812
= 813 1
+ 543 1
s 815
+ 545 5
s 817
= 818 1
+ 543 496
+ 545 6
+ 1 6
= 821 822
refl 820
law 824
subst 823 543 498 555 825
= 1 821
addS 543 1
law 828
subst 827 820 816 829 825
subst 819 820 778 826 830
= 813 496
+ 807 1
+ 560 5
= 833 834
+ 532 5
+ 836 1
+ 692 5
= 837 838
all 839
spec 29 47 244
spec 840 1 841
spec 835 5 842
refl 811
law 844
subst 832 810 815 843 845
subst 814 816 778 831 846
addS 48 5
law 848
subst 809 811 778 847 849
+ 1 143
= 804 851
refl 802
law 853
subst 852 46 48 244 854
subst 805 806 778 850 855
mulS 6 1
law 857
subst 801 802 778 856 858
intro 859
gen 860
mp 781 799 861
gen 862
mp 51 776 863
intro 864
* 39 496
= 866 496
imp 44 867
all 868
* 39 0
= 870 0
ind 44
mul0 39
law 873
mp 871 872 874
* 39 6
= 876 1
+ 43 39
+ 128 39
= 879 1
+ 43 0
s 881
+ 128 0
s 883
= 884 1
s 43
= 129 496
refl 886
law 888
subst 887 43 1 244 889
= 884 496
add0 43
law 892
refl 882
law 894
subst 891 881 43 893 895
subst 885 886 496 890 896
addS 43 0
law 898
subst 880 882 496 897 899
mulS 39 1
law 901
subst 877 878 496 900 902
intro 903
gen 904
mp 869 875 905
mp 45 865 906
intro 907
* 5 39
= 909 1
+ 504 1
+ 511 5
= 912 1
spec 3 1 244
= 912 13
refl 911
law 916
subst 915 504 0 516 917
subst 913 2 1 914 918
mulS 1 0
law 920
subst 910 911 1 919 921
gen 922
mp 42 908 923
intro 924
* 0 496
= 926 0
imp 37 927
all 928
* 0 0
= 930 0
ind 37
mul0 0
law 933
mp 931 932 934
* 0 6
= 936 1
+ 36 0
+ 747 0
= 939 1
add0 36
law 941
subst 940 36 0 244 942
mulS 0 1
law 944
subst 937 938 0 943 945
intro 946
gen 947
mp 929 935 948
mp 38 925 949
intro 950
+ 76 18
= 952 1
+ 591 5
= 954 1
+ 442 1
+ 17 76
+ 957 1
+ 17 77
= 958 959
spec 428 17 429
spec 960 1 961
= 954 13
= 77 717
spec 15 17 244
spec 964 5 965
refl 19
law 967
subst 963 18 442 966 968
subst 955 956 31 962 969
= 1 954
+ 591 1
+ 76 25
= 972 973
= 394 368
all 975
spec 23 17 244
spec 976 5 977
spec 974 1 978
subst 971 19 20 979 968
subst 953 19 31 970 980
gen 981
gen 982
gen 983
mp 35 951 984
intro 985
+ 17 13
+ 425 17
= 1 988
spec 976 1 977
spec 427 5 990
refl 26
law 992
subst 989 26 987 991 993
= 952 77
refl 20
law 996
subst 995 8 13 467 997
subst 953 987 26 994 998
subst 955 20 26 999 979
gen 1000
gen 1001
gen 1002
mp 30 986 1003
intro 1004
+ 18 496
+ 17 638
= 1006 1007
imp 21 1008
all 1009
+ 8 0
+ 5 645
= 1011 1012
ind 21
+ 18 0
= 1015 1
= 18 25
= 1 650
refl 645
law 1019
subst 1018 645 1 667 1020
refl 8
law 1022
subst 1017 1 645 1021 1023
add0 8
law 1025
subst 1016 8 1012 1024 1026
mp 1013 1014 1027
+ 591 6
= 1029 1
s 19
s 954
= 1032 1
s 20
s 952
= 1035 1
+ 17 9
+ 76 677
= 1038 77
= 1 673
refl 638
law 1041
subst 1040 638 9 728 1042
refl 1037
law 1044
subst 1039 9 638 1043 1045
= 1 1038
addS 17 8
law 1048
subst 1047 1037 1034 1049 1045
subst 1036 1037 1007 1046 1050
= 1032 496
refl 1031
law 1053
subst 1052 19 20 244 1054
subst 1033 1034 1007 1051 1055
addS 18 1
law 1057
subst 1030 1031 1007 1056 1058
intro 1059
gen 1060
mp 1010 1028 1061
gen 1062
gen 1063
mp 24 1005 1064
intro 1065
+ 496 5
= 638 1067
imp 14 1068
all 1069
= 645 2
ind 14
= 650 1
+ 0 5
= 1 1074
refl 2
law 1076
subst 1075 2 1 914 1077
subst 1073 1 2 1078 667
mp 1071 1072 1079
= 673 1
= 677 1
s 13
+ 6 17
= 1 1084
spec 11 1 244
spec 10 5 1086
refl 1067
law 1088
subst 1085 1067 1083 1087 1089
= 677 496
refl 9
law 1092
subst 1091 8 13 244 1093
subst 1082 1083 1067 1090 1094
subst 1081 9 1067 1095 728
intro 1096
gen 1097
mp 1070 1080 1098
gen 1099
mp 16 1066 1100
intro 1101
+ 6 496
s 638
= 1103 1104
imp 10 1105
all 1106
+ 496 0
s 645
= 1108 1109
ind 10
+ 6 0
= 1112 1
= 6 496
refl 496
law 1115
subst 1114 1 645 1021 1116
add0 496
law 1118
subst 1113 496 1109 1117 1119
mp 1110 1111 1120
+ 143 6
= 1122 1
s 7
+ 143 5
s 1125
= 1126 1
s 9
s 677
= 1129 496
refl 1128
law 1131
subst 1130 9 638 1043 1132
= 1126 496
refl 1124
law 1135
subst 1134 7 9 244 1136
subst 1127 1128 1104 1133 1137
addS 6 1
law 1139
subst 1123 1124 1104 1138 1140
intro 1141
gen 1142
mp 1107 1121 1143
gen 1144
mp 12 1102 1145
intro 1146
+ 0 496
= 1148 496
imp 3 1149
all 1150
+ 0 0
= 1152 0
ind 3
add0 0
law 1155
mp 1153 1154 1156
+ 0 6
= 1158 1
s 2
s 1074
= 1161 496
refl 1160
law 1163
subst 1162 2 1 244 1164
addS 0 1
law 1166
subst 1159 1160 496 1165 1167
intro 1168
gen 1169
mp 1151 1157 1170
mp 4 1147 1171"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)))))))))))))) → (∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)))) :=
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
