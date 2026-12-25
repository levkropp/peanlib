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
= 57 81
imp 153 5
all 154
imp 155 5
v n7
* 0 157
s 158
+ 159 1
= 160 87
imp 161 5
all 162
imp 163 5
+ 92 158
= 71 165
imp 166 5
all 167
imp 168 5
imp 169 5
imp 164 170
imp 171 5
imp 80 172
imp 156 173
all 174
all 175
+ 107 1
s 71
* 178 0
s 179
= 177 180
imp 181 5
all 182
imp 183 5
* 1 180
+ 185 9
= 3 186
imp 187 5
all 188
imp 189 5
imp 190 5
imp 184 191
imp 192 5
imp 193 5
imp 176 194
imp 195 5
imp 196 5
imp 55 197
imp 198 5
imp 199 5
all 200
imp 201 5
imp 202 5
all 203
imp 204 5
= 1 9
imp 205 206
all 207
imp 208 5
imp 40 209
imp 210 5
imp 211 5
imp 35 212
imp 213 5
imp 214 5
all 215
imp 216 5
imp 217 5
all 218
imp 219 5
imp 152 220
imp 220 152
imp 222 5
imp 221 223
imp 224 5
all 225"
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
s 127
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 112
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 204
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 112
= 169 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
= 7 246
imp 260 89
all 261
imp 262 89
+ 251 5
= 264 127
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 104
imp 259 272
all 273
all 274
all 275
all 276
* 168 112
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 127
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
* 246 127
s 307
= 169 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 17
= 225 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
= 7 308
imp 322 89
all 323
imp 324 89
+ 313 5
= 225 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
imp 333 104
imp 321 334
all 335
all 336
all 337
all 338
all 339
s 51
+ 341 1
* 51 5
s 343
= 342 344
imp 345 89
all 346
imp 347 89
* 1 344
+ 349 51
= 17 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 348 355
imp 356 89
= 169 0
imp 358 89
all 359
imp 360 89
v n6
* 5 362
s 363
+ 364 1
s 168
* 366 112
s 367
= 365 368
imp 369 89
all 370
imp 371 89
* 1 368
+ 373 363
= 127 374
imp 375 89
all 376
imp 377 89
imp 378 89
imp 372 379
imp 380 89
imp 292 381
imp 361 382
all 383
all 384
+ 246 1
= 386 344
imp 387 89
all 388
imp 389 89
+ 349 112
= 17 391
imp 392 89
all 393
imp 394 89
imp 395 89
imp 390 396
imp 397 89
imp 398 89
imp 385 399
imp 400 89
imp 401 89
imp 357 402
imp 403 89
imp 404 89
all 405
imp 406 89
imp 407 89
all 408
imp 409 89
= 1 51
imp 410 411
all 412
all 413
+ 51 1
= 415 6
imp 416 89
all 417
imp 418 89
all 419
= 264 17
imp 421 89
all 422
imp 423 89
imp 424 89
imp 263 425
imp 426 89
imp 427 89
all 428
imp 429 89
all 430
all 431
imp 301 292
all 433
all 434
all 435
all 436
imp 292 89
all 438
imp 439 89
all 440
all 441
all 442
s 362
= 169 444
imp 445 89
all 446
imp 447 89
v n7
* 5 449
s 450
+ 451 1
= 452 368
imp 453 89
all 454
imp 455 89
+ 373 450
= 127 457
imp 458 89
all 459
imp 460 89
imp 461 89
imp 456 462
imp 463 89
imp 292 464
imp 448 465
all 466
all 467
s 223
* 469 5
s 470
= 386 471
imp 472 89
all 473
imp 474 89
* 1 471
+ 476 112
= 17 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
imp 484 89
imp 468 485
imp 486 89
imp 487 89
imp 357 488
imp 489 89
imp 490 89
all 491
imp 492 89
imp 493 89
all 494
imp 495 89
= 169 449
imp 497 89
all 498
imp 499 89
v n8
* 5 501
s 502
+ 503 1
= 504 368
imp 505 89
all 506
imp 507 89
+ 373 502
= 127 509
imp 510 89
all 511
imp 512 89
imp 513 89
imp 508 514
imp 515 89
imp 292 516
imp 500 517
all 518
all 519
* 226 5
s 521
= 386 522
imp 523 89
all 524
imp 525 89
* 1 522
+ 527 112
= 17 528
imp 529 89
all 530
imp 531 89
imp 532 89
imp 526 533
imp 534 89
imp 535 89
imp 520 536
imp 537 89
imp 538 89
imp 357 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 544 89
all 545
imp 546 89
* 1 112
= 5 548
imp 549 89
imp 547 550
imp 551 89
imp 552 89
all 553
imp 554 89
imp 496 555
all 556
all 557
all 558
= 224 522
imp 560 89
all 561
imp 562 89
+ 527 127
= 17 564
imp 565 89
all 566
imp 567 89
imp 568 89
imp 563 569
imp 570 89
imp 571 89
imp 520 572
imp 573 89
imp 574 89
imp 357 575
imp 576 89
imp 577 89
all 578
imp 579 89
imp 580 89
all 581
imp 582 89
imp 547 104
imp 583 584
all 585
all 586
all 587
all 588
* 5 225
s 590
+ 591 1
= 592 368
imp 593 89
all 594
imp 595 89
+ 373 590
= 127 597
imp 598 89
all 599
imp 600 89
imp 601 89
imp 596 602
imp 603 89
imp 292 604
imp 361 605
all 606
all 607
imp 357 89
imp 608 609
imp 610 89
imp 611 89
imp 357 612
imp 613 89
imp 614 89
all 615
imp 616 89
imp 617 89
all 618
imp 619 89
all 620
= 415 17
imp 622 89
all 623
imp 624 89
= 415 5
imp 626 89
all 627
imp 628 89
= 415 69
imp 630 89
all 631
imp 632 89
imp 629 633
imp 625 634
all 635
all 636
* 112 1
= 638 17
imp 639 89
all 640
imp 641 89
= 638 69
imp 643 89
all 644
imp 645 89
imp 642 646
all 647
all 648
all 649
imp 173 108
all 651
all 652
= 25 69
imp 654 89
all 655
imp 656 89
imp 629 657
all 658
all 659
= 8 112
imp 661 89
all 662
imp 663 89
= 59 17
imp 665 89
all 666
imp 667 89
imp 664 668
imp 629 669
all 670
imp 121 89
imp 671 672
imp 673 89
imp 674 89
imp 629 675
imp 676 89
imp 677 89
all 678
imp 679 89
all 680
all 681
imp 629 197
all 683
* 5 5
* 5 685
s 686
= 58 687
imp 688 89
all 689
imp 690 89
imp 629 691
all 692
* 112 17
* 694 59
* 148 70
= 695 696
all 697
all 698
all 699
all 700
= 415 127
imp 702 89
all 703
imp 704 89
= 8 127
imp 706 89
all 707
imp 708 89
= 59 225
imp 710 89
all 711
imp 712 89
imp 709 713
imp 629 714
all 715
= 25 112
imp 717 89
all 718
imp 719 89
* 168 225
s 721
* 722 5
* 246 225
s 724
* 725 1
s 726
= 723 727
imp 728 89
all 729
imp 730 89
imp 731 89
all 732
imp 733 89
imp 219 734
imp 720 735
imp 716 736
imp 705 737
all 738
all 739
all 740
all 741
s 70
* 5 743
+ 744 1
* 17 745
s 746
s 69
* 748 743
= 747 749
all 750
all 751
all 752
= 59 112
imp 754 89
all 755
imp 756 89
imp 204 757
imp 629 758
all 759
= 7 112
imp 761 89
all 762
imp 763 89
* 6 127
s 765
* 766 1
* 308 17
s 768
= 767 769
imp 770 89
all 771
imp 772 89
imp 764 773
all 774
imp 775 89
all 776
imp 777 89
imp 760 778
imp 625 779
all 780
all 781
s 251
+ 694 5
* 783 784
+ 17 785
* 1 784
+ 787 17
* 788 246
+ 789 5
= 786 790
all 791
all 792
all 793
all 794
* 308 1
= 796 5
imp 797 89
all 798
imp 799 89
+ 225 5
= 801 314
imp 802 89
all 803
imp 804 89
imp 805 89
imp 312 806
imp 807 89
imp 800 808
imp 321 809
all 810
all 811
all 812
all 813
all 814
= 415 112
imp 816 89
all 817
imp 818 89
= 59 127
imp 820 89
all 821
imp 822 89
imp 664 823
imp 629 824
all 825
= 5 314
imp 827 89
all 828
imp 829 89
imp 830 89
imp 312 831
imp 832 89
= 169 225
imp 834 89
all 835
imp 836 89
* 168 362
s 838
= 7 839
imp 840 89
all 841
imp 842 89
* 1 839
+ 844 5
= 449 845
imp 846 89
all 847
imp 848 89
imp 849 89
imp 843 850
imp 851 89
= 112 845
imp 853 89
all 854
imp 855 89
imp 856 89
imp 843 857
imp 858 89
imp 852 859
imp 837 860
all 861
all 862
imp 863 89
imp 833 864
imp 865 89
imp 866 89
all 867
imp 868 89
imp 664 869
imp 826 870
imp 819 871
all 872
all 873
all 874
all 875
imp 292 709
all 877
all 878
all 879
all 880
= 128 5
imp 882 89
all 883
imp 884 89
* 168 127
s 886
= 7 887
imp 888 89
all 889
imp 890 89
* 1 887
+ 892 5
= 112 893
imp 894 89
all 895
imp 896 89
imp 897 89
imp 891 898
imp 899 89
imp 852 900
imp 837 901
all 902
all 903
imp 904 89
all 905
imp 906 89
imp 885 907
imp 671 908
imp 629 909
all 910
all 911
all 912
all 913
s 231
= 386 915
imp 916 89
all 917
imp 918 89
* 1 915
+ 920 112
= 17 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 919 926
imp 927 89
= 169 362
imp 929 89
all 930
imp 931 89
* 168 449
s 933
= 7 934
imp 935 89
all 936
imp 937 89
* 1 934
+ 939 5
= 501 940
imp 941 89
all 942
imp 943 89
imp 944 89
imp 938 945
imp 946 89
imp 947 292
imp 932 948
all 949
all 950
imp 951 89
imp 928 952
imp 953 89
imp 954 89
all 955
imp 956 89
imp 957 89
all 958
imp 959 89
all 960
all 961
all 962
all 963
* 168 501
s 965
= 7 966
imp 967 89
all 968
imp 969 89
v n9
* 1 966
+ 972 5
= 971 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 970 978
imp 979 89
imp 980 852
imp 837 981
all 982
all 983
= 169 112
imp 985 89
all 986
imp 987 89
= 225 893
imp 989 89
all 990
imp 991 89
imp 992 89
imp 891 993
imp 994 89
imp 995 852
imp 988 996
imp 984 997
all 998
all 999
all 1000
all 1001
all 1002
all 1003
all 1004
imp 932 465
all 1006
all 1007
imp 928 89
imp 1008 1009
imp 1010 89
imp 1011 89
imp 357 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
* 112 225
s 1021
+ 1022 1
= 1023 471
imp 1024 89
all 1025
imp 1026 89
+ 476 1021
= 17 1028
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
imp 1027 1033
imp 1034 89
imp 1035 89
imp 468 1036
imp 1037 89
imp 1038 89
imp 357 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1020 1047
all 1048
all 1049
all 1050
imp 1020 89
all 1052
imp 1053 89
all 1054
all 1055
= 169 51
imp 1057 89
all 1058
imp 1059 89
imp 1060 605
all 1061
all 1062
* 341 5
s 1064
= 386 1065
imp 1066 89
all 1067
imp 1068 89
* 1 1065
+ 1070 112
= 17 1071
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
imp 1069 1076
imp 1077 89
imp 1078 89
imp 1063 1079
imp 1080 89
imp 1081 89
imp 357 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
all 1090
imp 411 89
+ 694 1
= 1093 5
imp 1094 89
all 1095
imp 1096 89
imp 1020 1097
all 1098
all 1099
imp 1092 1100
all 1101
= 342 112
imp 1103 89
all 1104
imp 1105 89
= 1 112
imp 1092 1107
imp 823 1108
all 1109
imp 1110 89
imp 1106 1111
imp 1112 89
= 342 17
imp 1114 89
all 1115
imp 1116 89
= 1 17
imp 1092 1118
imp 757 1119
all 1120
imp 1121 89
imp 1117 1122
imp 1123 89
imp 837 382
all 1125
all 1126
+ 226 1
* 246 5
s 1129
= 1128 1130
imp 1131 89
all 1132
imp 1133 89
* 1 1130
+ 1135 225
= 17 1136
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
imp 1134 1141
imp 1142 89
imp 1143 89
imp 1127 1144
imp 1145 89
imp 1146 89
imp 357 1147
imp 1148 89
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 629 1156
imp 1157 89
imp 1158 89
imp 1124 1159
imp 1160 89
imp 1161 89
imp 664 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
imp 204 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
imp 1020 1173
imp 625 1174
imp 1113 1175
all 1176
all 1177
all 1178
imp 1020 1107
all 1180
imp 1181 89
imp 629 1182
imp 1183 89
imp 1184 89
imp 1124 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
all 1191
imp 1192 89
imp 1193 1173
imp 1173 1193
hyp
= 1 127
imp 1020 1197
all 1198
imp 1199 89
imp 629 1200
imp 1201 89
imp 1202 89
imp 1124 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
= 1 225
imp 1020 1212
all 1213
imp 1214 89
imp 629 1215
imp 1216 89
imp 1217 89
imp 1124 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
all 1224
imp 1225 89
imp 932 517
all 1227
all 1228
imp 1229 1009
imp 1230 89
imp 1231 89
imp 357 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
imp 1240 1197
all 1241
imp 1242 89
imp 629 1243
imp 1244 89
imp 1245 89
imp 1113 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
spec 1224 5 1196
spec 1249 1 1196
mp 1124 1196 1196
mp 629 1196 1196
+ 444 1
= 1256 915
imp 1257 89
all 1258
imp 1259 89
+ 920 362
= 17 1261
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
imp 1260 1266
imp 1267 89
imp 1268 89
imp 1008 1269
imp 1270 89
imp 1271 89
imp 357 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
all 1278
imp 1279 89
= 169 501
imp 1281 89
all 1282
imp 1283 89
* 5 971
s 1285
+ 1286 1
= 1287 368
imp 1288 89
all 1289
imp 1290 89
+ 373 1285
= 127 1292
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
imp 1291 1297
imp 1298 89
imp 292 1299
imp 1284 1300
all 1301
all 1302
* 444 5
s 1304
= 224 1305
imp 1306 89
all 1307
imp 1308 89
* 1 1305
+ 1310 127
= 17 1311
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
imp 1309 1316
imp 1317 89
imp 1318 89
imp 1303 1319
imp 1320 89
imp 1321 89
imp 357 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
= 386 1305
imp 1331 89
all 1332
imp 1333 89
+ 1310 112
= 17 1335
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
imp 1334 1340
imp 1341 89
imp 1342 89
imp 1303 1343
imp 1344 89
imp 1345 89
imp 357 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
imp 1354 104
imp 1330 1355
all 1356
v n10
* 5 1358
s 1359
+ 1360 1
= 1361 368
imp 1362 89
all 1363
imp 1364 89
+ 373 1359
= 127 1366
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
imp 1365 1371
imp 1372 89
imp 292 1373
imp 500 1374
all 1375
all 1376
imp 1377 572
imp 1378 89
imp 1379 89
imp 357 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
imp 1377 536
imp 1389 89
imp 1390 89
imp 357 1391
imp 1392 89
imp 1393 89
all 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 104
imp 1388 1400
all 1401
all 1402
spec 588 17 1196
spec 1403 5 1404
spec 1357 1 1405
spec 585 112 1406
mp 1020 1407 1196
mp 1280 1408 1196
intro 1409
gen 1410
mp 1181 1255 1411
intro 1412
mp 1184 1254 1413
intro 1414
mp 1187 1253 1415
intro 1416
mp 1251 1252 1417
intro 1418
intro 1419
mp 1155 1196 1196
intro 1421
intro 1422
mp 1157 1196 1423
intro 1424
dne 1425
mp 1155 1420 1426
intro 1427
intro 1255
intro 1429
mp 1157 1196 1430
intro 1431
dne 1432
mp 629 1428 1433
intro 1434
mp 1158 1196 1196
intro 1436
intro 1437
mp 1160 1196 1438
intro 1439
dne 1440
mp 1158 1435 1441
intro 1442
intro 1254
intro 1444
mp 1160 1196 1445
intro 1446
dne 1447
mp 1124 1443 1448
intro 1449
mp 1161 1196 1196
intro 1451
intro 1452
mp 1163 1196 1453
intro 1454
dne 1455
mp 1161 1450 1456
intro 1457
mp 664 1196 1196
intro 1459
intro 1460
mp 1163 1196 1461
intro 1462
dne 1463
mp 664 1458 1464
intro 1465
mp 1164 1466 1196
mp 1226 1196 1467
intro 1468
gen 1469
mp 1166 1196 1470
intro 1471
dne 1472
intro 1473
mp 1167 1196 1196
intro 1475
intro 1476
mp 1169 1196 1477
intro 1478
dne 1479
mp 1167 1474 1480
intro 1481
mp 204 1196 1196
intro 1483
intro 1484
mp 1169 1196 1485
intro 1486
dne 1487
mp 204 1482 1488
intro 1489
mp 1170 1490 1196
mp 1211 1196 1491
intro 1492
gen 1493
mp 1172 1196 1494
intro 1495
dne 1496
intro 1497
mp 1195 1196 1498
= 1256 1130
imp 1500 89
all 1501
imp 1502 89
+ 1135 362
= 17 1504
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
imp 1503 1509
imp 1510 89
imp 1511 89
imp 1127 1512
imp 1513 89
imp 1514 89
imp 357 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 629 1524
imp 1525 89
imp 1526 89
imp 1124 1527
imp 1528 89
imp 1529 89
imp 709 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
imp 664 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
= 8 225
imp 1542 89
all 1543
imp 1544 89
s 449
+ 1546 1
= 1547 1130
imp 1548 89
all 1549
imp 1550 89
+ 1135 449
= 17 1552
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
imp 1551 1557
imp 1558 89
imp 1559 89
imp 1127 1560
imp 1561 89
imp 1562 89
imp 357 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
imp 629 1572
imp 1573 89
imp 1574 89
imp 1124 1575
imp 1576 89
imp 1577 89
imp 1545 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
imp 709 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1240 89
all 1590
imp 1591 89
spec 1055 5 1196
spec 1592 1 1593
= 8 362
imp 1595 89
all 1596
imp 1597 89
s 501
+ 1599 1
= 1600 1130
imp 1601 89
all 1602
imp 1603 89
+ 1135 501
= 17 1605
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
imp 1604 1610
imp 1611 89
imp 1612 89
imp 1127 1613
imp 1614 89
imp 1615 89
imp 357 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
imp 629 1625
imp 1626 89
imp 1627 89
imp 1124 1628
imp 1629 89
imp 1630 89
imp 1598 1631
imp 1632 89
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
imp 1545 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
= 342 127
imp 1643 89
all 1644
imp 1645 89
imp 1092 1197
imp 713 1647
all 1648
imp 1649 89
imp 1646 1650
imp 1651 89
imp 547 1173
imp 819 1653
imp 1652 1654
= 342 225
imp 1656 89
all 1657
imp 1658 89
= 59 362
imp 1660 89
all 1661
imp 1662 89
imp 1092 1212
imp 1663 1664
all 1665
imp 1666 89
imp 1659 1667
imp 1668 89
imp 932 1300
all 1670
all 1671
imp 1672 1009
imp 1673 89
imp 1674 89
imp 357 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1683 1173
imp 625 1684
imp 1669 1685
all 1686
spec 1178 17 1196
spec 1687 5 1688
spec 1655 112 1689
mp 1113 1690 1196
mp 625 1691 1196
mp 1280 1692 1196
intro 1693
imp 547 1197
spec 1695 1 1196
mp 1020 1696 1196
subst 547 1 112 1697 1196
mp 1280 1694 1698
mp 1642 1196 1699
intro 1700
gen 1701
mp 1053 1594 1702
intro 1703
dne 1704
intro 1705
mp 1181 1196 1196
intro 1707
intro 1708
mp 1183 1196 1709
intro 1710
dne 1711
mp 1181 1706 1712
intro 1713
mp 1183 1196 1430
intro 1715
dne 1716
mp 629 1714 1717
intro 1718
mp 1184 1196 1196
intro 1720
intro 1721
mp 1186 1196 1722
intro 1723
dne 1724
mp 1184 1719 1725
intro 1726
mp 1186 1196 1445
intro 1728
dne 1729
mp 1124 1727 1730
intro 1731
mp 1187 1732 1196
mp 1589 1196 1733
intro 1734
gen 1735
mp 1189 1196 1736
intro 1737
dne 1738
mp 1541 1196 1739
intro 1740
gen 1741
mp 1192 1196 1742
intro 1743
dne 1744
intro 1745
mp 1194 1499 1746
intro 1747
gen 1748
intro 1749
imp 837 517
all 1751
all 1752
= 224 1130
imp 1754 89
all 1755
imp 1756 89
+ 1135 127
= 17 1758
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
imp 1757 1763
imp 1764 89
imp 1765 89
imp 1753 1766
imp 1767 89
imp 1768 89
imp 357 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
imp 629 1778
imp 1779 89
imp 1780 89
imp 1652 1781
imp 1782 89
imp 1783 89
imp 204 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
imp 121 1790
imp 1791 89
spec 1171 17 1196
= 113 694
imp 1794 89
all 1795
imp 1796 89
* 127 112
= 128 1798
imp 1799 89
all 1800
imp 1801 89
+ 1798 1
= 1803 5
imp 1804 89
all 1805
imp 1806 89
imp 1807 885
imp 1802 1808
+ 225 1
= 1810 17
imp 1811 89
all 1812
imp 1813 89
= 1810 5
imp 1815 89
all 1816
imp 1817 89
imp 108 1818
imp 1814 1819
all 1820
spec 125 17 1196
spec 1821 69 1822
spec 1809 1 1823
* 112 51
+ 1825 1
= 1826 694
imp 1827 89
all 1828
imp 1829 89
= 113 1825
imp 1831 89
all 1832
imp 1833 89
* 127 51
= 128 1835
imp 1836 89
all 1837
imp 1838 89
+ 1835 1
= 1840 5
imp 1841 89
all 1842
imp 1843 89
imp 1844 885
imp 1839 1845
* 17 51
spec 1821 1847 1822
spec 1846 69 1848
= 17 1847
= 112 1
imp 1851 885
spec 110 17 1196
spec 1852 1847 1853
= 1 1825
spec 53 17 1196
refl 1847
law 1857
subst 1855 1847 17 1856 1858
mp 1850 1854 1859
mp 1834 1849 1860
= 1093 694
imp 1862 89
all 1863
imp 1864 89
= 1840 1798
imp 1866 89
all 1867
imp 1868 89
imp 1807 1844
imp 1869 1870
* 225 51
+ 1872 1
= 1873 17
imp 1874 89
all 1875
imp 1876 89
= 1873 5
imp 1878 89
all 1879
imp 1880 89
imp 108 1881
imp 1877 1882
all 1883
spec 125 1847 1196
spec 1884 69 1885
spec 1871 69 1886
= 113 112
imp 1888 89
all 1889
imp 1890 89
= 128 127
imp 1892 89
all 1893
imp 1894 89
* 127 5
= 1840 1896
imp 1897 89
all 1898
imp 1899 89
imp 629 1900
imp 1895 1901
= 1810 225
imp 1903 89
all 1904
imp 1905 89
* 225 17
+ 1907 1
* 225 5
= 1908 1909
imp 1910 89
all 1911
imp 1912 89
imp 108 1913
imp 1906 1914
all 1915
+ 362 1
= 1917 112
imp 1918 89
all 1919
imp 1920 89
* 362 17
+ 1922 1
= 1923 148
imp 1924 89
all 1925
imp 1926 89
imp 108 1927
imp 1921 1928
all 1929
all 1930
spec 157 17 1196
spec 1931 17 1932
spec 1916 51 1933
spec 1902 5 1934
spec 92 17 1196
mp 1891 1935 1936
mp 625 1937 1196
mp 1830 1887 1938
= 69 69
= 694 1
imp 1941 1807
spec 110 69 1196
spec 1942 69 1943
refl 69
law 1945
mp 1940 1944 1946
mp 1865 1939 1947
mp 1830 1861 1948
mp 1797 1824 1949
imp 547 1807
= 1908 5
imp 1952 89
all 1953
imp 1954 89
imp 1683 1955
all 1956
= 17 51
imp 1958 89
spec 1101 17 1196
= 51 17
= 342 5
imp 1962 89
all 1963
imp 1964 89
= 51 1
imp 1966 89
imp 1965 1967
spec 189 51 1196
spec 1968 17 1969
mp 1106 1196 1196
intro 1971
intro 1972
mp 1112 1196 1973
intro 1974
dne 1975
mp 1106 1970 1976
refl 17
law 1978
subst 1107 17 51 1196 1979
mp 1961 1977 1980
intro 1981
mp 1959 1960 1982
spec 1957 5 1983
spec 1951 1 1984
mp 1020 1985 1196
mp 1097 1950 1986
mp 121 1196 1987
imp 625 1052
imp 1989 89
imp 1990 89
imp 1113 1991
imp 1992 89
imp 1993 89
imp 108 1994
imp 1995 89
spec 1787 5 1196
= 25 694
imp 1998 89
all 1999
imp 2000 89
= 113 1798
imp 2002 89
all 2003
imp 2004 89
imp 1807 121
imp 2005 2006
= 128 17
imp 2008 89
all 2009
imp 2010 89
imp 108 885
imp 2011 2012
all 2013
spec 125 5 1196
spec 2014 69 2015
spec 2007 1 2016
* 51 17
+ 2018 1
= 2019 694
imp 2020 89
all 2021
imp 2022 89
= 25 2018
imp 2024 89
all 2025
imp 2026 89
* 51 112
= 113 2028
imp 2029 89
all 2030
imp 2031 89
+ 2028 1
= 2033 5
imp 2034 89
all 2035
imp 2036 89
imp 2037 121
imp 2032 2038
spec 2014 343 2015
spec 2039 69 2040
= 5 343
= 17 1
imp 2043 121
spec 110 5 1196
spec 2044 343 2045
= 1 2018
spec 56 5 1196
refl 343
law 2049
subst 2047 343 5 2048 2050
mp 2042 2046 2051
mp 2027 2041 2052
= 2033 1798
imp 2054 89
all 2055
imp 2056 89
imp 1807 2037
imp 2057 2058
* 51 127
+ 2060 1
= 2061 17
imp 2062 89
all 2063
imp 2064 89
= 2061 5
imp 2066 89
all 2067
imp 2068 89
imp 108 2069
imp 2065 2070
all 2071
spec 125 343 1196
spec 2072 69 2073
spec 2059 69 2074
= 25 17
imp 2076 89
all 2077
imp 2078 89
= 2033 1896
imp 2080 89
all 2081
imp 2082 89
imp 121 2083
imp 705 2084
= 415 225
imp 2086 89
all 2087
imp 2088 89
= 2019 1909
imp 2090 89
all 2091
imp 2092 89
imp 108 2093
imp 2089 2094
all 2095
= 2019 148
imp 2097 89
all 2098
imp 2099 89
imp 108 2100
imp 819 2101
all 2102
all 2103
spec 157 51 1196
spec 2104 17 2105
spec 2096 5 2106
spec 2085 5 2107
= 415 341
imp 2109 89
all 2110
imp 2111 89
imp 1965 629
imp 2112 2113
imp 108 629
imp 625 2115
all 2116
spec 125 51 1196
spec 2117 341 2118
spec 2114 17 2119
spec 102 51 1196
mp 2112 2120 2121
mp 1106 2122 1976
mp 819 2108 2123
spec 92 5 1196
mp 2079 2124 2125
mp 2023 2075 2126
mp 1865 2127 1947
mp 2023 2053 2128
mp 2001 2017 2129
mp 1097 2130 1986
mp 108 1196 2131
mp 1113 1196 1196
mp 625 1196 1196
mp 1020 2134 1196
intro 2135
mp 1990 2133 2136
intro 2137
mp 1993 2132 2138
intro 2139
mp 1996 1997 2140
intro 2141
mp 1789 1988 2142
intro 2143
mp 1792 1793 2144
intro 2145
intro 2146
intro 2147
intro 2148
gen 2149
gen 2150
gen 2151
mp 1179 1750 2152
intro 2153
* 112 168
+ 2155 1
= 2156 5
imp 2157 89
all 2158
imp 2159 89
imp 496 2160
all 2161
imp 1099 2162
all 2163
* 17 0
+ 2165 1
= 2166 5
imp 2167 89
all 2168
imp 2169 89
imp 410 2170
all 2171
ind 1099
= 2166 0
imp 2174 89
all 2175
imp 2176 89
* 112 0
+ 2178 1
= 2179 0
imp 2180 89
all 2181
imp 2182 89
= 2179 5
imp 2184 89
all 2185
imp 2186 89
imp 97 2187
imp 2183 2188
* 127 0
+ 2190 1
= 2191 17
imp 2192 89
all 2193
imp 2194 89
= 2191 5
imp 2196 89
all 2197
imp 2198 89
imp 108 2199
imp 2195 2200
all 2201
* 5 0
spec 125 2203 1196
spec 2202 0 2204
spec 2189 1 2205
= 2203 0
= 2165 1
imp 2208 2187
spec 110 2203 1196
spec 2209 0 2210
mul0 5
law 2212
mp 2207 2211 2213
mp 2177 2206 2214
= 2 17
imp 2216 89
all 2217
imp 2218 89
imp 108 97
imp 2219 2220
all 2221
spec 125 0 1196
spec 2222 1 2223
spec 2221 1 2224
spec 97 1 1196
mp 97 2225 2226
= 1 1
spec 110 1 1196
spec 109 1 2229
refl 1
law 2231
mp 2228 2230 2232
mp 92 2227 2233
mp 97 2215 2234
intro 2235
gen 2236
mp 2172 2173 2237
= 17 0
imp 2239 89
= 5 0
imp 2241 89
= 169 1546
imp 2243 89
all 2244
imp 2245 89
imp 2246 517
all 2247
all 2248
s 226
* 2250 5
s 2251
= 386 2252
imp 2253 89
all 2254
imp 2255 89
* 1 2252
+ 2257 112
= 17 2258
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
imp 2256 2263
imp 2264 89
imp 2265 89
imp 2249 2266
imp 2267 89
imp 2268 89
imp 357 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
* 1 127
= 5 2278
imp 2279 89
imp 1354 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2277 2285
imp 448 1300
all 2287
all 2288
imp 2289 485
imp 2290 89
imp 2291 89
imp 357 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
* 1 225
= 5 2301
imp 2302 89
imp 1399 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
imp 2300 2308
all 2309
spec 558 17 1196
spec 2310 5 2311
spec 2286 1 2312
mp 496 2313 1196
* 127 246
+ 2315 1
= 2316 17
imp 2317 89
all 2318
imp 2319 89
+ 1798 127
+ 2321 1
= 2322 17
imp 2323 89
all 2324
imp 2325 89
= 2316 2321
imp 2327 89
all 2328
imp 2329 89
* 225 223
+ 2331 1
* 225 127
+ 2333 225
= 2332 2334
imp 2335 89
all 2336
imp 2337 89
+ 2334 1
= 2339 5
imp 2340 89
all 2341
imp 2342 89
= 2332 5
imp 2344 89
all 2345
imp 2346 89
imp 2343 2347
imp 2338 2348
* 362 226
+ 2350 1
= 2351 17
imp 2352 89
all 2353
imp 2354 89
= 2351 5
imp 2356 89
all 2357
imp 2358 89
imp 108 2359
imp 2355 2360
all 2361
+ 694 112
spec 125 2155 1196
spec 2362 2363 2364
spec 2349 5 2365
= 2155 2363
= 2315 1
imp 2368 2347
spec 110 2155 1196
spec 2369 2363 2370
* 17 112
+ 2372 112
= 1 2321
+ 1 127
= 2321 2375
* 127 1
= 2377 2278
spec 66 112 1196
spec 2378 17 2379
refl 2363
law 2381
subst 2376 694 2372 2380 2382
subst 2374 2363 2373 2383 2382
+ 51 17
* 112 2385
+ 51 112
* 127 2387
= 2388 1
+ 112 2372
= 128 2375
spec 15 112 1196
spec 2391 2372 2392
+ 1825 694
+ 1835 1798
= 2395 1
+ 112 694
+ 127 1798
= 2398 128
refl 2397
law 2400
subst 2399 694 2372 2380 2401
+ 1 1798
= 2395 2403
spec 53 112 1196
refl 2394
law 2406
subst 2404 1825 112 2405 2407
subst 2396 2397 2390 2402 2408
* 127 415
+ 1835 2377
= 2410 2411
* 225 8
* 225 1
+ 1909 2414
= 2413 2415
all 2416
spec 74 112 1196
spec 2417 51 2418
spec 2412 17 2419
subst 2389 2394 2390 2409 2420
subst 2389 2390 2373 2393 2421
= 2315 2377
= 246 1
+ 17 51
+ 1 112
= 113 2426
spec 15 17 1196
spec 2427 51 2428
+ 112 51
= 1 2430
= 2430 1
+ 17 0
s 2433
+ 112 0
s 2435
= 2436 193
add0 17
law 2438
refl 2434
law 2440
subst 2437 2433 17 2439 2441
addS 17 0
law 2443
subst 2432 2434 168 2442 2444
refl 2425
law 2446
subst 2431 2425 168 2445 2447
subst 2424 2425 2385 2429 2448
refl 2155
law 2450
subst 2423 168 2385 2449 2451
subst 2368 2386 2373 2422 2452
subst 2368 2373 2363 2384 2453
mp 2367 2371 2454
mp 2330 2366 2455
* 5 127
+ 2457 1
= 2458 17
imp 2459 89
all 2460
imp 2461 89
= 2322 2457
imp 2463 89
all 2464
imp 2465 89
* 17 225
= 2339 2467
imp 2468 89
all 2469
imp 2470 89
+ 2467 1
= 2472 5
imp 2473 89
all 2474
imp 2475 89
imp 2476 2343
imp 2471 2477
* 362 225
+ 2479 362
+ 2480 1
= 2481 17
imp 2482 89
all 2483
imp 2484 89
= 2481 5
imp 2486 89
all 2487
imp 2488 89
imp 108 2489
imp 2485 2490
all 2491
spec 125 2363 1196
spec 2492 548 2493
spec 2478 5 2494
+ 5 5
+ 2496 1
= 2497 2457
imp 2498 89
all 2499
imp 2500 89
= 2322 2496
imp 2502 89
all 2503
imp 2504 89
+ 17 17
= 2339 2506
imp 2507 89
all 2508
imp 2509 89
+ 2506 1
= 2511 5
imp 2512 89
all 2513
imp 2514 89
imp 2515 2343
imp 2510 2516
+ 1 1
spec 2492 2518 2493
spec 2517 548 2519
+ 2333 1
= 2521 17
imp 2522 89
all 2523
imp 2524 89
= 2339 18
imp 2526 89
all 2527
imp 2528 89
imp 1818 2529
imp 2525 2530
+ 2479 1
= 2532 112
imp 2533 89
all 2534
imp 2535 89
+ 2479 17
+ 2537 1
= 2538 135
imp 2539 89
all 2540
imp 2541 89
imp 108 2542
imp 2536 2543
all 2544
* 449 362
+ 2546 1
= 2547 112
imp 2548 89
all 2549
imp 2550 89
+ 2546 17
+ 2552 1
= 2553 135
imp 2554 89
all 2555
imp 2556 89
imp 108 2557
imp 2551 2558
all 2559
all 2560
spec 144 694 1196
spec 2561 1 2562
spec 2545 112 2563
spec 2531 1 2564
= 2521 5
imp 2566 89
all 2567
imp 2568 89
imp 1354 2569
spec 2570 1 1196
mp 547 2571 1196
mp 1807 2565 2572
= 1810 2333
imp 2574 89
all 2575
imp 2576 89
imp 2569 1818
imp 2577 2578
= 1917 17
imp 2580 89
all 2581
imp 2582 89
= 1917 5
imp 2584 89
all 2585
imp 2586 89
imp 108 2587
imp 2583 2588
all 2589
spec 125 112 1196
spec 2590 694 2591
spec 2579 1 2592
= 1810 1872
imp 2594 89
all 2595
imp 2596 89
imp 1881 1818
imp 2597 2598
spec 2590 1825 2591
spec 2599 694 2600
= 112 1825
= 127 1
imp 2603 1818
spec 110 112 1196
spec 2604 1825 2605
= 1 1835
refl 1825
law 2608
subst 2607 1825 112 2405 2609
mp 2602 2606 2610
mp 1839 2601 2611
= 1803 1798
imp 2613 89
all 2614
imp 2615 89
= 1873 2333
imp 2617 89
all 2618
imp 2619 89
imp 2569 1881
imp 2620 2621
* 362 51
+ 2623 1
= 2624 17
imp 2625 89
all 2626
imp 2627 89
= 2624 5
imp 2629 89
all 2630
imp 2631 89
imp 108 2632
imp 2628 2633
all 2634
spec 125 1825 1196
spec 2635 694 2636
spec 2622 694 2637
= 1873 1909
imp 2639 89
all 2640
imp 2641 89
imp 629 2642
imp 1906 2643
= 1917 362
imp 2645 89
all 2646
imp 2647 89
* 362 5
= 1923 2649
imp 2650 89
all 2651
imp 2652 89
imp 108 2653
imp 2648 2654
all 2655
+ 449 1
= 2657 112
imp 2658 89
all 2659
imp 2660 89
* 449 17
+ 2662 1
= 2663 148
imp 2664 89
all 2665
imp 2666 89
imp 108 2667
imp 2661 2668
all 2669
all 2670
spec 157 112 1196
spec 2671 112 2672
spec 2656 51 2673
spec 2644 17 2674
spec 92 112 1196
mp 1895 2675 2676
= 0 17
imp 2678 89
= 2 112
imp 2680 89
all 2681
imp 2682 89
= 0 1
imp 2684 89
imp 2685 629
imp 97 2686
spec 210 0 1196
spec 2687 17 2688
spec 97 17 1196
mp 2683 2689 2690
refl 0
law 2692
subst 191 0 17 1196 2693
mp 2239 1196 2694
intro 2695
mp 2679 2691 2696
mp 819 2677 2697
mp 1869 2638 2698
= 694 694
= 1798 1
imp 2701 2569
spec 110 694 1196
spec 2702 694 2703
refl 694
law 2705
mp 2700 2704 2706
mp 2616 2699 2707
mp 1869 2612 2708
mp 1802 2593 2709
mp 1807 2710 2572
mp 885 2573 2711
mp 2505 2520 2712
* 5 341
+ 2714 1
= 2715 2457
imp 2716 89
all 2717
imp 2718 89
= 2497 2714
imp 2720 89
all 2721
imp 2722 89
* 17 341
= 2511 2724
imp 2725 89
all 2726
imp 2727 89
+ 2724 1
= 2729 5
imp 2730 89
all 2731
imp 2732 89
imp 2733 2515
imp 2728 2734
+ 112 112
+ 2736 1
= 2737 17
imp 2738 89
all 2739
imp 2740 89
= 2737 5
imp 2742 89
all 2743
imp 2744 89
imp 108 2745
imp 2741 2746
all 2747
* 1 341
spec 125 2518 1196
spec 2748 2749 2750
spec 2735 548 2751
= 2518 2749
= 2496 1
imp 2754 2515
spec 110 2518 1196
spec 2755 2749 2756
= 1 2714
= 2714 1
+ 51 51
* 1 2760
* 5 2760
= 2762 1
+ 52 52
* 5 51
+ 2765 2765
= 2766 1
+ 1 52
+ 5 2765
= 2769 8
spec 53 1 1196
refl 2768
law 2772
subst 2770 52 1 2771 2773
+ 1 2765
= 2766 2775
refl 2764
law 2777
subst 2776 52 1 2771 2778
subst 2767 2768 2518 2774 2779
* 5 415
+ 2765 59
= 2781 2782
spec 74 1 1196
spec 73 51 2784
spec 2783 51 2785
subst 2763 2764 2518 2780 2786
= 2714 59
= 1 2760
= 2760 1
+ 51 0
s 2791
= 2792 193
add0 51
law 2794
refl 2792
law 2796
subst 2793 2791 51 2795 2797
addS 51 0
law 2799
subst 2790 2792 341 2798 2800
refl 2760
law 2802
subst 2789 2760 341 2801 2803
refl 2749
law 2805
subst 2788 341 2760 2804 2806
subst 2759 2761 2518 2787 2807
subst 2758 2749 2518 2808 2806
mp 2753 2757 2809
mp 2723 2752 2810
= 2458 2457
imp 2812 89
all 2813
imp 2814 89
= 2729 2467
imp 2816 89
all 2817
imp 2818 89
imp 2476 2733
imp 2819 2820
* 112 341
+ 2822 1
= 2823 17
imp 2824 89
all 2825
imp 2826 89
= 2823 5
imp 2828 89
all 2829
imp 2830 89
imp 108 2831
imp 2827 2832
all 2833
spec 125 2749 1196
spec 2834 548 2835
spec 2821 548 2836
= 2729 69
imp 2838 89
all 2839
imp 2840 89
imp 1965 2841
imp 2079 2842
= 1093 148
imp 2844 89
all 2845
imp 2846 89
imp 108 2847
imp 1891 2848
all 2849
spec 157 1 1196
spec 156 1 2851
spec 2850 341 2852
spec 2843 112 2853
spec 92 1 1196
mp 92 2854 2855
= 51 112
imp 2857 89
imp 1967 1965
imp 629 2859
spec 210 51 1196
spec 2860 112 2861
= 0 112
imp 2863 89
= 2 127
imp 2865 89
all 2866
imp 2867 89
spec 2687 112 2688
spec 97 112 1196
mp 2868 2869 2870
= 112 0
subst 191 0 112 1196 2693
mp 2872 1196 2873
intro 2874
mp 2864 2871 2875
mp 705 2862 2876
= 112 51
refl 51
law 2879
subst 411 51 112 1196 2880
mp 2878 1196 2881
intro 2882
mp 2858 2877 2883
mp 1646 2856 2884
mp 2719 2837 2885
= 548 548
= 2457 1
imp 2888 2476
spec 110 548 1196
spec 2889 548 2890
refl 548
law 2892
mp 2887 2891 2893
mp 2815 2886 2894
mp 2719 2811 2895
mp 2501 2713 2896
mp 2466 2495 2897
= 548 5
spec 2889 5 2890
refl 5
law 2901
subst 1118 5 548 1196 2902
mp 2899 2900 2903
mp 2462 2898 2904
mp 2326 2456 2905
intro 2906
mp 549 1196 1196
intro 2908
intro 2909
mp 551 1196 2910
intro 2911
dne 2912
mp 549 2907 2913
intro 2914
mp 547 1196 1196
intro 2916
intro 2917
mp 551 1196 2918
intro 2919
dne 2920
mp 547 2915 2921
intro 2922
mp 552 2923 1196
mp 2320 1196 2924
intro 2925
gen 2926
mp 554 2314 2927
intro 2928
dne 2929
mp 2160 1196 2930
intro 2931
* 127 6
+ 2933 1
= 2934 17
imp 2935 89
all 2936
imp 2937 89
subst 1118 5 0 1196 2902
= 1847 1
= 1825 1
imp 2941 1844
spec 110 1847 1196
spec 2942 1 2943
= 1 5
imp 1060 465
all 2946
all 2947
= 1128 1065
imp 2949 89
all 2950
imp 2951 89
+ 1070 225
= 17 2953
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
imp 2952 2958
imp 2959 89
imp 2960 89
imp 2948 2961
imp 2962 89
imp 2963 89
imp 357 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 2948 1079
imp 2973 89
imp 2974 89
imp 357 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 1060 517
all 2984
all 2985
= 224 1065
imp 2987 89
all 2988
imp 2989 89
+ 1070 127
= 17 2991
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
imp 2990 2996
imp 2997 89
imp 2998 89
imp 2986 2999
imp 3000 89
imp 3001 89
imp 357 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 2986 1079
imp 3011 89
imp 3012 89
imp 357 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 104
imp 3010 3022
imp 1060 1300
all 3024
all 3025
imp 3026 2999
imp 3027 89
imp 3028 89
imp 357 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 3026 1079
imp 3038 89
imp 3039 89
imp 357 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3048 104
imp 3037 3049
all 3050
spec 1403 51 1404
spec 3051 1 3052
spec 3023 17 3053
= 193 51
subst 3055 0 5 2939 2880
subst 1777 6 51 3056 1196
mp 2983 3054 3057
spec 1090 17 1196
mp 2972 3058 3059
subst 2945 1 17 3060 2232
subst 2941 17 1 3061 1856
mp 2940 2944 3062
subst 2938 0 5 2939 3063
mp 2160 1196 3064
intro 3065
mp 2242 2932 3066
intro 3067
dne 3068
mp 2160 1196 3069
intro 3070
* 5 246
+ 3072 1
= 3073 17
imp 3074 89
all 3075
imp 3076 89
subst 1107 17 0 1196 1979
* 0 168
+ 3079 1
= 3080 0
imp 3081 89
all 3082
imp 3083 89
* 0 246
+ 3085 1
= 3086 0
imp 3087 89
all 3088
imp 3089 89
= 3086 5
imp 3091 89
all 3092
imp 3093 89
imp 97 3094
imp 3090 3095
* 0 223
+ 3097 1
= 3098 17
imp 3099 89
all 3100
imp 3101 89
= 3098 5
imp 3103 89
all 3104
imp 3105 89
imp 108 3106
imp 3102 3107
all 3108
* 0 6
spec 125 3110 1196
spec 3109 0 3111
spec 3096 1 3112
= 3110 0
= 3079 1
imp 3115 3094
spec 110 3110 1196
spec 3116 0 3117
+ 51 5
* 0 3119
spec 49 3119 1196
= 3079 48
= 168 1
+ 5 51
= 25 42
spec 15 5 1196
spec 3125 51 3126
= 1 2425
= 2425 1
+ 5 0
s 3130
= 2434 193
add0 5
law 3133
refl 3131
law 3135
subst 3132 3130 5 3134 3136
addS 5 0
law 3138
subst 3129 3131 6 3137 3139
refl 3124
law 3141
subst 3128 3124 6 3140 3142
subst 3123 3124 3119 3127 3143
refl 3110
law 3145
subst 3122 6 3119 3144 3146
subst 3115 3120 0 3121 3147
mp 3114 3118 3148
mp 3084 3113 3149
mp 97 3150 2234
subst 3077 0 17 3078 3151
mp 2160 1196 3152
intro 3153
mp 2240 3071 3154
intro 3155
dne 3156
intro 3157
gen 3158
intro 3159
gen 3160
mp 2164 2238 3161
intro 3162
gen 3163
mp 1102 2154 3164
intro 3165
imp 1060 382
all 3167
all 3168
imp 3169 1079
imp 3170 89
imp 3171 89
imp 357 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
spec 56 1 1196
* 112 127
s 3182
+ 3183 1
= 3184 1065
imp 3185 89
all 3186
imp 3187 89
+ 1070 3182
= 17 3189
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
imp 3188 3194
imp 3195 89
imp 3196 89
imp 3169 3197
imp 3198 89
imp 3199 89
imp 357 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
imp 410 3208
spec 1050 1 1196
spec 1049 0 3210
spec 3209 51 3211
spec 620 1 1196
mp 620 3212 3213
subst 3180 55 1 3181 3214
gen 3215
mp 1091 3166 3216
intro 3217
imp 496 89
all 3219
imp 3220 89
imp 1054 3221
all 3222
imp 410 89
all 3224
imp 3225 89
ind 1054
spec 3224 51 1196
mp 620 3228 3213
intro 3229
mp 3226 3227 3230
imp 2277 89
all 3232
imp 3233 89
* 1 17
spec 3232 3235 1196
* 112 362
s 3237
+ 3238 1
= 3239 2252
imp 3240 89
all 3241
imp 3242 89
+ 2257 3237
= 17 3244
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
imp 3243 3249
imp 3250 89
imp 3251 89
imp 2249 3252
imp 3253 89
imp 3254 89
imp 357 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 547 3263
* 112 449
s 3265
+ 3266 1
= 3267 471
imp 3268 89
all 3269
imp 3270 89
+ 476 3265
= 17 3272
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
imp 3271 3277
imp 3278 89
imp 3279 89
imp 2289 3280
imp 3281 89
imp 3282 89
imp 357 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 1683 3291
all 3292
spec 1050 17 1196
spec 3293 5 3294
spec 3264 1 3295
mp 1020 3296 1196
mp 1047 3236 3297
intro 3298
mp 3234 1196 3299
intro 3300
gen 3301
mp 1053 1196 3302
intro 3303
dne 3304
intro 3305
gen 3306
mp 3223 3231 3307
gen 3308
mp 1056 3218 3309
intro 3310
* 127 362
s 3312
+ 3313 1
= 3314 2252
imp 3315 89
all 3316
imp 3317 89
+ 2257 3312
= 17 3319
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
imp 3318 3324
imp 3325 89
imp 3326 89
imp 2249 3327
imp 3328 89
imp 3329 89
imp 357 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
= 169 1599
imp 3339 89
all 3340
imp 3341 89
imp 3342 1300
all 3343
all 3344
* 225 449
s 3346
+ 3347 1
s 444
* 3349 5
s 3350
= 3348 3351
imp 3352 89
all 3353
imp 3354 89
* 1 3351
+ 3356 3346
= 17 3357
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
imp 3355 3362
imp 3363 89
imp 3364 89
imp 3345 3365
imp 3366 89
imp 3367 89
imp 357 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
= 7 722
imp 3377 89
all 3378
imp 3379 89
* 1 722
+ 3381 5
= 362 3382
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
imp 3380 3387
imp 3388 89
imp 3389 292
imp 3342 3390
all 3391
all 3392
imp 3393 89
imp 3364 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
all 3400
s 1546
* 3402 5
s 3403
= 386 3404
imp 3405 89
all 3406
imp 3407 89
* 1 3404
+ 3409 112
= 17 3410
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
imp 3408 3415
imp 3416 89
s 971
= 169 3418
imp 3419 89
all 3420
imp 3421 89
imp 852 292
imp 3422 3423
all 3424
all 3425
imp 3426 89
imp 3417 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
* 17 127
= 971 940
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
imp 938 3441
imp 3442 89
imp 3443 292
imp 932 3444
all 3445
all 3446
imp 3447 89
imp 928 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
all 3456
all 3457
spec 963 5 1196
spec 3458 1 3459
spec 961 246 3460
spec 3435 3436 3461
imp 3422 1374
all 3463
all 3464
* 362 501
s 3466
+ 3467 1
= 3468 3404
imp 3469 89
all 3470
imp 3471 89
+ 3409 3466
= 17 3473
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
imp 3472 3478
imp 3479 89
imp 3480 89
imp 3465 3481
imp 3482 89
imp 3483 89
imp 357 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
s 1358
= 169 3493
imp 3494 89
all 3495
imp 3496 89
v n11
* 5 3498
s 3499
+ 3500 1
= 3501 368
imp 3502 89
all 3503
imp 3504 89
+ 373 3499
= 127 3506
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
imp 3505 3511
imp 3512 89
imp 292 3513
imp 3497 3514
all 3515
all 3516
* 449 971
s 3518
+ 3519 1
s 1599
* 3521 5
s 3522
= 3520 3523
imp 3524 89
all 3525
imp 3526 89
* 1 3523
+ 3528 3518
= 17 3529
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
imp 3527 3534
imp 3535 89
imp 3536 89
imp 3517 3537
imp 3538 89
imp 3539 89
imp 357 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
= 112 350
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
imp 348 3553
imp 3554 89
= 225 285
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
imp 283 3560
imp 3561 89
= 225 1366
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
imp 1365 3567
imp 3568 89
imp 3562 3569
imp 3422 3570
all 3571
all 3572
= 112 3473
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
imp 3472 3578
imp 3579 89
imp 3580 89
imp 3573 3581
imp 3582 89
imp 3583 89
imp 3555 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
spec 3546 5 1196
spec 3587 1 1196
s 2028
= 342 3592
imp 3593 89
all 3594
imp 3595 89
* 1 3592
+ 3597 51
= 127 3598
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
imp 3596 3603
imp 3604 89
= 415 444
imp 3606 89
all 3607
imp 3608 89
= 415 1546
imp 3610 89
all 3611
imp 3612 89
s 2060
= 7 3614
imp 3615 89
all 3616
imp 3617 89
* 1 3614
+ 3619 5
= 225 3620
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
imp 3618 3625
imp 3626 89
s 2018
= 7 3628
imp 3629 89
all 3630
imp 3631 89
* 1 3628
+ 3633 5
= 112 3634
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
imp 3632 3639
imp 3640 89
imp 3627 3641
imp 3613 3642
spec 3392 0 1196
spec 3643 51 3644
spec 419 225 1196
mp 3609 3645 3646
mp 3605 3647 1196
mp 357 1196 3648
= 5 449
imp 3650 89
* 366 225
s 3652
= 1287 3653
imp 3654 89
all 3655
imp 3656 89
* 1 3653
+ 3658 1285
= 362 3659
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
imp 3657 3664
imp 3665 89
+ 366 1
= 3667 1599
imp 3668 89
all 3669
imp 3670 89
s 246
+ 3672 1
= 3673 3418
imp 3674 89
all 3675
imp 3676 89
* 3672 362
s 3678
= 7 3679
imp 3680 89
all 3681
imp 3682 89
* 1 3679
+ 3684 5
= 449 3685
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
imp 3683 3690
imp 3691 89
* 3672 127
s 3693
= 7 3694
imp 3695 89
all 3696
imp 3697 89
* 1 3694
+ 3699 5
= 225 3700
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
imp 3698 3705
imp 3706 89
imp 3692 3707
imp 3677 3708
* 1 501
imp 947 3389
imp 3497 3711
all 3712
spec 3713 6 1196
spec 3709 3710 3714
= 386 5
imp 3716 89
all 3717
imp 3718 89
= 3673 6
imp 3720 89
all 3721
imp 3722 89
imp 3719 3723
spec 175 6 1196
spec 3724 449 3725
mp 1284 3726 1196
mp 3671 3715 3727
= 386 971
imp 3729 89
all 3730
imp 3731 89
* 246 362
s 3733
= 7 3734
imp 3735 89
all 3736
imp 3737 89
* 1 3734
+ 3739 5
= 449 3740
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
imp 3738 3745
imp 3746 89
= 1361 3679
imp 3748 89
all 3749
imp 3750 89
+ 3684 1359
= 449 3752
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
imp 3751 3757
imp 3758 89
imp 3747 3759
imp 3732 3760
= 169 1358
imp 3762 89
all 3763
imp 3764 89
* 366 449
s 3766
= 3501 3767
imp 3768 89
all 3769
imp 3770 89
* 1 3767
+ 3772 3499
= 501 3773
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
imp 3771 3778
imp 3779 89
imp 947 3780
imp 3765 3781
all 3782
spec 3783 5 1196
spec 3761 1 3784
mp 1284 3785 1196
all 3713
s 3498
= 169 3788
imp 3789 89
all 3790
imp 3791 89
imp 3792 981
all 3793
all 3794
= 386 3418
imp 3796 89
all 3797
imp 3798 89
imp 333 3747
imp 3799 3800
imp 3795 3801
v n12
s 3803
= 169 3804
imp 3805 89
all 3806
imp 3807 89
* 168 971
s 3809
= 7 3810
imp 3811 89
all 3812
imp 3813 89
* 1 3810
+ 3815 5
= 1358 3816
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
imp 3814 3821
imp 3822 89
imp 3823 947
imp 3808 3824
all 3825
all 3826
imp 3389 947
imp 3497 3828
imp 3827 3829
all 3830
* 168 1358
s 3832
= 7 3833
imp 3834 89
all 3835
imp 3836 89
* 1 3833
+ 3838 5
= 3498 3839
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
imp 3837 3844
imp 3845 89
imp 3846 980
imp 837 3847
all 3848
all 3849
imp 852 980
imp 988 3851
imp 3850 3852
all 3853
all 3854
* 168 3498
s 3856
= 7 3857
imp 3858 89
all 3859
imp 3860 89
* 1 3857
+ 3862 5
= 3803 3863
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
imp 3861 3868
imp 3869 89
= 1358 845
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
imp 843 3875
imp 3876 89
imp 3870 3877
imp 837 3878
all 3879
all 3880
= 501 893
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
imp 891 3886
imp 3887 89
imp 3888 3823
imp 988 3889
imp 3881 3890
all 3891
all 3892
all 3893
* 168 3803
s 3895
= 7 3896
imp 3897 89
all 3898
imp 3899 89
v n13
* 1 3896
+ 3902 5
= 3901 3903
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
imp 3900 3908
imp 3909 89
imp 3910 852
imp 837 3911
all 3912
all 3913
imp 995 3846
imp 988 3915
imp 3914 3916
all 3917
all 3918
all 3919
all 3920
v n14
= 3922 973
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
imp 970 3927
imp 3928 89
imp 3929 852
imp 837 3930
all 3931
all 3932
= 3803 845
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
imp 843 3938
imp 3939 89
imp 995 3940
imp 988 3941
imp 3933 3942
all 3943
all 3944
all 3945
all 3946
all 3947
spec 1004 225 1196
spec 3948 127 3949
spec 3921 112 3950
spec 3894 17 3951
spec 3855 1546 3952
spec 3831 5 3953
spec 3802 1 3954
mp 3787 3955 1196
mp 3342 3956 1196
mp 292 3957 1196
mp 3389 3786 3958
mp 3666 3728 3959
intro 3960
= 25 501
imp 3962 89
all 3963
imp 3964 89
imp 2043 89
imp 3966 3719
imp 121 3967
spec 210 5 1196
spec 3968 449 3969
= 386 6
imp 3971 89
all 3972
imp 3973 89
imp 3974 121
spec 652 5 1196
spec 3975 449 3976
mp 3342 3977 1196
mp 3965 3970 3978
mp 3651 3979 1196
mp 1284 3961 3980
mp 1299 1196 3981
intro 3982
* 17 1358
s 3984
+ 3985 1
s 6
* 3987 127
s 3988
= 3986 3989
imp 3990 89
all 3991
imp 3992 89
* 1 3989
+ 3994 3984
= 225 3995
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
imp 3993 4000
imp 4001 89
subst 1118 5 449 1196 2902
s 3418
* 4004 127
s 4005
= 1361 4006
imp 4007 89
all 4008
imp 4009 89
* 1 4006
+ 4011 1359
= 225 4012
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
imp 4010 4017
imp 4018 89
* 1599 112
s 4020
= 7 4021
imp 4022 89
all 4023
imp 4024 89
* 1 4021
+ 4026 5
= 127 4027
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
imp 4025 4032
imp 4033 89
= 1547 4021
imp 4035 89
all 4036
imp 4037 89
+ 4026 449
= 127 4039
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
imp 4038 4044
imp 4045 89
* 3418 127
s 4047
= 1600 4048
imp 4049 89
all 4050
imp 4051 89
* 1 4048
+ 4053 501
= 225 4054
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
imp 4052 4059
imp 4060 89
= 7 4048
imp 4062 89
all 4063
imp 4064 89
+ 4053 5
= 225 4066
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
imp 4065 4071
imp 4072 89
= 449 1
imp 4073 4074
imp 4061 4075
* 3493 225
s 4077
= 169 4078
imp 4079 89
all 4080
imp 4081 89
* 1 4078
+ 4083 17
= 362 4084
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
imp 4082 4089
imp 4090 89
= 7 4078
imp 4092 89
all 4093
imp 4094 89
+ 4083 5
= 362 4096
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
imp 4095 4101
imp 4102 89
imp 4103 104
imp 4091 4104
all 4105
= 169 3734
imp 4107 89
all 4108
imp 4109 89
+ 3739 17
= 449 4111
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
imp 4110 4116
imp 4117 89
imp 3747 104
imp 4118 4119
all 4120
all 4121
= 501 314
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
imp 312 4127
imp 4128 89
= 501 326
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
imp 325 4134
imp 4135 89
imp 4136 104
imp 4129 4137
all 4138
all 4139
all 4140
spec 339 112 1196
spec 4141 17 4142
spec 4122 449 4143
spec 4106 362 4144
spec 4076 1 4145
* 1599 225
s 4147
= 1547 4148
imp 4149 89
all 4150
imp 4151 89
* 1 4148
+ 4153 449
= 362 4154
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
imp 4152 4159
imp 4160 89
= 1600 1599
imp 4162 89
all 4163
imp 4164 89
+ 3418 1
= 4166 3418
imp 4167 89
all 4168
imp 4169 89
* 3418 362
s 4171
= 7 4172
imp 4173 89
all 4174
imp 4175 89
* 1 4172
+ 4177 5
= 449 4178
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
imp 4176 4183
imp 4184 89
imp 4185 4073
imp 4170 4186
spec 3713 449 1196
spec 4187 362 4188
spec 92 1546 1196
mp 4165 4189 4190
mp 4161 4191 1196
mp 4046 4146 4192
= 169 766
imp 4194 89
all 4195
imp 4196 89
* 1 766
+ 4198 17
= 225 4199
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
imp 4197 4204
imp 4205 89
subst 4206 5 449 1196 1196
mp 4034 4193 4207
subst 4019 362 1 4208 1196
subst 4002 449 5 4003 4209
mp 1299 1196 4210
intro 4211
mp 3651 3983 4212
intro 4213
dne 4214
intro 4215
intro 4216
gen 4217
gen 4218
mp 3345 1196 4219
mp 3364 4220 1196
intro 4221
mp 3367 3649 4222
intro 4223
mp 3370 3591 4224
intro 4225
mp 3589 3590 4226
intro 4227
intro 4228
mp 3393 1196 1196
intro 4230
intro 4231
mp 3395 1196 4232
intro 4233
dne 4234
mp 3393 4229 4235
intro 4236
mp 3364 1196 1196
intro 4238
intro 4239
mp 3395 1196 4240
intro 4241
dne 4242
mp 3364 4237 4243
intro 4244
mp 3396 4245 1196
mp 3548 1196 4246
intro 4247
gen 4248
mp 3398 1196 4249
intro 4250
dne 4251
mp 3492 1196 4252
intro 4253
gen 4254
mp 3401 3462 4255
intro 4256
dne 4257
intro 4258
mp 928 1196 1196
intro 4260
intro 4261
mp 1010 1196 4262
intro 4263
dne 4264
mp 928 4259 4265
intro 4266
mp 1008 1196 1196
intro 4268
intro 4269
mp 1010 1196 4270
intro 4271
dne 4272
mp 1008 4267 4273
intro 4274
mp 1011 1196 1196
intro 4276
intro 4277
mp 1013 1196 4278
intro 4279
dne 4280
mp 1011 4275 4281
intro 4282
mp 357 1196 1196
intro 4284
intro 4285
mp 1013 1196 4286
intro 4287
dne 4288
mp 357 4283 4289
intro 4290
mp 1014 4291 1196
mp 3376 1196 4292
intro 4293
gen 4294
mp 1016 1196 4295
intro 4296
dne 4297
mp 3338 1196 4298
intro 4299
gen 4300
mp 1019 1196 4301
intro 4302
dne 4303
intro 4304
gen 4305
gen 4306
gen 4307
mp 1051 3311 4308
intro 4309
* 246 449
s 4311
= 7 4312
imp 4313 89
all 4314
imp 4315 89
* 1 4312
+ 4317 5
= 501 4318
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
imp 4316 4323
imp 4324 89
imp 4325 89
all 4326
imp 980 89
all 4328
imp 4329 89
= 1358 285
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
imp 283 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
all 4340
spec 442 362 1196
spec 4341 225 4342
spec 4330 5 4343
= 169 4312
imp 4345 89
all 4346
imp 4347 89
+ 4317 17
= 501 4349
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
imp 4348 4354
imp 4355 89
* 223 501
s 4357
= 7 4358
imp 4359 89
all 4360
imp 4361 89
* 1 4358
+ 4363 5
= 971 4364
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
imp 4362 4369
imp 4370 89
= 169 725
imp 4372 89
all 4373
imp 4374 89
* 1 725
+ 4376 17
= 362 4377
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
imp 4375 4382
imp 4383 89
= 7 725
imp 4385 89
all 4386
imp 4387 89
+ 4376 5
= 362 4389
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
imp 4388 4394
imp 4395 89
* 223 362
s 4397
= 169 4398
imp 4399 89
all 4400
imp 4401 89
* 1 4398
+ 4403 17
= 449 4404
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
imp 4402 4409
imp 4410 89
= 7 4398
imp 4412 89
all 4413
imp 4414 89
+ 4403 5
= 449 4416
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
imp 4415 4421
imp 4422 89
imp 4423 104
imp 4411 4424
* 226 449
s 4426
= 169 4427
imp 4428 89
all 4429
imp 4430 89
* 1 4427
+ 4432 17
= 501 4433
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
imp 4431 4438
imp 4439 89
= 7 4427
imp 4441 89
all 4442
imp 4443 89
+ 4432 5
= 501 4445
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
imp 4444 4450
imp 4451 89
imp 4452 104
imp 4440 4453
all 4454
* 246 501
s 4456
= 169 4457
imp 4458 89
all 4459
imp 4460 89
* 1 4457
+ 4462 17
= 971 4463
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
imp 4461 4468
imp 4469 89
= 7 4457
imp 4471 89
all 4472
imp 4473 89
+ 4462 5
= 971 4475
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
imp 4474 4480
imp 4481 89
imp 4482 104
imp 4470 4483
all 4484
all 4485
= 1358 314
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
imp 312 4491
imp 4492 89
= 1358 326
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
imp 325 4498
imp 4499 89
imp 4500 104
imp 4493 4501
all 4502
all 4503
all 4504
spec 339 225 1196
spec 4505 127 4506
spec 4486 17 4507
spec 4455 1 4508
spec 4425 5 4509
= 386 127
imp 4511 89
all 4512
imp 4513 89
= 224 225
imp 4515 89
all 4516
imp 4517 89
imp 4371 4423
imp 4518 4519
imp 932 3824
all 4521
spec 4522 17 1196
spec 4520 1 4523
mp 4514 4524 1196
mp 4325 4525 1196
mp 4396 4510 4526
mp 4384 4527 1196
subst 4371 1 5 4528 1196
mp 4356 1196 4529
intro 4530
gen 4531
mp 4327 4344 4532
intro 4533
dne 4534
intro 4535
intro 4536
intro 4537
gen 4538
gen 4539
gen 4540
gen 4541
gen 4542
gen 4543
gen 4544
mp 1005 4310 4545
intro 4546
imp 709 668
imp 629 4548
all 4549
+ 225 17
+ 4551 1
= 4552 5
imp 4553 89
all 4554
imp 4555 89
imp 4556 89
imp 4550 4557
imp 4558 89
imp 4559 89
imp 629 4560
imp 4561 89
imp 4562 89
all 4563
+ 362 112
+ 4565 1
= 4566 5
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
imp 671 4571
imp 4572 89
imp 4573 89
imp 629 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
spec 681 113 1196
spec 4579 5 4580
imp 980 292
imp 500 4582
all 4583
all 4584
imp 4585 89
imp 571 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
imp 947 900
imp 932 4595
all 4596
all 4597
imp 4598 89
all 4599
imp 1545 668
imp 629 4601
all 4602
imp 980 900
imp 500 4604
all 4605
all 4606
imp 4607 89
all 4608
imp 4609 89
imp 2587 4610
imp 4603 4611
imp 629 4612
= 2657 5
imp 4614 89
all 4615
imp 4616 89
imp 3823 900
imp 837 4618
all 4619
all 4620
imp 4621 89
all 4622
imp 4623 89
imp 4617 4624
imp 671 4625
imp 629 4626
all 4627
+ 501 1
= 4629 5
imp 4630 89
all 4631
imp 4632 89
= 3498 845
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
imp 843 4638
imp 4639 89
imp 4640 900
imp 837 4641
all 4642
all 4643
imp 4644 89
all 4645
imp 4646 89
imp 4633 4647
imp 671 4648
imp 629 4649
all 4650
all 4651
spec 913 127 1196
spec 4652 112 4653
spec 4628 17 4654
spec 4613 1 4655
mp 629 4656 1196
mp 4550 4657 1196
= 1810 4551
imp 4659 89
all 4660
imp 4661 89
= 1917 4565
imp 4663 89
all 4664
imp 4665 89
imp 4570 2587
imp 4666 4667
= 2657 17
imp 4669 89
all 4670
imp 4671 89
imp 108 4617
imp 4672 4673
all 4674
+ 127 5
spec 125 127 1196
spec 4675 4676 4677
spec 4668 1 4678
= 4676 4676
spec 4660 5 1196
refl 4676
law 4682
mp 4680 4681 4683
intro 4684
mp 4662 4679 4685
mp 4556 4686 1196
mp 1818 4658 4687
= 1128 1305
imp 4689 89
all 4690
imp 4691 89
+ 1310 225
= 17 4693
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
imp 4692 4698
imp 4699 89
imp 3823 292
imp 1284 4701
all 4702
all 4703
imp 4704 89
imp 4700 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
* 226 112
s 4714
= 224 4715
imp 4716 89
all 4717
imp 4718 89
* 1 4715
+ 4720 127
= 5 4721
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
imp 4719 4726
imp 4727 89
= 127 3382
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
imp 3380 4733
imp 4734 89
= 112 3382
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
imp 3380 4740
imp 4741 89
imp 4735 4742
imp 500 4743
all 4744
all 4745
imp 4746 89
imp 4728 4747
imp 4748 89
imp 4749 89
all 4750
imp 1545 757
imp 629 4752
all 4753
imp 1598 823
imp 629 4755
all 4756
* 444 127
s 4758
= 169 4759
imp 4760 89
all 4761
imp 4762 89
* 1 4759
+ 4764 17
= 5 4765
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
imp 4763 4770
imp 4771 89
= 225 845
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
imp 843 4777
imp 4778 89
imp 4779 859
imp 1284 4780
all 4781
all 4782
imp 4783 89
imp 4772 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 664 4789
imp 4757 4790
imp 819 4791
imp 664 713
imp 629 4793
all 4794
= 5 4377
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 4375 4800
imp 4801 89
= 362 940
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
imp 938 4807
imp 4808 89
= 112 940
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
imp 938 4814
imp 4815 89
imp 4809 4816
imp 837 4817
all 4818
all 4819
imp 4820 89
imp 4802 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 709 4826
imp 4795 4827
imp 705 4828
all 4829
spec 875 1 1196
spec 874 5 4831
spec 4830 112 4832
spec 4792 17 4833
mp 625 4834 1196
mp 4754 4835 1196
= 4566 17
imp 4837 89
all 4838
imp 4839 89
= 113 4565
imp 4841 89
all 4842
imp 4843 89
+ 449 127
= 128 4845
imp 4846 89
all 4847
imp 4848 89
+ 4845 1
= 4850 5
imp 4851 89
all 4852
imp 4853 89
imp 4854 885
imp 4849 4855
spec 1821 4551 1822
spec 4856 5 4857
+ 17 225
= 4859 4551
spec 4842 225 1196
spec 2427 225 2428
mp 4860 4861 4862
intro 4863
mp 4844 4858 4864
mp 4840 4865 1196
mp 117 4836 4866
* 1546 5
s 4868
= 1256 4869
imp 4870 89
all 4871
imp 4872 89
* 1 4869
+ 4874 362
= 17 4875
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
imp 4873 4880
imp 4881 89
= 169 971
imp 4883 89
all 4884
imp 4885 89
imp 3846 292
imp 4886 4887
all 4888
all 4889
imp 4890 89
imp 4882 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
spec 4897 1 1196
imp 980 4742
imp 500 4901
all 4902
all 4903
imp 4904 89
imp 4728 4905
imp 4906 89
spec 4708 17 1196
mp 4728 1196 1196
= 386 501
imp 4910 89
all 4911
imp 4912 89
= 225 3740
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
imp 3738 4918
imp 4919 89
= 127 3740
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
imp 3738 4925
imp 4926 89
imp 4920 4927
imp 4913 4928
= 225 940
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
imp 938 4934
imp 4935 89
imp 4809 4936
imp 4886 4937
all 4938
spec 4939 5 1196
spec 4929 1 4940
mp 500 4941 1196
* 246 971
s 4943
= 7 4944
imp 4945 89
all 4946
imp 4947 89
* 1 4944
+ 4949 5
= 1358 4950
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
imp 4948 4955
imp 4956 89
imp 4957 4920
imp 4913 4958
imp 3846 4809
imp 4886 4960
all 4961
spec 4962 5 1196
spec 4959 1 4963
mp 500 4964 1196
mp 980 4965 1196
mp 4735 4942 4966
intro 4967
intro 4968
gen 4969
gen 4970
mp 4904 4909 4971
intro 4972
mp 4907 4908 4973
intro 4974
mp 4710 4900 4975
intro 4976
intro 4977
mp 4746 1196 1196
intro 4979
intro 4980
mp 4748 1196 4981
intro 4982
dne 4983
mp 4746 4978 4984
intro 4985
intro 4909
intro 4987
mp 4748 1196 4988
intro 4989
dne 4990
mp 4728 4986 4991
intro 4992
mp 4749 4993 1196
mp 4899 1196 4994
intro 4995
gen 4996
mp 4751 4867 4997
intro 4998
dne 4999
mp 4713 1196 5000
intro 5001
gen 5002
mp 4600 4688 5003
intro 5004
dne 5005
intro 5006
mp 4556 1196 1196
intro 5008
intro 5009
mp 4558 1196 5010
intro 5011
dne 5012
mp 4556 5007 5013
intro 5014
mp 4550 1196 1196
intro 5016
intro 5017
mp 4558 1196 5018
intro 5019
dne 5020
mp 4550 5015 5021
intro 5022
mp 4559 1196 1196
intro 5024
intro 5025
mp 4561 1196 5026
intro 5027
dne 5028
mp 4559 5023 5029
intro 5030
mp 4561 1196 1430
intro 5032
dne 5033
mp 629 5031 5034
intro 5035
mp 4562 5036 1196
mp 4594 1196 5037
intro 5038
gen 5039
mp 4564 4581 5040
intro 5041
dne 5042
gen 5043
gen 5044
gen 5045
gen 5046
mp 964 4547 5047
intro 5048
= 169 127
imp 5050 89
all 5051
imp 5052 89
imp 947 4742
imp 5053 5054
all 5055
all 5056
imp 5057 89
all 5058
imp 5059 89
imp 664 5060
all 5061
spec 5061 5 1196
mp 2079 5063 2125
intro 5064
= 169 223
imp 5066 89
all 5067
imp 5068 89
imp 5069 5054
all 5070
all 5071
imp 5072 89
all 5073
imp 5074 89
imp 764 5075
imp 5061 5076
all 5077
imp 361 901
all 5079
all 5080
imp 5081 89
all 5082
imp 5083 89
imp 2219 5084
ind 5061
= 0 285
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
imp 283 5091
imp 5092 89
imp 3389 5093
imp 361 5094
all 5095
all 5096
spec 5082 0 1196
= 169 17
imp 5099 89
all 5100
imp 5101 89
spec 181 5 1196
= 386 0
imp 5104 89
all 5105
imp 5106 89
imp 97 3719
imp 5107 5108
= 224 17
imp 5110 89
all 5111
imp 5112 89
= 224 5
imp 5114 89
all 5115
imp 5116 89
imp 108 5117
imp 5113 5118
all 5119
spec 125 6 1196
spec 5120 0 5121
spec 5109 5 5122
mp 361 5123 1196
spec 97 5 1196
mp 2219 5124 5125
mp 5102 5103 5126
intro 5127
dne 5128
intro 5129
intro 5130
gen 5131
gen 5132
mp 5097 5098 5133
intro 5134
intro 5135
mp 5085 5086 5136
= 169 226
imp 5138 89
all 5139
imp 5140 89
imp 980 859
imp 5141 5142
all 5143
all 5144
imp 5145 89
all 5146
imp 5147 89
imp 3747 89
all 5149
imp 947 89
all 5151
imp 5152 89
= 971 285
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
imp 283 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
all 5163
spec 442 225 1196
spec 5164 127 5165
spec 5153 5 5166
imp 3823 4816
imp 448 5168
all 5169
all 5170
imp 5171 89
all 5172
imp 5173 89
* 223 225
s 5175
= 169 5176
imp 5177 89
all 5178
imp 5179 89
* 1 5176
+ 5181 17
= 5 5182
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
imp 5180 5187
imp 5188 89
imp 4936 4816
imp 932 5190
all 5191
all 5192
imp 5193 89
imp 5189 5194
imp 5195 89
imp 5196 89
all 5197
imp 1545 1663
imp 629 5199
all 5200
* 226 362
s 5202
= 169 5203
imp 5204 89
all 5205
imp 5206 89
* 1 5203
+ 5208 17
= 5 5209
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
imp 5207 5214
imp 5215 89
= 362 973
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
imp 970 5221
imp 5222 89
= 112 973
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
imp 970 5228
imp 5229 89
imp 5223 5230
imp 500 5231
all 5232
all 5233
imp 5234 89
imp 5216 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
imp 1545 5240
imp 5201 5241
imp 2089 5242
= 415 362
imp 5244 89
all 5245
imp 5246 89
= 59 449
imp 5248 89
all 5249
imp 5250 89
imp 664 5251
imp 629 5252
all 5253
= 5 4349
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
imp 4348 5259
imp 5260 89
= 449 3816
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
imp 3814 5266
imp 5267 89
= 112 3816
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
imp 3814 5273
imp 5274 89
imp 5268 5275
imp 837 5276
all 5277
all 5278
imp 5279 89
imp 5261 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
imp 1598 5285
imp 5254 5286
imp 5247 5287
all 5288
= 501 845
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
imp 843 5294
imp 5295 89
imp 5296 859
imp 837 5297
all 5298
all 5299
imp 5300 89
imp 833 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 664 5306
imp 826 5307
imp 819 5308
all 5309
all 5310
spec 875 5 1196
spec 5311 112 5312
spec 5289 17 5313
spec 5243 1 5314
mp 705 5315 1196
= 8 449
imp 5317 89
all 5318
imp 5319 89
imp 5320 1663
imp 629 5321
spec 5322 1 1196
mp 629 5323 1196
= 128 362
imp 5325 89
all 5326
imp 5327 89
= 25 225
imp 5329 89
all 5330
imp 5331 89
imp 1818 108
imp 5332 5333
spec 125 1 1196
spec 124 112 5335
spec 5334 225 5336
mp 709 5337 1196
mp 5328 5338 1196
mp 1598 5324 5339
intro 5340
intro 5341
gen 5342
mp 716 5316 5343
= 2657 127
imp 5345 89
all 5346
imp 5347 89
imp 4633 108
imp 3965 5349
spec 124 362 5335
spec 5350 112 5351
* 223 449
s 5353
= 7 5354
imp 5355 89
all 5356
imp 5357 89
* 1 5354
+ 5359 5
= 501 5360
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
imp 5358 5365
imp 5366 89
= 8 501
imp 5368 89
all 5369
imp 5370 89
imp 5367 5371
= 8 971
imp 5373 89
all 5374
imp 5375 89
imp 980 5376
all 5377
= 8 1358
imp 5379 89
all 5380
imp 5381 89
imp 4337 5382
all 5383
all 5384
spec 880 362 1196
spec 5385 225 5386
spec 5378 17 5387
spec 5372 1 5388
mp 3747 5389 1196
mp 5320 5352 5390
mp 5348 5391 1196
mp 709 5344 5392
imp 3846 5230
imp 2246 5394
all 5395
all 5396
imp 5397 89
all 5398
imp 5399 89
spec 5398 1 1196
= 5 225
imp 5402 89
= 386 449
imp 5404 89
all 5405
imp 5406 89
= 362 4475
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
imp 4474 5412
imp 5413 89
= 127 4475
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
imp 4474 5419
imp 5420 89
imp 5414 5421
imp 5407 5422
= 225 3816
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
imp 3814 5428
imp 5429 89
imp 5268 5430
imp 1284 5431
all 5432
spec 5433 5 1196
spec 5423 1 5434
mp 932 5435 1196
* 246 1358
s 5437
= 7 5438
imp 5439 89
all 5440
imp 5441 89
* 1 5438
+ 5443 5
= 3498 5444
imp 5445 89
all 5446
imp 5447 89
imp 5448 89
imp 5442 5449
imp 5450 89
imp 5451 5414
imp 5407 5452
imp 3870 5268
imp 1284 5454
all 5455
spec 5456 5 1196
spec 5453 1 5457
mp 932 5458 1196
mp 3823 5459 1196
mp 4936 5436 5460
intro 5461
= 25 362
imp 5463 89
all 5464
imp 5465 89
spec 3968 225 3969
spec 3975 225 3976
mp 448 5468 1196
mp 5466 5467 5469
mp 5403 5470 1196
mp 932 5462 5471
mp 4816 1196 5472
intro 5473
* 6 501
s 5475
= 169 5476
imp 5477 89
all 5478
imp 5479 89
* 1 5476
+ 5481 17
= 127 5482
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
imp 5480 5487
imp 5488 89
subst 1118 5 225 1196 2902
* 444 971
s 5491
= 7 5492
imp 5493 89
all 5494
imp 5495 89
* 1 5492
+ 5497 5
= 1358 5498
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
imp 5496 5503
imp 5504 89
* 1546 501
s 5506
= 7 5507
imp 5508 89
all 5509
imp 5510 89
* 1 5507
+ 5512 5
= 127 5513
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
imp 5511 5518
imp 5519 89
= 224 5492
imp 5521 89
all 5522
imp 5523 89
+ 5497 127
= 1358 5525
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
imp 5524 5530
imp 5531 89
* 1546 1358
s 5533
= 1128 5534
imp 5535 89
all 5536
imp 5537 89
* 1 5534
+ 5539 225
= 3498 5540
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
imp 5538 5545
imp 5546 89
= 7 5534
imp 5548 89
all 5549
imp 5550 89
+ 5539 5
= 3498 5552
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
imp 5551 5557
imp 5558 89
imp 5559 2603
imp 5547 5560
* 1599 3498
s 5562
= 169 5563
imp 5564 89
all 5565
imp 5566 89
* 1 5563
+ 5568 17
= 3803 5569
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
imp 5567 5574
imp 5575 89
= 7 5563
imp 5577 89
all 5578
imp 5579 89
+ 5568 5
= 3803 5581
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
imp 5580 5586
imp 5587 89
imp 5588 104
imp 5576 5589
all 5590
* 246 3803
s 5592
= 169 5593
imp 5594 89
all 5595
imp 5596 89
* 1 5593
+ 5598 17
= 3901 5599
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
imp 5597 5604
imp 5605 89
= 7 5593
imp 5607 89
all 5608
imp 5609 89
+ 5598 5
= 3901 5611
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
imp 5610 5616
imp 5617 89
imp 5618 104
imp 5606 5619
all 5620
all 5621
= 3922 314
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
imp 312 5627
imp 5628 89
= 3922 326
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
imp 325 5634
imp 5635 89
imp 5636 104
imp 5629 5637
all 5638
all 5639
all 5640
spec 339 971 1196
spec 5641 501 5642
spec 5622 225 5643
spec 5591 112 5644
spec 5561 1 5645
mp 5532 5646 1196
mp 5505 5647 1196
subst 5520 112 1 5648 1196
intro 5649
* 6 1358
s 5651
= 169 5652
imp 5653 89
all 5654
imp 5655 89
* 1 5652
+ 5657 17
= 3498 5658
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
imp 5656 5663
imp 5664 89
= 1 362
refl 225
law 5667
subst 5666 225 5 5490 5668
subst 5665 5 225 5669 1196
mp 5505 5650 5670
subst 5489 225 5 5490 5671
mp 4816 1196 5672
intro 5673
mp 5403 5474 5674
intro 5675
dne 5676
intro 5677
intro 5678
gen 5679
gen 5680
mp 5171 5401 5681
intro 5682
intro 5683
mp 5193 1196 1196
intro 5685
intro 5686
mp 5195 1196 5687
intro 5688
dne 5689
mp 5193 5684 5690
intro 5691
mp 5189 1196 1196
intro 5693
intro 5694
mp 5195 1196 5695
intro 5696
dne 5697
mp 5189 5692 5698
intro 5699
mp 5196 5700 1196
mp 5400 1196 5701
intro 5702
gen 5703
mp 5198 5393 5704
intro 5705
dne 5706
mp 5174 1196 5707
intro 5708
gen 5709
mp 5150 5167 5710
intro 5711
dne 5712
mp 5148 1196 5713
intro 5714
gen 5715
mp 5059 1459 5716
intro 5717
dne 5718
intro 5719
= 25 168
imp 5721 89
all 5722
imp 5723 89
imp 186 108
imp 5724 5725
spec 124 193 5335
spec 5726 17 5727
spec 102 1 1196
mp 102 5728 5729
mp 764 5730 1196
mp 664 5720 5731
intro 5732
intro 5733
gen 5734
mp 5078 5137 5735
mp 5062 5065 5736
intro 5737
intro 5738
intro 5739
gen 5740
gen 5741
gen 5742
gen 5743
mp 914 5049 5744
intro 5745
mp 289 1196 1196
intro 5747
intro 5748
mp 291 1196 5749
intro 5750
dne 5751
+ 5 284
= 5753 127
spec 5330 284 1196
* 5 308
+ 17 5756
= 5757 1
refl 127
law 5759
subst 1212 127 285 1196 5760
spec 3125 284 3126
subst 5758 285 127 5761 5762
mp 5754 5755 5763
intro 5764
mp 5332 1196 5765
intro 5766
gen 5767
mp 288 5752 5768
intro 5769
dne 5770
intro 5771
gen 5772
gen 5773
gen 5774
gen 5775
mp 881 5746 5776
intro 5777
= 7 127
imp 5779 89
all 5780
imp 5781 89
* 6 225
s 5783
* 5784 1
* 5176 17
s 5786
= 5785 5787
imp 5788 89
all 5789
imp 5790 89
imp 5782 5791
all 5792
imp 5793 89
all 5794
imp 204 713
imp 629 5796
all 5797
* 6 362
s 5799
* 5800 1
* 3734 17
s 5802
= 5801 5803
imp 5804 89
all 5805
imp 5806 89
imp 764 5807
all 5808
imp 5809 89
all 5810
imp 5811 89
imp 5798 5812
imp 705 5813
spec 781 17 1196
spec 5814 5 5815
mp 819 5816 1196
mp 826 5817 1196
= 386 5176
imp 5819 89
all 5820
imp 5821 89
+ 5181 112
= 5 5823
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
imp 5822 5828
imp 5829 89
imp 947 4816
imp 932 5831
all 5832
all 5833
imp 5834 89
imp 5830 5835
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
* 308 5
s 5841
* 307 225
+ 5843 17
* 5842 5844
+ 225 5845
= 5846 314
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
imp 312 5851
imp 5852 89
* 5203 112
s 5854
* 5202 449
+ 5856 127
* 5855 5857
+ 449 5858
= 5859 845
imp 5860 89
all 5861
imp 5862 89
imp 5863 89
imp 843 5864
imp 5865 89
imp 852 5866
imp 837 5867
all 5868
all 5869
imp 5870 89
imp 5853 5871
imp 5872 89
s 293
* 278 127
+ 5875 5
* 5874 5876
+ 127 5877
spec 5838 5878 1196
= 25 307
imp 5880 89
all 5881
imp 5882 89
imp 121 3974
spec 175 5 1196
spec 5884 278 5885
= 128 307
imp 5887 89
all 5888
imp 5889 89
= 25 127
imp 5891 89
all 5892
imp 5893 89
= 113 225
imp 5895 89
all 5896
imp 5897 89
imp 1818 121
imp 5898 5899
spec 2014 112 2015
spec 5900 278 5901
mp 5894 5902 1196
= 2061 307
imp 5904 89
all 5905
imp 5906 89
= 128 2060
imp 5908 89
all 5909
imp 5910 89
* 51 225
= 1810 5912
imp 5913 89
all 5914
imp 5915 89
+ 5912 1
= 5917 5
imp 5918 89
all 5919
imp 5920 89
imp 5921 1818
imp 5916 5922
spec 2590 2028 2591
spec 5923 278 5924
= 112 2028
spec 2604 2028 2605
= 1 2060
spec 56 112 1196
refl 2028
law 5930
subst 5928 2028 112 5929 5931
mp 5926 5927 5932
mp 5911 5925 5933
= 415 246
imp 5935 89
all 5936
imp 5937 89
= 415 223
imp 5939 89
all 5940
imp 5941 89
= 5917 231
imp 5943 89
all 5944
imp 5945 89
imp 1818 5946
imp 5942 5947
= 415 226
imp 5949 89
all 5950
imp 5951 89
= 2019 521
imp 5953 89
all 5954
imp 5955 89
imp 108 5956
imp 5952 5957
all 5958
spec 2104 168 2105
spec 5959 112 5960
spec 5948 112 5961
spec 419 17 1196
mp 5938 5962 5963
mp 1895 5964 2676
mp 5907 5934 5965
mp 5890 5903 5966
mp 5883 5886 5967
mp 312 1196 5968
* 1 5876
+ 5970 127
* 5971 279
+ 5972 5
= 5878 5973
spec 5848 5971 1196
s 796
* 5976 5844
+ 225 5977
* 1 5844
+ 5979 225
* 5980 308
+ 5981 17
= 5978 5982
* 5176 1
s 5984
* 5175 362
+ 5986 5
* 5985 5987
+ 362 5988
* 1 5987
+ 5990 362
* 5991 5176
+ 5992 5
= 5989 5993
all 5994
* 5203 1
s 5996
* 5202 17
+ 5998 5
* 5997 5999
+ 17 6000
* 1 5999
+ 6002 17
* 6003 5203
+ 6004 5
= 6001 6005
all 6006
all 6007
spec 794 278 1196
spec 6008 127 6009
spec 5995 5 6010
spec 5983 1 6011
mp 5974 5975 6012
intro 6013
mp 5850 5969 6014
intro 6015
mp 5853 1196 6016
* 839 1
= 6018 5858
imp 6019 89
all 6020
imp 6021 89
* 4312 1
= 6023 5
imp 6024 89
all 6025
imp 6026 89
+ 501 5
= 6028 4349
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
imp 4348 6033
imp 6034 89
imp 6027 6035
imp 4356 6036
+ 5986 112
* 5787 6038
= 169 4358
imp 6040 89
all 6041
imp 6042 89
+ 4363 17
= 971 6044
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
imp 6043 6049
imp 6050 89
* 4358 1
= 6052 5
imp 6053 89
all 6054
imp 6055 89
+ 971 5
= 6057 6044
imp 6058 89
all 6059
imp 6060 89
imp 6061 89
imp 6043 6062
imp 6063 89
imp 6056 6064
imp 6051 6065
all 6066
= 169 4944
imp 6068 89
all 6069
imp 6070 89
+ 4949 17
= 1358 6072
imp 6073 89
all 6074
imp 6075 89
imp 6076 89
imp 6071 6077
imp 6078 89
* 4944 1
= 6080 5
imp 6081 89
all 6082
imp 6083 89
+ 1358 5
= 6085 6072
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
imp 6071 6090
imp 6091 89
imp 6084 6092
imp 6079 6093
all 6094
all 6095
= 3498 314
imp 6097 89
all 6098
imp 6099 89
imp 6100 89
imp 312 6101
imp 6102 89
+ 3498 5
= 6104 314
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
imp 312 6109
imp 6110 89
imp 800 6111
imp 6103 6112
all 6113
all 6114
all 6115
spec 814 362 1196
spec 6116 225 6117
spec 6096 5 6118
spec 6067 1 6119
spec 6037 6039 6120
mp 852 6121 1196
= 6018 5855
imp 6123 89
all 6124
imp 6125 89
* 444 449
s 6127
* 6128 127
s 6129
= 6023 6130
imp 6131 89
all 6132
imp 6133 89
* 6130 5
= 6023 6135
imp 6136 89
all 6137
imp 6138 89
imp 6134 6139
= 6052 17
imp 6141 89
all 6142
imp 6143 89
= 6052 69
imp 6145 89
all 6146
imp 6147 89
imp 6144 6148
all 6149
spec 649 5784 1196
spec 6150 5787 6151
spec 6140 6038 6152
= 7 362
imp 6154 89
all 6155
imp 6156 89
* 6 449
s 6158
* 6159 1
= 6160 6130
imp 6161 89
all 6162
imp 6163 89
imp 6157 6164
spec 6165 5 1196
mp 837 6166 1196
mp 6126 6153 6167
mp 6022 6122 6168
intro 6169
intro 6170
gen 6171
gen 6172
mp 5870 6017 6173
intro 6174
mp 5873 5879 6175
intro 6176
mp 5840 1196 6177
intro 6178
gen 6179
mp 5795 5818 6180
intro 6181
dne 6182
intro 6183
intro 6184
intro 6185
gen 6186
gen 6187
gen 6188
gen 6189
mp 876 5778 6190
intro 6191
mp 312 1196 1196
intro 6193
intro 6194
mp 320 1196 6195
intro 6196
dne 6197
mp 312 1196 6198
mp 318 1196 1196
intro 6200
intro 6201
mp 320 1196 6202
intro 6203
dne 6204
+ 362 17
= 6206 5823
imp 6207 89
all 6208
imp 6209 89
= 5984 17
imp 6211 89
all 6212
+ 449 112
+ 5208 127
= 6214 6215
imp 6216 89
all 6217
imp 6218 89
* 8 5176
+ 6220 112
= 6206 6221
spec 6217 8 1196
* 18 5203
+ 6224 127
= 2426 6225
* 5 5176
+ 6227 112
= 1 449
refl 362
law 6230
subst 6229 362 6228 1196 6231
* 17 5203
+ 6233 127
+ 6234 1
= 6235 6225
* 5203 5
= 1 6237
refl 5984
law 6239
subst 6238 5984 17 1196 6240
subst 1107 17 5984 6241 1979
+ 6234 6237
= 6243 1
* 127 225
* 1 6245
* 5 6245
+ 590 112
+ 6247 6248
+ 5 6249
+ 2301 6250
+ 6246 6251
+ 1 6252
= 1 6225
= 6225 1
+ 6247 590
+ 5 6256
+ 2301 6257
+ 6246 6258
+ 1 6259
+ 6260 112
* 225 362
* 5 6262
* 17 6262
* 17 362
+ 6264 6265
+ 17 6266
+ 363 6267
+ 6263 6268
+ 5 6269
+ 6270 127
= 6271 1
+ 6259 112
+ 1 6273
+ 6269 127
+ 5 6275
= 6276 8
= 6275 1
+ 6258 112
+ 6246 6279
+ 6268 127
+ 6263 6281
+ 6263 1
= 6282 6283
= 6281 1
+ 6257 112
+ 2301 6286
+ 6267 127
+ 363 6288
+ 363 1
= 6289 6290
= 6288 1
+ 6256 112
+ 5 6293
+ 6266 127
+ 17 6295
= 6296 25
+ 6266 1
+ 6265 1
+ 6264 6299
= 6298 6300
* 362 449
* 112 6302
+ 6303 5
+ 6304 1
+ 6303 8
= 6305 6306
all 6307
spec 23 6247 1196
spec 6308 590 6309
spec 6301 112 6310
refl 6294
law 6312
subst 6297 6293 6249 6311 6313
+ 6267 1
+ 17 6298
= 6315 6316
+ 112 8
= 159 6318
all 6319
spec 23 5 1196
spec 6320 6256 6321
spec 6317 112 6322
subst 6292 6294 6250 6314 6323
refl 6287
law 6325
subst 6291 6286 6250 6324 6326
+ 6268 1
+ 363 6315
= 6328 6329
* 17 449
+ 6331 5
+ 6332 1
+ 6331 8
= 6333 6334
all 6335
spec 23 2301 1196
spec 6336 6257 6337
spec 6330 112 6338
subst 6285 6287 6251 6327 6339
refl 6280
law 6341
subst 6284 6279 6251 6340 6342
+ 6269 1
+ 6263 6328
= 6344 6345
* 17 6302
+ 6347 5
+ 6348 1
+ 6347 8
= 6349 6350
all 6351
spec 23 6246 1196
spec 6352 6258 6353
spec 6346 112 6354
subst 6278 6280 6252 6343 6355
refl 6274
law 6357
subst 6277 6273 6252 6356 6358
+ 6270 1
+ 5 6344
= 6360 6361
spec 23 1 1196
spec 22 6259 6363
spec 6362 112 6364
subst 6272 6274 6253 6359 6365
= 6225 2375
= 6224 1
+ 6245 225
+ 51 6369
* 13 6370
+ 5 17
+ 6262 362
+ 51 6373
* 6372 6374
= 6375 1
+ 6246 2301
+ 1 6377
+ 6378 6257
+ 6263 363
+ 5 6380
+ 6381 6267
= 6382 1
+ 6377 6257
+ 1 6384
+ 6380 6267
+ 5 6386
= 6387 8
+ 6380 1
+ 6263 6290
= 6389 6390
spec 6352 2301 6353
spec 6391 6257 6392
refl 6385
law 6394
subst 6388 6384 6259 6393 6395
+ 6381 1
+ 5 6389
= 6397 6398
spec 22 6377 6363
spec 6399 6257 6400
subst 6383 6385 6260 6396 6401
* 1 6370
* 5 6370
+ 6403 6404
* 5 6374
* 17 6374
+ 6406 6407
= 6408 1
+ 6378 6404
+ 6381 6407
= 6411 6397
= 6407 1
* 5 6369
+ 2765 6414
* 17 6373
+ 1847 6416
= 6417 1
+ 5 6414
+ 17 6416
= 6420 25
+ 6262 1
* 17 6422
+ 6264 70
= 6423 6424
* 112 8
+ 148 638
= 6426 6427
all 6428
spec 74 5 1196
spec 6429 6245 6430
spec 6425 225 6431
refl 6419
law 6433
subst 6421 6414 6256 6432 6434
+ 1 6416
= 6417 6436
spec 53 5 1196
refl 6415
law 6439
subst 6437 2765 5 6438 6440
subst 6418 6419 6257 6435 6441
* 17 415
+ 1847 70
= 6443 6444
spec 6429 51 6430
spec 6445 6369 6446
subst 6413 6415 6257 6442 6447
refl 6410
law 6449
subst 6412 6404 6257 6448 6450
+ 1 6407
= 6408 6452
= 6406 1
* 1 6369
+ 52 6455
* 5 6373
+ 2765 6457
= 6458 1
+ 1 6455
+ 5 6457
= 6461 8
* 5 6422
+ 6263 59
= 6463 6464
spec 73 6245 2784
spec 6465 225 6466
refl 6460
law 6468
subst 6462 6455 6377 6467 6469
+ 1 6457
= 6458 6471
refl 6456
law 6473
subst 6472 52 1 2771 6474
subst 6459 6460 6378 6470 6475
spec 2783 6369 2785
subst 6454 6456 6378 6476 6477
refl 6405
law 6479
subst 6453 6403 6378 6478 6480
subst 6409 6410 6379 6451 6481
* 6372 1
+ 59 70
= 6483 6484
spec 80 1 1196
spec 79 5 6486
spec 6485 6370 6487
subst 6376 6405 6379 6482 6488
subst 6376 6379 6260 6402 6489
* 13 5176
* 6372 5203
= 6492 6483
= 5203 1
+ 6369 51
+ 6373 51
= 6496 1
+ 51 225
+ 6245 6498
+ 6262 415
+ 51 6422
= 6500 6501
+ 6302 8
+ 6302 1
+ 5 6504
= 6503 6505
all 6506
spec 34 6245 1196
spec 6507 51 6508
spec 6502 225 6509
+ 225 51
+ 6245 6511
+ 362 51
+ 6262 6513
= 6514 6422
+ 1 362
= 1917 6516
spec 15 225 1196
spec 6517 51 6518
refl 6512
law 6520
subst 6515 6511 6498 6519 6521
+ 6373 1
+ 6262 1917
= 6523 6524
+ 6302 5
+ 6526 1
= 6527 6503
all 6528
spec 23 6245 1196
spec 6529 225 6530
spec 6525 51 6531
subst 6497 6512 6499 6522 6532
subst 6497 6499 6370 6510 6533
s 6369
= 1 6496
+ 6369 0
s 6537
+ 6373 0
s 6539
= 6540 193
add0 6369
law 6542
refl 6538
law 6544
subst 6541 6537 6369 6543 6545
addS 6369 0
law 6547
subst 6497 6538 6535 6546 6548
refl 6495
law 6550
subst 6536 6495 6535 6549 6551
= 5203 193
= 5202 1
+ 51 127
* 6555 225
* 6498 362
= 6557 1
+ 225 6245
spec 6517 6245 6518
+ 5912 6245
* 51 362
+ 6562 6262
+ 1 6262
= 6563 6564
spec 56 225 1196
refl 6561
law 6567
subst 6565 5912 225 6566 6568
* 6498 1
+ 55 2414
= 6570 6571
* 3119 1
+ 55 59
= 6573 6574
all 6575
spec 80 51 1196
spec 6576 127 6577
spec 6572 225 6578
subst 6558 6561 6559 6569 6579
subst 6558 6559 6369 6560 6580
* 1 362
= 5202 6582
= 226 1
+ 127 51
+ 1 225
= 1810 6586
spec 15 127 1196
spec 6587 51 6588
= 1 6511
= 6511 1
+ 127 0
s 6592
+ 225 0
s 6594
= 6595 193
add0 127
law 6597
refl 6593
law 6599
subst 6596 6592 127 6598 6600
addS 127 0
law 6602
subst 6591 6593 223 6601 6603
refl 6585
law 6605
subst 6590 6585 223 6604 6606
subst 6584 6585 6555 6589 6607
refl 5175
law 6609
subst 6583 223 6555 6608 6610
subst 6554 6556 6369 6581 6611
refl 5176
law 6613
subst 6553 5175 6369 6612 6614
subst 6494 6535 6495 6552 6615
subst 6494 6495 6370 6534 6616
refl 6491
law 6618
subst 6493 5176 6370 6617 6619
= 6224 5208
spec 3125 1 3126
refl 6220
law 6623
subst 6621 8 13 6622 6624
subst 6368 6491 6371 6620 6625
subst 6368 6371 6260 6490 6626
refl 6221
law 6628
subst 6367 6220 6260 6627 6629
subst 6255 6261 6253 6366 6630
subst 6254 6221 6253 6631 6629
+ 6250 6378
+ 6265 127
+ 6264 6634
+ 17 6635
+ 6636 6381
= 6637 1
+ 2301 6249
+ 6246 6639
+ 1 6640
+ 5 6641
+ 363 6635
+ 6263 6643
+ 5 6644
+ 17 6645
= 6646 1
+ 5 6640
+ 1 6648
+ 17 6644
+ 5 6650
= 6651 8
= 6650 1
+ 5 6639
+ 6246 6654
+ 17 6643
+ 6263 6656
= 6657 6283
+ 17 6290
+ 363 25
= 6659 6660
+ 5 113
= 6318 6662
all 6663
spec 34 5 1196
spec 6664 2301 6665
spec 6661 6249 6666
refl 6655
law 6668
subst 6658 6654 6251 6667 6669
+ 17 6283
+ 6263 25
= 6671 6672
spec 6664 6246 6665
spec 6673 6639 6674
subst 6653 6655 6252 6670 6675
refl 6649
law 6677
subst 6652 6648 6252 6676 6678
spec 6664 1 6665
spec 32 6640 6680
subst 6647 6649 6253 6679 6681
+ 6249 6378
+ 5 6683
+ 6635 6381
+ 17 6685
= 6686 25
= 6685 1
+ 2301 6248
+ 6246 6689
+ 1 6690
+ 6247 6691
+ 363 6634
+ 6263 6693
+ 5 6694
+ 6264 6695
= 6696 1
+ 6247 6690
+ 1 6698
+ 6264 6694
+ 5 6700
= 6701 8
= 6700 1
+ 6247 6689
+ 6246 6704
+ 6264 6693
+ 6263 6706
= 6707 6283
+ 6264 6290
+ 6264 1
+ 363 6710
= 6709 6711
+ 6303 1
+ 5 6713
= 6306 6714
all 6715
spec 34 6247 1196
spec 6716 2301 6717
spec 6712 6248 6718
refl 6705
law 6720
subst 6708 6704 6639 6719 6721
+ 6264 6283
+ 6263 6710
= 6723 6724
spec 6716 6246 6717
spec 6725 6689 6726
subst 6703 6705 6640 6722 6727
refl 6699
law 6729
subst 6702 6698 6640 6728 6730
+ 6264 8
+ 5 6710
= 6732 6733
spec 6716 1 6717
spec 6734 6690 6735
subst 6697 6699 6641 6731 6736
+ 6248 6378
+ 6247 6738
+ 6634 6381
+ 6264 6740
= 6741 6710
= 6740 1
+ 2301 112
+ 6246 6744
+ 1 6745
+ 590 6746
+ 363 127
+ 6263 6748
+ 5 6749
+ 6265 6750
= 6751 1
+ 590 6745
+ 1 6753
+ 6265 6749
+ 5 6755
= 6756 8
= 6755 1
+ 590 6744
+ 6246 6759
+ 6265 6748
+ 6263 6761
= 6762 6283
+ 6265 6290
+ 363 6299
= 6764 6765
+ 3265 8
+ 3265 1
+ 5 6768
= 6767 6769
all 6770
spec 34 590 1196
spec 6771 2301 6772
spec 6766 112 6773
refl 6760
law 6775
subst 6763 6759 6689 6774 6776
+ 6265 6283
+ 6263 6299
= 6778 6779
spec 6771 6246 6772
spec 6780 6744 6781
subst 6758 6760 6690 6777 6782
refl 6754
law 6784
subst 6757 6753 6690 6783 6785
+ 6265 8
+ 5 6299
= 6787 6788
spec 6771 1 6772
spec 6789 6745 6790
subst 6752 6754 6691 6786 6791
+ 112 6378
+ 590 6793
+ 127 6381
+ 6265 6795
= 6796 6299
= 6795 1
+ 112 6377
+ 1 6799
+ 127 6380
+ 5 6801
= 6802 8
= 6801 1
+ 112 2301
+ 6246 6805
+ 127 363
+ 6263 6807
= 6808 6283
spec 2391 2301 2392
refl 6806
law 6811
subst 6809 6805 6744 6810 6812
+ 127 6283
+ 6263 128
= 6814 6815
+ 225 8
+ 5 1810
= 6817 6818
all 6819
spec 34 112 1196
spec 6820 6246 6821
spec 6816 2301 6822
subst 6804 6806 6745 6813 6823
refl 6800
law 6825
subst 6803 6799 6745 6824 6826
+ 127 8
+ 5 128
= 6828 6829
spec 6820 1 6821
spec 6830 6377 6831
subst 6798 6800 6746 6827 6832
refl 6794
law 6834
subst 6797 6793 6746 6833 6835
+ 6634 1
+ 6265 128
= 6837 6838
+ 3265 5
+ 6840 1
= 6841 6767
all 6842
spec 23 590 1196
spec 6843 112 6844
spec 6839 6378 6845
subst 6743 6794 6747 6836 6846
subst 6743 6747 6691 6792 6847
refl 6739
law 6849
subst 6742 6738 6691 6848 6850
+ 6635 1
+ 6264 6837
= 6852 6853
spec 6308 6248 6309
spec 6854 6378 6855
subst 6688 6739 6692 6851 6856
subst 6688 6692 6641 6737 6857
refl 6684
law 6859
subst 6687 6683 6641 6858 6860
+ 6636 1
+ 17 6852
= 6862 6863
spec 6320 6249 6321
spec 6864 6378 6865
subst 6638 6684 6642 6861 6866
subst 6638 6642 6253 6682 6867
+ 6250 5984
+ 6636 6237
= 6870 6862
= 6237 1
* 6370 1
* 6374 5
= 6874 1
* 6369 1
+ 55 6876
* 6373 5
+ 343 6878
= 6879 1
+ 1 6876
+ 5 6878
= 6882 8
= 6878 1
* 6245 1
+ 6885 2414
* 6262 5
+ 6887 2649
= 6888 1
+ 6246 2414
+ 6263 2649
= 6891 6283
* 362 1
= 6893 6582
spec 66 225 1196
spec 6894 1 6895
refl 6890
law 6897
subst 6892 2414 2301 6896 6898
+ 1 2649
= 6888 6900
= 6887 1
* 127 2301
* 225 363
= 6904 1
* 2278 225
* 590 1
* 5 2414
= 6907 6908
spec 86 1 1196
spec 85 127 6910
spec 6909 225 6911
* 2377 225
* 1909 362
= 6914 6582
= 2414 2301
spec 66 127 1196
spec 6916 1 6917
refl 6913
law 6919
subst 6915 2377 2278 6918 6920
= 1 6914
* 1909 1
* 225 59
= 6923 6924
* 2649 1
* 362 59
= 6926 6927
all 6928
spec 86 127 1196
spec 6929 1 6930
spec 6925 225 6931
subst 6922 6913 6903 6932 6920
subst 6905 6913 6906 6921 6933
subst 6905 6906 6246 6912 6934
* 127 2414
* 225 2649
= 6937 2414
refl 6936
law 6939
subst 6938 2414 2301 6896 6940
* 6262 1
* 225 6893
= 6942 6943
spec 6929 225 6930
spec 6944 1 6945
subst 6902 6936 6903 6941 6946
subst 6902 6903 6246 6935 6947
refl 6886
law 6949
subst 6901 6885 6246 6948 6950
subst 6889 6890 6377 6899 6951
* 6373 1
+ 6942 6893
= 6953 6954
* 6526 1
* 6302 1
+ 6957 59
= 6956 6958
all 6959
spec 80 6245 1196
spec 6960 225 6961
spec 6955 1 6962
subst 6884 6886 6377 6952 6963
refl 6881
law 6965
subst 6883 6876 6377 6964 6966
+ 1 6878
= 6879 6968
refl 6877
law 6970
subst 6969 55 1 3181 6971
subst 6880 6881 6378 6967 6972
* 6374 1
+ 55 6953
= 6974 6975
spec 6576 6369 6577
spec 6976 1 6977
subst 6875 6877 6378 6973 6978
= 6237 64
subst 6980 5176 6370 6617 6240
subst 6872 6873 6378 6979 6981
refl 6869
law 6983
subst 6871 5984 6378 6982 6984
+ 1 6237
= 6243 6986
= 6234 1
= 6234 2375
= 6233 1
= 6233 70
refl 6227
law 6992
subst 6991 5176 6370 6617 6993
subst 6990 6404 6257 6448 6994
refl 6228
law 6996
subst 6989 6227 6257 6995 6997
subst 6988 6286 6250 6324 6998
+ 6228 5984
refl 7000
law 7001
subst 6987 6228 6250 6999 7002
subst 6244 6869 6633 6985 7003
subst 6244 6633 6253 6868 7004
subst 6244 6253 6221 6632 7005
subst 6236 5984 17 6242 7006
subst 6226 6228 362 6232 7007
mp 6222 6223 7008
intro 7009
mp 6219 1196 7010
intro 7011
gen 7012
mp 6213 1196 7013
intro 7014
dne 7015
mp 6210 1196 7016
intro 7017
gen 7018
mp 317 6205 7019
intro 7020
dne 7021
mp 805 6199 7022
intro 7023
intro 7024
intro 7025
gen 7026
gen 7027
gen 7028
gen 7029
gen 7030
mp 815 6192 7031
intro 7032
+ 1798 17
* 915 7034
+ 112 7035
= 7036 1
* 5 112
* 1 7038
* 1 2372
* 112 112
* 17 7041
* 1 7042
+ 17 2372
+ 5 7044
+ 7043 7045
+ 7040 7046
+ 7039 7047
+ 64 7048
* 5 7034
+ 7050 112
* 7051 223
+ 7052 17
= 1 7053
= 7053 1
+ 7043 7044
+ 7040 7056
+ 7039 7057
+ 64 7058
+ 7059 5
* 5 17
* 5 3436
* 5 3182
* 127 127
* 112 7064
* 5 7065
+ 112 3182
+ 7066 7067
+ 7063 7068
+ 7062 7069
+ 7061 7070
+ 7071 17
= 7072 1
+ 7058 5
+ 64 7074
+ 7070 17
+ 7061 7076
+ 7061 1
= 7077 7078
= 7076 1
+ 7057 5
+ 7039 7081
+ 7069 17
+ 7062 7083
+ 7062 1
= 7084 7085
= 7083 1
+ 7056 5
+ 7040 7088
+ 7068 17
+ 7063 7090
+ 7063 1
= 7091 7092
= 7090 1
+ 7044 5
+ 7043 7095
+ 7067 17
+ 7066 7097
+ 7066 1
= 7098 7099
= 7097 1
+ 5 2372
+ 17 7102
+ 112 25
+ 17 113
= 7104 7105
all 6830
spec 34 17 1196
spec 7107 5 7108
spec 7106 2372 7109
+ 2372 5
+ 17 7111
+ 3182 17
+ 112 7113
= 7114 113
+ 3182 1
+ 1 3182
= 7116 7117
spec 15 2372 1196
spec 7118 5 7119
refl 7112
law 7121
subst 7115 7111 7102 7120 7122
+ 7067 1
+ 112 7116
= 7124 7125
+ 4676 1
= 7127 6828
all 7128
spec 23 17 1196
spec 7129 2372 7130
spec 7126 5 7131
subst 7101 7112 7103 7123 7132
subst 7101 7103 7045 7110 7133
refl 7096
law 7135
subst 7100 7095 7045 7134 7136
+ 7068 1
+ 7066 7124
= 7138 7139
* 225 225
* 127 7141
* 17 7142
+ 7143 5
+ 7144 1
+ 7143 8
= 7145 7146
all 7147
spec 23 7043 1196
spec 7148 7044 7149
spec 7140 5 7150
subst 7094 7096 7046 7137 7151
refl 7089
law 7153
subst 7093 7088 7046 7152 7154
+ 7069 1
+ 7063 7138
= 7156 7157
* 17 6245
+ 7159 5
+ 7160 1
+ 7159 8
= 7161 7162
all 7163
spec 23 7040 1196
spec 7164 7056 7165
spec 7158 5 7166
subst 7087 7089 7047 7155 7167
refl 7082
law 7169
subst 7086 7081 7047 7168 7170
+ 7070 1
+ 7062 7156
= 7172 7173
* 17 1021
+ 7175 5
+ 7176 1
+ 7175 8
= 7177 7178
all 7179
spec 23 7039 1196
spec 7180 7057 7181
spec 7174 5 7182
subst 7080 7082 7048 7171 7183
refl 7075
law 7185
subst 7079 7074 7048 7184 7186
+ 7071 1
+ 7061 7172
= 7188 7189
+ 7111 1
+ 2372 8
= 7191 7192
all 7193
spec 23 64 1196
spec 7194 7058 7195
spec 7190 5 7196
subst 7073 7075 7049 7187 7197
= 7053 42
= 7052 1
+ 7040 17
+ 64 7201
* 7202 2387
+ 7063 112
+ 7061 7204
* 7205 6555
= 7206 1
+ 64 7039
+ 7208 7057
+ 7061 7062
+ 7210 1
+ 7061 7085
= 7211 7212
spec 7194 7039 7195
spec 7213 7057 7214
* 64 2387
* 7201 2387
+ 7216 7217
* 7061 6555
* 7204 6555
+ 7219 7220
= 7221 1
+ 7208 7217
+ 7210 7220
= 7224 7211
= 7220 1
+ 7040 7043
+ 7227 7044
+ 7063 7066
+ 7229 1
+ 7063 7099
= 7230 7231
spec 7164 7043 7165
spec 7232 7044 7233
* 7040 2387
* 17 2387
+ 7235 7236
* 7063 6555
* 112 6555
+ 7238 7239
= 7240 1
+ 7227 7236
+ 7229 7239
= 7243 7230
= 7239 1
+ 1847 2372
+ 1825 3182
= 7247 7117
refl 7246
law 7249
subst 7248 1847 17 1856 7250
* 112 415
+ 1825 638
= 7252 7253
* 127 8
+ 1896 2377
= 7255 7256
all 7257
spec 74 17 1196
spec 7258 51 7259
spec 7254 112 7260
subst 7245 7246 7044 7251 7261
refl 7242
law 7263
subst 7244 7236 7044 7262 7264
+ 1 7239
= 7240 7266
= 7238 1
* 7040 51
* 7040 112
+ 7269 7270
* 7063 51
* 7063 127
+ 7272 7273
= 7274 1
+ 7040 7270
+ 7063 7273
= 7277 7092
= 7273 1
* 2372 112
* 1 7280
* 3182 127
* 5 7282
= 7283 59
* 3182 1
* 112 2377
= 7285 7286
* 1896 1
* 127 59
= 7288 7289
all 7290
spec 86 17 1196
spec 7291 112 7292
spec 7287 112 7293
refl 7281
law 7295
subst 7284 7280 7042 7294 7296
* 7063 1
* 5 7285
= 7298 7299
spec 85 2372 6910
spec 7300 112 7301
subst 7279 7281 7043 7297 7302
refl 7276
law 7304
subst 7278 7270 7043 7303 7305
+ 1 7273
= 7274 7307
spec 53 7040 1196
refl 7271
law 7310
subst 7308 7269 7040 7309 7311
subst 7275 7276 7227 7306 7312
* 7063 415
+ 7272 7298
= 7314 7315
* 7159 8
* 7159 5
* 7159 1
+ 7318 7319
= 7317 7320
all 7321
spec 74 7040 1196
spec 7322 51 7323
spec 7316 112 7324
subst 7268 7271 7227 7313 7325
refl 7237
law 7327
subst 7267 7235 7227 7326 7328
subst 7241 7242 7228 7265 7329
* 7204 1
+ 7298 638
= 7331 7332
* 7160 1
+ 7319 59
= 7334 7335
all 7336
spec 80 7040 1196
spec 7337 17 7338
spec 7333 2387 7339
subst 7226 7237 7228 7330 7340
subst 7226 7228 7057 7234 7341
refl 7223
law 7343
subst 7225 7217 7057 7342 7344
+ 1 7220
= 7221 7346
= 7219 1
* 64 51
* 64 112
+ 7349 7350
* 7061 51
* 7061 127
+ 7352 7353
= 7354 1
+ 64 7350
+ 7061 7353
= 7357 7078
* 7061 1
* 5 70
= 7359 7360
spec 85 5 6910
spec 7361 112 7362
refl 7356
law 7364
subst 7358 7350 7039 7363 7365
+ 1 7353
= 7354 7367
spec 53 64 1196
refl 7351
law 7370
subst 7368 7349 64 7369 7371
subst 7355 7356 7208 7366 7372
* 7061 415
+ 7352 7359
= 7374 7375
* 2372 8
* 2372 5
* 2372 1
+ 7378 7379
= 7377 7380
all 7381
spec 74 64 1196
spec 7382 51 7383
spec 7376 112 7384
subst 7348 7351 7208 7373 7385
refl 7218
law 7387
subst 7347 7216 7208 7386 7388
subst 7222 7223 7209 7345 7389
* 7205 1
+ 7359 7331
= 7391 7392
* 7111 1
+ 7379 59
= 7394 7395
all 7396
spec 80 64 1196
spec 7397 7201 7398
spec 7393 2387 7399
subst 7207 7218 7209 7390 7400
subst 7207 7209 7059 7215 7401
* 7202 246
* 7205 223
= 7404 7391
= 223 1
spec 2391 51 2392
= 1 6585
= 6585 1
= 6593 193
add0 112
law 7411
refl 2436
law 7413
subst 7410 2435 112 7412 7414
addS 112 0
law 7416
subst 7409 2436 246 7415 7417
refl 2430
law 7419
subst 7408 2430 246 7418 7420
subst 7406 2430 2387 7407 7421
refl 7403
law 7423
subst 7405 246 2387 7422 7424
* 1 223
= 7052 7426
= 7051 1
+ 64 7040
+ 7429 17
+ 7061 7063
+ 7431 1
+ 7061 7092
= 7432 7433
spec 7194 7040 7195
spec 7434 17 7435
= 7051 2426
= 7050 1
* 1 7102
* 5 25
+ 7061 59
= 7440 7441
spec 73 5 2784
spec 7442 2372 7443
= 7050 59
= 7034 1
= 7034 42
refl 784
law 7448
subst 7447 694 2372 2380 7449
subst 7446 7111 7102 7120 7450
refl 787
law 7452
subst 7445 784 7102 7451 7453
subst 7438 7439 7429 7444 7454
refl 788
law 7456
subst 7437 787 7429 7455 7457
subst 7428 7430 7202 7436 7458
refl 789
law 7460
subst 7427 788 7202 7459 7461
subst 7200 7403 7203 7425 7462
subst 7200 7203 7059 7402 7463
refl 790
law 7465
subst 7199 789 7059 7464 7466
subst 7055 7060 7049 7198 7467
subst 7054 790 7049 7468 7466
+ 7043 7102
+ 7040 7470
+ 7039 7471
+ 64 7472
+ 17 7473
+ 17 3182
+ 7066 7475
+ 7063 7476
+ 7062 7477
+ 7061 7478
+ 112 7479
= 7480 1
+ 17 7472
+ 64 7482
+ 112 7478
+ 7061 7484
= 7485 7078
= 7484 1
+ 17 7471
+ 7039 7488
+ 112 7477
+ 7062 7490
= 7491 7085
= 7490 1
+ 17 7470
+ 7040 7494
+ 112 7476
+ 7063 7496
= 7497 7092
= 7496 1
+ 7043 7103
+ 112 7475
+ 7066 7501
= 7502 7099
refl 7500
law 7504
subst 7503 7103 7045 7110 7505
+ 112 7099
+ 7066 113
= 7507 7508
spec 7107 7043 7108
spec 7509 7102 7510
subst 7499 7500 7046 7506 7511
refl 7495
law 7513
subst 7498 7494 7046 7512 7514
+ 112 7092
+ 7063 113
= 7516 7517
spec 7107 7040 7108
spec 7518 7470 7519
subst 7493 7495 7047 7515 7520
refl 7489
law 7522
subst 7492 7488 7047 7521 7523
+ 112 7085
+ 7062 113
= 7525 7526
spec 7107 7039 7108
spec 7527 7471 7528
subst 7487 7489 7048 7524 7529
refl 7483
law 7531
subst 7486 7482 7048 7530 7532
+ 112 7078
+ 7061 113
= 7534 7535
spec 7107 64 7108
spec 7536 7472 7537
subst 7481 7483 7049 7533 7538
= 7036 113
= 7035 1
+ 1 548
+ 51 7542
* 7543 7102
+ 5 2457
+ 51 7545
* 7546 7475
= 7547 1
+ 7039 7227
+ 64 7549
+ 7102 7550
+ 7062 7229
+ 7061 7552
+ 7475 7553
= 7554 1
+ 7043 2372
+ 7040 7556
+ 7039 7557
+ 64 7558
+ 5 7559
+ 7066 3182
+ 7063 7561
+ 7062 7562
+ 7061 7563
+ 17 7564
= 7565 1
+ 5 7558
+ 64 7567
+ 17 7563
+ 7061 7569
= 7570 7078
= 7569 1
+ 5 7557
+ 7039 7573
+ 17 7562
+ 7062 7575
= 7576 7085
= 7575 1
+ 5 7556
+ 7040 7579
+ 17 7561
+ 7063 7581
= 7582 7092
+ 17 7099
+ 7066 25
= 7584 7585
spec 6664 7043 6665
spec 7586 2372 7587
refl 7580
law 7589
subst 7583 7579 7470 7588 7590
+ 17 7092
+ 7063 25
= 7592 7593
spec 6664 7040 6665
spec 7594 7556 7595
subst 7578 7580 7471 7591 7596
refl 7574
law 7598
subst 7577 7573 7471 7597 7599
+ 17 7085
+ 7062 25
= 7601 7602
spec 6664 7039 6665
spec 7603 7557 7604
subst 7572 7574 7472 7600 7605
refl 7568
law 7607
subst 7571 7567 7472 7606 7608
+ 17 7078
+ 7061 25
= 7610 7611
spec 6664 64 6665
spec 7612 7558 7613
subst 7566 7568 7473 7609 7614
+ 2372 7550
+ 5 7616
+ 3182 7553
+ 17 7618
= 7619 25
= 7618 1
+ 2372 7549
+ 64 7622
+ 3182 7552
+ 7061 7624
= 7625 7078
= 7624 1
+ 2372 7227
+ 7039 7628
+ 3182 7229
+ 7062 7630
= 7631 7085
= 7630 1
+ 2372 7043
+ 7040 7634
+ 3182 7066
+ 7063 7636
= 7637 7092
spec 7118 7043 7119
refl 7635
law 7640
subst 7638 7634 7556 7639 7641
+ 3182 7092
+ 7063 7116
= 7643 7644
+ 6245 8
+ 6245 1
+ 5 7647
= 7646 7648
all 7649
spec 34 2372 1196
spec 7650 7040 7651
spec 7645 7043 7652
subst 7633 7635 7557 7642 7653
refl 7629
law 7655
subst 7632 7628 7557 7654 7656
+ 3182 7085
+ 7062 7116
= 7658 7659
spec 7650 7039 7651
spec 7660 7227 7661
subst 7627 7629 7558 7657 7662
refl 7623
law 7664
subst 7626 7622 7558 7663 7665
+ 3182 7078
+ 7061 7116
= 7667 7668
spec 7650 64 7651
spec 7669 7549 7670
subst 7621 7623 7559 7666 7671
refl 7617
law 7673
subst 7620 7616 7559 7672 7674
+ 7475 1
+ 17 7116
= 7676 7677
spec 6320 2372 6321
spec 7678 7550 7679
subst 7555 7617 7560 7675 7680
subst 7555 7560 7473 7615 7681
* 51 7102
* 7542 7102
+ 7683 7684
* 51 7475
* 7545 7475
+ 7686 7687
= 7688 1
+ 7102 7684
+ 7475 7687
= 7691 7676
= 7687 1
+ 7039 7043
+ 7429 7694
+ 7062 7066
+ 7431 7696
= 7697 1
+ 7040 7694
+ 64 7699
+ 7063 7696
+ 7061 7701
= 7702 7078
+ 7063 7085
+ 7062 7092
= 7704 7705
+ 7159 1
+ 5 7707
= 7162 7708
all 7709
spec 34 7040 1196
spec 7710 7039 7711
spec 7706 7043 7712
refl 7700
law 7714
subst 7703 7699 7549 7713 7715
spec 7434 7694 7435
subst 7698 7700 7550 7716 7717
* 548 7102
+ 7439 7719
* 5 7475
* 2457 7475
+ 7721 7722
= 7723 1
+ 7429 7719
+ 7431 7722
= 7726 7432
= 7722 1
* 548 5
* 548 2372
+ 7729 7730
* 2457 17
* 2457 3182
+ 7732 7733
= 7734 1
+ 7039 7730
+ 7062 7733
= 7737 7085
= 7733 1
* 112 2372
* 1 7740
* 127 3182
* 5 7742
= 7743 59
= 7742 1
* 694 112
* 1798 127
= 7747 2278
refl 7746
law 7749
subst 7748 694 2372 2380 7750
= 1 7747
* 1798 1
* 127 638
= 7753 7754
all 6925
spec 86 112 1196
spec 7756 17 7757
spec 7755 112 7758
subst 7752 7746 7740 7759 7750
subst 7745 7746 7280 7751 7760
subst 7745 7280 7042 7294 7761
refl 7741
law 7763
subst 7744 7740 7042 7762 7764
* 2457 1
* 5 2377
= 7766 7767
spec 85 112 6910
spec 7768 2372 7769
subst 7739 7741 7043 7765 7770
refl 7736
law 7772
subst 7738 7730 7043 7771 7773
+ 1 7733
= 7734 7775
= 7732 1
* 1 148
* 5 146
= 7779 59
spec 2378 5 2379
refl 7778
law 7782
subst 7780 148 7038 7781 7783
spec 7768 5 7769
subst 7777 7778 7039 7784 7785
refl 7731
law 7787
subst 7776 7729 7039 7786 7788
subst 7735 7736 7694 7774 7789
* 2457 25
+ 7732 7766
= 7791 7792
* 2467 8
* 2467 5
* 2467 1
+ 7795 7796
= 7794 7797
all 7798
spec 74 548 1196
spec 7799 5 7800
spec 7793 2372 7801
subst 7728 7731 7694 7790 7802
refl 7725
law 7804
subst 7727 7719 7694 7803 7805
+ 1 7722
= 7723 7807
refl 7720
law 7809
subst 7808 7439 7429 7444 7810
subst 7724 7725 7695 7806 7811
* 7545 1
+ 59 7766
= 7813 7814
spec 79 548 6486
spec 7815 7102 7816
subst 7693 7720 7695 7812 7817
subst 7693 7695 7550 7718 7818
refl 7690
law 7820
subst 7692 7684 7550 7819 7821
+ 1 7687
= 7688 7823
= 7686 1
* 51 2372
+ 343 7826
* 51 3182
+ 2018 7828
= 7829 1
+ 5 7826
+ 17 7828
= 7832 25
spec 56 2372 1196
refl 7831
law 7835
subst 7833 7826 2372 7834 7836
+ 1 7828
= 7829 7838
refl 7827
law 7840
subst 7839 343 5 2048 7841
subst 7830 7831 7102 7837 7842
* 51 25
+ 2018 55
= 7844 7845
* 51 8
+ 343 55
= 7847 7848
all 7849
spec 74 51 1196
spec 7850 5 7851
spec 7846 2372 7852
subst 7825 7827 7102 7843 7853
refl 7685
law 7855
subst 7824 7683 7102 7854 7856
subst 7689 7690 7551 7822 7857
* 7546 1
+ 55 7813
= 7859 7860
spec 6576 7542 6577
spec 7861 7102 7862
subst 7548 7685 7551 7858 7863
subst 7548 7551 7473 7682 7864
* 7543 784
* 7546 7034
= 7867 7859
refl 7866
law 7869
subst 7868 784 7102 7451 7870
* 1 7034
= 7035 7872
= 915 1
+ 7542 51
+ 7545 51
= 7876 1
+ 51 548
+ 1 7878
+ 5 415
+ 51 8
= 7880 7881
spec 34 1 1196
spec 33 51 7883
spec 7882 548 7884
+ 548 51
+ 1 7886
+ 2457 51
+ 5 7888
= 7889 8
+ 1 2457
= 2458 7891
spec 15 548 1196
spec 7892 51 7893
refl 7887
law 7895
subst 7890 7886 7878 7894 7896
+ 7545 1
+ 5 2458
= 7898 7899
spec 22 548 6363
spec 7900 51 7901
subst 7877 7887 7879 7897 7902
subst 7877 7879 7543 7885 7903
s 7542
= 1 7876
+ 7542 0
s 7907
+ 7545 0
s 7909
= 7910 193
add0 7542
law 7912
refl 7908
law 7914
subst 7911 7907 7542 7913 7915
addS 7542 0
law 7917
subst 7877 7908 7905 7916 7918
refl 7875
law 7920
subst 7906 7875 7905 7919 7921
= 915 193
= 231 1
* 2387 1
* 6555 5
= 7926 1
+ 55 638
+ 343 1896
= 7929 1
+ 1 638
+ 5 1896
= 7932 8
spec 2378 1 2379
refl 7931
law 7935
subst 7933 638 548 7934 7936
+ 1 1896
= 7929 7938
refl 7928
law 7940
subst 7939 55 1 3181 7941
subst 7930 7931 7542 7937 7942
* 6555 1
+ 55 2377
= 7944 7945
spec 6576 112 6577
spec 7946 1 7947
subst 7927 7928 7542 7943 7948
= 231 64
refl 251
law 7951
subst 7950 246 2387 7422 7952
subst 7924 7925 7542 7949 7953
refl 783
law 7955
subst 7923 251 7542 7954 7956
subst 7874 7905 7875 7922 7957
subst 7874 7875 7543 7904 7958
refl 785
law 7960
subst 7873 783 7543 7959 7961
subst 7541 7866 7544 7871 7962
subst 7541 7544 7473 7865 7963
refl 786
law 7965
subst 7540 785 7473 7964 7966
subst 7037 7474 7049 7539 7967
subst 7037 7049 790 7469 7968
gen 7969
gen 7970
gen 7971
gen 7972
mp 795 7033 7973
intro 7974
imp 764 5791
all 7976
imp 7977 89
all 7978
imp 7979 89
imp 204 7980
all 7981
spec 7981 1 1196
mp 92 7983 2855
intro 7984
imp 263 5791
all 7986
imp 7987 89
all 7988
imp 7989 89
imp 219 7990
imp 7981 7991
all 7992
= 7 0
imp 7994 89
all 7995
imp 7996 89
imp 7997 773
all 7998
imp 7999 89
all 8000
imp 8001 89
imp 97 8002
ind 7981
* 6 112
s 8005
* 8006 1
* 279 0
s 8008
= 8007 8009
imp 8010 89
all 8011
imp 8012 89
imp 7997 8013
all 8014
spec 8000 0 1196
spec 181 1 1196
imp 97 186
imp 361 8018
= 386 17
imp 8020 89
all 8021
imp 8022 89
imp 108 3719
imp 8023 8024
all 8025
spec 125 193 1196
spec 8026 0 8027
spec 8019 1 8028
mp 7997 8029 1196
mp 97 8030 2226
mp 180 8017 8031
intro 8032
dne 8033
intro 8034
gen 8035
mp 8015 8016 8036
intro 8037
intro 8038
mp 8003 8004 8039
spec 5726 5 5727
mp 102 8041 5729
mp 219 8042 1196
mp 204 1196 8043
= 7 223
imp 8045 89
all 8046
imp 8047 89
* 5203 17
s 8049
= 5801 8050
imp 8051 89
all 8052
imp 8053 89
imp 8048 8054
all 8055
imp 8056 89
all 8057
imp 8058 89
* 725 5
= 8060 5985
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
all 8065
* 839 5
= 8067 5997
imp 8068 89
all 8069
imp 8070 89
imp 8071 89
all 8072
imp 8073 89
imp 5782 8074
imp 1895 8075
imp 5201 8076
imp 2089 8077
imp 1598 5251
imp 629 8079
all 8080
* 934 5
s 6023
= 8082 8083
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
imp 219 8090
imp 5332 8091
imp 8081 8092
imp 5247 8093
all 8094
= 415 449
imp 8096 89
all 8097
imp 8098 89
= 59 501
imp 8100 89
all 8101
imp 8102 89
imp 709 8103
imp 629 8104
all 8105
* 966 5
* 4457 1
s 8108
= 8107 8109
imp 8110 89
all 8111
imp 8112 89
imp 8113 89
all 8114
imp 8115 89
imp 219 8116
imp 720 8117
imp 8106 8118
imp 8099 8119
all 8120
all 8121
spec 741 112 1196
spec 8122 17 8123
spec 8095 17 8124
spec 8078 5 8125
mp 705 8126 1196
mp 716 8127 1196
mp 1891 8128 1936
mp 988 8129 1196
= 7 226
imp 8131 89
all 8132
imp 8133 89
* 6128 17
s 8135
= 6160 8136
imp 8137 89
all 8138
imp 8139 89
imp 8134 8140
all 8141
imp 8142 89
all 8143
imp 8144 89
= 7 444
imp 8146 89
all 8147
imp 8148 89
* 5476 1
* 5507 17
s 8151
= 8150 8152
imp 8153 89
all 8154
imp 8155 89
imp 8149 8156
all 8157
imp 8158 89
all 8159
imp 8160 89
* 127 8136
+ 8162 17
* 6128 8163
s 8164
= 6160 8165
imp 8166 89
all 8167
imp 8168 89
imp 8134 8169
all 8170
* 17 5985
+ 8172 1
spec 8159 8173 1196
* 966 1
= 8175 5
imp 8176 89
all 8177
imp 8178 89
s 6237
* 5855 8180
* 112 8180
+ 8182 5
* 5203 8183
s 8184
= 1 8165
* 6128 1
s 8187
* 127 8188
+ 8189 1
* 6128 8190
s 8191
* 6130 8188
= 8192 8193
* 5507 1
s 8195
* 5 8196
+ 8197 1
* 5507 8198
s 8199
* 5507 5
s 8201
* 8202 8196
= 8200 8203
all 8204
spec 752 5203 1196
spec 8205 112 8206
spec 8194 5 8207
refl 8185
law 8209
subst 8186 8185 8181 8208 8210
imp 1197 89
* 6130 8136
= 6160 8213
imp 8214 89
all 8215
imp 8216 89
* 5507 225
s 8218
= 8175 8219
imp 8220 89
all 8221
imp 8222 89
* 8219 5
= 8175 8224
imp 8225 89
all 8226
imp 8227 89
imp 8223 8228
= 6080 17
imp 8230 89
all 8231
imp 8232 89
= 6080 69
imp 8234 89
all 8235
imp 8236 89
imp 8233 8237
all 8238
* 193 362
s 8240
spec 649 8241 1196
spec 8239 5855 8242
spec 8229 8180 8243
= 7 225
imp 8245 89
all 8246
imp 8247 89
= 8150 8219
imp 8249 89
all 8250
imp 8251 89
imp 6157 8252
spec 8253 1 1196
spec 210 1 1196
spec 209 127 8255
spec 652 1 1196
spec 651 127 8257
mp 8134 8258 1196
mp 1545 8256 8259
mp 8212 8260 1196
mp 8248 8254 8261
mp 6164 8244 8262
mp 8217 1196 8263
intro 8264
* 5507 112
s 8266
* 8219 8267
= 8150 8268
imp 8269 89
all 8270
imp 8271 89
subst 2945 1 127 1196 2232
* 444 501
s 8274
* 8275 1
= 8276 5
imp 8277 89
all 8278
imp 8279 89
* 8180 5855
= 1 8213
* 6130 1
* 1 6130
= 8283 8284
spec 66 5855 1196
spec 8285 8180 8286
refl 8181
law 8288
subst 8282 8181 8281 8287 8289
* 4427 1
= 8291 8136
imp 8292 89
all 8293
imp 8294 89
= 8276 8267
imp 8296 89
all 8297
imp 8298 89
* 8267 5
= 8276 8300
imp 8301 89
all 8302
imp 8303 89
imp 8299 8304
* 1546 971
s 8306
* 8307 1
= 8308 17
imp 8309 89
all 8310
imp 8311 89
= 8308 69
imp 8313 89
all 8314
imp 8315 89
imp 8312 8316
all 8317
spec 649 4398 1196
spec 8318 8180 8319
spec 8305 5855 8320
* 4398 17
= 8322 8180
spec 8293 17 1196
mp 8323 8324 1196
intro 8325
mp 8295 8321 8326
subst 8280 8281 8181 8290 8327
subst 8272 127 1 8273 8328
mp 8217 1196 8329
intro 8330
mp 8212 8265 8331
intro 8332
dne 8333
subst 8179 8181 8185 8211 8334
intro 8335
gen 8336
mp 8171 8174 8337
intro 8338
mp 8161 1196 8339
intro 8340
gen 8341
mp 8063 1196 8342
intro 8343
dne 8344
mp 8145 1196 8345
intro 8346
gen 8347
mp 8066 8130 8348
intro 8349
dne 8350
mp 8059 1196 8351
intro 8352
gen 8353
mp 7979 8044 8354
intro 8355
dne 8356
intro 8357
intro 8358
gen 8359
mp 7993 8040 8360
mp 7982 7985 8361
intro 8362
intro 8363
gen 8364
gen 8365
mp 782 7975 8366
intro 8367
s 148
* 17 8369
+ 8370 5
* 112 8371
s 8372
= 8373 1
* 17 17
* 5 8375
* 1 8376
+ 3235 7061
+ 8377 8378
+ 51 8379
s 694
* 8381 8369
= 1 8382
= 8382 1
+ 51 7061
+ 51 3235
* 8385 8386
+ 51 2372
+ 51 7038
* 8388 8389
= 8390 1
+ 8377 7061
+ 8386 8392
* 5 7042
+ 8394 2372
+ 8389 8395
= 8396 1
+ 3235 8392
+ 51 8398
+ 7038 8395
+ 51 8400
= 8401 415
+ 8394 1
+ 7038 8403
+ 7038 1
+ 8394 8405
= 8404 8406
+ 3436 8
+ 3436 1
+ 5 8409
= 8408 8410
all 8411
spec 34 3235 1196
spec 8412 8377 8413
spec 8407 7061 8414
refl 8399
law 8416
subst 8402 8398 8379 8415 8417
+ 8389 1
+ 51 8405
= 8419 8420
+ 3119 1
= 8422 7881
all 8423
spec 23 51 1196
spec 8424 3235 8425
spec 8421 8392 8426
subst 8397 8399 8380 8418 8427
* 51 8386
* 7061 8386
+ 8429 8430
* 51 8389
* 2372 8389
+ 8432 8433
= 8434 1
+ 8386 8430
+ 8389 8433
= 8437 8419
= 8433 1
+ 7061 8377
+ 2372 1
+ 1 2372
= 8441 8442
spec 15 7061 1196
spec 8443 8377 8444
* 7061 3235
+ 7352 8446
* 2372 51
* 2372 7038
+ 8448 8449
= 8450 1
+ 7061 8446
+ 2372 8449
= 8453 8441
= 8449 1
* 1 8375
* 5 8456
* 5 7041
* 17 8458
= 8459 1
* 64 8375
spec 7361 8375 7362
* 59 8375
* 69 7041
* 1 7041
= 8464 8465
= 70 3235
spec 66 5 1196
spec 8467 1 8468
refl 8463
law 8470
subst 8466 59 64 8469 8471
= 1 8464
* 148 1
* 112 59
= 8474 8475
all 8476
spec 86 5 1196
spec 8477 1 8478
spec 84 8375 8479
subst 8473 8463 8457 8480 8471
subst 8460 8463 8461 8472 8481
subst 8460 8461 8377 8462 8482
* 17 3235
* 5 8484
* 112 7038
* 17 8486
= 8487 70
= 8486 1
* 3235 17
* 7038 1
* 5 638
= 8491 8492
spec 85 17 6910
spec 8493 17 8494
* 70 17
* 148 112
= 8497 548
= 638 548
spec 66 17 1196
spec 8499 1 8500
refl 8496
law 8502
subst 8498 70 3235 8501 8503
= 1 8497
spec 7291 1 7292
spec 8476 17 8506
subst 8505 8496 8484 8507 8503
subst 8489 8496 8490 8504 8508
subst 8489 8490 8456 8495 8509
refl 8485
law 8511
subst 8488 8484 8456 8510 8512
* 17 638
= 7379 8514
spec 8477 17 8478
spec 8515 3235 8516
subst 8455 8485 8457 8513 8517
subst 8455 8457 8377 8483 8518
refl 8452
law 8520
subst 8454 8446 8377 8519 8521
+ 1 8449
= 8450 8523
spec 53 7061 1196
refl 8447
law 8526
subst 8524 7352 7061 8525 8527
subst 8451 8452 8440 8522 8528
* 2372 415
+ 8448 7379
= 8530 8531
* 3182 8
* 3182 5
+ 8534 7285
= 8533 8535
all 8536
spec 74 7061 1196
spec 8537 51 8538
spec 8532 3235 8539
subst 8439 8447 8440 8529 8540
subst 8439 8440 8392 8445 8541
refl 8436
law 8543
subst 8438 8430 8392 8542 8544
+ 1 8433
= 8434 8546
= 8432 1
* 51 51
* 51 3235
+ 8549 8550
* 51 7038
+ 8549 8552
= 8553 1
+ 51 8550
+ 51 8552
= 8556 415
spec 56 3235 1196
refl 8555
law 8559
subst 8557 8550 3235 8558 8560
+ 1 8552
= 8553 8562
spec 56 51 1196
refl 8551
law 8565
subst 8563 8549 51 8564 8566
subst 8554 8555 8386 8561 8567
* 51 415
+ 8549 55
= 8569 8570
spec 7850 51 7851
spec 8571 3235 8572
subst 8548 8551 8386 8568 8573
refl 8431
law 8575
subst 8547 8429 8386 8574 8576
subst 8435 8436 8393 8545 8577
* 8388 1
+ 55 7379
= 8579 8580
spec 6576 7061 6577
spec 8581 8386 8582
subst 8391 8431 8393 8578 8583
subst 8391 8393 8380 8428 8584
* 8385 743
* 8388 8369
= 8587 8579
= 8369 1
+ 3235 51
+ 1 7038
= 8405 8591
spec 15 3235 1196
spec 8592 51 8593
s 3235
+ 7038 51
= 1 8596
= 8596 1
+ 3235 0
s 8599
+ 7038 0
s 8601
= 8602 193
add0 3235
law 8604
refl 8600
law 8606
subst 8603 8599 3235 8605 8607
addS 3235 0
law 8609
subst 8598 8600 8595 8608 8610
refl 8590
law 8612
subst 8597 8590 8595 8611 8613
= 8369 193
refl 743
law 8616
subst 8615 70 3235 8501 8617
subst 8589 8595 8590 8614 8618
subst 8589 8590 8386 8594 8619
refl 8586
law 8621
subst 8588 743 8386 8620 8622
* 1 8369
= 8382 8624
= 8381 1
+ 7061 51
spec 8443 51 8444
s 7061
+ 2372 51
= 1 8630
= 8630 1
+ 7061 0
s 8633
+ 2372 0
s 8635
= 8636 193
add0 7061
law 8638
refl 8634
law 8640
subst 8637 8633 7061 8639 8641
addS 7061 0
law 8643
subst 8632 8634 8629 8642 8644
refl 8627
law 8646
subst 8631 8627 8629 8645 8647
= 8381 193
spec 8499 5 8500
refl 748
law 8651
subst 8649 69 7061 8650 8652
subst 8626 8629 8627 8648 8653
subst 8626 8627 8385 8628 8654
refl 749
law 8656
subst 8625 748 8385 8655 8657
subst 8384 8586 8387 8623 8658
subst 8384 8387 8380 8585 8659
subst 8383 749 8380 8660 8657
+ 8379 51
+ 7038 2372
+ 8394 8663
+ 8664 51
= 8665 1
+ 51 8378
+ 8377 8667
+ 8394 415
+ 51 8403
= 8669 8670
* 17 7065
+ 8672 8
+ 8672 1
+ 5 8674
= 8673 8675
all 8676
spec 34 8377 1196
spec 8677 51 8678
spec 8671 8378 8679
+ 8378 51
+ 8377 8681
+ 8663 51
+ 8394 8683
= 8684 8403
= 8683 1
+ 3235 8385
+ 7038 415
= 8688 8420
spec 8412 51 8413
spec 8689 7061 8690
+ 3235 8627
+ 7038 8630
= 8693 8405
refl 8692
law 8695
subst 8694 8627 8385 8628 8696
+ 8663 1
+ 7038 8441
= 8698 8699
+ 3436 5
+ 8701 1
= 8702 8408
all 8703
spec 23 3235 1196
spec 8704 7061 8705
spec 8700 51 8706
subst 8686 8692 8687 8697 8707
subst 8686 8687 8667 8691 8708
refl 8682
law 8710
subst 8685 8681 8667 8709 8711
+ 8664 1
+ 8394 8698
= 8713 8714
+ 8672 5
+ 8716 1
= 8717 8673
all 8718
spec 23 8377 1196
spec 8719 8378 8720
spec 8715 51 8721
subst 8666 8682 8668 8712 8722
subst 8666 8668 8380 8680 8723
s 8379
= 1 8665
+ 8379 0
s 8727
+ 8664 0
s 8729
= 8730 193
add0 8379
law 8732
refl 8728
law 8734
subst 8731 8727 8379 8733 8735
addS 8379 0
law 8737
subst 8666 8728 8725 8736 8738
refl 8662
law 8740
subst 8726 8662 8725 8739 8741
= 8373 193
= 8372 1
* 1 7061
+ 8745 5
+ 1 8746
* 17 8747
* 5 2372
+ 8749 17
+ 5 8750
* 112 8751
= 8752 1
* 17 8746
+ 70 8754
* 112 8750
+ 148 8756
= 8757 1
+ 3235 8754
+ 7038 8756
= 8760 8405
= 8756 1
* 17 8745
+ 8763 69
* 112 8749
+ 8765 694
= 8766 1
+ 8377 69
+ 8394 694
= 8769 8403
refl 8768
law 8771
subst 8770 69 7061 8650 8772
+ 1 694
= 8766 8774
= 8765 1
* 17 7061
* 1 8777
* 5 7740
= 8779 59
= 7740 1
* 7061 17
spec 8515 17 8516
* 69 17
= 7746 548
refl 8784
law 8786
subst 8785 69 7061 8650 8787
= 1 7746
* 694 1
* 112 70
= 8790 8791
spec 7291 5 7292
spec 8792 17 8793
subst 8789 8784 8777 8794 8787
subst 8781 8784 8782 8788 8795
subst 8781 8782 8376 8783 8796
refl 8778
law 8798
subst 8780 8777 8376 8797 8799
* 3235 7061
spec 8493 7061 8494
* 70 7061
* 148 2372
= 8804 7040
refl 8803
law 8806
subst 8805 70 3235 8501 8807
= 1 8804
spec 8476 7061 8506
subst 8809 8803 8763 8810 8807
subst 8776 8803 8801 8808 8811
subst 8776 8801 8778 8802 8812
subst 8776 8778 8377 8800 8813
refl 8764
law 8815
subst 8775 8763 8377 8814 8816
subst 8767 8768 8392 8773 8817
+ 8749 1
* 112 8819
+ 8765 638
= 8820 8821
spec 7258 8745 7259
spec 8822 5 8823
subst 8762 8764 8392 8818 8824
refl 8759
law 8826
subst 8761 8754 8392 8825 8827
+ 1 8756
= 8757 8829
refl 8755
law 8831
subst 8830 70 3235 8501 8832
subst 8758 8759 8398 8828 8833
spec 7258 1 7259
spec 6428 8746 8835
subst 8753 8755 8398 8834 8836
subst 8753 8398 8379 8415 8837
= 8372 638
= 8371 1
+ 8746 1
+ 8750 5
= 8842 1
+ 8745 13
+ 8749 8
+ 5 8819
= 8845 8846
* 17 3182
+ 8848 8
+ 8848 1
+ 5 8850
= 8849 8851
all 8852
spec 34 8745 1196
spec 8853 1 8854
spec 8847 5 8855
+ 8745 8
+ 8749 18
= 8858 8819
refl 8857
law 8860
subst 8859 8 13 6622 8861
+ 8750 1
+ 8749 25
= 8863 8864
+ 8848 5
+ 8866 1
= 8867 8849
all 8868
spec 23 8745 1196
spec 8869 5 8870
spec 8865 1 8871
subst 8843 8857 8844 8862 8872
subst 8843 8844 8747 8856 8873
= 8371 13
= 8370 1
* 5 8386
* 17 8389
= 8878 1
+ 5 8745
spec 3125 8745 3126
* 5 3235
+ 2765 8882
* 17 7038
+ 1847 8884
= 8885 1
+ 5 8882
+ 17 8884
= 8888 25
= 8884 1
* 64 17
spec 7361 17 7362
* 59 17
* 69 112
= 8894 548
refl 8893
law 8896
subst 8895 59 64 8469 8897
= 1 8894
spec 84 17 8479
subst 8899 8893 8882 8900 8897
subst 8890 8893 8891 8898 8901
subst 8890 8891 8745 8892 8902
refl 8887
law 8904
subst 8889 8882 8745 8903 8905
+ 1 8884
= 8885 8907
refl 8883
law 8909
subst 8908 2765 5 6438 8910
subst 8886 8887 8880 8906 8911
spec 6445 3235 6446
subst 8879 8883 8880 8912 8913
subst 8879 8880 8746 8881 8914
= 8370 70
refl 744
law 8917
subst 8916 743 8386 8620 8918
subst 8876 8877 8746 8915 8919
refl 745
law 8921
subst 8875 744 8746 8920 8922
subst 8840 8841 8747 8874 8923
refl 746
law 8925
subst 8839 745 8747 8924 8926
subst 8744 8748 8379 8838 8927
refl 747
law 8929
subst 8743 746 8379 8928 8930
subst 8374 8725 8662 8742 8931
subst 8374 8662 8380 8724 8932
subst 8374 8380 749 8661 8933
gen 8934
gen 8935
gen 8936
mp 753 8368 8937
intro 8938
* 3734 5
* 4398 1
s 8941
= 8940 8942
imp 8943 89
all 8944
imp 8945 89
imp 8946 89
all 8947
imp 8948 89
= 58 225
imp 8950 89
all 8951
spec 5200 193 1196
spec 419 1 1196
mp 419 8953 8954
= 113 127
imp 8956 89
all 8957
imp 8958 89
imp 885 186
imp 5053 8960
spec 8026 17 8027
spec 8961 112 8962
+ 193 5
= 8964 17
spec 762 5 1196
+ 6 17
= 8967 1
+ 51 13
+ 168 5
= 1 8970
= 8970 1
+ 2385 5
= 8973 1
+ 51 18
= 8975 415
refl 7881
law 8977
subst 8976 8 13 6622 8978
+ 2385 1
+ 51 25
= 8980 8981
spec 8424 5 8425
spec 8982 1 8983
subst 8974 7881 8969 8979 8984
= 8970 13
refl 7
law 8987
subst 8986 6 3119 3144 8988
subst 8972 8422 8969 8985 8989
subst 8971 7 8969 8990 8988
+ 415 5
spec 8424 1 8425
spec 8423 5 8993
= 8967 42
= 6 1
+ 1 51
spec 15 1 1196
spec 14 51 8998
= 1 3124
= 3124 1
+ 1 0
s 9002
= 3131 193
add0 1
law 9005
refl 9003
law 9007
subst 9004 9002 1 9006 9008
addS 1 0
law 9010
subst 9001 9003 193 9009 9011
refl 8997
law 9013
subst 9000 8997 193 9012 9014
subst 8996 8997 415 8999 9015
refl 8964
law 9017
subst 8995 193 415 9016 9018
subst 8968 8992 8969 8994 9019
subst 8968 8969 7 8991 9020
subst 8968 7 17 1196 9021
mp 8965 8966 9022
intro 9023
mp 764 8963 9024
mp 8959 9025 1196
mp 5782 8955 9026
* 5354 5
s 8291
= 9028 9029
imp 9030 89
all 9031
imp 9032 89
imp 9033 89
all 9034
imp 9035 89
* 3734 1
* 3733 3733
* 3733 9038
s 9039
= 9037 9040
imp 9041 89
all 9042
= 415 3733
imp 9044 89
all 9045
imp 9046 89
spec 692 721 1196
= 415 231
imp 9049 89
all 9050
imp 9051 89
imp 629 9052
imp 5942 9053
spec 636 168 1196
spec 9054 225 9055
mp 5938 9056 5963
mp 5247 9057 1196
mp 9047 9048 9058
* 226 501
s 9060
* 9061 5
s 8276
= 9062 9063
imp 9064 89
all 9065
imp 9066 89
imp 9067 89
all 9068
imp 9069 89
* 223 17
* 223 5353
* 9071 9072
+ 9073 5
* 5354 9074
= 9075 9029
imp 9076 89
all 9077
imp 9078 89
* 246 3733
* 1129 9080
+ 9081 1
spec 9068 9082 1196
* 3734 9082
* 4398 9081
s 9085
= 9084 9086
spec 9077 9081 1196
= 9075 1
* 3734 9081
+ 9090 9037
* 5354 9073
+ 9092 9028
= 9093 1
+ 9090 9040
* 5353 5353
* 5353 9096
s 9097
+ 9092 9098
= 9099 1
* 838 9081
s 9101
+ 9090 9102
* 4311 9073
s 9104
+ 9092 9105
= 9106 1
+ 3734 838
* 9108 9081
s 9109
+ 5354 4311
* 9111 9073
s 9112
* 1 9073
s 9114
= 9113 9115
= 1 4427
= 4427 1
+ 246 168
* 9119 362
s 9120
+ 223 246
* 9122 449
s 9123
= 9124 1
+ 3733 838
s 9126
= 1 9111
+ 5354 1
+ 5353 1
s 9130
= 9129 9131
spec 11 3733 1196
spec 9132 838 9133
refl 9108
law 9135
subst 9128 9108 9127 9134 9136
= 9124 193
* 9122 1
+ 234 251
= 9139 9140
+ 226 5
* 9142 1
* 226 1
+ 9144 59
= 9143 9145
all 9146
spec 80 246 1196
spec 9147 168 9148
spec 9141 362 9149
refl 9121
law 9151
subst 9138 9120 9126 9150 9152
subst 9125 9127 9108 9137 9153
* 1 449
s 9155
= 4427 9156
+ 246 17
s 9158
= 1 9122
addS 246 17
law 9161
refl 9119
law 9163
subst 9160 9119 9159 9162 9164
= 226 193
+ 223 112
= 1 9167
refl 9158
law 9169
subst 9168 9158 127 1196 9170
refl 223
law 9172
subst 9166 127 9158 9171 9173
subst 6584 9159 9119 9165 9174
refl 4398
law 9176
subst 9157 223 9119 9175 9177
subst 9118 9121 9108 9154 9178
subst 9117 4398 9108 9179 9177
refl 9110
law 9181
subst 9116 9108 4398 9180 9182
+ 9090 9101
s 9184
+ 9092 9104
s 9186
= 9187 193
= 1 9112
* 9111 1
* 5354 1
* 4311 1
+ 9191 9192
= 9190 9193
+ 9061 5
* 9195 1
* 9061 1
+ 9197 59
= 9196 9198
all 9199
spec 80 3734 1196
spec 9200 838 9201
spec 9194 9081 9202
refl 9109
law 9204
subst 9189 9109 9184 9203 9205
refl 9185
law 9207
subst 9188 9184 9109 9206 9208
addS 9090 9101
law 9210
subst 9107 9185 9110 9209 9211
subst 9107 9110 9086 9183 9212
+ 9092 193
= 9099 9214
= 1 9104
= 9104 1
* 168 1129
* 362 9080
* 9218 9219
* 449 9072
* 1 9221
= 9222 9097
* 246 9071
= 1 9224
= 9224 1
* 168 5
* 246 9227
* 246 17
* 223 9229
= 9230 234
refl 9228
law 9232
subst 9231 9227 362 1196 9233
+ 8749 7038
+ 7061 9235
+ 5 9236
= 1 9230
= 9230 1
+ 5 7061
* 2387 9240
* 6555 7044
= 9242 1
+ 9240 9235
+ 7044 1
+ 17 8441
= 9245 9246
spec 6320 7061 6321
spec 9247 9235 9248
* 51 9240
* 112 9240
+ 9250 9251
* 51 7044
* 127 7044
+ 9253 9254
= 9255 1
+ 9240 9251
+ 7044 9254
= 9258 9245
= 9254 1
+ 7038 8749
+ 1 3436
= 8409 9262
spec 15 7038 1196
spec 9263 8749 9264
* 112 7061
+ 148 9266
* 127 2372
+ 146 9268
= 9269 1
+ 7038 9266
+ 3436 9268
= 9272 8409
= 9268 1
* 5 694
* 17 1798
= 9276 70
refl 9275
law 9278
subst 9277 694 2372 2380 9279
* 7038 17
* 3436 1
* 17 2377
= 9282 9283
spec 8477 112 8478
spec 9284 17 9285
* 148 17
* 146 112
= 9288 548
refl 9287
law 9290
subst 9289 148 7038 7781 9291
= 1 9288
* 146 1
* 127 70
= 9294 9295
spec 7756 5 7757
spec 9296 17 9297
subst 9293 9287 9266 9298 9291
subst 9274 9287 9281 9292 9299
subst 9274 9281 9275 9286 9300
subst 9274 9275 8749 9280 9301
refl 9271
law 9303
subst 9273 9266 8749 9302 9304
+ 1 9268
= 9269 9306
refl 9267
law 9308
subst 9307 148 7038 7781 9309
subst 9270 9271 9261 9305 9310
* 127 25
+ 146 2377
= 9312 9313
spec 2417 5 2418
spec 9314 7061 9315
subst 9260 9267 9261 9311 9316
subst 9260 9261 9235 9265 9317
refl 9257
law 9319
subst 9259 9251 9235 9318 9320
+ 1 9254
= 9255 9322
= 9253 1
* 51 7061
+ 343 9325
+ 2018 7826
= 9327 1
+ 5 9325
+ 17 7826
= 9330 25
spec 56 7061 1196
refl 9329
law 9333
subst 9331 9325 7061 9332 9334
+ 1 7826
= 9327 9336
refl 9326
law 9338
subst 9337 343 5 2048 9339
subst 9328 9329 9240 9335 9340
spec 7846 7061 7852
subst 9324 9326 9240 9341 9342
refl 9252
law 9344
subst 9323 9250 9240 9343 9345
subst 9256 9257 9244 9321 9346
spec 7946 9240 7947
subst 9243 9252 9244 9347 9348
subst 9243 9244 9237 9249 9349
* 2387 9227
* 6555 9229
= 9352 7944
= 9229 1
* 2385 5
* 2387 17
= 9356 1
+ 343 69
+ 2018 694
= 9359 1
+ 5 69
+ 17 694
= 9362 25
refl 9361
law 9364
subst 9363 69 7061 8650 9365
= 9359 8774
refl 9358
law 9368
subst 9367 343 5 2048 9369
subst 9360 9361 9240 9366 9370
= 7925 7928
spec 6576 17 6577
spec 9372 5 9373
subst 9357 9358 9240 9371 9374
= 9229 3235
refl 9227
law 9377
subst 9376 168 2385 2449 9378
subst 9354 9355 9240 9375 9379
refl 9351
law 9381
subst 9353 9227 9240 9380 9382
* 1 9229
= 9230 9384
subst 9385 246 2387 7422 9233
subst 9239 9351 9241 9383 9386
subst 9239 9241 9237 9350 9387
subst 9238 9228 9237 9388 9233
+ 5 7038
* 2385 9390
+ 17 3436
* 2387 9392
= 9393 1
+ 7061 8749
+ 9390 9395
+ 2372 8848
+ 9392 9397
= 9398 1
+ 7038 9395
+ 5 9400
+ 3436 9397
+ 17 9402
= 9403 25
= 9402 1
+ 7061 9261
+ 3436 8848
+ 2372 9407
= 9408 8441
refl 9406
law 9410
subst 9409 9261 9235 9265 9411
+ 3436 8441
+ 2372 8409
= 9413 9414
+ 1021 8
+ 1021 1
+ 5 9417
= 9416 9418
all 9419
spec 34 7038 1196
spec 9420 7061 9421
spec 9415 8749 9422
subst 9405 9406 9236 9412 9423
refl 9401
law 9425
subst 9404 9400 9236 9424 9426
+ 9392 1
+ 17 8409
= 9428 9429
spec 6320 7038 6321
spec 9430 9395 9431
subst 9399 9401 9237 9427 9432
* 51 9390
* 17 9390
+ 9434 9435
* 51 9392
* 112 9392
+ 9437 9438
= 9439 1
+ 9390 9435
+ 9392 9438
= 9442 9428
= 9438 1
+ 69 8884
* 112 3436
+ 694 9446
= 9447 1
+ 7061 8884
+ 2372 9446
= 9450 8441
= 9446 1
* 7061 112
spec 8515 112 8516
* 694 127
= 9455 2278
refl 8894
law 9457
subst 9456 69 7061 8650 9458
= 1 9455
spec 8792 112 8793
subst 9460 8894 8884 9461 9458
subst 9452 8894 9453 9459 9462
subst 9452 9453 8749 9454 9463
refl 9449
law 9465
subst 9451 8884 8749 9464 9466
+ 1 9446
= 9447 9468
refl 9445
law 9470
subst 9469 69 7061 8650 9471
subst 9448 9449 9395 9467 9472
* 112 25
+ 694 638
= 9474 9475
spec 7258 5 7259
spec 9476 7038 9477
subst 9444 9445 9395 9473 9478
refl 9441
law 9480
subst 9443 9435 9395 9479 9481
+ 1 9438
= 9439 9483
= 9437 1
+ 343 8552
* 51 3436
+ 2018 9487
= 9488 1
+ 5 8552
+ 17 9487
= 9491 25
spec 56 7038 1196
refl 9490
law 9494
subst 9492 8552 7038 9493 9495
+ 1 9487
= 9488 9497
refl 9486
law 9499
subst 9498 343 5 2048 9500
subst 9489 9490 9390 9496 9501
spec 7846 7038 7852
subst 9485 9486 9390 9502 9503
refl 9436
law 9505
subst 9484 9434 9390 9504 9506
subst 9440 9441 9396 9482 9507
spec 9372 9390 9373
subst 9394 9436 9396 9508 9509
subst 9394 9396 9237 9433 9510
* 2385 1129
* 2387 9071
= 9513 7925
= 9071 1
* 2387 5
* 6555 17
= 9517 1
+ 343 148
+ 2018 146
= 9520 1
+ 5 148
+ 17 146
= 9523 25
refl 9522
law 9525
subst 9524 148 7038 7781 9526
+ 1 146
= 9520 9528
refl 9519
law 9530
subst 9529 343 5 2048 9531
subst 9521 9522 9390 9527 9532
spec 7946 5 7947
subst 9518 9519 9390 9533 9534
= 9071 3235
refl 1129
law 9537
subst 9536 246 2387 7422 9538
subst 9515 9516 9390 9535 9539
refl 9512
law 9541
subst 9514 1129 9390 9540 9542
* 1 9071
= 9224 9544
refl 9218
law 9546
subst 9545 168 2385 2449 9547
subst 9226 9512 9391 9543 9548
subst 9226 9391 9237 9511 9549
subst 9226 9237 9228 9389 9550
subst 9226 9228 3733 9234 9551
subst 9225 9218 3733 9552 9547
* 5353 1
= 9554 9097
= 1 9221
= 9221 1
* 362 246
* 9558 3733
* 449 223
* 9560 5353
* 1 5353
= 9561 9562
* 449 1
= 9564 9155
spec 66 362 1196
spec 9565 246 9566
refl 9559
law 9568
subst 9563 9558 3733 9567 9569
= 1 9561
* 9560 1
* 449 234
= 9572 9573
* 501 5
* 9575 1
* 501 59
= 9576 9577
all 9578
spec 86 362 1196
spec 9579 246 9580
spec 9574 3733 9581
subst 9571 9559 9219 9582 9569
subst 9557 9559 9038 9570 9583
refl 9219
law 9585
subst 9556 9219 9038 9584 9586
refl 9039
law 9588
subst 9555 9038 9219 9587 9589
subst 9223 3733 9218 9553 9590
* 9071 1
* 4311 9592
* 9224 9564
= 9593 9594
* 4357 59
* 501 1
* 231 9597
= 9596 9598
all 9599
* 226 17
* 9601 59
* 521 70
= 9602 9603
all 9604
all 9605
spec 700 168 1196
spec 9606 362 9607
spec 9600 1129 9608
spec 9595 9080 9609
subst 9217 9220 9039 9591 9610
refl 9101
law 9612
subst 9216 9101 9039 9611 9613
refl 9095
law 9615
subst 9215 9039 9101 9614 9616
subst 9100 9103 9086 9213 9617
+ 9092 1
= 9093 9619
refl 9091
law 9621
subst 9620 9037 9040 1196 9622
subst 9094 9095 9086 9618 9623
+ 9073 1
* 5354 9625
+ 9092 9191
= 9626 9627
* 9061 8
+ 9062 9197
= 9629 9630
all 9631
spec 74 3734 1196
spec 9632 9081 9633
spec 9628 1 9634
subst 9089 9091 9086 9624 9635
mp 9087 9088 9636
intro 9637
mp 9079 9083 9638
intro 9639
mp 9070 1196 9640
intro 9641
gen 9642
mp 9043 9059 9643
intro 9644
dne 9645
mp 9036 1196 9646
intro 9647
gen 9648
mp 8952 9027 9649
intro 9650
dne 9651
mp 8949 1196 9652
intro 9653
gen 9654
mp 218 1196 9655
intro 9656
dne 9657
intro 9658
intro 9659
intro 9660
intro 9661
gen 9662
gen 9663
gen 9664
gen 9665
mp 742 8939 9666
intro 9667
* 1798 69
= 9669 1
* 112 83
* 112 69
* 127 9672
= 9673 1
* 112 7360
* 146 148
= 1 9676
spec 9296 70 9297
refl 696
law 9679
subst 9677 696 9675 9678 9680
= 9673 2377
= 9672 1
* 17 148
= 1 9684
= 9684 1
= 9684 70
refl 7360
law 9688
subst 9687 70 3235 8501 9689
subst 9686 8882 8745 8903 9690
subst 9685 7360 8745 9691 9689
* 17 64
= 9266 1
* 1 69
= 9275 59
refl 9695
law 9697
subst 9696 69 7061 8650 9698
* 3235 5
spec 8493 5 8494
* 70 5
= 9287 3235
refl 9702
law 9704
subst 9703 70 3235 8501 9705
= 1 9287
spec 8476 5 8506
subst 9707 9702 9693 9708 9705
subst 9694 9702 9700 9706 9709
subst 9694 9700 9695 9701 9710
subst 9694 9695 8745 9699 9711
= 9672 638
refl 83
law 9714
subst 9713 59 64 8469 9715
subst 9683 9693 8745 9712 9716
subst 9683 8745 7360 9692 9717
refl 9671
law 9719
subst 9682 83 7360 9718 9720
subst 9674 9675 696 9681 9721
spec 7755 59 7758
subst 9670 9671 696 9722 9723
gen 9724
gen 9725
gen 9726
gen 9727
mp 701 9668 9728
intro 9729
spec 683 1 1196
mp 629 9731 1196
* 168 1
* 17 8375
s 9734
= 9733 9735
imp 9736 89
all 9737
imp 9738 89
s 59
* 6 9740
= 9741 687
spec 9737 9740 1196
s 64
* 193 9744
* 1 1
* 1 9746
s 9747
= 9745 9748
subst 1118 5 193 1196 2902
* 6 5
s 9751
* 3987 9752
= 9753 1
+ 9746 9747
+ 9746 9755
+ 9746 9756
+ 1 9757
+ 1 9758
+ 1 9759
+ 51 9760
+ 51 9761
* 193 193
* 193 9763
s 9764
* 6 6
* 6 9766
s 9767
= 1 9768
= 9768 1
+ 9761 51
+ 685 686
+ 685 9772
+ 685 9773
+ 5 9774
+ 5 9775
+ 5 9776
+ 51 9777
+ 9778 51
= 9779 1
+ 9760 51
+ 51 9781
+ 9777 51
+ 51 9783
= 9784 415
= 9783 1
+ 51 9759
+ 1 9787
spec 7882 9759 7884
+ 9759 51
+ 1 9790
+ 9776 51
+ 5 9792
= 9793 8
= 9792 1
+ 51 9758
+ 1 9796
spec 7882 9758 7884
+ 9758 51
+ 1 9799
+ 9775 51
+ 5 9801
= 9802 8
= 9801 1
+ 51 9757
+ 1 9805
spec 7882 9757 7884
+ 9757 51
+ 1 9808
+ 9774 51
+ 5 9810
= 9811 8
= 9810 1
+ 51 9756
+ 9746 9814
+ 685 415
+ 685 1
+ 51 9817
= 9816 9818
+ 8375 8
+ 8375 1
+ 5 9821
= 9820 9822
all 9823
spec 34 9746 1196
spec 9824 51 9825
spec 9819 9756 9826
+ 9756 51
+ 9746 9828
+ 9773 51
+ 685 9830
= 9831 9817
= 9830 1
+ 51 9755
+ 9746 9834
spec 9819 9755 9826
+ 9755 51
+ 9746 9837
+ 9772 51
+ 685 9839
= 9840 9817
= 9839 1
+ 51 9747
+ 9746 9843
spec 9819 9747 9826
+ 9747 51
+ 9746 9846
+ 686 51
+ 685 9848
= 9849 9817
+ 686 1
+ 1 686
= 9851 9852
spec 15 9747 1196
spec 9853 51 9854
refl 9847
law 9856
subst 9850 9846 9843 9855 9857
+ 9772 1
+ 685 9851
= 9859 9860
+ 8375 5
+ 9862 1
= 9863 9820
all 9864
spec 23 9746 1196
spec 9865 9747 9866
spec 9861 51 9867
subst 9842 9847 9844 9858 9868
subst 9842 9844 9834 9845 9869
refl 9838
law 9871
subst 9841 9837 9834 9870 9872
+ 9773 1
+ 685 9859
= 9874 9875
spec 9865 9755 9866
spec 9876 51 9877
subst 9833 9838 9835 9873 9878
subst 9833 9835 9814 9836 9879
refl 9829
law 9881
subst 9832 9828 9814 9880 9882
+ 9774 1
+ 685 9874
= 9884 9885
spec 9865 9756 9866
spec 9886 51 9887
subst 9813 9829 9815 9883 9888
subst 9813 9815 9805 9827 9889
refl 9809
law 9891
subst 9812 9808 9805 9890 9892
+ 9775 1
+ 5 9884
= 9894 9895
spec 22 9757 6363
spec 9896 51 9897
subst 9804 9809 9806 9893 9898
subst 9804 9806 9796 9807 9899
refl 9800
law 9901
subst 9803 9799 9796 9900 9902
+ 9776 1
+ 5 9894
= 9904 9905
spec 22 9758 6363
spec 9906 51 9907
subst 9795 9800 9797 9903 9908
subst 9795 9797 9787 9798 9909
refl 9791
law 9911
subst 9794 9790 9787 9910 9912
+ 9777 1
+ 5 9904
= 9914 9915
spec 22 9759 6363
spec 9916 51 9917
subst 9786 9791 9788 9913 9918
subst 9786 9788 9761 9789 9919
refl 9782
law 9921
subst 9785 9781 9761 9920 9922
+ 9778 1
+ 51 9914
= 9924 9925
spec 8424 9760 8425
spec 9926 51 9927
subst 9780 9782 9762 9923 9928
s 9761
= 1 9779
+ 9761 0
s 9932
+ 9778 0
s 9934
= 9935 193
add0 9761
law 9937
refl 9933
law 9939
subst 9936 9932 9761 9938 9940
addS 9761 0
law 9942
subst 9780 9933 9930 9941 9943
refl 9771
law 9945
subst 9931 9771 9930 9944 9946
= 9768 193
= 9767 1
+ 1 9746
+ 1 9950
+ 51 9951
* 415 9952
+ 5 685
+ 5 9954
+ 51 9955
* 3119 9956
= 9957 1
+ 1 9756
+ 9952 9959
+ 5 9773
+ 9956 9961
= 9962 1
+ 9951 9959
+ 51 9964
+ 9955 9961
+ 51 9966
= 9967 415
= 9966 1
+ 9950 9959
+ 1 9970
+ 9954 9961
+ 5 9972
= 9973 8
= 9972 1
+ 9746 9959
+ 1 9976
+ 685 9961
+ 5 9978
= 9979 8
+ 685 8
+ 5 9817
= 9981 9982
spec 9824 1 9825
spec 9983 9756 9984
refl 9977
law 9986
subst 9980 9976 9758 9985 9987
+ 9954 1
= 9989 9982
spec 22 9746 6363
spec 9990 9959 9991
subst 9975 9977 9759 9988 9992
refl 9971
law 9994
subst 9974 9970 9759 9993 9995
+ 9955 1
+ 5 9989
= 9997 9998
spec 22 9950 6363
spec 9999 9959 10000
subst 9969 9971 9760 9996 10001
refl 9965
law 10003
subst 9968 9964 9760 10002 10004
+ 9956 1
+ 51 9997
= 10006 10007
spec 8424 9951 8425
spec 10008 9959 10009
subst 9963 9965 9761 10005 10010
* 51 9952
* 1 9952
+ 10012 10013
* 51 9956
* 5 9956
+ 10015 10016
= 10017 1
+ 9952 10013
+ 9956 10016
= 10020 10006
= 10016 1
* 1 9951
+ 52 10023
* 5 9955
+ 2765 10025
= 10026 1
+ 1 10023
+ 5 10025
= 10029 8
= 10025 1
* 1 9950
+ 9746 10032
* 5 9954
+ 685 10034
= 10035 9817
* 5 8
+ 685 59
= 10037 10038
spec 73 1 2784
spec 10039 9746 10040
refl 10033
law 10042
subst 10036 10032 9755 10041 10043
spec 10039 9950 10040
subst 10031 10033 9756 10044 10045
refl 10028
law 10047
subst 10030 10023 9756 10046 10048
+ 1 10025
= 10026 10050
refl 10024
law 10052
subst 10051 52 1 2771 10053
subst 10027 10028 9959 10049 10054
spec 2783 9951 2785
subst 10022 10024 9959 10055 10056
refl 10019
law 10058
subst 10021 10013 9959 10057 10059
+ 1 10016
= 10017 10061
= 10015 1
* 51 9951
+ 8549 10064
* 51 9955
+ 8549 10066
= 10067 1
+ 51 10064
+ 51 10066
= 10070 415
= 10066 1
* 51 9950
+ 55 10073
* 51 9954
+ 343 10075
= 10076 1
+ 1 10073
+ 5 10075
= 10079 8
= 10075 1
* 51 9746
+ 55 10082
* 51 685
+ 343 10084
= 10085 1
+ 1 10082
+ 5 10084
= 10088 8
spec 56 9746 1196
refl 10087
law 10091
subst 10089 10082 9746 10090 10092
+ 1 10084
= 10085 10094
refl 10083
law 10096
subst 10095 55 1 3181 10097
subst 10086 10087 9950 10093 10098
spec 7850 1 7851
spec 7849 9746 10100
subst 10081 10083 9950 10099 10101
refl 10078
law 10103
subst 10080 10073 9950 10102 10104
+ 1 10075
= 10076 10106
refl 10074
law 10108
subst 10107 55 1 3181 10109
subst 10077 10078 9951 10105 10110
spec 7849 9950 10100
subst 10072 10074 9951 10111 10112
refl 10069
law 10114
subst 10071 10064 9951 10113 10115
+ 1 10066
= 10067 10117
refl 10065
law 10119
subst 10118 8549 51 8564 10120
subst 10068 10069 9952 10116 10121
spec 8571 9951 8572
subst 10063 10065 9952 10122 10123
refl 10014
law 10125
subst 10062 10012 9952 10124 10126
subst 10018 10019 9960 10060 10127
spec 6576 1 6577
spec 6575 9952 10129
subst 9958 10014 9960 10128 10130
subst 9958 9960 9761 10011 10131
* 415 9763
* 3119 9766
= 10134 6573
= 9766 1
* 415 415
* 3119 3119
= 10138 1
+ 415 9950
spec 8423 9950 8993
* 1 415
+ 8569 10142
* 51 3119
* 5 3119
+ 10144 10145
= 10146 1
+ 415 10142
+ 3119 10145
= 10149 8422
= 10145 1
+ 52 9746
+ 2765 685
+ 1 685
= 10153 10154
refl 10152
law 10156
subst 10155 52 1 2771 10157
spec 2783 1 2785
subst 10151 10152 9950 10158 10159
refl 10148
law 10161
subst 10150 10142 9950 10160 10162
+ 1 10145
= 10146 10164
= 10144 1
+ 8549 343
= 10167 1
+ 51 55
+ 51 343
= 10170 415
refl 10169
law 10172
subst 10171 55 1 3181 10173
+ 1 343
= 10167 10175
refl 8570
law 10177
subst 10176 8549 51 8564 10178
subst 10168 10169 415 10174 10179
spec 8571 1 8572
subst 10166 8570 415 10180 10181
refl 10143
law 10183
subst 10165 8569 415 10182 10184
subst 10147 10148 10140 10163 10185
spec 6575 415 10129
subst 10139 10143 10140 10186 10187
subst 10139 10140 9952 10141 10188
* 415 193
* 3119 6
= 10191 6573
refl 10190
law 10193
subst 10192 193 415 9016 10194
* 1 6
= 9766 10196
refl 9763
law 10198
subst 10197 193 415 9016 10199
subst 10136 10190 10137 10195 10200
subst 10136 10137 9952 10189 10201
refl 10133
law 10203
subst 10135 9763 9952 10202 10204
* 1 9766
= 9767 10206
refl 9764
law 10208
subst 10207 193 415 9016 10209
subst 9949 10133 9953 10205 10210
subst 9949 9953 9761 10132 10211
refl 9765
law 10213
subst 9948 9764 9761 10212 10214
subst 9770 9930 9771 9947 10215
subst 9770 9771 9762 9929 10216
subst 9769 9765 9762 10217 10214
+ 51 415
+ 51 9950
* 10219 10220
+ 51 3119
+ 51 9954
* 10222 10223
= 10224 1
+ 1 9959
+ 51 10226
+ 10220 10227
+ 5 9961
+ 51 10229
+ 10223 10230
= 10231 1
+ 9950 10227
+ 51 10233
+ 9954 10230
+ 51 10235
= 10236 415
= 10235 1
+ 9746 10227
+ 1 10239
+ 685 10230
+ 5 10241
= 10242 8
= 10241 1
+ 9746 10226
+ 51 10245
+ 685 10229
+ 51 10247
= 10248 415
= 10247 1
spec 9983 9959 9984
subst 10250 9977 9759 9988 10251
refl 10246
law 10253
subst 10249 10245 9759 10252 10254
spec 9819 10226 9826
subst 10244 10246 9787 10255 10256
refl 10240
law 10258
subst 10243 10239 9787 10257 10259
spec 9990 10227 9991
subst 10238 10240 9788 10260 10261
subst 10238 9788 9761 9789 10262
refl 10234
law 10264
subst 10237 10233 9761 10263 10265
+ 10223 1
+ 51 9989
= 10267 10268
spec 8424 9950 8425
spec 10269 10227 10270
subst 10232 10234 9762 10266 10271
* 51 10220
* 415 10220
+ 10273 10274
* 51 10223
* 3119 10223
+ 10276 10277
= 10278 1
+ 10220 10274
+ 10223 10277
= 10281 10267
= 10277 1
+ 1 9755
+ 10220 10284
+ 5 9772
+ 10223 10286
= 10287 1
+ 9950 10284
+ 51 10289
+ 9954 10286
+ 51 10291
= 10292 415
= 10291 1
+ 9746 10284
+ 1 10295
+ 685 10286
+ 5 10297
= 10298 8
spec 9983 9755 9984
refl 10296
law 10301
subst 10299 10295 9959 10300 10302
spec 9990 10284 9991
subst 10294 10296 10226 10303 10304
refl 10290
law 10306
subst 10293 10289 10226 10305 10307
spec 10269 10284 10270
subst 10288 10290 10227 10308 10309
* 1 10220
+ 10273 10311
* 5 10223
+ 10276 10313
= 10314 1
+ 10220 10311
+ 10223 10313
= 10317 10267
= 10313 1
+ 52 10032
+ 2765 10034
= 10321 1
+ 1 10032
+ 5 10034
= 10324 8
refl 10323
law 10326
subst 10325 10032 9755 10041 10327
+ 1 10034
= 10321 10329
refl 10320
law 10331
subst 10330 52 1 2771 10332
subst 10322 10323 10284 10328 10333
spec 2783 9950 2785
subst 10319 10320 10284 10334 10335
refl 10316
law 10337
subst 10318 10311 10284 10336 10338
+ 1 10313
= 10314 10340
= 10276 1
+ 8549 10073
+ 8549 10075
= 10344 1
+ 51 10073
+ 51 10075
= 10347 415
refl 10346
law 10349
subst 10348 10073 9950 10102 10350
= 10344 10106
refl 10343
law 10353
subst 10352 8549 51 8564 10354
subst 10345 10346 10220 10351 10355
spec 8571 9950 8572
subst 10342 10343 10220 10356 10357
refl 10312
law 10359
subst 10341 10273 10220 10358 10360
subst 10315 10316 10285 10339 10361
spec 6575 10220 10129
subst 10283 10312 10285 10362 10363
subst 10283 10285 10227 10310 10364
refl 10280
law 10366
subst 10282 10274 10227 10365 10367
+ 1 10277
= 10278 10369
refl 10275
law 10371
subst 10370 10273 10220 10358 10372
subst 10279 10280 10228 10368 10373
* 10222 1
+ 55 6573
= 10375 10376
spec 6576 415 6577
spec 10377 10220 10378
subst 10225 10275 10228 10374 10379
subst 10225 10228 9762 10272 10380
* 193 1
s 10382
* 10219 10383
* 10222 9752
= 10385 10375
= 9752 1
+ 9950 51
+ 9954 51
= 10389 1
+ 51 9746
+ 1 10391
spec 7882 9746 7884
+ 9746 51
+ 1 10394
+ 685 51
+ 5 10396
= 10397 8
= 9817 10154
spec 15 9746 1196
spec 10399 51 10400
refl 10395
law 10402
subst 10398 10394 10391 10401 10403
spec 9990 51 9991
subst 10390 10395 10392 10404 10405
subst 10390 10392 10220 10393 10406
s 9950
= 1 10389
+ 9950 0
s 10410
+ 9954 0
s 10412
= 10413 193
add0 9950
law 10415
refl 10411
law 10417
subst 10414 10410 9950 10416 10418
addS 9950 0
law 10420
subst 10390 10411 10408 10419 10421
refl 10388
law 10423
subst 10409 10388 10408 10422 10424
= 9752 193
= 9751 1
* 415 1
* 3119 5
= 10429 1
+ 55 9746
+ 343 685
= 10432 10154
refl 10431
law 10434
subst 10433 55 1 3181 10435
spec 6575 1 10129
subst 10430 10431 9950 10436 10437
= 9751 64
refl 10382
law 10440
subst 10439 193 415 9016 10441
subst 10427 10428 9950 10438 10442
refl 10383
law 10444
subst 10426 10382 9950 10443 10445
subst 10387 10408 10388 10425 10446
subst 10387 10388 10220 10407 10447
refl 10384
law 10449
subst 10386 10383 10220 10448 10450
* 1 9752
= 9753 10452
s 193
= 3987 1
+ 415 51
+ 3119 51
= 10457 1
+ 51 8997
+ 51 3124
= 10460 415
refl 10459
law 10462
subst 10461 8997 415 8999 10463
spec 8423 51 8993
subst 10458 10459 10219 10464 10465
s 415
= 1 10457
+ 415 0
s 10469
+ 3119 0
s 10471
= 10472 193
add0 415
law 10474
refl 10470
law 10476
subst 10473 10469 415 10475 10477
addS 415 0
law 10479
subst 10458 10470 10467 10478 10480
refl 10456
law 10482
subst 10468 10456 10467 10481 10483
= 3987 193
refl 10454
law 10486
subst 10485 193 415 9016 10487
subst 10455 10467 10456 10484 10488
subst 10455 10456 10219 10466 10489
* 10454 10383
refl 10491
law 10492
subst 10453 10454 10219 10490 10493
subst 9754 10384 10221 10451 10494
subst 9754 10221 9762 10381 10495
subst 9754 9762 9765 10218 10496
subst 9749 193 5 9750 10497
mp 9742 9743 10498
intro 10499
mp 9739 1196 10500
intro 10501
gen 10502
mp 196 9732 10503
intro 10504
dne 10505
intro 10506
gen 10507
mp 693 9730 10508
intro 10509
spec 198 1 1196
imp 629 2685
spec 189 0 1196
spec 10512 1 10513
mp 629 10514 1196
subst 2945 1 0 1196 2232
mp 2684 10515 10516
intro 10517
mp 192 10511 10518
intro 10519
gen 10520
mp 684 10510 10521
intro 10522
= 8 246
imp 10524 89
all 10525
imp 10526 89
imp 10527 668
imp 629 10528
all 10529
imp 10530 672
imp 10531 89
imp 10532 89
imp 629 10533
imp 10534 89
imp 10535 89
all 10536
imp 10537 89
imp 680 10538
all 10539
= 8 0
imp 10541 89
all 10542
imp 10543 89
imp 10544 668
imp 629 10545
all 10546
imp 10547 200
imp 10548 89
imp 10549 89
imp 629 10550
imp 10551 89
imp 10552 89
all 10553
imp 10554 89
ind 680
= 59 168
imp 10557 89
all 10558
imp 10559 89
imp 10544 10560
imp 629 10561
all 10562
imp 102 89
imp 10563 10564
imp 10565 89
imp 10566 89
imp 419 10567
imp 10568 89
spec 10553 193 1196
mp 419 1196 8954
= 415 0
imp 10572 89
all 10573
imp 10574 89
spec 181 0 1196
spec 2117 1 2118
spec 2116 0 10577
mp 629 10578 1196
mp 10544 10579 1196
mp 10575 10576 10580
intro 10581
dne 10582
intro 10583
intro 10584
gen 10585
mp 10563 1196 10586
mp 102 10587 5729
intro 10588
mp 10566 10571 10589
intro 10590
mp 10569 10570 10591
intro 10592
mp 10555 10556 10593
= 8 223
imp 10595 89
all 10596
imp 10597 89
imp 10598 668
imp 629 10599
all 10600
imp 885 89
imp 10601 10602
imp 10603 89
imp 10604 89
imp 629 10605
imp 10606 89
imp 10607 89
all 10608
imp 10609 89
* 5 168
= 415 10611
imp 10612 89
all 10613
imp 10614 89
* 17 246
= 59 10616
imp 10617 89
all 10618
imp 10619 89
imp 10527 10620
imp 629 10621
all 10622
= 113 10611
imp 10624 89
all 10625
imp 10626 89
imp 10627 89
imp 10623 10628
imp 10629 89
imp 10630 89
imp 10615 10631
imp 10632 89
spec 10608 10196 1196
= 415 168
imp 10635 89
all 10636
imp 10637 89
spec 636 1 1196
spec 635 6 10639
mp 629 10640 1196
spec 419 5 1196
mp 10638 10641 10642
mp 10615 1196 10643
= 1 168
imp 10645 89
= 70 112
imp 10647 89
all 10648
imp 10649 89
= 70 148
imp 10651 89
all 10652
imp 10653 89
imp 10650 10654
spec 649 1 1196
spec 648 5 10656
spec 10655 168 10657
imp 709 757
imp 629 10659
spec 10660 1 1196
mp 629 10661 1196
spec 651 17 8257
spec 209 168 8255
mp 10527 10664 1196
mp 10646 10665 1196
mp 263 10663 10666
mp 664 10662 10667
mp 668 10658 10668
mp 10620 1196 10669
intro 10670
= 64 10611
spec 10618 5 1196
= 3235 10616
subst 2945 1 168 1196 2232
* 1 246
= 251 10676
spec 66 168 1196
spec 10677 5 10678
subst 10674 168 1 10675 10679
mp 10672 10673 10680
intro 10681
mp 10620 1196 10682
intro 10683
mp 10646 10671 10684
intro 10685
dne 10686
intro 10687
intro 10688
gen 10689
mp 10623 1196 10690
= 8 10611
imp 10692 89
all 10693
imp 10694 89
spec 1821 1 1822
spec 2013 10196 10696
mp 121 10697 1196
spec 659 1 1196
spec 658 6 10699
mp 10638 10700 10642
mp 10695 10698 10701
mp 10627 10691 10702
intro 10703
mp 10630 10644 10704
intro 10705
mp 10633 10634 10706
intro 10707
intro 10708
mp 121 1196 1196
intro 10710
intro 10711
mp 673 1196 10712
intro 10713
dne 10714
mp 121 10709 10715
intro 10716
mp 671 1196 1196
intro 10718
intro 10719
mp 673 1196 10720
intro 10721
dne 10722
mp 671 10717 10723
intro 10724
mp 674 1196 1196
intro 10726
intro 10727
mp 676 1196 10728
intro 10729
dne 10730
mp 674 10725 10731
intro 10732
mp 676 1196 1430
intro 10734
dne 10735
mp 629 10733 10736
intro 10737
mp 677 10738 1196
mp 10610 1196 10739
intro 10740
gen 10741
mp 679 1196 10742
intro 10743
dne 10744
intro 10745
gen 10746
mp 10540 10594 10747
gen 10748
mp 682 10523 10749
intro 10750
+ 1847 1
= 10752 69
imp 10753 89
all 10754
imp 10755 89
= 25 1847
imp 10757 89
all 10758
imp 10759 89
= 1826 5
imp 10761 89
all 10762
imp 10763 89
imp 10764 121
imp 1834 10765
spec 2014 2765 2015
spec 10766 59 10767
= 5 2765
spec 2044 2765 2045
= 1 1847
refl 2765
law 10772
subst 10771 2765 5 6438 10773
mp 10769 10770 10774
mp 10760 10768 10775
= 1826 148
imp 10777 89
all 10778
imp 10779 89
imp 629 10780
imp 1891 10781
= 147 1896
imp 10783 89
all 10784
imp 10785 89
imp 108 10786
imp 1895 10787
all 10788
= 1810 112
imp 10790 89
all 10791
imp 10792 89
= 1908 148
imp 10794 89
all 10795
imp 10796 89
imp 108 10797
imp 10793 10798
all 10799
all 10800
spec 157 5 1196
spec 10801 5 10802
spec 10789 51 10803
spec 10782 1 10804
mp 2079 10805 2125
mp 629 10806 1196
mp 10756 10776 10807
intro 10808
gen 10809
gen 10810
mp 660 10751 10811
intro 10812
+ 2425 1
= 10814 3124
imp 10815 89
all 10816
imp 10817 89
= 7127 18
imp 10819 89
all 10820
imp 10821 89
imp 10822 2011
all 10823
spec 166 5 1196
spec 10824 1 10825
spec 164 51 10826
= 169 3124
imp 10828 89
all 10829
imp 10830 89
= 10814 168
imp 10832 89
all 10833
imp 10834 89
+ 2430 1
= 10836 246
imp 10837 89
all 10838
imp 10839 89
= 10836 5
imp 10841 89
all 10842
imp 10843 89
imp 3719 10844
imp 10840 10845
+ 6585 1
= 10847 17
imp 10848 89
all 10849
imp 10850 89
= 10847 5
imp 10852 89
all 10853
imp 10854 89
imp 108 10855
imp 10851 10856
all 10857
spec 125 3124 1196
spec 10858 6 10859
spec 10846 8997 10860
= 3124 6
imp 3129 10844
spec 110 3124 1196
spec 10863 6 10864
refl 6
law 10866
subst 10645 6 3119 3144 10867
subst 3129 3119 6 10868 3127
mp 10862 10865 10869
mp 10835 10861 10870
= 7 3124
imp 10872 89
all 10873
imp 10874 89
= 386 168
imp 10876 89
all 10877
imp 10878 89
imp 186 3719
imp 10879 10880
spec 5120 193 5121
spec 10881 8997 10882
mp 173 10883 1196
= 193 8997
imp 8996 186
spec 110 193 1196
spec 10886 8997 10887
subst 9000 8997 415 8999 9014
subst 8996 415 8997 10889 9016
mp 10885 10888 10890
mp 10875 10884 10891
mp 10831 10871 10892
mp 10818 10827 10893
intro 10894
gen 10895
gen 10896
mp 653 10813 10897
intro 10898
= 2377 694
imp 10900 89
all 10901
imp 10902 89
* 112 64
= 10904 69
spec 10901 64 1196
* 127 7061
= 10907 1
* 638 5
* 1896 17
= 10910 3235
refl 10909
law 10912
subst 10911 638 17 1196 10913
= 1 10910
spec 7756 1 7757
spec 7290 5 10916
subst 10915 10909 10904 10917 10913
subst 10908 10909 69 10914 10918
mp 10905 10906 10919
intro 10920
mp 10903 1196 10921
intro 10922
gen 10923
mp 641 1196 10924
intro 10925
dne 10926
intro 10927
gen 10928
gen 10929
gen 10930
mp 650 10899 10931
intro 10932
+ 8549 1
= 10934 69
imp 10935 89
all 10936
imp 10937 89
= 415 8549
imp 10939 89
all 10940
imp 10941 89
= 10934 5
imp 10943 89
all 10944
imp 10945 89
imp 10946 629
imp 10942 10947
spec 2117 8549 2118
spec 10948 59 10949
= 51 8549
imp 1966 629
spec 110 51 1196
spec 10952 8549 10953
= 1 8549
refl 8549
law 10956
subst 10955 8549 51 8564 10957
mp 10951 10954 10958
mp 10942 10950 10959
= 10934 148
imp 10961 89
all 10962
imp 10963 89
imp 629 10964
imp 819 10965
= 2019 1896
imp 10967 89
all 10968
imp 10969 89
imp 108 10970
imp 705 10971
all 10972
spec 2104 5 2105
spec 10973 51 10974
spec 10966 1 10975
mp 625 10976 1196
mp 629 10977 1196
mp 10938 10960 10978
intro 10979
intro 10980
gen 10981
gen 10982
mp 637 10933 10983
intro 10984
= 51 350
imp 10986 89
all 10987
imp 10988 89
imp 10989 89
imp 348 10990
imp 10991 89
= 51 285
imp 10993 89
all 10994
imp 10995 89
imp 10996 89
imp 283 10997
imp 10998 89
s 2457
+ 11000 1
= 11001 368
imp 11002 89
all 11003
imp 11004 89
+ 373 2457
= 51 11006
imp 11007 89
all 11008
imp 11009 89
imp 11010 89
imp 11005 11011
imp 11012 89
imp 10999 11013
imp 361 11014
all 11015
all 11016
imp 10992 89
imp 11017 11018
imp 11019 89
imp 11020 89
imp 10992 11021
imp 11022 89
imp 11023 89
all 11024
imp 11025 89
spec 618 51 1196
s 8549
= 342 11028
imp 11029 89
all 11030
imp 11031 89
* 1 11028
+ 11033 51
= 51 11034
imp 11035 89
all 11036
imp 11037 89
imp 11038 89
imp 11032 11039
imp 11040 89
* 168 51
s 11042
= 7 11043
imp 11044 89
all 11045
imp 11046 89
* 1 11043
+ 11048 5
= 51 11049
imp 11050 89
all 11051
imp 11052 89
imp 11053 89
imp 11047 11054
imp 11055 89
s 7038
+ 11057 1
* 366 51
s 11059
= 11058 11060
imp 11061 89
all 11062
imp 11063 89
* 1 11060
+ 11065 7038
= 51 11066
imp 11067 89
all 11068
imp 11069 89
imp 11070 89
imp 11064 11071
imp 11072 89
imp 11056 11073
imp 361 11074
all 11075
all 11076
imp 11041 89
imp 11077 11078
imp 11079 89
imp 11080 89
imp 11041 11081
imp 11082 89
spec 11024 51 1196
+ 341 0
= 11085 11028
spec 11030 0 1196
= 11085 1
= 1 11028
= 11028 1
= 11028 193
refl 11028
law 11092
subst 11091 8549 51 8564 11093
subst 11090 341 2760 2804 11094
subst 11089 11028 2760 11095 11093
+ 2760 0
add0 2760
law 11098
= 11085 9002
refl 11085
law 11101
subst 11100 341 2760 2804 11102
subst 11088 11097 2760 11099 11103
subst 11088 2760 11028 11096 11104
mp 11086 11087 11105
intro 11106
mp 11032 1196 11107
* 0 11028
+ 11109 51
= 51 11110
spec 11036 0 1196
= 1 11110
= 11110 1
+ 0 51
spec 3 51 1196
= 11110 8997
= 11109 1
* 0 2760
spec 49 2760 1196
= 11109 48
refl 11109
law 11122
subst 11121 11028 2760 11095 11123
subst 11118 11119 0 11120 11124
refl 11110
law 11126
subst 11117 11109 0 11125 11127
subst 11114 11115 51 11116 11128
subst 11113 11110 51 11129 11127
mp 11111 11112 11130
intro 11131
mp 11038 11108 11132
intro 11133
mp 11041 1196 11134
mp 11077 1196 5133
mp 11041 11136 11134
intro 11137
mp 11080 11135 11138
intro 11139
mp 11083 11084 11140
intro 11141
mp 11026 11027 11142
intro 11143
gen 11144
mp 621 10985 11145
intro 11146
= 224 2252
imp 11148 89
all 11149
imp 11150 89
+ 2257 127
= 17 11152
imp 11153 89
all 11154
imp 11155 89
imp 11156 89
imp 11151 11157
imp 11158 89
imp 11159 89
imp 2249 11160
imp 11161 89
imp 11162 89
imp 357 11163
imp 11164 89
imp 11165 89
all 11166
imp 11167 89
imp 11168 89
all 11169
imp 11170 89
imp 2277 104
imp 11171 11172
all 11173
all 11174
imp 587 11175
all 11176
imp 361 465
all 11178
all 11179
= 224 344
imp 11181 89
all 11182
imp 11183 89
+ 349 127
= 17 11185
imp 11186 89
all 11187
imp 11188 89
imp 11189 89
imp 11184 11190
imp 11191 89
imp 11192 89
imp 11180 11193
imp 11194 89
imp 11195 89
imp 357 11196
imp 11197 89
imp 11198 89
all 11199
imp 11200 89
imp 11201 89
all 11202
imp 11203 89
imp 11180 399
imp 11205 89
imp 11206 89
imp 357 11207
imp 11208 89
imp 11209 89
all 11210
imp 11211 89
imp 11212 89
all 11213
imp 11214 89
imp 11215 104
imp 11204 11216
all 11217
all 11218
ind 587
imp 361 517
all 11221
all 11222
imp 11223 399
imp 11224 89
imp 11225 89
imp 357 11226
imp 11227 89
imp 11228 89
all 11229
imp 11230 89
imp 11231 89
all 11232
imp 11233 89
imp 11234 411
spec 413 17 1196
spec 11235 1 11236
mp 11215 11237 1196
subst 2945 1 51 11238 2232
spec 11235 5 11236
mp 11204 11240 1196
subst 2043 51 1 11239 11241
intro 11242
intro 11243
gen 11244
gen 11245
mp 11219 11220 11246
= 17 2278
imp 11248 89
imp 1354 11249
imp 11250 89
imp 11251 89
all 11252
= 386 3351
imp 11254 89
all 11255
imp 11256 89
+ 3356 112
= 17 11258
imp 11259 89
all 11260
imp 11261 89
imp 11262 89
imp 11257 11263
imp 11264 89
imp 11265 89
imp 3345 11266
imp 11267 89
imp 11268 89
imp 357 11269
imp 11270 89
imp 11271 89
all 11272
imp 11273 89
imp 11274 89
all 11275
imp 11276 89
imp 4886 1374
all 11278
all 11279
= 386 4869
imp 11281 89
all 11282
imp 11283 89
+ 4874 112
= 17 11285
imp 11286 89
all 11287
imp 11288 89
imp 11289 89
imp 11284 11290
imp 11291 89
imp 11292 89
imp 11280 11293
imp 11294 89
imp 11295 89
imp 357 11296
imp 11297 89
imp 11298 89
all 11299
imp 11300 89
imp 11301 89
all 11302
imp 11303 89
imp 11304 2303
imp 11305 89
imp 11306 89
all 11307
imp 11308 89
imp 11277 11309
imp 448 1374
all 11311
all 11312
imp 11313 485
imp 11314 89
imp 11315 89
imp 357 11316
imp 11317 89
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
all 11322
imp 11323 89
imp 500 3514
all 11325
all 11326
imp 11327 536
imp 11328 89
imp 11329 89
imp 357 11330
imp 11331 89
imp 11332 89
all 11333
imp 11334 89
imp 11335 89
all 11336
imp 11337 89
= 5 6582
imp 11339 89
imp 11338 11340
imp 11341 89
imp 11342 89
all 11343
imp 11344 89
imp 11324 11345
all 11346
spec 558 112 1196
spec 11347 17 11348
spec 11310 5 11349
mp 11171 11350 1196
= 17 2301
imp 11352 89
imp 11304 11353
imp 11354 89
imp 11355 89
all 11356
= 224 3351
imp 11358 89
all 11359
imp 11360 89
+ 3356 127
= 17 11362
imp 11363 89
all 11364
imp 11365 89
imp 11366 89
imp 11361 11367
imp 11368 89
imp 11369 89
imp 3345 11370
imp 11371 89
imp 11372 89
imp 357 11373
imp 11374 89
imp 11375 89
all 11376
imp 11377 89
imp 11378 89
all 11379
imp 11380 89
imp 3417 89
imp 3465 11382
imp 11383 89
imp 11384 89
imp 357 11385
imp 11386 89
imp 11387 89
all 11388
imp 11389 89
imp 11390 89
all 11391
imp 11392 89
imp 3765 3514
all 11394
all 11395
* 1599 5
s 11397
= 386 11398
imp 11399 89
all 11400
imp 11401 89
* 1 11398
+ 11403 112
= 17 11404
imp 11405 89
all 11406
imp 11407 89
imp 11408 89
imp 11402 11409
imp 11410 89
imp 11411 89
imp 11396 11412
imp 11413 89
imp 11414 89
imp 357 11415
imp 11416 89
imp 11417 89
all 11418
imp 11419 89
imp 11420 89
all 11421
imp 11422 89
imp 11423 11340
imp 11424 89
imp 11425 89
all 11426
imp 11427 89
imp 11393 11428
imp 448 3514
all 11430
all 11431
imp 11432 485
imp 11433 89
imp 11434 89
imp 357 11435
imp 11436 89
imp 11437 89
all 11438
imp 11439 89
imp 11440 89
all 11441
imp 11442 89
* 5 3803
s 11444
+ 11445 1
= 11446 368
imp 11447 89
all 11448
imp 11449 89
+ 373 11444
= 127 11451
imp 11452 89
all 11453
imp 11454 89
imp 11455 89
imp 11450 11456
imp 11457 89
imp 292 11458
imp 500 11459
all 11460
all 11461
imp 11462 536
imp 11463 89
imp 11464 89
imp 357 11465
imp 11466 89
imp 11467 89
all 11468
imp 11469 89
imp 11470 89
all 11471
imp 11472 89
= 5 9155
imp 11474 89
imp 11473 11475
imp 11476 89
imp 11477 89
all 11478
imp 11479 89
imp 11443 11480
all 11481
spec 558 127 1196
spec 11482 112 11483
spec 11429 5 11484
mp 11381 11485 1196
= 112 17
= 6265 1
mp 11352 1196 1196
intro 11489
intro 11490
mp 11354 1196 11491
intro 11492
dne 11493
subst 1107 17 2301 11494 1979
= 6265 6582
= 224 4869
imp 11497 89
all 11498
imp 11499 89
+ 4874 127
= 17 11501
imp 11502 89
all 11503
imp 11504 89
imp 11505 89
imp 11500 11506
imp 11507 89
imp 11508 89
imp 11280 11509
imp 11510 89
imp 11511 89
imp 357 11512
imp 11513 89
imp 11514 89
all 11515
imp 11516 89
imp 11517 89
all 11518
imp 11519 89
= 1128 11398
imp 11521 89
all 11522
imp 11523 89
+ 11403 225
= 17 11525
imp 11526 89
all 11527
imp 11528 89
imp 11529 89
imp 11524 11530
imp 11531 89
imp 11532 89
imp 11396 11533
imp 11534 89
imp 11535 89
imp 357 11536
imp 11537 89
imp 11538 89
all 11539
imp 11540 89
imp 11541 89
all 11542
imp 11543 89
imp 11423 2043
imp 11544 11545
= 169 3498
imp 11547 89
all 11548
imp 11549 89
imp 11550 11459
all 11551
all 11552
* 3418 5
s 11554
= 224 11555
imp 11556 89
all 11557
imp 11558 89
* 1 11555
+ 11560 127
= 17 11561
imp 11562 89
all 11563
imp 11564 89
imp 11565 89
imp 11559 11566
imp 11567 89
imp 11568 89
imp 11553 11569
imp 11570 89
imp 11571 89
imp 357 11572
imp 11573 89
imp 11574 89
all 11575
imp 11576 89
imp 11577 89
all 11578
imp 11579 89
= 386 11555
imp 11581 89
all 11582
imp 11583 89
+ 11560 112
= 17 11585
imp 11586 89
all 11587
imp 11588 89
imp 11589 89
imp 11584 11590
imp 11591 89
imp 11592 89
imp 11553 11593
imp 11594 89
imp 11595 89
imp 357 11596
imp 11597 89
imp 11598 89
all 11599
imp 11600 89
imp 11601 89
all 11602
imp 11603 89
imp 11604 104
imp 11580 11605
all 11606
spec 11607 5 1196
spec 11546 1 11608
= 112 590
imp 11610 89
imp 11520 11611
mp 11520 1196 1196
intro 11613
intro 11614
mp 11612 1196 11615
intro 11616
dne 11617
mp 11520 11609 11618
mp 11304 1196 1196
intro 11620
intro 11621
mp 11354 1196 11622
intro 11623
dne 11624
mp 11304 11619 11625
refl 590
law 11627
subst 11496 5 1 11626 11628
subst 11488 2301 17 11495 11629
mp 11610 1196 1196
intro 11631
intro 11632
mp 11612 1196 11633
intro 11634
dne 11635
subst 2603 590 17 11630 11636
mp 11487 1196 11637
intro 11638
gen 11639
mp 11357 11486 11640
intro 11641
dne 11642
mp 37 1196 11643
intro 11644
gen 11645
mp 11253 11351 11646
intro 11647
dne 11648
intro 11649
intro 11650
gen 11651
gen 11652
intro 11653
gen 11654
mp 11177 11247 11655
gen 11656
mp 589 11147 11657
intro 11658
imp 11253 89
= 112 2301
imp 11661 89
imp 11304 11662
imp 11663 89
imp 11664 89
all 11665
imp 11666 89
s 9601
= 7 11668
imp 11669 89
all 11670
imp 11671 89
* 1 11668
+ 11673 5
= 112 11674
imp 11675 89
all 11676
imp 11677 89
imp 11678 89
imp 11672 11679
imp 11680 89
imp 11681 89
all 11682
imp 3562 89
all 11684
imp 11685 89
all 11686
spec 442 5 1196
spec 11687 1 11688
spec 440 112 11689
= 127 6582
imp 11691 89
imp 11423 11692
imp 11693 89
imp 11694 89
all 11695
imp 11696 89
spec 11695 1 1196
= 127 350
imp 11699 89
all 11700
imp 11701 89
imp 11702 89
imp 348 11703
imp 11704 89
= 362 285
imp 11706 89
all 11707
imp 11708 89
imp 11709 89
imp 283 11710
imp 11711 89
= 362 1292
imp 11713 89
all 11714
imp 11715 89
imp 11716 89
imp 1291 11717
imp 11718 89
imp 11712 11719
imp 1284 11720
all 11721
all 11722
= 169 1305
imp 11724 89
all 11725
imp 11726 89
+ 1310 17
= 127 11728
imp 11729 89
all 11730
imp 11731 89
imp 11732 89
imp 11727 11733
imp 11734 89
imp 11735 89
imp 11723 11736
imp 11737 89
imp 11738 89
imp 11705 11739
imp 11740 89
imp 11741 89
all 11742
imp 11743 89
spec 11302 17 1196
= 342 3628
imp 11746 89
all 11747
imp 11748 89
+ 3633 51
= 112 11750
imp 11751 89
all 11752
imp 11753 89
imp 11754 89
imp 11749 11755
imp 11756 89
* 366 127
s 11758
= 504 11759
imp 11760 89
all 11761
imp 11762 89
* 1 11759
+ 11764 502
= 225 11765
imp 11766 89
all 11767
imp 11768 89
imp 11769 89
imp 11763 11770
imp 11771 89
imp 995 11772
imp 500 11773
all 11774
all 11775
imp 11776 11682
imp 11777 89
imp 11778 89
imp 11757 11779
imp 11780 89
spec 11742 5 1196
mp 11757 1196 1196
= 386 1599
imp 11784 89
all 11785
imp 11786 89
* 3672 225
s 11788
= 1287 11789
imp 11790 89
all 11791
imp 11792 89
* 1 11789
+ 11794 1285
= 362 11795
imp 11796 89
all 11797
imp 11798 89
imp 11799 89
imp 11793 11800
imp 11801 89
imp 4396 11802
imp 11787 11803
* 366 362
s 11805
= 1361 11806
imp 11807 89
all 11808
imp 11809 89
* 1 11806
+ 11811 1359
= 449 11812
imp 11813 89
all 11814
imp 11815 89
imp 11816 89
imp 11810 11817
imp 11818 89
imp 852 11819
imp 3422 11820
all 11821
spec 11822 5 1196
spec 11804 1 11823
= 2657 1546
imp 11825 89
all 11826
imp 11827 89
imp 4633 3719
imp 4913 11829
spec 5120 362 5121
spec 11830 444 11831
mp 500 11832 1196
spec 102 362 1196
mp 11828 11833 11834
mp 2246 11824 11835
mp 995 11836 1196
intro 11837
intro 11838
gen 11839
gen 11840
mp 11776 1196 11841
mp 11681 11842 1196
intro 11843
mp 11778 11783 11844
intro 11845
mp 11781 11782 11846
intro 11847
mp 11744 11745 11848
intro 11849
mp 11304 1196 11850
* 2250 17
s 11852
= 365 11853
imp 11854 89
all 11855
imp 11856 89
* 1 11853
+ 11858 363
= 112 11859
imp 11860 89
all 11861
imp 11862 89
imp 11863 89
imp 11857 11864
imp 11865 89
= 224 11853
imp 11867 89
all 11868
imp 11869 89
+ 11858 127
= 112 11871
imp 11872 89
all 11873
imp 11874 89
imp 11875 89
imp 11870 11876
imp 11877 89
* 3349 112
s 11879
= 1128 11880
imp 11881 89
all 11882
imp 11883 89
* 1 11880
+ 11885 225
= 127 11886
imp 11887 89
all 11888
imp 11889 89
imp 11890 89
imp 11884 11891
imp 11892 89
= 7 11880
imp 11894 89
all 11895
imp 11896 89
+ 11885 5
= 127 11898
imp 11899 89
all 11900
imp 11901 89
imp 11902 89
imp 11897 11903
imp 11904 89
imp 11905 2603
imp 11893 11906
* 3402 127
s 11908
= 169 11909
imp 11910 89
all 11911
imp 11912 89
* 1 11909
+ 11914 17
= 225 11915
imp 11916 89
all 11917
imp 11918 89
imp 11919 89
imp 11913 11920
imp 11921 89
= 7 11909
imp 11923 89
all 11924
imp 11925 89
+ 11914 5
= 225 11927
imp 11928 89
all 11929
imp 11930 89
imp 11931 89
imp 11926 11932
imp 11933 89
imp 11934 104
imp 11922 11935
all 11936
imp 4396 104
imp 4384 11938
all 11939
all 11940
= 449 314
imp 11942 89
all 11943
imp 11944 89
imp 11945 89
imp 312 11946
imp 11947 89
= 449 326
imp 11949 89
all 11950
imp 11951 89
imp 11952 89
imp 325 11953
imp 11954 89
imp 11955 104
imp 11948 11956
all 11957
all 11958
all 11959
spec 339 17 1196
spec 11960 5 11961
spec 11941 223 11962
spec 11937 112 11963
spec 11907 2301 11964
mp 11878 11965 1196
= 1128 226
imp 11967 89
all 11968
imp 11969 89
= 1256 444
imp 11971 89
all 11972
imp 11973 89
* 444 112
s 11975
= 7 11976
imp 11977 89
all 11978
imp 11979 89
* 1 11976
+ 11981 5
= 127 11982
imp 11983 89
all 11984
imp 11985 89
imp 11986 89
imp 11980 11987
imp 11988 89
= 452 11880
imp 11990 89
all 11991
imp 11992 89
+ 11885 450
= 127 11994
imp 11995 89
all 11996
imp 11997 89
imp 11998 89
imp 11993 11999
imp 12000 89
imp 11989 12001
imp 11974 12002
imp 2246 11773
all 12004
spec 12005 127 1196
spec 12003 1 12006
spec 92 223 1196
mp 11970 12007 12008
mp 11681 12009 1196
mp 11866 11966 12010
mp 11661 11851 12011
intro 12012
mp 11664 11698 12013
intro 12014
mp 11697 1196 12015
intro 12016
gen 12017
mp 11683 11690 12018
intro 12019
dne 12020
intro 12021
mp 484 1196 1196
intro 12023
intro 12024
mp 486 1196 12025
intro 12026
dne 12027
mp 484 12022 12028
intro 12029
mp 468 1196 1196
intro 12031
intro 12032
mp 486 1196 12033
intro 12034
dne 12035
mp 468 12030 12036
intro 12037
mp 487 1196 1196
intro 12039
intro 12040
mp 489 1196 12041
intro 12042
dne 12043
mp 487 12038 12044
intro 12045
mp 489 1196 4286
intro 12047
dne 12048
mp 357 12046 12049
intro 12050
mp 490 12051 1196
mp 11667 1196 12052
intro 12053
gen 12054
mp 492 1196 12055
intro 12056
dne 12057
mp 11660 1196 12058
intro 12059
gen 12060
mp 495 1196 12061
intro 12062
dne 12063
intro 12064
gen 12065
gen 12066
gen 12067
mp 559 11659 12068
intro 12069
imp 301 89
all 12071
+ 796 5
= 12073 17
imp 12074 89
all 12075
imp 12076 89
imp 12077 89
imp 325 12078
imp 12079 89
imp 12080 89
all 12081
imp 12082 89
* 193 5
spec 431 12084 1196
spec 12083 17 12085
imp 333 89
all 12087
imp 12088 89
spec 12087 1 1196
= 12073 225
imp 12091 89
all 12092
imp 12093 89
imp 12094 89
imp 325 12095
imp 12096 89
imp 12097 333
* 722 1
+ 12099 5
= 12100 362
imp 12101 89
all 12102
imp 12103 89
imp 12104 89
imp 3380 12105
imp 12106 89
imp 12107 3389
all 12108
= 294 449
imp 12110 89
all 12111
imp 12112 89
imp 12113 89
imp 283 12114
imp 12115 89
= 449 285
imp 12117 89
all 12118
imp 12119 89
imp 12120 89
imp 283 12121
imp 12122 89
imp 12116 12123
all 12124
all 12125
spec 436 112 1196
spec 12126 17 12127
spec 12109 5 12128
spec 12098 1 12129
mp 301 12130 1196
mp 292 12090 12131
intro 12132
mp 12089 1196 12133
intro 12134
gen 12135
mp 12072 12086 12136
intro 12137
dne 12138
gen 12139
gen 12140
gen 12141
mp 443 12070 12142
intro 12143
mp 283 1196 1196
intro 12145
intro 12146
mp 300 1196 12147
intro 12148
dne 12149
mp 283 1196 12150
mp 298 1196 1196
intro 12152
intro 12153
mp 300 1196 12154
intro 12155
dne 12156
spec 316 1 1196
= 225 1
+ 5841 17
= 12160 42
= 796 313
spec 66 279 1196
spec 12162 1 12163
refl 294
law 12165
subst 12161 293 284 12164 12166
= 1 12160
subst 12168 294 127 1196 12166
subst 12159 294 285 12167 12169
mp 286 12158 12170
intro 12171
mp 318 1196 12172
intro 12173
gen 12174
mp 297 12157 12175
intro 12176
dne 12177
mp 289 12151 12178
intro 12179
intro 12180
gen 12181
gen 12182
gen 12183
gen 12184
mp 437 12144 12185
intro 12186
= 264 168
imp 12188 89
all 12189
imp 12190 89
imp 12191 89
imp 263 12192
imp 12193 89
imp 12194 89
all 12195
imp 12196 89
imp 430 12197
all 12198
= 7 168
imp 12200 89
all 12201
imp 12202 89
+ 9733 5
= 12204 0
imp 12205 89
all 12206
imp 12207 89
imp 12208 89
imp 12203 12209
imp 12210 89
imp 12211 89
all 12212
imp 12213 89
ind 430
+ 58 0
= 12216 0
imp 12217 89
all 12218
imp 12219 89
imp 12220 89
imp 419 12221
imp 12222 89
spec 12212 0 1196
* 193 0
+ 12225 0
= 12226 0
spec 12218 0 1196
* 6 0
+ 12229 0
= 12230 1
mul0 193
law 12232
add0 12225
law 12234
subst 12231 12225 0 12233 12235
mp 12227 12228 12236
intro 12237
mp 12220 10571 12238
intro 12239
mp 12223 12224 12240
intro 12241
mp 12214 12215 12242
+ 234 5
= 12244 246
imp 12245 89
all 12246
imp 12247 89
imp 12248 89
imp 8048 12249
imp 12250 89
imp 12251 89
all 12252
imp 12253 89
mp 424 1196 1196
intro 12255
intro 12256
mp 426 1196 12257
intro 12258
dne 12259
+ 9144 5
= 12261 223
imp 12262 89
all 12263
imp 12264 89
imp 12265 89
imp 8134 12266
imp 12267 89
imp 12268 89
all 12269
imp 12270 89
= 6 246
imp 12272 89
= 3667 223
imp 12274 89
all 12275
imp 12276 89
+ 234 168
= 12278 246
imp 12279 89
all 12280
imp 12281 89
imp 12282 89
imp 12277 12283
imp 12284 89
spec 12269 6 1196
imp 3123 89
= 3673 5
imp 12288 89
all 12289
imp 12290 89
imp 12287 12291
imp 3719 12292
spec 210 6 1196
spec 12293 246 12294
mp 5069 12295 1196
mp 12273 12296 1196
mp 12277 1196 12297
+ 251 6
= 12299 168
spec 12280 1 1196
+ 231 168
= 12302 1
s 264
+ 231 17
s 12305
= 12306 193
refl 12304
law 12308
subst 12307 264 17 1196 12309
addS 251 5
law 12311
subst 12303 12304 168 12310 12312
mp 12300 12301 12313
intro 12314
mp 12282 12298 12315
intro 12316
mp 12285 12286 12317
intro 12318
mp 12271 1196 12319
intro 12320
+ 234 0
= 12322 246
imp 12323 89
all 12324
imp 12325 89
imp 12326 89
imp 5942 12327
imp 12328 89
spec 12269 0 1196
spec 419 112 1196
mp 5942 1196 12331
* 246 193
+ 12333 0
= 12334 168
spec 12324 193 1196
* 223 6
+ 12337 0
= 12338 1
+ 251 246
+ 231 223
= 12341 1
+ 64 1
+ 64 168
= 12343 12344
= 1 223
subst 10645 6 246 1196 10867
refl 246
law 12348
subst 12346 246 6 12347 12349
+ 58 6
refl 12351
law 12352
subst 12345 6 246 12350 12353
subst 12342 12299 168 12313 12354
mulS 246 1
law 12356
add0 12333
law 12358
subst 12339 12333 12340 12357 12359
subst 12339 12340 168 12355 12360
mp 12335 12336 12361
intro 12362
mp 12326 12332 12363
intro 12364
mp 12329 12330 12365
intro 12366
mp 12271 1196 12367
intro 12368
mp 12273 12321 12369
intro 12370
dne 12371
mp 12271 1196 12372
intro 12373
gen 12374
mp 423 12260 12375
intro 12376
dne 12377
intro 12378
mp 263 1196 1196
intro 12380
intro 12381
mp 426 1196 12382
intro 12383
dne 12384
mp 263 12379 12385
mp 12254 1196 12386
intro 12387
gen 12388
mp 429 1196 12389
intro 12390
dne 12391
intro 12392
gen 12393
mp 12199 12243 12394
gen 12395
mp 432 12187 12396
intro 12397
imp 97 419
spec 175 0 1196
spec 12399 1 12400
mp 97 12401 2226
gen 12402
mp 420 12398 12403
intro 12404
= 5 51
= 224 3628
imp 12407 89
all 12408
imp 12409 89
+ 3633 127
= 112 12411
imp 12412 89
all 12413
imp 12414 89
imp 12415 89
imp 12410 12416
imp 12417 89
imp 3641 1851
imp 12418 12419
= 169 3592
imp 12421 89
all 12422
imp 12423 89
+ 3597 17
= 127 12425
imp 12426 89
all 12427
imp 12428 89
imp 12429 89
imp 12424 12430
imp 12431 89
= 7 3592
imp 12433 89
all 12434
imp 12435 89
+ 3597 5
= 127 12437
imp 12438 89
all 12439
imp 12440 89
imp 12441 89
imp 12436 12442
imp 12443 89
imp 12444 104
imp 12432 12445
all 12446
= 362 314
imp 12448 89
all 12449
imp 12450 89
imp 12451 89
imp 312 12452
imp 12453 89
= 362 326
imp 12455 89
all 12456
imp 12457 89
imp 12458 89
imp 325 12459
imp 12460 89
imp 12461 104
imp 12454 12462
all 12463
all 12464
all 12465
spec 339 5 1196
spec 12466 1 12467
spec 337 0 12468
spec 12447 17 12469
spec 12420 51 12470
mp 398 12471 1196
mp 357 12472 1196
intro 12473
mp 398 1196 1196
intro 12475
intro 12476
mp 400 1196 12477
intro 12478
dne 12479
mp 398 12474 12480
intro 12481
mp 385 1196 1196
intro 12483
intro 12484
mp 400 1196 12485
intro 12486
dne 12487
mp 385 12482 12488
intro 12489
mp 401 1196 1196
intro 12491
intro 12492
mp 403 1196 12493
intro 12494
dne 12495
mp 401 12490 12496
intro 12497
mp 403 1196 4286
intro 12499
dne 12500
mp 357 12498 12501
intro 12502
mp 404 12503 1196
mp 1958 1196 12504
intro 12505
gen 12506
mp 406 1196 12507
intro 12508
dne 12509
mp 12406 1196 12510
intro 12511
gen 12512
mp 409 1196 12513
intro 12514
dne 12515
intro 12516
gen 12517
gen 12518
mp 414 12405 12519
intro 12520
+ 796 17
= 12522 225
imp 12523 89
all 12524
imp 12525 89
imp 12526 89
imp 312 12527
imp 12528 89
+ 5984 112
= 12530 362
imp 12531 89
all 12532
imp 12533 89
imp 12534 89
imp 5822 12535
imp 12536 89
= 7 5176
imp 12538 89
all 12539
imp 12540 89
+ 5984 5
= 12542 362
imp 12543 89
all 12544
imp 12545 89
imp 12546 89
imp 12541 12547
imp 12548 89
imp 12549 2043
imp 12537 12550
+ 5996 17
= 12552 449
imp 12553 89
all 12554
imp 12555 89
imp 12556 89
imp 5207 12557
imp 12558 89
= 7 5203
imp 12560 89
all 12561
imp 12562 89
+ 5996 5
= 12564 449
imp 12565 89
all 12566
imp 12567 89
imp 12568 89
imp 12563 12569
imp 12570 89
imp 12571 104
imp 12559 12572
all 12573
= 252 501
imp 12575 89
all 12576
imp 12577 89
imp 12578 89
imp 250 12579
imp 12580 89
= 264 501
imp 12582 89
all 12583
imp 12584 89
imp 12585 89
imp 263 12586
imp 12587 89
imp 12588 104
imp 12581 12589
all 12590
all 12591
spec 276 127 1196
spec 12592 278 12593
spec 12574 5 12594
spec 12551 1 12595
+ 5181 5
= 362 12597
imp 12598 89
all 12599
imp 12600 89
imp 12601 89
imp 12541 12602
imp 12603 89
imp 12604 12549
+ 6018 5
= 12606 449
imp 12607 89
all 12608
imp 12609 89
imp 12610 89
imp 843 12611
imp 12612 89
imp 852 12613
all 12614
= 501 285
imp 12616 89
all 12617
imp 12618 89
imp 12619 89
imp 283 12620
imp 12621 89
= 294 501
imp 12623 89
all 12624
imp 12625 89
imp 12626 89
imp 283 12627
imp 12628 89
imp 12622 12629
all 12630
all 12631
spec 305 127 1196
spec 12632 112 12633
spec 12615 17 12634
spec 12605 5 12635
mp 321 12636 1196
mp 12529 12596 12637
spec 12605 1 12635
mp 333 12639 1196
mp 12097 12638 12640
intro 12641
intro 12642
gen 12643
gen 12644
gen 12645
gen 12646
gen 12647
mp 340 12521 12648
intro 12649
mp 291 1196 12147
intro 12651
dne 12652
mp 283 1196 12653
spec 12524 1 1196
= 12160 1
subst 12656 285 127 5761 12167
mp 295 12655 12657
intro 12658
mp 12526 1196 12659
intro 12660
gen 12661
mp 288 5752 12662
intro 12663
dne 12664
mp 298 12654 12665
intro 12666
intro 12667
gen 12668
gen 12669
gen 12670
gen 12671
mp 306 12650 12672
intro 12673
imp 236 89
all 12675
= 232 12305
= 2375 2426
= 127 112
imp 12678 12679
= 6586 13
= 225 5
imp 12681 12682
all 12683
spec 46 112 1196
spec 12684 17 12685
spec 12680 231 12686
+ 9601 127
= 12688 1
= 362 1
+ 9144 112
+ 9601 112
= 12691 12692
imp 664 2043
imp 121 12694
spec 214 5 1196
spec 12695 1 12696
= 386 226
imp 12698 89
all 12699
imp 12700 89
= 224 444
imp 12702 89
all 12703
imp 12704 89
+ 521 112
= 12706 362
+ 9144 127
= 12708 362
imp 12709 204
imp 12707 12710
imp 12705 12711
= 1128 1546
imp 12713 89
all 12714
imp 12715 89
+ 1304 127
= 12717 449
* 444 1
+ 12719 225
= 12720 449
imp 12721 204
imp 12718 12722
imp 12716 12723
all 12724
= 1256 1599
imp 12726 89
all 12727
imp 12728 89
+ 4868 225
= 12730 501
* 1546 1
+ 12732 17
= 12733 501
imp 12734 204
imp 12731 12735
imp 12729 12736
all 12737
all 12738
= 224 3418
imp 12740 89
all 12741
imp 12742 89
+ 11397 112
= 12744 971
* 1599 1
+ 12746 17
= 12747 971
imp 12748 204
imp 12745 12749
imp 12743 12750
all 12751
all 12752
all 12753
= 232 1358
= 235 1358
imp 12756 204
imp 12755 12757
imp 230 12758
all 12759
all 12760
all 12761
all 12762
spec 244 225 1196
spec 12763 127 12764
spec 12754 17 12765
spec 12739 112 12766
spec 12725 1 12767
spec 12712 5 12768
mp 12701 12769 1196
mp 236 12770 1196
mp 233 12771 1196
mp 108 12697 12772
= 1128 444
imp 12774 89
all 12775
imp 12776 89
= 12688 362
= 12691 362
imp 12779 664
imp 12778 12780
imp 12777 12781
= 1256 1546
imp 12783 89
all 12784
imp 12785 89
+ 1304 225
= 12787 449
+ 12719 127
= 12789 449
imp 12790 204
imp 12788 12791
imp 12786 12792
all 12793
= 1547 1599
imp 12795 89
all 12796
imp 12797 89
+ 4868 362
= 12799 501
imp 12800 12735
imp 12798 12801
all 12802
all 12803
spec 12754 112 12765
spec 12804 17 12805
spec 12794 5 12806
spec 12782 1 12807
mp 230 12808 1196
mp 233 12809 1196
mp 236 12810 1196
mp 204 12773 12811
subst 1118 5 1 12812 2902
subst 2945 1 5 12813 2232
refl 12305
law 12815
subst 12693 5 1 12814 12816
= 1 12706
refl 235
law 12819
subst 12818 235 225 1196 12820
subst 12690 235 12305 12817 12821
subst 12689 225 12305 12822 1196
mp 12677 12687 12823
mp 11487 1196 12824
intro 12825
gen 12826
mp 12676 1196 12827
intro 12828
dne 12829
mp 37 1196 12830
intro 12831
gen 12832
mp 255 1196 12833
intro 12834
dne 12835
intro 12836
mp 268 1196 1196
intro 12838
intro 12839
mp 270 1196 12840
intro 12841
dne 12842
mp 268 12837 12843
intro 12844
mp 270 1196 12382
intro 12846
dne 12847
mp 263 12845 12848
intro 12849
mp 271 12850 1196
intro 12851
mp 256 1196 1196
intro 12853
intro 12854
mp 258 1196 12855
intro 12856
dne 12857
mp 256 12852 12858
intro 12859
mp 250 1196 1196
intro 12861
intro 12862
mp 258 1196 12863
intro 12864
dne 12865
mp 250 12860 12866
intro 12867
mp 259 12868 1196
intro 12869
intro 12870
gen 12871
gen 12872
gen 12873
gen 12874
mp 277 12674 12875
intro 12876
s 12688
+ 12878 1
= 12879 12688
imp 12880 89
all 12881
imp 12882 89
spec 181 232 1196
+ 12706 1
= 12885 12688
imp 12886 89
all 12887
imp 12888 89
= 12879 12706
imp 12890 89
all 12891
imp 12892 89
+ 11975 225
s 12894
+ 12895 1
* 444 17
+ 12897 127
= 12896 12898
imp 12899 89
all 12900
imp 12901 89
+ 12898 1
= 12903 5
imp 12904 89
all 12905
imp 12906 89
= 12896 5
imp 12908 89
all 12909
imp 12910 89
imp 12907 12911
imp 12902 12912
* 1546 127
+ 12914 362
s 12915
+ 12916 1
= 12917 17
imp 12918 89
all 12919
imp 12920 89
= 12917 5
imp 12922 89
all 12923
imp 12924 89
imp 108 12925
imp 12921 12926
all 12927
s 232
spec 125 12929 1196
spec 12928 235 12930
spec 12913 232 12931
+ 9601 226
+ 12933 1
= 12934 12706
imp 12935 89
all 12936
imp 12937 89
= 12879 12933
imp 12939 89
all 12940
imp 12941 89
+ 11975 444
= 12896 12943
imp 12944 89
all 12945
imp 12946 89
+ 12943 1
= 12948 5
imp 12949 89
all 12950
imp 12951 89
imp 12952 12911
imp 12947 12953
spec 12928 12341 12930
spec 12954 235 12955
+ 9601 223
+ 12957 1
= 12958 12933
imp 12959 89
all 12960
imp 12961 89
= 12879 12957
imp 12963 89
all 12964
imp 12965 89
+ 11975 226
= 12896 12967
imp 12968 89
all 12969
imp 12970 89
+ 12967 1
= 12972 5
imp 12973 89
all 12974
imp 12975 89
imp 12976 12911
imp 12971 12977
+ 231 246
spec 12928 12979 12930
spec 12978 12341 12980
= 12929 12979
= 12878 1
imp 12983 12911
spec 110 12929 1196
spec 12984 12979 12985
= 1 12957
addS 231 112
law 12988
refl 12979
law 12990
subst 12987 12979 12929 12989 12991
mp 12982 12986 12992
mp 12966 12981 12993
+ 9601 1
= 12995 9601
imp 12996 89
all 12997
imp 12998 89
+ 11975 1
= 13000 11975
imp 13001 89
all 13002
imp 13003 89
= 1128 5
imp 13005 89
all 13006
imp 13007 89
+ 11975 5
= 12972 13009
imp 13010 89
all 13011
imp 13012 89
imp 13008 13013
imp 13004 13014
+ 12914 1
= 13016 12914
imp 13017 89
all 13018
imp 13019 89
+ 12914 17
+ 13021 1
+ 12914 5
= 13022 13023
imp 13024 89
all 13025
imp 13026 89
imp 108 13027
imp 13020 13028
all 13029
+ 4147 1
= 13031 112
imp 13032 89
all 13033
imp 13034 89
+ 4147 17
+ 13036 1
= 13037 135
imp 13038 89
all 13039
imp 13040 89
imp 108 13041
imp 13035 13042
all 13043
all 13044
spec 144 231 1196
spec 13045 231 13046
spec 13030 246 13047
spec 13015 223 13048
spec 92 231 1196
mp 12999 13049 13050
mp 230 13051 1196
mp 12962 12994 13052
mp 12942 12956 13053
+ 521 1
= 13055 12706
imp 13056 89
all 13057
imp 13058 89
= 12934 521
imp 13060 89
all 13061
imp 13062 89
= 12948 12897
imp 13064 89
all 13065
imp 13066 89
+ 12897 1
= 13068 5
imp 13069 89
all 13070
imp 13071 89
imp 13072 12952
imp 13067 13073
+ 12914 1546
+ 13075 1
= 13076 17
imp 13077 89
all 13078
imp 13079 89
= 13076 5
imp 13081 89
all 13082
imp 13083 89
imp 108 13084
imp 13080 13085
all 13086
spec 125 12341 1196
spec 13087 234 13088
spec 13074 235 13089
* 226 168
+ 13091 1
= 13092 521
imp 13093 89
all 13094
imp 13095 89
= 12934 13091
imp 13097 89
all 13098
imp 13099 89
* 444 246
= 12948 13101
imp 13102 89
all 13103
imp 13104 89
+ 13101 1
= 13106 5
imp 13107 89
all 13108
imp 13109 89
imp 13110 12952
imp 13105 13111
spec 13087 12337 13088
spec 13112 234 13113
= 12341 12337
= 12933 1
imp 13116 12952
spec 110 12341 1196
spec 13117 12337 13118
= 1 13091
mulS 223 5
law 13121
refl 12337
law 13123
subst 13120 12337 12341 13122 13124
mp 13115 13119 13125
mp 13100 13114 13126
= 13106 1304
imp 13128 89
all 13129
imp 13130 89
imp 3719 13131
imp 11974 13132
= 1547 1546
imp 13134 89
all 13135
imp 13136 89
* 1546 17
+ 13138 1
= 13139 4868
imp 13140 89
all 13141
imp 13142 89
imp 108 13143
imp 13137 13144
all 13145
= 1600 112
imp 13147 89
all 13148
imp 13149 89
* 1599 17
+ 13151 1
= 13152 148
imp 13153 89
all 13154
imp 13155 89
imp 108 13156
imp 13150 13157
all 13158
all 13159
spec 157 223 1196
spec 13160 223 13161
spec 13146 6 13162
spec 13133 1 13163
mp 11970 13164 12008
mp 186 13165 1196
mp 13096 13127 13166
mp 13063 13090 13167
= 235 235
spec 13057 17 1196
mp 13169 13170 12820
intro 13171
mp 13059 13168 13172
mp 12938 13054 13173
mp 12893 12932 13174
= 235 232
= 12706 1
imp 13177 12907
spec 110 235 1196
spec 13178 232 13179
= 1 12688
refl 232
law 13182
subst 13181 232 225 1196 13183
subst 13177 225 232 13184 1196
mp 13176 13180 13185
mp 12889 13175 13186
mp 12883 12884 13187
intro 13188
imp 204 89
spec 221 1 1196
spec 220 5 13191
mp 13190 13192 1196
mp 186 13189 13193
intro 13194
dne 13195
intro 13196
intro 13197
intro 13198
gen 13199
gen 13200
gen 13201
gen 13202
gen 13203
gen 13204
mp 245 12877 13205
intro 13206
imp 2945 89
spec 209 5 8255
imp 672 664
spec 206 5 1196
spec 13210 1 13211
mp 200 13212 1196
mp 204 13209 13213
spec 2044 1 2045
subst 2945 1 5 1196 2232
mp 104 13215 13216
mp 108 1196 13217
intro 13218
mp 13208 13214 13219
intro 13220
gen 13221
gen 13222
mp 222 13207 13223
intro 13224
spec 5120 1 5121
spec 8025 5 13226
spec 3968 1 3969
mp 108 13228 1196
mp 187 13229 1196
mp 186 13227 13230
mp 204 13231 1196
mp 5102 5103 13232
intro 13233
dne 13234
intro 13235
intro 13236
gen 13237
gen 13238
mp 215 13225 13239
intro 13240
mp 192 10511 1196
= 224 112
imp 13243 89
all 13244
imp 13245 89
spec 13244 1 1196
+ 223 5
= 13248 1
= 1 133
refl 135
law 13251
subst 13250 135 17 1196 13252
subst 1107 17 135 13253 1979
= 13248 128
+ 51 2426
+ 112 193
+ 127 6
= 1 13258
= 13258 1
+ 112 415
+ 127 3119
= 13262 1
+ 51 113
+ 51 4676
= 13265 415
spec 2391 1 2392
refl 13264
law 13268
subst 13266 113 2426 13267 13269
+ 127 415
+ 51 128
= 13271 13272
spec 6820 51 6821
spec 13273 1 13274
subst 13263 13264 13256 13270 13275
= 13258 128
refl 13257
law 13278
subst 13277 193 415 9016 13279
subst 13260 13261 13256 13276 13280
subst 13259 13257 13256 13281 13279
+ 2387 1
+ 6555 5
= 13284 1
+ 6555 1
= 13286 13272
spec 8424 112 8425
spec 13287 1 13288
subst 13285 13264 13256 13270 13289
= 13248 13
refl 386
law 13292
subst 13291 246 2387 7422 13293
subst 13249 13283 13256 13290 13294
subst 13249 13256 13257 13282 13295
subst 13255 193 5 9750 13296
subst 13249 135 17 13254 13297
mp 8020 13247 13298
intro 13299
mp 13246 1196 13300
intro 13301
gen 13302
mp 196 13242 13303
intro 13304
dne 13305
mp 8023 1196 13306
intro 13307
= 112 113
= 1 2435
refl 2433
law 13311
subst 13310 2433 17 2439 13312
subst 13309 0 1 10516 13313
subst 1851 25 5 1196 13314
mp 37 1196 13315
intro 13316
dne 13317
mp 8023 1196 13318
intro 13319
mp 192 13308 13320
intro 13321
dne 13322
mp 8023 1196 13323
intro 13324
gen 13325
mp 107 1196 13326
intro 13327
dne 13328
intro 13329
intro 13330
gen 13331
gen 13332
mp 211 13241 13333
intro 13334
imp 186 89
= 8 168
imp 13337 89
all 13338
imp 13339 89
imp 13336 13340
all 13341
imp 206 13342
all 13343
imp 97 89
imp 13345 10544
all 13346
ind 206
mp 97 1196 2226
intro 13349
dne 13350
intro 13351
gen 13352
mp 13347 13348 13353
= 25 246
imp 13355 89
all 13356
imp 13357 89
spec 175 1 1196
spec 174 17 13359
imp 10602 709
spec 13361 1 1196
= 224 6
imp 13363 89
all 13364
imp 13365 89
imp 885 13366
spec 175 17 1196
spec 13367 1 13368
mp 121 13369 1196
subst 5117 193 5 9750 13370
mp 8023 1196 13371
intro 13372
mp 672 13362 13373
mp 664 13360 13374
subst 10598 193 5 9750 13375
mp 13358 1196 13376
intro 13377
gen 13378
mp 196 13242 13379
intro 13380
dne 13381
mp 13340 1196 13382
intro 13383
spec 97 6 1196
subst 10527 0 1 10516 13385
mp 13340 1196 13386
intro 13387
mp 192 13384 13388
intro 13389
dne 13390
intro 13391
gen 13392
intro 13393
gen 13394
mp 13344 13354 13395
mp 207 13335 13396
intro 13397
= 193 0
imp 13399 89
= 6 193
imp 13401 89
all 13402
imp 13403 89
imp 13400 13404
imp 198 13405
all 13406
= 0 0
imp 13408 89
= 0 193
imp 13410 89
all 13411
imp 13412 89
imp 13409 13413
ind 198
mp 13408 1196 2693
intro 13416
dne 13417
intro 13418
mp 13414 13415 13419
= 193 193
spec 13402 1 1196
refl 193
law 13423
mp 13421 13422 13424
intro 13425
intro 13426
intro 13427
gen 13428
mp 13407 13420 13429
mp 199 13398 13430
intro 13431
mp 186 13227 1196
spec 109 5 2229
subst 1118 5 1 1196 2902
mp 2945 13434 13435
mp 204 13433 13436
mp 5102 5103 13437
intro 13438
intro 13439
gen 13440
gen 13441
mp 190 13432 13442
intro 13443
nz 1
law 13445
+ 5 193
= 13447 3130
+ 1 6
= 13449 9002
= 6 0
imp 13450 13451
+ 1 168
= 13453 13
= 168 5
imp 13454 13455
all 13456
spec 46 193 1196
spec 13457 0 13458
spec 13452 5 13459
+ 17 6
= 13461 1
= 1 2433
refl 3130
law 13464
subst 13463 3130 5 3134 13465
subst 8972 5 3130 13466 1196
+ 17 3119
= 13468 1
+ 17 415
= 13470 8981
spec 6664 51 6665
spec 13471 1 13472
subst 13469 7881 8969 8979 13473
= 13461 25
refl 13447
law 13476
subst 13475 193 415 9016 13477
subst 13462 7880 8969 13474 13478
subst 13462 8969 7 8991 13479
subst 13462 7 3130 13467 13480
mp 13448 13460 13481
mp 13399 13446 13482
mp 89 1196 13483
intro 13484
gen 13485
mp 179 1196 13486
intro 13487
dne 13488
intro 13489
gen 13490
mp 182 13444 13491
intro 13492
spec 10877 1 1196
+ 246 5
= 13495 193
= 1 135
refl 25
law 13498
subst 13497 25 5 1196 13499
subst 1118 5 25 13500 2902
= 13495 1
+ 51 42
s 25
s 135
= 1 13505
= 13505 1
+ 42 51
+ 5 112
+ 13509 51
= 13510 1
+ 1 2385
spec 7882 17 7884
+ 1 2425
+ 5 2430
= 13515 8
refl 13514
law 13517
subst 13516 2425 2385 2429 13518
+ 13509 1
= 13520 6662
spec 22 17 6363
spec 13521 51 13522
subst 13511 13514 13512 13519 13523
subst 13511 13512 13503 13513 13524
s 42
= 1 13510
+ 42 0
s 13528
+ 13509 0
s 13530
= 13531 193
add0 42
law 13533
refl 13529
law 13535
subst 13532 13528 42 13534 13536
addS 42 0
law 13538
subst 13511 13529 13526 13537 13539
refl 13508
law 13541
subst 13527 13508 13526 13540 13542
= 13505 193
spec 2427 1 2428
refl 13504
law 13546
subst 13544 25 42 13545 13547
subst 13507 13526 13508 13543 13548
subst 13507 13508 13503 13525 13549
subst 13506 13504 13503 13550 13547
+ 2387 5
= 13552 1
+ 51 135
= 13554 415
refl 8981
law 13556
subst 13555 25 42 13545 13557
= 13283 13264
spec 8424 17 8425
spec 13559 1 13560
subst 13553 8981 13503 13558 13561
= 13495 13
refl 169
law 13564
subst 13563 168 2385 2449 13565
subst 13502 8980 13503 13562 13566
subst 13502 13503 13504 13551 13567
subst 13496 25 5 13501 13568
mp 170 13494 13569
intro 13570
mp 10879 1196 13571
intro 13572
gen 13573
mp 107 1196 13574
intro 13575
dne 13576
intro 13577
gen 13578
gen 13579
mp 176 13493 13580
intro 13581
spec 130 1 1196
+ 113 5
= 13584 18
= 7127 113
= 4676 112
imp 13586 13587
= 4552 8
= 4551 5
imp 13589 13590
all 13591
spec 40 113 1196
spec 13592 17 13593
spec 13588 5 13594
+ 4676 17
= 13596 1
+ 1 13509
+ 133 5
= 1 13599
= 13599 1
+ 17 127
+ 13602 5
= 13603 1
+ 5 2426
spec 32 112 6680
+ 17 4676
= 13607 25
refl 6662
law 13609
subst 13608 113 2426 13267 13610
+ 13602 1
+ 17 128
= 13612 13613
spec 6320 112 6321
spec 13614 1 13615
subst 13604 6662 13605 13611 13616
subst 13604 13605 13598 13606 13617
= 13599 13
spec 2391 5 2392
refl 159
law 13621
subst 13619 135 13509 13620 13622
subst 13601 13520 13598 13618 13623
subst 13600 159 13598 13624 13622
+ 2426 5
+ 5 127
+ 13627 17
= 13628 1
+ 1 135
+ 5 133
= 13631 8
refl 13630
law 13633
subst 13632 135 13509 13620 13634
+ 13627 1
= 13636 6829
spec 22 112 6363
spec 13637 5 13638
subst 13629 13630 13598 13635 13639
= 13596 42
refl 13584
law 13642
subst 13641 113 2426 13267 13643
subst 13597 13626 13598 13640 13644
subst 13597 13598 159 13625 13645
subst 13597 159 18 1196 13646
mp 13585 13595 13647
mp 114 13583 13648
intro 13649
mp 132 1196 13650
intro 13651
gen 13652
mp 162 1196 13653
intro 13654
dne 13655
intro 13656
gen 13657
gen 13658
gen 13659
mp 167 13582 13660
intro 13661
* 225 112
+ 13663 1
= 13664 146
imp 13665 89
all 13666
imp 13667 89
* 362 127
+ 13669 1
= 13670 13663
imp 13671 89
all 13672
imp 13673 89
+ 7038 2377
+ 13663 13675
= 13676 146
spec 13672 13675 1196
+ 3436 64
+ 13669 13679
= 13680 548
= 1 6206
refl 801
law 13683
subst 13682 801 127 1196 13684
subst 1212 127 801 13685 5760
* 6206 5
+ 3436 13687
+ 13669 13688
* 6206 1
= 13689 13690
= 1 4676
refl 113
law 13693
subst 13692 113 17 1196 13694
subst 1107 17 113 13695 1979
= 13689 1
+ 7038 1021
+ 2301 13698
+ 64 13699
* 801 113
* 6206 4676
= 1 13702
= 13702 1
+ 5 225
* 13705 2426
+ 17 362
* 13707 13627
= 13708 1
+ 64 7038
+ 2301 1021
+ 13710 13711
+ 7061 3436
+ 363 3312
+ 13713 13714
= 13715 1
+ 7038 13711
+ 64 13717
+ 3436 13714
+ 7061 13719
= 13720 7078
+ 3436 6290
+ 363 8409
= 13722 13723
spec 9420 2301 9421
spec 13724 1021 13725
refl 13718
law 13727
subst 13721 13717 13699 13726 13728
+ 13713 1
+ 7061 8409
= 13730 13731
spec 7194 7038 7195
spec 13732 13711 13733
subst 13716 13718 13700 13729 13734
* 5 2426
* 225 2426
+ 13736 13737
* 17 13627
* 362 13627
+ 13739 13740
= 13741 1
+ 13710 13737
+ 13713 13740
= 13744 13730
= 13740 1
+ 2414 13663
+ 2649 13669
= 13748 1
+ 2301 13663
+ 363 13669
= 13751 6290
spec 6894 112 6895
refl 13750
law 13754
subst 13752 13663 1021 13753 13755
+ 1 13669
= 13748 13757
refl 13747
law 13759
subst 13758 2414 2301 6896 13760
subst 13749 13750 13711 13756 13761
* 362 8
+ 2649 6893
= 13763 13764
* 449 8
* 449 5
+ 13767 9564
= 13766 13768
all 13769
spec 74 225 1196
spec 13770 1 13771
spec 13765 112 13772
subst 13746 13747 13711 13762 13773
refl 13743
law 13775
subst 13745 13737 13711 13774 13776
+ 1 13740
= 13741 13778
= 13739 1
+ 59 7038
+ 69 3436
= 13782 9262
refl 13781
law 13784
subst 13783 59 64 8469 13785
spec 6429 1 6430
spec 72 112 13787
subst 13780 13781 13710 13786 13788
refl 13738
law 13790
subst 13779 13736 13710 13789 13791
subst 13742 13743 13712 13777 13792
* 13707 1
+ 70 6893
= 13794 13795
* 135 1
+ 638 59
= 13797 13798
all 13799
spec 80 5 1196
spec 13800 225 13801
spec 13796 2426 13802
subst 13709 13738 13712 13793 13803
subst 13709 13712 13700 13735 13804
* 13705 113
* 13707 4676
= 13807 13794
refl 13806
law 13809
subst 13808 113 2426 13267 13810
* 1 4676
= 13702 13812
spec 6517 5 6518
refl 13701
law 13815
subst 13813 801 13705 13814 13816
subst 13704 13806 13706 13811 13817
subst 13704 13706 13700 13805 13818
subst 13703 13701 13700 13819 13816
+ 2301 7038
+ 64 13821
+ 1021 13822
+ 363 3436
+ 7061 13824
+ 3312 13825
= 13826 1
+ 1021 13821
+ 64 13828
+ 3312 13824
+ 7061 13830
= 13831 7078
= 13830 1
+ 1021 7038
+ 2301 13834
+ 3312 3436
+ 363 13836
= 13837 6290
+ 3312 1
+ 1 3312
= 13839 13840
spec 15 1021 1196
spec 13841 7038 13842
refl 13835
law 13844
subst 13838 13834 13698 13843 13845
+ 3312 6290
+ 363 13839
= 13847 13848
+ 3346 8
+ 3346 1
+ 5 13851
= 13850 13852
all 13853
spec 34 1021 1196
spec 13854 2301 13855
spec 13849 7038 13856
subst 13833 13835 13699 13846 13857
refl 13829
law 13859
subst 13832 13828 13699 13858 13860
+ 3312 7078
+ 7061 13839
= 13862 13863
spec 13854 64 13855
spec 13864 13821 13865
subst 13827 13829 13700 13861 13866
* 801 1
+ 7038 13868
+ 1021 13869
+ 3312 13688
= 13871 13839
= 13688 1
+ 64 2301
+ 7038 13874
+ 7061 363
+ 3436 13876
= 13877 1
+ 7038 2301
+ 64 13879
+ 3436 363
+ 7061 13881
= 13882 7078
spec 9263 2301 9264
refl 13880
law 13885
subst 13883 13879 13821 13884 13886
+ 3436 7078
= 13888 13731
spec 9420 64 9421
spec 13889 2301 13890
subst 13878 13880 13822 13887 13891
= 13688 8409
= 13687 1
* 13705 1
* 13707 5
= 13896 1
+ 59 2414
+ 69 2649
= 13899 1
+ 64 2414
+ 7061 2649
= 13902 7078
refl 13901
law 13904
subst 13903 2414 2301 6896 13905
= 13899 6900
refl 13898
law 13908
subst 13907 59 64 8469 13909
subst 13900 13901 13874 13906 13910
spec 13796 1 13802
subst 13897 13898 13874 13911 13912
= 13687 64
refl 13868
law 13915
subst 13914 801 13705 13814 13916
subst 13894 13895 13874 13913 13917
refl 13869
law 13919
subst 13893 13868 13874 13918 13920
subst 13873 13875 13822 13892 13921
refl 13870
law 13923
subst 13872 13869 13822 13922 13924
+ 1 13688
= 13689 13926
+ 13663 13869
refl 13928
law 13929
subst 13927 13663 1021 13753 13930
subst 13697 13870 13823 13925 13931
subst 13697 13823 13700 13867 13932
subst 13697 13700 13701 13820 13933
subst 13691 113 17 13696 13934
subst 13681 801 127 13686 13935
mp 13677 13678 13936
intro 13937
mp 13674 1196 13938
intro 13939
gen 13940
mp 116 1196 13941
intro 13942
dne 13943
mp 13668 1196 13944
intro 13945
gen 13946
mp 131 1196 13947
intro 13948
dne 13949
intro 13950
intro 13951
gen 13952
gen 13953
gen 13954
gen 13955
mp 158 13662 13956
intro 13957
+ 225 112
+ 13959 1
= 13960 133
imp 13961 89
all 13962
imp 13963 89
+ 362 127
+ 13965 1
= 13966 13959
imp 13967 89
all 13968
imp 13969 89
+ 13959 8
= 13971 133
spec 13968 8 1196
+ 13965 18
= 13974 2426
+ 6206 1
= 13974 13976
= 13974 1
+ 112 225
+ 5 13979
+ 1 13980
+ 801 113
+ 6206 4676
= 1 13983
= 13983 1
+ 13705 2426
+ 13707 13627
= 13987 1
+ 1 13979
+ 5 13989
spec 32 13979 6680
+ 225 2426
+ 5 13992
+ 362 13627
+ 17 13994
= 13995 25
= 13994 1
+ 1 13959
+ 5 13965
= 13999 8
spec 6517 112 6518
refl 13998
law 14002
subst 14000 13959 13979 14001 14003
+ 362 8
+ 5 1917
= 14005 14006
+ 449 8
+ 5 2657
= 14008 14009
all 14010
spec 34 225 1196
spec 14011 1 14012
spec 14007 112 14013
subst 13997 13998 13989 14004 14014
refl 13993
law 14016
subst 13996 13992 13989 14015 14017
+ 13707 1
+ 17 1917
= 14019 14020
spec 6320 225 6321
spec 14021 2426 14022
subst 13988 13993 13990 14018 14023
subst 13988 13990 13981 13991 14024
+ 13705 113
+ 13707 4676
= 14027 14019
refl 14026
law 14029
subst 14028 113 2426 13267 14030
+ 1 4676
= 13983 14032
refl 13982
law 14034
subst 14033 801 13705 13814 14035
subst 13985 14026 13986 14031 14036
subst 13985 13986 13981 14025 14037
subst 13984 13982 13981 14038 14035
+ 13979 13
+ 127 362
+ 14041 6372
= 14042 1
+ 1 13705
+ 112 14044
+ 5 13707
+ 127 14046
= 14047 1
+ 112 13705
+ 1 14049
+ 127 13707
+ 5 14051
= 14052 8
+ 127 25
= 14054 13613
spec 6820 5 6821
spec 14055 225 14056
refl 14050
law 14058
subst 14053 14049 13980 14057 14059
spec 6830 13705 6831
subst 14048 14050 13981 14060 14061
+ 225 13
+ 112 14063
+ 362 6372
+ 127 14065
= 14066 128
= 14065 1
+ 1 801
+ 5 6206
= 14070 8
refl 14069
law 14072
subst 14071 801 13705 13814 14073
spec 14007 5 14013
subst 14068 14069 14044 14074 14075
refl 14064
law 14077
subst 14067 14063 14044 14076 14078
+ 14041 1
+ 127 1917
= 14080 14081
+ 801 1
= 14083 6817
all 14084
spec 23 112 1196
spec 14085 225 14086
spec 14082 13 14087
subst 14043 14064 14045 14079 14088
subst 14043 14045 13981 14062 14089
+ 13979 8
+ 14041 18
= 14092 14080
refl 14091
law 14094
subst 14093 8 13 6622 14095
+ 1 18
= 13974 14097
refl 13971
law 14099
subst 14098 13959 13979 14001 14100
subst 13978 14091 14040 14096 14101
subst 13978 14040 13981 14090 14102
subst 13978 13981 13982 14039 14103
subst 13977 113 17 13696 14104
subst 13975 801 127 13686 14105
mp 13972 13973 14106
intro 14107
mp 13970 1196 14108
intro 14109
gen 14110
mp 116 1196 14111
intro 14112
dne 14113
mp 13964 1196 14114
intro 14115
gen 14116
mp 131 1196 14117
intro 14118
dne 14119
intro 14120
intro 14121
gen 14122
gen 14123
gen 14124
gen 14125
mp 145 13958 14126
intro 14127
= 6828 17
spec 10791 8 1196
+ 225 18
= 14131 1
= 14131 13
= 1 4551
subst 14134 4676 112 1196 4683
refl 112
law 14136
subst 1197 112 4676 14135 14137
+ 1 13627
+ 4551 5
= 1 14140
= 14140 1
+ 4859 5
= 14143 1
+ 5 2375
spec 32 127 6680
+ 17 801
= 14147 25
spec 6587 1 6588
refl 6829
law 14150
subst 14148 128 2375 14149 14151
+ 4859 1
+ 17 1810
= 14153 14154
spec 6320 127 6321
spec 14155 1 14156
subst 14144 6829 14145 14152 14157
subst 14144 14145 14139 14146 14158
= 14140 13
spec 6587 5 6588
refl 7127
law 14162
subst 14160 4676 13627 14161 14163
subst 14142 13636 14139 14159 14164
subst 14141 7127 14139 14165 14163
+ 127 13
+ 225 6372
= 14168 1
+ 5 4551
= 14170 8
refl 14032
law 14172
subst 14171 4676 13627 14161 14173
all 14007
spec 34 127 1196
spec 14175 1 14176
spec 6819 5 14177
subst 14169 14032 14139 14174 14178
= 14131 1810
refl 6828
law 14181
subst 14180 8 13 6622 14182
subst 14132 14167 14139 14179 14183
subst 14132 14139 7127 14166 14184
subst 14133 4676 112 14138 14185
subst 14132 113 17 13696 14186
mp 14129 14130 14187
intro 14188
mp 10793 1196 14189
intro 14190
gen 14191
mp 116 1196 14192
intro 14193
dne 14194
mp 2011 1196 14195
intro 14196
gen 14197
mp 116 1196 14198
intro 14199
dne 14200
intro 14201
intro 14202
gen 14203
gen 14204
gen 14205
mp 126 14128 14206
intro 14207
= 3130 1
spec 106 0 1196
= 2433 1
subst 14211 5 1 1196 3134
mp 14209 14210 14212
intro 14213
intro 14214
gen 14215
gen 14216
mp 111 14208 14217
intro 14218
= 8997 193
spec 100 51 1196
= 1 6
subst 14222 193 415 9016 13424
subst 9001 415 193 14223 8999
mp 14220 14221 14224
intro 14225
gen 14226
mp 103 14219 14227
intro 14228
spec 95 1 1196
spec 3 1 1196
mp 3 14230 14231
intro 14232
gen 14233
mp 98 14229 14234
intro 14235
= 9002 1
spec 90 0 1196
mp 14237 14238 9006
intro 14239
gen 14240
mp 93 14236 14241
intro 14242
* 69 193
* 5 193
* 17 14245
= 14244 14246
imp 84 14247
all 14248
* 59 0
* 1 0
* 5 14251
= 14250 14252
ind 84
* 69 0
= 14255 1
= 2165 70
= 1 2203
mul0 1
law 14259
refl 14251
law 14261
subst 14258 14251 0 14260 14262
refl 2203
law 14264
subst 14257 0 14251 14263 14265
= 1 2165
subst 14267 2203 0 2213 14265
subst 2684 2203 14252 14266 14268
mul0 59
law 14270
subst 14256 0 14252 14269 14271
mp 14253 14254 14272
* 694 6
= 14274 1
+ 82 69
* 694 5
+ 14277 694
= 14278 1
+ 83 69
+ 9672 694
= 14281 1
+ 59 5
* 17 14283
+ 69 17
* 112 14285
= 14286 638
* 17 6
= 1 14288
mulS 5 1
law 14290
refl 14245
law 14292
subst 14289 14245 14283 14291 14293
refl 14284
law 14295
subst 14287 14283 14245 14294 14296
= 1 14286
+ 69 1
* 112 14299
+ 9672 638
= 14300 14301
spec 7258 59 7259
spec 14302 5 14303
subst 14298 14284 14280 14304 14296
subst 14282 14284 14246 14297 14305
= 14278 8774
refl 14276
law 14308
subst 14307 82 83 1196 14309
subst 14279 14280 14246 14306 14310
mulS 69 1
law 14312
subst 14275 14276 14246 14311 14313
intro 14314
gen 14315
mp 14249 14273 14316
gen 14317
gen 14318
mp 87 14243 14319
intro 14320
+ 112 17
* 14322 5
= 14323 1
* 1 18
* 5 14322
= 14326 1
+ 3235 64
+ 7038 7061
= 14329 1
+ 70 64
+ 148 7061
+ 148 1
= 14332 14333
spec 66 1 1196
spec 65 5 14335
refl 14331
law 14337
subst 14334 64 59 14336 14338
+ 1 7061
= 14329 14340
spec 65 17 14335
refl 14328
law 14343
subst 14341 3235 70 14342 14344
subst 14330 14331 77 14339 14345
* 5 113
+ 7038 59
= 14347 14348
spec 73 17 2784
spec 14349 5 14350
subst 14327 14328 77 14346 14351
* 14322 1
* 1 14322
= 14353 14354
spec 66 18 1196
spec 14355 1 14356
subst 14324 14325 77 14352 14357
gen 14358
gen 14359
gen 14360
mp 81 14321 14361
intro 14362
* 17 13447
* 17 193
+ 69 14365
= 14364 14366
imp 72 14367
all 14368
* 5 9002
+ 59 2203
= 14370 14371
ind 72
* 17 3130
= 14374 1
= 69 1
+ 59 0
+ 69 0
= 14378 14299
refl 14377
law 14380
subst 14379 0 2203 14268 14381
= 1 14378
add0 59
law 14384
subst 14383 14377 59 14385 14381
subst 14376 14377 14371 14382 14386
= 14374 70
refl 14370
law 14389
subst 14388 9002 1 9006 14390
subst 14375 59 14371 14387 14391
mp 14372 14373 14392
* 112 13461
= 14394 1
* 17 9
s 18
* 112 14397
= 14398 1
+ 68 17
* 112 18
+ 14401 112
= 14402 1
+ 71 17
+ 694 148
+ 14405 112
= 14406 1
+ 70 17
+ 69 14408
+ 148 112
+ 694 14410
= 14411 1093
* 112 6
= 1 14413
mulS 17 1
law 14415
refl 14365
law 14417
subst 14414 14365 14408 14416 14418
refl 14409
law 14420
subst 14412 14408 14365 14419 14421
+ 14405 1
+ 694 14333
= 14423 14424
+ 1798 5
+ 14426 1
+ 1798 8
= 14427 14428
all 14429
spec 23 69 1196
spec 14430 70 14431
spec 14425 17 14432
subst 14407 14409 14366 14422 14433
= 14402 2426
refl 14400
law 14436
subst 14435 68 71 1196 14437
subst 14403 14404 14366 14434 14438
mulS 17 8
law 14440
subst 14399 14400 14366 14439 14441
= 14394 638
addS 5 1
law 14444
refl 14364
law 14446
subst 14443 13447 9 14445 14447
subst 14395 14396 14366 14442 14448
intro 14449
gen 14450
mp 14369 14393 14451
gen 14452
gen 14453
mp 75 14363 14454
intro 14455
= 14245 12084
imp 65 14457
all 14458
= 14251 48
ind 65
= 2203 1
* 0 5
= 1 14463
spec 49 1 1196
refl 48
law 14466
subst 14464 48 0 14465 14467
subst 14462 0 48 14468 14260
mp 14460 14461 14469
= 14288 1
= 14285 1
+ 64 5
* 6 17
= 1 14474
spec 62 1 1196
spec 61 5 14476
refl 12084
law 14478
subst 14475 12084 14473 14477 14479
= 14285 42
refl 14283
law 14482
subst 14481 59 64 1196 14483
subst 14472 14473 12084 14480 14484
subst 14471 14283 12084 14485 14291
intro 14486
gen 14487
mp 14459 14470 14488
gen 14489
mp 67 14456 14490
intro 14491
* 6 193
+ 14245 193
= 14493 14494
imp 61 14495
all 14496
+ 14251 0
= 12225 14498
ind 61
= 12229 1
+ 2203 0
= 1 14502
add0 14251
law 14504
refl 14498
law 14506
subst 14503 14498 14251 14505 14507
subst 2684 14251 14498 14508 14263
subst 14501 0 14498 14509 12233
mp 14499 14500 14510
* 168 6
= 14512 1
+ 9227 168
= 14514 1
+ 60 6
+ 69 5
+ 14517 168
= 14518 1
+ 60 5
s 14520
+ 14517 17
s 14522
= 14523 1
+ 14283 1
s 14525
+ 14285 5
s 14527
= 14528 1
+ 14283 193
+ 14285 6
= 14531 13449
refl 14530
law 14533
subst 14532 14283 14245 14294 14534
= 1 14531
addS 14283 1
law 14537
subst 14536 14530 14526 14538 14534
subst 14529 14530 14494 14535 14539
= 14523 193
+ 14517 1
+ 14299 5
= 14542 14543
+ 784 1
+ 1093 5
= 14545 14546
all 14547
spec 29 59 1196
spec 14548 1 14549
spec 14544 5 14550
refl 14521
law 14552
subst 14541 14520 14525 14551 14553
subst 14524 14526 14494 14540 14554
addS 60 5
law 14556
subst 14519 14521 14494 14555 14557
= 14514 13453
subst 14559 58 60 1196 12353
subst 14515 14516 14494 14558 14560
mulS 6 1
law 14562
subst 14513 12351 14494 14561 14563
intro 14564
gen 14565
mp 14497 14511 14566
gen 14567
mp 63 14492 14568
intro 14569
* 51 193
= 14571 193
imp 56 14572
all 14573
* 51 0
= 14575 0
ind 56
mul0 51
law 14578
mp 14576 14577 14579
* 51 6
= 14581 1
+ 55 51
+ 343 51
= 14584 1
+ 55 0
s 14586
+ 343 0
s 14588
= 14589 1
s 55
= 344 193
refl 14591
law 14593
subst 14592 55 1 1196 14594
= 14589 193
add0 55
law 14597
refl 14587
law 14599
subst 14596 14586 55 14598 14600
subst 14590 14591 193 14595 14601
addS 55 0
law 14603
subst 14585 14587 193 14602 14604
mulS 51 1
law 14606
subst 14582 14583 193 14605 14607
intro 14608
gen 14609
mp 14574 14580 14610
mp 57 14570 14611
intro 14612
= 2765 1
+ 14251 1
+ 2203 5
= 14616 1
= 14616 13
refl 14615
law 14619
subst 14618 14251 0 14260 14620
subst 14617 2 1 14231 14621
mulS 1 0
law 14623
subst 14614 14615 1 14622 14624
gen 14625
mp 54 14613 14626
intro 14627
* 0 193
= 14629 0
imp 49 14630
all 14631
* 0 0
= 14633 0
ind 49
mul0 0
law 14636
mp 14634 14635 14637
= 3110 1
+ 48 0
+ 14463 0
= 14641 1
add0 48
law 14643
subst 14642 48 0 1196 14644
mulS 0 1
law 14646
subst 14639 14640 0 14645 14647
intro 14648
gen 14649
mp 14632 14638 14650
mp 50 14628 14651
intro 14652
= 113 25
imp 14654 11487
= 128 8
= 127 5
imp 14656 14657
all 14658
spec 40 17 1196
spec 14659 5 14660
spec 14655 1 14661
= 135 1
= 13509 1
spec 14 5 8998
subst 14664 13 8 14665 1196
subst 14663 42 8 14666 13545
mp 36 14662 14667
intro 14668
gen 14669
gen 14670
gen 14671
mp 47 14653 14672
intro 14673
+ 17 193
= 14675 13447
imp 14676 37
imp 38 14677
all 14678
= 3130 9002
imp 14680 104
ind 38
subst 14211 9002 1 9006 1196
subst 2043 3130 1 14683 13466
intro 14684
mp 14681 14682 14685
= 13504 9
inj 25 8
law 14688
+ 112 6
= 14690 1
subst 14691 13447 9 14445 1196
= 1 14690
addS 17 1
law 14694
refl 14675
law 14696
subst 14693 14675 13504 14695 14697
subst 13507 14675 9 14692 14698
mp 14687 14689 14699
mp 36 1196 14700
intro 14701
intro 14702
gen 14703
mp 14679 14686 14704
gen 14705
gen 14706
mp 41 14674 14707
intro 14708
+ 112 18
= 14710 1
+ 14322 5
= 14712 1
+ 6372 1
+ 17 112
+ 14715 1
= 14716 7105
spec 6320 17 6321
spec 14717 1 14718
= 14712 13
spec 2427 5 2428
refl 19
law 14722
subst 14720 18 6372 14721 14723
subst 14713 14714 31 14719 14724
= 1 14712
+ 14322 1
= 14727 7104
spec 7129 5 7130
spec 14728 1 14729
subst 14726 19 20 14730 14723
subst 14711 19 31 14725 14731
gen 14732
gen 14733
gen 14734
mp 35 14709 14735
intro 14736
+ 17 13
+ 135 17
= 1 14739
spec 7129 1 7130
spec 6319 5 14741
refl 26
law 14743
subst 14740 26 14738 14742 14744
= 14710 113
refl 20
law 14747
subst 14746 8 13 6622 14748
subst 14711 14738 26 14745 14749
subst 14713 20 26 14750 14730
gen 14751
gen 14752
gen 14753
mp 30 14737 14754
intro 14755
+ 18 193
+ 17 13447
= 14757 14758
imp 21 14759
all 14760
+ 8 0
+ 5 9002
= 14762 14763
ind 21
+ 18 0
= 14766 1
= 18 25
= 1 3130
refl 9002
law 14770
subst 14769 9002 1 9006 14771
refl 8
law 14773
subst 14768 1 9002 14772 14774
add0 8
law 14776
subst 14767 8 14763 14775 14777
mp 14764 14765 14778
+ 14322 6
= 14780 1
s 19
s 14712
= 14783 1
s 20
s 14710
= 14786 1
+ 17 9
+ 112 14397
= 14789 113
= 1 13461
subst 14791 13447 9 14445 13477
refl 14788
law 14793
subst 14790 9 13447 14792 14794
= 1 14789
addS 17 8
law 14797
subst 14796 14788 14785 14798 14794
subst 14787 14788 14758 14795 14799
= 14783 193
refl 14782
law 14802
subst 14801 19 20 1196 14803
subst 14784 14785 14758 14800 14804
addS 18 1
law 14806
subst 14781 14782 14758 14805 14807
intro 14808
gen 14809
mp 14761 14779 14810
gen 14811
gen 14812
mp 24 14756 14813
intro 14814
= 13447 8964
imp 14 14816
all 14817
= 9002 2
ind 14
+ 0 5
= 1 14821
refl 2
law 14823
subst 14822 2 1 14231 14824
subst 14209 1 2 14825 9006
mp 14819 14820 14826
= 14397 1
s 13
= 1 8967
spec 11 1 1196
spec 10 5 14831
subst 14830 8964 14829 14832 9018
= 14397 193
refl 9
law 14835
subst 14834 8 13 1196 14836
subst 14828 14829 8964 14833 14837
subst 13462 9 8964 14838 14445
intro 14839
gen 14840
mp 14818 14827 14841
gen 14842
mp 16 14815 14843
intro 14844
+ 6 193
s 13447
= 14846 14847
imp 10 14848
all 14849
+ 193 0
= 14851 9003
ind 10
+ 6 0
= 14854 1
subst 13401 1 9002 14772 13424
add0 193
law 14857
subst 14855 193 9003 14856 14858
mp 14852 14853 14859
+ 168 6
= 14861 1
s 7
s 8970
= 14864 1
s 9
s 14397
= 14867 193
refl 14866
law 14869
subst 14868 9 13447 14792 14870
= 14864 193
refl 14863
law 14873
subst 14872 7 9 1196 14874
subst 14865 14866 14847 14871 14875
addS 6 1
law 14877
subst 14862 14863 14847 14876 14878
intro 14879
gen 14880
mp 14850 14860 14881
gen 14882
mp 12 14845 14883
intro 14884
+ 0 193
= 14886 193
imp 3 14887
all 14888
+ 0 0
= 14890 0
ind 3
add0 0
law 14893
mp 14891 14892 14894
+ 0 6
= 14896 1
s 2
s 14821
= 14899 193
refl 14898
law 14901
subst 14900 2 1 1196 14902
addS 0 1
law 14904
subst 14897 14898 193 14903 14905
intro 14906
gen 14907
mp 14889 14895 14908
mp 4 14885 14909"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 1 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 2 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = n0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = n0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)))))))))))))) → (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (n3 = n0)))))))) ∧ ((∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (n3 = n0))))))) → (∃ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0))))))))))))))))) :=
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
