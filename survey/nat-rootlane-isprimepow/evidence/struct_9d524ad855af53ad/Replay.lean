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
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n4
= 2 9
imp 10 5
all 11
imp 12 5
z
s 14
s 15
+ 16 1
v n2
= 17 18
imp 19 5
all 20
imp 21 5
* 0 1
= 23 3
imp 24 5
all 25
imp 26 5
= 1 15
imp 28 5
= 1 18
imp 29 30
imp 27 31
all 32
imp 33 5
imp 22 34
imp 35 5
+ 15 1
= 37 0
imp 38 5
all 39
imp 40 5
* 15 0
s 42
= 17 43
imp 44 5
all 45
imp 46 5
* 1 43
+ 48 15
= 18 49
imp 50 5
all 51
imp 52 5
imp 53 5
imp 47 54
imp 55 5
s 18
+ 57 1
v n5
= 58 59
imp 60 5
all 61
imp 62 5
s 0
+ 64 1
* 57 3
s 66
= 65 67
imp 68 5
all 69
imp 70 5
* 1 67
+ 72 0
= 9 73
imp 74 5
all 75
imp 76 5
imp 77 5
imp 71 78
imp 79 5
v n6
* 0 81
s 82
+ 83 1
s 57
* 85 3
s 86
= 84 87
imp 88 5
all 89
imp 90 5
* 1 87
+ 92 82
= 9 93
imp 94 5
all 95
imp 96 5
imp 97 5
imp 91 98
imp 99 5
imp 80 100
imp 63 101
all 102
all 103
s 81
+ 105 1
s 3
* 107 0
s 108
= 106 109
imp 110 5
all 111
imp 112 5
* 1 109
+ 114 81
= 18 115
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
imp 56 126
imp 127 5
imp 128 5
all 129
imp 130 5
imp 131 5
all 132
imp 133 5
imp 134 5
imp 41 135
imp 136 5
imp 137 5
imp 36 138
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
= 23 18
imp 153 5
all 154
imp 155 5
= 2 18
imp 157 5
all 158
imp 159 5
s 59
+ 161 1
= 162 109
imp 163 5
all 164
imp 165 5
+ 114 59
= 18 167
imp 168 5
all 169
imp 170 5
imp 171 5
imp 166 172
imp 173 5
imp 174 5
imp 104 175
imp 176 5
imp 177 5
imp 56 178
imp 179 5
imp 180 5
all 181
imp 182 5
imp 183 5
all 184
imp 185 5
imp 186 5
imp 41 187
imp 188 5
imp 189 5
imp 36 190
imp 191 5
imp 192 5
imp 8 193
imp 194 5
imp 195 5
all 196
imp 197 5
imp 198 5
imp 160 199
imp 200 5
imp 201 5
all 202
imp 203 5
imp 29 204
imp 156 205
imp 152 206
all 207
all 208"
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
hyp
imp 2224 89
= 8 282
imp 2227 89
all 2228
imp 2229 89
+ 1830 1
= 2231 2133
imp 2232 89
all 2233
imp 2234 89
+ 2138 606
= 17 2236
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
imp 2235 2241
imp 2242 89
imp 2243 89
imp 2130 2244
imp 2245 89
imp 2246 89
imp 262 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
imp 332 2256
imp 2257 89
imp 2258 89
imp 1209 2259
imp 2260 89
imp 2261 89
imp 2230 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
imp 451 2268
imp 2269 89
imp 2270 89
all 2271
imp 2272 89
imp 770 1757
all 2274
all 2275
imp 2276 864
imp 2277 89
imp 2278 89
imp 262 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
= 142 1
imp 2287 2288
all 2289
imp 2290 89
imp 219 2291
imp 2292 89
imp 2293 89
all 2294
imp 875 1877
all 2296
imp 2295 89
imp 2297 2298
imp 2298 2297
imp 2300 89
imp 2299 2301
= 247 142
imp 2303 89
all 2304
imp 2305 89
= 1 142
imp 999 2307
imp 455 2308
all 2309
imp 2310 89
imp 2306 2311
imp 2312 89
all 2057
imp 1915 1506
all 2315
imp 2316 89
imp 367 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 2314 2322
imp 2322 2314
imp 2324 89
imp 2323 2325
imp 2326 89
imp 2313 2327
all 2328
spec 2082 5 2225
spec 2329 1 2330
spec 2080 17 2331
mp 1209 2332 2225
mp 2299 2225 2225
intro 2334
intro 2335
mp 2302 2333 2336
intro 2337
dne 2338
= 1363 5
imp 2340 89
all 2341
imp 2342 89
= 2231 753
imp 2344 89
all 2345
imp 2346 89
+ 758 606
= 17 2348
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
imp 2347 2353
imp 2354 89
imp 2355 89
imp 863 2356
imp 2357 89
imp 2358 89
imp 262 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
s 777
+ 2368 1
= 2369 1762
imp 2370 89
all 2371
imp 2372 89
+ 1767 777
= 17 2374
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
imp 2373 2379
imp 2380 89
imp 2381 89
imp 1760 2382
imp 2383 89
imp 2384 89
imp 262 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
= 282 1
imp 1787 2394
imp 2393 2395
= 752 2017
imp 2397 89
all 2398
imp 2399 89
+ 2022 127
= 17 2401
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
imp 2400 2406
imp 2407 89
imp 2408 89
imp 2015 2409
imp 2410 89
imp 2411 89
imp 262 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 2420 119
imp 2042 2421
all 2422
imp 1741 1901
all 2424
all 2425
imp 2426 1812
imp 2427 89
imp 2428 89
imp 262 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 2426 1776
imp 2438 89
imp 2439 89
imp 262 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 119
imp 2437 2449
all 2450
all 2451
spec 1828 17 2225
spec 2452 5 2453
spec 2423 142 2454
spec 2396 1 2455
mp 2367 2456 2225
mp 875 2457 2225
subst 2343 142 1 2458 2225
intro 2459
gen 2460
mp 2297 2339 2461
= 8 599
imp 2463 89
all 2464
imp 2465 89
= 2369 2133
imp 2467 89
all 2468
imp 2469 89
+ 2138 777
= 17 2471
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
imp 2470 2476
imp 2477 89
imp 2478 89
imp 2130 2479
imp 2480 89
imp 2481 89
imp 262 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
imp 332 2491
imp 2492 89
imp 2493 89
imp 1209 2494
imp 2495 89
imp 2496 89
imp 2466 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
imp 2230 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 2287 89
all 2509
imp 1961 89
all 2511
imp 2512 89
spec 922 17 2225
spec 2513 1 2514
= 8 606
imp 2516 89
all 2517
imp 2518 89
s 810
+ 2520 1
= 2521 2133
imp 2522 89
all 2523
imp 2524 89
+ 2138 810
= 17 2526
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
imp 2525 2531
imp 2532 89
imp 2533 89
imp 2130 2534
imp 2535 89
imp 2536 89
imp 262 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
imp 332 2546
imp 2547 89
imp 2548 89
imp 1209 2549
imp 2550 89
imp 2551 89
imp 2519 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
imp 2466 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 2276 2356
imp 2564 89
imp 2565 89
imp 262 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
= 247 282
imp 2575 89
all 2576
imp 2577 89
= 1 282
imp 999 2579
imp 1611 2580
all 2581
imp 2582 89
imp 2578 2583
imp 2584 89
imp 2056 2176
imp 580 2586
imp 2585 2587
= 247 599
imp 2589 89
all 2590
imp 2591 89
= 59 606
imp 2593 89
all 2594
imp 2595 89
= 1 599
imp 999 2597
imp 2596 2598
all 2599
imp 2600 89
imp 2592 2601
imp 2602 89
imp 1915 2176
imp 328 2604
imp 2603 2605
all 2606
spec 2181 127 2225
spec 2607 5 2608
spec 2588 142 2609
mp 2313 2610 2225
= 0 5
imp 2612 89
= 2 17
imp 2614 89
all 2615
imp 2616 89
= 0 1
imp 2618 89
imp 2619 332
imp 112 2620
spec 225 0 2225
spec 2621 5 2622
spec 112 5 2225
mp 2617 2623 2624
= 142 51
imp 266 1757
all 2627
all 2628
= 2231 249
imp 2630 89
all 2631
imp 2632 89
+ 254 606
= 17 2634
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
imp 2633 2639
imp 2640 89
imp 2641 89
imp 2629 2642
imp 2643 89
imp 2644 89
imp 262 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 266 1947
all 2654
all 2655
imp 2656 980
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
imp 2667 946
spec 993 127 2225
spec 2668 142 2669
imp 598 1947
all 2671
all 2672
imp 2673 2479
imp 2674 89
imp 2675 89
imp 262 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
imp 2056 2394
spec 2685 1 2225
mp 2287 2686 2225
refl 142
law 2688
subst 2579 142 1 2687 2689
subst 2056 1 142 2690 2225
subst 2684 5 0 2225 2691
mp 2653 2670 2692
mp 2626 2225 2693
intro 2694
refl 0
law 2696
subst 206 0 5 2225 2697
mp 1021 2695 2698
intro 2699
mp 2613 2625 2700
mp 328 2611 2701
mp 2574 2702 2691
mp 2563 2225 2703
intro 2704
gen 2705
mp 2510 2515 2706
intro 2707
dne 2708
intro 2709
mp 2290 2225 2225
intro 2711
intro 2712
mp 2292 2225 2713
intro 2714
dne 2715
mp 2290 2710 2716
intro 2717
mp 219 2225 2225
intro 2719
intro 2720
mp 2292 2225 2721
intro 2722
dne 2723
mp 219 2718 2724
intro 2725
mp 2293 2726 2225
mp 2508 2225 2727
intro 2728
gen 2729
mp 2295 2462 2730
intro 2731
dne 2732
intro 2733
mp 2207 2225 2225
intro 2735
intro 2736
mp 2209 2225 2737
intro 2738
dne 2739
mp 2207 2734 2740
intro 2741
mp 332 2225 2225
intro 2743
intro 2744
mp 2209 2225 2745
intro 2746
dne 2747
mp 332 2742 2748
intro 2749
mp 2210 2225 2225
intro 2751
intro 2752
mp 2212 2225 2753
intro 2754
dne 2755
mp 2210 2750 2756
intro 2757
mp 1209 2225 2225
intro 2759
intro 2760
mp 2212 2225 2761
intro 2762
dne 2763
mp 1209 2758 2764
intro 2765
mp 2213 2225 2225
intro 2767
intro 2768
mp 2215 2225 2769
intro 2770
dne 2771
mp 2213 2766 2772
intro 2773
mp 451 2225 2225
intro 2775
intro 2776
mp 2215 2225 2777
intro 2778
dne 2779
mp 451 2774 2780
intro 2781
mp 2216 2782 2225
mp 2273 2225 2783
intro 2784
gen 2785
mp 2218 2225 2786
intro 2787
dne 2788
intro 2789
mp 2219 2225 2225
intro 2791
intro 2792
mp 2221 2225 2793
intro 2794
dne 2795
mp 2219 2790 2796
intro 2797
mp 367 2225 2225
intro 2799
intro 2800
mp 2221 2225 2801
intro 2802
dne 2803
mp 367 2798 2804
intro 2805
mp 2222 2806 2225
mp 2226 2225 2807
intro 2808
gen 2809
mp 2224 2225 2810
intro 2811
dne 2812
intro 2813
intro 2814
intro 2815
gen 2816
gen 2817
intro 2818
imp 598 1757
all 2820
all 2821
= 649 2133
imp 2823 89
all 2824
imp 2825 89
+ 2138 142
= 17 2827
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
imp 2826 2832
imp 2833 89
imp 2834 89
imp 2822 2835
imp 2836 89
imp 2837 89
imp 262 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
imp 332 2847
imp 2848 89
imp 2849 89
imp 2313 2850
imp 2851 89
imp 2852 89
imp 219 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
imp 136 2859
imp 2860 89
spec 2174 17 2225
= 128 436
imp 2863 89
all 2864
imp 2865 89
= 143 1490
imp 2867 89
all 2868
imp 2869 89
+ 1490 1
= 2871 5
imp 2872 89
all 2873
imp 2874 89
imp 2875 722
imp 2870 2876
+ 282 1
= 2878 17
imp 2879 89
all 2880
imp 2881 89
= 2878 5
imp 2883 89
all 2884
imp 2885 89
imp 123 2886
imp 2882 2887
all 2888
spec 140 17 2225
spec 2889 69 2890
spec 2877 1 2891
* 127 51
+ 2893 1
= 2894 436
imp 2895 89
all 2896
imp 2897 89
= 128 2893
imp 2899 89
all 2900
imp 2901 89
* 142 51
= 143 2903
imp 2904 89
all 2905
imp 2906 89
+ 2903 1
= 2908 5
imp 2909 89
all 2910
imp 2911 89
imp 2912 722
imp 2907 2913
* 17 51
spec 2889 2915 2890
spec 2914 69 2916
= 17 2915
imp 1916 722
spec 125 17 2225
spec 2919 2915 2920
= 1 2893
spec 53 17 2225
refl 2915
law 2924
subst 2922 2915 17 2923 2925
mp 2918 2921 2926
mp 2902 2917 2927
= 1459 436
imp 2929 89
all 2930
imp 2931 89
= 2908 1490
imp 2933 89
all 2934
imp 2935 89
imp 2875 2912
imp 2936 2937
* 282 51
+ 2939 1
= 2940 17
imp 2941 89
all 2942
imp 2943 89
= 2940 5
imp 2945 89
all 2946
imp 2947 89
imp 123 2948
imp 2944 2949
all 2950
spec 140 2915 2225
spec 2951 69 2952
spec 2938 69 2953
= 128 127
imp 2955 89
all 2956
imp 2957 89
= 143 142
imp 2959 89
all 2960
imp 2961 89
= 2908 1394
imp 2963 89
all 2964
imp 2965 89
imp 332 2966
imp 2962 2967
= 2878 282
imp 2969 89
all 2970
imp 2971 89
* 282 17
+ 2973 1
= 2974 1361
imp 2975 89
all 2976
imp 2977 89
imp 123 2978
imp 2972 2979
all 2980
+ 599 1
= 2982 127
imp 2983 89
all 2984
imp 2985 89
* 599 17
+ 2987 1
= 2988 163
imp 2989 89
all 2990
imp 2991 89
imp 123 2992
imp 2986 2993
all 2994
all 2995
spec 172 17 2225
spec 2996 17 2997
spec 2981 51 2998
spec 2968 5 2999
spec 107 17 2225
mp 2958 3000 3001
mp 328 3002 2225
mp 2898 2954 3003
= 69 69
= 436 1
imp 3006 2875
spec 125 69 2225
spec 3007 69 3008
refl 69
law 3010
mp 3005 3009 3011
mp 2932 3004 3012
mp 2898 2928 3013
mp 2866 2892 3014
imp 1787 2875
= 2974 5
imp 3017 89
all 3018
imp 3019 89
imp 1961 3020
all 3021
= 17 51
imp 3023 89
spec 2126 17 2225
= 51 17
= 51 1
imp 3027 89
imp 998 3028
spec 204 51 2225
spec 3029 17 3030
mp 1696 2225 2225
intro 3032
intro 3033
mp 1701 2225 3034
intro 3035
dne 3036
mp 1696 3031 3037
refl 17
law 3039
subst 1276 17 51 2225 3040
mp 3026 3038 3041
intro 3042
mp 3024 3025 3043
spec 3022 5 3044
spec 3016 1 3045
mp 875 3046 2225
mp 2122 3015 3047
mp 136 2225 3048
imp 328 919
imp 3050 89
imp 3051 89
imp 1702 3052
imp 3053 89
imp 3054 89
imp 123 3055
imp 3056 89
spec 2856 5 2225
= 25 436
imp 3059 89
all 3060
imp 3061 89
= 128 1490
imp 3063 89
all 3064
imp 3065 89
imp 2875 136
imp 3066 3067
= 143 17
imp 3069 89
all 3070
imp 3071 89
imp 123 722
imp 3072 3073
all 3074
spec 140 5 2225
spec 3075 69 3076
spec 3068 1 3077
* 51 17
+ 3079 1
= 3080 436
imp 3081 89
all 3082
imp 3083 89
= 25 3079
imp 3085 89
all 3086
imp 3087 89
* 51 127
= 128 3089
imp 3090 89
all 3091
imp 3092 89
+ 3089 1
= 3094 5
imp 3095 89
all 3096
imp 3097 89
imp 3098 136
imp 3093 3099
spec 3075 248 3076
spec 3100 69 3101
= 5 248
imp 1506 136
spec 125 5 2225
spec 3104 248 3105
= 1 3079
spec 56 5 2225
refl 248
law 3109
subst 3107 248 5 3108 3110
mp 3103 3106 3111
mp 3088 3102 3112
= 3094 1490
imp 3114 89
all 3115
imp 3116 89
imp 2875 3098
imp 3117 3118
* 51 142
+ 3120 1
= 3121 17
imp 3122 89
all 3123
imp 3124 89
= 3121 5
imp 3126 89
all 3127
imp 3128 89
imp 123 3129
imp 3125 3130
all 3131
spec 140 248 2225
spec 3132 69 3133
spec 3119 69 3134
= 25 17
imp 3136 89
all 3137
imp 3138 89
= 3094 1394
imp 3140 89
all 3141
imp 3142 89
imp 136 3143
imp 447 3144
= 319 282
imp 3146 89
all 3147
imp 3148 89
= 3080 1361
imp 3150 89
all 3151
imp 3152 89
imp 123 3153
imp 3149 3154
all 3155
= 3080 163
imp 3157 89
all 3158
imp 3159 89
imp 123 3160
imp 580 3161
all 3162
all 3163
spec 172 51 2225
spec 3164 17 3165
spec 3156 5 3166
spec 3145 5 3167
= 319 246
imp 3169 89
all 3170
imp 3171 89
imp 998 332
imp 3172 3173
imp 123 332
imp 328 3175
all 3176
spec 140 51 2225
spec 3177 246 3178
spec 3174 17 3179
spec 117 51 2225
mp 3172 3180 3181
mp 1696 3182 3037
mp 580 3168 3183
spec 107 5 2225
mp 3139 3184 3185
mp 3084 3135 3186
mp 2932 3187 3012
mp 3084 3113 3188
mp 3062 3078 3189
mp 2122 3190 3047
mp 123 2225 3191
mp 1702 2225 2225
mp 328 2225 2225
mp 875 3194 2225
intro 3195
mp 3051 3193 3196
intro 3197
mp 3054 3192 3198
intro 3199
mp 3057 3058 3200
intro 3201
mp 2858 3049 3202
intro 3203
mp 2861 2862 3204
intro 3205
intro 3206
intro 3207
intro 3208
gen 3209
gen 3210
gen 3211
mp 2182 2819 3212
intro 3213
* 127 183
+ 3215 1
= 3216 5
imp 3217 89
all 3218
imp 3219 89
imp 1737 3220
all 3221
imp 2124 3222
all 3223
* 17 0
+ 3225 1
= 3226 5
imp 3227 89
all 3228
imp 3229 89
imp 991 3230
all 3231
ind 2124
= 3226 0
imp 3234 89
all 3235
imp 3236 89
* 127 0
+ 3238 1
= 3239 0
imp 3240 89
all 3241
imp 3242 89
= 3239 5
imp 3244 89
all 3245
imp 3246 89
imp 112 3247
imp 3243 3248
* 142 0
+ 3250 1
= 3251 17
imp 3252 89
all 3253
imp 3254 89
= 3251 5
imp 3256 89
all 3257
imp 3258 89
imp 123 3259
imp 3255 3260
all 3261
* 5 0
spec 140 3263 2225
spec 3262 0 3264
spec 3249 1 3265
= 3263 0
= 3225 1
imp 3268 3247
spec 125 3263 2225
spec 3269 0 3270
mul0 5
law 3272
mp 3267 3271 3273
mp 3237 3266 3274
imp 123 112
imp 2617 3276
all 3277
spec 140 0 2225
spec 3278 1 3279
spec 3277 1 3280
spec 112 1 2225
mp 112 3281 3282
= 1 1
spec 125 1 2225
spec 124 1 3285
refl 1
law 3287
mp 3284 3286 3288
mp 107 3283 3289
mp 112 3275 3290
intro 3291
gen 3292
mp 3232 3233 3293
* 1 142
= 5 3295
imp 3296 89
imp 2420 3297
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
imp 2448 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 3317 3325
all 3326
spec 1798 17 2225
spec 3327 5 3328
spec 3303 1 3329
mp 1737 3330 2225
* 142 386
+ 3332 1
= 3333 17
imp 3334 89
all 3335
imp 3336 89
+ 1490 142
+ 3338 1
= 3339 17
imp 3340 89
all 3341
imp 3342 89
= 3333 3338
imp 3344 89
all 3345
imp 3346 89
* 282 648
+ 3348 1
* 282 142
+ 3350 282
= 3349 3351
imp 3352 89
all 3353
imp 3354 89
+ 3351 1
= 3356 5
imp 3357 89
all 3358
imp 3359 89
= 3349 5
imp 3361 89
all 3362
imp 3363 89
imp 3360 3364
imp 3355 3365
* 599 650
+ 3367 1
= 3368 17
imp 3369 89
all 3370
imp 3371 89
= 3368 5
imp 3373 89
all 3374
imp 3375 89
imp 123 3376
imp 3372 3377
all 3378
+ 436 127
spec 140 3215 2225
spec 3379 3380 3381
spec 3366 5 3382
= 3215 3380
= 3332 1
imp 3385 3364
spec 125 3215 2225
spec 3386 3380 3387
+ 1631 127
= 1 3338
+ 1 142
= 3338 3391
= 1396 3295
spec 66 127 2225
spec 3393 17 3394
refl 3380
law 3396
subst 3392 436 1631 3395 3397
subst 3390 3380 3389 3398 3397
+ 51 17
* 127 3400
+ 51 127
* 142 3402
= 3403 1
+ 127 1631
= 143 3391
spec 15 127 2225
spec 3406 1631 3407
+ 2893 436
+ 2903 1490
= 3410 1
+ 127 436
+ 142 1490
= 3413 143
refl 3412
law 3415
subst 3414 436 1631 3395 3416
+ 1 1490
= 3410 3418
spec 53 127 2225
refl 3409
law 3421
subst 3419 2893 127 3420 3422
subst 3411 3412 3405 3417 3423
* 142 319
+ 2903 1396
= 3425 3426
* 282 8
+ 1361 1363
= 3428 3429
all 3430
spec 74 127 2225
spec 3431 51 3432
spec 3427 17 3433
subst 3404 3409 3405 3424 3434
subst 3404 3405 3389 3408 3435
= 3332 1396
= 386 1
+ 17 51
+ 1 127
= 128 3440
spec 15 17 2225
spec 3441 51 3442
+ 127 51
= 1 3444
= 3444 1
+ 17 0
s 3447
+ 127 0
s 3449
= 3450 208
add0 17
law 3452
refl 3448
law 3454
subst 3451 3447 17 3453 3455
addS 17 0
law 3457
subst 3446 3448 183 3456 3458
refl 3439
law 3460
subst 3445 3439 183 3459 3461
subst 3438 3439 3400 3443 3462
refl 3215
law 3464
subst 3437 183 3400 3463 3465
subst 3385 3401 3389 3436 3466
subst 3385 3389 3380 3399 3467
mp 3384 3388 3468
mp 3347 3383 3469
* 5 142
+ 3471 1
= 3472 17
imp 3473 89
all 3474
imp 3475 89
= 3339 3471
imp 3477 89
all 3478
imp 3479 89
= 3356 1621
imp 3481 89
all 3482
imp 3483 89
+ 1621 1
= 3485 5
imp 3486 89
all 3487
imp 3488 89
imp 3489 3360
imp 3484 3490
* 599 282
+ 3492 599
+ 3493 1
= 3494 17
imp 3495 89
all 3496
imp 3497 89
= 3494 5
imp 3499 89
all 3500
imp 3501 89
imp 123 3502
imp 3498 3503
all 3504
spec 140 3380 2225
spec 3505 1788 3506
spec 3491 5 3507
+ 5 5
+ 3509 1
= 3510 3471
imp 3511 89
all 3512
imp 3513 89
= 3339 3509
imp 3515 89
all 3516
imp 3517 89
+ 17 17
= 3356 3519
imp 3520 89
all 3521
imp 3522 89
+ 3519 1
= 3524 5
imp 3525 89
all 3526
imp 3527 89
imp 3528 3360
imp 3523 3529
+ 1 1
spec 3505 3531 3506
spec 3530 1788 3532
+ 3350 1
= 3534 17
imp 3535 89
all 3536
imp 3537 89
= 3356 18
imp 3539 89
all 3540
imp 3541 89
imp 2886 3542
imp 3538 3543
+ 3492 1
= 3545 127
imp 3546 89
all 3547
imp 3548 89
+ 3492 17
+ 3550 1
= 3551 150
imp 3552 89
all 3553
imp 3554 89
imp 123 3555
imp 3549 3556
all 3557
* 606 599
+ 3559 1
= 3560 127
imp 3561 89
all 3562
imp 3563 89
+ 3559 17
+ 3565 1
= 3566 150
imp 3567 89
all 3568
imp 3569 89
imp 123 3570
imp 3564 3571
all 3572
all 3573
spec 159 436 2225
spec 3574 1 3575
spec 3558 127 3576
spec 3544 1 3577
= 3534 5
imp 3579 89
all 3580
imp 3581 89
imp 2420 3582
spec 3583 1 2225
mp 1787 3584 2225
mp 2875 3578 3585
= 2878 3350
imp 3587 89
all 3588
imp 3589 89
imp 3582 2886
imp 3590 3591
= 2982 17
imp 3593 89
all 3594
imp 3595 89
= 2982 5
imp 3597 89
all 3598
imp 3599 89
imp 123 3600
imp 3596 3601
all 3602
spec 140 127 2225
spec 3603 436 3604
spec 3592 1 3605
= 2878 2939
imp 3607 89
all 3608
imp 3609 89
imp 2948 2886
imp 3610 3611
spec 3603 2893 3604
spec 3612 436 3613
= 127 2893
imp 2288 2886
spec 125 127 2225
spec 3616 2893 3617
= 1 2903
refl 2893
law 3620
subst 3619 2893 127 3420 3621
mp 3615 3618 3622
mp 2907 3614 3623
= 2871 1490
imp 3625 89
all 3626
imp 3627 89
= 2940 3350
imp 3629 89
all 3630
imp 3631 89
imp 3582 2948
imp 3632 3633
* 599 51
+ 3635 1
= 3636 17
imp 3637 89
all 3638
imp 3639 89
= 3636 5
imp 3641 89
all 3642
imp 3643 89
imp 123 3644
imp 3640 3645
all 3646
spec 140 2893 2225
spec 3647 436 3648
spec 3634 436 3649
= 2940 1361
imp 3651 89
all 3652
imp 3653 89
imp 332 3654
imp 2972 3655
= 2982 599
imp 3657 89
all 3658
imp 3659 89
* 599 5
= 2988 3661
imp 3662 89
all 3663
imp 3664 89
imp 123 3665
imp 3660 3666
all 3667
+ 606 1
= 3669 127
imp 3670 89
all 3671
imp 3672 89
* 606 17
+ 3674 1
= 3675 163
imp 3676 89
all 3677
imp 3678 89
imp 123 3679
imp 3673 3680
all 3681
all 3682
spec 172 127 2225
spec 3683 127 3684
spec 3668 51 3685
spec 3656 17 3686
spec 107 127 2225
mp 2962 3687 3688
= 0 17
imp 3690 89
= 2 127
imp 3692 89
all 3693
imp 3694 89
spec 2621 17 2622
spec 112 17 2225
mp 3695 3696 3697
subst 206 0 17 2225 2697
mp 1275 2225 3699
intro 3700
mp 3691 3698 3701
mp 580 3689 3702
mp 2936 3650 3703
= 436 436
= 1490 1
imp 3706 3582
spec 125 436 2225
spec 3707 436 3708
refl 436
law 3710
mp 3705 3709 3711
mp 3628 3704 3712
mp 2936 3624 3713
mp 2870 3606 3714
mp 2875 3715 3585
mp 722 3586 3716
mp 3518 3533 3717
* 5 246
+ 3719 1
= 3720 3471
imp 3721 89
all 3722
imp 3723 89
= 3510 3719
imp 3725 89
all 3726
imp 3727 89
* 17 246
= 3524 3729
imp 3730 89
all 3731
imp 3732 89
+ 3729 1
= 3734 5
imp 3735 89
all 3736
imp 3737 89
imp 3738 3528
imp 3733 3739
+ 127 127
+ 3741 1
= 3742 17
imp 3743 89
all 3744
imp 3745 89
= 3742 5
imp 3747 89
all 3748
imp 3749 89
imp 123 3750
imp 3746 3751
all 3752
* 1 246
spec 140 3531 2225
spec 3753 3754 3755
spec 3740 1788 3756
= 3531 3754
= 3509 1
imp 3759 3528
spec 125 3531 2225
spec 3760 3754 3761
= 1 3719
= 3719 1
+ 51 51
* 1 3765
* 5 3765
= 3767 1
+ 52 52
* 5 51
+ 3770 3770
= 3771 1
+ 1 52
+ 5 3770
= 3774 8
spec 53 1 2225
refl 3773
law 3777
subst 3775 52 1 3776 3778
+ 1 3770
= 3771 3780
refl 3769
law 3782
subst 3781 52 1 3776 3783
subst 3772 3773 3531 3779 3784
* 5 319
+ 3770 59
= 3786 3787
spec 74 1 2225
spec 73 51 3789
spec 3788 51 3790
subst 3768 3769 3531 3785 3791
= 3719 59
= 1 3765
= 3765 1
+ 51 0
s 3796
= 3797 208
add0 51
law 3799
refl 3797
law 3801
subst 3798 3796 51 3800 3802
addS 51 0
law 3804
subst 3795 3797 246 3803 3805
refl 3765
law 3807
subst 3794 3765 246 3806 3808
refl 3754
law 3810
subst 3793 246 3765 3809 3811
subst 3764 3766 3531 3792 3812
subst 3763 3754 3531 3813 3811
mp 3758 3762 3814
mp 3728 3757 3815
= 3472 3471
imp 3817 89
all 3818
imp 3819 89
= 3734 1621
imp 3821 89
all 3822
imp 3823 89
imp 3489 3738
imp 3824 3825
* 127 246
+ 3827 1
= 3828 17
imp 3829 89
all 3830
imp 3831 89
= 3828 5
imp 3833 89
all 3834
imp 3835 89
imp 123 3836
imp 3832 3837
all 3838
spec 140 3754 2225
spec 3839 1788 3840
spec 3826 1788 3841
= 3734 69
imp 3843 89
all 3844
imp 3845 89
imp 998 3846
imp 3139 3847
= 1459 163
imp 3849 89
all 3850
imp 3851 89
imp 123 3852
imp 2958 3853
all 3854
spec 172 1 2225
spec 171 1 3856
spec 3855 246 3857
spec 3848 127 3858
spec 107 1 2225
mp 107 3859 3860
= 51 127
imp 3862 89
imp 3028 998
imp 332 3864
spec 225 51 2225
spec 3865 127 3866
= 0 127
imp 3868 89
= 2 142
imp 3870 89
all 3871
imp 3872 89
spec 2621 127 2622
spec 112 127 2225
mp 3873 3874 3875
subst 206 0 127 2225 2697
mp 1543 2225 3877
intro 3878
mp 3869 3876 3879
mp 447 3867 3880
= 127 51
refl 51
law 3883
subst 946 51 127 2225 3884
mp 3882 2225 3885
intro 3886
mp 3863 3881 3887
mp 2306 3861 3888
mp 3724 3842 3889
= 1788 1788
= 3471 1
imp 3892 3489
spec 125 1788 2225
spec 3893 1788 3894
refl 1788
law 3896
mp 3891 3895 3897
mp 3820 3890 3898
mp 3724 3816 3899
mp 3514 3718 3900
mp 3480 3508 3901
= 1788 5
spec 3893 5 3894
refl 5
law 3905
subst 1203 5 1788 2225 3906
mp 3903 3904 3907
mp 3476 3902 3908
mp 3343 3470 3909
intro 3910
mp 1789 2225 2225
intro 3912
intro 3913
mp 1791 2225 3914
intro 3915
dne 3916
mp 1789 3911 3917
intro 3918
mp 1787 2225 2225
intro 3920
intro 3921
mp 1791 2225 3922
intro 3923
dne 3924
mp 1787 3919 3925
intro 3926
mp 1792 3927 2225
mp 3337 2225 3928
intro 3929
gen 3930
mp 1794 3331 3931
intro 3932
dne 3933
mp 3220 2225 3934
intro 3935
* 142 6
+ 3937 1
= 3938 17
imp 3939 89
all 3940
imp 3941 89
subst 1203 5 0 2225 3906
= 2915 1
= 2893 1
imp 3945 2912
spec 125 2915 2225
spec 3946 1 3947
imp 2087 860
all 3949
all 3950
= 2131 2092
imp 3952 89
all 3953
imp 3954 89
+ 2097 282
= 17 3956
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
imp 3955 3961
imp 3962 89
imp 3963 89
imp 3951 3964
imp 3965 89
imp 3966 89
imp 262 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
imp 3951 2106
imp 3976 89
imp 3977 89
imp 262 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 2087 1757
all 3987
all 3988
= 649 2092
imp 3990 89
all 3991
imp 3992 89
+ 2097 142
= 17 3994
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
imp 3993 3999
imp 4000 89
imp 4001 89
imp 3989 4002
imp 4003 89
imp 4004 89
imp 262 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 3989 2106
imp 4014 89
imp 4015 89
imp 262 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 4024 119
imp 4013 4025
imp 2087 1947
all 4027
all 4028
imp 4029 4002
imp 4030 89
imp 4031 89
imp 262 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4029 2106
imp 4041 89
imp 4042 89
imp 262 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
imp 4051 119
imp 4040 4052
all 4053
spec 2452 51 2453
spec 4054 1 4055
spec 4026 17 4056
= 208 51
subst 4058 0 5 3943 3884
subst 2846 6 51 4059 2225
mp 3986 4057 4060
spec 2117 17 2225
mp 3975 4061 4062
subst 1000 1 17 4063 3288
subst 3945 17 1 4064 2923
mp 3944 3948 4065
subst 3942 0 5 3943 4066
mp 3220 2225 4067
intro 4068
mp 1022 3936 4069
intro 4070
dne 4071
mp 3220 2225 4072
intro 4073
* 5 386
+ 4075 1
= 4076 17
imp 4077 89
all 4078
imp 4079 89
subst 1276 17 0 2225 3040
* 0 183
+ 4082 1
= 4083 0
imp 4084 89
all 4085
imp 4086 89
* 0 386
+ 4088 1
= 4089 0
imp 4090 89
all 4091
imp 4092 89
= 4089 5
imp 4094 89
all 4095
imp 4096 89
imp 112 4097
imp 4093 4098
* 0 648
+ 4100 1
= 4101 17
imp 4102 89
all 4103
imp 4104 89
= 4101 5
imp 4106 89
all 4107
imp 4108 89
imp 123 4109
imp 4105 4110
all 4111
* 0 6
spec 140 4113 2225
spec 4112 0 4114
spec 4099 1 4115
= 4113 0
= 4082 1
imp 4118 4097
spec 125 4113 2225
spec 4119 0 4120
+ 51 5
* 0 4122
spec 49 4122 2225
= 4082 48
= 183 1
+ 5 51
= 25 42
spec 15 5 2225
spec 4128 51 4129
= 1 3439
= 3439 1
+ 5 0
s 4133
= 3448 208
add0 5
law 4136
refl 4134
law 4138
subst 4135 4133 5 4137 4139
addS 5 0
law 4141
subst 4132 4134 6 4140 4142
refl 4127
law 4144
subst 4131 4127 6 4143 4145
subst 4126 4127 4122 4130 4146
refl 4113
law 4148
subst 4125 6 4122 4147 4149
subst 4118 4123 0 4124 4150
mp 4117 4121 4151
mp 4087 4116 4152
mp 112 4153 3290
subst 4080 0 17 4081 4154
mp 3220 2225 4155
intro 4156
mp 1594 4074 4157
intro 4158
dne 4159
intro 4160
gen 4161
intro 4162
gen 4163
mp 3224 3294 4164
intro 4165
gen 4166
mp 2127 3214 4167
intro 4168
imp 2087 964
all 4170
all 4171
imp 4172 2106
imp 4173 89
imp 4174 89
imp 262 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
spec 56 1 2225
* 127 142
s 4185
+ 4186 1
= 4187 2092
imp 4188 89
all 4189
imp 4190 89
+ 2097 4185
= 17 4192
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
imp 4191 4197
imp 4198 89
imp 4199 89
imp 4172 4200
imp 4201 89
imp 4202 89
imp 262 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
imp 991 4211
spec 917 1 2225
spec 916 0 4213
spec 4212 51 4214
spec 317 1 2225
mp 317 4215 4216
subst 4183 55 1 4184 4217
gen 4218
mp 2118 4169 4219
intro 4220
imp 1787 89
all 4222
spec 2513 5 2514
v n11
* 5 4225
s 4226
+ 4227 1
= 4228 288
imp 4229 89
all 4230
imp 4231 89
+ 293 4226
= 142 4233
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
imp 4232 4238
imp 4239 89
imp 281 4240
imp 770 4241
all 4242
all 4243
imp 4244 864
imp 4245 89
imp 4246 89
imp 262 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 2288
all 4256
imp 4257 89
imp 2230 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 1042 4263
imp 2420 4264
= 184 810
imp 4266 89
all 4267
imp 4268 89
imp 4269 1901
all 4270
all 4271
* 1830 5
s 4273
= 752 4274
imp 4275 89
all 4276
imp 4277 89
* 1 4274
+ 4279 127
= 17 4280
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
imp 4278 4285
imp 4286 89
imp 4287 89
imp 4272 4288
imp 4289 89
imp 4290 89
imp 262 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
v n12
* 5 4300
s 4301
+ 4302 1
= 4303 288
imp 4304 89
all 4305
imp 4306 89
+ 293 4301
= 142 4308
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
imp 4307 4313
imp 4314 89
imp 281 4315
imp 770 4316
all 4317
all 4318
imp 4319 864
imp 4320 89
imp 4321 89
imp 262 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
imp 4330 1916
all 4331
imp 4332 89
imp 2466 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 927 4338
imp 4299 4339
all 4340
imp 1741 4241
all 4342
all 4343
imp 4344 1776
imp 4345 89
imp 4346 89
imp 262 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
v n13
* 5 4356
s 4357
+ 4358 1
= 4359 288
imp 4360 89
all 4361
imp 4362 89
+ 293 4357
= 142 4364
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
imp 4363 4369
imp 4370 89
imp 281 4371
imp 770 4372
all 4373
all 4374
imp 4375 864
imp 4376 89
imp 4377 89
imp 262 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
imp 4386 1916
all 4387
imp 4388 89
imp 451 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
imp 927 4394
imp 4355 4395
all 4396
all 4397
spec 1930 127 2225
mp 2313 4399 2225
spec 4398 17 4400
spec 4341 5 4401
spec 4265 1 4402
mp 1787 4403 2225
imp 2420 1042
spec 4405 1 2225
mp 1787 4406 2225
mp 927 4404 4407
mp 1924 2225 4408
intro 4409
gen 4410
mp 4223 4224 4411
intro 4412
dne 4413
intro 4414
mp 2075 2225 4415
imp 1915 89
all 4417
imp 4255 89
all 4419
imp 4420 89
spec 922 142 2225
spec 4421 1 4422
imp 4355 2288
spec 4424 1 2225
mp 1915 4425 2225
refl 127
law 4427
subst 2307 127 1 4426 4428
= 2131 4274
imp 4430 89
all 4431
imp 4432 89
+ 4279 282
= 17 4434
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
imp 4433 4439
imp 4440 89
imp 4441 89
imp 4272 4442
imp 4443 89
imp 4444 89
imp 262 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
= 25 282
imp 4454 89
all 4455
imp 4456 89
= 128 599
imp 4458 89
all 4459
imp 4460 89
imp 4344 1812
imp 4462 89
imp 4463 89
imp 262 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
= 184 1885
imp 4473 89
all 4474
imp 4475 89
imp 4476 4241
all 4477
all 4478
* 2368 5
s 4480
= 752 4481
imp 4482 89
all 4483
imp 4484 89
* 1 4481
+ 4486 127
= 17 4487
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
imp 4485 4492
imp 4493 89
imp 4494 89
imp 4479 4495
imp 4496 89
imp 4497 89
imp 262 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
imp 4506 927
imp 4472 4507
imp 4461 4508
= 143 606
imp 4510 89
all 4511
imp 4512 89
imp 2012 4316
all 4514
all 4515
imp 4516 2031
imp 4517 89
imp 4518 89
imp 262 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
= 184 4225
imp 4528 89
all 4529
imp 4530 89
imp 4531 4316
all 4532
all 4533
* 2520 5
s 4535
= 752 4536
imp 4537 89
all 4538
imp 4539 89
* 1 4536
+ 4541 127
= 17 4542
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
imp 4540 4547
imp 4548 89
imp 4549 89
imp 4534 4550
imp 4551 89
imp 4552 89
imp 262 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 4561 927
imp 4527 4562
imp 4513 4563
all 4564
= 2878 127
imp 4566 89
all 4567
imp 4568 89
imp 4269 4372
all 4570
all 4571
= 649 4274
imp 4573 89
all 4574
imp 4575 89
+ 4279 142
= 17 4577
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
imp 4576 4582
imp 4583 89
imp 4584 89
imp 4572 4585
imp 4586 89
imp 4587 89
imp 262 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 1741 4372
all 4597
all 4598
imp 4599 1776
imp 4600 89
imp 4601 89
imp 262 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 4610 927
imp 4596 4611
imp 4569 4612
all 4613
all 4614
v n14
* 5 4616
s 4617
+ 4618 1
= 4619 288
imp 4620 89
all 4621
imp 4622 89
+ 293 4617
= 142 4624
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
imp 4623 4629
imp 4630 89
imp 281 4631
imp 2012 4632
all 4633
all 4634
imp 4635 2031
imp 4636 89
imp 4637 89
imp 262 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
imp 1741 4632
all 4647
all 4648
imp 4649 1776
imp 4650 89
imp 4651 89
imp 262 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 927
imp 4646 4661
imp 147 4662
all 4663
all 4664
all 4665
spec 2063 282 2225
spec 4666 5 4667
spec 4615 142 4668
spec 4565 1 4669
spec 4509 17 4670
mp 4457 4671 2225
mp 1915 4672 2225
mp 4453 4673 2225
subst 584 1 127 4429 4674
mp 1421 2225 4675
intro 4676
gen 4677
mp 4418 4423 4678
intro 4679
dne 4680
intro 4681
mp 1918 2225 2225
intro 4683
intro 4684
mp 1920 2225 4685
intro 4686
dne 4687
mp 1918 4682 4688
intro 4689
mp 1920 2225 2777
intro 4691
dne 4692
mp 451 4690 4693
intro 4694
mp 1921 4695 2225
mp 345 2225 4696
intro 4697
gen 4698
mp 1923 2225 4699
intro 4700
dne 4701
intro 4702
gen 4703
intro 4704
mp 2076 4416 4705
intro 4706
intro 4707
gen 4708
gen 4709
gen 4710
mp 2083 4221 4711
intro 4712
imp 4330 89
all 4714
imp 4715 89
spec 922 282 2225
spec 4716 1 4717
imp 4269 4241
all 4719
all 4720
imp 4721 4442
imp 4722 89
imp 4723 89
imp 262 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
* 599 127
s 4733
+ 4734 1
= 4735 4274
imp 4736 89
all 4737
imp 4738 89
+ 4279 4733
= 17 4740
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
imp 4739 4745
imp 4746 89
imp 4747 89
imp 4721 4748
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
imp 4476 4316
all 4760
all 4761
* 606 142
s 4763
+ 4764 1
= 4765 4481
imp 4766 89
all 4767
imp 4768 89
+ 4486 4763
= 17 4770
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
imp 4769 4775
imp 4776 89
imp 4777 89
imp 4762 4778
imp 4779 89
imp 4780 89
imp 262 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 4762 4495
imp 4790 89
imp 4791 89
imp 262 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
= 1394 1
imp 4800 4801
imp 4789 4802
imp 4531 4372
all 4804
all 4805
= 649 4536
imp 4807 89
all 4808
imp 4809 89
+ 4541 142
= 17 4811
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
imp 4810 4816
imp 4817 89
imp 4818 89
imp 4806 4819
imp 4820 89
imp 4821 89
imp 262 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4806 4550
imp 4831 89
imp 4832 89
imp 262 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
imp 4841 119
imp 4830 4842
all 4843
imp 4649 1812
imp 4845 89
imp 4846 89
imp 262 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4660 119
imp 4855 4856
all 4857
all 4858
spec 1828 599 2225
spec 4859 142 4860
spec 4844 341 4861
spec 4803 17 4862
imp 598 4316
all 4864
all 4865
= 4765 2133
imp 4867 89
all 4868
imp 4869 89
+ 2138 4763
= 17 4871
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
imp 4870 4876
imp 4877 89
imp 4878 89
imp 4866 4879
imp 4880 89
imp 4881 89
imp 262 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 1741 4316
all 4891
all 4892
imp 4893 1776
imp 4894 89
imp 4895 89
imp 262 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
+ 4225 606
= 184 4905
imp 4906 89
all 4907
imp 4908 89
imp 4909 4316
all 4910
all 4911
* 606 127
s 4913
+ 4914 1
+ 810 282
s 4916
* 4917 5
s 4918
= 4915 4919
imp 4920 89
all 4921
imp 4922 89
* 1 4919
+ 4924 4913
= 17 4925
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
imp 4923 4930
imp 4931 89
imp 4932 89
imp 4912 4933
imp 4934 89
imp 4935 89
imp 262 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 4904 4944
+ 4300 599
= 184 4946
imp 4947 89
all 4948
imp 4949 89
imp 4950 4372
all 4951
all 4952
* 777 127
s 4954
+ 4955 1
+ 1885 142
s 4957
* 4958 5
s 4959
= 4956 4960
imp 4961 89
all 4962
imp 4963 89
* 1 4960
+ 4965 4954
= 17 4966
imp 4967 89
all 4968
imp 4969 89
imp 4970 89
imp 4964 4971
imp 4972 89
imp 4973 89
imp 4953 4974
imp 4975 89
imp 4976 89
imp 262 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4386 4985
all 4986
= 2183 4481
imp 4988 89
all 4989
imp 4990 89
+ 4486 599
= 17 4992
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
imp 4991 4997
imp 4998 89
imp 4999 89
imp 4479 5000
imp 5001 89
imp 5002 89
imp 262 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
imp 770 4632
all 5012
all 5013
imp 5014 864
imp 5015 89
imp 5016 89
imp 262 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
+ 4356 599
= 184 5026
imp 5027 89
all 5028
imp 5029 89
imp 5030 4632
all 5031
all 5032
+ 4225 142
s 5034
* 5035 5
s 5036
= 1972 5037
imp 5038 89
all 5039
imp 5040 89
* 1 5037
+ 5042 1970
= 17 5043
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
imp 5041 5048
imp 5049 89
imp 5050 89
imp 5033 5051
imp 5052 89
imp 5053 89
imp 262 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 5025 5062
all 5063
all 5064
imp 4561 5065
v n15
* 5 5067
s 5068
+ 5069 1
= 5070 288
imp 5071 89
all 5072
imp 5073 89
+ 293 5068
= 142 5075
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
imp 5074 5080
imp 5081 89
imp 281 5082
imp 770 5083
all 5084
all 5085
imp 5086 864
imp 5087 89
imp 5088 89
imp 262 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 1966 5083
all 5098
all 5099
imp 5100 1990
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
imp 5097 5111
all 5112
all 5113
imp 4386 5114
all 5115
spec 2007 599 2225
spec 5116 282 5117
spec 5066 127 5118
mp 5011 5119 2225
spec 4987 5 5120
spec 4945 1 5121
mp 4255 5122 2225
subst 4890 562 142 2225 5123
mp 4759 4863 5124
mp 4732 5125 2225
= 341 341
= 1396 1394
imp 5128 89
spec 5129 1 2225
refl 341
law 5131
mp 5127 5130 5132
intro 5133
subst 2343 341 17 5126 5134
mp 1421 2225 5135
intro 5136
gen 5137
mp 4420 4718 5138
intro 5139
dne 5140
mp 345 2225 5141
intro 5142
gen 5143
mp 146 2225 5144
intro 5145
dne 5146
intro 5147
intro 5148
intro 5149
gen 5150
gen 5151
gen 5152
gen 5153
gen 5154
mp 2064 4713 5155
intro 5156
+ 777 876
= 184 5158
imp 5159 89
all 5160
imp 5161 89
imp 5162 1947
all 5163
all 5164
+ 599 648
s 5166
* 5167 5
s 5168
= 1972 5169
imp 5170 89
all 5171
imp 5172 89
* 1 5169
+ 5174 1970
= 17 5175
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
imp 5173 5180
imp 5181 89
imp 5182 89
imp 5165 5183
imp 5184 89
imp 5185 89
imp 262 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 3317 5194
all 5195
imp 2003 5196
all 5197
imp 2629 980
imp 5199 89
imp 5200 89
imp 262 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
+ 606 0
= 184 5210
imp 5211 89
all 5212
imp 5213 89
imp 5214 1757
all 5215
all 5216
s 1490
+ 5218 1
+ 282 0
s 5220
* 5221 5
s 5222
= 5219 5223
imp 5224 89
all 5225
imp 5226 89
* 1 5223
+ 5228 1490
= 17 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 5227 5234
imp 5235 89
imp 5236 89
imp 5217 5237
imp 5238 89
imp 5239 89
imp 262 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 5209 5248
all 5249
ind 2003
+ 777 0
= 184 5252
imp 5253 89
all 5254
imp 5255 89
imp 5256 1947
all 5257
all 5258
+ 599 0
s 5260
* 5261 5
s 5262
= 752 5263
imp 5264 89
all 5265
imp 5266 89
* 1 5263
+ 5268 127
= 17 5269
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
imp 5267 5274
imp 5275 89
imp 5276 89
imp 5259 5277
imp 5278 89
imp 5279 89
imp 262 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
= 1 69
= 70 17
spec 2668 1 2669
mp 5209 5291 2225
subst 1000 1 51 5292 3288
spec 53 5 2225
subst 5290 51 1 5293 5294
refl 59
law 5296
subst 5289 59 5 5295 5297
imp 2673 2147
imp 5299 89
imp 5300 89
imp 262 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
= 1 3449
refl 3447
law 5311
subst 5310 3447 17 3453 5312
subst 5309 17 3447 5313 2225
subst 5288 5 59 5298 5314
intro 5315
gen 5316
mp 5250 5251 5317
imp 1834 1901
all 5319
all 5320
imp 5321 1854
imp 5322 89
imp 5323 89
imp 262 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 2012 4241
all 5333
all 5334
imp 5335 2409
imp 5336 89
imp 5337 89
imp 262 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
* 1 599
= 5 5347
imp 5348 89
imp 5346 5349
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
imp 5332 5354
imp 880 4241
all 5356
all 5357
imp 5358 1726
imp 5359 89
imp 5360 89
imp 262 5361
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
* 1 606
= 5 5370
imp 5371 89
imp 4904 5372
imp 5373 89
imp 5374 89
all 5375
imp 5376 89
imp 5369 5377
all 5378
spec 1798 142 2225
spec 5379 5 5380
spec 5355 1 5381
mp 3317 5382 2225
+ 810 1830
= 184 5384
imp 5385 89
all 5386
imp 5387 89
imp 5388 1901
all 5389
all 5390
* 599 142
s 5392
+ 5393 1
+ 606 650
s 5395
* 5396 5
s 5397
= 5394 5398
imp 5399 89
all 5400
imp 5401 89
* 1 5398
+ 5403 5392
= 17 5404
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
imp 5402 5409
imp 5410 89
imp 5411 89
imp 5391 5412
imp 5413 89
imp 5414 89
imp 262 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
+ 1885 2368
= 184 5424
imp 5425 89
all 5426
imp 5427 89
imp 5428 4241
all 5429
all 5430
s 5158
* 5432 5
s 5433
= 752 5434
imp 5435 89
all 5436
imp 5437 89
* 1 5434
+ 5439 127
= 17 5440
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
imp 5438 5445
imp 5446 89
imp 5447 89
imp 5431 5448
imp 5449 89
imp 5450 89
imp 262 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
* 341 282
* 1394 599
= 5461 1
* 127 3318
* 142 949
= 5464 1396
subst 1203 5 3318 2225 3906
refl 5463
law 5467
subst 5465 3318 5 5466 5468
* 1 884
= 1 5464
= 5464 1
* 1788 282
* 3471 1
* 5 1396
= 5474 5475
spec 86 1 2225
spec 85 127 5477
spec 5476 282 5478
= 5461 5347
spec 3393 1 3394
refl 5460
law 5482
subst 5480 341 1788 5481 5483
= 1 5461
* 1394 1
* 142 59
= 5486 5487
* 1361 1
* 282 59
= 5489 5490
all 5491
spec 86 127 2225
spec 5492 1 5493
spec 5488 282 5494
subst 5485 5460 5463 5495 5483
subst 5472 5460 5473 5484 5496
subst 5472 5473 5470 5479 5497
subst 5471 5463 5470 5498 5468
subst 5462 5473 5470 5479 5484
subst 5462 5470 5463 5499 5500
subst 5462 5463 163 5469 5501
imp 598 4241
all 5503
all 5504
* 4763 810
s 5506
+ 5507 1
= 5508 2133
imp 5509 89
all 5510
imp 5511 89
+ 2138 5506
= 17 5513
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
imp 5512 5518
imp 5519 89
imp 5520 89
imp 5505 5521
imp 5522 89
imp 5523 89
imp 262 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
s 148
+ 142 183
+ 282 127
s 5535
= 5536 1
+ 17 142
+ 51 5538
+ 282 386
= 1 5540
= 5540 1
+ 142 3400
+ 282 3402
= 5544 1
+ 51 148
+ 51 5535
= 5547 319
+ 1 282
= 2878 5549
spec 15 142 2225
spec 5550 17 5551
refl 5546
law 5553
subst 5548 148 5538 5552 5554
+ 282 319
+ 51 2878
= 5556 5557
+ 599 8
+ 5 2982
= 5559 5560
all 5561
spec 34 142 2225
spec 5562 51 5563
spec 5558 17 5564
subst 5545 5546 5539 5555 5565
= 5540 2878
refl 5534
law 5568
subst 5567 183 3400 3463 5569
subst 5542 5543 5539 5566 5570
subst 5541 5534 5539 5571 5569
+ 5538 51
+ 127 282
+ 5574 51
= 5575 1
+ 51 142
+ 17 5577
+ 127 319
+ 51 128
= 5579 5580
+ 142 8
+ 5 143
= 5582 5583
all 5584
spec 34 17 2225
spec 5585 51 5586
spec 5581 142 5587
+ 142 51
+ 17 5589
+ 282 51
+ 127 5591
= 5592 128
spec 5550 51 5551
refl 5590
law 5595
subst 5593 5589 5577 5594 5596
+ 5574 1
+ 127 2878
= 5598 5599
+ 142 5
+ 5601 1
= 5602 5582
all 5603
spec 23 17 2225
spec 5604 142 5605
spec 5600 51 5606
subst 5576 5590 5578 5597 5607
subst 5576 5578 5539 5588 5608
s 5538
= 1 5575
+ 5538 0
s 5612
+ 5574 0
s 5614
= 5615 208
add0 5538
law 5617
refl 5613
law 5619
subst 5616 5612 5538 5618 5620
addS 5538 0
law 5622
subst 5576 5613 5610 5621 5623
refl 5573
law 5625
subst 5611 5573 5610 5624 5626
= 5536 208
refl 5533
law 5629
subst 5628 148 5538 5552 5630
subst 5537 5610 5573 5627 5631
subst 5537 5573 5539 5609 5632
subst 5537 5539 5534 5572 5633
+ 810 606
= 184 5635
imp 5636 89
all 5637
imp 5638 89
imp 5639 1901
all 5640
all 5641
+ 606 282
s 5643
* 5644 5
s 5645
= 4735 5646
imp 5647 89
all 5648
imp 5649 89
* 1 5646
+ 5651 4733
= 17 5652
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
imp 5650 5657
imp 5658 89
imp 5659 89
imp 5642 5660
imp 5661 89
imp 5662 89
imp 262 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
+ 1885 777
= 184 5672
imp 5673 89
all 5674
imp 5675 89
imp 5676 4241
all 5677
all 5678
s 1962
* 5680 5
s 5681
= 752 5682
imp 5683 89
all 5684
imp 5685 89
* 1 5682
+ 5687 127
= 17 5688
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
imp 5686 5693
imp 5694 89
imp 5695 89
imp 5679 5696
imp 5697 89
imp 5698 89
imp 262 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
s 5672
= 184 5708
imp 5709 89
all 5710
imp 5711 89
imp 5712 4241
all 5713
all 5714
* 127 810
s 5716
+ 5717 1
s 5680
* 5719 5
s 5720
= 5718 5721
imp 5722 89
all 5723
imp 5724 89
* 1 5721
+ 5726 5716
= 17 5727
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
imp 5725 5732
imp 5733 89
imp 5734 89
imp 5715 5735
imp 5736 89
imp 5737 89
imp 262 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
imp 5707 5746
imp 880 4316
all 5748
all 5749
* 127 1885
s 5751
+ 5752 1
= 5753 889
imp 5754 89
all 5755
imp 5756 89
+ 894 5751
= 17 5758
imp 5759 89
all 5760
imp 5761 89
imp 5762 89
imp 5757 5763
imp 5764 89
imp 5765 89
imp 5750 5766
imp 5767 89
imp 5768 89
imp 262 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 4330 5777
all 5778
spec 917 282 2225
spec 5779 148 5780
spec 5747 341 5781
= 4915 5682
imp 5783 89
all 5784
imp 5785 89
+ 5687 4913
= 17 5787
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
imp 5786 5792
imp 5793 89
imp 5794 89
imp 5679 5795
imp 5796 89
imp 5797 89
imp 262 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 5346 5806
spec 5807 1 2225
mp 2448 5808 2225
mp 5671 5782 5809
subst 5532 5533 5534 5634 5810
subst 5459 5460 163 5502 5811
intro 5812
mp 3319 2225 2225
intro 5814
intro 5815
mp 3321 2225 5816
intro 5817
dne 5818
mp 3319 5813 5819
intro 5820
mp 2448 2225 2225
intro 5822
intro 5823
mp 3321 2225 5824
intro 5825
dne 5826
mp 2448 5821 5827
intro 5828
mp 3322 5829 2225
mp 5423 2225 5830
intro 5831
gen 5832
mp 3324 5383 5833
intro 5834
dne 5835
intro 5836
gen 5837
intro 5838
gen 5839
mp 5198 5318 5840
intro 5841
gen 5842
gen 5843
gen 5844
mp 2008 5157 5845
intro 5846
= 8 648
imp 5848 89
all 5849
imp 5850 89
imp 5851 1919
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
imp 927 5856
imp 1865 5857
all 5858
all 5859
imp 1928 5860
all 5861
imp 266 860
all 5863
all 5864
imp 5865 980
imp 5866 89
imp 5867 89
imp 262 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 1961 1916
all 5877
imp 5878 89
imp 1248 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 927 5884
imp 5876 5885
all 5886
all 5887
ind 1928
= 2 0
imp 5890 89
all 5891
imp 5892 89
imp 5209 1506
all 5894
imp 5895 89
imp 5893 5896
imp 5897 89
spec 5882 0 2225
spec 112 0 2225
mp 5893 2225 5900
subst 1916 51 1 5293 2225
intro 5902
gen 5903
mp 5895 5901 5904
intro 5905
mp 5898 5899 5906
intro 5907
intro 5908
= 70 51
imp 5910 89
all 5911
imp 5912 89
spec 947 5 2225
imp 5209 946
spec 993 17 2225
spec 5915 1 5916
mp 5876 5917 2225
subst 1042 1 51 5918 2225
mp 5913 5914 5919
mp 1117 5909 5920
intro 5921
intro 5922
gen 5923
gen 5924
mp 5888 5889 5925
imp 1006 1199
imp 5927 89
imp 5928 89
all 5929
spec 1235 5 2225
mp 1118 5931 2225
= 8 650
imp 5933 89
all 5934
imp 5935 89
imp 5936 4258
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
= 1363 127
imp 5942 89
all 5943
imp 455 2307
imp 2307 455
imp 5946 89
imp 5945 5947
spec 1244 1 2225
spec 1243 142 5949
mp 1006 5950 2225
mp 2585 5951 2225
mp 5945 2225 2225
intro 5953
intro 5954
mp 5948 5952 5955
intro 5956
dne 5957
= 184 2368
imp 5959 89
all 5960
imp 5961 89
imp 5962 1947
all 5963
all 5964
s 876
* 5966 5
s 5967
= 649 5968
imp 5969 89
all 5970
imp 5971 89
* 1 5968
+ 5973 142
= 17 5974
imp 5975 89
all 5976
imp 5977 89
imp 5978 89
imp 5972 5979
imp 5980 89
imp 5981 89
imp 5965 5982
imp 5983 89
imp 5984 89
imp 262 5985
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
= 184 2520
imp 5994 89
all 5995
imp 5996 89
imp 5997 1901
all 5998
all 5999
s 1830
* 6001 5
s 6002
= 752 6003
imp 6004 89
all 6005
imp 6006 89
* 1 6003
+ 6008 127
= 17 6009
imp 6010 89
all 6011
imp 6012 89
imp 6013 89
imp 6007 6014
imp 6015 89
imp 6016 89
imp 6000 6017
imp 6018 89
imp 6019 89
imp 262 6020
imp 6021 89
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
= 70 599
imp 6029 89
all 6030
imp 6031 89
imp 927 6032
imp 6028 6033
= 341 606
imp 6035 89
all 6036
imp 6037 89
imp 1042 6038
imp 4255 6039
all 6040
spec 1883 1 2225
spec 1882 142 6042
mp 1006 6043 2225
spec 6041 386 6044
spec 6034 5 6045
mp 5993 6046 2225
= 70 142
imp 6048 89
all 6049
imp 6050 89
imp 1877 927
imp 6051 6052
spec 1046 1 2225
spec 1045 17 6054
spec 6053 5 6055
mp 503 6056 2225
mp 345 6057 2225
mp 371 6047 6058
mp 455 5958 6059
subst 584 1 142 6060 2225
= 8 876
imp 6062 89
all 6063
imp 6064 89
imp 4330 2394
all 6066
imp 6067 89
imp 6065 6068
imp 6069 89
imp 6070 89
all 6071
imp 6072 89
imp 4506 89
all 6074
spec 4716 142 4717
= 8 1830
imp 6077 89
all 6078
imp 6079 89
= 599 1
imp 4386 6081
all 6082
imp 6083 89
imp 6080 6084
imp 6085 89
imp 6086 89
all 6087
imp 6088 89
imp 2519 4389
imp 6090 89
imp 6091 89
all 6092
= 8 777
imp 6094 89
all 6095
imp 6096 89
imp 5025 2288
all 6098
imp 6099 89
imp 6097 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
imp 1042 6105
imp 4561 6106
= 184 4300
imp 6108 89
all 6109
imp 6110 89
imp 6111 4372
all 6112
all 6113
s 1885
* 6115 5
s 6116
= 752 6117
imp 6118 89
all 6119
imp 6120 89
* 1 6117
+ 6122 127
= 17 6123
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
imp 6121 6128
imp 6129 89
imp 6130 89
imp 6114 6131
imp 6132 89
imp 6133 89
imp 262 6134
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
all 6140
imp 6141 89
= 8 810
imp 6143 89
all 6144
imp 6145 89
imp 5097 1916
all 6147
imp 6148 89
imp 6146 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
imp 927 6154
imp 6142 6155
all 6156
spec 6157 5 2225
spec 6107 1 6158
mp 4506 6159 2225
= 1363 142
imp 6161 89
all 6162
spec 343 1 2225
= 777 208
imp 6165 89
all 6166
= 606 0
imp 6168 89
spec 213 606 2225
= 0 606
= 319 777
imp 6172 89
all 6173
imp 6174 89
imp 332 2619
spec 204 0 2225
spec 6176 606 6177
= 247 777
imp 6179 89
all 6180
imp 6181 89
spec 3174 606 3179
mp 3172 6183 3181
= 59 810
imp 6185 89
all 6186
imp 6187 89
= 1 777
imp 999 6189
imp 6188 6190
all 6191
imp 6192 89
imp 6182 6193
mp 6182 2225 2225
intro 6195
intro 6196
mp 6194 2225 6197
intro 6198
dne 6199
mp 6182 6184 6200
mp 6175 6178 6201
refl 606
law 6203
subst 6189 606 0 2225 6204
mp 6171 6202 6205
intro 6206
mp 6169 6170 6207
= 163 17
* 163 208
= 6210 235
* 161 208
* 127 208
= 6212 6213
= 161 127
imp 6214 6215
* 1970 208
= 6217 236
= 1970 5
imp 6218 6219
all 6220
spec 244 163 2225
spec 6221 17 6222
spec 6216 1 6223
* 161 1
= 6225 341
* 161 810
= 6227 1
* 4954 5
* 17 777
* 810 142
* 6231 17
= 6232 1
= 3674 1
s 4300
= 184 6235
imp 6236 89
all 6237
imp 6238 89
imp 6239 4372
all 6240
all 6241
s 6115
* 6243 5
s 6244
= 2369 6245
imp 6246 89
all 6247
imp 6248 89
* 1 6245
+ 6250 777
= 17 6251
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
imp 6249 6256
imp 6257 89
imp 6258 89
imp 6242 6259
imp 6260 89
imp 6261 89
imp 262 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
= 2131 6117
imp 6271 89
all 6272
imp 6273 89
+ 6122 282
= 17 6275
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
imp 6274 6280
imp 6281 89
imp 6282 89
imp 6114 6283
imp 6284 89
imp 6285 89
imp 262 6286
imp 6287 89
imp 6288 89
all 6289
imp 6290 89
imp 6291 89
all 6292
imp 6293 89
= 184 4356
imp 6295 89
all 6296
imp 6297 89
imp 6298 4632
all 6299
all 6300
s 4225
* 6302 5
s 6303
= 2183 6304
imp 6305 89
all 6306
imp 6307 89
* 1 6304
+ 6309 599
= 17 6310
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
imp 6308 6315
imp 6316 89
imp 6317 89
imp 6301 6318
imp 6319 89
imp 6320 89
imp 262 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
s 4356
= 184 6330
imp 6331 89
all 6332
imp 6333 89
imp 6334 4632
all 6335
all 6336
s 6302
* 6338 5
s 6339
= 752 6340
imp 6341 89
all 6342
imp 6343 89
* 1 6340
+ 6345 127
= 17 6346
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
imp 6344 6351
imp 6352 89
imp 6353 89
imp 6337 6354
imp 6355 89
imp 6356 89
imp 262 6357
imp 6358 89
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
all 6363
imp 6364 89
= 1 5716
imp 6365 6366
imp 6329 6367
= 184 4616
imp 6369 89
all 6370
imp 6371 89
imp 6372 5083
all 6373
all 6374
* 6235 5
s 6376
= 649 6377
imp 6378 89
all 6379
imp 6380 89
* 1 6377
+ 6382 142
= 17 6383
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
imp 6381 6388
imp 6389 89
imp 6390 89
imp 6375 6391
imp 6392 89
imp 6393 89
imp 262 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
s 4616
= 184 6403
imp 6404 89
all 6405
imp 6406 89
imp 6407 5083
all 6408
all 6409
s 6235
* 6411 5
s 6412
= 752 6413
imp 6414 89
all 6415
imp 6416 89
* 1 6413
+ 6418 127
= 17 6419
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
imp 6417 6424
imp 6425 89
imp 6426 89
imp 6410 6427
imp 6428 89
imp 6429 89
imp 262 6430
imp 6431 89
imp 6432 89
all 6433
imp 6434 89
imp 6435 89
all 6436
imp 6437 89
= 1 1886
imp 6438 6439
imp 6402 6440
all 6441
v n16
* 5 6443
s 6444
+ 6445 1
= 6446 288
imp 6447 89
all 6448
imp 6449 89
+ 293 6444
= 142 6451
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
imp 6450 6456
imp 6457 89
imp 281 6458
imp 1741 6459
all 6460
all 6461
imp 6462 1812
imp 6463 89
imp 6464 89
imp 262 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
imp 1834 6459
all 6474
all 6475
imp 6476 1854
imp 6477 89
imp 6478 89
imp 262 6479
imp 6480 89
imp 6481 89
all 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
= 1 4226
imp 6487 6488
imp 6473 6489
all 6490
all 6491
spec 1872 777 2225
spec 6492 606 6493
spec 6442 17 6494
spec 6368 282 6495
mp 6294 6496 2225
mp 6270 6497 2225
subst 6234 282 6230 6498 2225
* 1 17
= 6232 6500
refl 6229
law 6502
subst 6501 4954 599 2225 6503
subst 6233 3661 6230 6499 6504
* 127 777
* 5 6506
= 1 6232
* 6506 5
* 142 810
* 6510 17
= 6511 1
* 127 1742
* 17 810
* 142 6514
= 6515 1
* 1866 777
* 1626 1
* 17 1396
= 6518 6519
* 163 1
* 127 59
= 6521 6522
all 6523
spec 86 5 2225
spec 6524 127 6525
spec 6520 777 6526
* 163 777
* 1 810
= 6227 6529
spec 3393 5 3394
refl 6528
law 6532
subst 6530 163 1866 6531 6533
= 1 6227
* 142 70
= 6225 6536
spec 5492 5 5493
spec 6537 777 6538
subst 6535 6528 6513 6539 6533
subst 6516 6528 6517 6534 6540
subst 6516 6517 6507 6527 6541
* 777 5
* 127 6543
* 810 17
* 142 6545
= 6546 1396
* 810 1
= 6548 6529
spec 66 777 2225
spec 6549 5 6550
refl 6544
law 6552
subst 6547 6543 1742 6551 6553
* 6510 1
* 142 6548
= 6555 6556
spec 5492 777 5493
spec 6557 5 6558
subst 6512 6544 6513 6554 6559
subst 6512 6513 6507 6542 6560
spec 6549 127 6550
subst 6501 4954 6506 6562 6503
subst 6233 6509 6507 6561 6563
subst 6508 6229 6507 6564 6503
subst 6228 6517 6507 6527 6534
subst 6228 6507 6229 6565 6566
subst 6228 6229 6230 6505 6567
subst 6226 777 208 2225 6568
mp 6211 6224 6569
mp 6209 2225 6570
intro 6571
gen 6572
mp 6167 6208 6573
intro 6574
dne 6575
mp 924 6164 6576
intro 6577
mp 345 2225 6578
intro 6579
gen 6580
mp 6163 2225 6581
intro 6582
dne 6583
mp 927 6160 6584
= 8 2368
imp 6586 89
all 6587
imp 6588 89
= 606 1
imp 5025 6590
all 6591
imp 6592 89
imp 6589 6593
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
= 7 1830
imp 6599 89
all 6600
imp 6601 89
imp 880 4372
all 6603
all 6604
imp 6605 1726
imp 6606 89
imp 6607 89
imp 262 6608
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
imp 6616 6081
all 6617
imp 6618 89
imp 6602 6619
imp 6620 89
spec 6596 208 2225
spec 190 1 2225
spec 189 599 6623
mp 2519 6624 2225
mp 6602 2225 6625
imp 4660 89
all 6627
imp 5097 89
all 6629
imp 6630 89
spec 922 777 2225
spec 6631 5 6632
= 606 5
= 777 1
* 1885 282
= 6636 1
* 1885 5
= 6638 1
imp 1834 4632
all 6640
all 6641
= 649 1840
imp 6643 89
all 6644
imp 6645 89
+ 1845 142
= 17 6647
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
imp 6646 6652
imp 6653 89
imp 6654 89
imp 6642 6655
imp 6656 89
imp 6657 89
imp 262 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
imp 2012 5083
all 6667
all 6668
imp 6669 2031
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
imp 5962 5083
all 6681
all 6682
= 752 5968
imp 6684 89
all 6685
imp 6686 89
+ 5973 127
= 17 6688
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
imp 6687 6693
imp 6694 89
imp 6695 89
imp 6683 6696
imp 6697 89
imp 6698 89
imp 262 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
imp 6707 6439
imp 6680 6708
imp 4269 6459
all 6710
all 6711
imp 6712 4585
imp 6713 89
imp 6714 89
imp 262 6715
imp 6716 89
imp 6717 89
all 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 5997 6459
all 6724
all 6725
imp 6726 6017
imp 6727 89
imp 6728 89
imp 262 6729
imp 6730 89
imp 6731 89
all 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
imp 6737 6488
imp 6723 6738
all 6739
v n17
* 5 6741
s 6742
+ 6743 1
= 6744 288
imp 6745 89
all 6746
imp 6747 89
+ 293 6742
= 142 6749
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
imp 6748 6754
imp 6755 89
imp 281 6756
imp 1741 6757
all 6758
all 6759
imp 6760 1812
imp 6761 89
imp 6762 89
imp 262 6763
imp 6764 89
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 1834 6757
all 6772
all 6773
imp 6774 1854
imp 6775 89
imp 6776 89
imp 262 6777
imp 6778 89
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
all 6783
imp 6784 89
= 1 4301
imp 6785 6786
imp 6771 6787
all 6788
all 6789
spec 1872 810 2225
spec 6790 17 6791
spec 6740 1 6792
spec 6709 5 6793
mp 4660 6794 2225
mp 6666 6795 2225
subst 1203 5 6529 6796 3906
* 1885 1
* 1 1885
= 6798 6799
spec 66 810 2225
spec 6800 1 6801
subst 6639 6529 5 6797 6802
= 6636 6798
imp 6669 2409
imp 6805 89
imp 6806 89
imp 262 6807
imp 6808 89
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
all 6813
imp 6814 89
imp 6815 2394
spec 6816 1 2225
mp 4660 6817 2225
refl 6231
law 6819
subst 6804 142 1 6818 6820
subst 6637 6548 5 6803 6821
= 1 6636
subst 6823 6231 606 2225 6820
subst 6635 6231 5 6822 6824
mp 6634 2225 6825
intro 6826
gen 6827
mp 6628 6633 6828
intro 6829
dne 6830
intro 6831
gen 6832
mp 6618 6626 6833
intro 6834
mp 6621 6622 6835
intro 6836
intro 6837
mp 4388 2225 2225
intro 6839
intro 6840
mp 6090 2225 6841
intro 6842
dne 6843
mp 4388 6838 6844
intro 6845
mp 2519 2225 2225
intro 6847
intro 6848
mp 6090 2225 6849
intro 6850
dne 6851
mp 2519 6846 6852
intro 6853
mp 6091 6854 2225
mp 6598 2225 6855
intro 6856
gen 6857
mp 6093 6585 6858
intro 6859
dne 6860
mp 6089 2225 6861
intro 6862
gen 6863
mp 6075 6076 6864
intro 6865
dne 6866
mp 6073 2225 6867
intro 6868
gen 6869
mp 5944 6061 6870
intro 6871
dne 6872
intro 6873
mp 503 2225 2225
intro 6875
intro 6876
mp 5927 2225 6877
intro 6878
dne 6879
mp 503 6874 6880
intro 6881
mp 1006 2225 2225
intro 6883
intro 6884
mp 5927 2225 6885
intro 6886
dne 6887
mp 1006 6882 6888
intro 6889
mp 5928 6890 2225
mp 5941 2225 6891
intro 6892
gen 6893
mp 5930 5932 6894
intro 6895
dne 6896
mp 5856 2225 6897
intro 6898
= 2 386
imp 6900 89
all 6901
imp 6902 89
imp 2667 1506
all 6904
imp 6905 89
imp 6903 6906
imp 6907 89
spec 5854 0 2225
spec 112 183 2225
mp 6903 2225 6910
imp 266 1901
all 6912
all 6913
imp 6914 980
imp 6915 89
imp 6916 89
imp 262 6917
imp 6918 89
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
all 6923
imp 6924 89
imp 6925 946
spec 993 142 2225
spec 6926 1 6927
mp 2667 6928 2225
subst 1000 1 51 6929 3288
subst 1916 51 1 6930 2225
intro 6931
gen 6932
mp 6905 6911 6933
intro 6934
mp 6908 6909 6935
intro 6936
mp 5856 2225 6937
intro 6938
mp 1118 6899 6939
intro 6940
dne 6941
intro 6942
intro 6943
gen 6944
gen 6945
intro 6946
gen 6947
mp 5862 5926 6948
intro 6949
gen 6950
mp 1931 5847 6951
intro 6952
imp 1737 1878
all 6954
imp 1880 6955
all 6956
imp 1042 345
imp 991 6958
all 6959
ind 1880
= 247 51
imp 6962 89
all 6963
imp 6964 89
spec 196 51 2225
subst 998 17 51 2225 3037
mp 6965 6966 6967
intro 6968
= 341 51
imp 6970 89
all 6971
imp 6972 89
spec 947 17 2225
imp 5876 946
spec 993 5 2225
spec 6975 1 6976
mp 991 6977 2225
subst 1877 1 51 6978 2225
mp 6973 6974 6979
mp 3023 6969 6980
intro 6981
dne 6982
intro 6983
intro 6984
gen 6985
mp 6960 6961 6986
imp 6163 89
imp 6988 89
imp 2343 89
= 1363 3471
imp 6991 89
all 6992
imp 6993 89
imp 6990 6988
imp 6994 6995
imp 6995 6994
imp 6997 89
imp 6996 6998
* 599 1
= 7000 69
imp 7001 89
all 7002
imp 7003 89
= 7000 17
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
= 7000 5
imp 7010 89
all 7011
imp 7012 89
imp 7009 7013
imp 7004 7014
imp 7014 7004
imp 7016 89
imp 7015 7017
imp 7018 89
imp 2603 7019
= 247 606
imp 7021 89
all 7022
imp 7023 89
= 59 777
imp 7025 89
all 7026
imp 7027 89
= 1 606
imp 999 7029
imp 7028 7030
all 7031
imp 7032 89
imp 7024 7033
imp 7034 89
* 606 1
= 7036 69
imp 7037 89
all 7038
imp 7039 89
= 7036 17
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
= 7036 5
imp 7046 89
all 7047
imp 7048 89
imp 7045 7049
imp 7040 7050
imp 7050 7040
imp 7052 89
imp 7051 7053
imp 7054 89
imp 7035 7055
all 7056
spec 1712 142 2225
spec 7057 1 7058
spec 7020 127 7059
mp 2585 7060 2225
mp 6996 2225 2225
intro 7062
intro 7063
mp 6999 7061 7064
intro 7065
dne 7066
imp 1837 6655
imp 7068 89
imp 7069 89
imp 262 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
all 7076
imp 7077 89
imp 5965 6696
imp 7079 89
imp 7080 89
imp 262 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
= 1 3471
imp 7089 7090
imp 2042 7091
imp 4272 4585
imp 7093 89
imp 7094 89
imp 262 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
= 1 283
imp 6028 7104
imp 7103 7105
all 7106
imp 1834 4241
all 7108
all 7109
imp 7110 1854
imp 7111 89
imp 7112 89
imp 262 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
all 7119
imp 7120 89
= 1 949
imp 7121 7122
imp 4472 7123
all 7124
all 7125
spec 1872 127 2225
spec 7126 17 7127
spec 7107 1 7128
spec 7092 5 7129
mp 1787 7130 2225
mp 7078 7131 2225
subst 7013 5 1788 7132 2225
mp 6994 7067 7133
= 7000 282
imp 7135 89
all 7136
imp 7137 89
imp 7013 7138
imp 2420 7139
spec 7140 1 2225
mp 1787 7141 2225
mp 2343 7142 2225
mp 6988 2225 7143
intro 7144
mp 6990 7134 7145
mp 6988 2225 7146
intro 7147
mp 6988 2225 2225
intro 7149
mp 6989 7148 7150
intro 7151
dne 7152
mp 6988 2225 7153
intro 7154
gen 7155
mp 4223 4224 7156
intro 7157
dne 7158
intro 7159
intro 7160
gen 7161
intro 7162
gen 7163
mp 6957 6987 7164
intro 7165
gen 7166
gen 7167
mp 1884 6953 7168
intro 7169
* 142 599
s 7171
+ 7172 1
= 7173 1840
imp 7174 89
all 7175
imp 7176 89
+ 1845 7171
= 17 7178
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
imp 7177 7183
imp 7184 89
imp 7185 89
imp 1837 7186
imp 7187 89
imp 7188 89
imp 262 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
all 7195
imp 7196 89
imp 7089 119
imp 5993 7198
= 649 6003
imp 7200 89
all 7201
imp 7202 89
+ 6008 142
= 17 7204
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
imp 7203 7209
imp 7210 89
imp 7211 89
imp 6000 7212
imp 7213 89
imp 7214 89
imp 262 7215
imp 7216 89
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
all 7221
imp 7222 89
imp 6028 119
imp 7223 7224
all 7225
imp 4355 119
imp 4472 7227
all 7228
all 7229
spec 1828 127 2225
spec 7230 183 7231
spec 7226 1 7232
spec 7199 1866 7233
mp 1865 7234 2225
* 127 606
s 7236
+ 7237 1
= 7238 5968
imp 7239 89
all 7240
imp 7241 89
+ 5973 7236
= 17 7243
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
imp 7242 7248
imp 7249 89
imp 7250 89
imp 5965 7251
imp 7252 89
imp 7253 89
imp 262 7254
imp 7255 89
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
all 7260
imp 7261 89
imp 2420 7262
imp 880 1901
all 7264
all 7265
s 6506
+ 7267 1
= 7268 889
imp 7269 89
all 7270
imp 7271 89
+ 894 6506
= 17 7273
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
imp 7272 7278
imp 7279 89
imp 7280 89
imp 7266 7281
imp 7282 89
imp 7283 89
imp 262 7284
imp 7285 89
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
all 7290
imp 7291 89
imp 1915 7292
all 7293
spec 917 127 2225
spec 7294 17 7295
spec 7263 5 7296
mp 1823 7297 2225
mp 7197 7235 7298
intro 7299
intro 7300
gen 7301
gen 7302
gen 7303
gen 7304
mp 1873 7170 7305
intro 7306
imp 1865 119
imp 7078 7308
all 7309
all 7310
imp 1827 7311
all 7312
= 649 249
imp 7314 89
all 7315
imp 7316 89
+ 254 142
= 17 7318
imp 7319 89
all 7320
imp 7321 89
imp 7322 89
imp 7317 7323
imp 7324 89
imp 7325 89
imp 5865 7326
imp 7327 89
imp 7328 89
imp 262 7329
imp 7330 89
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
all 7335
imp 7336 89
imp 5876 119
imp 7337 7338
all 7339
all 7340
ind 1827
subst 1000 1 51 5918 3288
spec 5915 5 5916
mp 7337 7344 2225
subst 1506 51 1 7343 7345
intro 7346
intro 7347
gen 7348
gen 7349
mp 7341 7342 7350
= 17 3295
imp 7352 89
imp 2420 7353
imp 7354 89
imp 7355 89
all 7356
imp 4299 3320
imp 7358 89
imp 7359 89
all 7360
imp 7361 89
imp 7089 7362
imp 7266 1726
imp 7364 89
imp 7365 89
imp 262 7366
imp 7367 89
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
all 7372
imp 7373 89
imp 4355 5349
imp 7375 89
imp 7376 89
all 7377
imp 7378 89
imp 7374 7379
all 7380
spec 1798 127 2225
spec 7381 17 7382
spec 7363 5 7383
mp 7078 7384 2225
= 17 3318
imp 7386 89
imp 4299 7387
imp 7388 89
imp 7389 89
all 7390
imp 4506 5349
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
imp 6028 7396
spec 5379 127 5380
spec 7397 5 7398
mp 5993 7399 2225
= 127 17
* 17 599
= 7402 1
mp 7386 2225 2225
intro 7404
intro 7405
mp 7388 2225 7406
intro 7407
dne 7408
subst 1276 17 3318 7409 3040
= 7402 5347
= 2131 4481
imp 7412 89
all 7413
imp 7414 89
+ 4486 282
= 17 7416
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
imp 7415 7421
imp 7422 89
imp 7423 89
imp 4479 7424
imp 7425 89
imp 7426 89
imp 262 7427
imp 7428 89
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
all 7433
imp 7434 89
imp 4506 1506
imp 7435 7436
imp 4534 4819
imp 7438 89
imp 7439 89
imp 262 7440
imp 7441 89
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 4561 119
imp 7448 7449
all 7450
spec 7451 5 2225
spec 7437 1 7452
= 127 283
imp 7454 89
imp 7103 7455
mp 7103 2225 2225
intro 7457
intro 7458
mp 7456 2225 7459
intro 7460
dne 7461
mp 7103 7453 7462
mp 4299 2225 2225
intro 7464
intro 7465
mp 7388 2225 7466
intro 7467
dne 7468
mp 4299 7463 7469
refl 283
law 7471
subst 7411 5 1 7470 7472
subst 7403 3318 17 7410 7473
mp 7454 2225 2225
intro 7475
intro 7476
mp 7456 2225 7477
intro 7478
dne 7479
subst 2288 283 17 7474 7480
mp 7401 2225 7481
intro 7482
gen 7483
mp 7391 7400 7484
intro 7485
dne 7486
mp 37 2225 7487
intro 7488
gen 7489
mp 7357 7385 7490
intro 7491
dne 7492
intro 7493
intro 7494
gen 7495
gen 7496
intro 7497
gen 7498
mp 7313 7351 7499
gen 7500
mp 1829 7307 7501
intro 7502
imp 7357 89
= 127 3318
imp 7505 89
imp 4299 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
* 650 17
s 7512
= 7 7513
imp 7514 89
all 7515
imp 7516 89
* 1 7513
+ 7518 5
= 127 7519
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
imp 7517 7524
imp 7525 89
imp 7526 89
all 7527
= 282 274
imp 7529 89
all 7530
imp 7531 89
imp 7532 89
imp 272 7533
imp 7534 89
imp 7535 89
all 7536
imp 7537 89
all 7538
spec 423 5 2225
spec 7539 1 7540
spec 421 127 7541
= 142 5347
imp 7543 89
imp 4506 7544
imp 7545 89
imp 7546 89
all 7547
imp 7548 89
spec 7547 1 2225
= 142 255
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
imp 253 7555
imp 7556 89
= 599 274
imp 7558 89
all 7559
imp 7560 89
imp 7561 89
imp 272 7562
imp 7563 89
= 599 1939
imp 7565 89
all 7566
imp 7567 89
imp 7568 89
imp 1938 7569
imp 7570 89
imp 7564 7571
imp 2012 7572
all 7573
all 7574
= 184 2017
imp 7576 89
all 7577
imp 7578 89
+ 2022 17
= 142 7580
imp 7581 89
all 7582
imp 7583 89
imp 7584 89
imp 7579 7585
imp 7586 89
imp 7587 89
imp 7575 7588
imp 7589 89
imp 7590 89
imp 7557 7591
imp 7592 89
imp 7593 89
all 7594
imp 7595 89
spec 4297 17 2225
s 3079
= 247 7598
imp 7599 89
all 7600
imp 7601 89
* 1 7598
+ 7603 51
= 127 7604
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
imp 7602 7609
imp 7610 89
* 286 142
s 7612
= 1744 7613
imp 7614 89
all 7615
imp 7616 89
* 1 7613
+ 7618 1742
= 282 7619
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
imp 7617 7624
imp 7625 89
imp 834 7626
imp 1741 7627
all 7628
all 7629
imp 7630 7527
imp 7631 89
imp 7632 89
imp 7611 7633
imp 7634 89
spec 7594 5 2225
mp 7611 2225 2225
= 752 2368
imp 7638 89
all 7639
imp 7640 89
= 7 471
imp 7642 89
all 7643
imp 7644 89
* 1 471
+ 7646 5
= 599 7647
imp 7648 89
all 7649
imp 7650 89
imp 7651 89
imp 7645 7652
imp 7653 89
* 1098 282
s 7655
= 1934 7656
imp 7657 89
all 7658
imp 7659 89
* 1 7656
+ 7661 1932
= 599 7662
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
imp 7660 7667
imp 7668 89
imp 7654 7669
imp 7641 7670
* 286 599
s 7672
= 1888 7673
imp 7674 89
all 7675
imp 7676 89
* 1 7673
+ 7678 1886
= 606 7679
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
imp 7677 7684
imp 7685 89
imp 615 7686
imp 5997 7687
all 7688
spec 7689 5 2225
spec 7671 1 7690
= 3669 1830
imp 7692 89
all 7693
imp 7694 89
= 752 777
imp 7696 89
all 7697
imp 7698 89
+ 777 1
= 7700 5
imp 7701 89
all 7702
imp 7703 89
= 752 5
imp 7705 89
all 7706
imp 7707 89
imp 7704 7708
imp 7699 7709
= 649 17
imp 7711 89
all 7712
imp 7713 89
= 649 5
imp 7715 89
all 7716
imp 7717 89
imp 123 7718
imp 7714 7719
all 7720
spec 140 6 2225
spec 7721 599 7722
spec 7710 876 7723
mp 1741 7724 2225
spec 117 599 2225
mp 7695 7725 7726
mp 1834 7691 7727
mp 834 7728 2225
intro 7729
intro 7730
gen 7731
gen 7732
mp 7630 2225 7733
mp 7526 7734 2225
intro 7735
mp 7632 7637 7736
intro 7737
mp 7635 7636 7738
intro 7739
mp 7596 7597 7740
intro 7741
mp 4299 2225 7742
* 1838 17
s 7744
= 951 7745
imp 7746 89
all 7747
imp 7748 89
* 1 7745
+ 7750 949
= 127 7751
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
imp 7749 7756
imp 7757 89
= 649 7745
imp 7759 89
all 7760
imp 7761 89
+ 7750 142
= 127 7763
imp 7764 89
all 7765
imp 7766 89
imp 7767 89
imp 7762 7768
imp 7769 89
* 5966 127
s 7771
= 2131 7772
imp 7773 89
all 7774
imp 7775 89
* 1 7772
+ 7777 282
= 142 7778
imp 7779 89
all 7780
imp 7781 89
imp 7782 89
imp 7776 7783
imp 7784 89
= 7 7772
imp 7786 89
all 7787
imp 7788 89
+ 7777 5
= 142 7790
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
imp 7789 7795
imp 7796 89
imp 7797 2288
imp 7785 7798
* 6001 142
s 7800
= 184 7801
imp 7802 89
all 7803
imp 7804 89
* 1 7801
+ 7806 17
= 282 7807
imp 7808 89
all 7809
imp 7810 89
imp 7811 89
imp 7805 7812
imp 7813 89
= 7 7801
imp 7815 89
all 7816
imp 7817 89
+ 7806 5
= 282 7819
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
imp 7818 7824
imp 7825 89
imp 7826 119
imp 7814 7827
all 7828
= 184 471
imp 7830 89
all 7831
imp 7832 89
+ 7646 17
= 599 7834
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
imp 7833 7839
imp 7840 89
imp 7654 119
imp 7841 7842
all 7843
all 7844
= 606 549
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
imp 547 7850
imp 7851 89
= 606 704
imp 7853 89
all 7854
imp 7855 89
imp 7856 89
imp 703 7857
imp 7858 89
imp 7859 119
imp 7852 7860
all 7861
all 7862
all 7863
spec 717 17 2225
spec 7864 5 7865
spec 7845 648 7866
spec 7829 127 7867
spec 7799 3318 7868
mp 7770 7869 2225
= 2131 650
imp 7871 89
all 7872
imp 7873 89
= 2183 876
imp 7875 89
all 7876
imp 7877 89
* 876 127
s 7879
= 7 7880
imp 7881 89
all 7882
imp 7883 89
* 1 7880
+ 7885 5
= 142 7886
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
imp 7884 7891
imp 7892 89
= 847 7772
imp 7894 89
all 7895
imp 7896 89
+ 7777 845
= 142 7898
imp 7899 89
all 7900
imp 7901 89
imp 7902 89
imp 7897 7903
imp 7904 89
imp 7893 7905
imp 7878 7906
imp 1834 7627
all 7908
spec 7909 142 2225
spec 7907 1 7910
spec 107 648 2225
mp 7874 7911 7912
mp 7526 7913 2225
mp 7758 7870 7914
mp 7505 7743 7915
intro 7916
mp 7508 7550 7917
intro 7918
mp 7549 2225 7919
intro 7920
gen 7921
mp 7528 7542 7922
intro 7923
dne 7924
intro 7925
mp 1725 2225 2225
intro 7927
intro 7928
mp 1727 2225 7929
intro 7930
dne 7931
mp 1725 7926 7932
intro 7933
mp 883 2225 2225
intro 7935
intro 7936
mp 1727 2225 7937
intro 7938
dne 7939
mp 883 7934 7940
intro 7941
mp 1728 2225 2225
intro 7943
intro 7944
mp 1730 2225 7945
intro 7946
dne 7947
mp 1728 7942 7948
intro 7949
mp 262 2225 2225
intro 7951
intro 7952
mp 1730 2225 7953
intro 7954
dne 7955
mp 262 7950 7956
intro 7957
mp 1731 7958 2225
mp 7511 2225 7959
intro 7960
gen 7961
mp 1733 2225 7962
intro 7963
dne 7964
mp 7504 2225 7965
intro 7966
gen 7967
mp 1736 2225 7968
intro 7969
dne 7970
intro 7971
gen 7972
gen 7973
gen 7974
mp 1799 7503 7975
intro 7976
imp 349 1042
imp 1042 349
imp 7979 89
imp 7978 7980
imp 584 1665
all 7982
imp 455 946
imp 371 7984
all 7985
= 59 161
imp 7987 89
all 7988
imp 7989 89
imp 7990 371
imp 371 7990
imp 7992 89
imp 7991 7993
imp 7994 89
imp 7986 7995
all 7996
spec 1691 5 2225
spec 7997 1 7998
spec 1689 17 7999
mp 2310 2225 2225
intro 8001
intro 8002
mp 2312 2225 8003
intro 8004
dne 8005
spec 2309 1 8006
mp 584 8007 2225
mp 999 8008 2225
subst 584 1 127 8009 2225
mp 1421 2225 8010
intro 8011
dne 8012
intro 8013
intro 8014
gen 8015
mp 7983 8000 8016
mp 7978 2225 2225
intro 8018
intro 8019
mp 7981 8017 8020
intro 8021
dne 8022
mp 349 8023 2225
intro 8024
intro 8025
mp 1705 2225 8026
= 70 6500
spec 66 5 2225
spec 8028 1 8029
subst 5289 59 64 8030 5297
= 1396 17
imp 8032 89
all 8033
imp 8034 89
= 1396 69
imp 8036 89
all 8037
imp 8038 89
imp 8035 8039
= 1363 17
imp 8041 89
all 8042
imp 8043 89
= 1363 69
imp 8045 89
all 8046
imp 8047 89
imp 8044 8048
all 8049
spec 352 17 2225
spec 8050 1 8051
spec 8040 5 8052
mp 1703 2225 2225
mp 1042 8053 8054
subst 1877 64 59 8031 8055
mp 349 2225 8056
intro 8057
= 1396 163
imp 8059 89
all 8060
imp 8061 89
imp 1421 8062
spec 8050 5 8051
spec 8063 1 8064
mp 345 8065 2225
mp 349 2225 8066
intro 8067
mp 1703 8058 8068
intro 8069
dne 8070
intro 8071
mp 1706 8027 8072
intro 8073
intro 8074
gen 8075
gen 8076
gen 8077
mp 1713 7977 8078
intro 8079
imp 1635 371
imp 371 1635
imp 8082 89
imp 8081 8083
= 59 4185
imp 8085 89
all 8086
imp 8087 89
imp 8088 503
imp 503 8088
imp 8090 89
imp 8089 8091
imp 8092 89
imp 7986 8093
imp 7990 584
imp 584 7990
imp 8096 89
imp 8095 8097
imp 8098 89
imp 1667 8099
all 8100
spec 1679 5 2225
spec 8101 17 8102
spec 8094 1 8103
mp 1683 8104 2225
mp 8081 2225 2225
intro 8106
intro 8107
mp 8084 8105 8108
intro 8109
dne 8110
* 5 17
= 341 1788
spec 66 17 2225
spec 8113 5 8114
subst 927 69 8112 8115 2225
mp 1635 8111 8116
intro 8117
mp 1684 2225 8118
= 1 436
subst 8120 69 8112 8115 3011
= 70 127
imp 8122 89
all 8123
imp 8124 89
= 70 163
imp 8126 89
all 8127
imp 8128 89
imp 8125 8129
spec 352 1 2225
spec 351 5 8131
spec 8130 17 8132
mp 371 8133 2225
subst 927 8112 69 8121 8134
intro 8135
mp 1685 8119 8136
intro 8137
intro 8138
gen 8139
gen 8140
gen 8141
mp 1692 8080 8142
intro 8143
= 59 163
imp 8145 89
all 8146
imp 8147 89
imp 503 945
imp 371 8149
all 8150
imp 8151 89
imp 1652 8152
imp 8153 89
imp 8154 89
imp 97 8155
imp 8156 89
= 55 127
imp 8158 89
all 8159
imp 8160 89
imp 584 945
imp 503 8162
all 8163
imp 8164 89
imp 8161 8165
imp 8166 89
imp 8167 89
imp 1652 8168
imp 8169 89
= 59 1490
imp 8171 89
all 8172
imp 8173 89
= 59 2903
imp 8175 89
all 8176
imp 8177 89
imp 8174 8178
imp 7990 8179
imp 8170 8180
= 55 142
imp 8182 89
all 8183
imp 8184 89
imp 455 945
imp 584 8186
all 8187
imp 8188 89
imp 8185 8189
imp 8190 89
imp 8191 89
imp 8161 8192
imp 8193 89
= 59 2915
imp 8195 89
all 8196
imp 8197 89
imp 1630 8198
imp 1635 8199
imp 8194 8200
all 8201
imp 1611 584
imp 455 8203
all 8204
imp 8205 89
imp 1603 8206
imp 8207 89
imp 8208 89
imp 1607 8209
imp 8210 89
imp 1625 1635
imp 1630 8212
imp 8211 8213
all 8214
all 8215
spec 1642 1 2225
spec 1641 5 8217
spec 8216 51 8218
spec 8202 17 8219
spec 8181 1 8220
spec 1663 1 2225
spec 1662 5 8222
mp 1667 8223 2225
mp 8157 8221 8224
= 6500 70
spec 8146 17 2225
= 1 163
spec 8113 1 8114
refl 70
law 8230
subst 8228 70 6500 8229 8231
mp 8226 8227 8232
intro 8233
mp 8148 8225 8234
mp 1671 8235 2225
subst 927 2915 17 2923 8236
intro 8237
mp 1672 2225 8238
= 70 1394
imp 8240 89
all 8241
imp 8242 89
imp 6051 8243
spec 351 17 8131
spec 8244 5 8245
mp 503 8246 2225
intro 8247
mp 1673 8239 8248
intro 8249
intro 8250
gen 8251
gen 8252
gen 8253
mp 1680 8144 8254
intro 8255
spec 97 5 2225
mp 1652 2225 8257
spec 97 1 2225
mp 97 2225 8259
spec 1644 1 2225
spec 1238 51 8261
spec 7982 1 2225
mp 503 8263 2225
mp 371 8264 2225
mp 946 8262 8265
intro 8266
intro 8267
gen 8268
mp 1655 8260 8269
intro 8270
mp 1658 8258 8271
intro 8272
intro 8273
gen 8274
gen 8275
mp 1664 8256 8276
intro 8277
spec 92 5 2225
subst 1042 5 1 2225 8279
intro 8280
gen 8281
gen 8282
mp 1645 8278 8283
intro 8284
* 127 599
= 59 8286
imp 8287 89
all 8288
imp 8289 89
= 59 884
imp 8291 89
all 8292
imp 8293 89
* 142 606
= 59 8295
imp 8296 89
all 8297
imp 8298 89
= 59 7171
imp 8300 89
all 8301
imp 8302 89
imp 8303 371
imp 8299 8304
all 8305
imp 8306 89
imp 8294 8307
imp 8308 89
imp 8309 89
imp 8290 8310
imp 8311 89
imp 8312 89
all 8313
* 282 777
= 59 8315
imp 8316 89
all 8317
imp 8318 89
imp 8319 1313
all 8320
imp 8321 89
imp 371 8322
imp 8323 89
imp 8324 89
imp 8299 8325
imp 8326 89
imp 8327 89
all 8328
imp 8329 89
spec 1583 3471 2225
spec 8330 1866 8331
= 70 4185
imp 8333 89
all 8334
imp 8335 89
= 341 884
imp 8337 89
all 8338
imp 8339 89
= 341 8286
imp 8341 89
all 8342
imp 8343 89
mp 8309 2225 2225
intro 8345
intro 8346
mp 8311 2225 8347
intro 8348
dne 8349
mp 8306 2225 2225
intro 8351
intro 8352
mp 8308 8350 8353
intro 8354
dne 8355
spec 8305 17 8356
= 1621 1621
spec 8342 282 2225
refl 1621
law 8360
mp 8358 8359 8361
intro 8362
mp 8344 8357 8363
= 1626 1626
spec 8338 142 2225
refl 1626
law 8367
mp 8365 8366 8368
intro 8369
mp 8340 8364 8370
* 142 282
= 341 8372
imp 8373 89
all 8374
imp 8375 89
= 70 8372
imp 8377 89
all 8378
imp 8379 89
imp 1042 1877
imp 1421 8381
imp 927 2343
imp 8044 8383
all 8384
spec 1046 17 2225
spec 8385 5 8386
spec 8382 4185 8387
= 341 7171
imp 8389 89
all 8390
imp 8391 89
= 341 8295
imp 8393 89
all 8394
imp 8395 89
* 282 606
= 59 8397
imp 8398 89
all 8399
imp 8400 89
imp 8401 503
imp 8319 8402
= 70 7171
imp 8404 89
all 8405
imp 8406 89
all 8403
imp 8408 89
imp 8407 8409
= 70 8295
imp 8411 89
all 8412
imp 8413 89
imp 8410 89
imp 8415 89
imp 8414 8416
mp 8415 2225 2225
intro 8418
intro 8419
mp 8417 2225 8420
intro 8421
dne 8422
mp 8408 2225 2225
intro 8424
intro 8425
mp 8410 8423 8426
intro 8427
dne 8428
spec 8403 17 8429
mp 8396 8430 2225
mp 8392 8431 2225
mp 345 8388 8432
* 282 599
= 59 8434
imp 8435 89
all 8436
imp 8437 89
* 2973 1
= 8439 1361
imp 8440 89
all 8441
imp 8442 89
imp 927 8443
* 2987 1
= 8445 3661
imp 8446 89
all 8447
imp 8448 89
imp 927 8449
all 8450
spec 1592 127 2225
spec 8451 1 8452
spec 8444 142 8453
imp 2596 1611
imp 7028 8455
= 1363 599
imp 8457 89
all 8458
imp 8459 89
all 8456
imp 8461 89
imp 8460 8462
= 1363 606
imp 8464 89
all 8465
imp 8466 89
imp 8463 89
imp 8468 89
imp 8467 8469
mp 8468 2225 2225
intro 8471
intro 8472
mp 8470 2225 8473
intro 8474
dne 8475
mp 8461 2225 2225
intro 8477
intro 8478
mp 8463 8476 8479
intro 8480
dne 8481
spec 8456 1 8482
= 5486 8295
imp 8484 89
all 8485
imp 8486 89
imp 1543 89
= 142 0
imp 8489 89
imp 8443 927
imp 8490 8491
= 282 0
imp 8493 89
imp 8449 927
imp 8494 8495
all 8496
spec 1598 127 2225
spec 8497 1 8498
spec 8492 599 8499
mp 8488 8500 2225
= 1 1394
subst 8502 341 5 2225 5132
mp 8414 2225 2225
intro 8504
intro 8505
mp 8417 2225 8506
intro 8507
dne 8508
subst 8319 5 341 8503 8509
mp 8487 8501 8510
mp 2596 8483 8511
= 5486 7171
imp 8513 89
all 8514
imp 8515 89
spec 8492 282 8499
mp 8488 8517 2225
mp 8407 2225 2225
intro 8519
intro 8520
mp 8410 8423 8521
intro 8522
dne 8523
subst 8401 5 341 8503 8524
mp 8516 8518 8525
mp 1611 8512 8526
mp 455 8454 8527
subst 8438 341 5 2225 8528
mp 8380 8433 8529
mp 8376 2225 8530
intro 8531
gen 8532
mp 1041 8371 8533
intro 8534
dne 8535
mp 8336 2225 8536
intro 8537
gen 8538
mp 8314 8332 8539
intro 8540
dne 8541
mp 1635 2225 8542
intro 8543
= 1 1631
= 1788 0
spec 49 17 2225
subst 8546 0 5 3943 8547
refl 8112
law 8549
subst 8545 8112 0 8548 8550
spec 102 1 2225
subst 927 0 8112 8551 8552
mp 1635 2225 8553
intro 8554
mp 1022 8544 8555
intro 8556
dne 8557
intro 8558
intro 8559
intro 8560
gen 8561
gen 8562
gen 8563
gen 8564
gen 8565
mp 1643 8285 8566
intro 8567
= 142 208
imp 8569 89
all 8570
spec 213 127 2225
mp 8488 8572 2225
* 161 282
= 8574 1
* 1490 5
* 3350 17
= 8577 1
= 1363 3318
spec 66 142 2225
spec 8579 17 8580
subst 8578 161 1626 8581 2225
* 5 4185
= 1 8577
* 4185 5
* 8372 17
= 8586 1
* 127 3471
* 142 1621
= 8589 1
* 1866 142
spec 6520 142 6526
* 163 142
= 8574 3318
refl 8593
law 8595
subst 8594 163 1866 6531 8596
= 1 8574
spec 6537 142 6538
subst 8598 8593 8588 8599 8596
subst 8590 8593 8591 8597 8600
subst 8590 8591 8583 8592 8601
* 127 1394
* 142 2973
= 8604 1396
spec 8579 5 8580
refl 8603
law 8607
subst 8605 1394 3471 8606 8608
* 8372 1
* 142 1363
= 8610 8611
spec 5492 142 5493
spec 8612 5 8613
subst 8587 8603 8588 8609 8614
subst 8587 8588 8583 8602 8615
= 8577 6500
spec 8579 127 8580
refl 8576
law 8619
subst 8617 1490 4185 8618 8620
subst 8578 8585 8583 8616 8621
subst 8584 8576 8583 8622 8620
subst 8575 8591 8583 8592 8597
subst 8575 8583 8576 8623 8624
subst 8575 8576 1626 8582 8625
subst 6226 142 208 2225 8626
mp 6211 6224 8627
mp 6209 2225 8628
intro 8629
gen 8630
mp 8571 8573 8631
intro 8632
dne 8633
mp 924 6164 8634
intro 8635
mp 345 2225 8636
intro 8637
gen 8638
mp 1588 2225 8639
intro 8640
dne 8641
intro 8642
intro 8643
gen 8644
gen 8645
gen 8646
mp 1599 8568 8647
intro 8648
* 1490 1
= 8650 161
imp 8651 89
all 8652
imp 8653 89
spec 8652 1 2225
= 8576 1
* 127 70
* 142 163
= 8658 1396
refl 8657
law 8660
subst 8659 70 5 2225 8661
* 1 1631
= 1 8658
= 8658 1
* 127 6500
* 142 1866
= 8667 1
* 1 436
* 5 1490
= 8670 59
refl 8669
law 8672
subst 8671 436 1631 3395 8673
* 1788 17
spec 5476 17 5478
* 341 17
* 1394 127
= 8678 1788
refl 8677
law 8680
subst 8679 341 1788 5481 8681
= 1 8678
spec 5488 17 5494
subst 8683 8677 8666 8684 8681
subst 8668 8677 8675 8682 8685
subst 8668 8675 8669 8676 8686
subst 8668 8669 8663 8674 8687
subst 8659 70 6500 8229 8661
subst 8665 8666 8663 8688 8689
subst 8664 8657 8663 8690 8661
* 1631 1
= 8585 1
* 17 1788
= 8588 1
* 6500 127
* 1866 1
* 5 341
= 8697 8698
spec 85 17 5477
spec 8699 127 8700
* 70 127
= 8593 3295
refl 8702
law 8704
subst 8703 70 6500 8229 8705
= 1 8593
all 5488
spec 86 17 2225
spec 8708 1 8709
spec 6523 127 8710
subst 8707 8702 8694 8711 8705
subst 8695 8702 8696 8706 8712
subst 8695 8696 8663 8701 8713
* 17 341
= 8603 341
refl 8715
law 8717
subst 8716 341 1788 5481 8718
* 4185 1
* 127 1396
= 8720 8721
spec 8708 127 8709
spec 8722 1 8723
subst 8693 8715 8694 8719 8724
subst 8693 8694 8663 8714 8725
= 8576 64
refl 1585
law 8728
subst 8727 436 1631 3395 8729
subst 8656 8692 8663 8726 8730
subst 8656 8663 8657 8691 8731
subst 8656 8657 163 8662 8732
mp 1586 8655 8733
intro 8734
mp 8654 2225 8735
intro 8736
gen 8737
mp 926 2225 8738
intro 8739
dne 8740
intro 8741
gen 8742
gen 8743
gen 8744
mp 1593 8649 8745
intro 8746
imp 455 1313
all 8748
imp 8749 89
imp 371 8750
imp 8751 89
imp 8752 89
imp 584 8753
imp 8754 89
imp 8755 89
all 8756
imp 8757 89
imp 2958 8758
= 25 142
imp 8760 89
all 8761
imp 8762 89
imp 8763 1578
all 8764
spec 1581 5 2225
spec 8765 5 8766
spec 8759 1 8767
mp 3139 8768 3185
gen 8769
gen 8770
mp 1584 8747 8771
intro 8772
= 25 386
imp 8774 89
all 8775
imp 8776 89
imp 8777 1578
all 8778
all 8779
imp 1581 8780
all 8781
= 25 0
imp 8783 89
all 8784
imp 8785 89
imp 8786 1578
all 8787
all 8788
ind 1581
imp 503 1251
all 8791
imp 8792 89
imp 92 8793
imp 8794 89
imp 8795 89
imp 371 8796
imp 8797 89
spec 1576 1 2225
imp 5290 89
all 8800
imp 8801 89
imp 503 503
imp 371 8803
all 8804
imp 8805 89
imp 8802 8806
imp 8807 89
imp 8808 89
imp 927 8809
imp 8810 89
spec 1249 5 2225
mp 8786 8812 2225
subst 1203 5 0 8813 3906
spec 1259 1 2225
subst 8811 0 5 8814 8815
mp 8798 8799 8816
intro 8817
intro 8818
gen 8819
gen 8820
mp 8789 8790 8821
imp 1275 1000
= 1278 17
imp 8824 89
all 8825
imp 8826 89
imp 8827 89
imp 510 8828
imp 8829 89
imp 580 8830
imp 8831 89
imp 8823 8832
imp 8833 89
imp 8834 89
all 8835
spec 1311 1 2225
spec 1310 5 8837
imp 1569 89
all 8839
imp 8840 89
imp 1447 89
all 8842
imp 4457 1578
= 25 599
imp 8845 89
all 8846
imp 8847 89
imp 8848 1578
all 8849
spec 8850 1 2225
spec 8844 17 8851
= 7 648
imp 8853 89
all 8854
imp 8855 89
spec 355 1 2225
spec 354 127 8857
= 128 648
imp 8859 89
all 8860
imp 8861 89
imp 722 201
imp 1549 8863
= 752 17
imp 8865 89
all 8866
imp 8867 89
imp 123 7708
imp 8868 8869
all 8870
spec 140 208 2225
spec 8871 17 8872
spec 8864 386 8873
mp 8831 2225 2225
intro 8875
intro 8876
mp 8833 2225 8877
intro 8878
dne 8879
mp 580 8880 3702
mp 510 2225 2225
intro 8882
intro 8883
mp 8829 8881 8884
intro 8885
dne 8886
mp 510 8874 8887
mp 8862 8888 2225
mp 8856 8858 8889
mp 451 8852 8890
imp 1611 1431
all 8892
imp 8893 89
imp 584 8894
imp 8895 89
imp 8896 89
imp 455 8897
imp 8898 89
imp 8899 89
all 8900
imp 8901 89
spec 8900 1 2225
= 17 127
imp 8489 8904
+ 1363 127
= 8906 142
imp 8907 89
all 8908
imp 8909 89
imp 8910 89
imp 1489 8911
imp 8912 89
imp 3149 8913
imp 8914 89
imp 8905 8915
imp 8916 89
imp 1611 371
imp 584 8918
all 8919
imp 8920 89
imp 455 8921
imp 8922 89
imp 8923 89
imp 503 8924
imp 8925 89
imp 8926 8899
imp 8917 8927
= 5 142
imp 8493 8929
= 319 599
imp 8931 89
all 8932
imp 8933 89
+ 7000 17
= 8935 282
imp 8936 89
all 8937
imp 8938 89
imp 8939 89
imp 770 8940
imp 8941 89
imp 8934 8942
imp 8943 89
imp 8930 8944
imp 8945 89
imp 2596 371
imp 503 8947
all 8948
imp 8949 89
imp 1611 8950
imp 8951 89
imp 8952 89
imp 371 8953
imp 8954 89
imp 2596 8918
all 8956
imp 8957 89
imp 455 8958
imp 8959 89
imp 8960 89
imp 1611 8961
imp 8962 89
imp 8955 8963
imp 8946 8964
all 8965
= 599 0
imp 8967 1544
= 319 606
imp 8969 89
all 8970
imp 8971 89
+ 7036 17
= 8973 127
imp 8974 89
all 8975
imp 8976 89
imp 8977 89
imp 1741 8978
imp 8979 89
imp 8972 8980
imp 8981 89
imp 8968 8982
imp 8983 89
imp 7028 371
imp 503 8985
all 8986
imp 8987 89
imp 2596 8988
imp 8989 89
imp 8990 89
imp 371 8991
imp 8992 89
imp 7028 1322
all 8994
imp 8995 89
imp 503 8996
imp 8997 89
imp 8998 89
imp 2596 8999
imp 9000 89
imp 8993 9001
imp 8984 9002
all 9003
all 9004
spec 1574 127 2225
spec 9005 17 9006
spec 8966 5 9007
spec 8928 1 9008
mp 1561 9009 2225
mp 1447 9010 2225
mp 1569 8903 9011
intro 9012
mp 8902 2225 9013
intro 9014
gen 9015
mp 8843 8891 9016
intro 9017
dne 9018
mp 8841 2225 9019
intro 9020
gen 9021
mp 8836 8838 9022
intro 9023
dne 9024
mp 1578 2225 9025
intro 9026
subst 8811 0 5 3943 8815
mp 8798 8799 9028
intro 9029
mp 1578 2225 9030
intro 9031
mp 1022 9027 9032
intro 9033
dne 9034
intro 9035
gen 9036
gen 9037
intro 9038
gen 9039
mp 8782 8822 9040
mp 1582 8773 9041
intro 9042
imp 455 8918
all 9044
imp 9045 89
imp 455 9046
imp 9047 89
imp 9048 89
imp 584 9049
imp 9050 89
imp 9051 8899
imp 1611 1313
all 9053
imp 9054 89
imp 371 9055
imp 9056 89
imp 9057 89
imp 455 9058
imp 9059 89
imp 503 8918
all 9061
imp 9062 89
imp 455 9063
imp 9064 89
imp 9065 89
imp 371 9066
imp 9067 89
imp 9060 9068
all 9069
spec 1333 17 2225
spec 9070 127 9071
spec 9052 1 9072
+ 142 1363
= 1372 9074
imp 9075 89
all 9076
imp 9077 89
imp 9078 89
all 9079
imp 9080 89
+ 142 3661
+ 282 7000
= 9082 9083
imp 9084 89
all 9085
imp 9086 89
imp 9087 89
all 9088
imp 9089 89
imp 8926 9051
imp 9090 9091
* 606 5
+ 282 9093
+ 127 7036
= 9094 9095
imp 9096 89
all 9097
imp 9098 89
imp 9099 89
all 9100
imp 9101 89
imp 455 8947
all 9103
imp 9104 89
imp 1611 9105
imp 9106 89
imp 9107 89
imp 584 9108
imp 9109 89
imp 9110 8955
imp 9102 9111
all 9112
+ 142 6543
* 777 1
+ 127 9115
= 9114 9116
imp 9117 89
all 9118
imp 9119 89
imp 9120 89
all 9121
imp 9122 89
imp 584 8985
all 9124
imp 9125 89
imp 2596 9126
imp 9127 89
imp 9128 89
imp 503 9129
imp 9130 89
imp 9131 8993
imp 9123 9132
all 9133
all 9134
spec 1452 127 2225
spec 9135 5 9136
spec 9113 17 9137
spec 9092 1 9138
imp 8489 1276
+ 1363 5
= 9141 142
imp 9142 89
all 9143
imp 9144 89
imp 9145 89
imp 1499 9146
imp 9147 89
imp 3149 9148
imp 9149 89
imp 9140 9150
imp 9151 89
+ 17 3661
= 9153 9083
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
all 9158
imp 9159 89
imp 9152 9160
imp 1021 2307
= 1296 282
imp 9163 89
all 9164
imp 9165 89
imp 9166 89
imp 466 9167
imp 9168 89
imp 328 9169
imp 9170 89
imp 9162 9171
imp 9172 89
+ 599 341
= 1349 9174
imp 9175 89
all 9176
imp 9177 89
imp 9178 89
all 9179
imp 9180 89
imp 9173 9181
all 9182
spec 1541 17 2225
spec 9183 127 9184
spec 9161 5 9185
mp 1561 9186 2225
mp 9081 9139 9187
mp 1447 9188 2225
mp 1439 9073 9189
intro 9190
intro 9191
gen 9192
gen 9193
gen 9194
gen 9195
mp 1575 9043 9196
intro 9197
imp 1275 206
+ 163 1
= 9200 142
imp 9201 89
imp 1458 9202
imp 9203 89
imp 9204 89
all 9205
imp 9206 89
imp 580 9207
imp 9208 89
imp 9199 9209
imp 9210 89
imp 9211 89
all 9212
= 1261 282
imp 9214 89
imp 510 9215
imp 9216 89
imp 9217 89
all 9218
imp 9219 89
imp 328 9220
imp 9221 89
imp 1476 9222
imp 9223 89
imp 9224 89
all 9225
imp 9226 89
spec 1484 17 2225
spec 9227 5 9228
+ 282 1396
= 1395 9230
imp 9231 89
all 9232
imp 9233 89
imp 9234 89
all 9235
imp 9236 89
spec 9235 1 2225
+ 5 70
+ 127 3225
= 9239 9240
spec 1533 0 2225
= 1349 1
+ 163 17
= 9244 1
+ 142 3238
= 1 9246
= 9246 1
add0 127
law 9249
= 9246 143
mul0 17
law 9252
refl 9240
law 9254
subst 9251 3225 0 9253 9255
subst 9248 3449 127 9250 9256
subst 9247 9240 127 9257 9255
= 5 127
imp 1275 9259
+ 341 17
= 9261 142
imp 9262 89
all 9263
imp 9264 89
imp 9265 89
imp 827 9266
imp 9267 89
imp 580 9268
imp 9269 89
imp 9260 9270
imp 9271 89
imp 1543 1021
= 162 282
imp 9274 89
imp 1499 9275
imp 9276 89
imp 9277 89
all 9278
imp 9279 89
imp 447 9280
imp 9281 89
imp 9273 9282
imp 9283 89
imp 1543 2307
+ 1396 5
= 9286 282
imp 9287 89
all 9288
imp 9289 89
imp 9290 89
imp 1458 9291
imp 9292 89
imp 447 9293
imp 9294 89
imp 9285 9295
imp 9296 89
imp 9297 9201
imp 9284 9298
imp 8489 1021
= 7 599
imp 9301 89
all 9302
imp 9303 89
= 2974 599
imp 9305 89
imp 9304 9306
imp 9307 89
imp 9308 89
all 9309
imp 9310 89
imp 3149 9311
imp 9312 89
imp 9300 9313
imp 9314 89
imp 8489 2579
= 9141 599
imp 9317 89
all 9318
imp 9319 89
imp 9320 89
imp 1499 9321
imp 9322 89
imp 3149 9323
imp 9324 89
imp 9316 9325
imp 9326 89
imp 9327 1501
imp 9315 9328
all 9329
= 1459 606
imp 9331 89
imp 1458 9332
imp 9333 89
imp 9334 89
all 9335
imp 9336 89
imp 580 9337
imp 9338 89
imp 1454 9339
imp 9340 89
imp 1275 2597
= 1278 606
imp 9343 89
all 9344
imp 9345 89
imp 9346 89
imp 510 9347
imp 9348 89
imp 580 9349
imp 9350 89
imp 9342 9351
imp 9352 89
= 1261 599
imp 9353 9354
imp 9341 9355
all 9356
all 9357
spec 1529 127 2225
spec 9358 17 9359
spec 9330 1 9360
spec 9299 5 9361
mp 9211 9362 2225
mp 9272 9363 2225
subst 9245 127 9240 9258 9364
+ 6500 5
= 1 9244
= 9244 42
refl 1296
law 9369
subst 9368 70 6500 8229 9370
subst 9367 1296 9366 9371 9370
+ 5 6500
spec 4128 6500 4129
= 1349 25
refl 9239
law 9376
subst 9375 70 6500 8229 9377
subst 9243 9373 9366 9374 9378
subst 9243 9366 1296 9372 9379
subst 9243 1296 9240 9365 9380
mp 9241 9242 9381
intro 9382
mp 1535 9238 9383
intro 9384
mp 9237 2225 9385
intro 9386
gen 9387
mp 9213 9229 9388
intro 9389
dne 9390
intro 9391
gen 9392
gen 9393
gen 9394
mp 1542 9198 9395
intro 9396
imp 1543 1275
= 2871 282
imp 9399 89
imp 1499 9400
imp 9401 89
imp 9402 89
all 9403
imp 9404 89
imp 447 9405
imp 9406 89
imp 9398 9407
imp 9408 89
imp 9297 1463
imp 9409 9410
imp 447 9411
imp 9327 1504
imp 9315 9413
imp 3149 9414
all 9415
imp 9354 89
imp 510 9417
imp 9418 89
imp 9353 9419
imp 9341 9420
imp 580 9421
all 9422
all 9423
spec 1523 127 2225
spec 9424 17 9425
spec 9416 5 9426
spec 9412 1 9427
mp 580 9428 3702
mp 1470 9429 2225
mp 1289 9430 2225
mp 1262 2225 2225
intro 9432
intro 9433
mp 1264 9431 9434
intro 9435
dne 9436
mp 1262 2225 9437
intro 9438
= 532 1
mp 1277 2225 2225
intro 9441
intro 9442
mp 1288 2225 9443
intro 9444
dne 9445
mp 1275 9446 2225
spec 3 1 2225
= 532 13
* 0 5
spec 49 5 2225
= 436 6500
subst 9452 17 0 2225 3011
subst 3006 9450 0 9451 9453
refl 1261
law 9455
subst 9449 69 0 9454 9456
subst 9440 2 1 9448 9457
subst 9440 1 127 9447 9458
mp 1262 2225 9459
intro 9460
mp 1594 9439 9461
intro 9462
dne 9463
intro 9464
intro 9465
gen 9466
gen 9467
gen 9468
gen 9469
mp 1530 9397 9470
intro 9471
mp 1467 2225 2225
intro 9473
intro 9474
mp 1469 2225 9475
intro 9476
dne 9477
mp 580 9478 2225
= 532 142
imp 9480 89
imp 1549 9481
imp 9482 89
= 1550 282
imp 9484 89
all 9485
imp 9486 89
imp 9487 89
imp 1549 9488
imp 9489 89
imp 1489 9485
imp 9491 89
= 3534 599
imp 9493 89
imp 9304 9494
imp 9495 89
imp 1544 89
imp 1916 9497
+ 1490 5
= 9499 282
imp 9500 89
imp 598 9501
imp 9502 89
= 752 599
imp 9504 89
all 9505
imp 9506 89
+ 3350 17
= 9508 599
imp 9509 89
imp 9507 9510
imp 9511 89
+ 1361 1
= 9513 599
imp 9514 89
imp 9304 9515
imp 9516 89
= 142 5
imp 9518 1507
imp 9519 89
imp 9517 9520
imp 9512 9521
= 649 606
imp 9523 89
all 9524
imp 9525 89
+ 3492 127
= 9527 606
imp 9528 89
imp 9526 9529
imp 9530 89
= 7 606
imp 9532 89
all 9533
imp 9534 89
+ 3661 1
= 9536 606
imp 9537 89
imp 9535 9538
imp 9539 89
= 282 5
imp 1916 89
imp 9541 9542
imp 9543 89
imp 9540 9544
imp 9531 9545
all 9546
= 3565 777
imp 9548 89
imp 7699 9549
imp 9550 89
= 7 777
imp 9552 89
all 9553
imp 9554 89
+ 9093 1
= 9556 777
imp 9557 89
imp 9555 9558
imp 9559 89
= 599 5
imp 9561 1507
imp 9562 89
imp 9560 9563
imp 9551 9564
all 9565
all 9566
= 752 810
imp 9568 89
all 9569
imp 9570 89
+ 4954 17
= 9572 810
imp 9573 89
imp 9571 9574
imp 9575 89
= 7 810
imp 9577 89
all 9578
imp 9579 89
+ 6543 1
= 9581 810
imp 9582 89
imp 9580 9583
imp 9584 89
imp 9585 1509
imp 9576 9586
all 9587
all 9588
all 9589
= 1491 1885
imp 9591 89
imp 1489 9592
imp 9593 89
= 1500 1885
imp 9595 89
imp 1499 9596
imp 9597 89
imp 9598 1509
imp 9594 9599
all 9600
all 9601
all 9602
all 9603
spec 1516 282 2225
spec 9604 142 9605
spec 9590 127 9606
spec 9567 5 9607
spec 9547 1 9608
spec 9522 17 9609
mp 9503 9610 2225
mp 9492 9611 2225
mp 1544 2225 2225
intro 9613
intro 9614
mp 9498 9612 9615
intro 9616
dne 9617
subst 9496 5 17 9618 2225
intro 9619
mp 1489 2225 2225
mp 9484 9621 2225
intro 9622
mp 9492 9620 9623
mp 1495 2225 9624
intro 9625
gen 9626
mp 9486 2225 9627
intro 9628
dne 9629
intro 9630
mp 9487 2225 2225
intro 9632
intro 9633
mp 9489 2225 9634
intro 9635
dne 9636
mp 9487 9631 9637
intro 9638
mp 1549 2225 2225
intro 9640
intro 9641
mp 9489 2225 9642
intro 9643
dne 9644
mp 1549 9639 9645
intro 9646
imp 1543 8929
imp 447 9490
imp 9649 89
imp 9648 9650
mp 9649 2225 2225
intro 9652
intro 9653
mp 9651 2225 9654
intro 9655
dne 9656
mp 447 9657 2225
mp 9490 9647 9658
intro 9659
mp 1460 2225 2225
intro 9661
intro 9662
mp 1462 2225 9663
intro 9664
dne 9665
mp 1460 9660 9666
intro 9667
mp 1458 2225 2225
intro 9669
intro 9670
mp 1462 2225 9671
intro 9672
dne 9673
mp 1458 9668 9674
intro 9675
mp 1463 9676 2225
mp 9483 2225 9677
intro 9678
gen 9679
mp 1465 9479 9680
intro 9681
dne 9682
intro 9683
intro 9684
intro 9685
gen 9686
gen 9687
gen 9688
gen 9689
mp 1524 9472 9690
intro 9691
= 282 208
imp 9693 89
all 9694
spec 425 142 2225
= 319 386
imp 9697 89
all 9698
imp 9699 89
= 319 648
imp 9701 89
all 9702
imp 9703 89
imp 7718 332
imp 9704 9705
spec 3177 183 3178
spec 9706 142 9707
imp 112 323
spec 190 0 2225
spec 9709 17 9710
mp 3695 9711 3697
mp 9700 9708 9712
intro 9621
intro 9714
mp 1494 2225 9715
intro 9716
dne 9717
mp 1489 9713 9718
mp 3149 9696 9719
= 142 17
imp 1505 89
imp 9721 9722
imp 9723 89
= 649 6
imp 9725 89
all 9726
imp 9727 89
* 208 142
+ 9729 127
= 9730 599
imp 9731 89
imp 9728 9732
imp 9733 89
* 208 17
+ 9735 5
= 9736 599
imp 9737 89
imp 188 9738
imp 9739 89
= 128 282
imp 9741 89
all 9742
imp 9743 89
imp 2466 2394
imp 3600 9745
spec 229 142 2225
spec 9746 17 9747
= 752 183
imp 9749 89
all 9750
imp 9751 89
* 6 127
+ 9753 17
= 9754 606
+ 58 142
= 9756 606
imp 9757 451
imp 9755 9758
imp 9752 9759
= 649 386
imp 9761 89
all 9762
imp 9763 89
* 183 5
+ 9765 127
= 9766 777
* 183 1
+ 9768 282
= 9769 777
imp 9770 219
imp 9767 9771
imp 9764 9772
all 9773
= 2131 648
imp 9775 89
all 9776
imp 9777 89
+ 2132 142
= 9779 810
= 674 810
imp 9781 219
imp 9780 9782
imp 9778 9783
all 9784
all 9785
= 656 1885
= 659 1885
imp 9788 219
imp 9787 9789
imp 654 9790
all 9791
all 9792
all 9793
= 656 4225
= 659 4225
imp 9796 219
imp 9795 9797
imp 654 9798
all 9799
all 9800
all 9801
all 9802
spec 668 599 2225
spec 9803 1 9804
spec 9794 5 9805
spec 9786 127 9806
spec 9774 17 9807
spec 9760 142 9808
mp 188 9809 2225
mp 9737 9810 2225
mp 9731 9811 2225
mp 4569 9748 9812
= 2131 183
imp 9814 89
all 9815
imp 9816 89
* 6 282
+ 9818 142
= 9819 606
+ 58 17
= 9821 606
imp 9822 2466
imp 9820 9823
imp 9817 9824
= 2183 386
imp 9826 89
all 9827
imp 9828 89
+ 9765 282
= 9830 777
+ 9768 127
= 9832 777
imp 9833 219
imp 9831 9834
imp 9829 9835
all 9836
= 2231 648
imp 9838 89
all 9839
imp 9840 89
+ 2132 599
= 9842 810
imp 9843 9782
imp 9841 9844
all 9845
all 9846
spec 9794 127 9805
spec 9847 5 9848
spec 9837 142 9849
spec 9825 17 9850
mp 9728 9851 2225
mp 9731 9852 2225
mp 9737 9853 2225
mp 9744 9813 9854
mp 9721 2225 9855
+ 9729 5
= 9730 9857
= 3391 42
imp 9859 9721
= 5549 13
imp 9861 9541
all 9862
spec 46 127 2225
spec 9863 5 9864
spec 9860 9729 9865
= 9819 1
= 9754 9821
subst 2579 142 17 9855 2689
refl 9736
law 9870
subst 9868 17 142 9869 9871
= 1 9754
subst 9873 9736 599 2225 9871
subst 6590 9736 9857 9872 9874
subst 9867 599 9857 9875 2225
mp 9858 9866 9876
mp 1505 9856 9877
intro 9878
intro 9879
mp 9737 2225 2225
intro 9881
intro 9882
mp 9739 2225 9883
intro 9884
dne 9885
mp 9737 9880 9886
intro 9887
mp 188 2225 2225
intro 9889
intro 9890
mp 9739 2225 9891
intro 9892
dne 9893
mp 188 9888 9894
intro 9895
+ 1788 17
= 9897 606
imp 9898 89
imp 7708 9899
imp 9900 89
subst 9901 282 208 2225 2225
mp 9740 9896 9902
intro 9903
mp 9731 2225 2225
intro 9905
intro 9906
mp 9733 2225 9907
intro 9908
dne 9909
mp 9731 9904 9910
intro 9911
mp 9728 2225 2225
intro 9913
intro 9914
mp 9733 2225 9915
intro 9916
dne 9917
mp 9728 9912 9918
intro 9919
= 2131 5
imp 9921 89
all 9922
imp 9923 89
+ 3318 142
= 9925 606
imp 9926 89
imp 9924 9927
imp 9928 89
subst 9929 282 208 2225 2225
mp 9734 9920 9930
mp 9724 2225 9931
intro 9932
gen 9933
mp 9695 9720 9934
intro 9935
dne 9936
intro 9937
intro 9938
gen 9939
gen 9940
gen 9941
gen 9942
gen 9943
gen 9944
mp 1517 9692 9945
intro 9946
= 1261 142
imp 9948 89
imp 510 9949
imp 9950 89
imp 9951 89
all 9952
imp 9953 89
imp 9954 89
all 9955
imp 9956 89
imp 332 9957
spec 1273 5 2225
spec 9958 1 9959
spec 2621 1 2622
mp 112 9961 3282
subst 206 0 1 2225 2697
mp 206 2225 9963
intro 9964
mp 2619 9962 9965
mp 332 9960 9966
imp 9213 89
imp 1543 206
imp 1504 89
all 9970
imp 9971 89
imp 447 9972
imp 9973 89
imp 9969 9974
imp 9975 89
imp 9976 89
all 9977
imp 9978 89
spec 9977 5 2225
imp 1463 9409
imp 1504 9315
all 9982
imp 9419 9341
all 9984
all 9985
spec 1474 127 2225
spec 9986 17 9987
spec 9983 5 9988
spec 9981 1 9989
mp 1265 9990 2225
mp 1470 9980 9991
intro 9992
mp 9979 2225 9993
intro 9994
gen 9995
mp 1267 2225 9996
intro 9997
dne 9998
mp 9968 2225 9999
intro 10000
gen 10001
mp 1270 9967 10002
intro 10003
dne 10004
mp 1483 2225 10005
intro 10006
= 0 0
imp 206 10008
+ 3263 1
= 10010 17
imp 10011 89
imp 466 10012
imp 10013 89
imp 10014 89
all 10015
imp 10016 89
imp 332 10017
imp 10018 89
imp 10009 10019
imp 10020 89
spec 1481 0 2225
intro 2697
mp 10009 2225 10023
spec 6176 1 6177
mp 332 10025 2225
subst 1000 1 0 2225 3288
mp 2618 10026 10027
intro 10028
dne 10029
intro 10030
mp 10018 10024 10031
intro 10032
mp 10021 10022 10033
intro 10034
mp 1483 2225 10035
intro 10036
mp 207 10007 10037
intro 10038
dne 10039
gen 10040
gen 10041
mp 1485 9947 10042
intro 10043
spec 6176 17 6177
= 319 183
imp 10046 89
all 10047
imp 10048 89
imp 201 332
imp 10049 10050
spec 3177 208 3178
spec 10051 17 10052
spec 9709 1 9710
mp 112 10054 3282
mp 323 10053 10055
mp 1264 2225 8884
intro 10057
dne 10058
mp 510 10056 10059
mp 580 10045 10060
mp 3690 10061 4081
intro 10062
dne 10063
intro 10064
mp 1454 2225 10065
spec 1464 1 2225
mp 1265 10067 2225
intro 10068
intro 10069
mp 1467 10066 10070
intro 10071
intro 10072
gen 10073
gen 10074
gen 10075
gen 10076
mp 1475 10044 10077
intro 10078
+ 127 69
+ 0 70
= 10080 10081
imp 10082 89
all 10083
imp 10084 89
imp 10085 89
all 10086
imp 10087 89
spec 1359 1 2225
spec 1358 5 10089
+ 142 69
= 10091 10081
imp 10092 89
all 10093
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
+ 142 70
= 10080 10099
imp 10100 89
all 10101
imp 10102 89
imp 10103 89
all 10104
imp 10105 89
+ 142 163
+ 282 341
= 10107 10108
imp 10109 89
all 10110
imp 10111 89
imp 10112 89
all 10113
imp 10114 89
+ 282 163
+ 17 341
= 10116 10117
imp 10118 89
all 10119
imp 10120 89
imp 10121 89
all 10122
imp 10123 89
= 10107 10117
imp 10125 89
all 10126
imp 10127 89
imp 10128 89
all 10129
imp 10130 89
imp 10124 10131
imp 10115 10132
+ 282 1394
= 10134 1406
imp 10135 89
all 10136
imp 10137 89
imp 10138 89
all 10139
imp 10140 89
= 10134 1397
imp 10142 89
all 10143
imp 10144 89
imp 10145 89
all 10146
imp 10147 89
imp 1404 10148
imp 10141 10149
all 10150
spec 1392 1 2225
spec 1391 5 10152
spec 10151 17 10153
spec 10133 0 10154
+ 127 70
= 10091 10156
imp 10157 89
all 10158
imp 10159 89
imp 10160 89
all 10161
imp 10162 89
= 1349 10108
imp 10164 89
all 10165
imp 10166 89
imp 10167 89
all 10168
imp 10169 89
imp 10124 10170
spec 1416 1 2225
spec 1415 17 10172
spec 10171 5 10173
= 70 282
imp 10175 89
all 10176
imp 10177 89
+ 282 3661
+ 17 7000
= 10179 10180
imp 10181 89
all 10182
imp 10183 89
imp 10184 89
all 10185
imp 10186 89
imp 10187 10124
imp 10178 10188
= 341 599
imp 10190 89
all 10191
imp 10192 89
+ 127 9093
+ 17 7036
= 10194 10195
imp 10196 89
all 10197
imp 10198 89
imp 10199 89
all 10200
imp 10201 89
imp 10202 1404
imp 10193 10203
all 10204
spec 1426 1 2225
spec 1425 127 10206
spec 10205 17 10207
spec 10189 5 10208
mp 1436 2225 2225
intro 10210
intro 10211
mp 1438 2225 10212
intro 10213
dne 10214
mp 584 2225 2225
intro 10216
intro 10217
mp 1435 10215 10218
intro 10219
dne 10220
mp 584 10209 10221
mp 1371 10222 2225
mp 10163 10174 10223
mp 10106 10155 10224
spec 1429 1 2225
spec 1428 17 10226
mp 1438 2225 6877
intro 10228
dne 10229
mp 503 10227 10230
mp 10098 10225 10231
mp 10088 10090 10232
mp 371 2225 10233
mp 584 2225 10221
imp 1611 503
imp 455 10236
all 10237
imp 10238 89
imp 10178 10239
imp 10240 89
imp 10241 89
imp 6051 10242
mp 10241 2225 2225
intro 10244
intro 10245
mp 10243 2225 10246
intro 10247
dne 10248
mp 10238 2225 2225
intro 10250
intro 10251
mp 10240 10249 10252
intro 10253
dne 10254
spec 10237 1 10255
+ 282 69
= 10257 10081
imp 10258 89
all 10259
imp 10260 89
imp 10261 89
all 10262
imp 10263 89
spec 1358 127 10089
= 10257 10099
imp 10266 89
all 10267
imp 10268 89
imp 10269 89
all 10270
imp 10271 89
+ 599 163
= 10273 10108
imp 10274 89
all 10275
imp 10276 89
imp 10277 89
all 10278
imp 10279 89
= 10273 10117
imp 10281 89
all 10282
imp 10283 89
imp 10284 89
all 10285
imp 10286 89
imp 10124 10287
imp 10280 10288
+ 606 1394
= 10290 1406
imp 10291 89
all 10292
imp 10293 89
imp 10294 89
all 10295
imp 10296 89
= 10290 1397
imp 10298 89
all 10299
imp 10300 89
imp 10301 89
all 10302
imp 10303 89
imp 1404 10304
imp 10297 10305
all 10306
spec 1391 127 10152
spec 10307 17 10308
spec 10289 0 10309
+ 282 70
= 10091 10311
imp 10312 89
all 10313
imp 10314 89
imp 10315 89
all 10316
imp 10317 89
spec 10171 127 10173
= 9094 10195
imp 10320 89
all 10321
imp 10322 89
imp 10323 89
all 10324
imp 10325 89
imp 10326 10124
imp 6032 10327
+ 127 6543
+ 17 9115
= 10329 10330
imp 10331 89
all 10332
imp 10333 89
imp 10334 89
all 10335
imp 10336 89
imp 10337 1404
imp 6038 10338
all 10339
spec 1425 142 10206
spec 10340 17 10341
spec 10328 127 10342
mp 455 10343 2225
+ 142 7000
= 10179 10345
imp 10346 89
all 10347
imp 10348 89
imp 10349 89
all 10350
imp 10351 89
+ 599 9093
= 10353 10195
imp 10354 89
all 10355
imp 10356 89
imp 10357 89
all 10358
imp 10359 89
+ 17 9093
+ 599 7036
= 10361 10362
imp 10363 89
all 10364
imp 10365 89
imp 10366 89
all 10367
imp 10368 89
imp 10360 10369
+ 17 6543
= 10371 9116
imp 10372 89
all 10373
imp 10374 89
imp 10375 89
all 10376
imp 10377 89
imp 10337 10378
all 10379
spec 1416 142 2225
spec 10380 127 10381
spec 10370 17 10382
mp 10352 10383 2225
mp 9090 10344 10384
mp 10318 10319 10385
mp 10272 10310 10386
mp 503 10227 2225
mp 10098 10387 10388
mp 10264 10265 10389
mp 584 10256 10390
mp 455 10391 2225
intro 10392
intro 10393
gen 10394
mp 1441 10235 10395
intro 10396
mp 1444 10234 10397
intro 10398
intro 10399
intro 10400
gen 10401
gen 10402
gen 10403
gen 10404
mp 1453 10079 10405
intro 10406
+ 0 1396
= 1395 10408
imp 10409 89
all 10410
imp 10411 89
imp 10412 89
all 10413
imp 10414 89
+ 17 3238
= 10416 1350
imp 10417 89
all 10418
imp 10419 89
spec 10413 0 2225
+ 5 3225
= 10422 10081
spec 10418 1 2225
= 10416 1
= 163 1
+ 0 163
= 1 10427
= 10427 1
+ 0 6500
spec 3 6500 2225
= 10427 2
refl 10081
law 10433
subst 10432 70 6500 8229 10434
subst 10429 10430 6500 10431 10435
subst 10428 10081 6500 10436 10434
subst 10426 6500 10081 10437 8229
subst 8228 70 5 2225 8231
subst 1506 70 10081 10438 10439
= 10416 25
refl 10422
law 10442
subst 10441 3225 0 9253 10443
subst 10425 4133 5 4137 10444
subst 10425 5 10081 10440 10445
mp 10423 10424 10446
intro 10447
mp 10420 10421 10448
intro 10449
mp 10415 2225 10450
intro 10451
gen 10452
mp 926 2225 10453
intro 10454
dne 10455
intro 10456
gen 10457
gen 10458
mp 1430 10407 10459
intro 10460
+ 127 7000
= 9082 10462
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
all 10467
imp 10468 89
+ 142 7036
= 9094 10470
imp 10471 89
all 10472
imp 10473 89
imp 10474 89
all 10475
imp 10476 89
+ 599 6543
+ 282 9115
= 10478 10479
imp 10480 89
all 10481
imp 10482 89
imp 10483 89
all 10484
imp 10485 89
* 606 436
+ 282 10487
= 10488 10470
imp 10489 89
all 10490
imp 10491 89
spec 10484 69 2225
* 599 69
+ 142 10494
* 599 70
+ 127 10496
= 10495 10497
spec 10490 70 2225
= 10488 1
* 2987 5
+ 142 10501
* 4913 17
+ 282 10503
= 10504 1
+ 282 2987
= 10506 1
= 9082 1
+ 127 8445
* 4913 5
+ 142 10510
= 10511 1
* 1 7402
+ 10513 127
* 606 163
+ 142 10515
= 1 10516
= 10516 1
+ 127 10513
spec 3406 10513 3407
= 10516 143
= 10515 1
* 599 6500
* 606 1866
= 10524 1
* 1 2987
* 5 4913
= 10527 59
= 7036 5370
spec 66 599 2225
spec 10529 17 10530
refl 10526
law 10532
subst 10528 2987 7402 10531 10533
* 5347 17
* 845 1
* 5 7036
= 10536 10537
spec 85 599 5477
spec 10538 17 10539
* 7000 17
* 9093 127
= 10542 1788
spec 10529 1 10530
refl 10541
law 10545
subst 10543 7000 5347 10544 10546
= 1 10542
* 9093 1
* 606 59
= 10549 10550
* 6543 1
* 777 59
= 10552 10553
all 10554
spec 86 599 2225
spec 10555 1 10556
spec 10551 17 10557
subst 10548 10541 10523 10558 10546
subst 10525 10541 10535 10547 10559
subst 10525 10535 10526 10540 10560
subst 10525 10526 10513 10534 10561
= 10515 7036
refl 10496
law 10564
subst 10563 70 6500 8229 10565
subst 10522 10523 10513 10562 10566
refl 10497
law 10568
subst 10521 10496 10513 10567 10569
subst 10518 10519 10514 10520 10570
subst 10517 10497 10514 10571 10569
= 10511 143
= 10510 1
* 7402 1
* 7236 5
= 10576 1
* 17 5347
* 127 845
= 10579 1
* 6500 599
spec 8699 599 8700
* 70 599
* 163 606
= 10584 5370
refl 10583
law 10586
subst 10585 70 6500 8229 10587
= 1 10584
spec 6523 599 8710
subst 10589 10583 10578 10590 10587
subst 10580 10583 10581 10588 10591
subst 10580 10581 10513 10582 10592
* 17 7000
* 127 9093
= 10595 341
refl 10594
law 10597
subst 10596 7000 5347 10544 10598
* 7236 1
* 127 7036
= 10600 10601
spec 8708 599 8709
spec 10602 1 10603
subst 10577 10594 10578 10599 10604
subst 10577 10578 10513 10593 10605
= 10510 64
refl 8445
law 10608
subst 10607 2987 7402 10531 10609
subst 10574 10575 10513 10606 10610
refl 10509
law 10612
subst 10573 8445 10513 10611 10613
subst 10512 10519 10514 10520 10614
subst 10512 10514 10497 10572 10615
+ 142 64
= 9082 10617
= 1 4913
refl 2987
law 10620
subst 10619 2987 282 2225 10621
refl 1364
law 10623
subst 10618 282 2987 10622 10624
subst 10508 10509 10497 10616 10625
subst 10507 1364 10497 10626 2225
+ 282 6500
= 10504 10628
refl 10502
law 10630
subst 10629 2987 282 2225 10631
subst 10505 1362 10497 10627 10632
* 5 7402
+ 10634 142
= 1 10504
+ 142 10634
spec 5550 10634 5551
= 10504 2878
= 10503 1
* 7402 5
* 7236 17
= 10642 1
* 17 949
* 17 606
* 127 10645
= 10646 1
* 8112 599
= 8692 8715
spec 6524 17 6525
spec 10649 599 10650
* 69 599
* 436 606
= 10653 5370
refl 10652
law 10655
subst 10654 69 8112 8115 10656
= 1 10653
= 1585 8657
spec 8708 5 8709
spec 10659 599 10660
subst 10658 10652 10644 10661 10656
subst 10647 10652 10648 10657 10662
subst 10647 10648 10634 10651 10663
* 17 3661
* 127 3674
= 10666 341
spec 10529 5 10530
refl 10665
law 10669
subst 10667 3661 949 10668 10670
spec 10602 5 10603
subst 10643 10665 10644 10671 10672
subst 10643 10644 10634 10664 10673
= 10503 6500
refl 10501
law 10676
subst 10675 2987 7402 10531 10677
subst 10640 10641 10634 10674 10678
subst 10639 10501 10634 10679 10631
subst 10505 10637 10635 10638 10680
subst 10636 10502 10635 10681 10631
= 10488 2878
= 10487 1
* 599 8112
* 606 1631
= 10686 1
* 5 2987
* 17 4913
= 10689 70
refl 10688
law 10691
subst 10690 2987 7402 10531 10692
* 949 17
* 10645 1
* 17 7036
= 10695 10696
spec 6524 599 6525
spec 10697 17 10698
* 3661 17
* 3674 127
= 10701 1788
refl 10700
law 10703
subst 10702 3661 949 10668 10704
= 1 10701
* 3674 1
* 606 70
= 10707 10708
spec 10555 5 10556
spec 10709 17 10710
subst 10706 10700 10685 10711 10704
subst 10687 10700 10694 10705 10712
subst 10687 10694 10688 10699 10713
subst 10687 10688 10634 10693 10714
= 10487 7036
refl 10494
law 10717
subst 10716 69 8112 8115 10718
subst 10684 10685 10634 10715 10719
refl 10495
law 10721
subst 10683 10494 10634 10720 10722
subst 10500 10637 10635 10638 10723
subst 10500 10635 10502 10682 10724
subst 10500 10502 10497 10633 10725
mp 10498 10499 10726
intro 10727
mp 10492 10493 10728
intro 10729
mp 10486 2225 10730
intro 10731
gen 10732
mp 1367 2225 10733
intro 10734
dne 10735
mp 10477 2225 10736
intro 10737
gen 10738
mp 1370 2225 10739
intro 10740
dne 10741
mp 10469 2225 10742
intro 10743
gen 10744
mp 1420 2225 10745
intro 10746
dne 10747
intro 10748
intro 10749
gen 10750
gen 10751
gen 10752
gen 10753
mp 1427 10461 10754
intro 10755
spec 9088 1 2225
= 1397 1395
spec 9076 5 2225
+ 142 2973
= 1 10760
refl 1395
law 10762
subst 10761 1395 1397 2225 10763
mp 10758 10759 10764
intro 10765
mp 9078 10757 10766
intro 10767
mp 9090 2225 10768
intro 10769
gen 10770
mp 1400 2225 10771
intro 10772
dne 10773
mp 9081 2225 10774
intro 10775
gen 10776
mp 1403 2225 10777
intro 10778
dne 10779
intro 10780
gen 10781
gen 10782
gen 10783
mp 1417 10756 10784
intro 10785
= 10179 10462
imp 10787 89
all 10788
imp 10789 89
imp 10790 89
all 10791
imp 10792 89
= 10353 10470
imp 10794 89
all 10795
imp 10796 89
imp 10797 89
all 10798
imp 10799 89
+ 606 6543
= 10801 10479
imp 10802 89
all 10803
imp 10804 89
imp 10805 89
all 10806
imp 10807 89
* 810 5
+ 777 10809
+ 599 6548
= 10810 10811
imp 10812 89
all 10813
imp 10814 89
imp 10815 89
all 10816
imp 10817 89
* 777 148
+ 606 10819
= 10820 10479
imp 10821 89
all 10822
imp 10823 89
spec 10816 150 2225
* 606 150
+ 599 10826
* 606 25
+ 142 10828
= 10827 10829
spec 10822 25 2225
= 10820 1
+ 599 4913
+ 10833 9093
* 777 142
+ 606 10835
* 777 17
+ 10836 10837
= 10838 1
+ 282 3674
+ 10840 9093
+ 599 4954
+ 10842 10837
= 10843 1
+ 9094 3674
+ 599 10837
+ 10846 4954
= 10847 1
+ 10470 3674
+ 282 6543
+ 10850 4954
= 10851 1
+ 10645 142
+ 5370 10853
* 777 150
+ 282 10855
= 1 10856
= 10856 1
+ 5370 10645
+ 142 10859
+ 1742 6506
+ 282 10861
= 10862 1
+ 142 10645
+ 5370 10864
+ 282 6506
+ 1742 10866
+ 1742 1
= 10867 10868
spec 5550 10645 5551
refl 10865
law 10871
subst 10869 10864 10853 10870 10872
+ 282 10868
+ 1742 2878
= 10874 10875
spec 5562 5370 5563
spec 10876 10645 10877
subst 10863 10865 10854 10873 10878
= 10856 2878
= 10855 1
* 606 42
+ 5 127
* 777 10883
= 10884 1
+ 7036 3674
+ 6543 4954
= 10887 1
+ 5370 3674
+ 1742 4954
= 10890 10868
* 1 777
= 9115 10892
spec 66 606 2225
spec 10893 17 10894
refl 10889
law 10896
subst 10891 3674 10645 10895 10897
+ 1 4954
= 10887 10899
spec 10893 1 10894
refl 10886
law 10902
subst 10900 7036 5370 10901 10903
subst 10888 10889 10859 10898 10904
* 777 8
+ 6543 9115
= 10906 10907
* 810 8
+ 10809 6548
= 10909 10910
all 10911
spec 74 606 2225
spec 10912 1 10913
spec 10908 17 10914
subst 10885 10886 10859 10905 10915
= 10855 9115
spec 3441 1 3442
refl 10828
law 10919
subst 10917 25 42 10918 10920
subst 10881 10882 10859 10916 10921
refl 10829
law 10923
subst 10880 10828 10859 10922 10924
subst 10858 10860 10854 10879 10925
subst 10857 10829 10854 10926 10924
+ 5370 142
+ 10928 10645
+ 1742 282
+ 10930 6506
= 10931 1
+ 10930 1
= 10933 10875
+ 6514 5
+ 10935 1
+ 6514 8
= 10936 10937
all 10938
spec 23 5370 2225
spec 10939 142 10940
spec 10934 10645 10941
subst 10932 10865 10854 10873 10942
+ 10928 3674
+ 10930 4954
= 10945 10933
refl 10944
law 10947
subst 10946 3674 10645 10895 10948
= 10851 10899
= 10850 1
+ 142 5370
spec 5550 5370 5551
= 10850 2878
refl 10470
law 10955
subst 10954 7036 5370 10901 10956
subst 10951 10952 10928 10953 10957
refl 10849
law 10959
subst 10950 10470 10928 10958 10960
subst 10852 10944 10929 10949 10961
subst 10852 10929 10854 10943 10962
subst 10852 10854 10829 10927 10963
= 10847 10899
refl 10845
law 10966
subst 10965 9094 10470 2225 10967
subst 10848 10849 10829 10964 10968
+ 10645 282
+ 845 10970
= 1 10847
+ 845 282
+ 10973 10645
+ 6230 599
+ 10975 6506
= 10976 1
+ 282 10645
+ 845 10978
+ 599 6506
+ 6230 10980
+ 6230 1
= 10981 10982
+ 1 599
= 2982 10984
spec 15 282 2225
spec 10985 10645 10986
refl 10979
law 10988
subst 10983 10978 10970 10987 10989
+ 10975 1
+ 6230 2982
= 10991 10992
+ 5716 5
+ 10994 1
+ 5716 8
= 10995 10996
all 10997
spec 23 845 2225
spec 10998 282 10999
spec 10993 10645 11000
subst 10977 10979 10971 10990 11001
+ 10973 3674
+ 10975 4954
= 11004 10991
refl 11003
law 11006
subst 11005 3674 10645 10895 11007
= 10846 1
+ 282 845
spec 10985 845 10986
= 10846 2982
spec 10893 5 10894
refl 9094
law 11014
subst 11012 9093 845 11013 11015
subst 11009 11010 10973 11011 11016
subst 10965 9094 10973 11017 10967
subst 10848 11003 10974 11008 11018
subst 10848 10974 10971 11002 11019
subst 10972 10845 10971 11020 10967
+ 10970 845
+ 6506 599
+ 11023 6230
= 11024 1
+ 10645 10973
+ 6506 10982
+ 6506 1
+ 6230 11028
= 11027 11029
+ 6510 8
+ 6510 1
+ 5 11032
= 11031 11033
all 11034
spec 34 10645 2225
spec 11035 845 11036
spec 11030 282 11037
+ 10645 11010
+ 599 6230
+ 6506 11040
= 11041 11028
refl 11039
law 11043
subst 11042 11010 10973 11011 11044
+ 11023 1
+ 6506 2982
= 11046 11047
+ 6510 5
+ 11049 1
= 11050 11031
all 11051
spec 23 10645 2225
spec 11052 282 11053
spec 11048 845 11054
subst 11025 11039 11026 11045 11055
subst 11025 11026 10971 11038 11056
+ 10970 9093
+ 11023 10837
= 11059 11046
refl 11058
law 11061
subst 11060 9093 845 11013 11062
+ 1 10837
= 10843 11064
= 10842 1
= 10842 2982
refl 10840
law 11068
subst 11067 3674 10645 10895 11069
subst 11066 10978 10970 10987 11070
refl 10841
law 11072
subst 11065 10840 10970 11071 11073
subst 10844 11058 11022 11063 11074
subst 10844 11022 10971 11057 11075
subst 10844 10971 10845 11021 11076
subst 10844 10845 10829 10969 11077
= 10838 11064
refl 10834
law 11080
subst 11079 10833 10840 2225 11081
subst 10839 10841 10829 11078 11082
+ 7236 599
+ 845 11084
= 1 10838
+ 11084 845
* 142 777
+ 11088 606
+ 11089 6230
= 11090 1
+ 845 599
+ 7236 11092
+ 11088 10982
+ 11088 1
+ 6230 11095
= 11094 11096
* 282 810
+ 11098 8
+ 11098 1
+ 5 11100
= 11099 11101
all 11102
spec 34 7236 2225
spec 11103 845 11104
spec 11097 599 11105
+ 599 845
+ 7236 11107
+ 606 6230
+ 11088 11109
= 11110 11095
+ 1 606
= 3669 11112
spec 15 599 2225
spec 11113 845 11114
refl 11108
law 11116
subst 11111 11107 11092 11115 11117
+ 11089 1
+ 11088 3669
= 11119 11120
+ 11098 5
+ 11122 1
= 11123 11099
all 11124
spec 23 7236 2225
spec 11125 599 11126
spec 11121 845 11127
subst 11091 11108 11093 11118 11128
subst 11091 11093 11085 11106 11129
+ 11084 9093
+ 11089 10837
= 11132 11119
refl 11131
law 11134
subst 11133 9093 845 11013 11135
= 10836 1
+ 599 7236
spec 11113 7236 11114
= 10836 3669
spec 10893 127 10894
refl 10833
law 11142
subst 11140 4913 7236 11141 11143
subst 11137 11138 11084 11139 11144
subst 11079 10833 11084 11145 11081
subst 10839 11131 11087 11136 11146
subst 10839 11087 11085 11130 11147
subst 11086 10834 11085 11148 11081
+ 845 7236
+ 599 11150
+ 6230 11088
+ 606 11152
= 11153 1
+ 845 11138
+ 606 11088
+ 6230 11156
= 11157 10982
refl 11155
law 11159
subst 11158 11138 11084 11139 11160
+ 606 10982
+ 6230 3669
= 11162 11163
+ 777 8
+ 5 7700
= 11165 11166
all 11167
spec 34 599 2225
spec 11168 845 11169
spec 11164 7236 11170
subst 11154 11155 11085 11161 11171
= 10820 3669
= 10819 1
* 606 10883
* 777 5538
= 11176 1
+ 9093 4913
+ 10837 10835
= 11179 1
+ 845 4913
+ 6230 10835
= 11182 10982
refl 11181
law 11184
subst 11183 4913 7236 11141 11185
+ 1 10835
= 11179 11187
refl 11178
law 11189
subst 11188 9093 845 11013 11190
subst 11180 11181 11150 11186 11191
* 777 25
+ 10837 9115
= 11193 11194
spec 10912 5 10913
spec 11195 127 11196
subst 11177 11178 11150 11192 11197
= 10819 9115
spec 3406 5 3407
refl 10826
law 11201
subst 11199 150 10883 11200 11202
subst 11174 11175 11150 11198 11203
refl 10827
law 11205
subst 11173 10826 11150 11204 11206
subst 10832 11151 11085 11172 11207
subst 10832 11085 10834 11149 11208
subst 10832 10834 10829 11083 11209
mp 10830 10831 11210
intro 11211
mp 10824 10825 11212
intro 11213
mp 10818 2225 11214
intro 11215
gen 11216
mp 10473 2225 11217
intro 11218
dne 11219
mp 10808 2225 11220
intro 11221
gen 11222
mp 10476 2225 11223
intro 11224
dne 11225
mp 10800 2225 11226
intro 11227
gen 11228
mp 1367 2225 11229
intro 11230
dne 11231
mp 10793 2225 11232
intro 11233
gen 11234
mp 1370 2225 11235
intro 11236
dne 11237
intro 11238
intro 11239
gen 11240
gen 11241
gen 11242
gen 11243
mp 1393 10786 11244
intro 11245
+ 127 161
= 1396 11247
imp 11248 89
all 11249
imp 11250 89
= 1396 161
imp 11252 89
all 11253
imp 11254 89
= 1363 5601
imp 11256 89
all 11257
imp 11258 89
imp 11259 6988
imp 2343 11260
= 7000 18
imp 11262 89
all 11263
imp 11264 89
imp 11265 7008
imp 7013 11266
all 11267
spec 1347 127 2225
spec 11268 17 11269
spec 11261 163 11270
= 163 163
spec 11253 5 2225
refl 163
law 11274
mp 11272 11273 11275
intro 11276
mp 11255 11271 11277
= 341 1349
spec 11249 1 2225
= 1 11247
refl 1349
law 11282
subst 11281 1349 1350 2225 11283
+ 0 1394
= 1 11285
= 11285 1
+ 0 1788
spec 3 1788 2225
= 11285 2
refl 1350
law 11291
subst 11290 341 1788 5481 11292
subst 11287 11288 1788 11289 11293
subst 11286 1350 1788 11294 11292
subst 4801 1788 1350 11295 5481
subst 4801 1350 1349 11284 11296
mp 11279 11280 11297
intro 11298
mp 11251 11278 11299
mp 1421 2225 11300
intro 11301
gen 11302
mp 1353 2225 11303
intro 11304
dne 11305
mp 345 2225 11306
intro 11307
gen 11308
mp 1356 2225 11309
intro 11310
dne 11311
intro 11312
gen 11313
gen 11314
mp 1360 11246 11315
intro 11316
+ 5 17
= 341 11318
imp 11319 89
all 11320
imp 11321 89
= 1396 18
imp 11323 89
all 11324
imp 11325 89
imp 11326 1877
imp 8035 11327
= 1363 18
imp 11329 89
all 11330
imp 11331 89
imp 11332 2343
imp 8044 11333
all 11334
spec 1342 17 2225
spec 11335 1 11336
spec 11328 5 11337
mp 1042 11338 2225
spec 4128 1 4129
subst 1877 8 13 11340 2225
mp 11322 11339 11341
intro 11342
intro 11343
gen 11344
gen 11345
gen 11346
mp 1348 11317 11347
intro 11348
+ 127 17
= 1396 11350
imp 11351 89
all 11352
imp 5944 89
+ 142 127
+ 11355 1
= 11356 142
imp 11357 89
all 11358
imp 11359 89
spec 102 142 2225
subst 7013 0 17 4081 11361
intro 11362
= 128 0
imp 11364 89
all 11365
imp 11366 89
spec 1249 17 2225
+ 127 142
+ 11369 1
+ 0 142
= 11370 11371
imp 11372 89
all 11373
imp 11374 89
+ 0 5
= 5602 11376
imp 11377 89
all 11378
imp 11379 89
= 143 0
imp 11381 89
all 11382
imp 11383 89
imp 11380 11384
+ 562 1
= 11386 18
imp 11387 89
all 11388
imp 11389 89
imp 11390 2882
all 11391
spec 181 17 2225
spec 11392 0 11393
spec 11385 127 11394
= 11356 11371
imp 11396 89
all 11397
imp 11398 89
= 11370 11355
imp 11400 89
all 11401
imp 11402 89
+ 142 282
+ 11404 1
+ 282 142
= 11405 11406
imp 11407 89
all 11408
imp 11409 89
+ 11406 1
= 11411 5
imp 11412 89
all 11413
imp 11414 89
= 11405 5
imp 11416 89
all 11417
imp 11418 89
imp 11415 11419
imp 11410 11420
+ 0 127
+ 282 599
+ 11423 1
= 11424 17
imp 11425 89
all 11426
imp 11427 89
= 11424 5
imp 11429 89
all 11430
imp 11431 89
imp 123 11432
imp 11428 11433
all 11434
+ 17 127
spec 140 11436 2225
spec 11435 11350 11437
spec 11421 11422 11438
= 11436 11350
= 11369 1
imp 11441 11419
spec 125 11436 2225
spec 11442 11350 11443
= 1 11355
spec 3406 17 3407
refl 11350
law 11447
subst 11445 11350 11436 11446 11448
mp 11440 11444 11449
mp 11403 11439 11450
= 143 11371
imp 11452 89
all 11453
imp 11454 89
= 11411 282
imp 11456 89
all 11457
imp 11458 89
imp 2886 11415
imp 11459 11460
+ 599 282
+ 11462 1
= 11463 17
imp 11464 89
all 11465
imp 11466 89
= 11463 5
imp 11468 89
all 11469
imp 11470 89
imp 123 11471
imp 11467 11472
all 11473
spec 140 11350 2225
spec 11474 127 11475
spec 11461 11422 11476
mp 11360 11477 2225
= 127 11422
spec 3616 11422 3617
= 1 11371
spec 3 127 2225
refl 11422
law 11483
subst 11481 11422 127 11482 11484
mp 11479 11480 11485
mp 11455 11478 11486
mp 11399 11451 11487
mp 11375 11395 11488
mp 11367 11368 11489
mp 1275 11363 11490
intro 11491
= 9513 142
imp 11493 89
all 11494
imp 11495 89
= 11356 1361
imp 11497 89
all 11498
imp 11499 89
= 11411 2987
imp 11501 89
all 11502
imp 11503 89
= 2988 5
imp 11505 89
all 11506
imp 11507 89
imp 11508 11415
imp 11504 11509
spec 11474 1396 11475
spec 11510 127 11511
= 11350 1396
= 11355 1
imp 11514 11415
spec 125 11350 2225
spec 11515 1396 11516
= 1 1361
refl 1396
law 11519
subst 11518 1396 11350 2225 11520
mp 11513 11517 11521
mp 11500 11512 11522
= 2974 142
imp 11524 89
all 11525
imp 11526 89
= 9513 2973
imp 11528 89
all 11529
imp 11530 89
= 2988 4733
imp 11532 89
all 11533
imp 11534 89
+ 4733 1
= 11536 5
imp 11537 89
all 11538
imp 11539 89
imp 11540 11508
imp 11535 11541
+ 4913 1
= 11543 17
imp 11544 89
all 11545
imp 11546 89
= 11543 5
imp 11548 89
all 11549
imp 11550 89
imp 123 11551
imp 11547 11552
all 11553
spec 140 1396 2225
spec 11554 1394 11555
spec 11542 127 11556
= 3669 606
imp 11558 89
all 11559
imp 11560 89
= 3675 9093
imp 11562 89
all 11563
imp 11564 89
imp 123 11565
imp 11561 11566
all 11567
= 7700 127
imp 11569 89
all 11570
imp 11571 89
+ 10837 1
= 11573 163
imp 11574 89
all 11575
imp 11576 89
imp 123 11577
imp 11572 11578
all 11579
all 11580
spec 172 142 2225
spec 11581 142 11582
spec 11568 1 11583
spec 3667 5 11584
spec 107 142 2225
mp 2972 11585 11586
imp 375 367
spec 221 5 2225
spec 11588 1 11589
mp 215 11590 2225
mp 219 11587 11591
mp 11531 11557 11592
= 1394 127
= 2973 1
imp 11595 11540
spec 125 1394 2225
spec 11596 127 11597
mp 11594 11598 2225
mp 11527 11593 11599
mp 11496 11523 11600
mp 11360 11492 11601
mp 11354 2225 11602
intro 11603
= 7000 142
imp 11605 89
all 11606
imp 11607 89
spec 11606 1 2225
= 9074 11355
+ 1 3661
= 11611 3391
= 3661 142
imp 11612 11613
+ 1 3674
= 11615 13
= 3674 5
imp 11616 11617
all 11618
spec 46 1363 2225
spec 11619 127 11620
spec 11614 142 11621
= 10179 1
+ 2973 1363
+ 4733 3661
= 11625 1
* 282 25
* 599 150
= 11628 1
= 11628 7000
refl 11627
law 11631
subst 11630 25 5 2225 11632
subst 11629 1361 11355 2225 11633
= 1 11628
* 599 128
+ 4733 7000
= 11636 11637
* 606 8
+ 9093 7036
= 11639 11640
all 11641
spec 74 282 2225
spec 11642 17 11643
spec 11638 1 11644
subst 11635 11627 11624 11645 11632
subst 11626 11627 11355 11634 11646
= 10179 11611
= 1 4733
refl 2973
law 11650
subst 11649 2973 142 2225 11651
refl 9074
law 11653
subst 11648 142 2973 11652 11654
subst 11623 11624 11355 11647 11655
mp 11610 11622 11656
mp 5942 11609 11657
intro 11658
mp 11608 2225 11659
intro 11660
gen 11661
mp 122 2225 11662
intro 11663
dne 11664
mp 11354 2225 11665
intro 11666
mp 215 11604 11667
intro 11668
dne 11669
mp 11354 2225 11670
intro 11671
gen 11672
mp 11353 2225 11673
intro 11674
dne 11675
mp 8035 2225 11676
intro 11677
gen 11678
mp 344 2225 11679
intro 11680
dne 11681
intro 11682
intro 11683
gen 11684
gen 11685
gen 11686
mp 1343 11349 11687
intro 11688
mp 1318 2225 2225
intro 11690
intro 11691
mp 1320 2225 11692
intro 11693
dne 11694
mp 371 2225 2225
intro 11696
intro 11697
mp 1317 11695 11698
intro 11699
dne 11700
mp 371 2225 11701
mp 1320 2225 6877
intro 11703
dne 11704
mp 503 2225 11705
imp 584 503
imp 455 11707
all 11708
imp 11709 89
imp 8125 11710
imp 11711 89
imp 11712 89
imp 6051 11713
mp 11712 2225 2225
intro 11715
intro 11716
mp 11714 2225 11717
intro 11718
dne 11719
mp 11709 2225 2225
intro 11721
intro 11722
mp 11711 11720 11723
intro 11724
dne 11725
spec 11708 1 11726
mp 584 11727 2225
mp 503 11728 2225
intro 11729
intro 11730
gen 11731
mp 1324 11706 11732
intro 11733
mp 1327 11702 11734
intro 11735
intro 11736
gen 11737
gen 11738
gen 11739
mp 1334 11689 11740
intro 11741
imp 1289 89
all 11743
imp 11744 89
imp 9297 89
all 11746
imp 11747 89
spec 11746 1 2225
imp 1463 9297
imp 1504 9327
all 11751
imp 9419 9353
all 11753
all 11754
spec 1293 127 2225
spec 11755 17 11756
spec 11752 5 11757
spec 11750 1 11758
mp 1265 11759 2225
mp 1289 11749 11760
intro 11761
mp 11748 2225 11762
intro 11763
gen 11764
mp 1267 2225 11765
intro 11766
dne 11767
mp 11745 2225 11768
intro 11769
gen 11770
mp 1270 9967 11771
intro 11772
dne 11773
mp 1310 2225 11774
intro 11775
= 5 5
imp 206 11777
+ 59 17
= 11779 17
imp 11780 89
all 11781
imp 11782 89
imp 11783 89
imp 201 11784
imp 11785 89
imp 332 11786
imp 11787 89
imp 11778 11788
imp 11789 89
spec 1308 5 2225
intro 3906
mp 11778 2225 11792
mp 11787 11793 10031
intro 11794
mp 11790 11791 11795
intro 11796
mp 1310 2225 11797
intro 11798
mp 207 11776 11799
intro 11800
dne 11801
gen 11802
gen 11803
mp 1312 11742 11804
intro 11805
mp 1277 2225 10065
mp 510 2225 10059
spec 1280 5 2225
mp 1264 2225 9434
intro 11810
dne 11811
mp 1262 11809 11812
intro 11813
mp 1282 11808 11814
intro 11815
intro 11816
mp 1286 11807 11817
intro 11818
intro 11819
gen 11820
gen 11821
gen 11822
gen 11823
mp 1294 11806 11824
intro 11825
spec 425 1 2225
mp 332 11827 2225
imp 9207 89
all 11829
imp 11830 89
imp 9220 89
all 11832
imp 11833 89
subst 1203 5 208 2225 3906
= 7 183
imp 11836 89
all 11837
imp 11838 89
+ 9768 5
= 11840 142
imp 11841 89
all 11842
imp 11843 89
imp 11844 89
imp 11839 11845
imp 11846 89
imp 11847 89
all 11848
spec 403 1 2225
spec 402 17 11850
+ 2132 1
= 11852 282
imp 11853 89
imp 8856 11854
imp 11855 89
imp 11856 89
all 11857
imp 11858 89
imp 11859 89
all 11860
imp 11861 89
= 7 650
imp 11863 89
all 11864
imp 11865 89
+ 655 1
= 11867 599
imp 11868 89
imp 11866 11869
imp 11870 89
imp 11871 89
all 11872
imp 11873 89
imp 11874 89
all 11875
imp 11876 89
spec 11875 1 2225
imp 673 11842
imp 11879 89
spec 11857 5 2225
mp 673 2225 2225
mp 11841 11882 2225
intro 11883
mp 11880 11881 11884
intro 11885
mp 11859 11878 11886
intro 11887
mp 11877 2225 11888
intro 11889
gen 11890
mp 11843 2225 11891
intro 11892
dne 11893
intro 11894
mp 11844 2225 2225
intro 11896
intro 11897
mp 11846 2225 11898
intro 11899
dne 11900
mp 11844 11895 11901
intro 11902
mp 11839 2225 2225
intro 11904
intro 11905
mp 11846 2225 11906
intro 11907
dne 11908
mp 11839 11903 11909
intro 11910
mp 11847 11911 2225
mp 11862 2225 11912
intro 11913
gen 11914
mp 11849 11851 11915
intro 11916
dne 11917
subst 11834 208 5 11835 11918
mp 11831 2225 11919
intro 11920
gen 11921
mp 211 11828 11922
intro 11923
dne 11924
intro 11925
gen 11926
gen 11927
mp 1274 11826 11928
intro 11929
mp 102 2225 8552
spec 92 1 2225
mp 92 2225 11932
intro 2225
intro 11934
gen 11935
mp 1253 11933 11936
intro 11937
mp 1256 11931 11938
intro 11939
gen 11940
mp 1260 11930 11941
intro 11942
spec 229 1 2225
spec 228 0 11944
mp 1248 11945 2225
mp 112 11946 3282
intro 11947
gen 11948
mp 1250 11943 11949
intro 11950
mp 1003 2225 2225
intro 11952
intro 11953
mp 1005 2225 11954
intro 11955
dne 11956
spec 1002 5 11957
mp 927 11958 2225
= 51 5
spec 3029 5 3030
mp 1127 2225 2225
intro 11962
intro 11963
mp 1208 2225 11964
intro 11965
dne 11966
mp 1127 11961 11967
subst 1203 5 51 2225 3906
mp 11960 11968 11969
intro 11970
mp 1118 11959 11971
intro 11972
mp 1237 2225 11973
mp 1238 11974 8281
intro 11975
intro 11976
intro 11977
gen 11978
gen 11979
mp 1245 11951 11980
intro 11981
imp 466 1235
all 11983
all 11984
= 7 6
imp 11986 89
all 11987
imp 11988 89
imp 11839 1235
spec 11984 208 2225
spec 11990 1 11991
spec 107 208 2225
mp 11989 11992 11993
gen 11994
intro 11995
all 11990
imp 11984 11997
all 11998
= 7 0
imp 12000 89
all 12001
imp 12002 89
imp 12003 1235
all 12004
ind 11984
spec 196 1 2225
imp 112 201
imp 266 12008
spec 8871 0 8872
spec 12009 1 12010
mp 12003 12011 2225
mp 112 12012 3282
mp 195 12007 12013
intro 12014
dne 12015
intro 12016
gen 12017
mp 12005 12006 12018
spec 1037 1 2225
spec 3865 1 3866
mp 332 12021 9966
subst 946 51 1 2225 3884
mp 946 2225 12023
intro 12024
mp 3028 12022 12025
mp 998 12020 12026
mp 1007 12027 2225
imp 5930 89
imp 510 1235
spec 12030 1 2225
mp 466 12031 2225
spec 3029 1 3030
mp 998 12033 2225
subst 1000 1 51 2225 3288
mp 3027 12034 12035
intro 12036
mp 999 12032 12037
imp 584 89
imp 1006 12039
imp 12040 89
imp 12041 89
all 12042
imp 12043 89
spec 12042 1 2225
imp 1042 927
imp 8125 12046
spec 1045 5 6054
spec 12047 17 12048
mp 371 12049 2225
mp 8125 12050 2225
mp 503 6883 12051
intro 12052
mp 5928 12045 12053
intro 12054
intro 12055
mp 1230 2225 11698
intro 12057
dne 12058
mp 371 12056 12059
intro 12060
mp 1230 2225 6885
intro 12062
dne 12063
mp 1006 12061 12064
intro 12065
mp 1231 12066 2225
mp 12044 2225 12067
intro 12068
gen 12069
mp 1233 12038 12070
intro 12071
dne 12072
intro 12073
mp 466 2225 2225
intro 12075
intro 12076
mp 1028 2225 12077
intro 12078
dne 12079
mp 466 12074 12080
intro 12081
mp 998 2225 2225
intro 12083
intro 12084
mp 1028 2225 12085
intro 12086
dne 12087
mp 998 12082 12088
intro 12089
mp 1029 2225 2225
intro 12091
intro 12092
mp 1031 2225 12093
intro 12094
dne 12095
mp 1029 12090 12096
intro 12097
mp 1031 2225 11698
intro 12099
dne 12100
mp 371 12098 12101
intro 12102
mp 1032 12103 2225
mp 12029 2225 12104
intro 12105
gen 12106
mp 1034 12028 12107
intro 12108
dne 12109
mp 1234 2225 12110
intro 12111
imp 92 89
imp 1006 12113
imp 12114 89
spec 1232 1 2225
mp 92 6883 11932
intro 12117
mp 12115 12116 12118
intro 12119
mp 1234 2225 12120
intro 12121
mp 1007 12112 12122
intro 12123
dne 12124
mp 1234 2225 12125
intro 12126
* 246 1
= 12128 5
imp 12129 89
all 12130
imp 12131 89
imp 12132 89
imp 1229 12133
imp 12134 89
spec 1232 246 2225
mp 1229 2225 2225
spec 102 246 2225
subst 12132 0 1 10027 12138
mp 12132 12137 12139
intro 12140
mp 12135 12136 12141
intro 12142
mp 1234 2225 12143
intro 12144
mp 207 12127 12145
intro 12146
dne 12147
intro 12148
intro 12149
imp 1458 1235
spec 12151 1 2225
imp 136 201
imp 827 12153
spec 8871 5 8872
spec 12154 17 12155
mp 466 12156 2225
= 752 6
imp 12158 89
all 12159
imp 12160 89
imp 12161 136
spec 355 5 2225
spec 12162 17 12163
mp 673 12164 2225
mp 462 12157 12165
mp 510 12152 12166
intro 12167
gen 12168
mp 11984 12150 12169
intro 12170
gen 12171
intro 12172
gen 12173
mp 11999 12019 12174
mp 11985 11996 12175
mp 1236 11982 12176
intro 12177
= 8 51
imp 12179 89
all 12180
imp 12181 89
imp 1222 89
imp 12182 12183
imp 998 12184
all 12185
s 246
+ 12187 1
* 246 246
= 12188 12189
imp 12190 89
all 12191
imp 12192 89
= 12188 1068
imp 12194 89
all 12195
imp 12196 89
imp 219 12183
imp 998 12198
all 12199
imp 12200 1229
imp 12197 12201
imp 1218 12202
spec 1213 246 2225
spec 12203 51 12204
+ 246 0
= 12206 246
spec 1216 0 2225
= 12206 1
refl 246
law 12210
subst 1223 246 3765 3809 12211
+ 3765 0
add0 3765
law 12214
+ 1 0
= 12206 12216
refl 12206
law 12218
subst 12217 246 3765 3809 12219
subst 12209 12213 3765 12215 12220
subst 12209 3765 246 12212 12221
mp 12207 12208 12222
intro 12223
mp 1218 12205 12224
+ 12187 51
= 12226 12189
spec 12191 51 2225
= 12226 1
+ 51 3765
+ 51 12230
= 1 12189
= 12189 1
* 3765 3765
= 12234 1
+ 3765 3765
+ 3765 1
+ 51 319
= 12237 12238
+ 4122 1
+ 51 8
= 12240 12241
all 12242
spec 23 51 2225
spec 12243 51 12244
spec 12239 3765 12245
* 51 3765
+ 12247 12247
= 12248 1
+ 3765 12247
= 12250 12237
= 12247 1
+ 1054 1054
= 12253 1
+ 51 1054
= 12255 319
spec 56 51 2225
refl 12255
law 12258
subst 12256 1054 51 12257 12259
+ 1 1054
= 12253 12261
refl 12253
law 12263
subst 12262 1054 51 12257 12264
subst 12254 12255 3765 12260 12265
* 51 319
+ 1054 55
= 12267 12268
* 51 8
+ 248 55
= 12270 12271
all 12272
spec 74 51 2225
spec 12273 51 12274
spec 12269 51 12275
subst 12252 12253 3765 12266 12276
refl 12250
law 12278
subst 12251 12247 3765 12277 12279
+ 1 12247
= 12248 12281
refl 12248
law 12283
subst 12282 12247 3765 12277 12284
subst 12249 12250 12236 12280 12285
* 3765 1
+ 55 55
= 12287 12288
* 4122 1
+ 55 59
= 12290 12291
all 12292
spec 80 51 2225
spec 12293 51 12294
spec 12289 3765 12295
subst 12235 12248 12236 12286 12296
subst 12235 12236 12231 12246 12297
* 3765 246
= 12299 12287
refl 12299
law 12301
subst 12300 246 3765 3809 12302
= 12189 3754
refl 12189
law 12305
subst 12304 246 3765 3809 12306
subst 12233 12299 12234 12303 12307
subst 12233 12234 12231 12298 12308
subst 12232 12189 12231 12309 12306
+ 12230 51
= 12311 1
+ 3765 51
+ 51 12313
= 12314 319
spec 12239 51 12245
refl 12314
law 12317
subst 12315 12313 12230 12316 12318
+ 12230 1
+ 51 12237
= 12320 12321
spec 12243 3765 12244
spec 12322 51 12323
subst 12312 12314 12231 12319 12324
+ 1 51
= 12226 12326
= 12187 1
s 3765
= 1 12313
= 12313 1
s 12213
= 12332 208
refl 12332
law 12334
subst 12333 12213 3765 12215 12335
addS 3765 0
law 12337
subst 12331 12332 12329 12336 12338
refl 12313
law 12340
subst 12330 12313 12329 12339 12341
= 12187 208
refl 12187
law 12344
subst 12343 246 3765 3809 12345
subst 12328 12329 12313 12342 12346
subst 12328 12313 12230 12316 12347
refl 12226
law 12349
subst 12327 12187 12230 12348 12350
subst 12229 12311 12231 12325 12351
subst 12229 12231 12189 12310 12352
mp 12227 12228 12353
intro 12354
mp 12193 12225 12355
imp 123 998
imp 1127 12357
all 12358
spec 140 246 2225
spec 12359 1 12360
spec 12358 51 12361
mp 998 12362 2225
mp 12182 12363 2225
mp 6965 6966 12364
intro 12365
intro 12366
intro 12367
gen 12368
mp 12186 12356 12369
mp 1229 12178 12370
intro 12371
= 1074 142
imp 12373 89
all 12374
imp 12375 89
= 649 1068
imp 12377 89
all 12378
imp 12379 89
imp 12380 89
imp 12376 12381
imp 12382 89
imp 12383 123
all 12384
imp 12385 1199
imp 998 12386
all 12387
imp 12388 89
imp 1127 12389
imp 12390 89
imp 1209 12391
imp 12391 1209
imp 12393 89
imp 12392 12394
spec 1197 5 2225
mp 12393 2225 2225
intro 12397
intro 12398
mp 12395 12396 12399
intro 12400
dne 12401
imp 367 12039
imp 998 12403
spec 12404 1 2225
mp 998 12405 2225
imp 7708 89
imp 12407 367
spec 1064 5 2225
spec 12408 1 12409
imp 12383 89
all 12411
spec 1115 17 2225
= 649 142
imp 12414 89
all 12415
imp 12416 89
spec 196 127 2225
* 386 386
+ 12419 1
= 12420 142
imp 12421 89
all 12422
imp 12423 89
= 649 12419
imp 12425 89
all 12426
imp 12427 89
* 648 648
= 2131 12429
imp 12430 89
all 12431
imp 12432 89
+ 12429 1
= 12434 5
imp 12435 89
all 12436
imp 12437 89
imp 12438 9924
imp 12433 12439
= 2183 17
imp 12441 89
all 12442
imp 12443 89
= 2183 5
imp 12445 89
all 12446
imp 12447 89
imp 123 12448
imp 12444 12449
all 12450
* 183 183
spec 140 386 2225
spec 12451 12452 12453
spec 12440 127 12454
mp 12428 12455 2225
= 12420 427
imp 12457 89
all 12458
imp 12459 89
= 12434 1163
imp 12461 89
all 12462
imp 12463 89
= 1164 5
imp 12465 89
all 12466
imp 12467 89
imp 12468 12438
imp 12464 12469
* 650 650
+ 12471 1
= 12472 17
imp 12473 89
all 12474
imp 12475 89
= 12472 5
imp 12477 89
all 12478
imp 12479 89
imp 123 12480
imp 12476 12481
all 12482
* 1 1
spec 140 12452 2225
spec 12483 12484 12485
spec 12470 127 12486
= 12434 69
imp 12488 89
all 12489
imp 12490 89
imp 7718 12491
imp 7714 12492
= 2131 127
imp 12494 89
all 12495
imp 12496 89
+ 7512 1
= 12498 163
imp 12499 89
all 12500
imp 12501 89
imp 123 12502
imp 12497 12503
all 12504
= 2183 127
imp 12506 89
all 12507
imp 12508 89
* 876 17
+ 12510 1
= 12511 163
imp 12512 89
all 12513
imp 12514 89
imp 123 12515
imp 12509 12516
all 12517
all 12518
spec 172 183 2225
spec 12519 1 12520
spec 12505 183 12521
spec 12493 1 12522
imp 136 7718
imp 1136 12524
= 2131 17
imp 12526 89
all 12527
imp 12528 89
imp 123 9924
imp 12529 12530
all 12531
spec 140 183 2225
spec 12532 5 12533
spec 12525 1 12534
mp 8868 12535 2225
= 1074 282
imp 12537 89
all 12538
imp 12539 89
= 2131 1068
imp 12541 89
all 12542
imp 12543 89
imp 12544 89
imp 12540 12545
imp 12546 89
imp 12547 136
spec 12548 1 2225
mp 12383 12549 2225
mp 123 12536 12550
mp 7708 12523 12551
mp 7708 12552 12551
mp 12460 12487 12553
mp 12376 2225 2225
intro 12555
intro 12556
mp 12382 2225 12557
intro 12558
dne 12559
mp 12376 12554 12560
mp 12424 12456 12561
mp 12417 12418 12562
mp 89 2225 12563
intro 12564
gen 12565
mp 12412 12413 12566
intro 12567
dne 12568
intro 12569
mp 1062 12410 12570
mp 219 12406 12571
mp 503 12572 2225
intro 12573
intro 12574
intro 12575
gen 12576
mp 12388 11962 12577
intro 12578
mp 12391 12402 12579
intro 12580
intro 12581
intro 12582
gen 12583
gen 12584
mp 1214 12372 12585
intro 12586
mp 1005 2225 12085
intro 12588
dne 12589
mp 998 2225 12590
imp 1179 89
all 12592
spec 1115 5 2225
imp 7708 1007
imp 1696 12595
imp 1042 12596
spec 1131 5 2225
spec 12597 17 12598
mp 8125 12599 2225
mp 1127 12600 2225
imp 201 7708
imp 9752 12602
spec 7721 208 7722
spec 12603 17 12604
imp 136 12161
spec 190 5 2225
spec 12606 1 12607
imp 12383 136
spec 12609 1 2225
mp 1179 12610 2225
mp 123 12608 12611
mp 188 12605 12612
imp 12383 1458
spec 1161 17 2225
mp 1696 12615 3037
spec 12614 1 12616
mp 1179 12617 2225
mp 510 12613 12618
mp 827 12601 12619
mp 1702 12620 2225
mp 89 2225 12621
intro 12622
gen 12623
mp 12593 12594 12624
intro 12625
dne 12626
intro 12627
intro 12628
intro 12629
gen 12630
mp 1189 12591 12631
intro 12632
intro 12633
mp 1193 2225 12634
mp 998 12020 2225
mp 1007 12636 2225
imp 12547 123
all 12638
imp 12639 12039
imp 998 12640
spec 12641 1 2225
spec 1025 1 2225
spec 1024 17 12643
= 64 17
spec 501 5 2225
= 8112 1
subst 12647 59 17 2225 8031
mp 12645 12646 12648
intro 12649
mp 503 12644 12650
mp 1696 3182 2225
mp 580 10045 12652
mp 3690 12653 4081
intro 12654
mp 1594 12651 12655
mp 206 12656 9963
intro 12657
mp 2619 9962 12658
mp 332 12021 12659
imp 7708 1507
spec 204 5 2225
spec 12661 17 12662
mp 827 12663 2225
subst 5290 51 1 12035 5294
subst 5289 59 5 12665 5297
subst 1506 59 17 2225 12666
mp 1544 12664 12667
intro 12668
mp 946 12669 12023
intro 12670
mp 3028 12660 12671
mp 998 12642 12672
= 1164 142
imp 12674 89
all 12675
imp 12676 89
* 127 127
+ 12678 1
= 12679 282
imp 12680 89
all 12681
imp 12682 89
imp 12683 12548
= 1164 599
imp 12685 89
all 12686
imp 12687 89
= 1074 599
imp 12689 89
all 12690
imp 12691 89
= 2183 1068
imp 12693 89
all 12694
imp 12695 89
imp 12696 89
imp 12692 12697
imp 12698 89
imp 12699 123
imp 12688 12700
all 12701
spec 1183 127 2225
spec 12702 5 12703
spec 12684 1 12704
all 1461
imp 12706 89
= 1164 436
imp 12708 89
all 12709
imp 12710 89
= 12679 1490
imp 12712 89
all 12713
imp 12714 89
= 12679 5
imp 12716 89
all 12717
imp 12718 89
imp 2875 12719
imp 12715 12720
* 142 142
+ 12722 1
= 12723 17
imp 12724 89
all 12725
imp 12726 89
= 12723 5
imp 12728 89
all 12729
imp 12730 89
imp 123 12731
imp 12727 12732
all 12733
spec 140 427 2225
spec 12734 69 12735
spec 12721 127 12736
= 128 142
imp 12738 89
all 12739
imp 12740 89
= 12679 1394
imp 12742 89
all 12743
imp 12744 89
imp 136 12745
imp 12741 12746
= 143 282
imp 12748 89
all 12749
imp 12750 89
= 162 1361
imp 12752 89
all 12753
imp 12754 89
imp 123 12755
imp 12751 12756
all 12757
= 2974 163
imp 12759 89
all 12760
imp 12761 89
imp 123 12762
imp 4569 12763
all 12764
all 12765
spec 172 5 2225
spec 12766 17 12767
spec 12758 5 12768
spec 12747 5 12769
imp 132 89
imp 722 89
imp 12772 451
spec 221 17 2225
spec 12773 5 12774
mp 12771 12775 2225
mp 462 12770 12776
mp 3139 12777 3185
mp 12711 12737 12778
= 69 127
spec 3007 127 3008
mp 12780 12781 2225
mp 12707 12779 12782
mp 12677 12705 12783
mp 12383 12784 2225
intro 12785
gen 12786
mp 12385 12673 12787
mp 503 12788 12650
mp 89 2225 12789
intro 12790
all 12609
spec 12641 5 2225
mp 1127 12793 2225
= 12679 142
imp 12795 89
all 12796
imp 12797 89
= 12723 282
imp 12799 89
all 12800
imp 12801 89
imp 12547 722
imp 12802 12803
spec 12702 17 12703
spec 12804 1 12805
= 12679 436
imp 12807 89
all 12808
imp 12809 89
= 12723 1490
imp 12811 89
all 12812
imp 12813 89
imp 2875 12731
imp 12814 12815
* 282 282
+ 12817 1
= 12818 17
imp 12819 89
all 12820
imp 12821 89
= 12818 5
imp 12823 89
all 12824
imp 12825 89
imp 123 12826
imp 12822 12827
all 12828
spec 140 1163 2225
spec 12829 69 12830
spec 12816 127 12831
= 12723 1394
imp 12833 89
all 12834
imp 12835 89
imp 722 12836
imp 2962 12837
spec 2981 17 2998
spec 12838 5 12839
mp 2958 12840 3001
mp 132 12841 2225
mp 12810 12832 12842
mp 12707 12843 12782
mp 12798 12806 12844
mp 12383 12845 2225
intro 12846
gen 12847
mp 12792 12794 12848
mp 8125 12849 2225
mp 89 2225 12850
intro 12851
mp 215 12791 12852
intro 12853
dne 12854
mp 89 2225 12855
intro 12856
gen 12857
mp 370 2225 12858
intro 12859
dne 12860
intro 12861
mp 466 12862 12080
intro 12863
mp 998 12864 12088
intro 12865
mp 1029 12866 12096
intro 12867
mp 371 12868 12101
intro 12869
mp 1032 12870 2225
mp 89 2225 12871
intro 12872
gen 12873
mp 1034 12637 12874
intro 12875
dne 12876
intro 12877
dne 12878
intro 12879
mp 1189 2225 2225
intro 12881
intro 12882
mp 1191 2225 12883
intro 12884
dne 12885
mp 1189 12880 12886
intro 12887
mp 1191 2225 12085
intro 12889
dne 12890
mp 998 12888 12891
intro 12892
mp 1192 12893 2225
intro 12894
mp 1194 12635 12895
intro 12896
gen 12897
mp 1198 12587 12898
intro 12899
spec 1064 1 2225
spec 1063 5 12901
= 752 127
imp 12903 89
all 12904
imp 12905 89
spec 196 17 2225
+ 1068 1
= 12908 127
imp 12909 89
all 12910
imp 12911 89
= 649 12452
imp 12913 89
all 12914
imp 12915 89
+ 12452 1
= 12917 5
imp 12918 89
all 12919
imp 12920 89
imp 12921 7718
imp 12916 12922
* 208 208
spec 12532 12924 12533
spec 12923 17 12925
mp 1176 2225 2225
intro 12927
intro 12928
mp 1178 2225 12929
intro 12930
dne 12931
mp 1176 12926 12932
= 12908 1163
imp 12934 89
all 12935
imp 12936 89
= 12917 12678
imp 12938 89
all 12939
imp 12940 89
imp 12719 12921
imp 12941 12942
= 12420 17
imp 12944 89
all 12945
imp 12946 89
= 12420 5
imp 12948 89
all 12949
imp 12950 89
imp 123 12951
imp 12947 12952
all 12953
spec 140 12924 2225
spec 12954 427 12955
spec 12943 17 12956
= 12917 163
imp 12958 89
all 12959
imp 12960 89
imp 201 12961
imp 827 12962
= 752 142
imp 12964 89
all 12965
imp 12966 89
* 386 17
+ 12968 1
= 12969 1394
imp 12970 89
all 12971
imp 12972 89
imp 123 12973
imp 12967 12974
all 12975
* 648 17
+ 12977 1
= 12978 163
imp 12979 89
all 12980
imp 12981 89
imp 123 12982
imp 1136 12983
all 12984
all 12985
spec 172 208 2225
spec 12986 5 12987
spec 12976 208 12988
spec 12963 5 12989
mp 466 12990 2225
mp 466 12991 2225
mp 12937 12957 12992
mp 1168 12993 2225
mp 12912 12933 12994
mp 12906 12907 12995
intro 12996
mp 1027 12902 12997
intro 12998
intro 12999
gen 13000
gen 13001
gen 13002
mp 1184 12900 13003
intro 13004
imp 1179 510
imp 1696 13006
spec 1158 5 2225
spec 13007 1 13008
mp 1127 13009 2225
mp 1093 13010 2225
intro 13011
gen 13012
intro 13013
gen 13014
mp 1162 13005 13015
intro 13016
imp 375 510
spec 646 5 2225
spec 13018 1 13019
= 184 17
imp 13021 89
all 13022
imp 13023 89
spec 196 5 2225
= 1164 17
imp 13026 89
all 13027
imp 13028 89
= 184 1163
imp 13030 89
all 13031
imp 13032 89
= 752 12678
imp 13034 89
all 13035
imp 13036 89
imp 12719 7708
imp 13037 13038
spec 7721 427 7722
spec 13039 5 13040
spec 1154 5 2225
mp 1127 13042 2225
mp 13033 13041 13043
= 1164 427
imp 13045 89
all 13046
imp 13047 89
= 12679 1163
imp 13049 89
all 13050
imp 13051 89
imp 12468 12719
imp 13052 13053
spec 12734 12484 12735
spec 13054 5 13055
= 12679 69
imp 13057 89
all 13058
imp 13059 89
imp 136 13060
imp 132 13061
spec 12766 1 12767
spec 170 5 13063
spec 13062 1 13064
mp 123 13065 2225
mp 123 13066 2225
mp 13048 13056 13067
mp 1086 2225 2225
intro 13069
intro 13070
mp 1092 2225 13071
intro 13072
dne 13073
mp 1086 13068 13074
mp 13029 13044 13075
mp 13024 13025 13076
intro 13077
mp 215 13020 13078
intro 13079
intro 13080
gen 13081
gen 13082
mp 1159 13017 13083
intro 13084
+ 249 1
= 13086 427
imp 13087 89
all 13088
imp 13089 89
= 7 249
imp 13091 89
all 13092
imp 13093 89
= 184 7598
imp 13095 89
all 13096
imp 13097 89
+ 7598 1
= 13099 5
imp 13100 89
all 13101
imp 13102 89
imp 13103 201
imp 13098 13104
s 55
spec 8871 13106 8872
spec 13105 12484 13107
= 208 13106
= 6 1
imp 13110 201
spec 125 208 2225
spec 13111 13106 13112
= 1 249
= 249 1
spec 15 1 2225
spec 14 51 13116
= 1 4127
= 4127 1
s 12216
= 4134 208
add0 1
law 13122
refl 13120
law 13124
subst 13121 12216 1 13123 13125
addS 1 0
law 13127
subst 13119 13120 208 13126 13128
refl 12326
law 13130
subst 13118 12326 208 13129 13131
= 249 208
refl 13106
law 13134
subst 13133 55 1 4184 13135
subst 13115 208 12326 13132 13136
subst 13115 12326 319 13117 13137
subst 13114 13106 319 13138 13135
subst 13110 12326 319 13117 13132
subst 13110 319 13106 13139 13140
mp 13109 13113 13141
mp 13094 13108 13142
= 13099 1163
imp 13144 89
all 13145
imp 13146 89
imp 12468 13103
imp 13147 13148
s 3089
+ 13150 1
= 13151 17
imp 13152 89
all 13153
imp 13154 89
= 13151 5
imp 13156 89
all 13157
imp 13158 89
imp 123 13159
imp 13155 13160
all 13161
spec 140 13106 2225
spec 13162 12484 13163
spec 13149 12484 13164
= 13099 69
imp 13166 89
all 13167
imp 13168 89
imp 123 13169
imp 328 13170
imp 1127 13171
= 13099 163
imp 13173 89
all 13174
imp 13175 89
imp 123 13176
imp 328 13177
imp 1696 13178
all 13179
all 13180
spec 1148 51 2225
spec 13181 1 13182
spec 13180 1 13183
spec 13172 1 13184
mp 998 13185 2225
spec 3174 1 3179
mp 3172 13187 3181
mp 998 13188 2225
mp 332 13186 13189
mp 107 13190 3860
mp 13090 13165 13191
= 12484 12484
= 427 1
imp 13194 12468
spec 125 12484 2225
spec 13195 12484 13196
refl 12484
law 13198
mp 13193 13197 13199
mp 1078 13192 13200
mp 13090 13143 13201
intro 13202
gen 13203
mp 1155 13085 13204
intro 13205
= 1138 12977
imp 13207 89
all 13208
imp 13209 89
* 650 127
= 1972 13211
imp 13212 89
all 13213
imp 13214 89
+ 13211 1
= 13216 5
imp 13217 89
all 13218
imp 13219 89
= 1972 5
imp 13221 89
all 13222
imp 13223 89
imp 13220 13224
imp 13215 13225
= 5394 17
imp 13227 89
all 13228
imp 13229 89
= 5394 5
imp 13231 89
all 13232
imp 13233 89
imp 123 13234
imp 13230 13235
all 13236
s 163
spec 140 13238 2225
spec 13237 2132 13239
spec 13226 70 13240
+ 161 51
+ 13242 1
= 13243 12977
imp 13244 89
all 13245
imp 13246 89
= 1138 13242
imp 13248 89
all 13249
imp 13250 89
+ 1970 51
= 1972 13252
imp 13253 89
all 13254
imp 13255 89
+ 13252 1
= 13257 5
imp 13258 89
all 13259
imp 13260 89
imp 13261 13224
imp 13256 13262
+ 163 51
spec 13237 13264 13239
spec 13263 2132 13265
= 13238 13264
= 1137 1
imp 13268 13224
spec 125 13238 2225
spec 13269 13264 13270
+ 51 1866
= 1 13242
= 13242 1
+ 1866 51
+ 1626 1
+ 1 1626
= 13276 13277
spec 15 1866 2225
spec 13278 51 13279
= 13242 12326
refl 13264
law 13282
subst 13281 163 1866 6531 13283
subst 13274 13275 13272 13280 13284
subst 13273 13264 13272 13285 13283
s 1866
+ 1626 51
= 1 13288
= 13288 1
+ 1866 0
s 13291
+ 1626 0
s 13293
= 13294 208
add0 1866
law 13296
refl 13292
law 13298
subst 13295 13291 1866 13297 13299
addS 1866 0
law 13301
subst 13290 13292 13287 13300 13302
refl 13275
law 13304
subst 13289 13275 13287 13303 13305
= 1137 208
refl 13238
law 13308
subst 13307 163 1866 6531 13309
subst 13268 13287 13275 13306 13310
subst 13268 13275 13272 13280 13311
subst 13268 13272 13264 13286 13312
mp 13267 13271 13313
mp 13251 13266 13314
+ 161 17
+ 13316 1
= 13317 12977
imp 13318 89
all 13319
imp 13320 89
= 13243 13316
imp 13322 89
all 13323
imp 13324 89
+ 1970 127
= 13257 13326
imp 13327 89
all 13328
imp 13329 89
+ 13326 1
= 13331 5
imp 13332 89
all 13333
imp 13334 89
imp 13335 13261
imp 13330 13336
+ 5392 51
+ 13338 1
= 13339 17
imp 13340 89
all 13341
imp 13342 89
= 13339 5
imp 13344 89
all 13345
imp 13346 89
imp 123 13347
imp 13343 13348
all 13349
+ 163 5
spec 140 13264 2225
spec 13350 13351 13352
spec 13337 2132 13353
= 162 161
imp 13355 89
all 13356
imp 13357 89
+ 1970 1
= 13359 1970
imp 13360 89
all 13361
imp 13362 89
+ 1970 5
= 13257 13364
imp 13365 89
all 13366
imp 13367 89
imp 332 13368
imp 13363 13369
+ 5392 1
= 13371 5392
imp 13372 89
all 13373
imp 13374 89
+ 5392 17
+ 13376 1
+ 5392 5
= 13377 13378
imp 13379 89
all 13380
imp 13381 89
imp 123 13382
imp 13375 13383
all 13384
* 606 282
+ 13386 1
= 13387 127
imp 13388 89
all 13389
imp 13390 89
+ 13386 17
+ 13392 1
= 13393 150
imp 13394 89
all 13395
imp 13396 89
imp 123 13397
imp 13391 13398
all 13399
all 13400
spec 159 163 2225
spec 13401 163 13402
spec 13385 51 13403
spec 13370 5 13404
spec 107 163 2225
mp 13358 13405 13406
mp 328 13407 2225
mp 13325 13354 13408
= 13351 2132
= 13316 1
imp 13411 13335
spec 125 13351 2225
spec 13412 2132 13413
+ 5 1866
= 1 12977
= 12977 1
* 3402 5
* 5577 17
= 13419 1
+ 248 163
+ 3079 161
= 13422 1
+ 5 163
+ 17 161
= 13425 25
refl 13424
law 13427
subst 13426 163 1866 6531 13428
+ 1 161
= 13422 13430
refl 13421
law 13432
subst 13431 248 5 3108 13433
subst 13423 13424 13415 13429 13434
* 5577 1
+ 55 1396
= 13436 13437
spec 12293 127 12294
spec 13438 5 13439
subst 13420 13421 13415 13435 13440
= 12977 6500
= 648 1
spec 3406 51 3407
= 1 5589
= 5589 1
+ 142 0
s 13447
= 13448 208
refl 3450
law 13450
subst 13449 3449 127 9250 13451
addS 127 0
law 13453
subst 13446 3450 386 13452 13454
refl 3444
law 13456
subst 13445 3444 386 13455 13457
subst 13443 3444 3402 13444 13458
refl 2132
law 13460
subst 13442 386 3402 13459 13461
subst 13417 13418 13415 13441 13462
subst 13416 2132 13415 13463 13461
+ 1866 5
spec 13278 5 13279
= 13316 42
refl 13351
law 13468
subst 13467 163 1866 6531 13469
subst 13411 13465 13415 13466 13470
subst 13411 13415 2132 13464 13471
mp 13410 13414 13472
mp 13321 13409 13473
mp 13247 13315 13474
mp 13210 13241 13475
= 2131 142
imp 13477 89
all 13478
imp 13479 89
= 13216 1394
imp 13481 89
all 13482
imp 13483 89
imp 136 13484
imp 13480 13485
= 2183 282
imp 13487 89
all 13488
imp 13489 89
= 12511 1361
imp 13491 89
all 13492
imp 13493 89
imp 123 13494
imp 13490 13495
all 13496
= 2231 127
imp 13498 89
all 13499
imp 13500 89
* 1830 17
+ 13502 1
= 13503 163
imp 13504 89
all 13505
imp 13506 89
imp 123 13507
imp 13501 13508
all 13509
all 13510
spec 172 386 2225
spec 13511 17 13512
spec 13497 5 13513
spec 13486 1 13514
mp 1136 13515 2225
mp 123 13516 2225
mp 12982 13476 13517
intro 13518
intro 13519
intro 13520
gen 13521
gen 13522
gen 13523
gen 13524
mp 1149 13206 13525
intro 13526
imp 1507 1007
imp 3024 13528
imp 1042 13529
spec 1122 5 2225
spec 13530 1 13531
mp 927 13532 2225
mp 1127 11961 2225
mp 11960 13534 11969
intro 13535
mp 1118 13533 13536
spec 12661 1 12662
mp 201 13538 2225
mp 202 13537 13539
intro 13540
intro 13541
intro 13542
gen 13543
gen 13544
mp 1132 13527 13545
intro 13546
mp 1118 11959 2225
mp 119 2225 13548
intro 13549
intro 13550
intro 13551
intro 13552
gen 13553
gen 13554
mp 1123 13547 13555
intro 13556
= 1074 183
imp 13558 89
all 13559
imp 13560 89
+ 286 1
= 13562 1068
imp 13563 89
all 13564
imp 13565 89
imp 13566 89
imp 13561 13567
imp 13568 89
imp 13569 89
all 13570
imp 13571 89
imp 1115 13572
all 13573
= 1074 0
imp 13575 89
all 13576
imp 13577 89
= 319 1068
imp 13579 89
all 13580
imp 13581 89
imp 13582 89
imp 13578 13583
imp 13584 89
imp 13585 89
all 13586
imp 13587 89
ind 1115
spec 13586 0 2225
mp 1061 13590 2225
intro 13591
mp 13588 13589 13592
= 1074 648
imp 13594 89
all 13595
imp 13596 89
+ 887 1
= 13598 1068
imp 13599 89
all 13600
imp 13601 89
imp 13602 89
imp 13597 13603
imp 13604 89
imp 13605 89
all 13606
imp 13607 89
imp 1179 13608
spec 1111 5 2225
spec 13609 1 13610
mp 1093 13611 2225
mp 1109 2225 13612
intro 13613
gen 13614
mp 1114 2225 13615
intro 13616
dne 13617
intro 13618
gen 13619
mp 13574 13593 13620
mp 1116 13557 13621
intro 13622
= 12908 183
imp 13624 89
all 13625
imp 13626 89
s 6
* 13628 13628
= 13562 13629
imp 13630 89
all 13631
imp 13632 89
imp 13633 89
imp 13627 13634
imp 13635 89
spec 1107 208 2225
* 286 286
= 7 13638
imp 13639 89
all 13640
imp 13641 89
imp 13642 89
imp 12921 13643
imp 13644 89
= 8 12452
imp 13646 89
all 13647
imp 13648 89
= 1068 1
imp 13649 13650
imp 12921 13651
spec 229 12924 2225
spec 13652 6 13653
= 1099 5
imp 13655 89
all 13656
imp 13657 89
imp 13658 89
= 8 386
imp 13660 89
all 13661
imp 13662 89
imp 13659 13663
spec 1064 6 2225
spec 13664 12924 13665
mp 13567 13666 2225
mp 13627 13654 13667
mp 1090 2225 2225
intro 13669
intro 13670
mp 1092 2225 13671
intro 13672
dne 13673
mp 1090 13668 13674
spec 1081 208 2225
subst 13645 12924 6 13675 13676
mp 13636 13637 13677
intro 13678
mp 1109 2225 13679
intro 13680
spec 1107 1 2225
= 25 183
imp 13683 89
all 13684
imp 13685 89
imp 136 12468
imp 1168 13687
= 12679 17
imp 13689 89
all 13690
imp 13691 89
imp 123 12719
imp 13692 13693
all 13694
spec 140 12484 2225
spec 13695 5 13696
spec 13688 6 13697
mp 1086 13698 13074
spec 117 5 2225
mp 13686 13699 13700
mp 13561 2225 13701
mp 13566 13702 2225
intro 13703
mp 13569 13682 13704
intro 13705
mp 1109 2225 13706
intro 13707
mp 13567 13681 13708
intro 13709
dne 13710
intro 13711
gen 13712
gen 13713
mp 1112 13623 13714
intro 13715
spec 107 12484 2225
mp 1078 2225 13717
spec 1072 1 2225
mp 1072 13718 13719
intro 13720
gen 13721
mp 1082 13716 13722
intro 13723
s 12484
+ 13725 3531
= 13726 12924
spec 1070 3531 2225
+ 1066 3509
= 13729 1
+ 1 12484
+ 1 13731
+ 51 13732
= 1 1068
* 319 319
* 4122 4122
= 13736 1
+ 319 13731
spec 12243 1 12244
spec 12242 13731 13739
* 1 319
+ 12267 13741
* 51 4122
* 5 4122
+ 13743 13744
= 13745 1
+ 319 13741
+ 4122 13744
= 13748 12240
= 13744 1
+ 52 12484
+ 3770 427
+ 1 427
= 13752 13753
refl 13751
law 13755
subst 13754 52 1 3776 13756
spec 3788 1 3790
subst 13750 13751 13731 13757 13758
refl 13747
law 13760
subst 13749 13741 13731 13759 13761
+ 1 13744
= 13745 13763
= 13743 1
+ 1054 248
= 13766 1
+ 51 55
+ 51 248
= 13769 319
refl 13768
law 13771
subst 13770 55 1 4184 13772
+ 1 248
= 13766 13774
refl 12268
law 13776
subst 13775 1054 51 12257 13777
subst 13767 13768 319 13773 13778
spec 12269 1 12275
subst 13765 12268 319 13779 13780
refl 13742
law 13782
subst 13764 12267 319 13781 13783
subst 13746 13747 13738 13762 13784
spec 12293 1 12294
spec 12292 319 13786
subst 13737 13742 13738 13785 13787
subst 13737 13738 13733 13740 13788
* 319 208
* 4122 6
= 13791 12290
refl 13790
law 13793
subst 13792 208 319 13140 13794
* 1 6
= 1068 13796
refl 12924
law 13798
subst 13797 208 319 13140 13799
subst 13650 13790 13735 13795 13800
subst 13650 13735 13733 13789 13801
subst 13734 12924 13733 13802 13799
+ 51 12484
+ 13804 3531
+ 51 427
+ 13806 3509
= 13807 1
+ 12484 3531
+ 51 13809
+ 427 3509
+ 51 13811
= 13812 319
= 13811 1
+ 12484 1
+ 1 13815
+ 427 5
+ 5 13817
= 13818 8
= 1074 13753
spec 15 12484 2225
spec 13820 1 13821
refl 13816
law 13823
subst 13819 13815 13731 13822 13824
+ 427 8
+ 5 1074
= 13826 13827
+ 1163 8
+ 5 1164
= 13829 13830
all 13831
spec 34 12484 2225
spec 13832 1 13833
spec 13828 1 13834
subst 13814 13816 13732 13825 13835
refl 13810
law 13837
subst 13813 13809 13732 13836 13838
+ 13806 1
+ 51 1074
= 13840 13841
spec 12243 12484 12244
spec 13842 3531 13843
subst 13808 13810 13733 13839 13844
+ 1 3509
= 13729 13846
= 1066 1
+ 12484 51
spec 13820 51 13821
+ 427 51
= 1 13851
= 13851 1
+ 12484 0
s 13854
+ 427 0
s 13856
= 13857 208
add0 12484
law 13859
refl 13855
law 13861
subst 13858 13854 12484 13860 13862
addS 12484 0
law 13864
subst 13853 13855 13725 13863 13865
refl 13849
law 13867
subst 13852 13849 13725 13866 13868
subst 13848 13849 13804 13850 13869
refl 13726
law 13871
subst 13847 13725 13804 13870 13872
subst 13730 13805 13733 13845 13873
subst 13730 13733 12924 13803 13874
mp 13727 13728 13875
intro 13876
gen 13877
mp 1073 13724 13878
intro 13879
imp 219 89
spec 646 1 2225
spec 645 5 13882
mp 13881 13883 2225
mp 201 2225 13884
intro 13885
dne 13886
intro 13887
gen 13888
gen 13889
mp 1065 13880 13890
intro 13891
+ 1048 0
= 13893 0
spec 1051 0 2225
= 13893 1
+ 0 0
add0 0
law 13898
= 13893 12216
mul0 0
law 13901
refl 13893
law 13903
subst 13900 1048 0 13902 13904
subst 13896 13897 0 13899 13905
mp 13894 13895 13906
intro 13907
mp 1053 2225 13908
= 3796 1054
spec 1056 0 2225
= 3796 1
= 1 1054
refl 1054
law 13914
subst 13913 1054 51 12257 13915
subst 13912 51 1054 13916 3800
mp 13910 13911 13917
intro 13918
mp 1058 13909 13919
intro 13920
mp 1061 13892 13921
intro 13922
= 5487 17
spec 5943 59 2225
* 282 69
= 13926 1
* 2973 5
= 13928 1
= 13928 64
refl 5486
law 13931
subst 13930 1394 127 2225 13932
subst 13929 341 17 2225 13933
= 1 13928
* 282 70
= 8439 13936
* 3661 1
* 599 59
= 13938 13939
all 13940
spec 86 142 2225
spec 13941 5 13942
spec 13937 1 13943
subst 13935 5486 5487 13944 13932
subst 13927 5486 17 13934 13945
mp 13924 13925 13946
intro 13947
mp 11354 2225 13948
intro 13949
gen 13950
mp 344 2225 13951
intro 13952
dne 13953
mp 8035 2225 13954
intro 13955
gen 13956
mp 344 2225 13957
intro 13958
dne 13959
intro 13960
intro 13961
gen 13962
gen 13963
gen 13964
mp 1047 13923 13965
intro 13966
spec 1019 1 2225
mp 998 13968 2225
mp 1007 13969 2225
imp 510 89
imp 998 13971
imp 13972 89
imp 13973 89
imp 503 13974
imp 13975 89
imp 13976 89
all 13977
imp 13978 89
spec 13977 1 2225
spec 1024 5 12643
mp 371 13981 2225
spec 6176 5 6177
spec 3174 5 3179
mp 3172 13984 3181
mp 1127 13985 2225
mp 328 13983 13986
mp 2612 13987 3943
intro 13988
mp 1022 13982 13989
mp 206 13990 9963
intro 13991
mp 2619 9962 13992
mp 332 12021 13993
mp 3028 13994 12025
mp 998 2225 13995
spec 225 1 2225
spec 224 5 13997
spec 930 1 2225
spec 929 5 13999
mp 371 14000 2225
mp 1022 14001 13989
mp 219 13998 14002
mp 1008 14003 2225
mp 466 13996 14004
intro 14005
mp 1029 11696 14006
intro 14007
mp 1032 13980 14008
intro 14009
intro 14010
mp 1008 2225 2225
intro 14012
intro 14013
mp 1010 2225 14014
intro 14015
dne 14016
mp 1008 14011 14017
intro 14018
mp 999 2225 2225
intro 14020
intro 14021
mp 1010 2225 14022
intro 14023
dne 14024
mp 999 14019 14025
intro 14026
mp 1011 2225 2225
intro 14028
intro 14029
mp 1013 2225 14030
intro 14031
dne 14032
mp 1011 14027 14033
intro 14034
mp 1013 2225 11698
intro 14036
dne 14037
mp 371 14035 14038
intro 14039
mp 1014 14040 2225
mp 13979 2225 14041
intro 14042
gen 14043
mp 1016 13970 14044
intro 14045
dne 14046
intro 14047
intro 14048
gen 14049
mp 1038 13967 14050
intro 14051
spec 936 1 2225
subst 371 5 0 2225 2225
mp 935 14053 14054
mp 206 2225 14055
intro 14056
intro 14057
intro 14058
gen 14059
gen 14060
mp 1026 14052 14061
intro 14062
imp 1203 89
imp 14064 89
imp 999 14065
imp 14066 89
imp 14067 89
imp 503 14068
imp 14069 89
imp 14070 89
all 14071
imp 14072 89
spec 14071 1 2225
mp 1008 14020 2225
intro 14075
mp 1011 11696 14076
intro 14077
mp 1014 14074 14078
intro 14079
mp 14073 2225 14080
intro 14081
dne 14082
intro 14083
intro 14084
gen 14085
mp 1003 12083 14086
intro 14087
mp 1006 2225 14088
intro 14089
dne 14090
intro 14091
intro 14092
gen 14093
mp 1020 14063 14094
intro 14095
= 649 7598
imp 14097 89
all 14098
imp 14099 89
+ 7603 142
= 127 14101
imp 14102 89
all 14103
imp 14104 89
imp 14105 89
imp 14100 14106
imp 14107 89
= 7 7598
imp 14109 89
all 14110
imp 14111 89
+ 7603 5
= 127 14113
imp 14114 89
all 14115
imp 14116 89
imp 14117 89
imp 14112 14118
imp 14119 89
imp 14120 1916
imp 14108 14121
= 184 13150
imp 14123 89
all 14124
imp 14125 89
* 1 13150
+ 14127 17
= 142 14128
imp 14129 89
all 14130
imp 14131 89
imp 14132 89
imp 14126 14133
imp 14134 89
= 7 13150
imp 14136 89
all 14137
imp 14138 89
+ 14127 5
= 142 14140
imp 14141 89
all 14142
imp 14143 89
imp 14144 89
imp 14139 14145
imp 14146 89
imp 14147 119
imp 14135 14148
all 14149
= 599 549
imp 14151 89
all 14152
imp 14153 89
imp 14154 89
imp 547 14155
imp 14156 89
= 599 704
imp 14158 89
all 14159
imp 14160 89
imp 14161 89
imp 703 14162
imp 14163 89
imp 14164 119
imp 14157 14165
all 14166
all 14167
all 14168
spec 717 5 2225
spec 14169 1 14170
spec 715 0 14171
spec 14150 17 14172
spec 14122 51 14173
mp 979 14174 2225
mp 262 14175 2225
intro 14176
mp 979 2225 2225
intro 14178
intro 14179
mp 981 2225 14180
intro 14181
dne 14182
mp 979 14177 14183
intro 14184
mp 967 2225 2225
intro 14186
intro 14187
mp 981 2225 14188
intro 14189
dne 14190
mp 967 14185 14191
intro 14192
mp 982 2225 2225
intro 14194
intro 14195
mp 984 2225 14196
intro 14197
dne 14198
mp 982 14193 14199
intro 14200
mp 984 2225 7953
intro 14202
dne 14203
mp 262 14201 14204
intro 14205
mp 985 14206 2225
mp 3023 2225 14207
intro 14208
gen 14209
mp 987 2225 14210
intro 14211
dne 14212
mp 1117 2225 14213
intro 14214
gen 14215
mp 990 2225 14216
intro 14217
dne 14218
intro 14219
gen 14220
gen 14221
mp 994 14096 14222
intro 14223
spec 940 1 2225
spec 939 51 14225
mp 945 14226 2225
mp 97 14227 8259
intro 14228
gen 14229
mp 948 14224 14230
intro 14231
imp 367 1506
imp 136 14233
spec 229 5 2225
spec 14234 1 14235
imp 207 136
imp 1042 14237
spec 930 5 2225
spec 14238 1 14239
mp 927 14240 2225
mp 207 14241 2225
mp 123 14236 14242
mp 1022 14001 2225
mp 219 14243 14244
mp 119 2225 14245
intro 14246
subst 119 0 5 3943 2225
intro 14248
= 48 17
imp 14250 89
all 14251
imp 14252 89
spec 936 5 2225
subst 503 1 0 2225 2225
mp 14253 14254 14255
mp 1021 14249 14256
subst 1000 1 5 14257 3288
mp 119 2225 14258
intro 14259
mp 207 14247 14260
intro 14261
dne 14262
mp 119 2225 14263
intro 14264
subst 1506 0 1 10027 2225
intro 14266
mp 206 14267 14055
mp 119 2225 14268
intro 14269
mp 1022 14265 14270
intro 14271
dne 14272
intro 14273
intro 14274
gen 14275
gen 14276
mp 941 14232 14277
intro 14278
spec 49 1 2225
= 1 9450
refl 48
law 14282
subst 14281 48 5 2225 14283
subst 1506 48 0 14280 14284
mp 1021 2225 14285
intro 14286
gen 14287
mp 934 2225 14288
intro 14289
dne 14290
intro 14291
gen 14292
mp 937 14279 14293
intro 14294
= 9200 17
imp 14296 89
all 14297
imp 14298 89
= 128 163
imp 14300 89
all 14301
imp 14302 89
= 143 161
imp 14304 89
all 14305
imp 14306 89
= 162 5
imp 14308 89
all 14309
imp 14310 89
imp 14311 722
imp 14307 14312
spec 2889 70 2890
spec 14313 5 14314
= 143 1394
imp 14316 89
all 14317
imp 14318 89
imp 332 14319
spec 362 17 2225
spec 14320 1 14321
mp 332 14322 9966
mp 14303 14315 14323
imp 10426 14311
spec 125 70 2225
spec 14325 5 14326
mp 924 14327 2225
mp 14299 14324 14328
intro 14329
= 163 341
subst 14331 1 0 2225 8231
subst 10426 3225 0 9253 14332
subst 1506 70 0 14333 10439
mp 1021 2225 14334
intro 14335
mp 207 14330 14336
mp 132 2225 14337
intro 14338
gen 14339
mp 926 2225 14340
intro 14341
dne 14342
intro 14343
intro 14344
gen 14345
gen 14346
mp 931 14295 14347
intro 14348
imp 1737 89
all 14350
imp 14351 89
imp 921 14352
all 14353
imp 991 89
all 14355
imp 14356 89
ind 921
spec 14355 51 2225
mp 317 14359 4216
intro 14360
mp 14357 14358 14361
imp 1865 89
all 14363
imp 14364 89
spec 14363 6500 2225
s 8286
+ 14367 1
= 14368 1840
imp 14369 89
all 14370
imp 14371 89
+ 1845 8286
= 17 14373
imp 14374 89
all 14375
imp 14376 89
imp 14377 89
imp 14372 14378
imp 14379 89
imp 14380 89
imp 1837 14381
imp 14382 89
imp 14383 89
imp 262 14384
imp 14385 89
imp 14386 89
all 14387
imp 14388 89
imp 14389 89
all 14390
imp 14391 89
imp 1787 14392
= 7238 889
imp 14394 89
all 14395
imp 14396 89
+ 894 7236
= 17 14398
imp 14399 89
all 14400
imp 14401 89
imp 14402 89
imp 14397 14403
imp 14404 89
imp 14405 89
imp 3306 14406
imp 14407 89
imp 14408 89
imp 262 14409
imp 14410 89
imp 14411 89
all 14412
imp 14413 89
imp 14414 89
all 14415
imp 14416 89
imp 1961 14417
all 14418
spec 917 17 2225
spec 14419 5 14420
spec 14393 1 14421
mp 875 14422 2225
mp 914 14366 14423
intro 14424
mp 14365 2225 14425
intro 14426
gen 14427
mp 920 2225 14428
intro 14429
dne 14430
intro 14431
gen 14432
mp 14354 14362 14433
gen 14434
mp 923 14349 14435
intro 14436
s 8397
+ 14438 1
= 14439 5968
imp 14440 89
all 14441
imp 14442 89
+ 5973 8397
= 17 14444
imp 14445 89
all 14446
imp 14447 89
imp 14448 89
imp 14443 14449
imp 14450 89
imp 14451 89
imp 5965 14452
imp 14453 89
imp 14454 89
imp 262 14455
imp 14456 89
imp 14457 89
all 14458
imp 14459 89
imp 14460 89
all 14461
imp 14462 89
= 7 468
imp 14464 89
all 14465
imp 14466 89
* 1 468
+ 14468 5
= 599 14469
imp 14470 89
all 14471
imp 14472 89
imp 14473 89
imp 14467 14474
imp 14475 89
imp 14476 281
imp 5962 14477
all 14478
all 14479
imp 14480 89
imp 14451 14481
imp 14482 89
imp 14483 89
all 14484
imp 14485 89
imp 14486 89
all 14487
imp 615 281
imp 5997 14489
all 14490
all 14491
imp 14492 89
imp 6016 14493
imp 14494 89
imp 14495 89
all 14496
imp 14497 89
imp 14498 89
all 14499
imp 14500 89
= 810 779
imp 14502 89
all 14503
imp 14504 89
imp 14505 89
imp 776 14506
imp 14507 89
imp 14508 281
imp 770 14509
all 14510
all 14511
imp 14512 89
imp 766 14513
imp 14514 89
imp 14515 89
all 14516
imp 14517 89
imp 14518 89
all 14519
imp 14520 89
all 14521
all 14522
spec 802 5 2225
spec 14523 1 14524
spec 800 386 14525
spec 14501 1626 14526
* 599 777
s 14528
+ 14529 1
= 14530 6003
imp 14531 89
all 14532
imp 14533 89
+ 6008 14528
= 17 14535
imp 14536 89
all 14537
imp 14538 89
imp 14539 89
imp 14534 14540
imp 14541 89
imp 14542 89
imp 6000 14543
imp 14544 89
imp 14545 89
imp 262 14546
imp 14547 89
imp 14548 89
all 14549
imp 14550 89
imp 14551 89
all 14552
imp 14553 89
= 184 6115
imp 14555 89
all 14556
imp 14557 89
imp 14558 4241
all 14559
all 14560
* 606 810
s 14562
+ 14563 1
s 2368
* 14565 5
s 14566
= 14564 14567
imp 14568 89
all 14569
imp 14570 89
* 1 14567
+ 14572 14562
= 17 14573
imp 14574 89
all 14575
imp 14576 89
imp 14577 89
imp 14571 14578
imp 14579 89
imp 14580 89
imp 14561 14581
imp 14582 89
imp 14583 89
imp 262 14584
imp 14585 89
imp 14586 89
all 14587
imp 14588 89
imp 14589 89
all 14590
imp 14591 89
= 127 255
imp 14593 89
all 14594
imp 14595 89
imp 14596 89
imp 253 14597
imp 14598 89
= 282 1893
imp 14600 89
all 14601
imp 14602 89
imp 14603 89
imp 1892 14604
imp 14605 89
imp 7535 14606
imp 5997 14607
all 14608
all 14609
= 127 14535
imp 14611 89
all 14612
imp 14613 89
imp 14614 89
imp 14534 14615
imp 14616 89
imp 14617 89
imp 14610 14618
imp 14619 89
imp 14620 89
imp 14599 14621
imp 14622 89
imp 14623 89
all 14624
imp 14625 89
spec 14590 5 2225
spec 14624 1 2225
= 247 13150
imp 14629 89
all 14630
imp 14631 89
+ 14127 51
= 142 14633
imp 14634 89
all 14635
imp 14636 89
imp 14637 89
imp 14632 14638
imp 14639 89
= 319 876
imp 14641 89
all 14642
imp 14643 89
= 319 1830
imp 14645 89
all 14646
imp 14647 89
s 3120
= 7 14649
imp 14650 89
all 14651
imp 14652 89
* 1 14649
+ 14654 5
= 282 14655
imp 14656 89
all 14657
imp 14658 89
imp 14659 89
imp 14653 14660
imp 14661 89
imp 14662 14120
imp 14648 14663
spec 14479 0 2225
spec 14664 51 14665
spec 323 282 2225
mp 14644 14666 14667
mp 14640 14668 2225
mp 262 2225 14669
= 5 606
imp 14671 89
* 286 282
s 14673
= 1934 14674
imp 14675 89
all 14676
imp 14677 89
* 1 14674
+ 14679 1932
= 599 14680
imp 14681 89
all 14682
imp 14683 89
imp 14684 89
imp 14678 14685
imp 14686 89
= 13562 2368
imp 14688 89
all 14689
imp 14690 89
= 1099 2520
imp 14692 89
all 14693
imp 14694 89
* 1098 599
s 14696
= 7 14697
imp 14698 89
all 14699
imp 14700 89
* 1 14697
+ 14702 5
= 606 14703
imp 14704 89
all 14705
imp 14706 89
imp 14707 89
imp 14701 14708
imp 14709 89
* 1098 142
s 14711
= 7 14712
imp 14713 89
all 14714
imp 14715 89
* 1 14712
+ 14717 5
= 282 14718
imp 14719 89
all 14720
imp 14721 89
imp 14722 89
imp 14716 14723
imp 14724 89
imp 14710 14725
imp 14695 14726
imp 786 14476
imp 14558 14728
all 14729
spec 14730 6 2225
spec 14727 10892 14731
= 1099 6
imp 14733 89
all 14734
imp 14735 89
imp 7708 14736
spec 190 6 2225
spec 14737 606 14738
mp 2012 14739 2225
mp 14691 14732 14740
* 386 599
s 14742
= 7 14743
imp 14744 89
all 14745
imp 14746 89
* 1 14743
+ 14748 5
= 606 14749
imp 14750 89
all 14751
imp 14752 89
imp 14753 89
imp 14747 14754
imp 14755 89
= 1888 14697
imp 14757 89
all 14758
imp 14759 89
+ 14702 1886
= 606 14761
imp 14762 89
all 14763
imp 14764 89
imp 14765 89
imp 14760 14766
imp 14767 89
imp 14756 14768
imp 9571 14769
* 286 606
s 14771
= 4228 14772
imp 14773 89
all 14774
imp 14775 89
* 1 14772
+ 14777 4226
= 777 14778
imp 14779 89
all 14780
imp 14781 89
imp 14782 89
imp 14776 14783
imp 14784 89
imp 786 14785
imp 4476 14786
all 14787
spec 14788 5 2225
spec 14770 1 14789
mp 2012 14790 2225
all 14730
= 184 6302
imp 14793 89
all 14794
imp 14795 89
imp 14796 820
all 14797
all 14798
= 752 2520
imp 14800 89
all 14801
imp 14802 89
imp 711 14756
imp 14803 14804
imp 14799 14805
* 183 810
s 14807
= 7 14808
imp 14809 89
all 14810
imp 14811 89
* 1 14808
+ 14813 5
= 1885 14814
imp 14815 89
all 14816
imp 14817 89
imp 14818 89
imp 14812 14819
imp 14820 89
imp 14821 786
imp 6239 14822
all 14823
all 14824
imp 14476 786
imp 14558 14826
imp 14825 14827
all 14828
* 183 1885
s 14830
= 7 14831
imp 14832 89
all 14833
imp 14834 89
* 1 14831
+ 14836 5
= 4225 14837
imp 14838 89
all 14839
imp 14840 89
imp 14841 89
imp 14835 14842
imp 14843 89
imp 14844 819
imp 598 14845
all 14846
all 14847
imp 615 819
imp 827 14849
imp 14848 14850
all 14851
all 14852
* 183 4225
s 14854
= 7 14855
imp 14856 89
all 14857
imp 14858 89
* 1 14855
+ 14860 5
= 4300 14861
imp 14862 89
all 14863
imp 14864 89
imp 14865 89
imp 14859 14866
imp 14867 89
= 1885 608
imp 14869 89
all 14870
imp 14871 89
imp 14872 89
imp 605 14873
imp 14874 89
imp 14868 14875
imp 598 14876
all 14877
all 14878
= 777 730
imp 14880 89
all 14881
imp 14882 89
imp 14883 89
imp 728 14884
imp 14885 89
imp 14886 14821
imp 827 14887
imp 14879 14888
all 14889
all 14890
all 14891
* 183 4300
s 14893
= 7 14894
imp 14895 89
all 14896
imp 14897 89
* 1 14894
+ 14899 5
= 4356 14900
imp 14901 89
all 14902
imp 14903 89
imp 14904 89
imp 14898 14905
imp 14906 89
imp 14907 615
imp 598 14908
all 14909
all 14910
imp 834 14844
imp 827 14912
imp 14911 14913
all 14914
all 14915
all 14916
all 14917
= 4616 812
imp 14919 89
all 14920
imp 14921 89
imp 14922 89
imp 809 14923
imp 14924 89
imp 14925 615
imp 598 14926
all 14927
all 14928
= 4300 608
imp 14930 89
all 14931
imp 14932 89
imp 14933 89
imp 605 14934
imp 14935 89
imp 834 14936
imp 827 14937
imp 14929 14938
all 14939
all 14940
all 14941
all 14942
all 14943
spec 843 282 2225
spec 14944 142 14945
spec 14918 127 14946
spec 14892 17 14947
spec 14853 1830 14948
spec 14829 5 14949
spec 14806 1 14950
mp 14792 14951 2225
mp 5962 14952 2225
mp 281 14953 2225
mp 14476 14791 14954
mp 14687 14741 14955
intro 14956
= 25 777
imp 14958 89
all 14959
imp 14960 89
imp 1507 7708
imp 136 14962
spec 225 5 2225
spec 14963 606 14964
spec 12162 606 12163
mp 5962 14966 2225
mp 14961 14965 14967
mp 14672 14968 2225
mp 2012 14957 14969
mp 1946 2225 14970
intro 14971
* 17 1885
s 14973
+ 14974 1
* 13628 142
s 14976
= 14975 14977
imp 14978 89
all 14979
imp 14980 89
* 1 14977
+ 14982 14973
= 282 14983
imp 14984 89
all 14985
imp 14986 89
imp 14987 89
imp 14981 14988
imp 14989 89
subst 1203 5 606 2225 3906
s 2520
* 14992 142
s 14993
= 1888 14994
imp 14995 89
all 14996
imp 14997 89
* 1 14994
+ 14999 1886
= 282 15000
imp 15001 89
all 15002
imp 15003 89
imp 15004 89
imp 14998 15005
imp 15006 89
* 2368 127
s 15008
= 7 15009
imp 15010 89
all 15011
imp 15012 89
* 1 15009
+ 15014 5
= 142 15015
imp 15016 89
all 15017
imp 15018 89
imp 15019 89
imp 15013 15020
imp 15021 89
= 2231 15009
imp 15023 89
all 15024
imp 15025 89
+ 15014 606
= 142 15027
imp 15028 89
all 15029
imp 15030 89
imp 15031 89
imp 15026 15032
imp 15033 89
* 2520 142
s 15035
= 2369 15036
imp 15037 89
all 15038
imp 15039 89
* 1 15036
+ 15041 777
= 282 15042
imp 15043 89
all 15044
imp 15045 89
imp 15046 89
imp 15040 15047
imp 15048 89
= 7 15036
imp 15050 89
all 15051
imp 15052 89
+ 15041 5
= 282 15054
imp 15055 89
all 15056
imp 15057 89
imp 15058 89
imp 15053 15059
imp 15060 89
imp 15061 6590
imp 15049 15062
* 6115 282
s 15064
= 184 15065
imp 15066 89
all 15067
imp 15068 89
* 1 15065
+ 15070 17
= 599 15071
imp 15072 89
all 15073
imp 15074 89
imp 15075 89
imp 15069 15076
imp 15077 89
= 7 15065
imp 15079 89
all 15080
imp 15081 89
+ 15070 5
= 599 15083
imp 15084 89
all 15085
imp 15086 89
imp 15087 89
imp 15082 15088
imp 15089 89
imp 15090 119
imp 15078 15091
all 15092
= 184 14743
imp 15094 89
all 15095
imp 15096 89
+ 14748 17
= 606 15098
imp 15099 89
all 15100
imp 15101 89
imp 15102 89
imp 15097 15103
imp 15104 89
imp 14756 119
imp 15105 15106
all 15107
all 15108
= 777 549
imp 15110 89
all 15111
imp 15112 89
imp 15113 89
imp 547 15114
imp 15115 89
= 777 704
imp 15117 89
all 15118
imp 15119 89
imp 15120 89
imp 703 15121
imp 15122 89
imp 15123 119
imp 15116 15124
all 15125
all 15126
all 15127
spec 717 127 2225
spec 15128 17 15129
spec 15109 606 15130
spec 15093 599 15131
spec 15063 1 15132
* 2368 282
s 15134
= 2231 15135
imp 15136 89
all 15137
imp 15138 89
* 1 15135
+ 15140 606
= 599 15141
imp 15142 89
all 15143
imp 15144 89
imp 15145 89
imp 15139 15146
imp 15147 89
= 2369 2368
imp 15149 89
all 15150
imp 15151 89
= 2521 2520
imp 15153 89
all 15154
imp 15155 89
* 2520 599
s 15157
= 7 15158
imp 15159 89
all 15160
imp 15161 89
* 1 15158
+ 15163 5
= 606 15164
imp 15165 89
all 15166
imp 15167 89
imp 15168 89
imp 15162 15169
imp 15170 89
imp 15171 15061
imp 15156 15172
spec 14730 606 2225
spec 15173 599 15174
spec 107 1830 2225
mp 15152 15175 15176
mp 15148 15177 2225
mp 15034 15133 15178
= 184 512
imp 15180 89
all 15181
imp 15182 89
* 1 512
+ 15184 17
= 282 15185
imp 15186 89
all 15187
imp 15188 89
imp 15189 89
imp 15183 15190
imp 15191 89
subst 15192 5 606 2225 2225
mp 15022 15179 15193
subst 15007 599 1 15194 2225
subst 14990 606 5 14991 15195
mp 1946 2225 15196
intro 15197
mp 14672 14972 15198
intro 15199
dne 15200
intro 15201
intro 15202
gen 15203
gen 15204
mp 5965 2225 15205
mp 14451 15206 2225
intro 15207
mp 14454 14670 15208
intro 15209
mp 14457 14628 15210
intro 15211
mp 14626 14627 15212
intro 15213
intro 15214
mp 14480 2225 2225
intro 15216
intro 15217
mp 14482 2225 15218
intro 15219
dne 15220
mp 14480 15215 15221
intro 15222
mp 14451 2225 2225
intro 15224
intro 15225
mp 14482 2225 15226
intro 15227
dne 15228
mp 14451 15223 15229
intro 15230
mp 14483 15231 2225
mp 14592 2225 15232
intro 15233
gen 15234
mp 14485 2225 15235
intro 15236
dne 15237
mp 14554 2225 15238
intro 15239
gen 15240
mp 14488 14527 15241
intro 15242
dne 15243
intro 15244
mp 766 2225 2225
intro 15246
intro 15247
mp 865 2225 15248
intro 15249
dne 15250
mp 766 15245 15251
intro 15252
mp 863 2225 2225
intro 15254
intro 15255
mp 865 2225 15256
intro 15257
dne 15258
mp 863 15253 15259
intro 15260
mp 866 2225 2225
intro 15262
intro 15263
mp 868 2225 15264
intro 15265
dne 15266
mp 866 15261 15267
intro 15268
mp 868 2225 7953
intro 15270
dne 15271
mp 262 15269 15272
intro 15273
mp 869 15274 2225
mp 14463 2225 15275
intro 15276
gen 15277
mp 871 2225 15278
intro 15279
dne 15280
mp 7197 2225 15281
intro 15282
gen 15283
mp 874 2225 15284
intro 15285
dne 15286
intro 15287
gen 15288
gen 15289
gen 15290
mp 918 14437 15291
intro 15292
* 386 606
s 15294
= 7 15295
imp 15296 89
all 15297
imp 15298 89
* 1 15295
+ 15300 5
= 777 15301
imp 15302 89
all 15303
imp 15304 89
imp 15305 89
imp 15299 15306
imp 15307 89
imp 15308 89
all 15309
imp 819 89
all 15311
imp 15312 89
= 1885 274
imp 15314 89
all 15315
imp 15316 89
imp 15317 89
imp 272 15318
imp 15319 89
imp 15320 89
all 15321
imp 15322 89
all 15323
spec 423 599 2225
spec 15324 282 15325
spec 15313 5 15326
= 184 15295
imp 15328 89
all 15329
imp 15330 89
+ 15300 17
= 777 15332
imp 15333 89
all 15334
imp 15335 89
imp 15336 89
imp 15331 15337
imp 15338 89
* 648 777
s 15340
= 7 15341
imp 15342 89
all 15343
imp 15344 89
* 1 15341
+ 15346 5
= 810 15347
imp 15348 89
all 15349
imp 15350 89
imp 15351 89
imp 15345 15352
imp 15353 89
* 648 599
s 15355
= 184 15356
imp 15357 89
all 15358
imp 15359 89
* 1 15356
+ 15361 17
= 606 15362
imp 15363 89
all 15364
imp 15365 89
imp 15366 89
imp 15360 15367
imp 15368 89
= 7 15356
imp 15370 89
all 15371
imp 15372 89
+ 15361 5
= 606 15374
imp 15375 89
all 15376
imp 15377 89
imp 15378 89
imp 15373 15379
imp 15380 89
imp 15381 119
imp 15369 15382
* 650 606
s 15384
= 184 15385
imp 15386 89
all 15387
imp 15388 89
* 1 15385
+ 15390 17
= 777 15391
imp 15392 89
all 15393
imp 15394 89
imp 15395 89
imp 15389 15396
imp 15397 89
= 7 15385
imp 15399 89
all 15400
imp 15401 89
+ 15390 5
= 777 15403
imp 15404 89
all 15405
imp 15406 89
imp 15407 89
imp 15402 15408
imp 15409 89
imp 15410 119
imp 15398 15411
all 15412
* 386 777
s 15414
= 184 15415
imp 15416 89
all 15417
imp 15418 89
* 1 15415
+ 15420 17
= 810 15421
imp 15422 89
all 15423
imp 15424 89
imp 15425 89
imp 15419 15426
imp 15427 89
= 7 15415
imp 15429 89
all 15430
imp 15431 89
+ 15420 5
= 810 15433
imp 15434 89
all 15435
imp 15436 89
imp 15437 89
imp 15432 15438
imp 15439 89
imp 15440 119
imp 15428 15441
all 15442
all 15443
= 1885 549
imp 15445 89
all 15446
imp 15447 89
imp 15448 89
imp 547 15449
imp 15450 89
= 1885 704
imp 15452 89
all 15453
imp 15454 89
imp 15455 89
imp 703 15456
imp 15457 89
imp 15458 119
imp 15451 15459
all 15460
all 15461
all 15462
spec 717 282 2225
spec 15463 142 15464
spec 15444 17 15465
spec 15413 1 15466
spec 15383 5 15467
= 649 282
imp 15469 89
all 15470
imp 15471 89
imp 15354 15381
imp 15472 15473
imp 770 14822
all 15475
spec 15476 17 2225
spec 15474 1 15477
mp 12967 15478 2225
mp 15308 15479 2225
mp 7654 15468 15480
mp 7841 15481 2225
subst 15354 1 5 15482 2225
mp 15339 2225 15483
intro 15484
gen 15485
mp 15310 15327 15486
intro 15487
dne 15488
intro 15489
intro 15490
intro 15491
gen 15492
gen 15493
gen 15494
gen 15495
gen 15496
gen 15497
gen 15498
mp 844 15293 15499
intro 15500
imp 451 371
imp 332 15502
all 15503
+ 282 17
+ 15505 1
= 15506 5
imp 15507 89
all 15508
imp 15509 89
imp 15510 89
imp 15504 15511
imp 15512 89
imp 15513 89
imp 332 15514
imp 15515 89
imp 15516 89
all 15517
+ 599 127
+ 15519 1
= 15520 5
imp 15521 89
all 15522
imp 15523 89
imp 15524 89
imp 374 15525
imp 15526 89
imp 15527 89
imp 332 15528
imp 15529 89
imp 15530 89
all 15531
imp 15532 89
spec 384 128 2225
spec 15533 5 15534
imp 819 281
imp 1741 15536
all 15537
all 15538
imp 15539 89
imp 1811 15540
imp 15541 89
imp 15542 89
all 15543
imp 15544 89
imp 15545 89
all 15546
imp 15547 89
imp 786 737
imp 770 15549
all 15550
all 15551
imp 15552 89
all 15553
imp 2230 371
imp 332 15555
all 15556
imp 819 737
imp 1741 15558
all 15559
all 15560
imp 15561 89
all 15562
imp 15563 89
imp 3600 15564
imp 15557 15565
imp 332 15566
= 3669 5
imp 15568 89
all 15569
imp 15570 89
imp 14821 737
imp 598 15572
all 15573
all 15574
imp 15575 89
all 15576
imp 15577 89
imp 15571 15578
imp 374 15579
imp 332 15580
all 15581
= 4225 608
imp 15583 89
all 15584
imp 15585 89
imp 15586 89
imp 605 15587
imp 15588 89
imp 15589 737
imp 598 15590
all 15591
all 15592
imp 15593 89
all 15594
imp 15595 89
imp 7704 15596
imp 374 15597
imp 332 15598
all 15599
all 15600
spec 750 142 2225
spec 15601 127 15602
spec 15582 17 15603
spec 15567 1 15604
mp 332 15605 2225
mp 15504 15606 2225
= 2878 15505
imp 15608 89
all 15609
imp 15610 89
= 2982 15519
imp 15612 89
all 15613
imp 15614 89
imp 15524 3600
imp 15615 15616
= 3669 17
imp 15618 89
all 15619
imp 15620 89
imp 123 15571
imp 15621 15622
all 15623
spec 140 142 2225
spec 15624 5601 15625
spec 15617 1 15626
= 5601 5601
spec 15609 5 2225
refl 5601
law 15630
mp 15628 15629 15631
intro 15632
mp 15611 15627 15633
mp 15510 15634 2225
mp 2886 15607 15635
= 2131 2017
imp 15637 89
all 15638
imp 15639 89
+ 2022 282
= 17 15641
imp 15642 89
all 15643
imp 15644 89
imp 15645 89
imp 15640 15646
imp 15647 89
imp 14821 281
imp 2012 15649
all 15650
all 15651
imp 15652 89
imp 15648 15653
imp 15654 89
imp 15655 89
all 15656
imp 15657 89
imp 15658 89
all 15659
imp 15660 89
s 13211
= 649 15662
imp 15663 89
all 15664
imp 15665 89
* 1 15662
+ 15667 142
= 5 15668
imp 15669 89
all 15670
imp 15671 89
imp 15672 89
imp 15666 15673
imp 15674 89
= 142 14469
imp 15676 89
all 15677
imp 15678 89
imp 15679 89
imp 14467 15680
imp 15681 89
= 127 14469
imp 15683 89
all 15684
imp 15685 89
imp 15686 89
imp 14467 15687
imp 15688 89
imp 15682 15689
imp 1741 15690
all 15691
all 15692
imp 15693 89
imp 15675 15694
imp 15695 89
imp 15696 89
all 15697
imp 2230 503
imp 332 15699
all 15700
imp 2466 584
imp 332 15702
all 15703
* 876 142
s 15705
= 184 15706
imp 15707 89
all 15708
imp 15709 89
* 1 15706
+ 15711 17
= 5 15712
imp 15713 89
all 15714
imp 15715 89
imp 15716 89
imp 15710 15717
imp 15718 89
= 282 608
imp 15720 89
all 15721
imp 15722 89
imp 15723 89
imp 605 15724
imp 15725 89
imp 15726 622
imp 2012 15727
all 15728
all 15729
imp 15730 89
imp 15719 15731
imp 15732 89
imp 15733 89
all 15734
imp 15735 89
imp 367 15736
imp 15704 15737
imp 580 15738
imp 367 455
imp 332 15740
all 15741
= 5 7834
imp 15743 89
all 15744
imp 15745 89
imp 15746 89
imp 7833 15747
imp 15748 89
= 599 779
imp 15750 89
all 15751
imp 15752 89
imp 15753 89
imp 776 15754
imp 15755 89
= 127 779
imp 15757 89
all 15758
imp 15759 89
imp 15760 89
imp 776 15761
imp 15762 89
imp 15756 15763
imp 598 15764
all 15765
all 15766
imp 15767 89
imp 15749 15768
imp 15769 89
imp 15770 89
all 15771
imp 15772 89
imp 451 15773
imp 15742 15774
imp 447 15775
all 15776
spec 638 1 2225
spec 637 5 15778
spec 15777 127 15779
spec 15739 17 15780
mp 328 15781 2225
mp 15701 15782 2225
= 15520 17
imp 15784 89
all 15785
imp 15786 89
= 128 15519
imp 15788 89
all 15789
imp 15790 89
+ 606 142
= 143 15792
imp 15793 89
all 15794
imp 15795 89
+ 15792 1
= 15797 5
imp 15798 89
all 15799
imp 15800 89
imp 15801 722
imp 15796 15802
spec 2889 15505 2890
spec 15803 5 15804
+ 17 282
= 15806 15505
spec 15789 282 2225
spec 3441 282 3442
mp 15807 15808 15809
intro 15810
mp 15791 15805 15811
mp 15787 15812 2225
mp 132 15783 15813
= 2183 4274
imp 15815 89
all 15816
imp 15817 89
+ 4279 599
= 17 15819
imp 15820 89
all 15821
imp 15822 89
imp 15823 89
imp 15818 15824
imp 15825 89
imp 14844 281
imp 4269 15827
all 15828
all 15829
imp 15830 89
imp 15826 15831
imp 15832 89
imp 15833 89
all 15834
imp 15835 89
imp 15836 89
all 15837
imp 15838 89
spec 15837 1 2225
imp 819 15689
imp 1741 15841
all 15842
all 15843
imp 15844 89
imp 15675 15845
imp 15846 89
spec 15656 17 2225
mp 15675 2225 2225
= 282 14749
imp 15850 89
all 15851
imp 15852 89
imp 15853 89
imp 14747 15854
imp 15855 89
= 142 14749
imp 15857 89
all 15858
imp 15859 89
imp 15860 89
imp 14747 15861
imp 15862 89
imp 15856 15863
imp 7699 15864
= 282 779
imp 15866 89
all 15867
imp 15868 89
imp 15869 89
imp 776 15870
imp 15871 89
imp 15756 15872
imp 4269 15873
all 15874
spec 15875 5 2225
spec 15865 1 15876
mp 1741 15877 2225
* 386 810
s 15879
= 7 15880
imp 15881 89
all 15882
imp 15883 89
* 1 15880
+ 15885 5
= 1885 15886
imp 15887 89
all 15888
imp 15889 89
imp 15890 89
imp 15884 15891
imp 15892 89
imp 15893 15856
imp 7699 15894
imp 14844 15756
imp 4269 15896
all 15897
spec 15898 5 2225
spec 15895 1 15899
mp 1741 15900 2225
mp 819 15901 2225
mp 15682 15878 15902
intro 15903
intro 15904
gen 15905
gen 15906
mp 15844 15849 15907
intro 15908
mp 15847 15848 15909
intro 15910
mp 15658 15840 15911
intro 15912
intro 15913
mp 15693 2225 2225
intro 15915
intro 15916
mp 15695 2225 15917
intro 15918
dne 15919
mp 15693 15914 15920
intro 15921
intro 15849
intro 15923
mp 15695 2225 15924
intro 15925
dne 15926
mp 15675 15922 15927
intro 15928
mp 15696 15929 2225
mp 15839 2225 15930
intro 15931
gen 15932
mp 15698 15814 15933
intro 15934
dne 15935
mp 15661 2225 15936
intro 15937
gen 15938
mp 15554 15636 15939
intro 15940
dne 15941
intro 15942
mp 15510 2225 2225
intro 15944
intro 15945
mp 15512 2225 15946
intro 15947
dne 15948
mp 15510 15943 15949
intro 15950
mp 15504 2225 2225
intro 15952
intro 15953
mp 15512 2225 15954
intro 15955
dne 15956
mp 15504 15951 15957
intro 15958
mp 15513 2225 2225
intro 15960
intro 15961
mp 15515 2225 15962
intro 15963
dne 15964
mp 15513 15959 15965
intro 15966
mp 15515 2225 2745
intro 15968
dne 15969
mp 332 15967 15970
intro 15971
mp 15516 15972 2225
mp 15548 2225 15973
intro 15974
gen 15975
mp 15518 15535 15976
intro 15977
dne 15978
gen 15979
gen 15980
gen 15981
gen 15982
mp 803 15501 15983
intro 15984
imp 786 15689
imp 1549 15986
all 15987
all 15988
imp 15989 89
all 15990
imp 15991 89
imp 367 15992
all 15993
spec 15993 5 2225
mp 3139 15995 3185
intro 15996
= 184 648
imp 15998 89
all 15999
imp 16000 89
imp 16001 15986
all 16002
all 16003
imp 16004 89
all 16005
imp 16006 89
imp 510 16007
imp 15993 16008
all 16009
imp 266 738
all 16011
all 16012
imp 16013 89
all 16014
imp 16015 89
imp 2617 16016
ind 15993
= 0 274
imp 16019 89
all 16020
imp 16021 89
imp 16022 89
imp 272 16023
imp 16024 89
imp 14476 16025
imp 266 16026
all 16027
all 16028
spec 16014 0 2225
= 752 0
imp 16031 89
all 16032
imp 16033 89
imp 112 7708
imp 16034 16035
spec 7721 0 7722
spec 16036 5 16037
mp 266 16038 2225
mp 2617 16039 2624
mp 13024 13025 16040
intro 16041
dne 16042
intro 16043
intro 16044
gen 16045
gen 16046
mp 16029 16030 16047
intro 16048
intro 16049
mp 16017 16018 16050
= 184 650
imp 16052 89
all 16053
imp 16054 89
imp 819 622
imp 16055 16056
all 16057
all 16058
imp 16059 89
all 16060
imp 16061 89
imp 14756 89
all 16063
imp 786 89
all 16065
imp 16066 89
= 810 274
imp 16068 89
all 16069
imp 16070 89
imp 16071 89
imp 272 16072
imp 16073 89
imp 16074 89
all 16075
imp 16076 89
all 16077
spec 423 282 2225
spec 16078 142 16079
spec 16067 5 16080
imp 14821 15763
imp 880 16082
all 16083
all 16084
imp 16085 89
all 16086
imp 16087 89
* 648 282
s 16089
= 184 16090
imp 16091 89
all 16092
imp 16093 89
* 1 16090
+ 16095 17
= 5 16096
imp 16097 89
all 16098
imp 16099 89
imp 16100 89
imp 16094 16101
imp 16102 89
imp 15872 15763
imp 770 16104
all 16105
all 16106
imp 16107 89
imp 16103 16108
imp 16109 89
imp 16110 89
all 16111
imp 2230 1611
imp 332 16113
all 16114
* 650 599
s 16116
= 184 16117
imp 16118 89
all 16119
imp 16120 89
* 1 16117
+ 16122 17
= 5 16123
imp 16124 89
all 16125
imp 16126 89
imp 16127 89
imp 16121 16128
imp 16129 89
= 599 812
imp 16131 89
all 16132
imp 16133 89
imp 16134 89
imp 809 16135
imp 16136 89
= 127 812
imp 16138 89
all 16139
imp 16140 89
imp 16141 89
imp 809 16142
imp 16143 89
imp 16137 16144
imp 1741 16145
all 16146
all 16147
imp 16148 89
imp 16130 16149
imp 16150 89
imp 16151 89
all 16152
imp 16153 89
imp 2230 16154
imp 16115 16155
imp 3149 16156
imp 367 2596
imp 332 16158
all 16159
= 5 15332
imp 16161 89
all 16162
imp 16163 89
imp 16164 89
imp 15331 16165
imp 16166 89
= 606 14814
imp 16168 89
all 16169
imp 16170 89
imp 16171 89
imp 14812 16172
imp 16173 89
= 127 14814
imp 16175 89
all 16176
imp 16177 89
imp 16178 89
imp 14812 16179
imp 16180 89
imp 16174 16181
imp 598 16182
all 16183
all 16184
imp 16185 89
imp 16167 16186
imp 16187 89
imp 16188 89
all 16189
imp 16190 89
imp 2466 16191
imp 16160 16192
imp 8934 16193
all 16194
= 777 608
imp 16196 89
all 16197
imp 16198 89
imp 16199 89
imp 605 16200
imp 16201 89
imp 16202 622
imp 598 16203
all 16204
all 16205
imp 16206 89
imp 594 16207
imp 16208 89
imp 16209 89
all 16210
imp 16211 89
imp 367 16212
imp 587 16213
imp 580 16214
all 16215
all 16216
spec 638 5 2225
spec 16217 127 16218
spec 16195 17 16219
spec 16157 1 16220
mp 447 16221 2225
imp 2519 1611
imp 332 16223
spec 16224 1 2225
mp 332 16225 2225
= 143 599
imp 16227 89
all 16228
imp 16229 89
imp 2886 123
imp 4457 16231
spec 140 1 2225
spec 139 127 16233
spec 16232 282 16234
mp 451 16235 2225
mp 16230 16236 2225
mp 2466 16226 16237
intro 16238
intro 16239
gen 16240
mp 458 16222 16241
= 3669 142
imp 16243 89
all 16244
imp 16245 89
imp 7704 123
imp 14961 16247
spec 139 599 16233
spec 16248 127 16249
* 648 606
s 16251
= 7 16252
imp 16253 89
all 16254
imp 16255 89
* 1 16252
+ 16257 5
= 777 16258
imp 16259 89
all 16260
imp 16261 89
imp 16262 89
imp 16256 16263
imp 16264 89
imp 16265 6097
imp 819 6146
all 16267
= 8 1885
imp 16269 89
all 16270
imp 16271 89
imp 15320 16272
all 16273
all 16274
spec 643 599 2225
spec 16275 282 16276
spec 16268 17 16277
spec 16266 1 16278
mp 14756 16279 2225
mp 2519 16250 16280
mp 16246 16281 2225
mp 451 16242 16282
imp 14844 16144
imp 1834 16284
all 16285
all 16286
imp 16287 89
all 16288
imp 16289 89
spec 16288 1 2225
= 5 282
imp 16292 89
= 752 606
imp 16294 89
all 16295
imp 16296 89
= 599 15433
imp 16298 89
all 16299
imp 16300 89
imp 16301 89
imp 15432 16302
imp 16303 89
= 142 15433
imp 16305 89
all 16306
imp 16307 89
imp 16308 89
imp 15432 16309
imp 16310 89
imp 16304 16311
imp 16297 16312
= 282 14814
imp 16314 89
all 16315
imp 16316 89
imp 16317 89
imp 14812 16318
imp 16319 89
imp 16174 16320
imp 2012 16321
all 16322
spec 16323 5 2225
spec 16313 1 16324
mp 770 16325 2225
* 386 1885
s 16327
= 7 16328
imp 16329 89
all 16330
imp 16331 89
* 1 16328
+ 16333 5
= 4225 16334
imp 16335 89
all 16336
imp 16337 89
imp 16338 89
imp 16332 16339
imp 16340 89
imp 16341 16304
imp 16297 16342
imp 14868 16174
imp 2012 16344
all 16345
spec 16346 5 2225
spec 16343 1 16347
mp 770 16348 2225
mp 14821 16349 2225
mp 15872 16326 16350
intro 16351
spec 14963 282 14964
spec 12162 282 12163
mp 880 16354 2225
mp 8848 16353 16355
mp 16293 16356 2225
mp 770 16352 16357
mp 15763 2225 16358
intro 16359
* 6 777
s 16361
= 184 16362
imp 16363 89
all 16364
imp 16365 89
* 1 16362
+ 16367 17
= 142 16368
imp 16369 89
all 16370
imp 16371 89
imp 16372 89
imp 16366 16373
imp 16374 89
subst 1203 5 282 2225 3906
* 876 810
s 16377
= 7 16378
imp 16379 89
all 16380
imp 16381 89
* 1 16378
+ 16383 5
= 1885 16384
imp 16385 89
all 16386
imp 16387 89
imp 16388 89
imp 16382 16389
imp 16390 89
* 1830 777
s 16392
= 7 16393
imp 16394 89
all 16395
imp 16396 89
* 1 16393
+ 16398 5
= 142 16399
imp 16400 89
all 16401
imp 16402 89
imp 16403 89
imp 16397 16404
imp 16405 89
= 649 16378
imp 16407 89
all 16408
imp 16409 89
+ 16383 142
= 1885 16411
imp 16412 89
all 16413
imp 16414 89
imp 16415 89
imp 16410 16416
imp 16417 89
* 1830 1885
s 16419
= 2131 16420
imp 16421 89
all 16422
imp 16423 89
* 1 16420
+ 16425 282
= 4225 16426
imp 16427 89
all 16428
imp 16429 89
imp 16430 89
imp 16424 16431
imp 16432 89
= 7 16420
imp 16434 89
all 16435
imp 16436 89
+ 16425 5
= 4225 16438
imp 16439 89
all 16440
imp 16441 89
imp 16442 89
imp 16437 16443
imp 16444 89
imp 16445 2288
imp 16433 16446
* 2368 4225
s 16448
= 184 16449
imp 16450 89
all 16451
imp 16452 89
* 1 16449
+ 16454 17
= 4300 16455
imp 16456 89
all 16457
imp 16458 89
imp 16459 89
imp 16453 16460
imp 16461 89
= 7 16449
imp 16463 89
all 16464
imp 16465 89
+ 16454 5
= 4300 16467
imp 16468 89
all 16469
imp 16470 89
imp 16471 89
imp 16466 16472
imp 16473 89
imp 16474 119
imp 16462 16475
all 16476
* 386 4300
s 16478
= 184 16479
imp 16480 89
all 16481
imp 16482 89
* 1 16479
+ 16484 17
= 4356 16485
imp 16486 89
all 16487
imp 16488 89
imp 16489 89
imp 16483 16490
imp 16491 89
= 7 16479
imp 16493 89
all 16494
imp 16495 89
+ 16484 5
= 4356 16497
imp 16498 89
all 16499
imp 16500 89
imp 16501 89
imp 16496 16502
imp 16503 89
imp 16504 119
imp 16492 16505
all 16506
all 16507
= 4616 549
imp 16509 89
all 16510
imp 16511 89
imp 16512 89
imp 547 16513
imp 16514 89
= 4616 704
imp 16516 89
all 16517
imp 16518 89
imp 16519 89
imp 703 16520
imp 16521 89
imp 16522 119
imp 16515 16523
all 16524
all 16525
all 16526
spec 717 810 2225
spec 16527 777 16528
spec 16508 282 16529
spec 16477 127 16530
spec 16447 1 16531
mp 16418 16532 2225
mp 16391 16533 2225
subst 16406 127 1 16534 2225
intro 16535
* 6 1885
s 16537
= 184 16538
imp 16539 89
all 16540
imp 16541 89
* 1 16538
+ 16543 17
= 4225 16544
imp 16545 89
all 16546
imp 16547 89
imp 16548 89
imp 16542 16549
imp 16550 89
refl 282
law 16552
subst 2597 282 5 16376 16553
subst 16551 5 282 16554 2225
mp 16391 16536 16555
subst 16375 282 5 16376 16556
mp 15763 2225 16557
intro 16558
mp 16293 16360 16559
intro 16560
dne 16561
intro 16562
intro 16563
gen 16564
gen 16565
mp 16085 16291 16566
intro 16567
intro 16568
mp 16107 2225 2225
intro 16570
intro 16571
mp 16109 2225 16572
intro 16573
dne 16574
mp 16107 16569 16575
intro 16576
mp 16103 2225 2225
intro 16578
intro 16579
mp 16109 2225 16580
intro 16581
dne 16582
mp 16103 16577 16583
intro 16584
mp 16110 16585 2225
mp 16290 2225 16586
intro 16587
gen 16588
mp 16112 16283 16589
intro 16590
dne 16591
mp 16088 2225 16592
intro 16593
gen 16594
mp 16064 16081 16595
intro 16596
dne 16597
mp 16062 2225 16598
intro 16599
gen 16600
mp 15991 2799 16601
intro 16602
dne 16603
intro 16604
imp 201 123
imp 13686 16606
spec 139 208 16233
spec 16607 17 16608
spec 117 1 2225
mp 117 16609 16610
mp 510 16611 2225
mp 367 16605 16612
intro 16613
intro 16614
gen 16615
mp 16010 16051 16616
mp 15994 15997 16617
intro 16618
intro 16619
intro 16620
gen 16621
gen 16622
gen 16623
gen 16624
mp 751 15985 16625
intro 16626
+ 557 5
= 16628 282
imp 16629 89
all 16630
imp 16631 89
imp 16632 89
imp 703 16633
imp 16634 89
+ 557 17
= 16636 282
imp 16637 89
all 16638
imp 16639 89
imp 16640 89
imp 547 16641
imp 16642 89
= 752 16090
imp 16644 89
all 16645
imp 16646 89
* 16090 1
+ 16648 127
= 16649 599
imp 16650 89
all 16651
imp 16652 89
imp 16653 89
imp 16647 16654
imp 16655 89
= 7 16090
imp 16657 89
all 16658
imp 16659 89
+ 16648 5
= 16661 599
imp 16662 89
all 16663
imp 16664 89
imp 16665 89
imp 16660 16666
imp 16667 89
imp 16668 1506
imp 16656 16669
* 16117 1
+ 16671 17
= 16672 606
imp 16673 89
all 16674
imp 16675 89
imp 16676 89
imp 16121 16677
imp 16678 89
= 7 16117
imp 16680 89
all 16681
imp 16682 89
+ 16671 5
= 16684 606
imp 16685 89
all 16686
imp 16687 89
imp 16688 89
imp 16683 16689
imp 16690 89
imp 16691 119
imp 16679 16692
all 16693
= 674 777
imp 16695 89
all 16696
imp 16697 89
imp 16698 89
imp 673 16699
imp 16700 89
= 392 777
imp 16702 89
all 16703
imp 16704 89
imp 16705 89
imp 390 16706
imp 16707 89
imp 16708 119
imp 16701 16709
all 16710
all 16711
spec 693 142 2225
spec 16712 267 16713
spec 16694 5 16714
spec 16670 1 16715
+ 16095 5
= 599 16717
imp 16718 89
all 16719
imp 16720 89
imp 16721 89
imp 16660 16722
imp 16723 89
imp 16724 16668
* 601 1
+ 16726 5
= 16727 606
imp 16728 89
all 16729
imp 16730 89
imp 16731 89
imp 605 16732
imp 16733 89
imp 615 16734
all 16735
= 777 274
imp 16737 89
all 16738
imp 16739 89
imp 16740 89
imp 272 16741
imp 16742 89
= 406 777
imp 16744 89
all 16745
imp 16746 89
imp 16747 89
imp 272 16748
imp 16749 89
imp 16743 16750
all 16751
all 16752
spec 698 142 2225
spec 16753 127 16754
spec 16736 17 16755
spec 16725 5 16756
mp 556 16757 2225
mp 16643 16716 16758
spec 16725 1 16756
mp 711 16760 2225
mp 16635 16759 16761
intro 16762
intro 16763
gen 16764
gen 16765
gen 16766
gen 16767
gen 16768
mp 718 16627 16769
intro 16770
mp 272 2225 2225
intro 16772
intro 16773
mp 280 2225 16774
intro 16775
dne 16776
mp 272 2225 16777
mp 278 2225 2225
intro 16779
intro 16780
mp 280 2225 16781
intro 16782
dne 16783
spec 16638 1 2225
* 515 5
+ 16786 17
= 16787 1
subst 2579 142 274 2225 2689
= 16787 42
= 557 548
spec 66 268 2225
spec 16791 1 16792
refl 406
law 16794
subst 16790 405 273 16793 16795
subst 16788 274 142 16789 16796
mp 407 16785 16797
intro 16798
mp 16640 2225 16799
intro 16800
gen 16801
mp 277 16784 16802
intro 16803
dne 16804
mp 410 16778 16805
intro 16806
intro 16807
gen 16808
gen 16809
gen 16810
gen 16811
mp 699 16771 16812
intro 16813
imp 660 89
all 16815
+ 655 17
= 656 16817
= 3391 3440
= 142 127
imp 16819 16820
spec 9863 17 9864
spec 16821 655 16822
+ 7512 142
= 16824 1
* 650 1
+ 16826 127
+ 7512 127
= 16827 16828
= 752 650
imp 16830 89
all 16831
imp 16832 89
= 649 876
imp 16834 89
all 16835
imp 16836 89
+ 1761 127
= 16838 599
+ 16826 142
= 16840 599
imp 16841 219
imp 16839 16842
imp 16837 16843
= 2131 1830
imp 16845 89
all 16846
imp 16847 89
+ 2016 142
= 16849 606
* 876 1
+ 16851 282
= 16852 606
imp 16853 219
imp 16850 16854
imp 16848 16855
all 16856
= 2183 2368
imp 16858 89
all 16859
imp 16860 89
+ 4273 282
= 16862 777
* 1830 1
+ 16864 17
= 16865 777
imp 16866 219
imp 16863 16867
imp 16861 16868
all 16869
all 16870
= 649 2520
imp 16872 89
all 16873
imp 16874 89
+ 4480 127
= 16876 810
* 2368 1
+ 16878 17
= 16879 810
imp 16880 219
imp 16877 16881
imp 16875 16882
all 16883
all 16884
all 16885
all 9794
spec 668 282 2225
spec 16887 142 16888
spec 16886 17 16889
spec 16871 127 16890
spec 16857 1 16891
spec 16844 5 16892
mp 16833 16893 2225
mp 660 16894 2225
mp 657 16895 2225
mp 123 14236 16896
= 2131 876
imp 16898 89
all 16899
imp 16900 89
= 16824 599
= 16827 599
imp 16903 367
imp 16902 16904
imp 16901 16905
= 2183 1830
imp 16907 89
all 16908
imp 16909 89
+ 2016 282
= 16911 606
+ 16851 142
= 16913 606
imp 16914 219
imp 16912 16915
imp 16910 16916
all 16917
= 2231 2368
imp 16919 89
all 16920
imp 16921 89
+ 4273 599
= 16923 777
imp 16924 16867
imp 16922 16925
all 16926
all 16927
spec 16886 127 16889
spec 16928 17 16929
spec 16918 5 16930
spec 16906 1 16931
mp 654 16932 2225
mp 657 16933 2225
mp 660 16934 2225
mp 219 16897 16935
subst 1203 5 1 16936 3906
subst 1000 1 5 16937 3288
refl 16817
law 16939
subst 16829 5 1 16938 16940
= 1 16838
refl 659
law 16943
subst 16942 659 282 2225 16944
subst 6081 659 16817 16941 16945
subst 16825 282 16817 16946 2225
mp 16818 16823 16947
mp 7401 2225 16948
intro 16949
gen 16950
mp 16816 2225 16951
intro 16952
dne 16953
mp 37 2225 16954
intro 16955
gen 16956
mp 677 2225 16957
intro 16958
dne 16959
intro 16960
mp 685 2225 2225
intro 16962
intro 16963
mp 687 2225 16964
intro 16965
dne 16966
mp 685 16961 16967
intro 16968
mp 390 2225 2225
intro 16970
intro 16971
mp 687 2225 16972
intro 16973
dne 16974
mp 390 16969 16975
intro 16976
mp 688 16977 2225
intro 16978
mp 678 2225 2225
intro 16980
intro 16981
mp 680 2225 16982
intro 16983
dne 16984
mp 678 16979 16985
intro 16986
intro 11882
intro 16988
mp 680 2225 16989
intro 16990
dne 16991
mp 673 16987 16992
intro 16993
mp 681 16994 2225
intro 16995
intro 16996
gen 16997
gen 16998
gen 16999
gen 17000
mp 694 16814 17001
intro 17002
s 16824
+ 17004 1
= 17005 16824
imp 17006 89
all 17007
imp 17008 89
spec 196 656 2225
+ 16838 1
= 17011 16824
imp 17012 89
all 17013
imp 17014 89
= 17005 16838
imp 17016 89
all 17017
imp 17018 89
+ 7879 282
s 17020
+ 17021 1
+ 12510 142
= 17022 17023
imp 17024 89
all 17025
imp 17026 89
+ 17023 1
= 17028 5
imp 17029 89
all 17030
imp 17031 89
= 17022 5
imp 17033 89
all 17034
imp 17035 89
imp 17032 17036
imp 17027 17037
* 1830 142
+ 17039 599
s 17040
+ 17041 1
= 17042 17
imp 17043 89
all 17044
imp 17045 89
= 17042 5
imp 17047 89
all 17048
imp 17049 89
imp 123 17050
imp 17046 17051
all 17052
s 656
spec 140 17054 2225
spec 17053 659 17055
spec 17038 656 17056
+ 7512 650
+ 17058 1
= 17059 16838
imp 17060 89
all 17061
imp 17062 89
= 17005 17058
imp 17064 89
all 17065
imp 17066 89
+ 7879 876
= 17022 17068
imp 17069 89
all 17070
imp 17071 89
+ 17068 1
= 17073 5
imp 17074 89
all 17075
imp 17076 89
imp 17077 17036
imp 17072 17078
+ 655 648
spec 17053 17080 17055
spec 17079 659 17081
+ 7512 648
+ 17083 1
= 17084 17058
imp 17085 89
all 17086
imp 17087 89
= 17005 17083
imp 17089 89
all 17090
imp 17091 89
+ 7879 650
= 17022 17093
imp 17094 89
all 17095
imp 17096 89
+ 17093 1
= 17098 5
imp 17099 89
all 17100
imp 17101 89
imp 17102 17036
imp 17097 17103
+ 655 386
spec 17053 17105 17055
spec 17104 17080 17106
= 17054 17105
= 17004 1
imp 17109 17036
spec 125 17054 2225
spec 17110 17105 17111
= 1 17083
addS 655 127
law 17114
refl 17105
law 17116
subst 17113 17105 17054 17115 17117
mp 17108 17112 17118
mp 17092 17107 17119
= 12498 7512
imp 17121 89
all 17122
imp 17123 89
+ 7879 1
= 17125 7879
imp 17126 89
all 17127
imp 17128 89
+ 7879 5
= 17098 17130
imp 17131 89
all 17132
imp 17133 89
imp 9924 17134
imp 17129 17135
+ 17039 1
= 17137 17039
imp 17138 89
all 17139
imp 17140 89
+ 17039 17
+ 17142 1
+ 17039 5
= 17143 17144
imp 17145 89
all 17146
imp 17147 89
imp 123 17148
imp 17141 17149
all 17150
+ 15134 1
= 17152 127
imp 17153 89
all 17154
imp 17155 89
+ 15134 17
+ 17157 1
= 17158 150
imp 17159 89
all 17160
imp 17161 89
imp 123 17162
imp 17156 17163
all 17164
all 17165
spec 159 655 2225
spec 17166 655 17167
spec 17151 386 17168
spec 17136 648 17169
spec 107 655 2225
mp 17124 17170 17171
mp 654 17172 2225
mp 17088 17120 17173
mp 17067 17082 17174
+ 1761 1
= 17176 16838
imp 17177 89
all 17178
imp 17179 89
= 17059 1761
imp 17181 89
all 17182
imp 17183 89
= 17073 12510
imp 17185 89
all 17186
imp 17187 89
= 12511 5
imp 17189 89
all 17190
imp 17191 89
imp 17192 17077
imp 17188 17193
+ 17039 1830
+ 17195 1
= 17196 17
imp 17197 89
all 17198
imp 17199 89
= 17196 5
imp 17201 89
all 17202
imp 17203 89
imp 123 17204
imp 17200 17205
all 17206
spec 140 17080 2225
spec 17207 658 17208
spec 17194 659 17209
* 650 183
+ 17211 1
= 17212 1761
imp 17213 89
all 17214
imp 17215 89
= 17059 17211
imp 17217 89
all 17218
imp 17219 89
* 876 386
= 17073 17221
imp 17222 89
all 17223
imp 17224 89
+ 17221 1
= 17226 5
imp 17227 89
all 17228
imp 17229 89
imp 17230 17077
imp 17225 17231
* 648 6
spec 17207 17233 17208
spec 17232 658 17234
= 17080 17233
= 17058 1
imp 17237 17077
spec 125 17080 2225
spec 17238 17233 17239
= 1 17211
mulS 648 5
law 17242
refl 17233
law 17244
subst 17241 17233 17080 17243 17245
mp 17236 17240 17246
mp 17220 17235 17247
= 17226 2016
imp 17249 89
all 17250
imp 17251 89
imp 7708 17252
imp 7878 17253
= 2231 1830
imp 17255 89
all 17256
imp 17257 89
= 13503 4273
imp 17259 89
all 17260
imp 17261 89
imp 123 17262
imp 17258 17263
all 17264
= 2369 127
imp 17266 89
all 17267
imp 17268 89
* 2368 17
+ 17270 1
= 17271 163
imp 17272 89
all 17273
imp 17274 89
imp 123 17275
imp 17269 17276
all 17277
all 17278
spec 172 648 2225
spec 17279 648 17280
spec 17265 6 17281
spec 17254 1 17282
mp 7874 17283 7912
mp 201 17284 2225
mp 17216 17248 17285
mp 17184 17210 17286
= 659 659
spec 17178 17 2225
mp 17288 17289 16944
intro 17290
mp 17180 17287 17291
mp 17063 17175 17292
mp 17019 17057 17293
= 659 656
= 16838 1
imp 17296 17032
spec 125 659 2225
spec 17297 656 17298
= 1 16824
refl 656
law 17301
subst 17300 656 282 2225 17302
subst 17296 282 656 17303 2225
mp 17295 17299 17304
mp 17015 17294 17305
mp 17009 17010 17306
intro 17307
mp 201 17308 13884
intro 17309
dne 17310
intro 17311
intro 17312
intro 17313
gen 17314
gen 17315
gen 17316
gen 17317
gen 17318
gen 17319
mp 669 17003 17320
intro 17321
mp 219 13998 11591
spec 3104 1 3105
subst 1000 1 5 2225 3288
mp 119 17324 17325
mp 123 2225 17326
intro 17327
mp 1008 17323 17328
intro 17329
gen 17330
gen 17331
mp 647 17322 17332
intro 17333
+ 5 273
= 17335 142
spec 4455 273 2225
* 5 515
+ 17 17338
= 17339 1
spec 4128 273 4129
subst 17340 274 142 16789 17341
mp 17336 17337 17342
intro 17343
mp 4457 2225 17344
intro 17345
gen 17346
mp 277 16784 17347
intro 17348
dne 17349
intro 17350
gen 17351
gen 17352
gen 17353
gen 17354
mp 644 17334 17355
intro 17356
s 9818
* 17358 1
* 16090 17
s 17360
= 17359 17361
imp 17362 89
all 17363
imp 17364 89
imp 1458 17365
all 17366
imp 17367 89
all 17368
imp 219 455
imp 332 17370
all 17371
* 6 599
s 17373
* 17374 1
* 14743 17
s 17376
= 17375 17377
imp 17378 89
all 17379
imp 17380 89
imp 510 17381
all 17382
imp 17383 89
all 17384
imp 17385 89
imp 17372 17386
imp 447 17387
spec 529 17 2225
spec 17388 5 17389
mp 580 17390 2225
mp 587 17391 2225
+ 16095 127
= 5 17393
imp 17394 89
all 17395
imp 17396 89
imp 17397 89
imp 16647 17398
imp 17399 89
imp 786 15763
imp 770 17401
all 17402
all 17403
imp 17404 89
imp 17400 17405
imp 17406 89
imp 17407 89
all 17408
imp 17409 89
s 16786
* 514 282
+ 17412 17
* 17411 17413
+ 282 17414
= 17415 549
imp 17416 89
all 17417
imp 17418 89
imp 17419 89
imp 547 17420
imp 17421 89
* 16117 127
s 17423
* 16116 606
+ 17425 142
* 17424 17426
+ 606 17427
= 17428 608
imp 17429 89
all 17430
imp 17431 89
imp 17432 89
imp 605 17433
imp 17434 89
imp 615 17435
imp 598 17436
all 17437
all 17438
imp 17439 89
imp 17422 17440
imp 17441 89
s 405
* 267 142
+ 17444 5
* 17443 17445
+ 142 17446
spec 17408 17447 2225
= 25 514
imp 17449 89
all 17450
imp 17451 89
spec 12606 267 12607
= 143 514
imp 17454 89
all 17455
imp 17456 89
imp 2886 136
imp 9744 17458
spec 3075 127 3076
spec 17459 267 17460
mp 8763 17461 2225
= 3121 514
imp 17463 89
all 17464
imp 17465 89
= 143 3120
imp 17467 89
all 17468
imp 17469 89
* 51 282
= 2878 17471
imp 17472 89
all 17473
imp 17474 89
+ 17471 1
= 17476 5
imp 17477 89
all 17478
imp 17479 89
imp 17480 2886
imp 17475 17481
spec 3603 3089 3604
spec 17482 267 17483
= 127 3089
spec 3616 3089 3617
= 1 3120
spec 56 127 2225
refl 3089
law 17489
subst 17487 3089 127 17488 17490
mp 17485 17486 17491
mp 17470 17484 17492
= 17476 655
imp 17494 89
all 17495
imp 17496 89
imp 2886 17497
imp 9704 17498
= 319 650
imp 17500 89
all 17501
imp 17502 89
= 3080 1761
imp 17504 89
all 17505
imp 17506 89
imp 123 17507
imp 17503 17508
all 17509
spec 3164 183 3165
spec 17510 127 17511
spec 17499 127 17512
spec 323 17 2225
mp 9700 17513 17514
mp 2962 17515 3688
mp 17466 17493 17516
mp 17457 17462 17517
mp 17452 17453 17518
mp 547 2225 17519
* 1 17445
+ 17521 142
* 17522 268
+ 17523 5
= 17447 17524
spec 17417 17522 2225
s 557
* 17527 17413
+ 282 17528
* 1 17413
+ 17530 282
* 17531 515
+ 17532 17
= 17529 17533
s 16648
* 16089 599
+ 17536 5
* 17535 17537
+ 599 17538
* 1 17537
+ 17540 599
* 17541 16090
+ 17542 5
= 17539 17543
all 17544
s 16671
* 16116 17
+ 17547 5
* 17546 17548
+ 17 17549
* 1 17548
+ 17551 17
* 17552 16117
+ 17553 5
= 17550 17554
all 17555
all 17556
spec 542 267 2225
spec 17557 142 17558
spec 17545 5 17559
spec 17534 1 17560
mp 17525 17526 17561
intro 17562
mp 17419 17520 17563
intro 17564
mp 17422 2225 17565
= 16726 17427
imp 17567 89
all 17568
imp 17569 89
* 15295 1
= 17571 5
imp 17572 89
all 17573
imp 17574 89
+ 777 5
= 17576 15332
imp 17577 89
all 17578
imp 17579 89
imp 17580 89
imp 15331 17581
imp 17582 89
imp 17575 17583
imp 15339 17584
+ 17536 127
* 17361 17586
= 184 15341
imp 17588 89
all 17589
imp 17590 89
+ 15346 17
= 810 17592
imp 17593 89
all 17594
imp 17595 89
imp 17596 89
imp 17591 17597
imp 17598 89
* 15341 1
= 17600 5
imp 17601 89
all 17602
imp 17603 89
+ 810 5
= 17605 17592
imp 17606 89
all 17607
imp 17608 89
imp 17609 89
imp 17591 17610
imp 17611 89
imp 17604 17612
imp 17599 17613
all 17614
= 184 15880
imp 17616 89
all 17617
imp 17618 89
+ 15885 17
= 1885 17620
imp 17621 89
all 17622
imp 17623 89
imp 17624 89
imp 17619 17625
imp 17626 89
* 15880 1
= 17628 5
imp 17629 89
all 17630
imp 17631 89
+ 1885 5
= 17633 17620
imp 17634 89
all 17635
imp 17636 89
imp 17637 89
imp 17619 17638
imp 17639 89
imp 17632 17640
imp 17627 17641
all 17642
all 17643
= 4225 549
imp 17645 89
all 17646
imp 17647 89
imp 17648 89
imp 547 17649
imp 17650 89
+ 4225 5
= 17652 549
imp 17653 89
all 17654
imp 17655 89
imp 17656 89
imp 547 17657
imp 17658 89
imp 561 17659
imp 17651 17660
all 17661
all 17662
all 17663
spec 575 599 2225
spec 17664 282 17665
spec 17644 5 17666
spec 17615 1 17667
spec 17585 17587 17668
mp 615 17669 2225
= 16726 17424
imp 17671 89
all 17672
imp 17673 89
* 876 606
s 17675
* 17676 142
s 17677
= 17571 17678
imp 17679 89
all 17680
imp 17681 89
* 17678 5
= 17571 17683
imp 17684 89
all 17685
imp 17686 89
imp 17682 17687
= 17600 17
imp 17689 89
all 17690
imp 17691 89
= 17600 69
imp 17693 89
all 17694
imp 17695 89
imp 17692 17696
all 17697
spec 352 17358 2225
spec 17698 17361 17699
spec 17688 17586 17700
* 6 606
s 17702
* 17703 1
= 17704 17678
imp 17705 89
all 17706
imp 17707 89
imp 9304 17708
spec 17709 5 2225
mp 598 17710 2225
mp 17674 17701 17711
mp 17570 17670 17712
intro 17713
intro 17714
gen 17715
gen 17716
mp 17439 17566 17717
intro 17718
mp 17442 17448 17719
intro 17720
mp 17410 2225 17721
intro 17722
gen 17723
mp 17369 17392 17724
intro 17725
dne 17726
intro 17727
intro 17728
intro 17729
gen 17730
gen 17731
gen 17732
gen 17733
mp 639 17357 17734
intro 17735
mp 547 2225 2225
intro 17737
intro 17738
mp 555 2225 17739
intro 17740
dne 17741
mp 547 2225 17742
mp 553 2225 2225
intro 17744
intro 17745
mp 555 2225 17746
intro 17747
dne 17748
+ 599 17
= 17750 17393
imp 17751 89
all 17752
imp 17753 89
= 16648 17
imp 17755 89
all 17756
+ 606 127
+ 16122 142
= 17758 17759
imp 17760 89
all 17761
imp 17762 89
* 8 16090
+ 17764 127
= 17750 17765
spec 17761 8 2225
* 18 16117
+ 17768 142
= 3440 17769
* 5 16090
+ 17771 127
refl 599
law 17773
subst 7029 599 17772 2225 17774
* 17 16117
+ 17776 142
+ 17777 1
= 17778 17769
* 16117 5
= 1 17780
refl 16648
law 17782
subst 17781 16648 17 2225 17783
subst 1276 17 16648 17784 3040
+ 17777 17780
= 17786 1
* 1 8372
* 5 8372
+ 283 127
+ 17789 17790
+ 5 17791
+ 3318 17792
+ 17788 17793
+ 1 17794
= 1 17769
= 17769 1
+ 17789 283
+ 5 17798
+ 3318 17799
+ 17788 17800
+ 1 17801
+ 17802 127
* 5 8434
* 17 8434
+ 17805 7402
+ 17 17806
+ 949 17807
+ 17804 17808
+ 5 17809
+ 17810 142
= 17811 1
+ 17801 127
+ 1 17813
+ 17809 142
+ 5 17815
= 17816 8
= 17815 1
+ 17800 127
+ 17788 17819
+ 17808 142
+ 17804 17821
+ 17804 1
= 17822 17823
= 17821 1
+ 17799 127
+ 3318 17826
+ 17807 142
+ 949 17828
+ 949 1
= 17829 17830
= 17828 1
+ 17798 127
+ 5 17833
+ 17806 142
+ 17 17835
= 17836 25
+ 17806 1
+ 7402 1
+ 17805 17839
= 17838 17840
* 599 606
* 127 17842
+ 17843 5
+ 17844 1
+ 17843 8
= 17845 17846
all 17847
spec 23 17789 2225
spec 17848 283 17849
spec 17841 127 17850
refl 17834
law 17852
subst 17837 17833 17791 17851 17853
+ 17807 1
+ 17 17838
= 17855 17856
+ 127 8
= 174 17858
all 17859
spec 23 5 2225
spec 17860 17798 17861
spec 17857 127 17862
subst 17832 17834 17792 17854 17863
refl 17827
law 17865
subst 17831 17826 17792 17864 17866
+ 17808 1
+ 949 17855
= 17868 17869
+ 10645 5
+ 17871 1
+ 10645 8
= 17872 17873
all 17874
spec 23 3318 2225
spec 17875 17799 17876
spec 17870 127 17877
subst 17825 17827 17793 17867 17878
refl 17820
law 17880
subst 17824 17819 17793 17879 17881
+ 17809 1
+ 17804 17868
= 17883 17884
* 17 17842
+ 17886 5
+ 17887 1
+ 17886 8
= 17888 17889
all 17890
spec 23 17788 2225
spec 17891 17800 17892
spec 17885 127 17893
subst 17818 17820 17794 17882 17894
refl 17814
law 17896
subst 17817 17813 17794 17895 17897
+ 17810 1
+ 5 17883
= 17899 17900
spec 23 1 2225
spec 22 17801 17902
spec 17901 127 17903
subst 17812 17814 17795 17898 17904
= 17769 3391
= 17768 1
+ 8372 282
+ 51 17908
* 13 17909
+ 8434 599
+ 51 17911
* 11318 17912
= 17913 1
+ 17788 3318
+ 1 17915
+ 17916 17799
+ 17804 949
+ 5 17918
+ 17919 17807
= 17920 1
+ 17915 17799
+ 1 17922
+ 17918 17807
+ 5 17924
= 17925 8
+ 17918 1
+ 17804 17830
= 17927 17928
spec 17891 3318 17892
spec 17929 17799 17930
refl 17923
law 17932
subst 17926 17922 17801 17931 17933
+ 17919 1
+ 5 17927
= 17935 17936
spec 22 17915 17902
spec 17937 17799 17938
subst 17921 17923 17802 17934 17939
* 1 17909
* 5 17909
+ 17941 17942
* 5 17912
* 17 17912
+ 17944 17945
= 17946 1
+ 17916 17942
+ 17919 17945
= 17949 17935
= 17945 1
* 5 17908
+ 3770 17952
* 17 17911
+ 2915 17954
= 17955 1
+ 5 17952
+ 17 17954
= 17958 25
+ 8434 1
* 17 17960
+ 17805 70
= 17961 17962
* 127 8
+ 163 341
= 17964 17965
all 17966
spec 74 5 2225
spec 17967 8372 17968
spec 17963 282 17969
refl 17957
law 17971
subst 17959 17952 17798 17970 17972
+ 1 17954
= 17955 17974
refl 17953
law 17976
subst 17975 3770 5 5294 17977
subst 17956 17957 17799 17973 17978
* 17 319
+ 2915 70
= 17980 17981
spec 17967 51 17968
spec 17982 17908 17983
subst 17951 17953 17799 17979 17984
refl 17948
law 17986
subst 17950 17942 17799 17985 17987
+ 1 17945
= 17946 17989
= 17944 1
* 1 17908
+ 52 17992
* 5 17911
+ 3770 17994
= 17995 1
+ 1 17992
+ 5 17994
= 17998 8
* 5 17960
+ 17804 59
= 18000 18001
spec 73 8372 3789
spec 18002 282 18003
refl 17997
law 18005
subst 17999 17992 17915 18004 18006
+ 1 17994
= 17995 18008
refl 17993
law 18010
subst 18009 52 1 3776 18011
subst 17996 17997 17916 18007 18012
spec 3788 17908 3790
subst 17991 17993 17916 18013 18014
refl 17943
law 18016
subst 17990 17941 17916 18015 18017
subst 17947 17948 17917 17988 18018
* 11318 1
+ 59 70
= 18020 18021
spec 80 1 2225
spec 79 5 18023
spec 18022 17909 18024
subst 17914 17943 17917 18019 18025
subst 17914 17917 17802 17940 18026
* 13 16090
* 11318 16117
= 18029 18020
= 16117 1
+ 17908 51
+ 17911 51
= 18033 1
+ 51 282
+ 8372 18035
+ 8434 319
+ 51 17960
= 18037 18038
+ 17842 8
+ 17842 1
+ 5 18041
= 18040 18042
all 18043
spec 34 8372 2225
spec 18044 51 18045
spec 18039 282 18046
+ 8372 5591
+ 599 51
+ 8434 18049
= 18050 17960
spec 10985 51 10986
refl 18048
law 18053
subst 18051 5591 18035 18052 18054
+ 17911 1
+ 8434 2982
= 18056 18057
+ 17842 5
+ 18059 1
= 18060 18040
all 18061
spec 23 8372 2225
spec 18062 282 18063
spec 18058 51 18064
subst 18034 18048 18036 18055 18065
subst 18034 18036 17909 18047 18066
s 17908
= 1 18033
+ 17908 0
s 18070
+ 17911 0
s 18072
= 18073 208
add0 17908
law 18075
refl 18071
law 18077
subst 18074 18070 17908 18076 18078
addS 17908 0
law 18080
subst 18034 18071 18068 18079 18081
refl 18032
law 18083
subst 18069 18032 18068 18082 18084
= 16117 208
= 16116 1
* 5577 282
* 18035 599
= 18089 1
+ 282 8372
spec 10985 8372 10986
+ 17471 8372
* 51 599
+ 18094 8434
+ 1 8434
= 18095 18096
spec 56 282 2225
refl 18093
law 18099
subst 18097 17471 282 18098 18100
* 18035 1
+ 55 1363
= 18102 18103
spec 12293 142 12294
spec 18104 282 18105
subst 18090 18093 18091 18101 18106
subst 18090 18091 17908 18092 18107
= 16116 5347
= 650 1
= 1 5591
= 5591 1
= 5221 208
add0 142
law 18114
refl 13448
law 18116
subst 18113 13447 142 18115 18117
addS 142 0
law 18119
subst 18112 13448 648 18118 18120
refl 5589
law 18122
subst 18111 5589 648 18121 18123
subst 18110 5589 5577 5594 18124
refl 16089
law 18126
subst 18109 648 5577 18125 18127
subst 18087 18088 17908 18108 18128
refl 16090
law 18130
subst 18086 16089 17908 18129 18131
subst 18031 18068 18032 18085 18132
subst 18031 18032 17909 18067 18133
refl 18028
law 18135
subst 18030 16090 17909 18134 18136
= 17768 16122
refl 17764
law 18139
subst 18138 8 13 11340 18140
subst 17907 18028 17910 18137 18141
subst 17907 17910 17802 18027 18142
refl 17765
law 18144
subst 17906 17764 17802 18143 18145
subst 17797 17803 17795 17905 18146
subst 17796 17765 17795 18147 18145
+ 17792 17916
+ 7402 142
+ 17805 18150
+ 17 18151
+ 18152 17919
= 18153 1
+ 3318 17791
+ 17788 18155
+ 1 18156
+ 5 18157
+ 949 18151
+ 17804 18159
+ 5 18160
+ 17 18161
= 18162 1
+ 5 18156
+ 1 18164
+ 17 18160
+ 5 18166
= 18167 8
= 18166 1
+ 5 18155
+ 17788 18170
+ 17 18159
+ 17804 18172
= 18173 17823
+ 17 17830
+ 949 25
= 18175 18176
+ 5 128
= 17858 18178
all 18179
spec 34 5 2225
spec 18180 3318 18181
spec 18177 17791 18182
refl 18171
law 18184
subst 18174 18170 17793 18183 18185
+ 17 17823
+ 17804 25
= 18187 18188
spec 18180 17788 18181
spec 18189 18155 18190
subst 18169 18171 17794 18186 18191
refl 18165
law 18193
subst 18168 18164 17794 18192 18194
spec 18180 1 18181
spec 32 18156 18196
subst 18163 18165 17795 18195 18197
+ 17791 17916
+ 5 18199
+ 18151 17919
+ 17 18201
= 18202 25
= 18201 1
+ 3318 17790
+ 17788 18205
+ 1 18206
+ 17789 18207
+ 949 18150
+ 17804 18209
+ 5 18210
+ 17805 18211
= 18212 1
+ 17789 18206
+ 1 18214
+ 17805 18210
+ 5 18216
= 18217 8
= 18216 1
+ 17789 18205
+ 17788 18220
+ 17805 18209
+ 17804 18222
= 18223 17823
+ 17805 17830
+ 17805 1
+ 949 18226
= 18225 18227
+ 17843 1
+ 5 18229
= 17846 18230
all 18231
spec 34 17789 2225
spec 18232 3318 18233
spec 18228 17790 18234
refl 18221
law 18236
subst 18224 18220 18155 18235 18237
+ 17805 17823
+ 17804 18226
= 18239 18240
spec 18232 17788 18233
spec 18241 18205 18242
subst 18219 18221 18156 18238 18243
refl 18215
law 18245
subst 18218 18214 18156 18244 18246
+ 17805 8
+ 5 18226
= 18248 18249
spec 18232 1 18233
spec 18250 18206 18251
subst 18213 18215 18157 18247 18252
+ 17790 17916
+ 17789 18254
+ 18150 17919
+ 17805 18256
= 18257 18226
= 18256 1
+ 3318 127
+ 17788 18260
+ 1 18261
+ 283 18262
+ 949 142
+ 17804 18264
+ 5 18265
+ 7402 18266
= 18267 1
+ 283 18261
+ 1 18269
+ 7402 18265
+ 5 18271
= 18272 8
= 18271 1
+ 283 18260
+ 17788 18275
+ 7402 18264
+ 17804 18277
= 18278 17823
+ 7402 17830
+ 949 17839
= 18280 18281
+ 7236 8
+ 7236 1
+ 5 18284
= 18283 18285
all 18286
spec 34 283 2225
spec 18287 3318 18288
spec 18282 127 18289
refl 18276
law 18291
subst 18279 18275 18205 18290 18292
+ 7402 17823
+ 17804 17839
= 18294 18295
spec 18287 17788 18288
spec 18296 18260 18297
subst 18274 18276 18206 18293 18298
refl 18270
law 18300
subst 18273 18269 18206 18299 18301
+ 7402 8
+ 5 17839
= 18303 18304
spec 18287 1 18288
spec 18305 18261 18306
subst 18268 18270 18207 18302 18307
+ 127 17916
+ 283 18309
+ 142 17919
+ 7402 18311
= 18312 17839
= 18311 1
+ 127 17915
+ 1 18315
+ 142 17918
+ 5 18317
= 18318 8
= 18317 1
+ 127 3318
+ 17788 18321
+ 142 949
+ 17804 18323
= 18324 17823
spec 3406 3318 3407
refl 18322
law 18327
subst 18325 18321 18260 18326 18328
+ 142 17823
+ 17804 143
= 18330 18331
+ 282 8
+ 5 2878
= 18333 18334
all 18335
spec 34 127 2225
spec 18336 17788 18337
spec 18332 3318 18338
subst 18320 18322 18261 18329 18339
refl 18316
law 18341
subst 18319 18315 18261 18340 18342
spec 18336 1 18337
spec 5584 17915 18344
subst 18314 18316 18262 18343 18345
refl 18310
law 18347
subst 18313 18309 18262 18346 18348
+ 18150 1
+ 7402 143
= 18350 18351
+ 7236 5
+ 18353 1
= 18354 18283
all 18355
spec 23 283 2225
spec 18356 127 18357
spec 18352 17916 18358
subst 18259 18310 18263 18349 18359
subst 18259 18263 18207 18308 18360
refl 18255
law 18362
subst 18258 18254 18207 18361 18363
+ 18151 1
+ 17805 18350
= 18365 18366
spec 17848 17790 17849
spec 18367 17916 18368
subst 18204 18255 18208 18364 18369
subst 18204 18208 18157 18253 18370
refl 18200
law 18372
subst 18203 18199 18157 18371 18373
+ 18152 1
+ 17 18365
= 18375 18376
spec 17860 17791 17861
spec 18377 17916 18378
subst 18154 18200 18158 18374 18379
subst 18154 18158 17795 18198 18380
+ 17792 16648
+ 18152 17780
= 18383 18375
= 17780 1
* 17909 1
* 17912 5
= 18387 1
* 17908 1
+ 55 18389
* 17911 5
+ 248 18391
= 18392 1
+ 1 18389
+ 5 18391
= 18395 8
= 18391 1
+ 8610 1363
* 8434 5
+ 18399 3661
= 18400 1
+ 17788 1363
+ 17804 3661
= 18403 17823
= 7000 5347
spec 66 282 2225
spec 18405 1 18406
refl 18402
law 18408
subst 18404 1363 3318 18407 18409
= 18400 11611
= 18399 1
* 142 3318
* 282 949
= 18414 1
* 3295 282
* 283 1
* 5 1363
= 18417 18418
spec 85 142 5477
spec 18419 282 18420
* 1396 282
* 1361 599
= 18423 5347
spec 8579 1 8580
refl 18422
law 18426
subst 18424 1396 3295 18425 18427
= 1 18423
spec 13941 1 13942
spec 5491 282 18430
subst 18429 18422 18413 18431 18427
subst 18415 18422 18416 18428 18432
subst 18415 18416 17788 18421 18433
* 282 3661
= 18435 1363
refl 8611
law 18437
subst 18436 1363 3318 18407 18438
* 8434 1
* 282 7000
= 18440 18441
spec 13941 282 13942
spec 18442 1 18443
subst 18412 8611 18413 18439 18444
subst 18412 18413 17788 18434 18445
refl 18398
law 18447
subst 18411 8610 17788 18446 18448
subst 18401 18402 17915 18410 18449
* 17911 1
+ 18440 7000
= 18451 18452
* 18059 1
* 17842 1
+ 18455 59
= 18454 18456
all 18457
spec 80 8372 2225
spec 18458 282 18459
spec 18453 1 18460
subst 18397 18398 17915 18450 18461
refl 18394
law 18463
subst 18396 18389 17915 18462 18464
+ 1 18391
= 18392 18466
refl 18390
law 18468
subst 18467 55 1 4184 18469
subst 18393 18394 17916 18465 18470
* 17912 1
+ 55 18451
= 18472 18473
spec 12293 17908 12294
spec 18474 1 18475
subst 18388 18390 17916 18471 18476
= 17780 64
subst 18478 16090 17909 18134 17783
subst 18385 18386 17916 18477 18479
refl 18382
law 18481
subst 18384 16648 17916 18480 18482
+ 1 17780
= 17786 18484
= 17777 1
= 17777 3391
= 17776 1
= 17776 70
refl 17771
law 18490
subst 18489 16090 17909 18134 18491
subst 18488 17942 17799 17985 18492
refl 17772
law 18494
subst 18487 17771 17799 18493 18495
subst 18486 17826 17792 17864 18496
+ 17772 16648
refl 18498
law 18499
subst 18485 17772 17792 18497 18500
subst 17787 18382 18149 18483 18501
subst 17787 18149 17795 18381 18502
subst 17787 17795 17765 18148 18503
subst 17779 16648 17 17785 18504
subst 17770 17772 599 17775 18505
mp 17766 17767 18506
intro 18507
mp 17763 2225 18508
intro 18509
gen 18510
mp 17757 2225 18511
intro 18512
dne 18513
mp 17754 2225 18514
intro 18515
gen 18516
mp 552 17749 18517
intro 18518
dne 18519
mp 566 17743 18520
intro 18521
intro 18522
intro 18523
gen 18524
gen 18525
gen 18526
gen 18527
gen 18528
mp 576 17736 18529
intro 18530
* 753 1491
+ 127 18532
= 18533 1
* 1 1866
* 17 12678
* 1 18536
+ 17 1631
+ 5 18538
+ 18537 18539
+ 8663 18540
+ 18535 18541
+ 64 18542
* 5 1491
+ 18544 127
* 18545 648
+ 18546 17
= 1 18547
= 18547 1
+ 18537 18538
+ 8663 18550
+ 18535 18551
+ 64 18552
+ 18553 5
* 5 1626
* 127 12722
* 5 18556
+ 127 4185
+ 18557 18558
+ 8583 18559
+ 18555 18560
+ 8112 18561
+ 18562 17
= 18563 1
+ 18552 5
+ 64 18565
+ 18561 17
+ 8112 18567
+ 8112 1
= 18568 18569
= 18567 1
+ 18551 5
+ 18535 18572
+ 18560 17
+ 18555 18574
+ 18555 1
= 18575 18576
= 18574 1
+ 18550 5
+ 8663 18579
+ 18559 17
+ 8583 18581
+ 8583 1
= 18582 18583
= 18581 1
+ 18538 5
+ 18537 18586
+ 18558 17
+ 18557 18588
+ 18557 1
= 18589 18590
= 18588 1
+ 5 1631
+ 17 18593
+ 127 25
+ 17 128
= 18595 18596
spec 5585 5 5586
spec 18597 1631 18598
+ 1631 5
+ 17 18600
+ 4185 17
+ 127 18602
= 18603 128
+ 4185 1
+ 1 4185
= 18605 18606
spec 15 1631 2225
spec 18607 5 18608
refl 18601
law 18610
subst 18604 18600 18593 18609 18611
+ 18558 1
+ 127 18605
= 18613 18614
spec 5604 1631 5605
spec 18615 5 18616
subst 18592 18601 18594 18612 18617
subst 18592 18594 18539 18599 18618
refl 18587
law 18620
subst 18591 18586 18539 18619 18621
+ 18559 1
+ 18557 18613
= 18623 18624
* 142 12817
* 17 18626
+ 18627 5
+ 18628 1
+ 18627 8
= 18629 18630
all 18631
spec 23 18537 2225
spec 18632 18538 18633
spec 18625 5 18634
subst 18585 18587 18540 18622 18635
refl 18580
law 18637
subst 18584 18579 18540 18636 18638
+ 18560 1
+ 8583 18623
= 18640 18641
* 17 8372
+ 18643 5
+ 18644 1
+ 18643 8
= 18645 18646
all 18647
spec 23 8663 2225
spec 18648 18550 18649
spec 18642 5 18650
subst 18578 18580 18541 18639 18651
refl 18573
law 18653
subst 18577 18572 18541 18652 18654
+ 18561 1
+ 18555 18640
= 18656 18657
* 17 884
+ 18659 5
+ 18660 1
+ 18659 8
= 18661 18662
all 18663
spec 23 18535 2225
spec 18664 18551 18665
spec 18658 5 18666
subst 18571 18573 18542 18655 18667
refl 18566
law 18669
subst 18570 18565 18542 18668 18670
+ 18562 1
+ 8112 18656
= 18672 18673
+ 18600 1
+ 1631 8
= 18675 18676
all 18677
spec 23 64 2225
spec 18678 18552 18679
spec 18674 5 18680
subst 18564 18566 18543 18671 18681
= 18547 42
= 18546 1
+ 8663 17
+ 64 18685
* 18686 3402
+ 8583 127
+ 8112 18688
* 18689 5577
= 18690 1
+ 64 18535
+ 18692 18551
+ 8112 18555
+ 18694 1
+ 8112 18576
= 18695 18696
spec 18678 18535 18679
spec 18697 18551 18698
* 64 3402
* 18685 3402
+ 18700 18701
* 8112 5577
* 18688 5577
+ 18703 18704
= 18705 1
+ 18692 18701
+ 18694 18704
= 18708 18695
= 18704 1
+ 8663 18537
+ 18711 18538
+ 8583 18557
+ 18713 1
+ 8583 18590
= 18714 18715
spec 18648 18537 18649
spec 18716 18538 18717
* 8663 3402
* 17 3402
+ 18719 18720
* 8583 5577
* 127 5577
+ 18722 18723
= 18724 1
+ 18711 18720
+ 18713 18723
= 18727 18714
= 18723 1
+ 2915 1631
+ 2893 4185
= 18731 18606
refl 18730
law 18733
subst 18732 2915 17 2923 18734
* 127 319
+ 2893 341
= 18736 18737
* 142 8
+ 1394 1396
= 18739 18740
all 18741
spec 74 17 2225
spec 18742 51 18743
spec 18738 127 18744
subst 18729 18730 18538 18735 18745
refl 18726
law 18747
subst 18728 18720 18538 18746 18748
+ 1 18723
= 18724 18750
= 18722 1
* 8663 51
* 8663 127
+ 18753 18754
* 8583 51
* 8583 142
+ 18756 18757
= 18758 1
+ 8663 18754
+ 8583 18757
= 18761 18583
= 18757 1
* 1631 127
* 1 18764
* 4185 142
* 5 18766
= 18767 59
spec 8722 127 8723
refl 18765
law 18770
subst 18768 18764 18536 18769 18771
* 8583 1
* 5 8720
= 18773 18774
spec 85 1631 5477
spec 18775 127 18776
subst 18763 18765 18537 18772 18777
refl 18760
law 18779
subst 18762 18754 18537 18778 18780
+ 1 18757
= 18758 18782
spec 53 8663 2225
refl 18755
law 18785
subst 18783 18753 8663 18784 18786
subst 18759 18760 18711 18781 18787
* 8583 319
+ 18756 18773
= 18789 18790
* 18643 8
* 18643 5
* 18643 1
+ 18793 18794
= 18792 18795
all 18796
spec 74 8663 2225
spec 18797 51 18798
spec 18791 127 18799
subst 18752 18755 18711 18788 18800
refl 18721
law 18802
subst 18751 18719 18711 18801 18803
subst 18725 18726 18712 18749 18804
* 18688 1
+ 18773 341
= 18806 18807
* 18644 1
+ 18794 59
= 18809 18810
all 18811
spec 80 8663 2225
spec 18812 17 18813
spec 18808 3402 18814
subst 18710 18721 18712 18805 18815
subst 18710 18712 18551 18718 18816
refl 18707
law 18818
subst 18709 18701 18551 18817 18819
+ 1 18704
= 18705 18821
= 18703 1
* 64 51
* 64 127
+ 18824 18825
* 8112 51
* 8112 142
+ 18827 18828
= 18829 1
+ 64 18825
+ 8112 18828
= 18832 18569
* 8112 1
* 5 70
= 18834 18835
spec 85 5 5477
spec 18836 127 18837
refl 18831
law 18839
subst 18833 18825 18535 18838 18840
+ 1 18828
= 18829 18842
spec 53 64 2225
refl 18826
law 18845
subst 18843 18824 64 18844 18846
subst 18830 18831 18692 18841 18847
* 8112 319
+ 18827 18834
= 18849 18850
* 1631 8
* 1631 5
+ 18853 8692
= 18852 18854
all 18855
spec 74 64 2225
spec 18856 51 18857
spec 18851 127 18858
subst 18823 18826 18692 18848 18859
refl 18702
law 18861
subst 18822 18700 18692 18860 18862
subst 18706 18707 18693 18820 18863
* 18689 1
+ 18834 18806
= 18865 18866
* 18600 1
+ 8692 59
= 18868 18869
all 18870
spec 80 64 2225
spec 18871 18685 18872
spec 18867 3402 18873
subst 18691 18702 18693 18864 18874
subst 18691 18693 18553 18699 18875
* 18686 386
* 18689 648
= 18878 18865
refl 18877
law 18880
subst 18879 386 3402 13459 18881
* 1 648
= 18546 18883
= 18545 1
+ 64 8663
+ 18886 17
+ 8112 8583
+ 18888 1
+ 8112 18583
= 18889 18890
spec 18678 8663 18679
spec 18891 17 18892
= 18545 3440
= 18544 1
* 1 18593
* 5 25
+ 8112 59
= 18897 18898
spec 73 5 3789
spec 18899 1631 18900
= 18544 59
= 1491 1
= 1491 42
refl 532
law 18905
subst 18904 436 1631 3395 18906
subst 18903 18600 18593 18609 18907
refl 535
law 18909
subst 18902 532 18593 18908 18910
subst 18895 18896 18886 18901 18911
refl 536
law 18913
subst 18894 535 18886 18912 18914
subst 18885 18887 18686 18893 18915
refl 537
law 18917
subst 18884 536 18686 18916 18918
subst 18684 18877 18687 18882 18919
subst 18684 18687 18553 18876 18920
refl 538
law 18922
subst 18683 537 18553 18921 18923
subst 18549 18554 18543 18682 18924
subst 18548 538 18543 18925 18923
+ 18537 18593
+ 8663 18927
+ 18535 18928
+ 64 18929
+ 17 18930
+ 17 4185
+ 18557 18932
+ 8583 18933
+ 18555 18934
+ 8112 18935
+ 127 18936
= 18937 1
+ 17 18929
+ 64 18939
+ 127 18935
+ 8112 18941
= 18942 18569
= 18941 1
+ 17 18928
+ 18535 18945
+ 127 18934
+ 18555 18947
= 18948 18576
= 18947 1
+ 17 18927
+ 8663 18951
+ 127 18933
+ 8583 18953
= 18954 18583
= 18953 1
+ 18537 18594
+ 127 18932
+ 18557 18958
= 18959 18590
refl 18957
law 18961
subst 18960 18594 18539 18599 18962
+ 127 18590
+ 18557 128
= 18964 18965
spec 5585 18537 5586
spec 18966 18593 18967
subst 18956 18957 18540 18963 18968
refl 18952
law 18970
subst 18955 18951 18540 18969 18971
+ 127 18583
+ 8583 128
= 18973 18974
spec 5585 8663 5586
spec 18975 18927 18976
subst 18950 18952 18541 18972 18977
refl 18946
law 18979
subst 18949 18945 18541 18978 18980
+ 127 18576
+ 18555 128
= 18982 18983
spec 5585 18535 5586
spec 18984 18928 18985
subst 18944 18946 18542 18981 18986
refl 18940
law 18988
subst 18943 18939 18542 18987 18989
+ 127 18569
+ 8112 128
= 18991 18992
spec 5585 64 5586
spec 18993 18929 18994
subst 18938 18940 18543 18990 18995
= 18533 128
= 18532 1
+ 1 1788
+ 51 18999
* 19000 18593
+ 5 3471
+ 51 19002
* 19003 18932
= 19004 1
+ 18535 18711
+ 64 19006
+ 18593 19007
+ 18555 18713
+ 8112 19009
+ 18932 19010
= 19011 1
+ 18537 1631
+ 8663 19013
+ 18535 19014
+ 64 19015
+ 5 19016
+ 18557 4185
+ 8583 19018
+ 18555 19019
+ 8112 19020
+ 17 19021
= 19022 1
+ 5 19015
+ 64 19024
+ 17 19020
+ 8112 19026
= 19027 18569
= 19026 1
+ 5 19014
+ 18535 19030
+ 17 19019
+ 18555 19032
= 19033 18576
= 19032 1
+ 5 19013
+ 8663 19036
+ 17 19018
+ 8583 19038
= 19039 18583
+ 17 18590
+ 18557 25
= 19041 19042
spec 18180 18537 18181
spec 19043 1631 19044
refl 19037
law 19046
subst 19040 19036 18927 19045 19047
+ 17 18583
+ 8583 25
= 19049 19050
spec 18180 8663 18181
spec 19051 19013 19052
subst 19035 19037 18928 19048 19053
refl 19031
law 19055
subst 19034 19030 18928 19054 19056
+ 17 18576
+ 18555 25
= 19058 19059
spec 18180 18535 18181
spec 19060 19014 19061
subst 19029 19031 18929 19057 19062
refl 19025
law 19064
subst 19028 19024 18929 19063 19065
+ 17 18569
+ 8112 25
= 19067 19068
spec 18180 64 18181
spec 19069 19015 19070
subst 19023 19025 18930 19066 19071
+ 1631 19007
+ 5 19073
+ 4185 19010
+ 17 19075
= 19076 25
= 19075 1
+ 1631 19006
+ 64 19079
+ 4185 19009
+ 8112 19081
= 19082 18569
= 19081 1
+ 1631 18711
+ 18535 19085
+ 4185 18713
+ 18555 19087
= 19088 18576
= 19087 1
+ 1631 18537
+ 8663 19091
+ 4185 18557
+ 8583 19093
= 19094 18583
spec 18607 18537 18608
refl 19092
law 19097
subst 19095 19091 19013 19096 19098
+ 4185 18583
+ 8583 18605
= 19100 19101
+ 8372 8
+ 8372 1
+ 5 19104
= 19103 19105
all 19106
spec 34 1631 2225
spec 19107 8663 19108
spec 19102 18537 19109
subst 19090 19092 19014 19099 19110
refl 19086
law 19112
subst 19089 19085 19014 19111 19113
+ 4185 18576
+ 18555 18605
= 19115 19116
spec 19107 18535 19108
spec 19117 18711 19118
subst 19084 19086 19015 19114 19119
refl 19080
law 19121
subst 19083 19079 19015 19120 19122
+ 4185 18569
+ 8112 18605
= 19124 19125
spec 19107 64 19108
spec 19126 19006 19127
subst 19078 19080 19016 19123 19128
refl 19074
law 19130
subst 19077 19073 19016 19129 19131
+ 18932 1
+ 17 18605
= 19133 19134
spec 17860 1631 17861
spec 19135 19007 19136
subst 19012 19074 19017 19132 19137
subst 19012 19017 18930 19072 19138
* 51 18593
* 18999 18593
+ 19140 19141
* 51 18932
* 19002 18932
+ 19143 19144
= 19145 1
+ 18593 19141
+ 18932 19144
= 19148 19133
= 19144 1
+ 18535 18537
+ 18886 19151
+ 18555 18557
+ 18888 19153
= 19154 1
+ 8663 19151
+ 64 19156
+ 8583 19153
+ 8112 19158
= 19159 18569
+ 8583 18576
+ 18555 18583
= 19161 19162
+ 18643 1
+ 5 19164
= 18646 19165
all 19166
spec 34 8663 2225
spec 19167 18535 19168
spec 19163 18537 19169
refl 19157
law 19171
subst 19160 19156 19006 19170 19172
spec 18891 19151 18892
subst 19155 19157 19007 19173 19174
* 1788 18593
+ 18896 19176
* 5 18932
* 3471 18932
+ 19178 19179
= 19180 1
+ 18886 19176
+ 18888 19179
= 19183 18889
= 19179 1
* 1788 5
* 1788 1631
+ 19186 19187
* 3471 17
* 3471 4185
+ 19189 19190
= 19191 1
+ 18535 19187
+ 18555 19190
= 19194 18576
= 19190 1
* 127 1631
* 1 19197
* 142 4185
* 5 19199
= 19200 59
= 19199 1
* 436 127
* 1490 142
= 19204 3295
refl 19203
law 19206
subst 19205 436 1631 3395 19207
= 1 19204
* 142 341
= 8650 19210
spec 5492 17 5493
spec 19211 127 19212
subst 19209 19203 19197 19213 19207
subst 19202 19203 18764 19208 19214
subst 19202 18764 18536 18769 19215
refl 19198
law 19217
subst 19201 19197 18536 19216 19218
spec 5476 1631 5478
subst 19196 19198 18537 19219 19220
refl 19193
law 19222
subst 19195 19187 18537 19221 19223
+ 1 19190
= 19191 19225
= 19189 1
* 1 163
* 5 161
= 19229 59
refl 19228
law 19231
subst 19230 163 1866 6531 19232
spec 5476 5 5478
subst 19227 19228 18535 19233 19234
refl 19188
law 19236
subst 19226 19186 18535 19235 19237
subst 19192 19193 19151 19224 19238
* 3471 25
+ 19189 5474
= 19240 19241
* 1621 8
* 1621 5
* 1621 1
+ 19244 19245
= 19243 19246
all 19247
spec 74 1788 2225
spec 19248 5 19249
spec 19242 1631 19250
subst 19185 19188 19151 19239 19251
refl 19182
law 19253
subst 19184 19176 19151 19252 19254
+ 1 19179
= 19180 19256
refl 19177
law 19258
subst 19257 18896 18886 18901 19259
subst 19181 19182 19152 19255 19260
* 19002 1
+ 59 5474
= 19262 19263
spec 79 1788 18023
spec 19264 18593 19265
subst 19150 19177 19152 19261 19266
subst 19150 19152 19007 19175 19267
refl 19147
law 19269
subst 19149 19141 19007 19268 19270
+ 1 19144
= 19145 19272
= 19143 1
* 51 1631
+ 248 19275
* 51 4185
+ 3079 19277
= 19278 1
+ 5 19275
+ 17 19277
= 19281 25
spec 56 1631 2225
refl 19280
law 19284
subst 19282 19275 1631 19283 19285
+ 1 19277
= 19278 19287
refl 19276
law 19289
subst 19288 248 5 3108 19290
subst 19279 19280 18593 19286 19291
* 51 25
+ 3079 55
= 19293 19294
spec 12273 5 12274
spec 19295 1631 19296
subst 19274 19276 18593 19292 19297
refl 19142
law 19299
subst 19273 19140 18593 19298 19300
subst 19146 19147 19008 19271 19301
* 19003 1
+ 55 19262
= 19303 19304
spec 12293 18999 12294
spec 19305 18593 19306
subst 19005 19142 19008 19302 19307
subst 19005 19008 18930 19139 19308
* 19000 532
* 19003 1491
= 19311 19303
refl 19310
law 19313
subst 19312 532 18593 18908 19314
* 1 1491
= 18532 19316
= 753 1
+ 18999 51
+ 19002 51
= 19320 1
+ 51 1788
+ 1 19322
+ 5 319
= 19324 12241
spec 34 1 2225
spec 33 51 19326
spec 19325 1788 19327
+ 1788 51
+ 1 19329
+ 3471 51
+ 5 19331
= 19332 8
+ 1 3471
= 3472 19334
spec 15 1788 2225
spec 19335 51 19336
refl 19330
law 19338
subst 19333 19329 19322 19337 19339
+ 19002 1
+ 5 3472
= 19341 19342
spec 22 1788 17902
spec 19343 51 19344
subst 19321 19330 19323 19340 19345
subst 19321 19323 19000 19328 19346
s 18999
= 1 19320
+ 18999 0
s 19350
+ 19002 0
s 19352
= 19353 208
add0 18999
law 19355
refl 19351
law 19357
subst 19354 19350 18999 19356 19358
addS 18999 0
law 19360
subst 19321 19351 19348 19359 19361
refl 19319
law 19363
subst 19349 19319 19348 19362 19364
= 753 208
= 655 1
* 3402 1
* 5577 5
= 19369 1
+ 55 341
+ 248 1394
= 19372 1
+ 1 341
+ 5 1394
= 19375 8
refl 19374
law 19377
subst 19376 341 1788 5481 19378
+ 1 1394
= 19372 19380
refl 19371
law 19382
subst 19381 55 1 4184 19383
subst 19373 19374 18999 19379 19384
spec 13438 1 13439
subst 19370 19371 18999 19385 19386
= 655 64
refl 391
law 19389
subst 19388 386 3402 13459 19390
subst 19367 19368 18999 19387 19391
refl 531
law 19393
subst 19366 391 18999 19392 19394
subst 19318 19348 19319 19365 19395
subst 19318 19319 19000 19347 19396
refl 533
law 19398
subst 19317 531 19000 19397 19399
subst 18998 19310 19001 19315 19400
subst 18998 19001 18930 19309 19401
refl 534
law 19403
subst 18997 533 18930 19402 19404
subst 18534 18931 18543 18996 19405
subst 18534 18543 538 18926 19406
gen 19407
gen 19408
gen 19409
gen 19410
mp 543 18531 19411
intro 19412
imp 510 17365
all 19414
imp 19415 89
all 19416
imp 19417 89
imp 219 19418
all 19419
spec 19419 1 2225
mp 107 19421 3860
intro 19422
imp 390 17365
all 19424
imp 19425 89
all 19426
imp 19427 89
imp 466 19428
imp 19419 19429
all 19430
imp 12003 521
all 19432
imp 19433 89
all 19434
imp 19435 89
imp 112 19436
ind 19419
s 9753
* 19439 1
* 268 0
s 19441
= 19440 19442
imp 19443 89
all 19444
imp 19445 89
imp 12003 19446
all 19447
spec 19434 0 2225
mp 19448 19449 12018
intro 19450
intro 19451
mp 19437 19438 19452
spec 16607 5 16608
mp 117 19454 16610
mp 466 19455 2225
mp 219 2225 19456
* 16117 17
s 19458
= 17375 19459
imp 19460 89
all 19461
imp 19462 89
imp 8856 19463
all 19464
imp 19465 89
all 19466
imp 19467 89
* 471 5
= 19469 17535
imp 19470 89
all 19471
imp 19472 89
imp 19473 89
all 19474
* 601 5
= 19476 17546
imp 19477 89
all 19478
imp 19479 89
imp 19480 89
all 19481
imp 19482 89
imp 1458 19483
imp 2962 19484
imp 16115 19485
imp 3149 19486
imp 2466 2596
imp 332 19488
all 19489
* 772 5
s 17571
= 19491 19492
imp 19493 89
all 19494
imp 19495 89
imp 19496 89
all 19497
imp 19498 89
imp 466 19499
imp 4457 19500
imp 19490 19501
imp 8934 19502
all 19503
imp 451 7028
imp 332 19505
all 19506
* 805 5
* 15415 1
s 19509
= 19508 19510
imp 19511 89
all 19512
imp 19513 89
imp 19514 89
all 19515
imp 19516 89
imp 466 19517
imp 462 19518
imp 19507 19519
imp 8972 19520
all 19521
all 19522
spec 487 127 2225
spec 19523 17 19524
spec 19504 17 19525
spec 19487 5 19526
mp 447 19527 2225
mp 458 19528 2225
mp 2958 19529 3001
mp 827 19530 2225
* 17676 17
s 19532
= 17704 19533
imp 19534 89
all 19535
imp 19536 89
imp 11866 19537
all 19538
imp 19539 89
all 19540
imp 19541 89
= 7 876
imp 19543 89
all 19544
imp 19545 89
* 16362 1
* 16393 17
s 19548
= 19547 19549
imp 19550 89
all 19551
imp 19552 89
imp 19546 19553
all 19554
imp 19555 89
all 19556
imp 19557 89
* 142 19533
+ 19559 17
* 17676 19560
s 19561
= 17704 19562
imp 19563 89
all 19564
imp 19565 89
imp 11866 19566
all 19567
* 17 17535
+ 19569 1
spec 19556 19570 2225
* 805 1
= 19572 5
imp 19573 89
all 19574
imp 19575 89
s 17780
* 17424 19577
* 127 19577
+ 19579 5
* 16117 19580
s 19581
= 1 19562
* 17676 1
s 19584
* 142 19585
+ 19586 1
* 17676 19587
s 19588
* 17678 19585
= 19589 19590
* 16393 1
s 19592
* 5 19593
+ 19594 1
* 16393 19595
s 19596
* 16393 5
s 19598
* 19599 19593
= 19597 19600
all 19601
spec 498 16117 2225
spec 19602 127 19603
spec 19591 5 19604
refl 19582
law 19606
subst 19583 19582 19578 19605 19607
imp 2307 89
* 17678 19533
= 17704 19610
imp 19611 89
all 19612
imp 19613 89
* 16393 282
s 19615
= 19572 19616
imp 19617 89
all 19618
imp 19619 89
* 19616 5
= 19572 19621
imp 19622 89
all 19623
imp 19624 89
imp 19620 19625
= 17628 17
imp 19627 89
all 19628
imp 19629 89
= 17628 69
imp 19631 89
all 19632
imp 19633 89
imp 19630 19634
all 19635
* 208 599
s 19637
spec 352 19638 2225
spec 19636 17424 19639
spec 19626 19577 19640
= 19547 19616
imp 19642 89
all 19643
imp 19644 89
imp 9304 19645
spec 19646 1 2225
spec 224 142 13997
spec 354 142 8857
mp 11866 19649 2225
mp 2230 19648 19650
mp 19609 19651 2225
mp 1499 19647 19652
mp 17708 19641 19653
mp 19614 2225 19654
intro 19655
* 16393 127
s 19657
* 19616 19658
= 19547 19659
imp 19660 89
all 19661
imp 19662 89
subst 1000 1 142 2225 3288
* 876 777
s 19665
* 19666 1
= 19667 5
imp 19668 89
all 19669
imp 19670 89
* 19577 17424
= 1 19610
* 17678 1
* 1 17678
= 19674 19675
spec 66 17424 2225
spec 19676 19577 19677
refl 19578
law 19679
subst 19673 19578 19672 19678 19680
* 15385 1
= 19682 19533
imp 19683 89
all 19684
imp 19685 89
= 19667 19658
imp 19687 89
all 19688
imp 19689 89
* 19658 5
= 19667 19691
imp 19692 89
all 19693
imp 19694 89
imp 19690 19695
* 1830 810
s 19697
* 19698 1
= 19699 17
imp 19700 89
all 19701
imp 19702 89
= 19699 69
imp 19704 89
all 19705
imp 19706 89
imp 19703 19707
all 19708
spec 352 15356 2225
spec 19709 19577 19710
spec 19696 17424 19711
* 15356 17
= 19713 19577
spec 19684 17 2225
mp 19714 19715 2225
intro 19716
mp 19686 19712 19717
subst 19671 19672 19578 19681 19718
subst 19663 142 1 19664 19719
mp 19614 2225 19720
intro 19721
mp 19609 19656 19722
intro 19723
dne 19724
subst 19576 19578 19582 19608 19725
intro 19726
gen 19727
mp 19568 19571 19728
intro 19729
mp 19558 2225 19730
intro 19731
gen 19732
mp 19472 2225 19733
intro 19734
dne 19735
mp 19542 2225 19736
intro 19737
gen 19738
mp 19475 19531 19739
intro 19740
dne 19741
mp 19468 2225 19742
intro 19743
gen 19744
mp 19417 19457 19745
intro 19746
dne 19747
intro 19748
intro 19749
gen 19750
mp 19431 19453 19751
mp 19420 19423 19752
intro 19753
intro 19754
gen 19755
gen 19756
mp 530 19413 19757
intro 19758
* 17 13238
+ 19760 5
* 127 19761
s 19762
= 19763 1
* 5 1163
* 1 19765
+ 6500 8112
+ 19766 19767
+ 51 19768
s 436
* 19770 13238
= 1 19771
= 19771 1
+ 51 8112
+ 51 6500
* 19774 19775
+ 51 1631
* 19777 13272
= 19778 1
+ 19766 8112
+ 19775 19780
* 5 18536
+ 19782 1631
+ 13272 19783
= 19784 1
+ 6500 19780
+ 51 19786
+ 1866 19783
+ 51 19788
= 19789 319
+ 19782 1
+ 1866 19791
+ 1866 1
+ 19782 19793
= 19792 19794
+ 1626 8
+ 5 13276
= 19796 19797
all 19798
spec 34 6500 2225
spec 19799 19766 19800
spec 19795 8112 19801
refl 19787
law 19803
subst 19790 19786 19768 19802 19804
+ 13272 1
+ 51 19793
= 19806 19807
spec 12243 6500 12244
spec 19808 19780 19809
subst 19785 19787 19769 19805 19810
* 51 19775
* 8112 19775
+ 19812 19813
* 51 13272
* 1631 13272
+ 19815 19816
= 19817 1
+ 19775 19813
+ 13272 19816
= 19820 19806
= 19816 1
+ 8112 19766
+ 1631 1
+ 1 1631
= 19824 19825
spec 15 8112 2225
spec 19826 19766 19827
* 8112 6500
+ 18827 19829
* 1631 51
* 1631 1866
+ 19831 19832
= 19833 1
+ 8112 19829
+ 1631 19832
= 19836 19824
= 19832 1
* 1 1163
* 5 19839
* 5 12678
* 17 19841
= 19842 1
* 64 1163
spec 18836 1163 18837
* 59 1163
* 69 12678
* 1 12678
= 19847 19848
refl 19846
law 19850
subst 19849 59 64 8030 19851
= 1 19847
spec 6524 1 6525
spec 84 1163 19854
subst 19853 19846 19840 19855 19851
subst 19843 19846 19844 19852 19856
subst 19843 19844 19766 19845 19857
* 17 6500
* 5 19859
* 127 1866
* 17 19861
= 19862 70
= 19861 1
* 6500 17
spec 8699 17 8700
* 70 17
* 163 127
= 19868 1788
refl 19867
law 19870
subst 19869 70 6500 8229 19871
= 1 19868
spec 6523 17 8710
subst 19873 19867 19859 19874 19871
subst 19864 19867 19865 19872 19875
subst 19864 19865 19839 19866 19876
refl 19860
law 19878
subst 19863 19859 19839 19877 19879
spec 10649 6500 10650
subst 19838 19860 19840 19880 19881
subst 19838 19840 19766 19858 19882
refl 19835
law 19884
subst 19837 19829 19766 19883 19885
+ 1 19832
= 19833 19887
spec 53 8112 2225
refl 19830
law 19890
subst 19888 18827 8112 19889 19891
subst 19834 19835 19823 19886 19892
* 1631 319
+ 19831 8692
= 19894 19895
* 4185 8
+ 8585 8720
= 19897 19898
all 19899
spec 74 8112 2225
spec 19900 51 19901
spec 19896 6500 19902
subst 19822 19830 19823 19893 19903
subst 19822 19823 19780 19828 19904
refl 19819
law 19906
subst 19821 19813 19780 19905 19907
+ 1 19816
= 19817 19909
= 19815 1
* 51 6500
+ 1054 19912
* 51 1866
+ 1054 19914
= 19915 1
+ 51 19912
+ 51 19914
= 19918 319
spec 56 6500 2225
refl 19917
law 19921
subst 19919 19912 6500 19920 19922
+ 1 19914
= 19915 19924
refl 19913
law 19926
subst 19925 1054 51 12257 19927
subst 19916 19917 19775 19923 19928
spec 12269 6500 12275
subst 19911 19913 19775 19929 19930
refl 19814
law 19932
subst 19910 19812 19775 19931 19933
subst 19818 19819 19781 19908 19934
* 19777 1
+ 55 8692
= 19936 19937
spec 12293 8112 12294
spec 19938 19775 19939
subst 19779 19814 19781 19935 19940
subst 19779 19781 19769 19811 19941
* 19774 489
* 19777 13238
= 19944 19936
= 13238 1
+ 6500 51
+ 1 1866
= 19793 19948
spec 15 6500 2225
spec 19949 51 19950
s 6500
= 1 13275
= 13275 1
+ 6500 0
s 19955
= 13292 208
add0 6500
law 19958
refl 19956
law 19960
subst 19957 19955 6500 19959 19961
addS 6500 0
law 19963
subst 19954 19956 19952 19962 19964
refl 19947
law 19966
subst 19953 19947 19952 19965 19967
= 13238 208
refl 489
law 19970
subst 19969 70 6500 8229 19971
subst 19946 19952 19947 19968 19972
subst 19946 19947 19775 19951 19973
refl 19943
law 19975
subst 19945 489 19775 19974 19976
* 1 13238
= 19771 19978
= 19770 1
+ 8112 51
spec 19826 51 19827
s 8112
+ 1631 51
= 1 19984
= 19984 1
+ 8112 0
s 19987
+ 1631 0
s 19989
= 19990 208
add0 8112
law 19992
refl 19988
law 19994
subst 19991 19987 8112 19993 19995
addS 8112 0
law 19997
subst 19986 19988 19983 19996 19998
refl 19981
law 20000
subst 19985 19981 19983 19999 20001
= 19770 208
refl 494
law 20004
subst 20003 69 8112 8115 20005
subst 19980 19983 19981 20002 20006
subst 19980 19981 19774 19982 20007
refl 495
law 20009
subst 19979 494 19774 20008 20010
subst 19773 19943 19776 19977 20011
subst 19773 19776 19769 19942 20012
subst 19772 495 19769 20013 20010
+ 19768 51
+ 1866 1631
+ 19782 20016
+ 20017 51
= 20018 1
+ 51 19767
+ 19766 20020
+ 19782 319
+ 51 19791
= 20022 20023
* 17 18556
+ 20025 8
+ 20025 1
+ 5 20027
= 20026 20028
all 20029
spec 34 19766 2225
spec 20030 51 20031
spec 20024 19767 20032
+ 19767 51
+ 19766 20034
+ 20016 51
+ 19782 20036
= 20037 19791
= 20036 1
+ 6500 19774
+ 1866 319
= 20041 19807
spec 19799 51 19800
spec 20042 8112 20043
+ 6500 19981
+ 1866 19984
= 20046 19793
refl 20045
law 20048
subst 20047 19981 19774 19982 20049
+ 20016 1
+ 1866 19824
= 20051 20052
+ 1626 5
+ 20054 1
= 20055 19796
all 20056
spec 23 6500 2225
spec 20057 8112 20058
spec 20053 51 20059
subst 20039 20045 20040 20050 20060
subst 20039 20040 20020 20044 20061
refl 20035
law 20063
subst 20038 20034 20020 20062 20064
+ 20017 1
+ 19782 20051
= 20066 20067
+ 20025 5
+ 20069 1
= 20070 20026
all 20071
spec 23 19766 2225
spec 20072 19767 20073
spec 20068 51 20074
subst 20019 20035 20021 20065 20075
subst 20019 20021 19769 20033 20076
s 19768
= 1 20018
+ 19768 0
s 20080
+ 20017 0
s 20082
= 20083 208
add0 19768
law 20085
refl 20081
law 20087
subst 20084 20080 19768 20086 20088
addS 19768 0
law 20090
subst 20019 20081 20078 20089 20091
refl 20015
law 20093
subst 20079 20015 20078 20092 20094
= 19763 208
= 19762 1
* 1 8112
+ 20098 5
+ 1 20099
* 17 20100
* 5 1631
+ 20102 17
+ 5 20103
* 127 20104
= 20105 1
* 17 20099
+ 70 20107
* 127 20103
+ 163 20109
= 20110 1
+ 6500 20107
+ 1866 20109
= 20113 19793
= 20109 1
* 17 20098
+ 20116 69
* 127 20102
+ 20118 436
= 20119 1
+ 19766 69
+ 19782 436
= 20122 19791
refl 20121
law 20124
subst 20123 69 8112 8115 20125
+ 1 436
= 20119 20127
= 20118 1
* 17 8112
* 1 20130
* 5 19197
= 20132 59
= 19197 1
* 8112 17
spec 10649 17 10650
* 69 17
= 19203 1788
refl 20137
law 20139
subst 20138 69 8112 8115 20140
= 1 19203
spec 10659 17 10660
subst 20142 20137 20130 20143 20140
subst 20134 20137 20135 20141 20144
subst 20134 20135 19765 20136 20145
refl 20131
law 20147
subst 20133 20130 19765 20146 20148
* 6500 8112
spec 8699 8112 8700
* 70 8112
* 163 1631
= 20153 8663
refl 20152
law 20155
subst 20154 70 6500 8229 20156
= 1 20153
spec 6523 8112 8710
subst 20158 20152 20116 20159 20156
subst 20129 20152 20150 20157 20160
subst 20129 20150 20131 20151 20161
subst 20129 20131 19766 20149 20162
refl 20117
law 20164
subst 20128 20116 19766 20163 20165
subst 20120 20121 19780 20126 20166
+ 20102 1
* 127 20168
+ 20118 341
= 20169 20170
spec 18742 20098 18743
spec 20171 5 20172
subst 20115 20117 19780 20167 20173
refl 20112
law 20175
subst 20114 20107 19780 20174 20176
+ 1 20109
= 20110 20178
refl 20108
law 20180
subst 20179 70 6500 8229 20181
subst 20111 20112 19786 20177 20182
spec 18742 1 18743
spec 17966 20099 20184
subst 20106 20108 19786 20183 20185
subst 20106 19786 19768 19802 20186
= 19762 341
= 19761 1
+ 20099 1
+ 20103 5
= 20191 1
+ 20098 13
+ 20102 8
+ 5 20168
= 20194 20195
* 17 4185
+ 20197 8
+ 20197 1
+ 5 20199
= 20198 20200
all 20201
spec 34 20098 2225
spec 20202 1 20203
spec 20196 5 20204
+ 20098 8
+ 20102 18
= 20207 20168
refl 20206
law 20209
subst 20208 8 13 11340 20210
+ 20103 1
+ 20102 25
= 20212 20213
+ 20197 5
+ 20215 1
= 20216 20198
all 20217
spec 23 20098 2225
spec 20218 5 20219
spec 20214 1 20220
subst 20192 20206 20193 20211 20221
subst 20192 20193 20100 20205 20222
= 19761 13
= 19760 1
* 5 19775
* 17 13272
= 20227 1
+ 5 20098
spec 4128 20098 4129
* 5 6500
+ 3770 20231
* 17 1866
+ 2915 20233
= 20234 1
+ 5 20231
+ 17 20233
= 20237 25
= 20233 1
* 64 17
spec 18836 17 18837
* 59 17
* 69 127
= 20243 1788
refl 20242
law 20245
subst 20244 59 64 8030 20246
= 1 20243
spec 84 17 19854
subst 20248 20242 20231 20249 20246
subst 20239 20242 20240 20247 20250
subst 20239 20240 20098 20241 20251
refl 20236
law 20253
subst 20238 20231 20098 20252 20254
+ 1 20233
= 20234 20256
refl 20232
law 20258
subst 20257 3770 5 5294 20259
subst 20235 20236 20229 20255 20260
spec 17982 6500 17983
subst 20228 20232 20229 20261 20262
subst 20228 20229 20099 20230 20263
= 19760 70
refl 490
law 20266
subst 20265 489 19775 19974 20267
subst 20225 20226 20099 20264 20268
refl 491
law 20270
subst 20224 490 20099 20269 20271
subst 20189 20190 20100 20223 20272
refl 492
law 20274
subst 20188 491 20100 20273 20275
subst 20097 20101 19768 20187 20276
refl 493
law 20278
subst 20096 492 19768 20277 20279
subst 19764 20078 20015 20095 20280
subst 19764 20015 19769 20077 20281
subst 19764 19769 495 20014 20282
gen 20283
gen 20284
gen 20285
mp 499 19759 20286
intro 20287
* 14743 5
* 15356 1
s 20290
= 20289 20291
imp 20292 89
all 20293
imp 20294 89
imp 20295 89
all 20296
imp 20297 89
= 58 282
imp 20299 89
all 20300
spec 16114 208 2225
spec 323 1 2225
mp 323 20302 20303
spec 8864 127 8873
+ 208 5
= 20306 17
spec 508 5 2225
+ 6 17
= 20309 1
+ 51 13
+ 183 5
= 1 20312
= 20312 1
+ 3400 5
= 20315 1
+ 51 18
= 20317 319
refl 12241
law 20319
subst 20318 8 13 11340 20320
+ 3400 1
+ 51 25
= 20322 20323
spec 12243 5 12244
spec 20324 1 20325
subst 20316 12241 20311 20321 20326
= 20312 13
refl 7
law 20329
subst 20328 6 4122 4147 20330
subst 20314 12240 20311 20327 20331
subst 20313 7 20311 20332 20330
+ 319 5
spec 12242 5 13739
= 20309 42
refl 20306
law 20337
subst 20336 208 319 13140 20338
subst 20310 20334 20311 20335 20339
subst 20310 20311 7 20333 20340
subst 20310 7 17 2225 20341
mp 20307 20308 20342
intro 20343
mp 510 20305 20344
mp 12741 20345 2225
mp 1458 20304 20346
* 16252 5
s 19682
= 20348 20349
imp 20350 89
all 20351
imp 20352 89
imp 20353 89
all 20354
imp 20355 89
* 14743 1
* 14742 14742
* 14742 20358
s 20359
= 20357 20360
imp 20361 89
all 20362
= 319 14742
imp 20364 89
all 20365
imp 20366 89
spec 434 467 2225
= 319 655
imp 20369 89
all 20370
imp 20371 89
imp 332 20372
imp 9704 20373
spec 339 183 2225
spec 20374 282 20375
mp 9700 20376 17514
mp 8934 20377 2225
mp 20367 20368 20378
* 650 777
s 20380
* 20381 5
s 19667
= 20382 20383
imp 20384 89
all 20385
imp 20386 89
imp 20387 89
all 20388
imp 20389 89
* 648 16251
* 12977 20391
+ 20392 5
* 16252 20393
= 20394 20349
imp 20395 89
all 20396
imp 20397 89
* 386 14742
* 2132 20399
+ 20400 1
spec 20388 20401 2225
* 14743 20401
* 15356 20400
s 20404
= 20403 20405
spec 20396 20400 2225
= 20394 1
* 14743 20400
+ 20409 20357
* 16252 20392
+ 20411 20348
= 20412 1
+ 20409 20360
* 16251 16251
* 16251 20415
s 20416
+ 20411 20417
= 20418 1
* 600 20400
s 20420
+ 20409 20421
* 15294 20392
s 20423
+ 20411 20424
= 20425 1
+ 14743 600
* 20427 20400
s 20428
+ 16252 15294
* 20430 20392
s 20431
* 1 20392
s 20433
= 20432 20434
= 1 15385
= 15385 1
+ 386 183
* 20438 599
s 20439
+ 648 386
* 20441 606
s 20442
= 20443 1
+ 14742 600
s 20445
= 1 20430
+ 16252 1
+ 16251 1
s 20449
= 20448 20450
spec 11 14742 2225
spec 20451 600 20452
refl 20427
law 20454
subst 20447 20427 20446 20453 20455
= 20443 208
* 20441 1
+ 658 391
= 20458 20459
+ 650 5
* 20461 1
+ 16826 59
= 20462 20463
all 20464
spec 80 386 2225
spec 20465 183 20466
spec 20460 599 20467
refl 20440
law 20469
subst 20457 20439 20445 20468 20470
subst 20444 20446 20427 20456 20471
s 5370
= 15385 20473
+ 386 17
s 20475
= 1 20441
addS 386 17
law 20478
refl 20438
law 20480
subst 20477 20438 20476 20479 20481
= 650 208
+ 648 127
= 1 20484
refl 20475
law 20486
subst 20485 20475 142 2225 20487
refl 648
law 20489
subst 20483 142 20475 20488 20490
subst 18110 20476 20438 20482 20491
refl 15356
law 20493
subst 20474 648 20438 20492 20494
subst 20437 20440 20427 20472 20495
subst 20436 15356 20427 20496 20494
refl 20429
law 20498
subst 20435 20427 15356 20497 20499
+ 20409 20420
s 20501
+ 20411 20423
s 20503
= 20504 208
= 1 20431
* 20430 1
* 16252 1
* 15294 1
+ 20508 20509
= 20507 20510
+ 20381 5
* 20512 1
* 20381 1
+ 20514 59
= 20513 20515
all 20516
spec 80 14743 2225
spec 20517 600 20518
spec 20511 20400 20519
refl 20428
law 20521
subst 20506 20428 20501 20520 20522
refl 20502
law 20524
subst 20505 20501 20428 20523 20525
addS 20409 20420
law 20527
subst 20426 20502 20429 20526 20528
subst 20426 20429 20405 20500 20529
+ 20411 208
= 20418 20531
= 1 20423
= 20423 1
* 183 2132
* 599 20399
* 20535 20536
* 606 20391
* 1 20538
= 20539 20416
* 386 12977
= 1 20541
= 20541 1
* 386 9765
* 648 12968
= 20545 658
refl 20544
law 20547
subst 20546 9765 599 2225 20548
+ 20102 1866
+ 8112 20550
+ 5 20551
= 1 20545
= 20545 1
+ 5 8112
* 3402 20555
* 5577 18538
= 20557 1
+ 20555 20550
+ 18538 1
+ 17 19824
= 20560 20561
spec 17860 8112 17861
spec 20562 20550 20563
* 51 20555
* 127 20555
+ 20565 20566
* 51 18538
* 142 18538
+ 20568 20569
= 20570 1
+ 20555 20566
+ 18538 20569
= 20573 20560
= 20569 1
+ 1866 20102
spec 13278 20102 13279
* 127 8112
+ 163 20578
* 142 1631
+ 161 20580
= 20581 1
+ 1866 20578
+ 1626 20580
= 20584 13276
= 20580 1
* 5 436
* 17 1490
= 20588 70
refl 20587
law 20590
subst 20589 436 1631 3395 20591
* 1866 17
spec 6520 17 6526
* 163 17
* 161 127
= 20596 1788
refl 20595
law 20598
subst 20597 163 1866 6531 20599
= 1 20596
spec 6537 17 6538
subst 20601 20595 20578 20602 20599
subst 20586 20595 20593 20600 20603
subst 20586 20593 20587 20594 20604
subst 20586 20587 20102 20592 20605
refl 20583
law 20607
subst 20585 20578 20102 20606 20608
+ 1 20580
= 20581 20610
refl 20579
law 20612
subst 20611 163 1866 6531 20613
subst 20582 20583 20576 20609 20614
* 142 25
+ 161 1396
= 20616 20617
spec 3431 5 3432
spec 20618 8112 20619
subst 20575 20579 20576 20615 20620
subst 20575 20576 20550 20577 20621
refl 20572
law 20623
subst 20574 20566 20550 20622 20624
+ 1 20569
= 20570 20626
= 20568 1
* 51 8112
+ 248 20629
+ 3079 19275
= 20631 1
+ 5 20629
+ 17 19275
= 20634 25
spec 56 8112 2225
refl 20633
law 20637
subst 20635 20629 8112 20636 20638
+ 1 19275
= 20631 20640
refl 20630
law 20642
subst 20641 248 5 3108 20643
subst 20632 20633 20555 20639 20644
spec 19295 8112 19296
subst 20628 20630 20555 20645 20646
refl 20567
law 20648
subst 20627 20565 20555 20647 20649
subst 20571 20572 20559 20625 20650
spec 13438 20555 13439
subst 20558 20567 20559 20651 20652
subst 20558 20559 20552 20564 20653
* 3402 9765
* 5577 12968
= 20656 13436
= 12968 1
* 3400 5
* 3402 17
= 20660 1
+ 248 69
+ 3079 436
= 20663 1
+ 5 69
+ 17 436
= 20666 25
refl 20665
law 20668
subst 20667 69 8112 8115 20669
= 20663 20127
refl 20662
law 20672
subst 20671 248 5 3108 20673
subst 20664 20665 20555 20670 20674
= 19368 19371
spec 12293 17 12294
spec 20676 5 20677
subst 20661 20662 20555 20675 20678
= 12968 6500
refl 9765
law 20681
subst 20680 183 3400 3463 20682
subst 20658 20659 20555 20679 20683
refl 20655
law 20685
subst 20657 9765 20555 20684 20686
* 1 12968
= 20545 20688
subst 20689 386 3402 13459 20548
subst 20554 20655 20556 20687 20690
subst 20554 20556 20552 20654 20691
subst 20553 20544 20552 20692 20548
* 3400 13415
+ 17 1626
* 3402 20695
= 20696 1
+ 8112 20102
+ 13415 20698
+ 1631 20197
+ 20695 20700
= 20701 1
+ 1866 20698
+ 5 20703
+ 1626 20700
+ 17 20705
= 20706 25
= 20705 1
+ 8112 20576
+ 1626 20197
+ 1631 20710
= 20711 19824
refl 20709
law 20713
subst 20712 20576 20550 20577 20714
+ 1626 19824
+ 1631 13276
= 20716 20717
+ 884 8
+ 884 1
+ 5 20720
= 20719 20721
all 20722
spec 34 1866 2225
spec 20723 8112 20724
spec 20718 20102 20725
subst 20708 20709 20551 20715 20726
refl 20704
law 20728
subst 20707 20703 20551 20727 20729
+ 20695 1
+ 17 13276
= 20731 20732
spec 17860 1866 17861
spec 20733 20698 20734
subst 20702 20704 20552 20730 20735
* 51 13415
* 17 13415
+ 20737 20738
* 51 20695
* 127 20695
+ 20740 20741
= 20742 1
+ 13415 20738
+ 20695 20741
= 20745 20731
= 20741 1
+ 69 20233
* 127 1626
+ 436 20749
= 20750 1
+ 8112 20233
+ 1631 20749
= 20753 19824
= 20749 1
* 8112 127
spec 10649 127 10650
* 436 142
= 20758 3295
refl 20243
law 20760
subst 20759 69 8112 8115 20761
= 1 20758
spec 10659 127 10660
subst 20763 20243 20233 20764 20761
subst 20755 20243 20756 20762 20765
subst 20755 20756 20102 20757 20766
refl 20752
law 20768
subst 20754 20233 20102 20767 20769
+ 1 20749
= 20750 20771
refl 20748
law 20773
subst 20772 69 8112 8115 20774
subst 20751 20752 20698 20770 20775
* 127 25
+ 436 341
= 20777 20778
spec 18742 5 18743
spec 20779 1866 20780
subst 20747 20748 20698 20776 20781
refl 20744
law 20783
subst 20746 20738 20698 20782 20784
+ 1 20741
= 20742 20786
= 20740 1
+ 248 19914
* 51 1626
+ 3079 20790
= 20791 1
+ 5 19914
+ 17 20790
= 20794 25
spec 56 1866 2225
refl 20793
law 20797
subst 20795 19914 1866 20796 20798
+ 1 20790
= 20791 20800
refl 20789
law 20802
subst 20801 248 5 3108 20803
subst 20792 20793 13415 20799 20804
spec 19295 1866 19296
subst 20788 20789 13415 20805 20806
refl 20739
law 20808
subst 20787 20737 13415 20807 20809
subst 20743 20744 20699 20785 20810
spec 20676 13415 20677
subst 20697 20739 20699 20811 20812
subst 20697 20699 20552 20736 20813
* 3400 2132
* 3402 12977
= 20816 19368
refl 20815
law 20818
subst 20817 2132 13415 13463 20819
* 1 12977
= 20541 20821
refl 20535
law 20823
subst 20822 183 3400 3463 20824
subst 20543 20815 20694 20820 20825
subst 20543 20694 20552 20814 20826
subst 20543 20552 20544 20693 20827
subst 20543 20544 14742 20549 20828
subst 20542 20535 14742 20829 20824
* 16251 1
= 20831 20416
= 1 20538
= 20538 1
* 599 386
* 20835 14742
* 606 648
* 20837 16251
* 1 16251
= 20838 20839
spec 10529 386 10530
refl 20836
law 20842
subst 20840 20835 14742 20841 20843
= 1 20838
* 20837 1
* 606 658
= 20846 20847
spec 10555 386 10556
spec 20848 14742 20849
subst 20845 20836 20536 20850 20843
subst 20834 20836 20358 20844 20851
refl 20536
law 20853
subst 20833 20536 20358 20852 20854
refl 20359
law 20856
subst 20832 20358 20536 20855 20857
subst 20540 14742 20535 20830 20858
* 12977 1
* 15294 20860
* 20541 7036
= 20861 20862
* 15340 59
* 655 9115
= 20864 20865
all 20866
* 7512 59
* 1761 70
= 20868 20869
all 20870
all 20871
spec 442 183 2225
spec 20872 599 20873
spec 20867 2132 20874
spec 20863 20399 20875
subst 20534 20537 20359 20859 20876
refl 20420
law 20878
subst 20533 20420 20359 20877 20879
refl 20414
law 20881
subst 20532 20359 20420 20880 20882
subst 20419 20422 20405 20530 20883
+ 20411 1
= 20412 20885
refl 20410
law 20887
subst 20886 20357 20360 2225 20888
subst 20413 20414 20405 20884 20889
+ 20392 1
* 16252 20891
+ 20411 20508
= 20892 20893
* 20381 8
+ 20382 20514
= 20895 20896
all 20897
spec 74 14743 2225
spec 20898 20400 20899
spec 20894 1 20900
subst 20408 20410 20405 20890 20901
mp 20406 20407 20902
intro 20903
mp 20398 20402 20904
intro 20905
mp 20390 2225 20906
intro 20907
gen 20908
mp 20363 20379 20909
intro 20910
dne 20911
mp 20356 2225 20912
intro 20913
gen 20914
mp 20301 20347 20915
intro 20916
dne 20917
mp 20298 2225 20918
intro 20919
gen 20920
mp 465 2225 20921
intro 20922
dne 20923
intro 20924
intro 20925
intro 20926
intro 20927
gen 20928
gen 20929
gen 20930
gen 20931
mp 488 20288 20932
intro 20933
* 1490 69
= 20935 1
* 127 83
* 127 69
* 142 20938
= 20939 1
* 127 18835
* 161 163
= 1 20942
spec 6537 70 6538
refl 438
law 20945
subst 20943 438 20941 20944 20946
= 20939 1396
= 20938 1
* 17 163
= 1 20950
= 20950 1
= 20950 70
refl 18835
law 20954
subst 20953 70 6500 8229 20955
subst 20952 20231 20098 20252 20956
subst 20951 18835 20098 20957 20955
* 17 64
= 20578 1
* 1 69
= 20587 59
refl 20961
law 20963
subst 20962 69 8112 8115 20964
* 6500 5
spec 8699 5 8700
* 70 5
= 20595 6500
refl 20968
law 20970
subst 20969 70 6500 8229 20971
= 1 20595
spec 6523 5 8710
subst 20973 20968 20959 20974 20971
subst 20960 20968 20966 20972 20975
subst 20960 20966 20961 20967 20976
subst 20960 20961 20098 20965 20977
= 20938 341
refl 83
law 20980
subst 20979 59 64 8030 20981
subst 20949 20959 20098 20978 20982
subst 20949 20098 18835 20958 20983
refl 20937
law 20985
subst 20948 83 18835 20984 20986
subst 20940 20941 438 20947 20987
spec 19211 59 19212
subst 20936 20937 438 20988 20989
gen 20990
gen 20991
gen 20992
gen 20993
mp 443 20934 20994
intro 20995
* 17 1163
s 20997
= 9768 20998
imp 20999 89
all 21000
imp 21001 89
s 59
* 6 21003
= 21004 429
spec 21000 21003 2225
s 64
* 208 21007
* 1 12484
s 21009
= 21008 21010
* 6 5
s 21012
* 13628 21013
= 21014 1
+ 12484 21009
+ 12484 21016
+ 12484 21017
+ 1 21018
+ 1 21019
+ 1 21020
+ 51 21021
+ 51 21022
* 208 12924
s 21024
* 6 1068
s 21026
= 1 21027
= 21027 1
+ 21022 51
+ 427 428
+ 427 21031
+ 427 21032
+ 5 21033
+ 5 21034
+ 5 21035
+ 51 21036
+ 21037 51
= 21038 1
+ 21021 51
+ 51 21040
+ 21036 51
+ 51 21042
= 21043 319
= 21042 1
+ 51 21020
+ 1 21046
spec 19325 21020 19327
+ 21020 51
+ 1 21049
+ 21035 51
+ 5 21051
= 21052 8
= 21051 1
+ 51 21019
+ 1 21055
spec 19325 21019 19327
+ 21019 51
+ 1 21058
+ 21034 51
+ 5 21060
= 21061 8
= 21060 1
+ 51 21018
+ 1 21064
spec 19325 21018 19327
+ 21018 51
+ 1 21067
+ 21033 51
+ 5 21069
= 21070 8
= 21069 1
+ 51 21017
+ 12484 21073
+ 427 319
= 21075 13841
spec 13832 51 13833
spec 21076 21017 21077
+ 21017 51
+ 12484 21079
+ 21032 51
+ 427 21081
= 21082 1074
= 21081 1
+ 51 21016
+ 12484 21085
spec 21076 21016 21077
+ 21016 51
+ 12484 21088
+ 21031 51
+ 427 21090
= 21091 1074
= 21090 1
+ 51 21009
+ 12484 21094
spec 21076 21009 21077
+ 21009 51
+ 12484 21097
+ 428 51
+ 427 21099
= 21100 1074
+ 428 1
+ 1 428
= 21102 21103
spec 15 21009 2225
spec 21104 51 21105
refl 21098
law 21107
subst 21101 21097 21094 21106 21108
+ 21031 1
+ 427 21102
= 21110 21111
+ 1163 5
+ 21113 1
= 21114 13829
all 21115
spec 23 12484 2225
spec 21116 21009 21117
spec 21112 51 21118
subst 21093 21098 21095 21109 21119
subst 21093 21095 21085 21096 21120
refl 21089
law 21122
subst 21092 21088 21085 21121 21123
+ 21032 1
+ 427 21110
= 21125 21126
spec 21116 21016 21117
spec 21127 51 21128
subst 21084 21089 21086 21124 21129
subst 21084 21086 21073 21087 21130
refl 21080
law 21132
subst 21083 21079 21073 21131 21133
+ 21033 1
+ 427 21125
= 21135 21136
spec 21116 21017 21117
spec 21137 51 21138
subst 21072 21080 21074 21134 21139
subst 21072 21074 21064 21078 21140
refl 21068
law 21142
subst 21071 21067 21064 21141 21143
+ 21034 1
+ 5 21135
= 21145 21146
spec 22 21018 17902
spec 21147 51 21148
subst 21063 21068 21065 21144 21149
subst 21063 21065 21055 21066 21150
refl 21059
law 21152
subst 21062 21058 21055 21151 21153
+ 21035 1
+ 5 21145
= 21155 21156
spec 22 21019 17902
spec 21157 51 21158
subst 21054 21059 21056 21154 21159
subst 21054 21056 21046 21057 21160
refl 21050
law 21162
subst 21053 21049 21046 21161 21163
+ 21036 1
+ 5 21155
= 21165 21166
spec 22 21020 17902
spec 21167 51 21168
subst 21045 21050 21047 21164 21169
subst 21045 21047 21022 21048 21170
refl 21041
law 21172
subst 21044 21040 21022 21171 21173
+ 21037 1
+ 51 21165
= 21175 21176
spec 12243 21021 12244
spec 21177 51 21178
subst 21039 21041 21023 21174 21179
s 21022
= 1 21038
+ 21022 0
s 21183
+ 21037 0
s 21185
= 21186 208
add0 21022
law 21188
refl 21184
law 21190
subst 21187 21183 21022 21189 21191
addS 21022 0
law 21193
subst 21039 21184 21181 21192 21194
refl 21030
law 21196
subst 21182 21030 21181 21195 21197
= 21027 208
= 21026 1
* 319 13733
+ 5 427
+ 5 21202
+ 51 21203
* 4122 21204
= 21205 1
+ 1 21017
+ 13733 21207
+ 5 21032
+ 21204 21209
= 21210 1
+ 13732 21207
+ 51 21212
+ 21203 21209
+ 51 21214
= 21215 319
= 21214 1
+ 13731 21207
+ 1 21218
+ 21202 21209
+ 5 21220
= 21221 8
= 21220 1
+ 12484 21207
+ 1 21224
+ 427 21209
+ 5 21226
= 21227 8
spec 13828 21017 13834
refl 21225
law 21230
subst 21228 21224 21019 21229 21231
+ 21202 1
= 21233 13827
spec 22 12484 17902
spec 21234 21207 21235
subst 21223 21225 21020 21232 21236
refl 21219
law 21238
subst 21222 21218 21020 21237 21239
+ 21203 1
+ 5 21233
= 21241 21242
spec 22 13731 17902
spec 21243 21207 21244
subst 21217 21219 21021 21240 21245
refl 21213
law 21247
subst 21216 21212 21021 21246 21248
+ 21204 1
+ 51 21241
= 21250 21251
spec 12243 13732 12244
spec 21252 21207 21253
subst 21211 21213 21022 21249 21254
* 51 13733
* 1 13733
+ 21256 21257
* 51 21204
* 5 21204
+ 21259 21260
= 21261 1
+ 13733 21257
+ 21204 21260
= 21264 21250
= 21260 1
* 1 13732
+ 52 21267
* 5 21203
+ 3770 21269
= 21270 1
+ 1 21267
+ 5 21269
= 21273 8
= 21269 1
* 1 13731
+ 12484 21276
* 5 21202
+ 427 21278
= 21279 1074
* 5 8
+ 427 59
= 21281 21282
spec 73 1 3789
spec 21283 12484 21284
refl 21277
law 21286
subst 21280 21276 21016 21285 21287
spec 21283 13731 21284
subst 21275 21277 21017 21288 21289
refl 21272
law 21291
subst 21274 21267 21017 21290 21292
+ 1 21269
= 21270 21294
refl 21268
law 21296
subst 21295 52 1 3776 21297
subst 21271 21272 21207 21293 21298
spec 3788 13732 3790
subst 21266 21268 21207 21299 21300
refl 21263
law 21302
subst 21265 21257 21207 21301 21303
+ 1 21260
= 21261 21305
= 21259 1
* 51 13732
+ 1054 21308
* 51 21203
+ 1054 21310
= 21311 1
+ 51 21308
+ 51 21310
= 21314 319
= 21310 1
* 51 13731
+ 55 21317
* 51 21202
+ 248 21319
= 21320 1
+ 1 21317
+ 5 21319
= 21323 8
= 21319 1
* 51 12484
+ 55 21326
* 51 427
+ 248 21328
= 21329 1
+ 1 21326
+ 5 21328
= 21332 8
spec 56 12484 2225
refl 21331
law 21335
subst 21333 21326 12484 21334 21336
+ 1 21328
= 21329 21338
refl 21327
law 21340
subst 21339 55 1 4184 21341
subst 21330 21331 13731 21337 21342
spec 12273 1 12274
spec 12272 12484 21344
subst 21325 21327 13731 21343 21345
refl 21322
law 21347
subst 21324 21317 13731 21346 21348
+ 1 21319
= 21320 21350
refl 21318
law 21352
subst 21351 55 1 4184 21353
subst 21321 21322 13732 21349 21354
spec 12272 13731 21344
subst 21316 21318 13732 21355 21356
refl 21313
law 21358
subst 21315 21308 13732 21357 21359
+ 1 21310
= 21311 21361
refl 21309
law 21363
subst 21362 1054 51 12257 21364
subst 21312 21313 13733 21360 21365
spec 12269 13732 12275
subst 21307 21309 13733 21366 21367
refl 21258
law 21369
subst 21306 21256 13733 21368 21370
subst 21262 21263 21208 21304 21371
spec 12292 13733 13786
subst 21206 21258 21208 21372 21373
subst 21206 21208 21022 21255 21374
* 319 12924
* 4122 1068
= 21377 12290
refl 21376
law 21379
subst 21378 12924 13733 13802 21380
* 1 1068
= 21026 21382
refl 21024
law 21384
subst 21383 208 319 13140 21385
subst 21200 21376 21201 21381 21386
subst 21200 21201 21022 21375 21387
refl 21025
law 21389
subst 21199 21024 21022 21388 21390
subst 21029 21181 21030 21198 21391
subst 21029 21030 21023 21180 21392
subst 21028 21025 21023 21393 21390
+ 51 13731
* 12238 21395
+ 51 4122
+ 51 21202
* 21397 21398
= 21399 1
+ 1 21207
+ 51 21401
+ 21395 21402
+ 5 21209
+ 51 21404
+ 21398 21405
= 21406 1
+ 13731 21402
+ 51 21408
+ 21202 21405
+ 51 21410
= 21411 319
= 21410 1
+ 12484 21402
+ 1 21414
+ 427 21405
+ 5 21416
= 21417 8
= 21416 1
+ 12484 21401
+ 51 21420
+ 427 21404
+ 51 21422
= 21423 319
= 21422 1
spec 13828 21207 13834
subst 21425 21225 21020 21232 21426
refl 21421
law 21428
subst 21424 21420 21020 21427 21429
spec 21076 21401 21077
subst 21419 21421 21046 21430 21431
refl 21415
law 21433
subst 21418 21414 21046 21432 21434
spec 21234 21402 21235
subst 21413 21415 21047 21435 21436
subst 21413 21047 21022 21048 21437
refl 21409
law 21439
subst 21412 21408 21022 21438 21440
+ 21398 1
+ 51 21233
= 21442 21443
spec 12243 13731 12244
spec 21444 21402 21445
subst 21407 21409 21023 21441 21446
* 51 21395
* 319 21395
+ 21448 21449
* 51 21398
* 4122 21398
+ 21451 21452
= 21453 1
+ 21395 21449
+ 21398 21452
= 21456 21442
= 21452 1
+ 1 21016
+ 21395 21459
+ 5 21031
+ 21398 21461
= 21462 1
+ 13731 21459
+ 51 21464
+ 21202 21461
+ 51 21466
= 21467 319
= 21466 1
+ 12484 21459
+ 1 21470
+ 427 21461
+ 5 21472
= 21473 8
spec 13828 21016 13834
refl 21471
law 21476
subst 21474 21470 21207 21475 21477
spec 21234 21459 21235
subst 21469 21471 21401 21478 21479
refl 21465
law 21481
subst 21468 21464 21401 21480 21482
spec 21444 21459 21445
subst 21463 21465 21402 21483 21484
* 1 21395
+ 21448 21486
* 5 21398
+ 21451 21488
= 21489 1
+ 21395 21486
+ 21398 21488
= 21492 21442
= 21488 1
+ 52 21276
+ 3770 21278
= 21496 1
+ 1 21276
+ 5 21278
= 21499 8
refl 21498
law 21501
subst 21500 21276 21016 21285 21502
+ 1 21278
= 21496 21504
refl 21495
law 21506
subst 21505 52 1 3776 21507
subst 21497 21498 21459 21503 21508
spec 3788 13731 3790
subst 21494 21495 21459 21509 21510
refl 21491
law 21512
subst 21493 21486 21459 21511 21513
+ 1 21488
= 21489 21515
= 21451 1
+ 1054 21317
+ 1054 21319
= 21519 1
+ 51 21317
+ 51 21319
= 21522 319
refl 21521
law 21524
subst 21523 21317 13731 21346 21525
= 21519 21350
refl 21518
law 21528
subst 21527 1054 51 12257 21529
subst 21520 21521 21395 21526 21530
spec 12269 13731 12275
subst 21517 21518 21395 21531 21532
refl 21487
law 21534
subst 21516 21448 21395 21533 21535
subst 21490 21491 21460 21514 21536
spec 12292 21395 13786
subst 21458 21487 21460 21537 21538
subst 21458 21460 21402 21485 21539
refl 21455
law 21541
subst 21457 21449 21402 21540 21542
+ 1 21452
= 21453 21544
refl 21450
law 21546
subst 21545 21448 21395 21533 21547
subst 21454 21455 21403 21543 21548
* 21397 1
+ 55 12290
= 21550 21551
spec 12293 319 12294
spec 21552 21395 21553
subst 21400 21450 21403 21549 21554
subst 21400 21403 21023 21447 21555
* 208 1
s 21557
* 12238 21558
* 21397 21013
= 21560 21550
= 21013 1
+ 13731 51
+ 21202 51
= 21564 1
+ 1 13804
spec 19325 12484 19327
+ 1 13849
+ 5 13851
= 21569 8
refl 21568
law 21571
subst 21570 13849 13804 13850 21572
spec 21234 51 21235
subst 21565 21568 21566 21573 21574
subst 21565 21566 21395 21567 21575
s 13731
= 1 21564
+ 13731 0
s 21579
+ 21202 0
s 21581
= 21582 208
add0 13731
law 21584
refl 21580
law 21586
subst 21583 21579 13731 21585 21587
addS 13731 0
law 21589
subst 21565 21580 21577 21588 21590
refl 21563
law 21592
subst 21578 21563 21577 21591 21593
= 21013 208
= 21012 1
* 319 1
* 4122 5
= 21598 1
+ 55 12484
+ 248 427
= 21601 13753
refl 21600
law 21603
subst 21602 55 1 4184 21604
spec 12292 1 13786
subst 21599 21600 13731 21605 21606
= 21012 64
refl 21557
law 21609
subst 21608 208 319 13140 21610
subst 21596 21597 13731 21607 21611
refl 21558
law 21613
subst 21595 21557 13731 21612 21614
subst 21562 21577 21563 21594 21615
subst 21562 21563 21395 21576 21616
refl 21559
law 21618
subst 21561 21558 21395 21617 21619
* 1 21013
= 21014 21621
s 208
= 13628 1
+ 319 51
+ 4122 51
= 21626 1
+ 51 12326
+ 51 4127
= 21629 319
refl 21628
law 21631
subst 21630 12326 319 13117 21632
spec 12242 51 13739
subst 21627 21628 12238 21633 21634
s 319
= 1 21626
+ 319 0
s 21638
+ 4122 0
s 21640
= 21641 208
add0 319
law 21643
refl 21639
law 21645
subst 21642 21638 319 21644 21646
addS 319 0
law 21648
subst 21627 21639 21636 21647 21649
refl 21625
law 21651
subst 21637 21625 21636 21650 21652
= 13628 208
refl 21623
law 21655
subst 21654 208 319 13140 21656
subst 21624 21636 21625 21653 21657
subst 21624 21625 12238 21635 21658
* 21623 21558
refl 21660
law 21661
subst 21622 21623 12238 21659 21662
subst 21015 21559 21396 21620 21663
subst 21015 21396 21023 21556 21664
subst 21015 21023 21025 21394 21665
subst 21011 208 5 11835 21666
mp 21005 21006 21667
intro 21668
mp 21002 2225 21669
intro 21670
gen 21671
mp 211 11828 21672
intro 21673
dne 21674
intro 21675
gen 21676
mp 435 20996 21677
intro 21678
spec 213 1 2225
mp 207 21680 10029
intro 21681
gen 21682
mp 426 21679 21683
intro 21684
imp 413 89
all 21686
= 16628 17
imp 21688 89
all 21689
imp 21690 89
imp 21691 89
imp 703 21692
imp 21693 89
imp 21694 89
all 21695
imp 21696 89
* 208 5
spec 403 21698 2225
spec 21697 17 21699
imp 711 89
all 21701
imp 21702 89
spec 21701 1 2225
imp 16635 711
* 468 1
+ 21706 5
= 21707 599
imp 21708 89
all 21709
imp 21710 89
imp 21711 89
imp 14467 21712
imp 21713 89
imp 21714 14476
all 21715
= 406 606
imp 21717 89
all 21718
imp 21719 89
imp 21720 89
imp 272 21721
imp 21722 89
= 606 274
imp 21724 89
all 21725
imp 21726 89
imp 21727 89
imp 272 21728
imp 21729 89
imp 21723 21730
all 21731
all 21732
spec 417 127 2225
spec 21733 17 21734
spec 21716 5 21735
spec 21705 1 21736
mp 413 21737 2225
mp 281 21704 21738
intro 21739
mp 21703 2225 21740
intro 21741
gen 21742
mp 21687 21700 21743
intro 21744
dne 21745
gen 21746
gen 21747
gen 21748
mp 424 21685 21749
intro 21750
mp 412 2225 16774
intro 21752
dne 21753
mp 272 2225 21754
mp 410 2225 2225
intro 21756
intro 21757
mp 412 2225 21758
intro 21759
dne 21760
spec 551 1 2225
= 1 16787
subst 21763 406 142 2225 16795
subst 2394 406 274 16796 21764
mp 275 21762 21765
intro 21766
mp 553 2225 21767
intro 21768
gen 21769
mp 409 21761 21770
intro 21771
dne 21772
mp 278 21755 21773
intro 21774
intro 21775
gen 21776
gen 21777
gen 21778
gen 21779
mp 418 21751 21780
intro 21781
= 392 183
imp 21783 89
all 21784
imp 21785 89
imp 21786 89
imp 390 21787
imp 21788 89
imp 21789 89
all 21790
imp 21791 89
imp 402 21792
all 21793
= 11840 0
imp 21795 89
all 21796
imp 21797 89
imp 21798 89
imp 11839 21799
imp 21800 89
imp 21801 89
all 21802
imp 21803 89
ind 402
+ 58 0
= 21806 0
imp 21807 89
all 21808
imp 21809 89
imp 21810 89
imp 323 21811
imp 21812 89
spec 21802 0 2225
mp 323 2225 20303
* 208 0
+ 21816 0
= 21817 0
spec 21808 0 2225
* 6 0
+ 21820 0
= 21821 1
mul0 208
law 21823
add0 21816
law 21825
subst 21822 21816 0 21824 21826
mp 21818 21819 21827
intro 21828
mp 21810 21815 21829
intro 21830
mp 21813 21814 21831
intro 21832
mp 21804 21805 21833
+ 658 5
= 21835 386
imp 21836 89
all 21837
imp 21838 89
imp 21839 89
imp 8856 21840
imp 21841 89
imp 21842 89
all 21843
imp 21844 89
mp 396 2225 2225
intro 21846
intro 21847
mp 398 2225 21848
intro 21849
dne 21850
+ 16826 5
= 21852 648
imp 21853 89
all 21854
imp 21855 89
imp 21856 89
imp 11866 21857
imp 21858 89
imp 21859 89
all 21860
imp 21861 89
= 6 386
imp 21863 89
= 13562 648
imp 21865 89
all 21866
imp 21867 89
+ 658 183
= 21869 386
imp 21870 89
all 21871
imp 21872 89
imp 21873 89
imp 21868 21874
imp 21875 89
spec 21860 6 2225
imp 4126 89
imp 21878 13658
imp 7708 21879
spec 225 6 2225
spec 21880 386 21881
mp 16001 21882 2225
mp 21864 21883 2225
mp 21868 2225 21884
+ 391 6
= 21886 183
spec 21871 1 2225
+ 655 183
= 21889 1
s 392
s 16817
= 21892 208
refl 21891
law 21894
subst 21893 392 17 2225 21895
addS 391 5
law 21897
subst 21890 21891 183 21896 21898
mp 21887 21888 21899
intro 21900
mp 21873 21885 21901
intro 21902
mp 21876 21877 21903
intro 21904
mp 21862 2225 21905
intro 21906
+ 658 0
= 21908 386
imp 21909 89
all 21910
imp 21911 89
imp 21912 89
imp 9704 21913
imp 21914 89
spec 21860 0 2225
spec 323 127 2225
mp 9704 2225 21917
* 386 208
+ 21919 0
= 21920 183
spec 21910 208 2225
+ 17233 0
= 21923 1
+ 391 386
= 17080 1
+ 64 1
+ 64 183
= 21927 21928
= 1 648
= 1 183
refl 6
law 21932
subst 21931 6 386 2225 21933
refl 386
law 21935
subst 21930 386 6 21934 21936
+ 58 6
refl 21938
law 21939
subst 21929 6 386 21937 21940
subst 21926 21886 183 21899 21941
mulS 386 1
law 21943
add0 21919
law 21945
subst 21924 21919 21925 21944 21946
subst 21924 21925 183 21942 21947
mp 21921 21922 21948
intro 21949
mp 21912 21918 21950
intro 21951
mp 21915 21916 21952
intro 21953
mp 21862 2225 21954
intro 21955
mp 21864 21907 21956
intro 21957
dne 21958
mp 21862 2225 21959
intro 21960
gen 21961
mp 395 21851 21962
intro 21963
dne 21964
intro 21965
mp 398 2225 16972
intro 21967
dne 21968
mp 390 21966 21969
mp 21845 2225 21970
intro 21971
gen 21972
mp 401 2225 21973
intro 21974
dne 21975
intro 21976
gen 21977
mp 21794 21834 21978
gen 21979
mp 404 21782 21980
intro 21981
imp 13663 371
imp 332 21983
all 21984
imp 21985 375
imp 21986 89
imp 21987 89
imp 332 21988
imp 21989 89
imp 21990 89
all 21991
imp 21992 89
imp 383 21993
all 21994
imp 1248 371
imp 332 21996
all 21997
imp 21998 215
imp 21999 89
imp 22000 89
imp 332 22001
imp 22002 89
imp 22003 89
all 22004
imp 22005 89
ind 383
= 59 183
imp 22008 89
all 22009
imp 22010 89
imp 1248 22011
imp 332 22012
all 22013
imp 117 89
imp 22014 22015
imp 22016 89
imp 22017 89
imp 323 22018
imp 22019 89
spec 22004 208 2225
= 319 0
imp 22022 89
all 22023
imp 22024 89
spec 196 0 2225
spec 3177 1 3178
spec 3176 0 22027
mp 332 22028 2225
mp 1248 22029 2225
mp 22025 22026 22030
intro 22031
dne 22032
intro 22033
intro 22034
gen 22035
mp 22014 2225 22036
mp 117 22037 16610
intro 22038
mp 22017 21815 22039
intro 22040
mp 22020 22021 22041
intro 22042
mp 22006 22007 22043
imp 5851 371
imp 332 22045
all 22046
imp 22047 12772
imp 22048 89
imp 22049 89
imp 332 22050
imp 22051 89
imp 22052 89
all 22053
imp 22054 89
* 5 183
= 319 22056
imp 22057 89
all 22058
imp 22059 89
* 17 386
= 59 22061
imp 22062 89
all 22063
imp 22064 89
imp 13663 22065
imp 332 22066
all 22067
= 128 22056
imp 22069 89
all 22070
imp 22071 89
imp 22072 89
imp 22068 22073
imp 22074 89
imp 22075 89
imp 22060 22076
imp 22077 89
spec 22053 13796 2225
spec 339 1 2225
spec 338 6 22080
mp 332 22081 2225
spec 323 5 2225
mp 10049 22082 22083
mp 22060 2225 22084
imp 21931 89
spec 8130 183 8132
imp 451 503
imp 332 22088
spec 22089 1 2225
mp 332 22090 2225
spec 354 17 8857
spec 224 183 13997
mp 13663 22093 2225
mp 22086 22094 2225
mp 390 22092 22095
mp 367 22091 22096
mp 371 22087 22097
mp 22065 2225 22098
intro 22099
= 64 22056
spec 22063 5 2225
= 6500 22061
subst 1000 1 183 2225 3288
* 1 386
= 391 22105
spec 66 183 2225
spec 22106 5 22107
subst 22103 183 1 22104 22108
mp 22101 22102 22109
intro 22110
mp 22065 2225 22111
intro 22112
mp 22086 22100 22113
intro 22114
dne 22115
intro 22116
intro 22117
gen 22118
mp 22068 2225 22119
= 8 22056
imp 22121 89
all 22122
imp 22123 89
spec 2889 1 2890
spec 3074 13796 22125
mp 136 22126 2225
spec 362 1 2225
spec 361 6 22128
mp 10049 22129 22083
mp 22124 22127 22130
mp 22072 22120 22131
intro 22132
mp 22075 22085 22133
intro 22134
mp 22078 22079 22135
intro 22136
intro 22137
mp 136 2225 2225
intro 22139
intro 22140
mp 376 2225 22141
intro 22142
dne 22143
mp 136 22138 22144
intro 22145
mp 374 2225 2225
intro 22147
intro 22148
mp 376 2225 22149
intro 22150
dne 22151
mp 374 22146 22152
intro 22153
mp 377 2225 2225
intro 22155
intro 22156
mp 379 2225 22157
intro 22158
dne 22159
mp 377 22154 22160
intro 22161
mp 379 2225 2745
intro 22163
dne 22164
mp 332 22162 22165
intro 22166
mp 380 22167 2225
mp 22055 2225 22168
intro 22169
gen 22170
mp 382 2225 22171
intro 22172
dne 22173
intro 22174
gen 22175
mp 21995 22044 22176
gen 22177
mp 385 21982 22178
intro 22179
+ 2915 1
= 22181 69
imp 22182 89
all 22183
imp 22184 89
= 25 2915
imp 22186 89
all 22187
imp 22188 89
= 2894 5
imp 22190 89
all 22191
imp 22192 89
imp 22193 136
imp 2902 22194
spec 3075 3770 3076
spec 22195 59 22196
= 5 3770
spec 3104 3770 3105
= 1 2915
refl 3770
law 22201
subst 22200 3770 5 5294 22202
mp 22198 22199 22203
mp 22189 22197 22204
= 2894 163
imp 22206 89
all 22207
imp 22208 89
imp 332 22209
imp 2958 22210
= 162 1394
imp 22212 89
all 22213
imp 22214 89
imp 123 22215
imp 2962 22216
all 22217
spec 12766 5 12767
spec 22218 51 22219
spec 22211 1 22220
mp 3139 22221 3185
mp 332 22222 2225
mp 22185 22205 22223
intro 22224
gen 22225
gen 22226
mp 363 22180 22227
intro 22228
+ 3439 1
= 22230 4127
imp 22231 89
all 22232
imp 22233 89
= 5602 18
imp 22235 89
all 22236
imp 22237 89
imp 22238 3072
all 22239
spec 181 5 2225
spec 22240 1 22241
spec 179 51 22242
= 184 4127
imp 22244 89
all 22245
imp 22246 89
= 22230 183
imp 22248 89
all 22249
imp 22250 89
+ 3444 1
= 22252 386
imp 22253 89
all 22254
imp 22255 89
= 22252 5
imp 22257 89
all 22258
imp 22259 89
imp 7708 22260
imp 22256 22261
+ 5589 1
= 22263 17
imp 22264 89
all 22265
imp 22266 89
= 22263 5
imp 22268 89
all 22269
imp 22270 89
imp 123 22271
imp 22267 22272
all 22273
spec 140 4127 2225
spec 22274 6 22275
spec 22262 12326 22276
= 4127 6
imp 4132 22260
spec 125 4127 2225
spec 22279 6 22280
subst 21931 6 4122 4147 21933
subst 4132 4122 6 22282 4130
mp 22278 22281 22283
mp 22251 22277 22284
= 7 4127
imp 22286 89
all 22287
imp 22288 89
spec 12603 12326 12604
mp 188 22290 2225
= 208 12326
spec 13111 12326 13112
subst 13118 12326 319 13117 13131
subst 13110 319 12326 22294 13140
mp 22292 22293 22295
mp 22289 22291 22296
mp 22247 22285 22297
mp 22234 22243 22298
intro 22299
gen 22300
gen 22301
mp 356 22229 22302
intro 22303
= 1396 436
imp 22305 89
all 22306
imp 22307 89
* 127 64
= 22309 69
spec 22306 64 2225
* 142 8112
= 22312 1
* 341 5
* 1394 17
= 22315 6500
refl 22314
law 22317
subst 22316 341 17 2225 22318
= 1 22315
spec 5488 5 5494
subst 22320 22314 22309 22321 22318
subst 22313 22314 69 22319 22322
mp 22310 22311 22323
intro 22324
mp 22308 2225 22325
intro 22326
gen 22327
mp 344 2225 22328
intro 22329
dne 22330
intro 22331
gen 22332
gen 22333
gen 22334
mp 353 22304 22335
intro 22336
+ 1054 1
= 22338 69
imp 22339 89
all 22340
imp 22341 89
= 22338 5
imp 22343 89
all 22344
imp 22345 89
imp 22346 332
imp 1058 22347
spec 3177 1054 3178
spec 22348 59 22349
= 51 1054
imp 3027 332
spec 125 51 2225
spec 22352 1054 22353
mp 22351 22354 13916
mp 1058 22350 22355
= 22338 163
imp 22357 89
all 22358
imp 22359 89
imp 332 22360
imp 580 22361
= 3080 1394
imp 22363 89
all 22364
imp 22365 89
imp 123 22366
imp 447 22367
all 22368
spec 3164 5 3165
spec 22369 51 22370
spec 22362 1 22371
mp 328 22372 2225
mp 332 22373 2225
mp 22342 22356 22374
intro 22375
intro 22376
gen 22377
gen 22378
mp 340 22337 22379
intro 22380
gen 10055
mp 324 22381 22382
intro 22383
= 51 255
imp 22385 89
all 22386
imp 22387 89
imp 22388 89
imp 253 22389
imp 22390 89
= 51 274
imp 22392 89
all 22393
imp 22394 89
imp 22395 89
imp 272 22396
imp 22397 89
s 3471
+ 22399 1
= 22400 288
imp 22401 89
all 22402
imp 22403 89
+ 293 3471
= 51 22405
imp 22406 89
all 22407
imp 22408 89
imp 22409 89
imp 22404 22410
imp 22411 89
imp 22398 22412
imp 266 22413
all 22414
all 22415
imp 22391 89
imp 22416 22417
imp 22418 89
imp 22419 89
imp 22391 22420
imp 22421 89
imp 22422 89
all 22423
imp 22424 89
spec 315 51 2225
s 1054
= 247 22427
imp 22428 89
all 22429
imp 22430 89
* 1 22427
+ 22432 51
= 51 22433
imp 22434 89
all 22435
imp 22436 89
imp 22437 89
imp 22431 22438
imp 22439 89
* 183 51
s 22441
= 7 22442
imp 22443 89
all 22444
imp 22445 89
* 1 22442
+ 22447 5
= 51 22448
imp 22449 89
all 22450
imp 22451 89
imp 22452 89
imp 22446 22453
imp 22454 89
+ 13287 1
* 286 51
s 22457
= 22456 22458
imp 22459 89
all 22460
imp 22461 89
* 1 22458
+ 22463 1866
= 51 22464
imp 22465 89
all 22466
imp 22467 89
imp 22468 89
imp 22462 22469
imp 22470 89
imp 22455 22471
imp 266 22472
all 22473
all 22474
imp 22440 89
imp 22475 22476
imp 22477 89
imp 22478 89
imp 22440 22479
imp 22480 89
spec 22423 51 2225
= 12206 22427
spec 22429 0 2225
= 1 22427
= 22427 1
= 22427 208
refl 22427
law 22488
subst 22487 1054 51 12257 22489
subst 22486 246 3765 3809 22490
subst 22485 22427 3765 22491 22489
subst 12209 3765 22427 22492 12221
mp 22483 22484 22493
intro 22494
mp 22431 2225 22495
* 0 22427
+ 22497 51
= 51 22498
spec 22435 0 2225
= 1 22498
= 22498 1
+ 0 51
spec 3 51 2225
= 22498 12326
= 22497 1
* 0 3765
spec 49 3765 2225
= 22497 48
refl 22497
law 22510
subst 22509 22427 3765 22491 22511
subst 22506 22507 0 22508 22512
refl 22498
law 22514
subst 22505 22497 0 22513 22515
subst 22502 22503 51 22504 22516
subst 22501 22498 51 22517 22515
mp 22499 22500 22518
intro 22519
mp 22437 22496 22520
intro 22521
mp 22440 2225 22522
mp 22475 2225 16047
mp 22440 22524 22522
intro 22525
mp 22478 22523 22526
intro 22527
mp 22481 22482 22528
intro 22529
mp 22425 22426 22530
intro 22531
gen 22532
mp 318 22384 22533
intro 22534
= 236 235
= 235 6213
imp 22537 8904
imp 12741 22538
= 6213 236
imp 22540 1505
imp 3072 22541
all 22542
spec 241 5 2225
spec 22543 17 22544
spec 22539 1 22545
mp 462 22546 12776
* 127 6
= 1 22548
refl 235
law 22550
subst 22549 235 236 2225 22551
mp 22536 22547 22552
subst 1203 5 17 22553 3906
mp 37 2225 22554
intro 22555
= 6213 235
imp 22557 7401
imp 147 22558
* 142 208
= 22560 236
imp 22561 9518
imp 2882 22562
all 22563
spec 241 17 2225
spec 22564 5 22565
spec 22559 1 22566
mp 132 22567 2225
mp 237 22568 2225
mp 37 2225 22569
intro 22570
mp 12771 22556 22571
intro 22572
dne 22573
intro 22574
gen 22575
gen 22576
gen 22577
mp 245 22535 22578
intro 22579
= 13796 0
= 142 143
= 1 13447
refl 3449
law 22584
subst 22583 3449 127 9250 22585
subst 22582 0 1 10027 22586
subst 2288 128 17 2225 22587
intro 22588
= 21927 0
= 18569 0
imp 22591 206
spec 233 64 2225
spec 22592 1 22593
+ 8112 5
= 22595 1
= 1 22056
mulS 1 5
law 22598
refl 13796
law 22600
subst 22597 13796 21927 22599 22601
subst 22596 13796 0 2225 22602
mp 22590 22594 22603
mp 206 22589 22604
intro 22605
+ 22548 13796
+ 22548 0
= 22607 22608
+ 1 22056
= 22610 12216
= 22056 0
imp 22611 22612
+ 1 22061
= 22614 13
= 22061 5
imp 22615 22616
all 22617
spec 46 13796 2225
spec 22618 0 22619
spec 22613 22548 22620
* 142 183
+ 22622 22056
= 22623 1
* 128 6
* 5601 183
= 22626 1
* 17 6
= 3215 1
+ 22622 0
= 1 22630
add0 22548
law 22632
refl 22608
law 22634
subst 22631 22608 22548 22633 22635
= 1 22622
refl 22548
law 22638
subst 22637 22548 22628 2225 22639
subst 22629 22548 22608 22636 22640
* 1 183
= 22626 22642
refl 22625
law 22644
subst 22643 128 17 2225 22645
subst 22627 22628 22608 22641 22646
+ 1866 127
+ 64 22648
+ 1 22649
= 1 22626
* 3440 4122
+ 5 142
* 22653 3400
= 22654 1
+ 1 64
+ 22656 22648
+ 20555 1
+ 5 18569
= 22658 22659
spec 22 64 17902
spec 22660 22648 22661
* 1 4122
* 127 4122
+ 22663 22664
* 5 3400
* 142 3400
+ 22666 22667
= 22668 1
+ 22656 22664
+ 20555 22667
= 22671 22658
= 22667 1
+ 127 1866
spec 3406 1866 3407
+ 2893 163
+ 2903 161
= 22677 1
+ 127 163
+ 142 161
= 22680 143
refl 22679
law 22682
subst 22681 163 1866 6531 22683
= 22677 13430
refl 22676
law 22686
subst 22685 2893 127 3420 22687
subst 22678 22679 22674 22684 22688
spec 3427 5 3433
subst 22673 22676 22674 22689 22690
subst 22673 22674 22648 22675 22691
refl 22670
law 22693
subst 22672 22664 22648 22692 22694
+ 1 22667
= 22668 22696
= 22666 1
+ 52 64
+ 3770 8112
+ 1 8112
= 22700 22701
refl 22699
law 22703
subst 22702 52 1 3776 22704
spec 3788 5 3790
subst 22698 22699 22656 22705 22706
refl 22665
law 22708
subst 22697 22663 22656 22707 22709
subst 22669 22670 22657 22695 22710
* 22653 1
+ 59 1396
= 22712 22713
spec 79 127 18023
spec 22714 4122 22715
subst 22655 22665 22657 22711 22716
subst 22655 22657 22650 22662 22717
* 3440 6
* 22653 183
= 22720 22712
refl 22719
law 22722
subst 22721 6 4122 4147 22723
spec 3406 1 3407
subst 22643 128 3440 22725 22645
subst 22627 22719 22652 22724 22726
subst 22627 22652 22650 22718 22727
subst 22651 22625 22650 22728 22645
+ 22648 22656
+ 1626 142
+ 22731 20555
= 22732 1
+ 64 127
+ 1 22734
+ 1866 22735
+ 8112 142
+ 5 22737
+ 1626 22738
= 22739 1
+ 1866 22734
+ 1 22741
+ 1626 22737
+ 5 22743
= 22744 8
+ 1626 18569
+ 8112 13276
= 22746 22747
spec 20723 64 20724
spec 22748 127 22749
refl 22742
law 22751
subst 22745 22741 22649 22750 22752
spec 20723 1 20724
spec 19798 22734 22754
subst 22740 22742 22650 22753 22755
+ 127 22656
+ 1866 22757
+ 142 20555
+ 1626 22759
= 22760 13276
= 22759 1
+ 127 64
+ 1 22763
+ 142 8112
+ 5 22765
= 22766 8
spec 3406 64 3407
refl 22764
law 22769
subst 22767 22763 22734 22768 22770
spec 5584 64 18344
subst 22762 22764 22735 22771 22772
refl 22758
law 22774
subst 22761 22757 22735 22773 22775
+ 22731 1
+ 1626 143
= 22777 22778
+ 884 5
+ 22780 1
= 22781 20719
all 22782
spec 23 1866 2225
spec 22783 127 22784
spec 22779 22656 22785
subst 22733 22758 22736 22776 22786
subst 22733 22736 22650 22756 22787
+ 22648 13796
+ 22731 22056
= 22790 22777
= 22056 1
= 22056 59
subst 22793 6 4122 4147 22601
subst 22792 22663 22656 22707 22794
refl 22789
law 22796
subst 22791 13796 22656 22795 22797
= 22623 22610
= 22622 1
= 22622 1396
subst 22801 6 4122 4147 22639
subst 22800 22664 22648 22692 22802
refl 22607
law 22804
subst 22799 22548 22648 22803 22805
subst 22624 22789 22730 22798 22806
subst 22624 22730 22650 22788 22807
subst 22624 22650 22625 22729 22808
subst 22624 22625 22608 22647 22809
mp 22609 22621 22810
mp 22581 22606 22811
mp 7401 2225 22812
intro 22813
gen 22814
mp 131 2225 22815
intro 22816
dne 22817
intro 22818
intro 22819
gen 22820
gen 22821
gen 22822
mp 242 22580 22823
intro 22824
+ 5 208
= 22826 0
= 208 0
imp 22827 22828
imp 232 22829
all 22830
= 12216 0
imp 22832 10008
ind 232
mp 22833 22834 10023
= 9 0
nz 8
law 22837
s 18
= 22839 1
+ 17 6
= 1 22841
addS 5 1
law 22843
refl 22826
law 22845
subst 22842 22826 9 22844 22846
subst 22840 22826 0 2225 22847
mp 22836 22838 22848
intro 22849
dne 22850
intro 22851
intro 22852
gen 22853
mp 22831 22835 22854
gen 22855
mp 234 22825 22856
intro 22857
spec 7721 1 7722
spec 8870 5 22859
spec 14963 1 14964
mp 123 22861 2225
mp 202 22862 2225
mp 201 22860 22863
mp 219 22864 2225
mp 13024 13025 22865
intro 22866
dne 22867
intro 22868
intro 22869
gen 22870
gen 22871
mp 230 22858 22872
intro 22873
mp 207 21680 2225
spec 1134 1 2225
+ 648 5
= 22877 1
= 1 148
refl 150
law 22880
subst 22879 150 17 2225 22881
subst 1276 17 150 22882 3040
= 22877 143
+ 51 3440
+ 127 208
+ 142 6
= 1 22887
= 22887 1
+ 142 4122
= 22890 1
+ 51 5601
= 22892 319
refl 5580
law 22894
subst 22893 128 3440 22725 22895
+ 142 319
+ 51 143
= 22897 22898
spec 18336 51 18337
spec 22899 1 22900
subst 22891 5580 22885 22896 22901
= 22887 143
refl 22886
law 22904
subst 22903 208 319 13140 22905
subst 22889 5579 22885 22902 22906
subst 22888 22886 22885 22907 22905
+ 3402 1
+ 5577 5
= 22910 1
+ 5577 1
= 22912 22898
spec 12243 127 12244
spec 22913 1 22914
subst 22911 5580 22885 22896 22915
= 22877 13
refl 752
law 22918
subst 22917 386 3402 13459 22919
subst 22878 22909 22885 22916 22920
subst 22878 22885 22886 22908 22921
subst 22884 208 5 11835 22922
subst 22878 150 17 22883 22923
mp 8865 22876 22924
intro 22925
mp 1136 2225 22926
intro 22927
gen 22928
mp 211 22875 22929
intro 22930
dne 22931
mp 8868 2225 22932
intro 22933
= 127 128
subst 22935 0 1 10027 5313
subst 1916 25 5 2225 22936
mp 37 2225 22937
intro 22938
dne 22939
mp 8868 2225 22940
intro 22941
mp 207 22934 22942
intro 22943
dne 22944
mp 8868 2225 22945
intro 22946
gen 22947
mp 122 2225 22948
intro 22949
dne 22950
intro 22951
intro 22952
gen 22953
gen 22954
mp 226 22874 22955
intro 22956
= 8 183
imp 22958 89
all 22959
imp 22960 89
imp 1062 22961
all 22962
imp 221 22963
all 22964
imp 112 89
imp 22966 1248
all 22967
ind 221
mp 112 2225 3282
intro 22970
dne 22971
intro 22972
gen 22973
mp 22968 22969 22974
spec 189 17 6623
spec 12773 1 2225
imp 722 9728
spec 190 17 2225
spec 22978 1 22979
mp 136 22980 2225
subst 7718 208 5 11835 22981
mp 8868 2225 22982
intro 22983
mp 375 22977 22984
mp 367 22976 22985
subst 5851 208 5 11835 22986
mp 8777 2225 22987
intro 22988
gen 22989
mp 211 22875 22990
intro 22991
dne 22992
mp 22961 2225 22993
intro 22994
spec 112 6 2225
subst 13663 0 1 10027 22996
mp 22961 2225 22997
intro 22998
mp 207 22995 22999
intro 23000
dne 23001
intro 23002
gen 23003
intro 23004
gen 23005
mp 22965 22975 23006
mp 222 22957 23007
intro 23008
imp 22828 89
= 6 208
imp 23011 89
all 23012
imp 23013 89
imp 23010 23014
imp 213 23015
all 23016
imp 10008 89
= 0 208
imp 23019 89
all 23020
imp 23021 89
imp 23018 23022
ind 213
mp 10008 2225 2697
intro 23025
dne 23026
intro 23027
mp 23023 23024 23028
= 208 208
spec 23012 1 2225
refl 208
law 23032
mp 23030 23031 23033
intro 23034
intro 23035
intro 23036
gen 23037
mp 23017 23029 23038
mp 214 23009 23039
intro 23040
mp 201 22860 2225
spec 124 5 3285
subst 1203 5 1 2225 3906
mp 1000 23043 23044
mp 219 23042 23045
mp 13024 13025 23046
intro 23047
intro 23048
gen 23049
gen 23050
mp 205 23041 23051
intro 23052
nz 1
law 23054
= 22826 4133
+ 1 6
= 23057 12216
= 6 0
imp 23058 23059
+ 1 183
= 23061 13
= 183 5
imp 23062 23063
all 23064
spec 46 208 2225
spec 23065 0 23066
spec 23060 5 23067
= 22841 1
= 1 3447
refl 4133
law 23071
subst 23070 4133 5 4137 23072
subst 20314 5 4133 23073 2225
+ 17 4122
= 23075 1
+ 17 319
= 23077 20323
spec 18180 51 18181
spec 23078 1 23079
subst 23076 12241 20311 20321 23080
= 22841 25
subst 23082 208 319 13140 22846
subst 23069 19324 20311 23081 23083
subst 23069 20311 7 20333 23084
subst 23069 7 4133 23074 23085
mp 23056 23068 23086
mp 22828 23055 23087
mp 89 2225 23088
intro 23089
gen 23090
mp 194 2225 23091
intro 23092
dne 23093
intro 23094
gen 23095
mp 197 23053 23096
intro 23097
spec 9750 1 2225
+ 386 5
= 23100 208
= 1 150
refl 25
law 23103
subst 23102 25 5 2225 23104
subst 1203 5 25 23105 3906
= 23100 1
+ 51 42
s 25
s 150
= 1 23110
= 23110 1
+ 42 51
+ 10883 51
= 23114 1
+ 1 3400
spec 19325 17 19327
+ 1 3439
+ 5 3444
= 23119 8
refl 23118
law 23121
subst 23120 3439 3400 3443 23122
+ 10883 1
= 23124 18178
spec 22 17 17902
spec 23125 51 23126
subst 23115 23118 23116 23123 23127
subst 23115 23116 23108 23117 23128
s 42
= 1 23114
+ 42 0
s 23132
+ 10883 0
s 23134
= 23135 208
add0 42
law 23137
refl 23133
law 23139
subst 23136 23132 42 23138 23140
addS 42 0
law 23142
subst 23115 23133 23130 23141 23143
refl 23113
law 23145
subst 23131 23113 23130 23144 23146
= 23110 208
refl 23109
law 23149
subst 23148 25 42 10918 23150
subst 23112 23130 23113 23147 23151
subst 23112 23113 23108 23129 23152
subst 23111 23109 23108 23153 23150
+ 3402 5
= 23155 1
+ 51 150
= 23157 319
refl 20323
law 23159
subst 23158 25 42 10918 23160
= 22909 5580
spec 12243 17 12244
spec 23162 1 23163
subst 23156 20323 23108 23161 23164
= 23100 13
refl 184
law 23167
subst 23166 183 3400 3463 23168
subst 23107 20322 23108 23165 23169
subst 23107 23108 23109 23154 23170
subst 23101 25 5 23106 23171
mp 185 23099 23172
intro 23173
mp 9752 2225 23174
intro 23175
gen 23176
mp 122 2225 23177
intro 23178
dne 23179
intro 23180
gen 23181
gen 23182
mp 191 23098 23183
intro 23184
spec 145 1 2225
+ 128 5
= 23187 18
= 5602 128
= 5601 127
imp 23189 23190
= 15506 8
= 15505 5
imp 23192 23193
all 23194
spec 40 128 2225
spec 23195 17 23196
spec 23191 5 23197
+ 5601 17
= 23199 1
+ 1 10883
+ 148 5
= 1 23202
= 23202 1
+ 5538 5
= 23205 1
+ 5 3440
spec 32 127 18196
+ 17 5601
= 23209 25
refl 18178
law 23211
subst 23210 128 3440 22725 23212
+ 5538 1
+ 17 143
= 23214 23215
spec 17860 127 17861
spec 23216 1 23217
subst 23206 18178 23207 23213 23218
subst 23206 23207 23201 23208 23219
= 23202 13
refl 174
law 23222
subst 23221 150 10883 11200 23223
subst 23204 23124 23201 23220 23224
subst 23203 174 23201 23225 23223
+ 3440 5
+ 22653 17
= 23228 1
+ 1 150
+ 5 148
= 23231 8
refl 23230
law 23233
subst 23232 150 10883 11200 23234
+ 22653 1
= 23236 5583
spec 22 127 17902
spec 23237 5 23238
subst 23229 23230 23201 23235 23239
= 23199 42
refl 23187
law 23242
subst 23241 128 3440 22725 23243
subst 23200 23227 23201 23240 23244
subst 23200 23201 174 23226 23245
subst 23200 174 18 2225 23246
mp 23188 23198 23247
mp 129 23186 23248
intro 23249
mp 147 2225 23250
intro 23251
gen 23252
mp 177 2225 23253
intro 23254
dne 23255
intro 23256
gen 23257
gen 23258
gen 23259
mp 182 23185 23260
intro 23261
= 13359 161
imp 23263 89
all 23264
imp 23265 89
= 13371 1970
imp 23267 89
all 23268
imp 23269 89
+ 1866 1396
+ 1970 23271
= 23272 161
spec 23268 23271 2225
+ 1626 64
+ 5392 23275
= 23276 1788
= 1 17750
refl 562
law 23279
subst 23278 562 142 2225 23280
subst 2579 142 562 23281 2689
* 17750 5
+ 1626 23283
+ 5392 23284
* 17750 1
= 23285 23286
= 1 5601
refl 128
law 23289
subst 23288 128 17 2225 23290
subst 1276 17 128 23291 3040
= 23285 1
+ 1866 884
+ 3318 23294
+ 64 23295
* 562 128
* 17750 5601
= 1 23298
= 23298 1
+ 5 282
* 23301 3440
+ 17 599
* 23303 22653
= 23304 1
+ 64 1866
+ 3318 884
+ 23306 23307
+ 8112 1626
+ 949 7171
+ 23309 23310
= 23311 1
+ 1866 23307
+ 64 23313
+ 1626 23310
+ 8112 23315
= 23316 18569
+ 1626 17830
+ 949 13276
= 23318 23319
spec 20723 3318 20724
spec 23320 884 23321
refl 23314
law 23323
subst 23317 23313 23295 23322 23324
+ 23309 1
= 23326 22747
spec 18678 1866 18679
spec 23327 23307 23328
subst 23312 23314 23296 23325 23329
* 5 3440
* 282 3440
+ 23331 23332
* 17 22653
* 599 22653
+ 23334 23335
= 23336 1
+ 23306 23332
+ 23309 23335
= 23339 23326
= 23335 1
+ 1363 1970
+ 3661 5392
= 23343 1
+ 3318 1970
+ 949 5392
= 23346 17830
spec 18405 127 18406
refl 23345
law 23349
subst 23347 1970 884 23348 23350
+ 1 5392
= 23343 23352
refl 23342
law 23354
subst 23353 1363 3318 18407 23355
subst 23344 23345 23307 23351 23356
* 599 8
+ 3661 7000
= 23358 23359
spec 11642 1 11643
spec 23360 127 23361
subst 23341 23342 23307 23357 23362
refl 23338
law 23364
subst 23340 23332 23307 23363 23365
+ 1 23335
= 23336 23367
= 23334 1
+ 59 1866
+ 69 1626
= 23371 13277
refl 23370
law 23373
subst 23372 59 64 8030 23374
spec 17967 1 17968
spec 72 127 23376
subst 23369 23370 23306 23375 23377
refl 23333
law 23379
subst 23368 23331 23306 23378 23380
subst 23337 23338 23308 23366 23381
* 23303 1
+ 70 7000
= 23383 23384
* 150 1
+ 341 59
= 23386 23387
all 23388
spec 80 5 2225
spec 23389 282 23390
spec 23385 3440 23391
subst 23305 23333 23308 23382 23392
subst 23305 23308 23296 23330 23393
* 23301 128
* 23303 5601
= 23396 23383
refl 23395
law 23398
subst 23397 128 3440 22725 23399
* 1 5601
= 23298 23401
spec 10985 5 10986
refl 23297
law 23404
subst 23402 562 23301 23403 23405
subst 23300 23395 23302 23400 23406
subst 23300 23302 23296 23394 23407
subst 23299 23297 23296 23408 23405
+ 3318 1866
+ 64 23410
+ 884 23411
+ 949 1626
+ 8112 23413
+ 7171 23414
= 23415 1
+ 884 23410
+ 64 23417
+ 7171 23413
+ 8112 23419
= 23420 18569
= 23419 1
+ 884 1866
+ 3318 23423
+ 7171 1626
+ 949 23425
= 23426 17830
+ 7171 1
+ 1 7171
= 23428 23429
spec 15 884 2225
spec 23430 1866 23431
refl 23424
law 23433
subst 23427 23423 23294 23432 23434
+ 7171 17830
+ 949 23428
= 23436 23437
+ 8397 8
+ 8397 1
+ 5 23440
= 23439 23441
all 23442
spec 34 884 2225
spec 23443 3318 23444
spec 23438 1866 23445
subst 23422 23424 23295 23435 23446
refl 23418
law 23448
subst 23421 23417 23295 23447 23449
+ 7171 18569
+ 8112 23428
= 23451 23452
spec 23443 64 23444
spec 23453 23410 23454
subst 23416 23418 23296 23450 23455
* 562 1
+ 1866 23457
+ 884 23458
+ 7171 23284
= 23460 23428
= 23284 1
+ 64 3318
+ 1866 23463
+ 8112 949
+ 1626 23465
= 23466 1
+ 1866 3318
+ 64 23468
+ 1626 949
+ 8112 23470
= 23471 18569
spec 13278 3318 13279
refl 23469
law 23474
subst 23472 23468 23410 23473 23475
spec 22748 3318 22749
subst 23467 23469 23411 23476 23477
= 23284 13276
= 23283 1
* 23301 1
* 23303 5
= 23482 1
+ 59 1363
+ 69 3661
= 23485 1
+ 64 1363
+ 8112 3661
= 23488 18569
refl 23487
law 23490
subst 23489 1363 3318 18407 23491
= 23485 11611
refl 23484
law 23494
subst 23493 59 64 8030 23495
subst 23486 23487 23463 23492 23496
spec 23385 1 23391
subst 23483 23484 23463 23497 23498
= 23283 64
refl 23457
law 23501
subst 23500 562 23301 23403 23502
subst 23480 23481 23463 23499 23503
refl 23458
law 23505
subst 23479 23457 23463 23504 23506
subst 23462 23464 23411 23478 23507
refl 23459
law 23509
subst 23461 23458 23411 23508 23510
+ 1 23284
= 23285 23512
+ 1970 23458
refl 23514
law 23515
subst 23513 1970 884 23348 23516
subst 23293 23459 23412 23511 23517
subst 23293 23412 23296 23456 23518
subst 23293 23296 23297 23409 23519
subst 23287 128 17 23292 23520
subst 23277 562 142 23282 23521
mp 23273 23274 23522
intro 23523
mp 23270 2225 23524
intro 23525
gen 23526
mp 131 2225 23527
intro 23528
dne 23529
mp 23266 2225 23530
intro 23531
gen 23532
mp 146 2225 23533
intro 23534
dne 23535
intro 23536
intro 23537
gen 23538
gen 23539
gen 23540
gen 23541
mp 173 23262 23542
intro 23543
+ 5535 1
= 23545 148
imp 23546 89
all 23547
imp 23548 89
+ 1973 1
= 23550 5535
imp 23551 89
all 23552
imp 23553 89
+ 5535 8
= 23555 148
spec 23552 8 2225
+ 1973 18
= 23558 3440
+ 17750 1
= 23558 23560
= 23558 1
+ 5 5574
+ 1 23563
+ 562 128
+ 17750 5601
= 1 23566
= 23566 1
+ 23301 3440
+ 23303 22653
= 23570 1
+ 1 5574
+ 5 23572
spec 32 5574 18196
+ 282 3440
+ 5 23575
+ 599 22653
+ 17 23577
= 23578 25
= 23577 1
+ 1 5535
+ 5 1973
= 23582 8
spec 10985 127 10986
refl 23581
law 23585
subst 23583 5535 5574 23584 23586
+ 606 8
+ 5 3669
= 23588 23589
all 23590
spec 34 282 2225
spec 23591 1 23592
spec 5561 127 23593
subst 23580 23581 23572 23587 23594
refl 23576
law 23596
subst 23579 23575 23572 23595 23597
+ 23303 1
+ 17 2982
= 23599 23600
spec 17860 282 17861
spec 23601 3440 23602
subst 23571 23576 23573 23598 23603
subst 23571 23573 23564 23574 23604
+ 23301 128
+ 23303 5601
= 23607 23599
refl 23606
law 23609
subst 23608 128 3440 22725 23610
+ 1 5601
= 23566 23612
refl 23565
law 23614
subst 23613 562 23301 23403 23615
subst 23568 23606 23569 23611 23616
subst 23568 23569 23564 23605 23617
subst 23567 23565 23564 23618 23615
+ 5574 13
+ 142 599
+ 23621 11318
= 23622 1
+ 1 23301
+ 127 23624
+ 5 23303
+ 142 23626
= 23627 1
+ 127 23301
+ 1 23629
+ 142 23303
+ 5 23631
= 23632 8
+ 142 25
= 23634 23215
spec 18336 5 18337
spec 23635 282 23636
refl 23630
law 23638
subst 23633 23629 23563 23637 23639
spec 5584 23301 18344
subst 23628 23630 23564 23640 23641
+ 282 13
+ 127 23643
+ 599 11318
+ 142 23645
= 23646 143
= 23645 1
+ 1 562
+ 5 17750
= 23650 8
refl 23649
law 23652
subst 23651 562 23301 23403 23653
spec 5561 5 23593
subst 23648 23649 23624 23654 23655
refl 23644
law 23657
subst 23647 23643 23624 23656 23658
+ 23621 1
+ 142 2982
= 23660 23661
= 11386 18333
all 23663
spec 23 127 2225
spec 23664 282 23665
spec 23662 13 23666
subst 23623 23644 23625 23659 23667
subst 23623 23625 23564 23642 23668
+ 5574 8
+ 23621 18
= 23671 23660
refl 23670
law 23673
subst 23672 8 13 11340 23674
+ 1 18
= 23558 23676
refl 23555
law 23678
subst 23677 5535 5574 23584 23679
subst 23562 23670 23620 23675 23680
subst 23562 23620 23564 23669 23681
subst 23562 23564 23565 23619 23682
subst 23561 128 17 23292 23683
subst 23559 562 142 23282 23684
mp 23556 23557 23685
intro 23686
mp 23554 2225 23687
intro 23688
gen 23689
mp 131 2225 23690
intro 23691
dne 23692
mp 23549 2225 23693
intro 23694
gen 23695
mp 146 2225 23696
intro 23697
dne 23698
intro 23699
intro 23700
gen 23701
gen 23702
gen 23703
gen 23704
mp 160 23544 23705
intro 23706
= 5582 17
spec 4567 8 2225
+ 282 18
= 23710 1
= 23710 13
= 1 15505
subst 23713 5601 127 2225 15631
subst 2307 127 5601 23714 4428
+ 1 22653
+ 15505 5
= 1 23717
= 23717 1
+ 15806 5
= 23720 1
+ 5 3391
spec 32 142 18196
+ 17 562
= 23724 25
spec 5550 1 5551
refl 5583
law 23727
subst 23725 143 3391 23726 23728
+ 15806 1
+ 17 2878
= 23730 23731
spec 17860 142 17861
spec 23732 1 23733
subst 23721 5583 23722 23729 23734
subst 23721 23722 23716 23723 23735
= 23717 13
spec 5550 5 5551
refl 5602
law 23739
subst 23737 5601 22653 23738 23740
subst 23719 23236 23716 23736 23741
subst 23718 5602 23716 23742 23740
+ 142 13
+ 282 11318
= 23745 1
+ 5 15505
= 23747 8
refl 23612
law 23749
subst 23748 5601 22653 23738 23750
spec 5562 1 5563
spec 18335 5 23752
subst 23746 23612 23716 23751 23753
= 23710 2878
refl 5582
law 23756
subst 23755 8 13 11340 23757
subst 23711 23744 23716 23754 23758
subst 23711 23716 5602 23743 23759
subst 23712 5601 127 23715 23760
subst 23711 128 17 23292 23761
mp 23708 23709 23762
intro 23763
mp 4569 2225 23764
intro 23765
gen 23766
mp 131 2225 23767
intro 23768
dne 23769
mp 3072 2225 23770
intro 23771
gen 23772
mp 131 2225 23773
intro 23774
dne 23775
intro 23776
intro 23777
gen 23778
gen 23779
gen 23780
mp 141 23707 23781
intro 23782
= 4133 1
spec 121 0 2225
= 3447 1
subst 23786 5 1 2225 4137
mp 23784 23785 23787
intro 23788
intro 23789
gen 23790
gen 23791
mp 126 23783 23792
intro 23793
= 12326 208
spec 115 51 2225
= 1 6
subst 23797 208 319 13140 23033
subst 13119 319 208 23798 13117
mp 23795 23796 23799
intro 23800
gen 23801
mp 118 23794 23802
intro 23803
spec 110 1 2225
mp 3 23805 9448
intro 23806
gen 23807
mp 113 23804 23808
intro 23809
= 12216 1
spec 105 0 2225
mp 23811 23812 13123
intro 23813
gen 23814
mp 108 23810 23815
intro 23816
* 1 0
= 23818 0
spec 100 0 2225
mul0 1
law 23821
mp 23819 23820 23822
intro 23823
gen 23824
mp 103 23817 23825
intro 23826
spec 95 1 2225
mp 56 23828 4184
intro 23829
gen 23830
mp 98 23827 23831
intro 23832
spec 90 51 2225
mp 53 23834 3776
intro 23835
gen 23836
mp 93 23833 23837
intro 23838
* 69 208
* 17 236
= 23840 23841
imp 84 23842
all 23843
* 59 0
* 5 23818
= 23845 23846
ind 84
* 69 0
= 23849 1
= 3225 70
= 1 3263
refl 23818
law 23853
subst 23852 23818 0 23822 23854
refl 3263
law 23856
subst 23851 0 23818 23855 23857
= 1 3225
subst 23859 3263 0 3273 23857
subst 2618 3263 23846 23858 23860
mul0 59
law 23862
subst 23850 0 23846 23861 23863
mp 23847 23848 23864
* 436 6
= 23866 1
+ 82 69
* 436 5
+ 23869 436
= 23870 1
+ 83 69
+ 20938 436
= 23873 1
+ 59 5
* 17 23875
+ 69 17
* 127 23877
= 23878 341
= 1 22628
mulS 5 1
law 23881
refl 236
law 23883
subst 23880 236 23875 23882 23884
refl 23876
law 23886
subst 23879 23875 236 23885 23887
= 1 23878
* 127 1261
+ 20938 341
= 23890 23891
spec 18742 59 18743
spec 23892 5 23893
subst 23889 23876 23872 23894 23887
subst 23874 23876 23841 23888 23895
= 23870 20127
refl 23868
law 23898
subst 23897 82 83 2225 23899
subst 23871 23872 23841 23896 23900
mulS 69 1
law 23902
subst 23867 23868 23841 23901 23903
intro 23904
gen 23905
mp 23844 23865 23906
gen 23907
gen 23908
mp 87 23839 23909
intro 23910
* 11350 5
= 23912 1
* 1 18
* 5 11350
= 23915 1
+ 6500 64
+ 1866 8112
= 23918 1
+ 70 64
+ 163 8112
= 23921 9200
spec 66 1 2225
spec 65 5 23923
refl 23920
law 23925
subst 23922 64 59 23924 23926
= 23918 22701
spec 65 17 23923
refl 23917
law 23930
subst 23928 6500 70 23929 23931
subst 23919 23920 77 23927 23932
* 5 128
+ 1866 59
= 23934 23935
spec 73 17 3789
spec 23936 5 23937
subst 23916 23917 77 23933 23938
* 11350 1
* 1 11350
= 23940 23941
spec 66 18 2225
spec 23942 1 23943
subst 23913 23914 77 23939 23944
gen 23945
gen 23946
gen 23947
mp 81 23911 23948
intro 23949
* 17 22826
+ 69 235
= 23951 23952
imp 72 23953
all 23954
* 5 12216
+ 59 3263
= 23956 23957
ind 72
* 17 4133
= 23960 1
= 69 1
+ 59 0
+ 69 0
= 23964 1261
refl 23963
law 23966
subst 23965 0 3263 23860 23967
= 1 23964
add0 59
law 23970
subst 23969 23963 59 23971 23967
subst 23962 23963 23957 23968 23972
= 23960 70
refl 23956
law 23975
subst 23974 12216 1 13123 23976
subst 23961 59 23957 23973 23977
mp 23958 23959 23978
* 127 22841
= 23980 1
* 17 9
* 127 22839
= 23983 1
+ 68 17
* 127 18
+ 23986 127
= 23987 1
+ 71 17
+ 436 163
+ 23990 127
= 23991 1
+ 70 17
+ 69 23993
+ 163 127
+ 436 23995
= 23996 1459
mulS 17 1
law 23998
subst 22549 235 23993 23999 22551
refl 23994
law 24001
subst 23997 23993 235 24000 24002
+ 23990 1
+ 436 9200
= 24004 24005
+ 9499 1
+ 1490 8
= 24007 24008
all 24009
spec 23 69 2225
spec 24010 70 24011
spec 24006 17 24012
subst 23992 23994 23952 24003 24013
= 23987 3440
refl 23985
law 24016
subst 24015 68 71 2225 24017
subst 23988 23989 23952 24014 24018
mulS 17 8
law 24020
subst 23984 23985 23952 24019 24021
= 23980 341
refl 23951
law 24024
subst 24023 22826 9 22844 24025
subst 23981 23982 23952 24022 24026
intro 24027
gen 24028
mp 23955 23979 24029
gen 24030
gen 24031
mp 75 23950 24032
intro 24033
= 236 21698
imp 65 24035
all 24036
= 23818 48
ind 65
= 3263 1
subst 14281 48 0 14280 14283
subst 24040 0 48 24041 23822
mp 24038 24039 24042
= 22628 1
= 23877 1
+ 64 5
* 6 17
= 1 24047
spec 62 1 2225
spec 61 5 24049
refl 21698
law 24051
subst 24048 21698 24046 24050 24052
= 23877 42
refl 23875
law 24055
subst 24054 59 64 2225 24056
subst 24045 24046 21698 24053 24057
subst 24044 23875 21698 24058 23882
intro 24059
gen 24060
mp 24037 24043 24061
gen 24062
mp 67 24034 24063
intro 24064
* 6 208
+ 236 208
= 24066 24067
imp 61 24068
all 24069
+ 23818 0
= 21816 24071
ind 61
= 21820 1
+ 3263 0
= 1 24075
add0 23818
law 24077
refl 24071
law 24079
subst 24076 24071 23818 24078 24080
subst 2618 23818 24071 24081 23855
subst 24074 0 24071 24082 21824
mp 24072 24073 24083
* 183 6
= 24085 1
+ 9765 183
= 24087 1
+ 60 6
+ 69 5
+ 24090 183
= 24091 1
+ 60 5
s 24093
+ 24090 17
s 24095
= 24096 1
+ 23875 1
s 24098
+ 23877 5
s 24100
= 24101 1
+ 23875 208
+ 23877 6
= 24104 23057
refl 24103
law 24106
subst 24105 23875 236 23885 24107
= 1 24104
addS 23875 1
law 24110
subst 24109 24103 24099 24111 24107
subst 24102 24103 24067 24108 24112
= 24096 208
+ 24090 1
+ 1261 5
= 24115 24116
+ 532 1
+ 1459 5
= 24118 24119
all 24120
spec 29 59 2225
spec 24121 1 24122
spec 24117 5 24123
refl 24094
law 24125
subst 24114 24093 24098 24124 24126
subst 24097 24099 24067 24113 24127
addS 60 5
law 24129
subst 24092 24094 24067 24128 24130
= 24087 23061
subst 24132 58 60 2225 21940
subst 24088 24089 24067 24131 24133
mulS 6 1
law 24135
subst 24086 21938 24067 24134 24136
intro 24137
gen 24138
mp 24070 24084 24139
gen 24140
mp 63 24065 24141
intro 24142
* 51 208
= 24144 208
imp 56 24145
all 24146
* 51 0
= 24148 0
ind 56
mul0 51
law 24151
mp 24149 24150 24152
* 51 6
= 24154 1
+ 55 51
+ 248 51
= 24157 1
+ 55 0
s 24159
+ 248 0
s 24161
= 24162 1
subst 13133 55 1 2225 13135
= 24162 208
add0 55
law 24166
refl 24160
law 24168
subst 24165 24159 55 24167 24169
subst 24163 13106 208 24164 24170
addS 55 0
law 24172
subst 24158 24160 208 24171 24173
mulS 51 1
law 24175
subst 24155 24156 208 24174 24176
intro 24177
gen 24178
mp 24147 24153 24179
mp 57 24143 24180
intro 24181
= 3770 1
+ 23818 1
+ 3263 5
= 24185 1
= 24185 13
refl 24184
law 24188
subst 24187 23818 0 23822 24189
subst 24186 2 1 9448 24190
mulS 1 0
law 24192
subst 24183 24184 1 24191 24193
gen 24194
mp 54 24182 24195
intro 24196
* 0 208
= 24198 0
imp 49 24199
all 24200
= 1048 0
ind 49
mp 24202 24203 13902
= 4113 1
+ 48 0
+ 9450 0
= 24207 1
add0 48
law 24209
subst 24208 48 0 2225 24210
mulS 0 1
law 24212
subst 24205 24206 0 24211 24213
intro 24214
gen 24215
mp 24201 24204 24216
mp 50 24197 24217
intro 24218
= 128 25
imp 24220 7401
= 143 8
imp 24222 9518
all 24223
spec 40 17 2225
spec 24224 5 24225
spec 24221 1 24226
= 150 1
= 10883 1
spec 14 5 13116
subst 24229 13 8 24230 2225
subst 24228 42 8 24231 10918
mp 36 24227 24232
intro 24233
gen 24234
gen 24235
gen 24236
mp 47 24219 24237
intro 24238
+ 17 208
= 24240 22826
imp 24241 37
imp 38 24242
all 24243
= 4133 12216
imp 24245 119
ind 38
subst 23786 12216 1 13123 2225
subst 1506 4133 1 24248 23073
intro 24249
mp 24246 24247 24250
= 23109 9
inj 25 8
law 24253
+ 127 6
= 24255 1
subst 24256 22826 9 22844 2225
= 1 24255
addS 17 1
law 24259
refl 24240
law 24261
subst 24258 24240 23109 24260 24262
subst 23112 24240 9 24257 24263
mp 24252 24254 24264
mp 36 2225 24265
intro 24266
intro 24267
gen 24268
mp 24244 24251 24269
gen 24270
gen 24271
mp 41 24239 24272
intro 24273
+ 127 18
= 24275 1
+ 11350 5
= 24277 1
+ 11318 1
+ 11436 1
= 24280 18596
spec 17860 17 17861
spec 24281 1 24282
= 24277 13
spec 3441 5 3442
refl 19
law 24286
subst 24284 18 11318 24285 24287
subst 24278 24279 31 24283 24288
= 1 24277
+ 11350 1
= 24291 18595
spec 5604 5 5605
spec 24292 1 24293
subst 24290 19 20 24294 24287
subst 24276 19 31 24289 24295
gen 24296
gen 24297
gen 24298
mp 35 24274 24299
intro 24300
+ 17 13
+ 150 17
= 1 24303
spec 5604 1 5605
spec 17859 5 24305
refl 26
law 24307
subst 24304 26 24302 24306 24308
= 24275 128
refl 20
law 24311
subst 24310 8 13 11340 24312
subst 24276 24302 26 24309 24313
subst 24278 20 26 24314 24294
gen 24315
gen 24316
gen 24317
mp 30 24301 24318
intro 24319
+ 18 208
+ 17 22826
= 24321 24322
imp 21 24323
all 24324
+ 8 0
+ 5 12216
= 24326 24327
ind 21
+ 18 0
= 24330 1
= 18 25
= 1 4133
refl 12216
law 24334
subst 24333 12216 1 13123 24335
refl 8
law 24337
subst 24332 1 12216 24336 24338
add0 8
law 24340
subst 24331 8 24327 24339 24341
mp 24328 24329 24342
+ 11350 6
= 24344 1
s 19
s 24277
= 24347 1
s 20
s 24275
= 24350 1
+ 17 9
+ 127 22839
= 24353 128
refl 24352
law 24355
subst 24354 9 22826 22847 24356
= 1 24353
addS 17 8
law 24359
subst 24358 24352 24349 24360 24356
subst 24351 24352 24322 24357 24361
= 24347 208
refl 24346
law 24364
subst 24363 19 20 2225 24365
subst 24348 24349 24322 24362 24366
addS 18 1
law 24368
subst 24345 24346 24322 24367 24369
intro 24370
gen 24371
mp 24325 24343 24372
gen 24373
gen 24374
mp 24 24320 24375
intro 24376
= 22826 20306
imp 14 24378
all 24379
= 12216 2
ind 14
= 1 11376
refl 2
law 24384
subst 24383 2 1 9448 24385
subst 23784 1 2 24386 13123
mp 24381 24382 24387
s 13
= 1 20309
spec 11 1 2225
spec 10 5 24391
subst 24390 20306 24389 24392 20338
= 22839 208
refl 9
law 24395
subst 24394 8 13 2225 24396
subst 22840 24389 20306 24393 24397
subst 23069 9 20306 24398 22844
intro 24399
gen 24400
mp 24380 24388 24401
gen 24402
mp 16 24377 24403
intro 24404
+ 6 208
s 22826
= 24406 24407
imp 10 24408
all 24409
+ 208 0
= 24411 13120
ind 10
+ 6 0
= 24414 1
subst 23011 1 12216 24336 23033
add0 208
law 24417
subst 24415 208 13120 24416 24418
mp 24412 24413 24419
+ 183 6
= 24421 1
s 7
s 20312
= 24424 1
s 9
s 22839
= 24427 208
refl 24426
law 24429
subst 24428 9 22826 22847 24430
= 24424 208
refl 24423
law 24433
subst 24432 7 9 2225 24434
subst 24425 24426 24407 24431 24435
addS 6 1
law 24437
subst 24422 24423 24407 24436 24438
intro 24439
gen 24440
mp 24410 24420 24441
gen 24442
mp 12 24405 24443
intro 24444
+ 0 208
= 24446 208
imp 3 24447
all 24448
= 13897 0
ind 3
mp 24450 24451 13899
+ 0 6
= 24453 1
s 2
s 11376
= 24456 208
refl 24455
law 24458
subst 24457 2 1 2225 24459
addS 0 1
law 24461
subst 24454 24455 208 24460 24462
intro 24463
gen 24464
mp 24449 24452 24465
mp 4 24445 24466"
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
theorem bodyOk : done Peanis.Theory.pa target part17.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part16.rest 3 result17 bodyOk))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n2)))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n3) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n2)))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n3) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (∃ n3 : Nat, ((∃ n4 : Nat, ((n3 + n4) = n0)) ∧ (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n2)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n2)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n2))))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n3)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n0) + n6) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + n0)))))))))))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (∃ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n1)) ∧ (∃ n3 : Nat, ((∃ n4 : Nat, ((n3 + n4) = n1)) ∧ (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n2)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n2)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n2))))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n3)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + n1))))))))))))))))))) :=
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
