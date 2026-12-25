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
hyp
= 105 76
imp 238 79
all 239
imp 240 79
= 25 76
imp 242 79
all 243
imp 244 79
= 105 5
imp 246 79
all 247
imp 248 79
imp 90 249
imp 241 250
imp 86 249
imp 109 252
all 253
spec 94 104 237
spec 254 5 255
spec 251 17 256
mp 109 237 237
intro 258
intro 259
mp 121 237 260
intro 261
dne 262
mp 109 257 263
mp 245 264 237
intro 265
mp 219 237 237
intro 267
intro 268
mp 221 237 269
intro 270
dne 271
mp 219 266 272
intro 273
mp 127 237 237
intro 275
intro 276
mp 221 237 277
intro 278
dne 279
mp 127 274 280
intro 281
mp 222 237 237
intro 283
intro 284
mp 224 237 285
intro 286
dne 287
mp 222 282 288
intro 289
mp 122 237 237
intro 291
intro 292
mp 224 237 293
intro 294
dne 295
mp 122 290 296
intro 297
mp 225 237 237
intro 299
intro 300
mp 227 237 301
intro 302
dne 303
mp 225 298 304
intro 305
mp 103 237 237
intro 307
intro 308
mp 227 237 309
intro 310
dne 311
mp 103 306 312
intro 313
mp 228 314 237
mp 241 237 315
intro 316
gen 317
mp 230 237 318
intro 319
dne 320
intro 321
mp 231 237 237
intro 323
intro 324
mp 233 237 325
intro 326
dne 327
mp 231 322 328
intro 329
mp 99 237 237
intro 331
intro 332
mp 233 237 333
intro 334
dne 335
mp 99 330 336
intro 337
mp 234 338 237
mp 109 237 339
intro 340
gen 341
mp 236 237 342
intro 343
dne 344
intro 345
gen 346
intro 347
+ 156 1
= 349 17
imp 350 79
all 351
imp 352 79
+ 145 1
= 354 76
imp 355 79
all 356
imp 357 79
+ 156 8
= 359 17
spec 356 8 237
+ 145 18
= 362 1
= 1 76
+ 156 5
= 1 365
refl 77
law 367
subst 366 77 17 237 368
refl 17
law 370
subst 364 17 77 369 371
= 362 13
= 1 156
+ 145 17
= 1 375
refl 365
law 377
subst 376 365 76 237 378
refl 76
law 380
subst 374 76 365 379 381
+ 5 156
+ 1 383
+ 365 1
+ 375 5
= 1 386
= 386 1
+ 383 1
+ 17 145
+ 390 5
= 391 1
+ 1 156
+ 5 393
+ 76 8
+ 5 77
= 395 396
all 397
spec 34 5 237
spec 398 1 399
spec 32 156 400
+ 5 349
+ 145 5
+ 17 403
= 404 25
+ 1 145
= 354 406
spec 15 156 237
spec 407 1 408
refl 402
law 410
subst 405 349 393 409 411
+ 390 1
+ 17 354
= 413 414
+ 76 5
+ 416 1
= 417 395
all 418
spec 23 5 237
spec 419 156 420
spec 415 1 421
subst 392 402 394 412 422
subst 392 394 384 401 423
= 386 13
spec 407 5 408
refl 385
law 427
subst 425 365 383 426 428
subst 388 389 384 424 429
subst 387 385 384 430 428
+ 156 13
+ 5 17
+ 145 433
= 434 1
+ 1 365
+ 5 375
= 437 8
refl 436
law 439
subst 438 365 383 426 440
+ 145 8
+ 5 354
= 442 443
+ 166 8
+ 166 1
+ 5 446
= 445 447
all 448
spec 34 156 237
spec 449 1 450
spec 444 5 451
subst 435 436 384 441 452
= 362 354
+ 1 17
= 25 455
spec 15 5 237
spec 456 1 457
refl 359
law 459
subst 454 8 13 458 460
subst 363 432 384 453 461
subst 363 384 385 431 462
subst 373 365 76 382 463
subst 363 77 17 372 464
mp 360 361 465
intro 466
mp 358 237 467
intro 468
gen 469
mp 81 237 470
intro 471
dne 472
mp 353 237 473
intro 474
gen 475
mp 81 237 476
intro 477
dne 478
intro 479
intro 480
gen 481
gen 482
gen 483
mp 95 348 484
intro 485
s 1
* 57 487
* 5 487
* 17 489
= 488 490
imp 72 491
all 492
* 47 0
* 1 0
* 5 495
= 494 496
ind 72
* 57 0
= 499 1
= 0 1
* 5 0
* 17 0
= 503 58
= 1 502
mul0 1
law 506
refl 495
law 508
subst 505 495 0 507 509
refl 502
law 511
subst 504 0 495 510 512
= 1 503
mul0 5
law 515
subst 514 502 0 516 512
subst 501 502 496 513 517
mul0 47
law 519
subst 500 0 496 518 520
mp 497 498 521
* 76 17
* 523 6
= 524 1
+ 70 57
* 523 5
+ 527 523
= 528 1
+ 71 57
* 76 57
+ 531 523
= 532 1
+ 47 5
* 17 534
+ 57 17
* 76 536
* 76 1
= 537 538
* 17 6
= 1 540
mulS 5 1
law 542
refl 489
law 544
subst 541 489 534 543 545
refl 535
law 547
subst 539 534 489 546 548
= 1 537
+ 57 1
* 76 551
+ 531 538
= 552 553
* 156 8
* 156 5
* 156 1
+ 556 557
= 555 558
all 559
spec 62 17 237
spec 560 47 561
spec 554 5 562
subst 550 535 530 563 548
subst 533 535 490 549 564
+ 1 523
= 528 566
refl 526
law 568
subst 567 70 71 237 569
subst 529 530 490 565 570
mulS 57 1
law 572
subst 525 526 490 571 573
intro 574
gen 575
mp 493 522 576
gen 577
gen 578
mp 75 486 579
intro 580
+ 76 17
* 582 5
= 583 1
* 1 18
* 5 582
= 586 1
* 1 17
+ 588 52
* 5 76
* 5 17
+ 590 591
= 592 1
+ 58 52
* 76 5
+ 595 591
+ 595 1
= 596 597
spec 54 1 237
spec 53 5 599
refl 594
law 601
subst 598 52 47 600 602
+ 1 591
= 592 604
spec 53 17 599
refl 589
law 607
subst 605 588 58 606 608
subst 593 594 65 603 609
* 5 77
+ 590 47
= 611 612
spec 62 1 237
spec 61 17 614
spec 613 5 615
subst 587 589 65 610 616
* 582 1
* 1 582
= 618 619
spec 54 18 237
spec 620 1 621
subst 584 585 65 617 622
gen 623
gen 624
gen 625
mp 69 581 626
intro 627
+ 5 487
* 17 629
* 17 487
+ 57 631
= 630 632
imp 60 633
all 634
+ 1 0
* 5 636
+ 47 502
= 637 638
ind 60
+ 5 0
* 17 641
= 642 1
= 57 1
+ 47 0
+ 57 0
= 646 551
refl 645
law 648
subst 647 0 502 517 649
= 1 646
add0 47
law 652
subst 651 645 47 653 649
subst 644 645 638 650 654
= 642 58
add0 1
law 657
refl 637
law 659
subst 656 636 1 658 660
subst 643 47 638 655 661
mp 639 640 662
+ 17 6
* 76 664
= 665 1
* 17 9
s 18
* 76 668
= 669 1
+ 56 17
* 76 18
+ 672 76
= 673 1
+ 59 17
+ 523 595
+ 676 76
= 677 1
+ 58 17
+ 57 679
+ 595 76
+ 523 681
+ 523 1
= 682 683
* 76 6
= 1 685
mulS 17 1
law 687
refl 631
law 689
subst 686 631 679 688 690
refl 680
law 692
subst 684 679 631 691 693
+ 676 1
+ 523 597
= 695 696
* 156 76
+ 698 5
+ 699 1
+ 698 8
= 700 701
all 702
spec 23 57 237
spec 703 58 704
spec 697 17 705
subst 678 680 632 694 706
+ 1 76
= 673 708
refl 671
law 710
subst 709 56 59 237 711
subst 674 675 632 707 712
mulS 17 8
law 714
subst 670 671 632 713 715
= 665 538
addS 5 1
law 718
refl 630
law 720
subst 717 629 9 719 721
subst 666 667 632 716 722
intro 723
gen 724
mp 635 663 725
gen 726
gen 727
mp 63 628 728
intro 729
* 487 5
= 489 731
imp 53 732
all 733
= 495 36
ind 53
= 502 1
* 0 5
= 1 738
spec 37 1 237
refl 36
law 741
subst 739 36 0 740 742
subst 737 0 36 743 507
mp 735 736 744
= 540 1
= 536 1
+ 52 5
* 6 17
= 1 749
spec 50 1 237
spec 49 5 751
refl 731
law 753
subst 750 731 748 752 754
= 536 455
refl 534
law 757
subst 756 47 52 237 758
subst 747 748 731 755 759
subst 746 534 731 760 543
intro 761
gen 762
mp 734 745 763
gen 764
mp 55 730 765
intro 766
* 6 487
+ 489 487
= 768 769
imp 49 770
all 771
* 487 0
+ 495 0
= 773 774
ind 49
* 6 0
= 777 1
+ 502 0
= 1 779
add0 495
law 781
refl 774
law 783
subst 780 774 495 782 784
subst 501 495 774 785 510
mul0 487
law 787
subst 778 0 774 786 788
mp 775 776 789
* 143 6
= 791 1
+ 46 6
* 143 5
+ 794 143
= 795 1
+ 48 6
+ 57 5
+ 798 143
= 799 1
+ 48 5
s 801
+ 798 17
s 803
= 804 1
+ 534 1
s 806
+ 536 5
s 808
= 809 1
+ 534 487
+ 536 6
+ 1 6
= 812 813
refl 811
law 815
subst 814 534 489 546 816
= 1 812
addS 534 1
law 819
subst 818 811 807 820 816
subst 810 811 769 817 821
= 804 487
+ 798 1
+ 551 5
= 824 825
+ 523 5
+ 827 1
+ 683 5
= 828 829
all 830
spec 29 47 237
spec 831 1 832
spec 826 5 833
refl 802
law 835
subst 823 801 806 834 836
subst 805 807 769 822 837
addS 48 5
law 839
subst 800 802 769 838 840
+ 1 143
= 795 842
refl 793
law 844
subst 843 46 48 237 845
subst 796 797 769 841 846
mulS 6 1
law 848
subst 792 793 769 847 849
intro 850
gen 851
mp 772 790 852
gen 853
mp 51 767 854
intro 855
* 39 487
= 857 487
imp 44 858
all 859
* 39 0
= 861 0
ind 44
mul0 39
law 864
mp 862 863 865
* 39 6
= 867 1
+ 43 39
+ 128 39
= 870 1
+ 43 0
s 872
+ 128 0
s 874
= 875 1
s 43
= 129 487
refl 877
law 879
subst 878 43 1 237 880
= 875 487
add0 43
law 883
refl 873
law 885
subst 882 872 43 884 886
subst 876 877 487 881 887
addS 43 0
law 889
subst 871 873 487 888 890
mulS 39 1
law 892
subst 868 869 487 891 893
intro 894
gen 895
mp 860 866 896
mp 45 856 897
intro 898
* 5 39
= 900 1
+ 495 1
+ 502 5
= 903 1
spec 3 1 237
= 903 13
refl 902
law 907
subst 906 495 0 507 908
subst 904 2 1 905 909
mulS 1 0
law 911
subst 901 902 1 910 912
gen 913
mp 42 899 914
intro 915
* 0 487
= 917 0
imp 37 918
all 919
* 0 0
= 921 0
ind 37
mul0 0
law 924
mp 922 923 925
* 0 6
= 927 1
+ 36 0
+ 738 0
= 930 1
add0 36
law 932
subst 931 36 0 237 933
mulS 0 1
law 935
subst 928 929 0 934 936
intro 937
gen 938
mp 920 926 939
mp 38 916 940
intro 941
+ 76 18
= 943 1
+ 582 5
= 945 1
+ 433 1
+ 17 76
+ 948 1
+ 17 77
= 949 950
spec 419 17 420
spec 951 1 952
= 945 13
= 77 708
spec 15 17 237
spec 955 5 956
refl 19
law 958
subst 954 18 433 957 959
subst 946 947 31 953 960
= 1 945
+ 582 1
+ 76 25
= 963 964
= 385 359
all 966
spec 23 17 237
spec 967 5 968
spec 965 1 969
subst 962 19 20 970 959
subst 944 19 31 961 971
gen 972
gen 973
gen 974
mp 35 942 975
intro 976
+ 17 13
+ 416 17
= 1 979
spec 967 1 968
spec 418 5 981
refl 26
law 983
subst 980 26 978 982 984
= 943 77
refl 20
law 987
subst 986 8 13 458 988
subst 944 978 26 985 989
subst 946 20 26 990 970
gen 991
gen 992
gen 993
mp 30 977 994
intro 995
+ 18 487
+ 17 629
= 997 998
imp 21 999
all 1000
+ 8 0
+ 5 636
= 1002 1003
ind 21
+ 18 0
= 1006 1
= 18 25
= 1 641
refl 636
law 1010
subst 1009 636 1 658 1011
refl 8
law 1013
subst 1008 1 636 1012 1014
add0 8
law 1016
subst 1007 8 1003 1015 1017
mp 1004 1005 1018
+ 582 6
= 1020 1
s 19
s 945
= 1023 1
s 20
s 943
= 1026 1
+ 17 9
+ 76 668
= 1029 77
= 1 664
refl 629
law 1032
subst 1031 629 9 719 1033
refl 1028
law 1035
subst 1030 9 629 1034 1036
= 1 1029
addS 17 8
law 1039
subst 1038 1028 1025 1040 1036
subst 1027 1028 998 1037 1041
= 1023 487
refl 1022
law 1044
subst 1043 19 20 237 1045
subst 1024 1025 998 1042 1046
addS 18 1
law 1048
subst 1021 1022 998 1047 1049
intro 1050
gen 1051
mp 1001 1019 1052
gen 1053
gen 1054
mp 24 996 1055
intro 1056
+ 487 5
= 629 1058
imp 14 1059
all 1060
= 636 2
ind 14
= 641 1
+ 0 5
= 1 1065
refl 2
law 1067
subst 1066 2 1 905 1068
subst 1064 1 2 1069 658
mp 1062 1063 1070
= 664 1
= 668 1
s 13
+ 6 17
= 1 1075
spec 11 1 237
spec 10 5 1077
refl 1058
law 1079
subst 1076 1058 1074 1078 1080
= 668 487
refl 9
law 1083
subst 1082 8 13 237 1084
subst 1073 1074 1058 1081 1085
subst 1072 9 1058 1086 719
intro 1087
gen 1088
mp 1061 1071 1089
gen 1090
mp 16 1057 1091
intro 1092
+ 6 487
s 629
= 1094 1095
imp 10 1096
all 1097
+ 487 0
s 636
= 1099 1100
ind 10
+ 6 0
= 1103 1
= 6 487
refl 487
law 1106
subst 1105 1 636 1012 1107
add0 487
law 1109
subst 1104 487 1100 1108 1110
mp 1101 1102 1111
+ 143 6
= 1113 1
s 7
+ 143 5
s 1116
= 1117 1
s 9
s 668
= 1120 487
refl 1119
law 1122
subst 1121 9 629 1034 1123
= 1117 487
refl 1115
law 1126
subst 1125 7 9 237 1127
subst 1118 1119 1095 1124 1128
addS 6 1
law 1130
subst 1114 1115 1095 1129 1131
intro 1132
gen 1133
mp 1098 1112 1134
gen 1135
mp 12 1093 1136
intro 1137
+ 0 487
= 1139 487
imp 3 1140
all 1141
+ 0 0
= 1143 0
ind 3
add0 0
law 1146
mp 1144 1145 1147
+ 0 6
= 1149 1
s 2
s 1065
= 1152 487
refl 1151
law 1154
subst 1153 2 1 237 1155
addS 0 1
law 1157
subst 1150 1151 487 1156 1158
intro 1159
gen 1160
mp 1142 1148 1161
mp 4 1138 1162"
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
